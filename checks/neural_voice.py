"""Generate pronunciation banks locally. No network or foreign text in the engine.

Run with a directory containing the pinned Kokoro ONNX inputs and a fresh
output folder. The website ships MP3 files and needs no inference packages.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import re

import pronunciation

REVISION = "1939ad2a8e416c0acfeecc08a694d14ef25f2231"
FILES = {
    "onnx/model.onnx": "8fbea51ea711f2af382e88c833d9e288c6dc82ce5e98421ea61c058ce21a34cb",
    "tokenizer.json": "77a02c8e164413299b4b4c403b14f8e0e1c1b727db4d46a09d6327b861060a34",
    "voices/jf_alpha.bin": "56b479360aad9f367aeb8cef908f9201cf48b4555e488c5f4590c9dfcd978bb6",
    "voices/if_sara.bin": "409b69248798fcdc2542330c76953d230710f19b057e59cb82fdc3c4cf71265c",
}
VOWELS = "аэиоу"
IPA = str.maketrans("аэиоупбтквсмнрл", "aɛioupbtkvsmnɾl")
DURATIONS = dict(zip("pbtkvsmnɾl ,.?!ˈ", (3, 4, 3, 4, 3, 4, 3, 3, 2, 3, 2, 8, 12, 10, 10, 1), strict=True))
FRAME = 600  # 25 ms at 24 kHz
BEAT = 5


def phonemes(text):
    """Use the same onset cue at every nucleus. There is no stressed syllable."""
    if not re.fullmatch(r"[аэиоупбтквсмнрл][аэиоупбтквсмнрл ,.?!]{0,149}", text):
        raise ValueError(text)
    parts = re.finditer(r"([аэиоу])\1*|.", text)
    return "".join("ˈ" + m[1] + "ː" * (len(m[0]) - 1) if m[1] else m[0]
                   for m in parts).translate(IPA)


def schedule(text):
    # A discarded carrier stabilises short vowel-only words. Retain the
    # consonant release or the vowel onset, never the carrier or final stop.
    prefix = phonemes("мали. ")
    phrase = phonemes(text)
    phones = prefix + phrase + ("" if text.endswith((".", "!", "?")) else ".")
    # Repeated length markers can colour the tail of a three-beat vowel.
    # Hold the nucleus for the extra beats and keep just one release.
    aligned = []
    beats = [6]
    for c in phones:
        if c == "ː" and aligned[-1] == "ː":
            beats[-2] += BEAT
        else:
            aligned.append(c)
            beats.append(DURATIONS.get(c, BEAT))
    phones = "".join(aligned)
    beats.append(6)
    begin = sum(beats[:1 + len(prefix)]) - (1 if text[0] in VOWELS else 2)
    end = sum(beats[:-2]) + 1
    return phones, beats, begin * FRAME, end * FRAME


def segments(text):
    """Reuse the timing grid, but don't ask the voice to pronounce a pause."""
    pieces = re.split(r"([,.?!] +)(?=[аэиоупбтквсмнрл])", text)
    lead = 0
    for i in range(0, len(pieces), 2):
        part = pieces[i]
        # schedule() retains a short lead-in and a frame after the phrase.
        # Discard both at an internal join and leave the scheduled gap silent.
        trim = (1 if part[0] in VOWELS else 2) * FRAME if i else 0
        gap = pieces[i + 1] if i + 1 < len(pieces) else ""
        # On a one-word yes/no after a question the /l/ starts in the
        # lead-in. Take its two frames from the pause, keeping vowel timing.
        trim -= lead
        lead = 2 * FRAME if gap.startswith("?") and pieces[i + 2] in ("ла", "ли") else 0
        yield part, trim, FRAME if gap else 0, sum(DURATIONS[c] for c in gap) * FRAME - lead


def head(model_dir):
    import numpy as np
    import onnx
    import onnxruntime as ort

    paths = {}
    for name, expected in FILES.items():
        path = model_dir / name
        if not path.is_file():
            path = model_dir / path.name
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"{name} must match revision {REVISION}")
        paths[name] = path

    vocab = json.loads(paths["tokenizer.json"].read_bytes())["model"]["vocab"]
    styles = [np.fromfile(paths[f"voices/{v}.bin"], "<f4").reshape(-1, 256)
              for v in ("jf_alpha", "if_sara")]
    # Replace the duration predictor's rounded output, leaving the acoustic
    # model and vocoder intact. Alignment is a model input, not a resampling.
    model = onnx.load(paths["onnx/model.onnx"])
    cast, = [n for n in model.graph.node if n.name == "/encoder/Cast"]
    if cast.input[0] != "/encoder/Clip_output_0":
        raise ValueError("Unexpected duration graph")
    model.graph.input.append(onnx.helper.make_tensor_value_info("beats", onnx.TensorProto.INT64, [1, None]))
    cast.input[0] = "beats"
    onnx.checker.check_model(model)
    options = ort.SessionOptions()
    options.intra_op_num_threads = 3
    options.inter_op_num_threads = 1
    engine = ort.InferenceSession(model.SerializeToString(), options, providers=["CPUExecutionProvider"])

    def synthesise(text):
        phones, beats, start, end = schedule(text)
        style = 0.42 * styles[0][[len(phones)]] + (1 - 0.42) * styles[1][[len(phones)]]
        values = {
            "input_ids": np.array([[0, *(vocab[c] for c in phones), 0]], np.int64),
            "style": style, "speed": np.array([1.], np.float32),
            "beats": np.array([beats], np.int64),
        }
        samples = engine.run(None, values)[0].flatten()
        if samples.size != sum(beats) * FRAME:
            raise ValueError("Phoneme alignment changed")
        return samples[start:end].copy()

    def phrase(text):
        _, _, start, end = schedule(text)
        result = np.zeros(end - start, dtype=np.float32)
        pos = 0
        for part, trim, release, pause in segments(text):
            x = synthesise(part)
            if trim:
                x = x[trim:]
                x[:320] *= np.linspace(0, 1, 320)
            if release:
                x = x[:-release]
                x[-580:] *= np.linspace(1, 0, 580)
            result[pos:pos + len(x)] = x
            pos += len(x) + pause
        if pos != len(result):
            raise ValueError("Unexpected pause length")
        return encode(result)
    return phrase


def encode(x):
    import lameenc
    import numpy as np
    from scipy.signal import resample_poly

    if not np.isfinite(x).all() or np.max(np.abs(x)) <= .02:
        raise ValueError("Invalid or silent audio")
    x[:320] *= np.linspace(0, 1, 320)
    x[-580:] *= np.linspace(1, 0, 580)
    y = resample_poly(x, 147, 160)
    y = np.pad(y / np.max(np.abs(y)), (1200, 1900))
    encoder = lameenc.Encoder()
    encoder.set_bit_rate(48)
    encoder.set_in_sample_rate(22050)
    encoder.set_channels(1)
    encoder.set_quality(2)
    return encoder.encode(np.int16(26500 * y).tobytes()) + encoder.flush()


def banks():
    import release
    inputs = pronunciation.materials()
    inputs["extra"] = set.union(*release.materials().values()) - set.union(*inputs.values())
    return inputs


def bank(lines, synthesise):
    pairs = []
    for line in sorted(lines):
        value = base64.b64encode(synthesise(line)).decode()
        pronunciation.check_mp3(line, value)
        pairs.append(json.dumps(line, ensure_ascii=False) + ":" + json.dumps(value))
    return (pronunciation.PREFIX + "{\n" + ",\n".join(pairs) + "\n});\n").encode()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("model", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    generate = head(args.model)
    args.output.mkdir()
    for name, keys in banks().items():
        (args.output / (name + ".js")).write_bytes(bank(keys, generate))
        print(name, len(keys))
