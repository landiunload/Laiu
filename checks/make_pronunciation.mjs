// Set LAIU_ESPEAK to the pinned engine and FFMPEG to an executable with libmp3lame.
import {spawn,execFileSync} from "node:child_process";
import {writeFile} from "node:fs/promises";
import {fileURLToPath} from "node:url";
import {makeVoice, synthesize, sampleRate} from "./speech.mjs";

const core = process.argv[2] === "--core";
const source = fileURLToPath(new URL(core ? "./release.py" : "./pronunciation.py", import.meta.url));
const lists = JSON.parse(execFileSync(process.env.PYTHON || "python", [source, "--list"], {windowsHide:true}));
const groups = core ? ["extra"] : process.argv.slice(2);
if (groups.some(group => !Object.hasOwn(lists, group))) throw Error("Unknown group");

function encode(pcm) {
  return new Promise((resolve,reject) => {
    const proc = spawn(process.env.FFMPEG || "ffmpeg", ["-v","error","-f","s16le","-ar",String(sampleRate),
      "-ac","1","-i","pipe:0","-c:a","libmp3lame","-b:a","48k","-write_xing","0","-id3v2_version","0",
      "-f","mp3","pipe:1"], {windowsHide:true,timeout:15000});
    const chunks = [];
    proc.on("error",reject);
    proc.stdin.on("error",reject);
    proc.stdout.on("data",chunk => chunks.push(chunk));
    proc.stderr.pipe(process.stderr,{end:false});
    proc.on("close",status => {
      const encoded=Buffer.concat(chunks);
      if (status || encoded.length<128 || encoded.readUInt16BE()!==0xfff3) {
        reject(Error("MP3 encoding failed: "+status));
      } else resolve(encoded.toString("base64"));
    });
    proc.stdin.end(pcm);
  });
}

for (const group of groups.length ? groups : Object.keys(lists)) {
  const voice = await makeVoice();
  const lines=lists[group], output=[];
  for (let i=0;i<lines.length;i+=4) {
    // Synthesise in a fixed order even when encoders finish out of order.
    const batch=lines.slice(i,i+4).map(line=>synthesize(line,voice));
    const encoded=await Promise.all(batch.map(encode));
    encoded.forEach((value,j)=>output.push(JSON.stringify(lines[i+j])+":"+JSON.stringify(value)));
  }
  const bank="window.laiuClips = Object.assign(window.laiuClips || {}, {\n"+output.join(",\n")+"\n});\n";
  await writeFile(new URL("../Звучание/"+group+".js",import.meta.url),bank);
  console.log(group,lines.length,"clips",Buffer.byteLength(bank),"bytes");
}
