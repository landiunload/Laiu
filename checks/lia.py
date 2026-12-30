"""Assemble the bilingual conversation UI from the same readers used by the course."""
import json
import re

import core_input
import interface
import lettering


def render():
    model = json.loads(interface.read("checks/lia_acoustic.json"))
    scripts = ["lia_dictate", "lia_coach", "lia_local", "lia_frames", "lia_model", "lia_voice", "lia_mic", "lia"]
    code = "window.LiaAcoustic=" + json.dumps(model, ensure_ascii=False, separators=(",", ":")) + ";\n"
    code += "window.LiaSchema=" + interface.read("checks/lia_schema.json").strip() + ";\n"
    code += "\n".join(interface.read("checks/" + name + ".js") for name in scripts)
    if "</script" in code.lower():
        raise ValueError("Unexpected script end")
    deps = [s for s in (*core_input.READERS, *core_input.MODULES) if s != "input_page"]
    tags = ['<script src="Атлас/data.js"></script>']
    tags.extend(f'<script src="Письмо/{s}.js"></script>' for s in deps)
    parts = dict(FONT=lettering.css(folder="Письмо/", ink=".native"), READERS="\n".join(tags),
                 SELECT=lettering.selector(), CODE=code)
    page = re.sub(r"__(\w+)__", lambda m: parts[m[1]], interface.read("checks/lia.html"))
    return interface.screen(page, "standard", kit=True, core=True,
                            english_override={"Разговор с Лией · Laiu": "Talk to Lia · Laiu"})
