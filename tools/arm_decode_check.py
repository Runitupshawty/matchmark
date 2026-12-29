#!/usr/bin/env python3
"""Record the supported Arm encodings and operands reported by GNU objdump."""

import argparse
import re
import struct
import subprocess
import tempfile
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / "Tests/data/arm-decode.txt"

# in the order of their encodings
CONDITIONS = ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le"]


def record():
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "halfwords.bin"
        # The padding is one 16-bit instruction. A 32-bit prefix may consume it,
        # but cannot consume the next candidate.
        binary.write_bytes(b"".join(struct.pack("<HH", w, 0x4770) for w in range(65536)))
        text = subprocess.check_output([
            "arm-none-eabi-objdump", "-D", "-z", "-b", "binary", "-m", "arm",
            "-M", "force-thumb", str(binary)
        ], text=True)
    lines = []
    seen = set()
    for line in text.splitlines():
        address = re.match(r"\s*([0-9a-f]+):", line)
        if not address or int(address[1], 16) % 4:
            continue
        word = int(address[1], 16) // 4
        seen.add(word)
        match = re.match(r"\s*([0-9a-f]+):\s+([0-9a-f]+)(?:\s+[0-9a-f]{4})?\s+([.\w]+)\s*(.*)", line)
        if not match:
            continue
        name, args = match[3], match[4].split("@")[0].split(";")[0].strip()
        # objdump names 46c0 `nop`, with `mov r8, r8` in its comment
        if name == "nop" and match[4].split("@")[-1].strip() == "(mov r8, r8)":
            name, args = "mov", "r8, r8"
        high = r"(r(?:1[0-4]|[0-9])|sl|fp|ip|sp|lr)"
        forms = [
            ("cmp", r"r([0-7]), #([0-9]+)", 19),
            ("cmp", r"(r(?:1[0-4]|[0-9])|sl|fp|ip|sp|lr), (r(?:1[0-4]|[0-9])|sl|fp|ip|sp|lr)", 20),
            ("cmn", r"r([0-7]), r([0-7])", 21),
            ("tst", r"r([0-7]), r([0-7])", 22),
            ("lsls", r"r([0-7]), r([0-7]), #([0-9]+)", 16),
            ("movs", r"r([0-7]), r([0-7])", 16),
            ("lsrs", r"r([0-7]), r([0-7]), #([0-9]+)", 17),
            ("asrs", r"r([0-7]), r([0-7]), #([0-9]+)", 18),
            ("adds", r"r([0-7]), r([0-7]), r([0-7])", 1),
            ("subs", r"r([0-7]), r([0-7]), r([0-7])", 2),
            ("movs", r"r([0-7]), #([0-9]+)", 3),
            ("ands", r"r([0-7]), r([0-7])", 4),
            ("lsls", r"r([0-7]), r([0-7])", 23),
            ("lsrs", r"r([0-7]), r([0-7])", 5),
            ("asrs", r"r([0-7]), r([0-7])", 24),
            ("rors", r"r([0-7]), r([0-7])", 25),
            ("adcs", r"r([0-7]), r([0-7])", 26),
            ("sbcs", r"r([0-7]), r([0-7])", 27),
            ("sxtb", r"r([0-7]), r([0-7])", 28),
            ("sxth", r"r([0-7]), r([0-7])", 29),
            ("uxtb", r"r([0-7]), r([0-7])", 30),
            ("uxth", r"r([0-7]), r([0-7])", 31),
            ("rev", r"r([0-7]), r([0-7])", 32),
            ("rev16", r"r([0-7]), r([0-7])", 33),
            ("revsh", r"r([0-7]), r([0-7])", 34),
            ("bx", r"lr", 6),
            ("bx", high, 41),
            ("eors", r"r([0-7]), r([0-7])", 7),
            ("orrs", r"r([0-7]), r([0-7])", 8),
            ("bics", r"r([0-7]), r([0-7])", 9),
            ("adds", r"r([0-7]), r([0-7]), #([0-9]+)", 11),
            ("subs", r"r([0-7]), r([0-7]), #([0-9]+)", 12),
            ("adds", r"r([0-7]), #([0-9]+)", 13),
            ("subs", r"r([0-7]), #([0-9]+)", 14),
            ("negs", r"r([0-7]), r([0-7])", 15),
            ("rsbs", r"r([0-7]), r([0-7]), #0", 15),
            ("mvns", r"r([0-7]), r([0-7])", 10),
            ("mov", rf"{high}, {high}", 35),
            ("add", rf"{high}, {high}", 36),
            ("nop", r"", 37),
            # the offset in bytes, as objdump writes it
            ("ldr", r"r([0-7]), \[pc, #([0-9]+)\]", 38),
            # a branch goes to an address, as objdump writes it: the halfword w stands at 4 * w
            *((f"b{condition}.n", r"(0x[0-9a-f]+)", 39, i) for i, condition in enumerate(CONDITIONS)),
            ("b.n", r"(0x[0-9a-f]+)", 40),
        ]
        for mnemonic, pattern, kind, *condition in forms:
            operands = re.fullmatch(pattern, args)
            if name == mnemonic and operands:
                aliases = {"sl": 10, "fp": 11, "ip": 12, "sp": 13, "lr": 14}
                fields = [aliases[n] if n in aliases else int(n[1:]) if n.startswith("r") else int(n, 0)
                          for n in operands.groups()]
                if kind == 16 and len(fields) == 2: fields.append(0)
                lines.append(" ".join(map(str, [word, kind, *condition, *fields])))
                break
    if len(seen) != 65536:
        raise RuntimeError(f"objdump produced {len(seen)} of 65536 candidate lines")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["record", "verify"])
    mode = parser.parse_args().mode
    result = record()
    if mode == "record":
        DATA.write_text(result)
    elif DATA.read_text() != result:
        raise SystemExit("objdump's results differ from the recorded data")
    print(f"{len(result.splitlines())} matching encodings; 65536 halfwords examined")


if __name__ == "__main__":
    main()
