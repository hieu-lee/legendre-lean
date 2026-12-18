#!/bin/sh
set -eu
bash scripts/proof-gate.sh
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
import pathlib, re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = set(re.findall(r"^#print axioms\s+(\S+)", pathlib.Path("Audit.lean").read_text(), re.M))
checked = set()
for line in sys.stdin:
    if m := re.fullmatch(r"\x27([^\x27]+)\x27 depends on axioms: \[(.*)\]", line.strip()):
        name, axioms = m.groups()
        unknown = set(filter(None, (a.strip() for a in axioms.split(",")))) - allowed
        if unknown:
            sys.exit(f"{name}: unexpected axioms: {sorted(unknown)}")
        checked.add(name)
    elif m := re.fullmatch(r"\x27([^\x27]+)\x27 does not depend on any axioms", line.strip()):
        checked.add(m[1])
    else:
        sys.exit(f"Unexpected audit output: {line.rstrip()}")
if not expected or checked != expected:
    sys.exit(f"Audit did not check exactly the expected theorems: {sorted(expected ^ checked)}")
'
