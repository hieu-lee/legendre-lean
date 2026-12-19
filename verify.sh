#!/bin/sh
set -eu
bash scripts/proof-gate.sh
# Lake replays the `#print axioms` output of the two audit modules from its cache.
printf '%s\n' "verify.sh: auditing axioms (waits if another Lean build holds the lock)" >&2
audit=$(scripts/lake.sh build Audit AuditRH 2>&1 | grep -E "^info: (Audit|AuditRH)\.lean:[0-9]+:[0-9]+: ")
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
import pathlib, re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {(f, n) for f in ("Audit", "AuditRH")
            for n in re.findall(r"^#print axioms\s+(\S+)", pathlib.Path(f + ".lean").read_text(), re.M)}
checked = set()
for line in sys.stdin:
    m = re.fullmatch(r"info: (Audit|AuditRH)\.lean:\d+:\d+: (.*)", line.strip())
    if not m:
        sys.exit(f"Unexpected audit output: {line.rstrip()}")
    f, msg = m.groups()
    if msg.startswith("Proof gate passed"):
        continue
    if a := re.fullmatch(r"\x27([^\x27]+)\x27 depends on axioms: \[(.*)\]", msg):
        name, axioms = a.groups()
        unknown = set(filter(None, (x.strip() for x in axioms.split(",")))) - allowed
        if unknown:
            sys.exit(f"{name}: unexpected axioms: {sorted(unknown)}")
        checked.add((f, name))
    elif a := re.fullmatch(r"\x27([^\x27]+)\x27 does not depend on any axioms", msg):
        checked.add((f, a[1]))
    else:
        sys.exit(f"Unexpected audit output: {line.rstrip()}")
if not expected or checked != expected:
    sys.exit(f"Audit did not check exactly the expected theorems: {sorted(expected ^ checked)}")
'
