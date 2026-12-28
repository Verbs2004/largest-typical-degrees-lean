#!/usr/bin/env python3
"""Check that every requested #print axioms audit ran and used only Lean's standard axioms."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
log = Path(sys.argv[2]).read_text()
requested = re.findall(r"^#print axioms\s+(\S+)", source, re.MULTILINE)
entries = re.findall(
    r"'(.+)'(?: depends on axioms: \[([^]]*)\]| does not depend on any axioms)",
    log,
)
found = [name for name, _ in entries]
if found != requested:
    raise SystemExit(f"Audit mismatch: requested {requested!r}, found {found!r}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, body in entries:
    used = {item.strip() for item in body.split(",") if item.strip()}
    unexpected = used - allowed
    if unexpected:
        raise SystemExit(f"{name} uses unexpected logical dependencies: {sorted(unexpected)}")
print(f"Checked {len(entries)} audits: only propext, Classical.choice, and Quot.sound occur.")
