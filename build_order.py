#!/usr/bin/env python3
"""Emit a deterministic topological build order for the local Lean modules."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else "src")
sources = {
    p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p
    for p in root.rglob("*.lean")
}
imports = {
    name: re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", path.read_text(), re.MULTILINE)
    for name, path in sources.items()
}
state = {}
order = []

def visit(name, stack=()):
    if state.get(name) == 2:
        return
    if state.get(name) == 1:
        raise SystemExit("Local import cycle: " + " -> ".join((*stack, name)))
    state[name] = 1
    for dep in sorted(imports[name]):
        if dep in sources:
            visit(dep, (*stack, name))
    state[name] = 2
    order.append(name)

for name in sorted(sources):
    visit(name)
print("\n".join(order))
