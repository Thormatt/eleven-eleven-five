#!/usr/bin/env python3
"""Print the project modules (Proofs.*) reachable from a root module via `import` lines, sorted."""
import os, re, sys
root = sys.argv[1] if len(sys.argv) > 1 else "Proofs.Beal.ElevenResidual"
seen, stack = set(), [root]
while stack:
    m = stack.pop()
    if m in seen:
        continue
    path = m.replace(".", "/") + ".lean"
    if not os.path.exists(path):
        sys.exit(f"missing source for {m}: {path}")
    seen.add(m)
    for dep in re.findall(r"^(?:public |meta )*import\s+(\S+)", open(path, encoding="utf-8").read(), re.M):
        if dep.startswith("Proofs."):
            stack.append(dep)
print("\n".join(sorted(seen)))
