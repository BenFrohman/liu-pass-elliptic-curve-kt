#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
"""Verify truth-gate.lock.json against the repository.

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.

Checks: the paper files hash to the locked sha256 values and Semantics.lean names them; each
locked quote occurs verbatim in the paper source; each paper-side definition and each Lean
theorem exists; paper_claim never mentions formal_claim; intended_correspondence is not
closed by Iff.rfl. Prints the approval status; with --require-approved it fails unless
approved is true.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
lock = json.loads((root / "truth-gate.lock.json").read_text(encoding="utf-8"))
sem = (root / lock["lock_file"]).read_text(encoding="utf-8")
lean = "\n".join(p.read_text(encoding="utf-8") for p in sorted((root / "LiuPass").rglob("*.lean")))
errors = []

tex = ""
for rel, want in lock["paper"]["files"].items():
    data = (root / rel).read_bytes()
    got = hashlib.sha256(data).hexdigest()
    if got != want:
        errors.append(f"{rel}: sha256 {got} differs from locked {want}")
    if want not in sem:
        errors.append(f"{rel}: locked sha256 not named in {lock['lock_file']}")
    if rel.endswith(".tex"):
        tex = data.decode("utf-8")

for label, st in lock["locked_statements"].items():
    if st["quote"] not in tex:
        errors.append(f"{label}: quote not found verbatim in the paper source")
    for key in ("paper_side", "lean"):
        short = st[key].split(".")[-1]
        if not re.search(r"\b(def|theorem)\s+" + re.escape(short) + r"\b", lean):
            errors.append(f"{label}: {st[key]} not found")

m = re.search(r"def paper_claim : Prop :=(.*?)\n\n", sem, re.S)
if not m:
    errors.append("paper_claim not found")
elif "formal" in m.group(1):
    errors.append("paper_claim mentions a formal_* proposition")
for name in ("paper_thm1", "paper_thm3"):
    b = re.search(r"def " + name + r" : Prop :=(.*?)\n\n", sem, re.S)
    if not b:
        errors.append(f"{name} not found")
    elif "formal" in b.group(1):
        errors.append(f"{name} mentions a formal_* proposition")
c = re.search(r"theorem intended_correspondence[^\n]*:=(.*?)\n\n", sem, re.S)
if not c:
    errors.append("intended_correspondence not found")
elif "Iff.rfl" in c.group(1) or re.fullmatch(r"\s*(by\s+)?rfl\s*", c.group(1)):
    errors.append("intended_correspondence is closed by Iff.rfl or rfl")

for e in errors:
    print("FAIL:", e)
approved = lock.get("approved") is True
print("truth gate status:", "APPROVED" if approved else "UNAPPROVED (awaiting the author)")
if errors:
    sys.exit(1)
if "--require-approved" in sys.argv and not approved:
    print("FAIL: lock is not approved")
    sys.exit(1)
print("truth gate consistency: OK")
