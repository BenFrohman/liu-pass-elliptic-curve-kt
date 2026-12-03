#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Shared Lean CI helper. Subcommands (all fail with exit 1 on any problem; no skip lists):

  layout            lean-toolchain / lakefile / lake-manifest.json present and consistent
  headers           every tracked .lean file starts with the exact Frohman Apache-2.0 header
  libs              print every lean_lib name in the lakefile (one per line)
  audit-gen OUTDIR  write one OUTDIR/Audit_<group>.lean per top-level module group (built modules
                    only) that runs Lean.CollectAxioms over EVERY theorem of those modules;
                    also write OUTDIR/standalone.txt (tracked .lean files with no built .olean)
  audit-check LOG.. fail unless every AUDIT axiom line is propext/Classical.choice/Quot.sound
  scan LOG          forbidden tokens in EVERY tracked .lean file and the FULL log
"""
import json, os, re, subprocess, sys, time, urllib.request

STD = {"propext", "Classical.choice", "Quot.sound"}
HEADER_RE = re.compile(
    r"\A/-\nCopyright \(c\) 2026 Benjamin Stanley Frohman\.( All rights reserved\.)?\n"
    r"Released under Apache 2\.0 license as described in the file LICENSE\.\n"
    r"Authors: Benjamin Stanley Frohman\n-/\n")

def tracked():
    return [f for f in subprocess.run(["git", "ls-files", "*.lean"], capture_output=True, text=True,
                                   check=True).stdout.split("\n") if f]

def die(msgs):
    print("FAIL"); print("\n".join(msgs)); sys.exit(1)

def lakefile():
    for n in ("lakefile.toml", "lakefile.lean"):
        if os.path.exists(n): return n
    return None

def toml_libs():
    import tomllib
    lf = lakefile()
    if lf == "lakefile.toml":
        d = tomllib.load(open(lf, "rb"))
        return d, [l["name"] for l in d.get("lean_lib", [])]
    txt = open(lf).read() if lf else ""
    return {}, re.findall(r"^\s*lean_lib\s+[«]?([A-Za-z0-9_.]+)[»]?", txt, re.M)

def cmd_layout():
    errs = []
    if not os.path.isfile("lean-toolchain"): errs.append("lean-toolchain missing")
    lf = lakefile()
    if not lf: errs.append("neither lakefile.toml nor lakefile.lean present")
    if not os.path.isfile("lake-manifest.json"): errs.append("lake-manifest.json missing")
    if errs: die(errs)
    tc = open("lean-toolchain").read().strip()
    m = re.fullmatch(r"leanprover/lean4:(v\d+\.\d+\.\d+(-rc\d+)?)", tc)
    if not m: errs.append(f"lean-toolchain not of the form leanprover/lean4:vX.Y.Z: {tc!r}")
    ver = m.group(1) if m else None
    man = json.load(open("lake-manifest.json"))
    pk = {p["name"]: p for p in man.get("packages", [])}
    for p in pk.values():
        if p.get("type") == "git" and not re.fullmatch(r"[0-9a-f]{40}", p.get("rev", "")):
            errs.append(f"manifest package {p['name']}: rev is not a 40-hex commit")
    # requires from lakefile
    reqs = {}
    if lf == "lakefile.toml":
        d, _ = toml_libs()
        for r in d.get("require", []):
            reqs[r["name"]] = r
    else:
        txt = open(lf).read()
        for mm in re.finditer(r'require\s+[«]?([A-Za-z0-9_.-]+)[»]?\s+from\s+git\s+"([^"]+)"(?:\s+@\s+"([^"]+)")?', txt):
            reqs[mm.group(1)] = {"name": mm.group(1), "git": mm.group(2), "rev": mm.group(3)}
        for mm in re.finditer(r'require\s+[«]?([A-Za-z0-9_.-]+)[»]?(?:\s+@\s+"([^"]+)")?\s*$', txt, re.M):
            reqs.setdefault(mm.group(1), {"name": mm.group(1), "rev": mm.group(2)})
    for name, r in reqs.items():
        if name not in pk:
            errs.append(f"lakefile requires {name} but lake-manifest.json has no such package"); continue
        if r.get("rev") and pk[name].get("inputRev") != r["rev"]:
            errs.append(f"{name}: lakefile rev {r['rev']!r} != manifest inputRev {pk[name].get('inputRev')!r}")
    for name in pk:
        if pk[name].get("inherited") is False and name not in reqs:
            errs.append(f"manifest has direct package {name} that the lakefile does not require")
    if "mathlib" in reqs and "mathlib" in pk and ver:
        rev = pk["mathlib"]["rev"]; got = None
        for i in range(4):
            try:
                url = f"https://raw.githubusercontent.com/leanprover-community/mathlib4/{rev}/lean-toolchain"
                got = urllib.request.urlopen(url, timeout=30).read().decode().strip(); break
            except Exception as e:
                last = e; time.sleep(5)
        if got is None: errs.append(f"could not fetch Mathlib's lean-toolchain at {rev}: {last}")
        elif got != tc: errs.append(f"lean-toolchain {tc!r} != toolchain of Mathlib at manifest rev {rev}: {got!r}")
        ir = pk["mathlib"].get("inputRev") or ""
        if re.fullmatch(r"v\d+\.\d+\.\d+(-rc\d+)?", ir) and ir != ver:
            errs.append(f"mathlib inputRev {ir} != lean-toolchain version {ver}")
    if errs: die(errs)
    print(f"layout OK: toolchain {tc}; lakefile {lf}; manifest packages {sorted(pk)}; requires {sorted(reqs)}")

def cmd_headers():
    errs = []; fs = tracked()
    for f in fs:
        t = open(f, encoding="utf-8").read()
        if not HEADER_RE.match(t): errs.append(f"{f}: header is not the exact Benjamin Stanley Frohman / Apache 2.0 header")
    print(f"checked {len(fs)} .lean files")
    if errs: die(errs)
    print("all headers match")

def cmd_libs():
    _, libs = toml_libs(); print("\n".join(libs))

def module_of(path):
    return path[:-5].replace("/", ".")

def cmd_audit_gen(outdir):
    os.makedirs(outdir, exist_ok=True)
    built, standalone = {}, []
    for f in tracked():
        olean = os.path.join(".lake", "build", "lib", "lean", f[:-5] + ".olean")
        if os.path.exists(olean): built.setdefault(module_of(f).split(".")[0], []).append(module_of(f))
        else: standalone.append(f)
    open(os.path.join(outdir, "standalone.txt"), "w").write("\n".join(standalone) + ("\n" if standalone else ""))
    for g, mods in sorted(built.items()):
        mods.sort()
        imports = "\n".join(f"import {m}" for m in mods)
        lst = ", ".join(f'"{m}"' for m in mods)
        src = f'''import Lean
{imports}
open Lean

def repoModules : List String := [{lst}]

#eval show CoreM Unit from do
  let env ← getEnv
  let mods : Std.HashSet String := Std.HashSet.ofList repoModules
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    match ci with
    | .thmInfo _ =>
      match env.getModuleIdxFor? n with
      | some i => if mods.contains (env.header.moduleNames[i.toNat]!).toString then names := names.push n
      | none => pure ()
    | _ => pure ()
  let mut st : CollectAxioms.State := {{}}
  for n in names do
    let (_, s') := ((CollectAxioms.collect n).run env).run st
    st := s'
  IO.println s!"AUDIT group={g} modules={{repoModules.length}} theorems={{names.size}}"
  for a in st.axioms do IO.println s!"AUDIT axiom {{a}}"
  IO.println "AUDIT done"
'''
        open(os.path.join(outdir, f"Audit_{g}.lean"), "w").write(src)
        print(f"group {g}: {len(mods)} modules")
    print(f"standalone (no built olean): {len(standalone)}")

def cmd_audit_check(logs):
    errs = []; thms = 0
    for lg in logs:
        t = open(lg, encoding="utf-8", errors="replace").read()
        if "AUDIT done" not in t: errs.append(f"{lg}: audit did not finish")
        if re.search(r"\berror\b", t): errs.append(f"{lg}: contains an error")
        for a in re.findall(r"^AUDIT axiom (\S+)", t, re.M):
            if a not in STD: errs.append(f"{lg}: non-standard axiom {a}")
        for n in re.findall(r"theorems=(\d+)", t): thms += int(n)
        print(lg, re.findall(r"^AUDIT .*", t, re.M))
    print(f"theorems audited: {thms}")
    if thms == 0: errs.append("no theorem audited")
    if errs: die(errs)
    print("RESULT: every theorem of every built module depends only on propext, Classical.choice, Quot.sound")

PAT = re.compile(r'\bsorry\b|\badmit\b|native_decide|^\s*(private\s+|noncomputable\s+|unsafe\s+)*axiom\b|ofReduceBool|sorryAx', re.M)
def cmd_scan(log):
    bad = []; fs = tracked()
    for f in fs:
        for i, line in enumerate(open(f, encoding="utf-8").read().splitlines(), 1):
            if PAT.search(line): bad.append(f"{f}:{i}: {line.strip()}")
    for i, line in enumerate(open(log, encoding="utf-8", errors="replace").read().splitlines(), 1):
        if PAT.search(line) or "declaration uses 'sorry'" in line: bad.append(f"{log}:{i}: {line.strip()}")
    print(f"scanned {len(fs)} .lean files + {log}")
    if bad: die(["FORBIDDEN TOKENS FOUND:"] + bad)
    print("RESULT: 0 occurrences of sorry / admit / native_decide / axiom / ofReduceBool / sorryAx")

if __name__ == "__main__":
    c, a = sys.argv[1], sys.argv[2:]
    {"layout": cmd_layout, "headers": cmd_headers, "libs": cmd_libs}.get(c, lambda: None)() if c in ("layout","headers","libs") else \
    cmd_audit_gen(*a) if c == "audit-gen" else cmd_audit_check(a) if c == "audit-check" else cmd_scan(*a) if c == "scan" else die([__doc__])
