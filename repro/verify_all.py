#!/usr/bin/env python3
"""Offline hygiene and headline symbol verifier for parametric-circle-ntt-fft-lean4 v1.0.0."""
import pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
lean_files = sorted(list(ROOT.glob("*.lean")) + list((ROOT / "ZKFieldOMMA").glob("*.lean")))
assert len(lean_files) == 45, f"Expected 45 Lean files (incl. Audit.lean), got {len(lean_files)}"

for f in lean_files:
    no_cmt = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-\/", "", f.read_text(encoding="utf-8"), flags=re.S))
    for pat in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bMathlib\b"]:
        assert not re.search(pat, no_cmt), f"Forbidden {pat} in {f.name}"

audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
for sym in ["fftStd_inv", "fftStd_left", "fftUStd_eq", "D256_eq_std", "goodC_std"]:
    assert sym in audit, f"Missing {sym} in Audit.lean"

assert (ROOT / "paper" / "main.pdf").is_file()
assert (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.37.0"
print(f"PASS: verified {len(lean_files)} pure-Init Lean 4.37.0 modules (0 sorry/axiom/native_decide/Mathlib) and paper/main.pdf.")
