/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamInv

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-- Index reversal r -> (16^m - r) mod 16^m. -/
def revP (m : Nat) (r : Fin (16 ^ m)) : Fin (16 ^ m) := ⟨(16 ^ m - r.val) % 16 ^ m, Nat.mod_lt _ (pos16 m)⟩

/-- The lowered inverse network: forward lowered network, index reversal, scalar (16^m)^-1. -/
def invNetP (m : Nat) (yRe yIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int × Int :=
  ((invP m * (netP m yRe yIm (revP m r)).1) % pM31Int, (invP m * (netP m yRe yIm (revP m r)).2) % pM31Int)

theorem rev_entry (m : Nat) (r c : Fin (16 ^ m)) :
    cPowM31 (rootP m) (((revP m r).val * c.val) % 16 ^ m) =
      cPowM31 (rootP m) (((16 ^ m - r.val) * c.val) % 16 ^ m) :=
  congrArg (cPowM31 (rootP m)) (nat_mulmodP (16 ^ m - r.val) c.val (16 ^ m)).symm

/-- **For every m <= 7**, the lowered inverse network computes the level-m stated inverse DFT (every integer input). -/
theorem invNetP_eq_idftP (m : Nat) (hm : m ≤ 7) (yRe yIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    (invNetP m yRe yIm r).1 = idftReP m yRe yIm r ∧ (invNetP m yRe yIm r).2 = idftImP m yRe yIm r := by
  have hn := netP_eq_dftP m hm yRe yIm (revP m r)
  constructor
  · show (invP m * (netP m yRe yIm (revP m r)).1) % pM31Int = idftReP m yRe yIm r
    rw [hn.1]
    unfold dftReP idftReP
    rw [cm_mul_emod_inner, ← sumP_mul_left]
    apply sumP_mod_congr; intro c
    unfold inttReP inttImP nttReP nttImP
    rw [scalP_re, cm_mul_emod_inner, rev_entry m r c]
  · show (invP m * (netP m yRe yIm (revP m r)).2) % pM31Int = idftImP m yRe yIm r
    rw [hn.2]
    unfold dftImP idftImP
    rw [cm_mul_emod_inner, ← sumP_mul_left]
    apply sumP_mod_congr; intro c
    unfold inttReP inttImP nttReP nttImP
    rw [scalP_im, cm_mul_emod_inner, rev_entry m r c]

/-- **Fully lowered round trip, every m <= 7**: the lowered inverse network undoes the lowered forward network on every
    canonical complex input. -/
theorem lowered_roundtripP (m : Nat) (hm : m ≤ 7) (xRe xIm : Fin (16 ^ m) → Int)
    (hRe : ∀ c : Fin (16 ^ m), 0 ≤ xRe c ∧ xRe c < pM31Int)
    (hIm : ∀ c : Fin (16 ^ m), 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ m)) :
    (invNetP m (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i).1 = xRe i ∧
    (invNetP m (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i).2 = xIm i := by
  have h1 := invNetP_eq_idftP m hm (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i
  have h2 := netP_roundtrip m hm xRe xIm hRe hIm i
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem lowered_roundtrip256P (xRe xIm : Fin (16 ^ 2) → Int)
    (hRe : ∀ c, 0 ≤ xRe c ∧ xRe c < pM31Int) (hIm : ∀ c, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ 2)) :
    (invNetP 2 (fun k => (netP 2 xRe xIm k).1) (fun k => (netP 2 xRe xIm k).2) i).1 = xRe i ∧
    (invNetP 2 (fun k => (netP 2 xRe xIm k).1) (fun k => (netP 2 xRe xIm k).2) i).2 = xIm i :=
  lowered_roundtripP 2 (by decide) xRe xIm hRe hIm i

theorem lowered_roundtrip4096P (xRe xIm : Fin (16 ^ 3) → Int)
    (hRe : ∀ c, 0 ≤ xRe c ∧ xRe c < pM31Int) (hIm : ∀ c, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ 3)) :
    (invNetP 3 (fun k => (netP 3 xRe xIm k).1) (fun k => (netP 3 xRe xIm k).2) i).1 = xRe i ∧
    (invNetP 3 (fun k => (netP 3 xRe xIm k).1) (fun k => (netP 3 xRe xIm k).2) i).2 = xIm i :=
  lowered_roundtripP 3 (by decide) xRe xIm hRe hIm i

/-- N = 16^5 = 2^20. -/
theorem lowered_roundtrip2p20P (xRe xIm : Fin (16 ^ 5) → Int)
    (hRe : ∀ c, 0 ≤ xRe c ∧ xRe c < pM31Int) (hIm : ∀ c, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ 5)) :
    (invNetP 5 (fun k => (netP 5 xRe xIm k).1) (fun k => (netP 5 xRe xIm k).2) i).1 = xRe i ∧
    (invNetP 5 (fun k => (netP 5 xRe xIm k).1) (fun k => (netP 5 xRe xIm k).2) i).2 = xIm i :=
  lowered_roundtripP 5 (by decide) xRe xIm hRe hIm i

end ZKFieldOMMAM31Param
