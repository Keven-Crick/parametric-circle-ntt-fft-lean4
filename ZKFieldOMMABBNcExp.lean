/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBConvNet

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The twist root, of order 2·16^m -/

def psiB (m : Nat) : Int := sqB (26 - 4 * m) gBB

/-- Spot check (kernel): at m = 1 the twist root squares to the 16-point root (psiB 1 ^ 2 = rootBB 1 = omegaBB). -/
theorem psi_spot : bMul (psiB 1) (psiB 1) = rootBB 1 := by
  decide +kernel

theorem psiB_red (m : Nat) : psiB m % pBBInt = psiB m := sq_redB (26 - 4 * m) gBB gBB_red

theorem psi_powB (m k : Nat) : bPow (psiB m) k = bPow gBB (2 ^ (26 - 4 * m) * k) :=
  sq_powB (26 - 4 * m) gBB gBB_red k

theorem gBB_pow26 : bPow gBB (2 ^ 26) = pBBInt - 1 := by
  have h := sq_powB 26 gBB gBB_red 1
  rw [bPow_one_red _ (sq_redB 26 gBB gBB_red), gBB_sq26, Nat.mul_one] at h
  exact h.symm

theorem psi_ord2B (m : Nat) (hm : m ≤ 6) : bPow (psiB m) (2 * 16 ^ m) = 1 := by
  have h : 2 ^ (26 - 4 * m) * (2 * 2 ^ (4 * m)) = 2 ^ 27 := by
    rw [Nat.mul_comm 2 (2 ^ (4 * m)), ← Nat.pow_succ, ← Nat.pow_add, show 26 - 4 * m + (4 * m + 1) = 27 by omega]
  rw [psi_powB, e16B m, h, gBB_ord]

theorem psi_halfB (m : Nat) (hm : m ≤ 6) : bPow (psiB m) (16 ^ m) = pBBInt - 1 := by
  rw [psi_powB, e16B m, ← Nat.pow_add, show 26 - 4 * m + 4 * m = 26 by omega, gBB_pow26]

theorem psi_twoB (m : Nat) (hm : m ≤ 6) (k : Nat) : bPow (psiB m) (2 * k) = bPow (rootBB m) k := by
  have h : 2 ^ (26 - 4 * m) * (2 * k) = 2 ^ (27 - 4 * m) * k := by
    rw [← Nat.mul_assoc, show 27 - 4 * m = (26 - 4 * m) + 1 by omega, Nat.pow_succ]
  rw [psi_powB, rootBB_pow, h]

/-! ### The lab-defined negacyclic convolution (mod X^N + 1), stated directly as the signed double sum -/

def ncB (m : Nat) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun a => sumP m (fun b =>
    ((if a.val + b.val = r.val then (1 : Int) else 0) - (if a.val + b.val = r.val + 16 ^ m then (1 : Int) else 0)) *
      (x a * y b)))) % pBBInt

/-- The twist x_a -> psi^a x_a. -/
def twB (m : Nat) (x : Fin (16 ^ m) → Int) (a : Fin (16 ^ m)) : Int := bPow (psiB m) a.val * x a

/-! ### Feasibility spot check (kernel): the twist relation at m = 1 on fixed inputs at one output index -/

theorem nc_spot1 : ncB 1 (fun c => (c.val : Int) + 1) (fun c => 2 * (c.val : Int) + 3) ⟨5, by decide⟩ =
    (bPow (psiB 1) (2 * 16 - 5) *
      cconvB 1 (twB 1 (fun c => (c.val : Int) + 1)) (twB 1 (fun c => 2 * (c.val : Int) + 3)) ⟨5, by decide⟩) % pBBInt := by
  decide +kernel

end ZKFieldOMMABBParam
