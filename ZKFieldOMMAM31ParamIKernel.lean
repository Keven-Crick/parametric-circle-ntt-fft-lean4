/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamInv

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-! ### (1) The lowered 16-point inverse kernel -/

def iRe16 (r c : Fin 16) : Int := (inv16M31 * (cPowM31 zetaM31 ((16 - (r.val * c.val) % 16) % 16)).1) % pM31Int
def iIm16 (r c : Fin 16) : Int := (inv16M31 * (cPowM31 zetaM31 ((16 - (r.val * c.val) % 16) % 16)).2) % pM31Int

/-- The lowered inverse kernel (four balanced-E2M1 limb matmuls via the base's m31LoweredMatVec16, then folding). -/
def iKernel (yRe yIm : Fin 16 → Int) (r : Fin 16) : Int × Int :=
  (foldM31Canon (m31LoweredMatVec16 iRe16 yRe r - m31LoweredMatVec16 iIm16 yIm r),
   foldM31Canon (m31LoweredMatVec16 iRe16 yIm r + m31LoweredMatVec16 iIm16 yRe r))

theorem i16_bounds : ∀ r c : Fin 16,
    (-pM31Int ≤ iRe16 r c ∧ iRe16 r c ≤ pM31Int) ∧ (-pM31Int ≤ iIm16 r c ∧ iIm16 r c ≤ pM31Int) := by
  decide +kernel

theorem iKernel_exact (yRe yIm : Fin 16 → Int)
    (hRe : ∀ c : Fin 16, -pM31Int ≤ yRe c ∧ yRe c ≤ pM31Int)
    (hIm : ∀ c : Fin 16, -pM31Int ≤ yIm c ∧ yIm c ≤ pM31Int) (r : Fin 16) :
    (iKernel yRe yIm r).1 = (sum16 (fun c => iRe16 r c * yRe c - iIm16 r c * yIm c)) % pM31Int ∧
    (iKernel yRe yIm r).2 = (sum16 (fun c => iRe16 r c * yIm c + iIm16 r c * yRe c)) % pM31Int := by
  have hA : ∀ r c : Fin 16, -pM31Int ≤ iRe16 r c ∧ iRe16 r c ≤ pM31Int := fun r c => (i16_bounds r c).1
  have hB : ∀ r c : Fin 16, -pM31Int ≤ iIm16 r c ∧ iIm16 r c ≤ pM31Int := fun r c => (i16_bounds r c).2
  have e1 := ((m31_radix16_ntt_exact iRe16 yRe hA hRe).2.2.2 r).1
  have e2 := ((m31_radix16_ntt_exact iIm16 yIm hB hIm).2.2.2 r).1
  have e3 := ((m31_radix16_ntt_exact iRe16 yIm hA hIm).2.2.2 r).1
  have e4 := ((m31_radix16_ntt_exact iIm16 yRe hB hRe).2.2.2 r).1
  unfold iKernel
  dsimp only
  rw [(foldM31Canon_exact _).1, (foldM31Canon_exact _).1, e1, e2, e3, e4]
  rw [← Int.sub_emod, ← sum16_sub_c, ← Int.add_emod, ← sum16_add_c]
  exact ⟨rfl, rfl⟩

/-! ### (2) The inverse root family -/

def irootP (m : Nat) : Int × Int := cPowM31 (rootP m) (16 ^ m - 1)

theorem irootP_pow (m e : Nat) : cPowM31 (irootP m) e = cPowM31 (rootP m) ((16 ^ m - 1) * e) :=
  (cPow_mul (rootP m) (16 ^ m - 1) e).symm

theorem irootP_red (m : Nat) : ((irootP m).1 % pM31Int, (irootP m).2 % pM31Int) = irootP m :=
  cPow_red (rootP m) (16 ^ m - 1)

/-- rootP m * irootP m = 1. -/
theorem root_mul_iroot (m : Nat) (hm : m ≤ 7) : cMulM31 (rootP m) (irootP m) = (1, 0) := by
  have hX := pos16 m
  unfold irootP
  rw [← cPow_succ, show 16 ^ m - 1 + 1 = 16 ^ m by omega, rootP_ord m hm]

theorem irootP_ord (m : Nat) (hm : m ≤ 7) : cPowM31 (irootP m) (16 ^ m) = (1, 0) := by
  rw [irootP_pow, Nat.mul_comm, cPow_mul, rootP_ord m hm, cPow_one_base]

theorem irootP_one : irootP 1 = cPowM31 zetaM31 15 := by
  unfold irootP
  rw [rootP_one]
  all_goals rfl

/-- Tower step: irootP (m+1) ^ 16 = irootP m. -/
theorem iroot_step (m : Nat) (hm : m + 1 ≤ 7) : cPowM31 (irootP (m + 1)) 16 = irootP m := by
  have hX := pos16 m
  have hN : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
  rw [irootP_pow]
  unfold irootP
  rw [← root_step m hm, ← cPow_mul]
  have e : (16 ^ (m + 1) - 1) * 16 = 16 ^ (m + 1) * 15 + 16 * (16 ^ m - 1) := by
    rw [hN]
    revert hX
    generalize 16 ^ m = X
    intro hX
    omega
  rw [e, cPow_add, cPow_mul (rootP (m + 1)) (16 ^ (m + 1)) 15, rootP_ord (m + 1) hm, cPow_one_base, cMul_one_left,
    cPow_red]

/-- irootP (m+1) ^ (16^m) = zetaM31 ^ 15 (the base 16-point inverse root). -/
theorem iroot_tower (m : Nat) (hm : m + 1 ≤ 7) : cPowM31 (irootP (m + 1)) (16 ^ m) = cPowM31 zetaM31 15 := by
  have hX := pos16 m
  have hN : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
  rw [irootP_pow, Nat.mul_comm, cPow_mul, rootP_tower m hm, zM_mod16]
  congr 1
  rw [hN]
  revert hX
  generalize 16 ^ m = X
  intro hX
  omega

theorem z_modI (m : Nat) (hm : m ≤ 7) (e : Nat) : cPowM31 (irootP m) e = cPowM31 (irootP m) (e % 16 ^ m) := by
  have hadd : ∀ r : Nat, cPowM31 (irootP m) (16 ^ m + r) = cPowM31 (irootP m) r := fun r => by
    rw [cPow_add, irootP_ord m hm, cMul_one_left, cPow_red]
  have h : ∀ q r : Nat, cPowM31 (irootP m) (16 ^ m * q + r) = cPowM31 (irootP m) r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      rw [show 16 ^ m * (q + 1) + r = 16 ^ m + (16 ^ m * q + r) by rw [Nat.mul_add, Nat.mul_one]; omega, hadd, ih]
  have h2 := h (e / 16 ^ m) (e % 16 ^ m)
  rw [Nat.div_add_mod] at h2
  exact h2

/-! ### (3) The scalar relation -/

theorem invP_succ (m : Nat) (hm : m + 1 ≤ 7) : (inv16M31 * invP m) % pM31Int = invP (m + 1) % pM31Int := by
  unfold invP
  have h27 : inv16M31 = ((2 ^ 27 : Nat) : Int) := by decide +kernel
  rw [h27]
  first
    | rw [← Int.ofNat_mul]
    | rw [← Int.natCast_mul]
  rw [← Nat.pow_add, show 27 + (31 - 4 * m) = 31 + (31 - 4 * (m + 1)) by omega, Nat.pow_add]
  first
    | rw [Int.ofNat_mul]
    | rw [Int.natCast_mul]
  rw [Int.mul_emod, show ((2 ^ 31 : Nat) : Int) % pM31Int = 1 by decide +kernel, Int.one_mul, Int.emod_emod]

/-! ### Spot check (gate kit r1): one inverse-matrix entry against its root power, so an entry mutant dies semantically -/

theorem i16_spot : iRe16 1 1 = (inv16M31 * (cPowM31 zetaM31 15).1) % pM31Int ∧
    iIm16 1 1 = (inv16M31 * (cPowM31 zetaM31 15).2) % pM31Int := by
  decide +kernel

end ZKFieldOMMAM31Param
