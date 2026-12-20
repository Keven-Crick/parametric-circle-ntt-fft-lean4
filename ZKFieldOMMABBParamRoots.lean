/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABB256InvDefs

namespace ZKFieldOMMABBParam

open ZKFieldOMMA

/-! ### Scalar arithmetic mod p_BB -/

def bMul (a b : Int) : Int := (a * b) % pBBInt

def bPow (z : Int) : Nat → Int
  | 0 => 1
  | n + 1 => bMul z (bPow z n)

/-- n successive squarings (accumulator form). -/
def sqB : Nat → Int → Int
  | 0, z => z
  | n + 1, z => sqB n (bMul z z)

theorem bm_inner (a s : Int) : (a * (s % pBBInt)) % pBBInt = (a * s) % pBBInt := by
  rw [Int.mul_emod a (s % pBBInt) pBBInt, Int.emod_emod, ← Int.mul_emod a s pBBInt]

theorem bm_left (a b : Int) : (a % pBBInt * b) % pBBInt = (a * b) % pBBInt := by
  rw [Int.mul_emod (a % pBBInt) b pBBInt, Int.emod_emod, ← Int.mul_emod a b pBBInt]

theorem bMul_comm (a b : Int) : bMul a b = bMul b a := by
  unfold bMul; rw [Int.mul_comm]

theorem bMul_assoc (a b c : Int) : bMul a (bMul b c) = bMul (bMul a b) c := by
  unfold bMul; rw [bm_inner, bm_left, Int.mul_assoc]

theorem bMul_one_left (x : Int) : bMul 1 x = x % pBBInt := by
  unfold bMul; rw [Int.one_mul]

theorem bMul_one_right (x : Int) : bMul x 1 = x % pBBInt := by
  unfold bMul; rw [Int.mul_one]

theorem red_bMul (a b : Int) : bMul a b % pBBInt = bMul a b := by
  unfold bMul; exact Int.emod_emod _ _

theorem bPow_zero (z : Int) : bPow z 0 = 1 := rfl

theorem bPow_succ (z : Int) (n : Nat) : bPow z (n + 1) = bMul z (bPow z n) := rfl

theorem bPow_red (z : Int) (m : Nat) : bPow z m % pBBInt = bPow z m := by
  cases m with
  | zero =>
    show (1 : Int) % pBBInt = 1
    decide +kernel
  | succ n => exact red_bMul z (bPow z n)

theorem bPow_add (z : Int) (m n : Nat) : bPow z (m + n) = bMul (bPow z m) (bPow z n) := by
  induction n with
  | zero => rw [Nat.add_zero, bPow_zero, bMul_one_right, bPow_red]
  | succ n ih =>
    rw [← Nat.add_assoc, bPow_succ z (m + n), ih, bPow_succ z n, bMul_assoc z, bMul_comm z (bPow z m),
      ← bMul_assoc]

theorem bPow_mul (z : Int) (m n : Nat) : bPow z (m * n) = bPow (bPow z m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, bPow_zero, bPow_zero]
  | succ n ih =>
    rw [show m * (n + 1) = m * n + m by rw [Nat.mul_add, Nat.mul_one], bPow_add z (m * n) m, ih,
      bPow_succ (bPow z m) n]
    exact bMul_comm _ _

theorem bPow_one_base : ∀ n : Nat, bPow 1 n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show bMul 1 (bPow 1 n) = 1
    rw [ih]
    decide +kernel

theorem bPow_one_red (x : Int) (hx : x % pBBInt = x) : bPow x 1 = x := by
  show bMul x (bPow x 0) = x
  rw [bPow_zero, bMul_one_right, hx]

theorem sq_eq_pow2B (z : Int) (hz : z % pBBInt = z) : bMul z z = bPow z 2 := by
  show bMul z z = bMul z (bMul z (bPow z 0))
  rw [bPow_zero, bMul_one_right, hz]

theorem sq_redB : ∀ (n : Nat) (z : Int), z % pBBInt = z → sqB n z % pBBInt = sqB n z := by
  intro n
  induction n with
  | zero => intro z hz; exact hz
  | succ n ih => intro z _; exact ih (bMul z z) (red_bMul z z)

theorem sq_powB : ∀ (n : Nat) (z : Int), z % pBBInt = z →
    ∀ k : Nat, bPow (sqB n z) k = bPow z (2 ^ n * k) := by
  intro n
  induction n with
  | zero =>
    intro z _ k
    show bPow z k = bPow z (2 ^ 0 * k)
    rw [Nat.pow_zero, Nat.one_mul]
  | succ n ih =>
    intro z hz k
    show bPow (sqB n (bMul z z)) k = bPow z (2 ^ (n + 1) * k)
    rw [ih (bMul z z) (red_bMul z z) k, sq_eq_pow2B z hz, ← bPow_mul, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2,
      Nat.mul_assoc]

/-! ### The root family and its closed facts (at most 27 squarings) -/

/-- 31^15, of order 2^27 (p_BB - 1 = 15 * 2^27; 31 is a primitive root). -/
def gBB : Int := bPow 31 15

/-- The family root of order 16^m (m <= 6). -/
def rootBB (m : Nat) : Int := sqB (27 - 4 * m) gBB

theorem gBB_red : gBB % pBBInt = gBB := by
  decide +kernel

theorem gBB_sq27 : sqB 27 gBB = 1 := by
  decide +kernel

theorem gBB_sq26 : sqB 26 gBB = pBBInt - 1 := by
  decide +kernel

/-- Cross-tie to the base: the family's 16-point root IS the base's omegaBB = 31^((p_BB - 1)/16). -/
theorem rootBB_one : rootBB 1 = omegaBB := by
  decide +kernel

/-- Cross-tie to the gated BB256 rows: the family's 256-point root IS omega256 = 31^((p_BB - 1)/256)
    in the 256-point BabyBear companion, so the parametric family provably extends them. -/
theorem rootBB_two : rootBB 2 = ZKFieldOMMABB256Inv.omega256 := by
  decide +kernel

theorem rootBB_red (m : Nat) : rootBB m % pBBInt = rootBB m := sq_redB (27 - 4 * m) gBB gBB_red

theorem rootBB_pow (m k : Nat) : bPow (rootBB m) k = bPow gBB (2 ^ (27 - 4 * m) * k) :=
  sq_powB (27 - 4 * m) gBB gBB_red k

theorem gBB_ord : bPow gBB (2 ^ 27) = 1 := by
  have h := sq_powB 27 gBB gBB_red 1
  rw [bPow_one_red _ (sq_redB 27 gBB gBB_red), gBB_sq27, Nat.mul_one] at h
  exact h.symm

theorem e16B (m : Nat) : 16 ^ m = 2 ^ (4 * m) := (Nat.pow_mul 2 4 m).symm

theorem rootBB_ord (m : Nat) (hm : m ≤ 6) : bPow (rootBB m) (16 ^ m) = 1 := by
  rw [rootBB_pow, e16B m, ← Nat.pow_add, show 27 - 4 * m + 4 * m = 27 by omega, gBB_ord]

theorem root_stepB (m : Nat) (hm : m + 1 ≤ 6) : bPow (rootBB (m + 1)) 16 = rootBB m := by
  rw [rootBB_pow, ← bPow_one_red (rootBB m) (rootBB_red m), rootBB_pow]
  congr 1
  have h : 27 - 4 * m = (27 - 4 * (m + 1)) + 4 := by omega
  rw [h, Nat.pow_add, Nat.mul_one]
  all_goals rfl

/-- rootBB (m+1) ^ (16^m) = omegaBB, the base's 16-point root. -/
theorem rootBB_tower (m : Nat) (hm : m + 1 ≤ 6) : bPow (rootBB (m + 1)) (16 ^ m) = omegaBB := by
  rw [rootBB_pow, ← rootBB_one, ← bPow_one_red (rootBB 1) (rootBB_red 1), rootBB_pow]
  congr 1
  rw [e16B m, ← Nat.pow_add, Nat.mul_one, show 27 - 4 * (m + 1) + 4 * m = 27 - 4 * 1 by omega]

theorem z_modB (m : Nat) (hm : m ≤ 6) (e : Nat) : bPow (rootBB m) e = bPow (rootBB m) (e % 16 ^ m) := by
  have hadd : ∀ r : Nat, bPow (rootBB m) (16 ^ m + r) = bPow (rootBB m) r := fun r => by
    rw [bPow_add, rootBB_ord m hm, bMul_one_left, bPow_red]
  have h : ∀ q r : Nat, bPow (rootBB m) (16 ^ m * q + r) = bPow (rootBB m) r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      rw [show 16 ^ m * (q + 1) + r = 16 ^ m + (16 ^ m * q + r) by rw [Nat.mul_add, Nat.mul_one]; omega, hadd, ih]
  have h2 := h (e / 16 ^ m) (e % 16 ^ m)
  rw [Nat.div_add_mod] at h2
  exact h2

/-! ### The scale invBB m = inv16BB^m = (16^m)^-1 mod p_BB -/

def invBB : Nat → Int
  | 0 => 1
  | m + 1 => bMul inv16BB (invBB m)

/-- Spot check (kernel): the level-2 scale is the gated BB256 inverse constant inv256 = 256^(p_BB - 2). -/
theorem invBB_spot : invBB 2 = ZKFieldOMMABB256Inv.inv256 := by
  decide +kernel

theorem invBB_ok : ∀ m : Nat, (((16 ^ m : Nat) : Int) * invBB m) % pBBInt = 1 := by
  intro m
  induction m with
  | zero =>
    show (((16 ^ 0 : Nat) : Int) * 1) % pBBInt = 1
    decide +kernel
  | succ m ih =>
    show (((16 ^ (m + 1) : Nat) : Int) * ((inv16BB * invBB m) % pBBInt)) % pBBInt = 1
    rw [bm_inner, Nat.pow_succ]
    first
      | rw [Int.ofNat_mul]
      | rw [Int.natCast_mul]
    have e : ((16 ^ m : Nat) : Int) * ((16 : Nat) : Int) * (inv16BB * invBB m) =
        (((16 : Nat) : Int) * inv16BB) * (((16 ^ m : Nat) : Int) * invBB m) := by
      ac_rfl
    have h16 : (((16 : Nat) : Int) * inv16BB) % pBBInt = 1 := by decide +kernel
    rw [e, Int.mul_emod, h16, ih]
    decide +kernel

end ZKFieldOMMABBParam
