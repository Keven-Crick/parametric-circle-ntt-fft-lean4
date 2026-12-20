/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBParamGeo

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Local helpers -/

theorem emodB_bounds (s : Int) : -pBBInt ≤ s % pBBInt ∧ s % pBBInt ≤ pBBInt := by
  have hp : (0 : Int) < pBBInt := by decide
  have h0 := Int.emod_nonneg s (by decide : pBBInt ≠ 0)
  have h1 := Int.emod_lt_of_pos s hp
  constructor <;> omega

/-- The base's modPowInt at p_BB is the probe-1 scalar power. -/
theorem modPow_eqB (z : Int) : ∀ n : Nat, modPowInt z n pBBInt = bPow z n := by
  intro n
  induction n with
  | zero =>
    show (1 : Int) % pBBInt = 1
    decide +kernel
  | succ n ih =>
    show (z * modPowInt z n pBBInt) % pBBInt = bMul z (bPow z n)
    rw [ih]
    rfl

theorem nttMat_eqB (r c : Fin 16) : nttMatBB r c = bPow omegaBB ((r.val * c.val) % 16) := by
  unfold nttMatBB
  exact modPow_eqB _ _

theorem sumP_mul_leftB : ∀ (m : Nat) (c : Int) (f : Fin (16 ^ m) → Int),
    sumP m (fun k => c * f k) = c * sumP m f := by
  intro m
  induction m with
  | zero => intro c f; rfl
  | succ m ih =>
    intro c f
    show sum16 (fun b => sumP m (fun a => c * f (idxP m a b))) = c * sum16 (fun b => sumP m (fun a => f (idxP m a b)))
    rw [← sum16_mul_left_c]
    exact sum16_congr_c (fun b => ih c _)

theorem mod3B (X T Y z : Int) : (bMul (bMul X T) Y * z) % pBBInt = (X * T * Y * z) % pBBInt := by
  unfold bMul
  rw [bm_left ((X * T) % pBBInt * Y) z, Int.mul_assoc ((X * T) % pBBInt) Y z, bm_left (X * T) (Y * z),
    ← Int.mul_assoc (X * T) Y z]

/-! ### The level-m stated NTT -/

def nttB (m : Nat) (r c : Fin (16 ^ m)) : Int := bPow (rootBB m) ((r.val * c.val) % 16 ^ m)

def dftB (m : Nat) (x : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun c => nttB m r c * x c)) % pBBInt

/-! ### The depth-m network -/

/-- Output digits of k = 16^m k2 + k1 at level m + 1. -/
def loQB (m : Nat) (k : Fin (16 ^ (m + 1))) : Fin (16 ^ m) := ⟨k.val % 16 ^ m, Nat.mod_lt _ (pos16B m)⟩
def hiQB (m : Nat) (k : Fin (16 ^ (m + 1))) : Fin 16 :=
  ⟨k.val / 16 ^ m, by
    first
      | exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.pow_succ 16 m))
      | exact (Nat.div_lt_iff_lt_mul (pos16B m)).2 (Nat.lt_of_lt_of_eq k.isLt ((Nat.pow_succ 16 m).trans (Nat.mul_comm _ _)))⟩

/-- Inter-stage twiddle rootBB(m+1)^(k1 b). -/
def twidB (m : Nat) (k1 : Fin (16 ^ m)) (b : Fin 16) : Int :=
  bPow (rootBB (m + 1)) ((k1.val * b.val) % 16 ^ (m + 1))

/-- The lab-defined depth-m radix-16 network over BabyBear (butterflies: the base's lowered 16-point kernel). -/
def netB : (m : Nat) → (Fin (16 ^ m) → Int) → Fin (16 ^ m) → Int
  | 0, x, _ => x ⟨0, by decide⟩ % pBBInt
  | m + 1, x, k =>
    babybearLoweredMatVec16 nttMatBB
      (fun b => bMul (twidB m (loQB m k) b) (netB m (fun a => x (idxP m a b)) (loQB m k)))
      (hiQB m k)

def stageB (m : Nat) (x : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) : Int :=
  bMul (twidB m k1 b) (netB m (fun a => x (idxP m a b)) k1)

theorem netB_succ (m : Nat) (x : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    netB (m + 1) x k = babybearLoweredMatVec16 nttMatBB (fun b => stageB m x b (loQB m k)) (hiQB m k) := rfl

theorem stageB_bounds (m : Nat) (x : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) :
    -pBBInt ≤ stageB m x b k1 ∧ stageB m x b k1 ≤ pBBInt := by
  first
    | (unfold stageB bMul; exact emodB_bounds _)
    | exact emodB_bounds _

theorem nttMatBB_bounds (r c : Fin 16) : -pBBInt ≤ nttMatBB r c ∧ nttMatBB r c ≤ pBBInt := by
  obtain ⟨h0, h1, -, -⟩ := babybear_primitive_root16_and_orthogonality.2.2.2.1 r c
  constructor <;> omega

theorem stageC_eqB (m : Nat) (x : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    netB (m + 1) x k = (sum16 (fun b => nttMatBB (hiQB m k) b * stageB m x b (loQB m k))) % pBBInt := by
  rw [netB_succ]
  exact ((babybear_radix16_ntt_exact nttMatBB (fun b => stageB m x b (loQB m k)) nttMatBB_bounds
    (fun c => stageB_bounds m x c (loQB m k))).2.2.1 (hiQB m k)).1

/-! ### Exponent bookkeeping at level m + 1 (no reduction modulo a non-literal is ever needed) -/

theorem eB (m K1 K2 A B : Nat) :
    (16 ^ m * K2 + K1) * (16 * A + B) = 16 ^ (m + 1) * (K2 * A) + 16 ^ m * (K2 * B) + (16 * (K1 * A) + K1 * B) := by
  rw [Nat.add_mul (16 ^ m * K2) K1 (16 * A + B), Nat.mul_add (16 ^ m * K2) (16 * A) B, Nat.mul_add K1 (16 * A) B,
    Nat.mul_assoc (16 ^ m) K2 (16 * A), Nat.mul_left_comm K2 16 A, ← Nat.mul_assoc (16 ^ m) 16 (K2 * A), ← Nat.pow_succ,
    Nat.mul_assoc (16 ^ m) K2 B, Nat.mul_left_comm K1 16 A]

theorem net_twiddleB (m : Nat) (hm : m + 1 ≤ 6) (K1 K2 A B : Nat) :
    bPow (rootBB (m + 1)) (((16 ^ m * K2 + K1) * (16 * A + B)) % 16 ^ (m + 1)) =
      bMul (bMul (bPow omegaBB ((K2 * B) % 16)) (bPow (rootBB (m + 1)) ((K1 * B) % 16 ^ (m + 1))))
        (bPow (rootBB m) ((K1 * A) % 16 ^ m)) := by
  rw [← z_modB (m + 1) hm ((16 ^ m * K2 + K1) * (16 * A + B)), eB,
    bPow_add (rootBB (m + 1)) (16 ^ (m + 1) * (K2 * A) + 16 ^ m * (K2 * B)) (16 * (K1 * A) + K1 * B),
    bPow_add (rootBB (m + 1)) (16 ^ (m + 1) * (K2 * A)) (16 ^ m * (K2 * B)),
    bPow_mul (rootBB (m + 1)) (16 ^ (m + 1)) (K2 * A), rootBB_ord (m + 1) hm, bPow_one_base, bMul_one_left, bPow_red,
    ← zO_mod16 (K2 * B), ← z_modB (m + 1) hm (K1 * B), ← z_modB m (by omega) (K1 * A),
    ← rootBB_tower m hm, ← bPow_mul (rootBB (m + 1)) (16 ^ m) (K2 * B), ← root_stepB m hm,
    ← bPow_mul (rootBB (m + 1)) 16 (K1 * A), bPow_add (rootBB (m + 1)) (16 * (K1 * A)) (K1 * B), ← bMul_assoc,
    bMul_comm (bPow (rootBB (m + 1)) (K1 * B))]

/-! ### Unreduced coefficient bookkeeping -/

def fB (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) (a : Fin (16 ^ m)) : Int :=
  nttMatBB k2 b * twidB m k1 b * nttB m k1 a

theorem term2B (m : Nat) (hA : ∀ (y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)), netB m y r = dftB m y r)
    (x : Fin (16 ^ (m + 1)) → Int) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) :
    (nttMatBB k2 b * stageB m x b k1) % pBBInt =
      (sumP m (fun a => fB m k1 k2 b a * x (idxP m a b))) % pBBInt := by
  show (nttMatBB k2 b * ((twidB m k1 b * netB m (fun a => x (idxP m a b)) k1) % pBBInt)) % pBBInt = _
  rw [bm_inner, hA (fun a => x (idxP m a b)) k1]
  unfold dftB
  rw [← Int.mul_assoc, bm_inner, ← sumP_mul_leftB]
  exact congrArg (· % pBBInt) (sumP_congr _ _ _
    (fun a => (Int.mul_assoc (nttMatBB k2 b * twidB m k1 b) (nttB m k1 a) (x (idxP m a b))).symm))

theorem term1B (m : Nat) (hm : m + 1 ≤ 6) (x : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1)))
    (a : Fin (16 ^ m)) (b : Fin 16) :
    (fB m (loQB m k) (hiQB m k) b a * x (idxP m a b)) % pBBInt =
      (nttB (m + 1) k (idxP m a b) * x (idxP m a b)) % pBBInt := by
  have hkv : k.val = 16 ^ m * (hiQB m k).val + (loQB m k).val := (Nat.div_add_mod k.val (16 ^ m)).symm
  have hD : bPow (rootBB (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1)) =
      bMul (bMul (bPow omegaBB (((hiQB m k).val * b.val) % 16)) (twidB m (loQB m k) b))
        (bPow (rootBB m) (((loQB m k).val * a.val) % 16 ^ m)) := by
    rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, hkv]
    exact net_twiddleB m hm _ _ _ _
  unfold fB nttB
  rw [hD, mod3B, nttMat_eqB (hiQB m k) b]

/-! ### Network = stated NTT, at every level -/

/-- **For every m <= 6**, the depth-m network over BabyBear built from the base's lowered 16-point kernel computes the
    level-m stated NTT exactly, for every integer input (by induction on m). -/
theorem netB_eq_dftB : ∀ m : Nat, m ≤ 6 → ∀ (x : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)),
    netB m x k = dftB m x k := by
  intro m
  induction m with
  | zero =>
    intro _ x k
    first
      | simp only [netB, dftB, sumP, nttB, Nat.mul_zero, Nat.zero_mod, bPow_zero, Int.one_mul]
      | simp [netB, dftB, sumP, nttB, bPow_zero]
  | succ m ih =>
    intro hm x k
    have hA := ih (by omega)
    unfold dftB
    rw [stageC_eqB m x k]
    apply mod_sum16_congr_c; intro b
    rw [term2B m hA x (loQB m k) (hiQB m k) b]
    apply sumP_mod_congr; intro a
    exact term1B m hm x k a b

/-! ### Instances by specialisation (no per-N compute) -/

theorem netBB256_eq_dft (x : Fin (16 ^ 2) → Int) (k : Fin (16 ^ 2)) : netB 2 x k = dftB 2 x k :=
  netB_eq_dftB 2 (by decide) x k

theorem netBB4096_eq_dft (x : Fin (16 ^ 3) → Int) (k : Fin (16 ^ 3)) : netB 3 x k = dftB 3 x k :=
  netB_eq_dftB 3 (by decide) x k

/-- N = 16^5 = 2^20. -/
theorem netBB2p20_eq_dft (x : Fin (16 ^ 5) → Int) (k : Fin (16 ^ 5)) : netB 5 x k = dftB 5 x k :=
  netB_eq_dftB 5 (by decide) x k

end ZKFieldOMMABBParam
