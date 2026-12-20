/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamIndex
import ZKFieldOMMABBParamRoots

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Helpers -/

theorem pos16B : ∀ m : Nat, 0 < 16 ^ m := by
  intro m
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)

theorem nat_mulmodB (d a n : Nat) : (d * a) % n = (d % n * a) % n := by
  rw [Nat.mul_mod d a n, Nat.mul_mod (d % n) a n, Nat.mod_mod]

theorem mul_mod_evalB {x y a b p : Int} (h1 : x % p = a) (h2 : y % p = b) : (x * y) % p = (a * b) % p := by
  rw [Int.mul_emod x y p, h1, h2]

theorem mul_zeroB {x p : Int} (y : Int) (h : x % p = 0) : (x * y) % p = 0 := by
  rw [Int.mul_emod, h, Int.zero_mul, Int.zero_emod]

/-- Powers of the base root reduce mod 16. -/
theorem zO_mod16 (e : Nat) : bPow omegaBB e = bPow omegaBB (e % 16) := by
  have h := z_modB 1 (by decide) e
  rw [rootBB_one, Nat.pow_one] at h
  exact h

/-! ### The 16-point geometric sum at omegaBB (16 x 16 scalar terms, kernel case check) -/

theorem geo16B : ∀ e : Fin 16,
    (sum16 (fun n => bPow omegaBB ((e.val * n.val) % 16))) % pBBInt = (if e.val = 0 then 16 else 0) := by
  decide +kernel

/-! ### Pointwise radix-16 split of one geometric term, at every level -/

theorem gsplitB (m : Nat) (hm : m + 1 ≤ 6) (d a b : Nat) :
    bPow (rootBB (m + 1)) ((d * (16 * a + b)) % 16 ^ (m + 1)) =
      bMul (bPow (rootBB m) ((d * a) % 16 ^ m)) (bPow (rootBB (m + 1)) ((d * b) % 16 ^ (m + 1))) := by
  rw [← z_modB (m + 1) hm (d * (16 * a + b)), ← z_modB m (by omega) (d * a), ← z_modB (m + 1) hm (d * b),
    show d * (16 * a + b) = 16 * (d * a) + d * b by rw [Nat.mul_add, Nat.mul_left_comm],
    bPow_add (rootBB (m + 1)) (16 * (d * a)) (d * b), bPow_mul (rootBB (m + 1)) 16 (d * a), root_stepB m hm]

theorem hBB (m : Nat) (hm : m + 1 ≤ 6) (e n : Nat) :
    bPow (rootBB (m + 1)) ((16 ^ m * e * n) % 16 ^ (m + 1)) = bPow omegaBB ((e * n) % 16) := by
  rw [← z_modB (m + 1) hm (16 ^ m * e * n), ← zO_mod16 (e * n), Nat.mul_assoc,
    bPow_mul (rootBB (m + 1)) (16 ^ m) (e * n), rootBB_tower m hm]

theorem hptB (m : Nat) (hm : m + 1 ≤ 6) (d : Nat) (a : Fin (16 ^ m)) (b : Fin 16) :
    (bPow (rootBB (m + 1)) ((d * (idxP m a b).val) % 16 ^ (m + 1))) % pBBInt =
      (bPow (rootBB m) ((d * a.val) % 16 ^ m) * bPow (rootBB (m + 1)) ((d * b.val) % 16 ^ (m + 1))) % pBBInt := by
  rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, gsplitB m hm d a.val b.val]
  first
    | exact red_bMul _ _
    | (unfold bMul; exact Int.emod_emod _ _)

/-- Product of a level-m sum and a 16-point sum (exact integer identity). -/
theorem bilinB (m : Nat) (a1 : Fin (16 ^ m) → Int) (b1 : Fin 16 → Int) :
    sum16 (fun b => sumP m (fun a => a1 a * b1 b)) = sumP m a1 * sum16 b1 := by
  rw [← sum16_mul_left_c]
  exact sum16_congr_c (fun b => sumP_mul_right m a1 (b1 b))

/-! ### Factorisation of the level-(m+1) geometric sum -/

theorem geo_factorB (m : Nat) (hm : m + 1 ≤ 6) (d : Nat) :
    (sumP (m + 1) (fun k => bPow (rootBB (m + 1)) ((d * k.val) % 16 ^ (m + 1)))) % pBBInt =
      (sumP m (fun a => bPow (rootBB m) ((d * a.val) % 16 ^ m)) *
        sum16 (fun b => bPow (rootBB (m + 1)) ((d * b.val) % 16 ^ (m + 1)))) % pBBInt := by
  rw [← bilinB]
  show (sum16 (fun b => sumP m (fun a =>
    bPow (rootBB (m + 1)) ((d * (idxP m a b).val) % 16 ^ (m + 1))))) % pBBInt = _
  apply mod_sum16_congr_c; intro b
  apply sumP_mod_congr; intro a
  exact hptB m hm d a b

/-- **Geometric sum at every level** m <= 6: `Σ_k rootBB(m)^(d k) ≡ 16^m·[d = 0]` (mod p_BB), for d < 16^m. -/
theorem geoB : ∀ m : Nat, m ≤ 6 → ∀ d : Nat, d < 16 ^ m →
    (sumP m (fun k => bPow (rootBB m) ((d * k.val) % 16 ^ m))) % pBBInt =
      (if d = 0 then ((16 ^ m : Nat) : Int) else 0) := by
  intro m
  induction m with
  | zero =>
    intro _ d hd
    have hd0 : d = 0 := by
      have h1 : (16 : Nat) ^ 0 = 1 := rfl
      omega
    subst hd0
    decide +kernel
  | succ m ih =>
    intro hm d hd
    rw [geo_factorB m hm d]
    have hmm : ∀ a : Nat, (d * a) % 16 ^ m = (d % 16 ^ m * a) % 16 ^ m := fun a => nat_mulmodB d a (16 ^ m)
    simp only [hmm]
    have hA := ih (by omega) (d % 16 ^ m) (Nat.mod_lt _ (pos16B m))
    by_cases h0 : d % 16 ^ m = 0
    · rw [ite_eq_left h0] at hA
      have hde : 16 ^ m * (d / 16 ^ m) = d := by
        have h := Nat.div_add_mod d (16 ^ m)
        rw [h0, Nat.add_zero] at h
        exact h
      obtain ⟨e, rfl⟩ : ∃ e, d = 16 ^ m * e := ⟨d / 16 ^ m, hde.symm⟩
      have hlt : 16 ^ m * e < 16 ^ m * 16 := Nat.lt_of_lt_of_eq hd (Nat.pow_succ 16 m)
      have he : e < 16 := by
        first
          | exact Nat.lt_of_mul_lt_mul_left hlt
          | exact Nat.lt_of_mul_lt_mul_left _ hlt
          | exact Nat.lt_of_not_le (fun hc => absurd hlt (Nat.not_lt.mpr (Nat.mul_le_mul_left (16 ^ m) hc)))
      simp only [hBB m hm e]
      have hB : (sum16 (fun n => bPow omegaBB ((e * n.val) % 16))) % pBBInt = (if e = 0 then 16 else 0) :=
        geo16B ⟨e, he⟩
      rw [mul_mod_evalB hA hB]
      have hX := pos16B m
      have hp1 : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
      have hb6 : 16 ^ (m + 1) ≤ 16 ^ 6 := Nat.pow_le_pow_right (by decide) hm
      have h6 : (16 : Nat) ^ 6 = 16777216 := by decide
      by_cases e0 : e = 0
      · subst e0
        rw [ite_eq_left (rfl : (0 : Nat) = 0), ite_eq_left (Nat.mul_zero (16 ^ m))]
        unfold pBBInt
        revert hX hp1 hb6 h6
        generalize 16 ^ (m + 1) = Y
        generalize 16 ^ m = X
        intro hX hp1 hb6 h6
        omega
      · have hne : ¬ (16 ^ m * e = 0) := by
          intro h
          rcases Nat.mul_eq_zero.mp h with h' | h'
          · omega
          · exact e0 h'
        rw [ite_eq_right e0, ite_eq_right hne]
        unfold pBBInt
        revert hX
        generalize 16 ^ m = X
        intro hX
        omega
    · rw [ite_eq_right h0] at hA
      rw [ite_eq_right (show ¬ (d = 0) by intro h; apply h0; rw [h]; exact Nat.zero_mod _)]
      exact mul_zeroB _ hA

/-! ### Instances (kernel-checked): the general theorem at the cross-tied levels -/

theorem geoB_two (d : Nat) (hd : d < 256) :
    (sumP 2 (fun k => bPow (rootBB 2) ((d * k.val) % 16 ^ 2))) % pBBInt = (if d = 0 then ((16 ^ 2 : Nat) : Int) else 0) :=
  geoB 2 (by decide) d hd

end ZKFieldOMMABBParam
