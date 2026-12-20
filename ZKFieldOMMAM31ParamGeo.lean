/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamIndex
import ZKFieldOMMAM31C4096Defs

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-! ### Row A result, kernel-checked -/

theorem rootP_two_val : rootP 2 = (1977033713, 141956360) := by
  decide +kernel

theorem rootP_three_val : rootP 3 = (1556867790, 330623826) := by
  decide +kernel

/-- The family's 256-point root is NOT the step-1 pick (so level-2 instances are for the family root). -/
theorem rootP_two_ne : rootP 2 ≠ zeta256M31 := by
  decide +kernel

theorem rootP_three_ne : rootP 3 ≠ ZKFieldOMMAM31C4096.zeta4096M31 := by
  decide +kernel

/-! ### Helpers -/

theorem pos16 : ∀ m : Nat, 0 < 16 ^ m := by
  intro m
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)

theorem nat_mulmodP (d a n : Nat) : (d * a) % n = (d % n * a) % n := by
  rw [Nat.mul_mod d a n, Nat.mul_mod (d % n) a n, Nat.mod_mod]

/-- zeta_{m+1}^(16^m) = zetaM31 (the base 16-point root), for m + 1 <= 7. -/
theorem rootP_tower (m : Nat) (hm : m + 1 ≤ 7) : cPowM31 (rootP (m + 1)) (16 ^ m) = zetaM31 := by
  rw [rootP_pow, ← rootP_one, ← cPow_one_red (rootP 1) (rootP_red 1), rootP_pow]
  congr 1
  rw [e16 m, ← Nat.pow_add, Nat.mul_one, show 28 - 4 * (m + 1) + 4 * m = 28 - 4 * 1 by omega]

theorem hBP (m : Nat) (hm : m + 1 ≤ 7) (e n : Nat) :
    cPowM31 (rootP (m + 1)) ((16 ^ m * e * n) % 16 ^ (m + 1)) = cPowM31 zetaM31 ((e * n) % 16) := by
  rw [← z_modP (m + 1) hm (16 ^ m * e * n), ← zM_mod16 (e * n), Nat.mul_assoc,
    cPow_mul (rootP (m + 1)) (16 ^ m) (e * n), rootP_tower m hm]

/-! ### Factorisation of the level-(m+1) geometric sum -/

theorem hptP_re (m : Nat) (hm : m + 1 ≤ 7) (d : Nat) (a : Fin (16 ^ m)) (b : Fin 16) :
    (cPowM31 (rootP (m + 1)) ((d * (idxP m a b).val) % 16 ^ (m + 1))).1 % pM31Int =
      ((cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).1 * (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).1 -
        (cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).2 * (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).2)
        % pM31Int := by
  rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, gsplitP m hm d a.val b.val]
  first
    | exact Int.emod_emod _ _
    | (simp only [cMulM31]; exact Int.emod_emod _ _)

theorem hptP_im (m : Nat) (hm : m + 1 ≤ 7) (d : Nat) (a : Fin (16 ^ m)) (b : Fin 16) :
    (cPowM31 (rootP (m + 1)) ((d * (idxP m a b).val) % 16 ^ (m + 1))).2 % pM31Int =
      ((cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).1 * (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).2 +
        (cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).2 * (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).1)
        % pM31Int := by
  rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, gsplitP m hm d a.val b.val]
  first
    | exact Int.emod_emod _ _
    | (simp only [cMulM31]; exact Int.emod_emod _ _)

theorem geo_factorP_re (m : Nat) (hm : m + 1 ≤ 7) (d : Nat) :
    (sumP (m + 1) (fun k => (cPowM31 (rootP (m + 1)) ((d * k.val) % 16 ^ (m + 1))).1)) % pM31Int =
      (sumP m (fun a => (cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).1) *
          sum16 (fun b => (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).1) -
        sumP m (fun a => (cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).2) *
          sum16 (fun b => (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).2)) % pM31Int := by
  rw [← bilinP_re]
  show (sum16 (fun b => sumP m (fun a =>
    (cPowM31 (rootP (m + 1)) ((d * (idxP m a b).val) % 16 ^ (m + 1))).1))) % pM31Int = _
  apply mod_sum16_congr_c; intro b
  apply sumP_mod_congr; intro a
  exact hptP_re m hm d a b

theorem geo_factorP_im (m : Nat) (hm : m + 1 ≤ 7) (d : Nat) :
    (sumP (m + 1) (fun k => (cPowM31 (rootP (m + 1)) ((d * k.val) % 16 ^ (m + 1))).2)) % pM31Int =
      (sumP m (fun a => (cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).1) *
          sum16 (fun b => (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).2) +
        sumP m (fun a => (cPowM31 (rootP m) ((d * a.val) % 16 ^ m)).2) *
          sum16 (fun b => (cPowM31 (rootP (m + 1)) ((d * b.val) % 16 ^ (m + 1))).1)) % pM31Int := by
  rw [← bilinP_im]
  show (sum16 (fun b => sumP m (fun a =>
    (cPowM31 (rootP (m + 1)) ((d * (idxP m a b).val) % 16 ^ (m + 1))).2))) % pM31Int = _
  apply mod_sum16_congr_c; intro b
  apply sumP_mod_congr; intro a
  exact hptP_im m hm d a b

/-- **Geometric sum at every level** m <= 7: `Σ_k ζ_m^(d k) ≡ 16^m·[d = 0]` (real part), `≡ 0` (imaginary part). -/
theorem geoP : ∀ m : Nat, m ≤ 7 → ∀ d : Nat, d < 16 ^ m →
    (sumP m (fun k => (cPowM31 (rootP m) ((d * k.val) % 16 ^ m)).1)) % pM31Int =
        (if d = 0 then ((16 ^ m : Nat) : Int) else 0) ∧
      (sumP m (fun k => (cPowM31 (rootP m) ((d * k.val) % 16 ^ m)).2)) % pM31Int = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ d hd
    have hd0 : d = 0 := by
      have h1 : (16 : Nat) ^ 0 = 1 := rfl
      omega
    subst hd0
    exact ⟨by decide +kernel, by decide +kernel⟩
  | succ m ih =>
    intro hm d hd
    rw [geo_factorP_re m hm d, geo_factorP_im m hm d]
    have hmm : ∀ a : Nat, (d * a) % 16 ^ m = (d % 16 ^ m * a) % 16 ^ m := fun a => nat_mulmodP d a (16 ^ m)
    simp only [hmm]
    have hA := ih (by omega) (d % 16 ^ m) (Nat.mod_lt _ (pos16 m))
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
      simp only [hBP m hm e]
      have hB : (sum16 (fun n => (cPowM31 zetaM31 ((e * n.val) % 16)).1)) % pM31Int =
            (if e = 0 then 16 else 0) ∧
          (sum16 (fun n => (cPowM31 zetaM31 ((e * n.val) % 16)).2)) % pM31Int = 0 :=
        geo16 ⟨e, he⟩
      have hc := cmul_mod_eval hA.1 hA.2 hB.1 hB.2
      rw [hc.1, hc.2]
      have hX := pos16 m
      have hp1 : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
      have hb7 : 16 ^ (m + 1) ≤ 16 ^ 7 := Nat.pow_le_pow_right (by decide) hm
      have h7 : (16 : Nat) ^ 7 = 268435456 := by decide
      by_cases e0 : e = 0
      · subst e0
        rw [ite_eq_left (rfl : (0 : Nat) = 0), ite_eq_left (Nat.mul_zero (16 ^ m))]
        unfold pM31Int
        revert hX hp1 hb7 h7
        generalize 16 ^ (m + 1) = Y
        generalize 16 ^ m = X
        intro hX hp1 hb7 h7
        omega
      · have hne : ¬ (16 ^ m * e = 0) := by
          intro h
          rcases Nat.mul_eq_zero.mp h with h' | h'
          · omega
          · exact e0 h'
        rw [ite_eq_right e0, ite_eq_right hne]
        unfold pM31Int
        revert hX
        generalize 16 ^ m = X
        intro hX
        omega
    · rw [ite_eq_right h0] at hA
      rw [ite_eq_right (show ¬ (d = 0) by intro h; apply h0; rw [h]; exact Nat.zero_mod _)]
      exact bil_zero _ _ hA.1 hA.2

end ZKFieldOMMAM31Param
