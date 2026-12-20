/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBNcExp

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-- (a + b) mod N = r with a, b, r < N means a + b = r or a + b = r + N. -/
theorem nc_splitB (m : Nat) (a b r : Fin (16 ^ m)) (h : (a.val + b.val) % 16 ^ m = r.val) :
    a.val + b.val = r.val ∨ a.val + b.val = r.val + 16 ^ m := by
  have ha := a.isLt
  have hb := b.isLt
  revert h ha hb
  generalize a.val = A
  generalize b.val = B
  generalize r.val = Rv
  generalize 16 ^ m = N
  intro h ha hb
  by_cases hs : A + B < N
  · rw [Nat.mod_eq_of_lt hs] at h
    exact Or.inl h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inr (by omega)

/-- Collecting the twist powers: z^e1 · ((z^a X)(z^b Y)) ≡ z^(e1 + a + b) · (X Y) (mod p). -/
theorem hprodB (z : Int) (e1 a b : Nat) (X Y : Int) :
    (bPow z e1 * (bPow z a * X * (bPow z b * Y))) % pBBInt = (bPow z (e1 + a + b) * (X * Y)) % pBBInt := by
  have h : (bPow z e1 * bPow z a * bPow z b) % pBBInt = bPow z (e1 + a + b) := by
    rw [bPow_add, bPow_add]
    unfold bMul
    rw [bm_left]
  rw [show bPow z e1 * (bPow z a * X * (bPow z b * Y)) = bPow z e1 * bPow z a * bPow z b * (X * Y) by ac_rfl,
    ← bm_left (bPow z e1 * bPow z a * bPow z b) (X * Y), h]

/-- The per-term identity behind the negacyclic theorem. -/
theorem nc_termB (m : Nat) (hm : m ≤ 6) (r a b : Fin (16 ^ m)) (X Y : Int) :
    (((if a.val + b.val = r.val then (1 : Int) else 0) - (if a.val + b.val = r.val + 16 ^ m then (1 : Int) else 0)) *
        (X * Y)) % pBBInt =
      (bPow (psiB m) (2 * 16 ^ m - r.val) *
        ((if (a.val + b.val) % 16 ^ m = r.val then (1 : Int) else 0) *
          (bPow (psiB m) a.val * X * (bPow (psiB m) b.val * Y)))) % pBBInt := by
  have hr := r.isLt
  have hX := pos16B m
  by_cases h : (a.val + b.val) % 16 ^ m = r.val
  · rw [ite_eq_left h, Int.one_mul, hprodB]
    rcases nc_splitB m a b r h with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (show ¬ (a.val + b.val = r.val + 16 ^ m) by omega),
        show 2 * 16 ^ m - r.val + a.val + b.val = 2 * 16 ^ m by omega, psi_ord2B m hm]
      generalize X * Y = Z
      unfold pBBInt
      omega
    · rw [ite_eq_right (show ¬ (a.val + b.val = r.val) by omega), ite_eq_left h1,
        show 2 * 16 ^ m - r.val + a.val + b.val = 2 * 16 ^ m + 16 ^ m by omega, bPow_add, psi_ord2B m hm, psi_halfB m hm,
        bMul_one_left]
      generalize X * Y = Z
      unfold pBBInt
      omega
  · have h1 : ¬ (a.val + b.val = r.val) := fun e => h (by rw [e, Nat.mod_eq_of_lt hr])
    have h2 : ¬ (a.val + b.val = r.val + 16 ^ m) := fun e => h (by rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hr])
    rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h2, Int.sub_zero, Int.zero_mul, Int.zero_mul, Int.mul_zero,
      Int.zero_emod]

/-- **Negacyclic convolution, every m <= 6**: ncB = psi^(2N - r) · cconvB (twB x) (twB y), for every integer input. -/
theorem nc_thmB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    ncB m x y r = (bPow (psiB m) (2 * 16 ^ m - r.val) * cconvB m (twB m x) (twB m y) r) % pBBInt := by
  unfold ncB cconvB
  rw [bm_inner, ← sumP_mul_leftB]
  apply sumP_mod_congr; intro a
  rw [← sumP_mul_leftB]
  apply sumP_mod_congr; intro b
  exact nc_termB m hm r a b (x a) (y b)

/-! ### Network corollary: twist, forward networks, pointwise product, inverse network, untwist -/

theorem nc_netB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    ncB m x y r = (bPow (psiB m) (2 * 16 ^ m - r.val) * mulNetB m (twB m x) (twB m y) r) % pBBInt := by
  rw [mulNetB_eq_cconvB m hm]
  exact nc_thmB m hm x y r

theorem nc_netLB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    ncB m x y r = (bPow (psiB m) (2 * 16 ^ m - r.val) * mulNetLB m (twB m x) (twB m y) r) % pBBInt := by
  rw [mulNetLB_eq_cconvB m hm]
  exact nc_thmB m hm x y r

theorem nc_netBB256 (x y : Fin (16 ^ 2) → Int) (r : Fin (16 ^ 2)) :
    ncB 2 x y r = (bPow (psiB 2) (2 * 16 ^ 2 - r.val) * mulNetB 2 (twB 2 x) (twB 2 y) r) % pBBInt :=
  nc_netB 2 (by decide) x y r

theorem nc_netBB4096 (x y : Fin (16 ^ 3) → Int) (r : Fin (16 ^ 3)) :
    ncB 3 x y r = (bPow (psiB 3) (2 * 16 ^ 3 - r.val) * mulNetB 3 (twB 3 x) (twB 3 y) r) % pBBInt :=
  nc_netB 3 (by decide) x y r

/-- N = 16^5 = 2^20. -/
theorem nc_netBB2p20 (x y : Fin (16 ^ 5) → Int) (r : Fin (16 ^ 5)) :
    ncB 5 x y r = (bPow (psiB 5) (2 * 16 ^ 5 - r.val) * mulNetB 5 (twB 5 x) (twB 5 y) r) % pBBInt :=
  nc_netB 5 (by decide) x y r

end ZKFieldOMMABBParam
