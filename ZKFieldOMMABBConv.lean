/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBConvExp

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The indicator: (a + b + N - r) mod N = 0 iff (a + b) mod N = r -/

theorem ind_modB (N t r : Nat) (ht : t < N) (hr : r < N) : (t + N - r) % N = 0 ↔ t = r := by
  by_cases h : r ≤ t
  · have e : t + N - r = (t - r) + N := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t - r < N)]
    constructor <;> intro h' <;> omega
  · have e : (t + N - r) % N = t + N - r := Nat.mod_eq_of_lt (by omega)
    rw [e]
    constructor <;> intro h' <;> omega

theorem ind_eqB (m : Nat) (a b r : Fin (16 ^ m)) :
    (a.val + b.val + 16 ^ m - r.val) % 16 ^ m = 0 ↔ (a.val + b.val) % 16 ^ m = r.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hr := r.isLt
  revert ha hb hr
  generalize a.val = A
  generalize b.val = B
  generalize r.val = Rv
  generalize 16 ^ m = N
  intro ha hb hr
  by_cases hs : A + B < N
  · rw [Nat.mod_eq_of_lt hs]
    exact ind_modB N (A + B) Rv hs hr
  · have e1 : (A + B) % N = A + B - N := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e2 : A + B + N - Rv = (A + B - N + N - Rv) + N := by omega
    rw [e1, e2, Nat.add_mod_right]
    exact ind_modB N (A + B - N) Rv (by omega) hr

/-! ### The collapse of the inner sum -/

theorem collapseB (m : Nat) (hm : m ≤ 6) (r a b : Fin (16 ^ m)) :
    (invBB m * sumP m (fun k => bPow (rootBB m) (((16 ^ m - r.val) * k.val) % 16 ^ m) * nttB m k a * nttB m k b)) % pBBInt =
      (if (a.val + b.val) % 16 ^ m = r.val then 1 else 0) := by
  have hcol : ∀ k : Fin (16 ^ m),
      (bPow (rootBB m) (((16 ^ m - r.val) * k.val) % 16 ^ m) * nttB m k a * nttB m k b) % pBBInt =
        (bPow (rootBB m) (((a.val + b.val + 16 ^ m - r.val) % 16 ^ m * k.val) % 16 ^ m)) % pBBInt := fun k => by
    unfold nttB
    rw [← hconvE m hm r k a b]
    unfold bMul
    rw [Int.emod_emod, bm_left]
  have hg := geoB m hm ((a.val + b.val + 16 ^ m - r.val) % 16 ^ m) (Nat.mod_lt _ (pos16B m))
  rw [← bm_inner, sumP_mod_congr pBBInt m _ _ hcol, hg]
  by_cases h : (a.val + b.val) % 16 ^ m = r.val
  · rw [ite_eq_left ((ind_eqB m a b r).2 h), ite_eq_left h, Int.mul_comm]
    exact invBB_ok m
  · rw [ite_eq_right (fun h' => h ((ind_eqB m a b r).1 h')), ite_eq_right h, Int.mul_zero, Int.zero_emod]

/-! ### The convolution theorem at every level -/

/-- **For every m <= 6**: the stated inverse of the pointwise product of two stated transforms is the lab-defined cyclic
    convolution, for every integer input. -/
theorem cconv_thmB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    idftB m (pwB m x y) r = cconvB m x y r := by
  rw [idft_prod_expandB]
  unfold cconvB
  apply sumP_mod_congr; intro a
  apply sumP_mod_congr; intro b
  exact term_congrB (x a * y b) (collapseB m hm r a b)

end ZKFieldOMMABBParam
