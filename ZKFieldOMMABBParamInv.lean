/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBParamNet

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The level-m stated inverse -/

def inttB (m : Nat) (r c : Fin (16 ^ m)) : Int :=
  (invBB m * bPow (rootBB m) (((16 ^ m - r.val) * c.val) % 16 ^ m)) % pBBInt

/-- Spot check (kernel): at m = 1 the stated inverse entry is the base's inverse-kernel entry inttMatBB 1 1
    (scale invBB 1 = inv16BB, inverse root omegaBB^15). -/
theorem inttB_spot : inttB 1 ⟨1, by decide⟩ ⟨1, by decide⟩ = inttMatBB 1 1 := by
  decide +kernel

def idftB (m : Nat) (y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun c => inttB m r c * y c)) % pBBInt

/-! ### Exponent combination -/

theorem exp_combB (X i j k : Nat) (hi : i < X) : (X - i) * k + k * j = (j + X - i) * k := by
  rw [Nat.sub_mul, Nat.mul_comm k j, Nat.sub_mul, Nat.add_mul]
  have h : i * k ≤ X * k := Nat.mul_le_mul_right k (Nat.le_of_lt hi)
  revert h
  generalize i * k = a
  generalize X * k = b
  generalize j * k = c
  intro h
  omega

theorem hXYB (m : Nat) (hm : m ≤ 6) (i j k : Fin (16 ^ m)) :
    bMul (bPow (rootBB m) (((16 ^ m - i.val) * k.val) % 16 ^ m)) (bPow (rootBB m) ((k.val * j.val) % 16 ^ m)) =
      bPow (rootBB m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m) := by
  rw [← z_modB m hm ((16 ^ m - i.val) * k.val), ← z_modB m hm (k.val * j.val), ← bPow_add,
    exp_combB (16 ^ m) i.val j.val k.val i.isLt, ← nat_mulmodB (j.val + 16 ^ m - i.val) k.val (16 ^ m),
    ← z_modB m hm ((j.val + 16 ^ m - i.val) * k.val)]

/-! ### Orthogonality at every level -/

theorem htermB (m : Nat) (hm : m ≤ 6) (i j : Fin (16 ^ m)) : ∀ k : Fin (16 ^ m),
    (inttB m i k * nttB m k j) % pBBInt =
      (invBB m * bPow (rootBB m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m)) % pBBInt := by
  intro k
  rw [← hXYB m hm i j k]
  unfold inttB nttB bMul
  rw [bm_left, Int.mul_assoc, bm_inner]

theorem orthoB (m : Nat) (hm : m ≤ 6) : ∀ i j : Fin (16 ^ m),
    (sumP m (fun k => inttB m i k * nttB m k j)) % pBBInt = (if i = j then 1 else 0) := by
  intro i j
  have hg := geoB m hm ((j.val + 16 ^ m - i.val) % 16 ^ m) (Nat.mod_lt _ (pos16B m))
  rw [sumP_mod_congr pBBInt m _ _ (htermB m hm i j), sumP_mul_leftB,
    ← bm_inner (invBB m) (sumP m (fun k => bPow (rootBB m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m))),
    hg]
  by_cases h : i = j
  · have h0 : (j.val + 16 ^ m - i.val) % 16 ^ m = 0 := by
      rw [h, Nat.add_sub_cancel_left, Nat.mod_self]
    rw [ite_eq_left h0, ite_eq_left h, Int.mul_comm]
    exact invBB_ok m
  · have h0 : (j.val + 16 ^ m - i.val) % 16 ^ m ≠ 0 := by
      intro h1
      apply h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      by_cases hij : i.val ≤ j.val
      · have e : j.val + 16 ^ m - i.val = (j.val - i.val) + 16 ^ m := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - i.val < 16 ^ m)] at h1
        omega
      · have e2 : (j.val + 16 ^ m - i.val) % 16 ^ m = j.val + 16 ^ m - i.val := Nat.mod_eq_of_lt (by omega)
        rw [e2] at h1
        omega
    rw [ite_eq_right h0, ite_eq_right h, Int.mul_zero, Int.zero_emod]

/-! ### Sum swap and delta at every level (field-agnostic copies) -/

theorem s16_sP_swapB : ∀ (m : Nat) (F : Fin 16 → Fin (16 ^ m) → Int),
    sum16 (fun i => sumP m (fun j => F i j)) = sumP m (fun j => sum16 (fun i => F i j)) := by
  intro m
  induction m with
  | zero => intro F; rfl
  | succ m ih =>
    intro F
    show sum16 (fun i => sum16 (fun b => sumP m (fun a => F i (idxP m a b)))) =
      sum16 (fun b => sumP m (fun a => sum16 (fun i => F i (idxP m a b))))
    rw [sum16_sum16_swap_c]
    exact sum16_congr_c (fun b => ih _)

theorem sP_swapB : ∀ (m : Nat) (F : Fin (16 ^ m) → Fin (16 ^ m) → Int),
    sumP m (fun k => sumP m (fun n => F k n)) = sumP m (fun n => sumP m (fun k => F k n)) := by
  intro m
  induction m with
  | zero => intro F; rfl
  | succ m ih =>
    intro F
    show sum16 (fun b => sumP m (fun a => sum16 (fun b' => sumP m (fun a' => F (idxP m a b) (idxP m a' b'))))) =
      sum16 (fun b' => sumP m (fun a' => sum16 (fun b => sumP m (fun a => F (idxP m a b) (idxP m a' b')))))
    calc sum16 (fun b => sumP m (fun a => sum16 (fun b' => sumP m (fun a' => F (idxP m a b) (idxP m a' b')))))
        = sum16 (fun b => sum16 (fun b' => sumP m (fun a => sumP m (fun a' => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_congr_c (fun b =>
            (s16_sP_swapB m (fun b' a => sumP m (fun a' => F (idxP m a b) (idxP m a' b')))).symm)
      _ = sum16 (fun b => sum16 (fun b' => sumP m (fun a' => sumP m (fun a => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_congr_c (fun b => sum16_congr_c (fun b' => ih _))
      _ = sum16 (fun b' => sum16 (fun b => sumP m (fun a' => sumP m (fun a => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_sum16_swap_c _
      _ = sum16 (fun b' => sumP m (fun a' => sum16 (fun b => sumP m (fun a => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_congr_c (fun b' => s16_sP_swapB m _)

theorem sumP_deltaB : ∀ (m : Nat) (i : Fin (16 ^ m)) (x : Fin (16 ^ m) → Int),
    sumP m (fun n => (if i = n then (1 : Int) else 0) * x n) = x i := by
  intro m
  induction m with
  | zero =>
    intro i x
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by show i.val = 0; have := i.isLt; have h1 : (16 : Nat) ^ 0 = 1 := rfl; omega)
    subst hi
    show (if (⟨0, by decide⟩ : Fin (16 ^ 0)) = ⟨0, by decide⟩ then (1 : Int) else 0) * x ⟨0, by decide⟩ = x ⟨0, by decide⟩
    rw [ite_eq_left rfl, Int.one_mul]
  | succ m ih =>
    intro i x
    show sum16 (fun b => sumP m (fun a => (if i = idxP m a b then (1 : Int) else 0) * x (idxP m a b))) = x i
    calc sum16 (fun b => sumP m (fun a => (if i = idxP m a b then (1 : Int) else 0) * x (idxP m a b)))
        = sum16 (fun b => (if loP m i = b then (1 : Int) else 0) *
            sumP m (fun a => (if hiP m i = a then (1 : Int) else 0) * x (idxP m a b))) := by
          apply sum16_congr_c; intro b
          rw [← sumP_mul_leftB]
          apply sumP_congr; intro a
          rw [deltaP m i a b, Int.mul_assoc]
      _ = sum16 (fun b => (if loP m i = b then (1 : Int) else 0) * x (idxP m (hiP m i) b)) := by
          apply sum16_congr_c; intro b
          rw [ih (hiP m i) (fun a => x (idxP m a b))]
      _ = x (idxP m (hiP m i) (loP m i)) := sum16_delta_select_c (loP m i) (fun b => x (idxP m (hiP m i) b))
      _ = x i := by rw [idxP_hi_lo m i]

theorem expandB (m : Nat) (A : Fin (16 ^ m) → Int) (N : Fin (16 ^ m) → Fin (16 ^ m) → Int) (x : Fin (16 ^ m) → Int) :
    sumP m (fun k => A k * sumP m (fun j => N k j * x j)) = sumP m (fun j => sumP m (fun k => A k * N k j) * x j) := by
  calc sumP m (fun k => A k * sumP m (fun j => N k j * x j))
      = sumP m (fun k => sumP m (fun j => A k * (N k j * x j))) :=
        sumP_congr _ _ _ (fun k => (sumP_mul_leftB m _ _).symm)
    _ = sumP m (fun j => sumP m (fun k => A k * (N k j * x j))) := sP_swapB m _
    _ = sumP m (fun j => sumP m (fun k => A k * N k j * x j)) :=
        sumP_congr _ _ _ (fun j => sumP_congr _ _ _ (fun k => (Int.mul_assoc _ _ _).symm))
    _ = sumP m (fun j => sumP m (fun k => A k * N k j) * x j) :=
        sumP_congr _ _ _ (fun j => sumP_mul_right m _ _)

theorem term_congrB {c d p : Int} (x : Int) (h : c % p = d) : (c * x) % p = (d * x) % p := by
  rw [Int.mul_emod c x p, h, cm_mul_emod_inner]

/-! ### Round trip at every level -/

/-- **For every m <= 6**, the level-m stated inverse recovers every canonical input exactly. -/
theorem roundtripB (m : Nat) (hm : m ≤ 6) (x : Fin (16 ^ m) → Int)
    (hx : ∀ c : Fin (16 ^ m), 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ m)) :
    idftB m (dftB m x) i = x i := by
  have horth := orthoB m hm
  unfold idftB dftB
  rw [sumP_mod_congr pBBInt m _ (fun k => inttB m i k * sumP m (fun j => nttB m k j * x j)) (fun k => bm_inner _ _),
    expandB m (inttB m i) (nttB m) x,
    sumP_mod_congr pBBInt m _ (fun j => (if i = j then (1 : Int) else 0) * x j) (fun j => term_congrB (x j) (horth i j)),
    sumP_deltaB m i x]
  exact Int.emod_eq_of_lt (hx i).1 (hx i).2

/-- **Round trip through the depth-m network**, for every m <= 6. -/
theorem netB_roundtripB (m : Nat) (hm : m ≤ 6) (x : Fin (16 ^ m) → Int)
    (hx : ∀ c : Fin (16 ^ m), 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ m)) :
    idftB m (netB m x) i = x i := by
  have h1 : netB m x = dftB m x := funext fun k => netB_eq_dftB m hm x k
  rw [h1]
  exact roundtripB m hm x hx i

/-! ### The reversal inverse: forward network, index reversal, scalar invBB m -/

def revB (m : Nat) (r : Fin (16 ^ m)) : Fin (16 ^ m) := ⟨(16 ^ m - r.val) % 16 ^ m, Nat.mod_lt _ (pos16B m)⟩

def invNetB (m : Nat) (y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (invBB m * netB m y (revB m r)) % pBBInt

theorem rev_entryB (m : Nat) (r c : Fin (16 ^ m)) :
    bPow (rootBB m) (((revB m r).val * c.val) % 16 ^ m) = bPow (rootBB m) (((16 ^ m - r.val) * c.val) % 16 ^ m) :=
  congrArg (bPow (rootBB m)) (nat_mulmodB (16 ^ m - r.val) c.val (16 ^ m)).symm

/-- **For every m <= 6**, the reversal inverse computes the level-m stated inverse (every integer input). -/
theorem invNetB_eq_idftB (m : Nat) (hm : m ≤ 6) (y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    invNetB m y r = idftB m y r := by
  unfold invNetB
  rw [netB_eq_dftB m hm y (revB m r)]
  unfold dftB idftB
  rw [bm_inner, ← sumP_mul_leftB]
  apply sumP_mod_congr; intro c
  unfold inttB nttB
  rw [bm_left, Int.mul_assoc, rev_entryB m r c]

/-- **Reversal round trip, every m <= 6**: invNetB (netB x) = x on every canonical input. -/
theorem lowered_roundtripB (m : Nat) (hm : m ≤ 6) (x : Fin (16 ^ m) → Int)
    (hx : ∀ c : Fin (16 ^ m), 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ m)) :
    invNetB m (netB m x) i = x i :=
  (invNetB_eq_idftB m hm (netB m x) i).trans (netB_roundtripB m hm x hx i)

theorem lowered_roundtripBB256 (x : Fin (16 ^ 2) → Int) (hx : ∀ c, 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ 2)) :
    invNetB 2 (netB 2 x) i = x i := lowered_roundtripB 2 (by decide) x hx i

theorem lowered_roundtripBB4096 (x : Fin (16 ^ 3) → Int) (hx : ∀ c, 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ 3)) :
    invNetB 3 (netB 3 x) i = x i := lowered_roundtripB 3 (by decide) x hx i

/-- N = 16^5 = 2^20. -/
theorem lowered_roundtripBB2p20 (x : Fin (16 ^ 5) → Int) (hx : ∀ c, 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ 5)) :
    invNetB 5 (netB 5 x) i = x i := lowered_roundtripB 5 (by decide) x hx i

end ZKFieldOMMABBParam
