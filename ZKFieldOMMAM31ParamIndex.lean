/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamRoots
import ZKFieldOMMAM31C256Geo

/-! Index and sum recursion over Fin (16^m), with a STRUCTURAL index certificate (no case table), and the pointwise
    radix-16 split of one geometric term at any level m. -/

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-- Level-(m+1) index k = 16 a + b, with a < 16^m and b < 16. -/
def idxP (m : Nat) (a : Fin (16 ^ m)) (b : Fin 16) : Fin (16 ^ (m + 1)) :=
  ⟨16 * a.val + b.val, by have := a.isLt; have := b.isLt; rw [Nat.pow_succ]; omega⟩

def hiP (m : Nat) (i : Fin (16 ^ (m + 1))) : Fin (16 ^ m) :=
  ⟨i.val / 16, by have h : i.val < 16 ^ m * 16 := Nat.lt_of_lt_of_eq i.isLt (Nat.pow_succ 16 m); omega⟩

def loP (m : Nat) (i : Fin (16 ^ (m + 1))) : Fin 16 := ⟨i.val % 16, by omega⟩

/-- Sum over Fin (16^m), by recursion on m. -/
def sumP : (m : Nat) → (Fin (16 ^ m) → Int) → Int
  | 0, f => f ⟨0, by decide⟩
  | m + 1, f => sum16 (fun b => sumP m (fun a => f (idxP m a b)))

theorem idxP_hi_lo (m : Nat) (i : Fin (16 ^ (m + 1))) : idxP m (hiP m i) (loP m i) = i := by
  apply Fin.ext
  show 16 * (i.val / 16) + i.val % 16 = i.val
  omega

theorem deltaP (m : Nat) (i : Fin (16 ^ (m + 1))) (a : Fin (16 ^ m)) (b : Fin 16) :
    (if i = idxP m a b then (1 : Int) else 0) =
      (if loP m i = b then (1 : Int) else 0) * (if hiP m i = a then (1 : Int) else 0) := by
  have hv : (i = idxP m a b) ↔ (loP m i = b ∧ hiP m i = a) := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    show i.val = 16 * a.val + b.val ↔ i.val % 16 = b.val ∧ i.val / 16 = a.val
    have := b.isLt
    first
      | omega
      | exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
  by_cases h1 : loP m i = b <;> by_cases h2 : hiP m i = a
  · first
      | rw [ite_eq_left (hv.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, Int.mul_one]
      | rw [if_pos (hv.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, Int.mul_one]
  · first
      | rw [ite_eq_right (fun h => h2 (hv.1 h).2), ite_eq_left h1, ite_eq_right h2, Int.mul_zero]
      | rw [if_neg (fun h => h2 (hv.1 h).2), if_pos h1, if_neg h2, Int.mul_zero]
  · first
      | rw [ite_eq_right (fun h => h1 (hv.1 h).1), ite_eq_right h1, ite_eq_left h2, Int.zero_mul]
      | rw [if_neg (fun h => h1 (hv.1 h).1), if_neg h1, if_pos h2, Int.zero_mul]
  · first
      | rw [ite_eq_right (fun h => h1 (hv.1 h).1), ite_eq_right h1, ite_eq_right h2, Int.zero_mul]
      | rw [if_neg (fun h => h1 (hv.1 h).1), if_neg h1, if_neg h2, Int.zero_mul]

/-! ### sumP algebra, by induction on m -/

theorem sumP_congr : ∀ (m : Nat) (f g : Fin (16 ^ m) → Int), (∀ i, f i = g i) → sumP m f = sumP m g := by
  intro m
  induction m with
  | zero => intro f g h; exact h _
  | succ m ih =>
    intro f g h
    show sum16 (fun b => sumP m (fun a => f (idxP m a b))) = sum16 (fun b => sumP m (fun a => g (idxP m a b)))
    exact sum16_congr_c (fun b => ih _ _ (fun a => h _))

theorem sumP_mod_congr (p : Int) : ∀ (m : Nat) (f g : Fin (16 ^ m) → Int), (∀ i, f i % p = g i % p) →
    (sumP m f) % p = (sumP m g) % p := by
  intro m
  induction m with
  | zero => intro f g h; exact h _
  | succ m ih =>
    intro f g h
    show (sum16 (fun b => sumP m (fun a => f (idxP m a b)))) % p = (sum16 (fun b => sumP m (fun a => g (idxP m a b)))) % p
    exact mod_sum16_congr_c p _ _ (fun b => ih _ _ (fun a => h _))

theorem sumP_mul_right : ∀ (m : Nat) (f : Fin (16 ^ m) → Int) (c : Int), sumP m (fun k => f k * c) = sumP m f * c := by
  intro m
  induction m with
  | zero => intro f c; rfl
  | succ m ih =>
    intro f c
    show sum16 (fun b => sumP m (fun a => f (idxP m a b) * c)) = sum16 (fun b => sumP m (fun a => f (idxP m a b))) * c
    rw [← sum16_mul_right_c]
    exact sum16_congr_c (fun b => ih _ c)

theorem sumP_sub : ∀ (m : Nat) (f g : Fin (16 ^ m) → Int), sumP m (fun k => f k - g k) = sumP m f - sumP m g := by
  intro m
  induction m with
  | zero => intro f g; rfl
  | succ m ih =>
    intro f g
    show sum16 (fun b => sumP m (fun a => f (idxP m a b) - g (idxP m a b))) =
      sum16 (fun b => sumP m (fun a => f (idxP m a b))) - sum16 (fun b => sumP m (fun a => g (idxP m a b)))
    rw [← sum16_sub_c]
    exact sum16_congr_c (fun b => ih _ _)

theorem sumP_add : ∀ (m : Nat) (f g : Fin (16 ^ m) → Int), sumP m (fun k => f k + g k) = sumP m f + sumP m g := by
  intro m
  induction m with
  | zero => intro f g; rfl
  | succ m ih =>
    intro f g
    show sum16 (fun b => sumP m (fun a => f (idxP m a b) + g (idxP m a b))) =
      sum16 (fun b => sumP m (fun a => f (idxP m a b))) + sum16 (fun b => sumP m (fun a => g (idxP m a b)))
    rw [← sum16_add_c]
    exact sum16_congr_c (fun b => ih _ _)

theorem pull_outP (m : Nat) (f g : Fin (16 ^ m) → Int) (x y : Int) :
    sumP m (fun k => f k * x - g k * y) = sumP m f * x - sumP m g * y := by
  rw [sumP_sub, sumP_mul_right, sumP_mul_right]

theorem pull_out_addP (m : Nat) (f g : Fin (16 ^ m) → Int) (x y : Int) :
    sumP m (fun k => f k * x + g k * y) = sumP m f * x + sumP m g * y := by
  rw [sumP_add, sumP_mul_right, sumP_mul_right]

/-- Product of a level-m sum and a 16-point sum (exact integer identities). -/
theorem bilinP_re (m : Nat) (a1 a2 : Fin (16 ^ m) → Int) (b1 b2 : Fin 16 → Int) :
    sum16 (fun b => sumP m (fun a => a1 a * b1 b - a2 a * b2 b)) = sumP m a1 * sum16 b1 - sumP m a2 * sum16 b2 := by
  rw [pull_in (sumP m a1) (sumP m a2) b1 b2]
  exact sum16_congr_c (fun b => pull_outP m a1 a2 (b1 b) (b2 b))

theorem bilinP_im (m : Nat) (a1 a2 : Fin (16 ^ m) → Int) (b1 b2 : Fin 16 → Int) :
    sum16 (fun b => sumP m (fun a => a1 a * b2 b + a2 a * b1 b)) = sumP m a1 * sum16 b2 + sumP m a2 * sum16 b1 := by
  rw [pull_in_add (sumP m a1) (sumP m a2) b2 b1]
  exact sum16_congr_c (fun b => pull_out_addP m a1 a2 (b2 b) (b1 b))

/-! ### Pointwise radix-16 split of one geometric term, at every level -/

theorem gsplitP (m : Nat) (hm : m + 1 ≤ 7) (d a b : Nat) :
    cPowM31 (rootP (m + 1)) ((d * (16 * a + b)) % 16 ^ (m + 1)) =
      cMulM31 (cPowM31 (rootP m) ((d * a) % 16 ^ m)) (cPowM31 (rootP (m + 1)) ((d * b) % 16 ^ (m + 1))) := by
  rw [← z_modP (m + 1) hm (d * (16 * a + b)), ← z_modP m (by omega) (d * a), ← z_modP (m + 1) hm (d * b),
    show d * (16 * a + b) = 16 * (d * a) + d * b by rw [Nat.mul_add, Nat.mul_left_comm],
    cPow_add (rootP (m + 1)) (16 * (d * a)) (d * b), cPow_mul (rootP (m + 1)) 16 (d * a), root_step m hm]

end ZKFieldOMMAM31Param
