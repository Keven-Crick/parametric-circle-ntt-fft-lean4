/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBParamInv

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The inverse root family -/

def irootB (m : Nat) : Int := bPow (rootBB m) (16 ^ m - 1)

/-- Spot check (kernel): rootBB 2 · irootB 2 = 1. -/
theorem iroot_spot : bMul (rootBB 2) (irootB 2) = 1 := by
  decide +kernel

theorem z_mod_ord (z : Int) (n : Nat) (hz : bPow z n = 1) (e : Nat) : bPow z e = bPow z (e % n) := by
  have hadd : ∀ r : Nat, bPow z (n + r) = bPow z r := fun r => by
    rw [bPow_add, hz, bMul_one_left, bPow_red]
  have h : ∀ q r : Nat, bPow z (n * q + r) = bPow z r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      rw [show n * (q + 1) + r = n + (n * q + r) by rw [Nat.mul_add, Nat.mul_one]; omega, hadd, ih]
  have h2 := h (e / n) (e % n)
  rw [Nat.div_add_mod] at h2
  exact h2

theorem irootB_pow (m k : Nat) : bPow (irootB m) k = bPow (rootBB m) ((16 ^ m - 1) * k) :=
  (bPow_mul (rootBB m) (16 ^ m - 1) k).symm

theorem irootB_ord (m : Nat) (hm : m ≤ 6) : bPow (irootB m) (16 ^ m) = 1 := by
  rw [irootB_pow, Nat.mul_comm, bPow_mul, rootBB_ord m hm, bPow_one_base]

theorem z_modIB (m : Nat) (hm : m ≤ 6) (e : Nat) : bPow (irootB m) e = bPow (irootB m) (e % 16 ^ m) :=
  z_mod_ord (irootB m) (16 ^ m) (irootB_ord m hm) e

theorem root_mul_irootB (m : Nat) (hm : m ≤ 6) : bMul (rootBB m) (irootB m) = 1 := by
  have hX := pos16B m
  show bMul (rootBB m) (bPow (rootBB m) (16 ^ m - 1)) = 1
  rw [← bPow_succ, show 16 ^ m - 1 + 1 = 16 ^ m by omega, rootBB_ord m hm]

theorem iroot_stepB (m : Nat) (hm : m + 1 ≤ 6) : bPow (irootB (m + 1)) 16 = irootB m := by
  show bPow (bPow (rootBB (m + 1)) (16 ^ (m + 1) - 1)) 16 = bPow (rootBB m) (16 ^ m - 1)
  have hE : 16 ^ (m + 1) - 1 = (16 ^ m - 1) + 16 ^ m * 15 := by
    have hX := pos16B m
    rw [Nat.pow_succ]
    revert hX
    generalize 16 ^ m = X
    intro hX
    omega
  rw [← bPow_mul, Nat.mul_comm (16 ^ (m + 1) - 1) 16, bPow_mul, root_stepB m hm, hE, bPow_add,
    bPow_mul (rootBB m) (16 ^ m) 15, rootBB_ord m (by omega), bPow_one_base, bMul_one_right, bPow_red]

/-- irootB (m+1) ^ (16^m) = omegaBB^15, the base's inverse 16-point root. -/
theorem iroot_towerB (m : Nat) (hm : m + 1 ≤ 6) : bPow (irootB (m + 1)) (16 ^ m) = bPow omegaBB 15 := by
  show bPow (bPow (rootBB (m + 1)) (16 ^ (m + 1) - 1)) (16 ^ m) = bPow omegaBB 15
  have hmod : (16 ^ (m + 1) - 1) % 16 = 15 := by
    have hX := pos16B m
    rw [Nat.pow_succ]
    revert hX
    generalize 16 ^ m = X
    intro hX
    omega
  rw [← bPow_mul, Nat.mul_comm (16 ^ (m + 1) - 1) (16 ^ m), bPow_mul, rootBB_tower m hm,
    zO_mod16 (16 ^ (m + 1) - 1), hmod]

/-! ### The base inverse kernel entries -/

def zIB (k2 b : Fin 16) : Int := bPow omegaBB ((16 - (k2.val * b.val) % 16) % 16)

/-- Spot check (kernel): one base inverse-kernel entry and its inverse-root exponent. -/
theorem zIB_spot : inttMatBB 1 1 = (inv16BB * zIB 1 1) % pBBInt ∧ zIB 1 1 = bPow omegaBB 15 := by
  decide +kernel

theorem inttMat_eqB (r c : Fin 16) : inttMatBB r c = (inv16BB * zIB r c) % pBBInt := by
  unfold inttMatBB zIB
  rw [modPow_eqB]

theorem inttMatBB_bounds (r c : Fin 16) : -pBBInt ≤ inttMatBB r c ∧ inttMatBB r c ≤ pBBInt := by
  obtain ⟨-, -, h0, h1⟩ := babybear_primitive_root16_and_orthogonality.2.2.2.1 r c
  constructor <;> omega

theorem zexpIB (t : Nat) : (16 - t % 16) % 16 = (15 * t) % 16 := by
  omega

/-! ### The dedicated inverse network -/

def itwidB (m : Nat) (k1 : Fin (16 ^ m)) (b : Fin 16) : Int :=
  bPow (irootB (m + 1)) ((k1.val * b.val) % 16 ^ (m + 1))

def iNetB : (m : Nat) → (Fin (16 ^ m) → Int) → Fin (16 ^ m) → Int
  | 0, y, _ => y ⟨0, by decide⟩ % pBBInt
  | m + 1, y, k =>
    babybearLoweredMatVec16 inttMatBB
      (fun b => bMul (itwidB m (loQB m k) b) (iNetB m (fun a => y (idxP m a b)) (loQB m k)))
      (hiQB m k)

def istageB (m : Nat) (y : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) : Int :=
  bMul (itwidB m k1 b) (iNetB m (fun a => y (idxP m a b)) k1)

theorem iNetB_succ (m : Nat) (y : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    iNetB (m + 1) y k = babybearLoweredMatVec16 inttMatBB (fun b => istageB m y b (loQB m k)) (hiQB m k) := rfl

theorem istageB_bounds (m : Nat) (y : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) :
    -pBBInt ≤ istageB m y b k1 ∧ istageB m y b k1 ≤ pBBInt := by
  first
    | (unfold istageB bMul; exact emodB_bounds _)
    | exact emodB_bounds _

theorem istageC_eqB (m : Nat) (y : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    iNetB (m + 1) y k = (sum16 (fun b => inttMatBB (hiQB m k) b * istageB m y b (loQB m k))) % pBBInt := by
  rw [iNetB_succ]
  exact ((babybear_radix16_ntt_exact inttMatBB (fun b => istageB m y b (loQB m k)) inttMatBB_bounds
    (fun c => istageB_bounds m y c (loQB m k))).2.2.1 (hiQB m k)).1

theorem iNetB_red (m : Nat) (y : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) : iNetB m y k % pBBInt = iNetB m y k := by
  cases m with
  | zero => exact Int.emod_emod _ _
  | succ m =>
    rw [istageC_eqB m y k]
    exact Int.emod_emod _ _

/-! ### The unscaled conjugate-root transform -/

def iuB (m : Nat) (y : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) : Int :=
  sumP m (fun c => bPow (irootB m) ((k.val * c.val) % 16 ^ m) * y c)

/-! ### Exponent bookkeeping -/

theorem inet_twiddleB (m : Nat) (hm : m + 1 ≤ 6) (K1 K2 A B : Nat) :
    bPow (irootB (m + 1)) (((16 ^ m * K2 + K1) * (16 * A + B)) % 16 ^ (m + 1)) =
      bMul (bMul (bPow omegaBB ((16 - (K2 * B) % 16) % 16)) (bPow (irootB (m + 1)) ((K1 * B) % 16 ^ (m + 1))))
        (bPow (irootB m) ((K1 * A) % 16 ^ m)) := by
  rw [← z_modIB (m + 1) hm ((16 ^ m * K2 + K1) * (16 * A + B)), eB,
    bPow_add (irootB (m + 1)) (16 ^ (m + 1) * (K2 * A) + 16 ^ m * (K2 * B)) (16 * (K1 * A) + K1 * B),
    bPow_add (irootB (m + 1)) (16 ^ (m + 1) * (K2 * A)) (16 ^ m * (K2 * B)),
    bPow_mul (irootB (m + 1)) (16 ^ (m + 1)) (K2 * A), irootB_ord (m + 1) hm, bPow_one_base, bMul_one_left, bPow_red,
    zexpIB (K2 * B), ← zO_mod16 (15 * (K2 * B)), bPow_mul omegaBB 15 (K2 * B), ← iroot_towerB m hm,
    ← bPow_mul (irootB (m + 1)) (16 ^ m) (K2 * B),
    ← z_modIB (m + 1) hm (K1 * B), ← z_modIB m (by omega) (K1 * A), ← iroot_stepB m hm,
    ← bPow_mul (irootB (m + 1)) 16 (K1 * A), bPow_add (irootB (m + 1)) (16 * (K1 * A)) (K1 * B), ← bMul_assoc,
    bMul_comm (bPow (irootB (m + 1)) (K1 * B))]

/-! ### Unreduced coefficient bookkeeping -/

def fIB (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) (a : Fin (16 ^ m)) : Int :=
  zIB k2 b * itwidB m k1 b * bPow (irootB m) ((k1.val * a.val) % 16 ^ m)

theorem mulB_congr_l {Z Z' p : Int} (w : Int) (h : Z % p = Z' % p) : (w * Z) % p = (w * Z') % p := by
  rw [Int.mul_emod w Z p, h, ← Int.mul_emod w Z' p]

/-- Inverse stage C at column b, both scalars pulled out: 16^-1 (kernel entries) and invBB m (induction hypothesis). -/
theorem iterm2B (m : Nat)
    (hA : ∀ (y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)), iNetB m y r % pBBInt = (invBB m * iuB m y r) % pBBInt)
    (y : Fin (16 ^ (m + 1)) → Int) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) :
    (inttMatBB k2 b * istageB m y b k1) % pBBInt =
      (inv16BB * invBB m * sumP m (fun a => fIB m k1 k2 b a * y (idxP m a b))) % pBBInt := by
  have h1 := hA (fun a => y (idxP m a b)) k1
  have hS : zIB k2 b * itwidB m k1 b * iuB m (fun a => y (idxP m a b)) k1 =
      sumP m (fun a => fIB m k1 k2 b a * y (idxP m a b)) := by
    unfold iuB
    rw [← sumP_mul_leftB]
    exact sumP_congr _ _ _ (fun a => (Int.mul_assoc (zIB k2 b * itwidB m k1 b) _ _).symm)
  have hring : inv16BB * zIB k2 b * (itwidB m k1 b * (invBB m * iuB m (fun a => y (idxP m a b)) k1)) =
      inv16BB * invBB m * (zIB k2 b * itwidB m k1 b * iuB m (fun a => y (idxP m a b)) k1) := by
    ac_rfl
  show (inttMatBB k2 b * ((itwidB m k1 b * iNetB m (fun a => y (idxP m a b)) k1) % pBBInt)) % pBBInt = _
  rw [bm_inner, ← Int.mul_assoc, ← bm_inner (inttMatBB k2 b * itwidB m k1 b), h1, bm_inner, inttMat_eqB,
    Int.mul_assoc, bm_left, hring, hS]

theorem iterm1B (m : Nat) (hm : m + 1 ≤ 6) (y : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1)))
    (a : Fin (16 ^ m)) (b : Fin 16) :
    (fIB m (loQB m k) (hiQB m k) b a * y (idxP m a b)) % pBBInt =
      (bPow (irootB (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1)) * y (idxP m a b)) % pBBInt := by
  have hkv : k.val = 16 ^ m * (hiQB m k).val + (loQB m k).val := (Nat.div_add_mod k.val (16 ^ m)).symm
  have hD : bPow (irootB (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1)) =
      bMul (bMul (zIB (hiQB m k) b) (itwidB m (loQB m k) b)) (bPow (irootB m) (((loQB m k).val * a.val) % 16 ^ m)) := by
    rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, hkv]
    exact inet_twiddleB m hm _ _ _ _
  unfold fIB
  rw [hD, mod3B]

/-! ### The inverse network = scaled conjugate-root transform, at every level -/

theorem iNetB_eq : ∀ m : Nat, m ≤ 6 → ∀ (y : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)),
    iNetB m y k % pBBInt = (invBB m * iuB m y k) % pBBInt := by
  intro m
  induction m with
  | zero =>
    intro _ y k
    first
      | simp only [iNetB, iuB, sumP, invBB, Nat.mul_zero, Nat.zero_mod, bPow_zero, Int.one_mul, Int.emod_emod]
      | simp [iNetB, iuB, sumP, invBB, bPow_zero]
  | succ m ih =>
    intro hm y k
    have hA := ih (by omega)
    have hinv : (inv16BB * invBB m) % pBBInt = invBB (m + 1) := rfl
    rw [istageC_eqB m y k, Int.emod_emod,
      mod_sum16_congr_c pBBInt _ _ (fun b => iterm2B m hA y (loQB m k) (hiQB m k) b),
      sum16_mul_left_c, ← bm_left (inv16BB * invBB m) _, hinv]
    apply mulB_congr_l
    unfold iuB
    apply mod_sum16_congr_c; intro b
    apply sumP_mod_congr; intro a
    exact iterm1B m hm y k a b

/-! ### Tie to the stated inverse idftB -/

theorem pow_eq_of_compB (m : Nat) (hm : m ≤ 6) (A B T q1 q2 : Nat)
    (h1 : A + T = 16 ^ m * q1) (h2 : B + T = 16 ^ m * q2) : bPow (rootBB m) A = bPow (rootBB m) B := by
  have hz : ∀ q : Nat, bPow (rootBB m) (16 ^ m * q) = 1 := fun q => by
    rw [bPow_mul, rootBB_ord m hm, bPow_one_base]
  calc bPow (rootBB m) A
      = bMul (bPow (rootBB m) A) 1 := by rw [bMul_one_right, bPow_red]
    _ = bMul (bPow (rootBB m) A) (bPow (rootBB m) (B + T)) := by rw [h2, hz]
    _ = bPow (rootBB m) (A + (B + T)) := (bPow_add _ _ _).symm
    _ = bPow (rootBB m) (16 ^ m * q1 + B) := by rw [show A + (B + T) = (A + T) + B by omega, h1]
    _ = bMul (bPow (rootBB m) (16 ^ m * q1)) (bPow (rootBB m) B) := bPow_add _ _ _
    _ = bPow (rootBB m) B := by rw [hz, bMul_one_left, bPow_red]

/-- The conjugate-root entry equals the stated inverse entry: irootB^(k c) = rootBB^((16^m - k) c). -/
theorem iroot_entryB (m : Nat) (hm : m ≤ 6) (k c : Fin (16 ^ m)) :
    bPow (irootB m) ((k.val * c.val) % 16 ^ m) = bPow (rootBB m) (((16 ^ m - k.val) * c.val) % 16 ^ m) := by
  rw [← z_modIB m hm, ← z_modB m hm, irootB_pow]
  have hX := pos16B m
  have hk := k.isLt
  apply pow_eq_of_compB m hm _ _ (k.val * c.val) (k.val * c.val) c.val
  · have hX1 : 1 ≤ 16 ^ m := hX
    have h1t : 1 * (k.val * c.val) ≤ 16 ^ m * (k.val * c.val) := Nat.mul_le_mul_right (k.val * c.val) hX1
    rw [Nat.one_mul] at h1t
    rw [Nat.sub_mul, Nat.one_mul]
    revert h1t
    generalize k.val * c.val = t
    generalize 16 ^ m * t = u
    intro h1t
    omega
  · have hkc : k.val * c.val ≤ 16 ^ m * c.val := Nat.mul_le_mul_right c.val (Nat.le_of_lt hk)
    rw [Nat.sub_mul]
    revert hkc
    generalize k.val * c.val = t
    generalize 16 ^ m * c.val = u
    intro hkc
    omega

/-- **For every m <= 6**, the dedicated inverse network (own inverse butterflies) computes the level-m stated inverse. -/
theorem iNetB_eq_idftB (m : Nat) (hm : m ≤ 6) (y : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) :
    iNetB m y k = idftB m y k := by
  have hq := iNetB_eq m hm y k
  have hr := iNetB_red m y k
  rw [← hr, hq]
  unfold iuB idftB
  rw [← sumP_mul_leftB]
  apply sumP_mod_congr; intro c
  unfold inttB
  rw [bm_left, Int.mul_assoc, iroot_entryB m hm k c]

/-- **Round trip through BOTH dedicated networks**, every m <= 6: iNetB (netB x) = x on every canonical input. -/
theorem dataflow_roundtripB (m : Nat) (hm : m ≤ 6) (x : Fin (16 ^ m) → Int)
    (hx : ∀ c : Fin (16 ^ m), 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ m)) :
    iNetB m (netB m x) i = x i :=
  (iNetB_eq_idftB m hm (netB m x) i).trans (netB_roundtripB m hm x hx i)

theorem iNetBB256_eq (y : Fin (16 ^ 2) → Int) (k : Fin (16 ^ 2)) : iNetB 2 y k = idftB 2 y k :=
  iNetB_eq_idftB 2 (by decide) y k

theorem iNetBB4096_eq (y : Fin (16 ^ 3) → Int) (k : Fin (16 ^ 3)) : iNetB 3 y k = idftB 3 y k :=
  iNetB_eq_idftB 3 (by decide) y k

/-- N = 16^5 = 2^20. -/
theorem iNetBB2p20_eq (y : Fin (16 ^ 5) → Int) (k : Fin (16 ^ 5)) : iNetB 5 y k = idftB 5 y k :=
  iNetB_eq_idftB 5 (by decide) y k

theorem dataflow_roundtripBB2p20 (x : Fin (16 ^ 5) → Int) (hx : ∀ c, 0 ≤ x c ∧ x c < pBBInt) (i : Fin (16 ^ 5)) :
    iNetB 5 (netB 5 x) i = x i := dataflow_roundtripB 5 (by decide) x hx i

end ZKFieldOMMABBParam
