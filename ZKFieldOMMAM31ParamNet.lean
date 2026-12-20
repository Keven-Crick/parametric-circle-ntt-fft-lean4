/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamGeo

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-! ### Local helpers (copies; the step-1 Main / FFT modules are not in this import chain) -/

theorem emodP_bounds (s : Int) : -pM31Int ≤ s % pM31Int ∧ s % pM31Int ≤ pM31Int := by
  have hp : (0 : Int) < pM31Int := by decide
  have h0 := Int.emod_nonneg s (by decide : pM31Int ≠ 0)
  have h1 := Int.emod_lt_of_pos s hp
  constructor <;> omega

theorem mulP_congr_l {Z Z' p : Int} (w : Int) (h : Z % p = Z' % p) : (w * Z) % p = (w * Z') % p := by
  rw [Int.mul_emod w Z p, h, ← Int.mul_emod w Z' p]

theorem mulP_congr_r {Z Z' p : Int} (w : Int) (h : Z % p = Z' % p) : (Z * w) % p = (Z' * w) % p := by
  rw [Int.mul_emod Z w p, h, ← Int.mul_emod Z' w p]

theorem modP_lin_l {X X' Y Y' p : Int} (u v : Int) (hX : X % p = X' % p) (hY : Y % p = Y' % p) :
    (u * X - v * Y) % p = (u * X' - v * Y') % p ∧ (u * Y + v * X) % p = (u * Y' + v * X') % p :=
  ⟨cm_sub_congr (mulP_congr_l u hX) (mulP_congr_l v hY), cm_add_congr (mulP_congr_l u hY) (mulP_congr_l v hX)⟩

theorem cmulP3 (A B C : Int × Int) :
    (cMulM31 (cMulM31 A B) C).1 % pM31Int =
        ((A.1 * B.1 - A.2 * B.2) * C.1 - (A.1 * B.2 + A.2 * B.1) * C.2) % pM31Int ∧
      (cMulM31 (cMulM31 A B) C).2 % pM31Int =
        ((A.1 * B.1 - A.2 * B.2) * C.2 + (A.1 * B.2 + A.2 * B.1) * C.1) % pM31Int := by
  constructor
  · show (((A.1 * B.1 - A.2 * B.2) % pM31Int * C.1 - (A.1 * B.2 + A.2 * B.1) % pM31Int * C.2) % pM31Int) % pM31Int = _
    rw [Int.emod_emod]
    exact cm_sub_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _)
  · show (((A.1 * B.1 - A.2 * B.2) % pM31Int * C.2 + (A.1 * B.2 + A.2 * B.1) % pM31Int * C.1) % pM31Int) % pM31Int = _
    rw [Int.emod_emod]
    exact cm_add_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _)

theorem pointP_re (a b n m xr xi : Int) :
    a * (n * xr - m * xi) - b * (n * xi + m * xr) = (a * n - b * m) * xr - (a * m + b * n) * xi := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega

theorem pointP_im (a b n m xr xi : Int) :
    a * (n * xi + m * xr) + b * (n * xr - m * xi) = (a * m + b * n) * xr + (a * n - b * m) * xi := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega

theorem pointP_im2 (a b n m xr xi : Int) :
    b * (n * xr - m * xi) + a * (n * xi + m * xr) = (a * n - b * m) * xi + (a * m + b * n) * xr := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega

theorem cPow_one_base : ∀ n : Nat, cPowM31 (1, 0) n = (1, 0) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show cMulM31 (1, 0) (cPowM31 (1, 0) n) = (1, 0)
    rw [ih]
    decide +kernel

theorem sumP_mul_left : ∀ (m : Nat) (c : Int) (f : Fin (16 ^ m) → Int), sumP m (fun k => c * f k) = c * sumP m f := by
  intro m
  induction m with
  | zero => intro c f; rfl
  | succ m ih =>
    intro c f
    show sum16 (fun b => sumP m (fun a => c * f (idxP m a b))) = c * sum16 (fun b => sumP m (fun a => f (idxP m a b)))
    rw [← sum16_mul_left_c]
    exact sum16_congr_c (fun b => ih c _)

theorem pull_inP (m : Nat) (a b : Int) (f g : Fin (16 ^ m) → Int) :
    a * sumP m f - b * sumP m g = sumP m (fun j => a * f j - b * g j) := by
  rw [sumP_sub, sumP_mul_left, sumP_mul_left]

theorem pull_in_addP (m : Nat) (a b : Int) (f g : Fin (16 ^ m) → Int) :
    a * sumP m f + b * sumP m g = sumP m (fun j => a * f j + b * g j) := by
  rw [sumP_add, sumP_mul_left, sumP_mul_left]

/-! ### The level-m stated DFT -/

def nttReP (m : Nat) (r c : Fin (16 ^ m)) : Int := (cPowM31 (rootP m) ((r.val * c.val) % 16 ^ m)).1
def nttImP (m : Nat) (r c : Fin (16 ^ m)) : Int := (cPowM31 (rootP m) ((r.val * c.val) % 16 ^ m)).2

def dftReP (m : Nat) (xRe xIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun c => nttReP m r c * xRe c - nttImP m r c * xIm c)) % pM31Int
def dftImP (m : Nat) (xRe xIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun c => nttReP m r c * xIm c + nttImP m r c * xRe c)) % pM31Int

/-! ### The depth-m network -/

/-- Output digits of k = 16^m k2 + k1 at level m + 1. -/
def loQ (m : Nat) (k : Fin (16 ^ (m + 1))) : Fin (16 ^ m) := ⟨k.val % 16 ^ m, Nat.mod_lt _ (pos16 m)⟩
def hiQ (m : Nat) (k : Fin (16 ^ (m + 1))) : Fin 16 :=
  ⟨k.val / 16 ^ m, by
    first
      | exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.pow_succ 16 m))
      | exact (Nat.div_lt_iff_lt_mul (pos16 m)).2 (Nat.lt_of_lt_of_eq k.isLt ((Nat.pow_succ 16 m).trans (Nat.mul_comm _ _)))⟩

/-- Inter-stage twiddle zeta_{m+1}^(k1 b). -/
def twidP (m : Nat) (k1 : Fin (16 ^ m)) (b : Fin 16) : Int × Int :=
  cPowM31 (rootP (m + 1)) ((k1.val * b.val) % 16 ^ (m + 1))

/-- The lab-defined depth-m radix-16 network (butterflies: the base's lowered 16-point kernel). -/
def netP : (m : Nat) → (Fin (16 ^ m) → Int) → (Fin (16 ^ m) → Int) → Fin (16 ^ m) → Int × Int
  | 0, xRe, xIm, _ => (xRe ⟨0, by decide⟩ % pM31Int, xIm ⟨0, by decide⟩ % pM31Int)
  | m + 1, xRe, xIm, k =>
    m31CircleRadix16Lowered
      (fun b => (cMulM31 (twidP m (loQ m k) b)
        (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) (loQ m k))).1)
      (fun b => (cMulM31 (twidP m (loQ m k) b)
        (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) (loQ m k))).2)
      (hiQ m k)

def stageAtP (m : Nat) (xRe xIm : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) : Int × Int :=
  cMulM31 (twidP m k1 b) (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1)

theorem netP_succ (m : Nat) (xRe xIm : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    netP (m + 1) xRe xIm k =
      m31CircleRadix16Lowered (fun b => (stageAtP m xRe xIm b (loQ m k)).1)
        (fun b => (stageAtP m xRe xIm b (loQ m k)).2) (hiQ m k) := rfl

theorem stageAtP_bounds (m : Nat) (xRe xIm : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) :
    (-pM31Int ≤ (stageAtP m xRe xIm b k1).1 ∧ (stageAtP m xRe xIm b k1).1 ≤ pM31Int) ∧
      (-pM31Int ≤ (stageAtP m xRe xIm b k1).2 ∧ (stageAtP m xRe xIm b k1).2 ≤ pM31Int) := by
  first
    | (unfold stageAtP cMulM31; exact ⟨emodP_bounds _, emodP_bounds _⟩)
    | exact ⟨emodP_bounds _, emodP_bounds _⟩

theorem stageC_eqP (m : Nat) (xRe xIm : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    (netP (m + 1) xRe xIm k).1 =
        (sum16 (fun b => nttReM31 (hiQ m k) b * (stageAtP m xRe xIm b (loQ m k)).1 -
          nttImM31 (hiQ m k) b * (stageAtP m xRe xIm b (loQ m k)).2)) % pM31Int ∧
      (netP (m + 1) xRe xIm k).2 =
        (sum16 (fun b => nttReM31 (hiQ m k) b * (stageAtP m xRe xIm b (loQ m k)).2 +
          nttImM31 (hiQ m k) b * (stageAtP m xRe xIm b (loQ m k)).1)) % pM31Int := by
  rw [netP_succ]
  exact (m31_circle_radix16_dft_exact (fun b => (stageAtP m xRe xIm b (loQ m k)).1)
    (fun b => (stageAtP m xRe xIm b (loQ m k)).2)
    (fun c => (stageAtP_bounds m xRe xIm c (loQ m k)).1) (fun c => (stageAtP_bounds m xRe xIm c (loQ m k)).2)).2.2.2.2.2.2
    (hiQ m k)

/-! ### Exponent bookkeeping at level m + 1 (no reduction modulo a non-literal is ever needed) -/

theorem eP (m K1 K2 A B : Nat) :
    (16 ^ m * K2 + K1) * (16 * A + B) = 16 ^ (m + 1) * (K2 * A) + 16 ^ m * (K2 * B) + (16 * (K1 * A) + K1 * B) := by
  rw [Nat.add_mul (16 ^ m * K2) K1 (16 * A + B), Nat.mul_add (16 ^ m * K2) (16 * A) B, Nat.mul_add K1 (16 * A) B,
    Nat.mul_assoc (16 ^ m) K2 (16 * A), Nat.mul_left_comm K2 16 A, ← Nat.mul_assoc (16 ^ m) 16 (K2 * A), ← Nat.pow_succ,
    Nat.mul_assoc (16 ^ m) K2 B, Nat.mul_left_comm K1 16 A]

theorem net_twiddle (m : Nat) (hm : m + 1 ≤ 7) (K1 K2 A B : Nat) :
    cPowM31 (rootP (m + 1)) (((16 ^ m * K2 + K1) * (16 * A + B)) % 16 ^ (m + 1)) =
      cMulM31 (cMulM31 (cPowM31 zetaM31 ((K2 * B) % 16)) (cPowM31 (rootP (m + 1)) ((K1 * B) % 16 ^ (m + 1))))
        (cPowM31 (rootP m) ((K1 * A) % 16 ^ m)) := by
  rw [← z_modP (m + 1) hm ((16 ^ m * K2 + K1) * (16 * A + B)), eP,
    cPow_add (rootP (m + 1)) (16 ^ (m + 1) * (K2 * A) + 16 ^ m * (K2 * B)) (16 * (K1 * A) + K1 * B),
    cPow_add (rootP (m + 1)) (16 ^ (m + 1) * (K2 * A)) (16 ^ m * (K2 * B)),
    cPow_mul (rootP (m + 1)) (16 ^ (m + 1)) (K2 * A), rootP_ord (m + 1) hm, cPow_one_base, cMul_one_left, cPow_red,
    ← zM_mod16 (K2 * B), ← z_modP (m + 1) hm (K1 * B), ← z_modP m (by omega) (K1 * A),
    ← rootP_tower m hm, ← cPow_mul (rootP (m + 1)) (16 ^ m) (K2 * B), ← root_step m hm,
    ← cPow_mul (rootP (m + 1)) 16 (K1 * A), cPow_add (rootP (m + 1)) (16 * (K1 * A)) (K1 * B), ← cMul_assoc,
    cMul_comm (cPowM31 (rootP (m + 1)) (K1 * B))]

/-! ### Unreduced coefficient bookkeeping -/

def eReP (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) : Int :=
  nttReM31 k2 b * (twidP m k1 b).1 - nttImM31 k2 b * (twidP m k1 b).2
def eImP (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) : Int :=
  nttReM31 k2 b * (twidP m k1 b).2 + nttImM31 k2 b * (twidP m k1 b).1
def fReP (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) (a : Fin (16 ^ m)) : Int :=
  eReP m k1 k2 b * nttReP m k1 a - eImP m k1 k2 b * nttImP m k1 a
def fImP (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) (a : Fin (16 ^ m)) : Int :=
  eReP m k1 k2 b * nttImP m k1 a + eImP m k1 k2 b * nttReP m k1 a

theorem term2P (m : Nat)
    (hA : ∀ (yRe yIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)),
      (netP m yRe yIm r).1 = dftReP m yRe yIm r ∧ (netP m yRe yIm r).2 = dftImP m yRe yIm r)
    (xRe xIm : Fin (16 ^ (m + 1)) → Int) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) :
    (nttReM31 k2 b * (stageAtP m xRe xIm b k1).1 - nttImM31 k2 b * (stageAtP m xRe xIm b k1).2) % pM31Int =
        (sumP m (fun a => fReP m k1 k2 b a * xRe (idxP m a b) - fImP m k1 k2 b a * xIm (idxP m a b))) % pM31Int ∧
      (nttReM31 k2 b * (stageAtP m xRe xIm b k1).2 + nttImM31 k2 b * (stageAtP m xRe xIm b k1).1) % pM31Int =
        (sumP m (fun a => fReP m k1 k2 b a * xIm (idxP m a b) + fImP m k1 k2 b a * xRe (idxP m a b))) % pM31Int := by
  have h1 := hA (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1
  have hX : (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1).1 % pM31Int =
      (sumP m (fun a => nttReP m k1 a * xRe (idxP m a b) - nttImP m k1 a * xIm (idxP m a b))) % pM31Int := by
    rw [h1.1]
    exact Int.emod_emod _ _
  have hY : (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1).2 % pM31Int =
      (sumP m (fun a => nttReP m k1 a * xIm (idxP m a b) + nttImP m k1 a * xRe (idxP m a b))) % pM31Int := by
    rw [h1.2]
    exact Int.emod_emod _ _
  have hB := modP_lin_l (twidP m k1 b).1 (twidP m k1 b).2 hX hY
  have hT1 : (stageAtP m xRe xIm b k1).1 % pM31Int =
      ((twidP m k1 b).1 * sumP m (fun a => nttReP m k1 a * xRe (idxP m a b) - nttImP m k1 a * xIm (idxP m a b)) -
        (twidP m k1 b).2 * sumP m (fun a => nttReP m k1 a * xIm (idxP m a b) + nttImP m k1 a * xRe (idxP m a b)))
        % pM31Int := by
    show ((twidP m k1 b).1 * (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1).1 -
      (twidP m k1 b).2 * (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1).2) % pM31Int % pM31Int = _
    rw [Int.emod_emod]
    exact hB.1
  have hT2 : (stageAtP m xRe xIm b k1).2 % pM31Int =
      ((twidP m k1 b).1 * sumP m (fun a => nttReP m k1 a * xIm (idxP m a b) + nttImP m k1 a * xRe (idxP m a b)) +
        (twidP m k1 b).2 * sumP m (fun a => nttReP m k1 a * xRe (idxP m a b) - nttImP m k1 a * xIm (idxP m a b)))
        % pM31Int := by
    show ((twidP m k1 b).1 * (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1).2 +
      (twidP m k1 b).2 * (netP m (fun a => xRe (idxP m a b)) (fun a => xIm (idxP m a b)) k1).1) % pM31Int % pM31Int = _
    rw [Int.emod_emod]
    exact hB.2
  have hA' := modP_lin_l (nttReM31 k2 b) (nttImM31 k2 b) hT1 hT2
  constructor
  · rw [hA'.1, pointP_re, pull_inP]
    exact congrArg (· % pM31Int) (sumP_congr _ _ _ (fun a => pointP_re _ _ _ _ _ _))
  · rw [hA'.2, pointP_im, pull_in_addP]
    exact congrArg (· % pM31Int) (sumP_congr _ _ _ (fun a => pointP_im2 _ _ _ _ _ _))

theorem term1P (m : Nat) (hm : m + 1 ≤ 7) (xRe xIm : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1)))
    (a : Fin (16 ^ m)) (b : Fin 16) :
    (fReP m (loQ m k) (hiQ m k) b a * xRe (idxP m a b) - fImP m (loQ m k) (hiQ m k) b a * xIm (idxP m a b)) % pM31Int =
        (nttReP (m + 1) k (idxP m a b) * xRe (idxP m a b) - nttImP (m + 1) k (idxP m a b) * xIm (idxP m a b))
          % pM31Int ∧
      (fReP m (loQ m k) (hiQ m k) b a * xIm (idxP m a b) + fImP m (loQ m k) (hiQ m k) b a * xRe (idxP m a b)) % pM31Int =
        (nttReP (m + 1) k (idxP m a b) * xIm (idxP m a b) + nttImP (m + 1) k (idxP m a b) * xRe (idxP m a b))
          % pM31Int := by
  have hkv : k.val = 16 ^ m * (hiQ m k).val + (loQ m k).val := (Nat.div_add_mod k.val (16 ^ m)).symm
  have hD : cPowM31 (rootP (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1)) =
      cMulM31 (cMulM31 (cPowM31 zetaM31 (((hiQ m k).val * b.val) % 16)) (twidP m (loQ m k) b))
        (cPowM31 (rootP m) (((loQ m k).val * a.val) % 16 ^ m)) := by
    rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, hkv]
    exact net_twiddle m hm _ _ _ _
  have hc := cmulP3 (cPowM31 zetaM31 (((hiQ m k).val * b.val) % 16)) (twidP m (loQ m k) b)
    (cPowM31 (rootP m) (((loQ m k).val * a.val) % 16 ^ m))
  unfold nttReP nttImP
  rw [hD]
  unfold fReP fImP eReP eImP nttReM31 nttImM31 nttReP nttImP
  exact ⟨cm_sub_congr (mulP_congr_r _ hc.1.symm) (mulP_congr_r _ hc.2.symm),
    cm_add_congr (mulP_congr_r _ hc.1.symm) (mulP_congr_r _ hc.2.symm)⟩

/-! ### Network = stated DFT, at every level -/

/-- **For every m <= 7**, the depth-m network built from the base's lowered 16-point kernel computes the level-m
    stated circle DFT over F_p[i] exactly, for every integer input (by induction on m). -/
theorem netP_eq_dftP : ∀ m : Nat, m ≤ 7 → ∀ (xRe xIm : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)),
    (netP m xRe xIm k).1 = dftReP m xRe xIm k ∧ (netP m xRe xIm k).2 = dftImP m xRe xIm k := by
  intro m
  induction m with
  | zero =>
    intro _ xRe xIm k
    first
      | (constructor <;> simp only [netP, dftReP, dftImP, sumP, nttReP, nttImP, Nat.mul_zero, Nat.zero_mod, cPow_zero,
          Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero])
      | (constructor <;> simp [netP, dftReP, dftImP, sumP, nttReP, nttImP, cPow_zero])
  | succ m ih =>
    intro hm xRe xIm k
    have hA := ih (by omega)
    have h2 := stageC_eqP m xRe xIm k
    unfold dftReP dftImP
    rw [h2.1, h2.2]
    constructor
    · apply mod_sum16_congr_c; intro b
      rw [(term2P m hA xRe xIm (loQ m k) (hiQ m k) b).1]
      apply sumP_mod_congr; intro a
      exact (term1P m hm xRe xIm k a b).1
    · apply mod_sum16_congr_c; intro b
      rw [(term2P m hA xRe xIm (loQ m k) (hiQ m k) b).2]
      apply sumP_mod_congr; intro a
      exact (term1P m hm xRe xIm k a b).2

/-! ### Instances by specialisation (no per-N compute) -/

theorem net256_eq_dft (xRe xIm : Fin (16 ^ 2) → Int) (k : Fin (16 ^ 2)) :
    (netP 2 xRe xIm k).1 = dftReP 2 xRe xIm k ∧ (netP 2 xRe xIm k).2 = dftImP 2 xRe xIm k :=
  netP_eq_dftP 2 (by decide) xRe xIm k

theorem net4096_eq_dft (xRe xIm : Fin (16 ^ 3) → Int) (k : Fin (16 ^ 3)) :
    (netP 3 xRe xIm k).1 = dftReP 3 xRe xIm k ∧ (netP 3 xRe xIm k).2 = dftImP 3 xRe xIm k :=
  netP_eq_dftP 3 (by decide) xRe xIm k

/-- N = 16^5 = 2^20. -/
theorem net2p20_eq_dft (xRe xIm : Fin (16 ^ 5) → Int) (k : Fin (16 ^ 5)) :
    (netP 5 xRe xIm k).1 = dftReP 5 xRe xIm k ∧ (netP 5 xRe xIm k).2 = dftImP 5 xRe xIm k :=
  netP_eq_dftP 5 (by decide) xRe xIm k

end ZKFieldOMMAM31Param
