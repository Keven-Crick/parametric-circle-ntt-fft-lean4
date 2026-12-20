/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamIKernel

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-! ### The inverse network -/

def itwidP (m : Nat) (k1 : Fin (16 ^ m)) (b : Fin 16) : Int × Int :=
  cPowM31 (irootP (m + 1)) ((k1.val * b.val) % 16 ^ (m + 1))

def iNetP : (m : Nat) → (Fin (16 ^ m) → Int) → (Fin (16 ^ m) → Int) → Fin (16 ^ m) → Int × Int
  | 0, yRe, yIm, _ => (yRe ⟨0, by decide⟩ % pM31Int, yIm ⟨0, by decide⟩ % pM31Int)
  | m + 1, yRe, yIm, k =>
    iKernel
      (fun b => (cMulM31 (itwidP m (loQ m k) b)
        (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) (loQ m k))).1)
      (fun b => (cMulM31 (itwidP m (loQ m k) b)
        (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) (loQ m k))).2)
      (hiQ m k)

def istageP (m : Nat) (yRe yIm : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) : Int × Int :=
  cMulM31 (itwidP m k1 b) (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1)

theorem iNetP_succ (m : Nat) (yRe yIm : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    iNetP (m + 1) yRe yIm k =
      iKernel (fun b => (istageP m yRe yIm b (loQ m k)).1) (fun b => (istageP m yRe yIm b (loQ m k)).2) (hiQ m k) := rfl

theorem istageP_bounds (m : Nat) (yRe yIm : Fin (16 ^ (m + 1)) → Int) (b : Fin 16) (k1 : Fin (16 ^ m)) :
    (-pM31Int ≤ (istageP m yRe yIm b k1).1 ∧ (istageP m yRe yIm b k1).1 ≤ pM31Int) ∧
      (-pM31Int ≤ (istageP m yRe yIm b k1).2 ∧ (istageP m yRe yIm b k1).2 ≤ pM31Int) := by
  first
    | (unfold istageP cMulM31; exact ⟨emodP_bounds _, emodP_bounds _⟩)
    | exact ⟨emodP_bounds _, emodP_bounds _⟩

theorem istageC_eq (m : Nat) (yRe yIm : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1))) :
    (iNetP (m + 1) yRe yIm k).1 =
        (sum16 (fun b => iRe16 (hiQ m k) b * (istageP m yRe yIm b (loQ m k)).1 -
          iIm16 (hiQ m k) b * (istageP m yRe yIm b (loQ m k)).2)) % pM31Int ∧
      (iNetP (m + 1) yRe yIm k).2 =
        (sum16 (fun b => iRe16 (hiQ m k) b * (istageP m yRe yIm b (loQ m k)).2 +
          iIm16 (hiQ m k) b * (istageP m yRe yIm b (loQ m k)).1)) % pM31Int := by
  rw [iNetP_succ]
  exact iKernel_exact _ _ (fun c => (istageP_bounds m yRe yIm c (loQ m k)).1)
    (fun c => (istageP_bounds m yRe yIm c (loQ m k)).2) (hiQ m k)

theorem iNetP_red (m : Nat) (yRe yIm : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) :
    (iNetP m yRe yIm k).1 % pM31Int = (iNetP m yRe yIm k).1 ∧
      (iNetP m yRe yIm k).2 % pM31Int = (iNetP m yRe yIm k).2 := by
  cases m with
  | zero => exact ⟨Int.emod_emod _ _, Int.emod_emod _ _⟩
  | succ m =>
    rw [iNetP_succ]
    unfold iKernel
    dsimp only
    rw [(foldM31Canon_exact _).1, (foldM31Canon_exact _).1, Int.emod_emod, Int.emod_emod]
    exact ⟨rfl, rfl⟩

/-! ### The unscaled conjugate-root transform -/

def iuRe (m : Nat) (yRe yIm : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) : Int :=
  sumP m (fun c => (cPowM31 (irootP m) ((k.val * c.val) % 16 ^ m)).1 * yRe c -
    (cPowM31 (irootP m) ((k.val * c.val) % 16 ^ m)).2 * yIm c)
def iuIm (m : Nat) (yRe yIm : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) : Int :=
  sumP m (fun c => (cPowM31 (irootP m) ((k.val * c.val) % 16 ^ m)).1 * yIm c +
    (cPowM31 (irootP m) ((k.val * c.val) % 16 ^ m)).2 * yRe c)

/-! ### Exponent bookkeeping -/

theorem zexpI (t : Nat) : (16 - t % 16) % 16 = (15 * t) % 16 := by
  omega

theorem inet_twiddle (m : Nat) (hm : m + 1 ≤ 7) (K1 K2 A B : Nat) :
    cPowM31 (irootP (m + 1)) (((16 ^ m * K2 + K1) * (16 * A + B)) % 16 ^ (m + 1)) =
      cMulM31 (cMulM31 (cPowM31 zetaM31 ((16 - (K2 * B) % 16) % 16))
          (cPowM31 (irootP (m + 1)) ((K1 * B) % 16 ^ (m + 1))))
        (cPowM31 (irootP m) ((K1 * A) % 16 ^ m)) := by
  rw [← z_modI (m + 1) hm ((16 ^ m * K2 + K1) * (16 * A + B)), eP,
    cPow_add (irootP (m + 1)) (16 ^ (m + 1) * (K2 * A) + 16 ^ m * (K2 * B)) (16 * (K1 * A) + K1 * B),
    cPow_add (irootP (m + 1)) (16 ^ (m + 1) * (K2 * A)) (16 ^ m * (K2 * B)),
    cPow_mul (irootP (m + 1)) (16 ^ (m + 1)) (K2 * A), irootP_ord (m + 1) hm, cPow_one_base, cMul_one_left, cPow_red,
    zexpI (K2 * B), ← zM_mod16 (15 * (K2 * B)), cPow_mul zetaM31 15 (K2 * B), ← iroot_tower m hm,
    ← cPow_mul (irootP (m + 1)) (16 ^ m) (K2 * B),
    ← z_modI (m + 1) hm (K1 * B), ← z_modI m (by omega) (K1 * A), ← iroot_step m hm,
    ← cPow_mul (irootP (m + 1)) 16 (K1 * A), cPow_add (irootP (m + 1)) (16 * (K1 * A)) (K1 * B), ← cMul_assoc,
    cMul_comm (cPowM31 (irootP (m + 1)) (K1 * B))]

/-! ### Unreduced coefficient bookkeeping -/

def zI (k2 b : Fin 16) : Int × Int := cPowM31 zetaM31 ((16 - (k2.val * b.val) % 16) % 16)
def wI (m : Nat) (k1 a : Fin (16 ^ m)) : Int × Int := cPowM31 (irootP m) ((k1.val * a.val) % 16 ^ m)
def eReI (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) : Int :=
  (zI k2 b).1 * (itwidP m k1 b).1 - (zI k2 b).2 * (itwidP m k1 b).2
def eImI (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) : Int :=
  (zI k2 b).1 * (itwidP m k1 b).2 + (zI k2 b).2 * (itwidP m k1 b).1
def fReI (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) (a : Fin (16 ^ m)) : Int :=
  eReI m k1 k2 b * (wI m k1 a).1 - eImI m k1 k2 b * (wI m k1 a).2
def fImI (m : Nat) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) (a : Fin (16 ^ m)) : Int :=
  eReI m k1 k2 b * (wI m k1 a).2 + eImI m k1 k2 b * (wI m k1 a).1

theorem pull_scalar_sub (B1 B2 t U1 U2 : Int) : B1 * (t * U1) - B2 * (t * U2) = t * (B1 * U1 - B2 * U2) := by
  rw [Int.mul_left_comm B1 t U1, Int.mul_left_comm B2 t U2, ← Int.mul_sub]

theorem pull_scalar_add (B1 B2 t U1 U2 : Int) : B1 * (t * U2) + B2 * (t * U1) = t * (B1 * U2 + B2 * U1) := by
  rw [Int.mul_left_comm B1 t U2, Int.mul_left_comm B2 t U1, ← Int.mul_add]

/-- Inverse stage C at column b, both scalars pulled out: 16^-1 (kernel entries) and (16^m)^-1 (induction hypothesis). -/
theorem iterm2 (m : Nat)
    (hA : ∀ (yRe yIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)),
      (iNetP m yRe yIm r).1 % pM31Int = (invP m * iuRe m yRe yIm r) % pM31Int ∧
      (iNetP m yRe yIm r).2 % pM31Int = (invP m * iuIm m yRe yIm r) % pM31Int)
    (yRe yIm : Fin (16 ^ (m + 1)) → Int) (k1 : Fin (16 ^ m)) (k2 b : Fin 16) :
    (iRe16 k2 b * (istageP m yRe yIm b k1).1 - iIm16 k2 b * (istageP m yRe yIm b k1).2) % pM31Int =
        (inv16M31 * invP m *
          sumP m (fun a => fReI m k1 k2 b a * yRe (idxP m a b) - fImI m k1 k2 b a * yIm (idxP m a b))) % pM31Int ∧
      (iRe16 k2 b * (istageP m yRe yIm b k1).2 + iIm16 k2 b * (istageP m yRe yIm b k1).1) % pM31Int =
        (inv16M31 * invP m *
          sumP m (fun a => fReI m k1 k2 b a * yIm (idxP m a b) + fImI m k1 k2 b a * yRe (idxP m a b))) % pM31Int := by
  have h1 := hA (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1
  have hB := modP_lin_l (itwidP m k1 b).1 (itwidP m k1 b).2 h1.1 h1.2
  have hT1 : (istageP m yRe yIm b k1).1 % pM31Int =
      (invP m * ((itwidP m k1 b).1 * iuRe m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1 -
        (itwidP m k1 b).2 * iuIm m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1)) % pM31Int := by
    show ((itwidP m k1 b).1 * (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1).1 -
      (itwidP m k1 b).2 * (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1).2) % pM31Int % pM31Int = _
    rw [Int.emod_emod, hB.1, pull_scalar_sub]
  have hT2 : (istageP m yRe yIm b k1).2 % pM31Int =
      (invP m * ((itwidP m k1 b).1 * iuIm m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1 +
        (itwidP m k1 b).2 * iuRe m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1)) % pM31Int := by
    show ((itwidP m k1 b).1 * (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1).2 +
      (itwidP m k1 b).2 * (iNetP m (fun a => yRe (idxP m a b)) (fun a => yIm (idxP m a b)) k1).1) % pM31Int % pM31Int = _
    rw [Int.emod_emod, hB.2, pull_scalar_add]
  have hZ := modP_lin_l (zI k2 b).1 (zI k2 b).2 hT1 hT2
  have hre16 : iRe16 k2 b = (inv16M31 * (zI k2 b).1) % pM31Int := rfl
  have him16 : iIm16 k2 b = (inv16M31 * (zI k2 b).2) % pM31Int := rfl
  constructor
  · rw [hre16, him16, scalP_re, cm_mul_emod_inner, mulP_congr_l inv16M31 hZ.1, pull_scalar_sub, ← Int.mul_assoc]
    unfold iuRe iuIm
    rw [pointP_re, pull_inP]
    exact congrArg (fun z => (inv16M31 * invP m * z) % pM31Int) (sumP_congr _ _ _ (fun a => pointP_re _ _ _ _ _ _))
  · rw [hre16, him16, scalP_im, cm_mul_emod_inner, mulP_congr_l inv16M31 hZ.2, pull_scalar_add, ← Int.mul_assoc]
    unfold iuRe iuIm
    rw [pointP_im, pull_in_addP]
    exact congrArg (fun z => (inv16M31 * invP m * z) % pM31Int) (sumP_congr _ _ _ (fun a => pointP_im2 _ _ _ _ _ _))

theorem iterm1 (m : Nat) (hm : m + 1 ≤ 7) (yRe yIm : Fin (16 ^ (m + 1)) → Int) (k : Fin (16 ^ (m + 1)))
    (a : Fin (16 ^ m)) (b : Fin 16) :
    (fReI m (loQ m k) (hiQ m k) b a * yRe (idxP m a b) - fImI m (loQ m k) (hiQ m k) b a * yIm (idxP m a b)) % pM31Int =
        ((cPowM31 (irootP (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1))).1 * yRe (idxP m a b) -
          (cPowM31 (irootP (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1))).2 * yIm (idxP m a b)) % pM31Int ∧
      (fReI m (loQ m k) (hiQ m k) b a * yIm (idxP m a b) + fImI m (loQ m k) (hiQ m k) b a * yRe (idxP m a b)) % pM31Int =
        ((cPowM31 (irootP (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1))).1 * yIm (idxP m a b) +
          (cPowM31 (irootP (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1))).2 * yRe (idxP m a b)) % pM31Int := by
  have hkv : k.val = 16 ^ m * (hiQ m k).val + (loQ m k).val := (Nat.div_add_mod k.val (16 ^ m)).symm
  have hD : cPowM31 (irootP (m + 1)) ((k.val * (idxP m a b).val) % 16 ^ (m + 1)) =
      cMulM31 (cMulM31 (zI (hiQ m k) b) (itwidP m (loQ m k) b)) (wI m (loQ m k) a) := by
    rw [show (idxP m a b).val = 16 * a.val + b.val from rfl, hkv]
    exact inet_twiddle m hm _ _ _ _
  have hc := cmulP3 (zI (hiQ m k) b) (itwidP m (loQ m k) b) (wI m (loQ m k) a)
  rw [hD]
  unfold fReI fImI eReI eImI
  exact ⟨cm_sub_congr (mulP_congr_r _ hc.1.symm) (mulP_congr_r _ hc.2.symm),
    cm_add_congr (mulP_congr_r _ hc.1.symm) (mulP_congr_r _ hc.2.symm)⟩

/-! ### The inverse network = scaled conjugate-root transform, at every level -/

theorem iNetP_eq : ∀ m : Nat, m ≤ 7 → ∀ (yRe yIm : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)),
    (iNetP m yRe yIm k).1 % pM31Int = (invP m * iuRe m yRe yIm k) % pM31Int ∧
    (iNetP m yRe yIm k).2 % pM31Int = (invP m * iuIm m yRe yIm k) % pM31Int := by
  intro m
  induction m with
  | zero =>
    intro _ yRe yIm k
    first
      | (constructor <;> simp only [iNetP, iuRe, iuIm, sumP, Nat.mul_zero, Nat.zero_mod, cPow_zero,
          Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero] <;>
         rw [Int.emod_emod, Int.mul_emod (invP 0), show invP 0 % pM31Int = 1 by decide +kernel, Int.one_mul, Int.emod_emod])
      | (constructor <;> simp [iNetP, iuRe, iuIm, sumP, cPow_zero] <;>
         rw [Int.mul_emod (invP 0), show invP 0 % pM31Int = 1 by decide +kernel, Int.one_mul, Int.emod_emod])
  | succ m ih =>
    intro hm yRe yIm k
    have hA := ih (by omega)
    have h2 := istageC_eq m yRe yIm k
    constructor
    · rw [h2.1, Int.emod_emod,
        mod_sum16_congr_c pM31Int _ _ (fun b => (iterm2 m hA yRe yIm (loQ m k) (hiQ m k) b).1),
        sum16_mul_left_c, mulP_congr_r _ (invP_succ m hm)]
      apply mulP_congr_l
      unfold iuRe
      apply mod_sum16_congr_c; intro b
      apply sumP_mod_congr; intro a
      exact (iterm1 m hm yRe yIm k a b).1
    · rw [h2.2, Int.emod_emod,
        mod_sum16_congr_c pM31Int _ _ (fun b => (iterm2 m hA yRe yIm (loQ m k) (hiQ m k) b).2),
        sum16_mul_left_c, mulP_congr_r _ (invP_succ m hm)]
      apply mulP_congr_l
      unfold iuIm
      apply mod_sum16_congr_c; intro b
      apply sumP_mod_congr; intro a
      exact (iterm1 m hm yRe yIm k a b).2

/-! ### Tie to the gated stated inverse idftReP / idftImP -/

theorem pow_eq_of_comp (m : Nat) (hm : m ≤ 7) (A B T q1 q2 : Nat)
    (h1 : A + T = 16 ^ m * q1) (h2 : B + T = 16 ^ m * q2) : cPowM31 (rootP m) A = cPowM31 (rootP m) B := by
  have hz : ∀ q : Nat, cPowM31 (rootP m) (16 ^ m * q) = (1, 0) := fun q => by
    rw [cPow_mul, rootP_ord m hm, cPow_one_base]
  calc cPowM31 (rootP m) A
      = cMulM31 (cPowM31 (rootP m) A) (1, 0) := by rw [cMul_one_right, cPow_red]
    _ = cMulM31 (cPowM31 (rootP m) A) (cPowM31 (rootP m) (B + T)) := by rw [h2, hz]
    _ = cPowM31 (rootP m) (A + (B + T)) := (cPow_add _ _ _).symm
    _ = cPowM31 (rootP m) (16 ^ m * q1 + B) := by rw [show A + (B + T) = (A + T) + B by omega, h1]
    _ = cMulM31 (cPowM31 (rootP m) (16 ^ m * q1)) (cPowM31 (rootP m) B) := cPow_add _ _ _
    _ = cPowM31 (rootP m) B := by rw [hz, cMul_one_left, cPow_red]

/-- The conjugate-root entry equals the stated inverse entry: irootP^(k c) = rootP^((16^m - k) c). -/
theorem iroot_entry (m : Nat) (hm : m ≤ 7) (k c : Fin (16 ^ m)) :
    cPowM31 (irootP m) ((k.val * c.val) % 16 ^ m) = cPowM31 (rootP m) (((16 ^ m - k.val) * c.val) % 16 ^ m) := by
  rw [← z_modI m hm, ← z_modP m hm, irootP_pow]
  have hX := pos16 m
  have hk := k.isLt
  apply pow_eq_of_comp m hm _ _ (k.val * c.val) (k.val * c.val) c.val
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

/-- **For every m <= 7**, the dedicated inverse network (own inverse butterflies) computes the level-m stated inverse. -/
theorem iNetP_eq_idftP (m : Nat) (hm : m ≤ 7) (yRe yIm : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) :
    (iNetP m yRe yIm k).1 = idftReP m yRe yIm k ∧ (iNetP m yRe yIm k).2 = idftImP m yRe yIm k := by
  have hq := iNetP_eq m hm yRe yIm k
  have hr := iNetP_red m yRe yIm k
  constructor
  · rw [← hr.1, hq.1]
    unfold iuRe idftReP
    rw [← sumP_mul_left]
    apply sumP_mod_congr; intro c
    unfold inttReP inttImP
    rw [scalP_re, cm_mul_emod_inner, iroot_entry m hm k c]
  · rw [← hr.2, hq.2]
    unfold iuIm idftImP
    rw [← sumP_mul_left]
    apply sumP_mod_congr; intro c
    unfold inttReP inttImP
    rw [scalP_im, cm_mul_emod_inner, iroot_entry m hm k c]

/-- **Round trip through BOTH dedicated networks**, every m <= 7: iNetP (netP x) = x on every canonical input. -/
theorem dataflow_roundtripP (m : Nat) (hm : m ≤ 7) (xRe xIm : Fin (16 ^ m) → Int)
    (hRe : ∀ c : Fin (16 ^ m), 0 ≤ xRe c ∧ xRe c < pM31Int)
    (hIm : ∀ c : Fin (16 ^ m), 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ m)) :
    (iNetP m (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i).1 = xRe i ∧
    (iNetP m (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i).2 = xIm i := by
  have h1 := iNetP_eq_idftP m hm (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i
  have h2 := netP_roundtrip m hm xRe xIm hRe hIm i
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem iNet256_eq (yRe yIm : Fin (16 ^ 2) → Int) (k : Fin (16 ^ 2)) :
    (iNetP 2 yRe yIm k).1 = idftReP 2 yRe yIm k ∧ (iNetP 2 yRe yIm k).2 = idftImP 2 yRe yIm k :=
  iNetP_eq_idftP 2 (by decide) yRe yIm k

theorem iNet4096_eq (yRe yIm : Fin (16 ^ 3) → Int) (k : Fin (16 ^ 3)) :
    (iNetP 3 yRe yIm k).1 = idftReP 3 yRe yIm k ∧ (iNetP 3 yRe yIm k).2 = idftImP 3 yRe yIm k :=
  iNetP_eq_idftP 3 (by decide) yRe yIm k

/-- N = 16^5 = 2^20. -/
theorem iNet2p20_eq (yRe yIm : Fin (16 ^ 5) → Int) (k : Fin (16 ^ 5)) :
    (iNetP 5 yRe yIm k).1 = idftReP 5 yRe yIm k ∧ (iNetP 5 yRe yIm k).2 = idftImP 5 yRe yIm k :=
  iNetP_eq_idftP 5 (by decide) yRe yIm k

end ZKFieldOMMAM31Param
