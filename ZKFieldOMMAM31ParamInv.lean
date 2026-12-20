/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31ParamNet

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-! ### The level-m inverse scale and inverse DFT -/

def invP (m : Nat) : Int := ((2 ^ (31 - 4 * m) : Nat) : Int)

theorem invP_ok (m : Nat) (hm : m ≤ 7) : (((16 ^ m : Nat) : Int) * invP m) % pM31Int = 1 := by
  unfold invP
  first
    | rw [← Int.ofNat_mul]
    | rw [← Int.natCast_mul]
  rw [e16 m, ← Nat.pow_add, show 4 * m + (31 - 4 * m) = 31 by omega]
  decide +kernel

def inttReP (m : Nat) (r c : Fin (16 ^ m)) : Int :=
  (invP m * (cPowM31 (rootP m) (((16 ^ m - r.val) * c.val) % 16 ^ m)).1) % pM31Int
def inttImP (m : Nat) (r c : Fin (16 ^ m)) : Int :=
  (invP m * (cPowM31 (rootP m) (((16 ^ m - r.val) * c.val) % 16 ^ m)).2) % pM31Int

def idftReP (m : Nat) (yRe yIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun c => inttReP m r c * yRe c - inttImP m r c * yIm c)) % pM31Int
def idftImP (m : Nat) (yRe yIm : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun c => inttReP m r c * yIm c + inttImP m r c * yRe c)) % pM31Int

/-! ### Helpers (copies) -/

theorem scalP_re (s a b c e p : Int) :
    ((s * a) % p * b - (s * c) % p * e) % p = (s * ((a * b - c * e) % p)) % p := by
  rw [cm_sub_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _), cm_mul_emod_inner, Int.mul_sub,
    Int.mul_assoc, Int.mul_assoc]

theorem scalP_im (s a b c e p : Int) :
    ((s * a) % p * b + (s * c) % p * e) % p = (s * ((a * b + c * e) % p)) % p := by
  rw [cm_add_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _), cm_mul_emod_inner, Int.mul_add,
    Int.mul_assoc, Int.mul_assoc]

theorem term_congr_subP {c1 c2 d p : Int} (xr xi : Int) (h1 : c1 % p = d) (h2 : c2 % p = 0) :
    (c1 * xr - c2 * xi) % p = (d * xr) % p := by
  have e1 : (c1 * xr) % p = (d * xr) % p := by
    rw [Int.mul_emod c1 xr p, h1, cm_mul_emod_inner]
  have e2 : (c2 * xi) % p = 0 := by
    rw [Int.mul_emod c2 xi p, h2, Int.zero_mul, Int.zero_emod]
  rw [Int.sub_emod (c1 * xr) (c2 * xi) p, e1, e2, Int.sub_zero, Int.emod_emod]

theorem term_congr_addP {c1 c2 d p : Int} (xr xi : Int) (h1 : c1 % p = d) (h2 : c2 % p = 0) :
    (c2 * xr + c1 * xi) % p = (d * xi) % p := by
  have e1 : (c1 * xi) % p = (d * xi) % p := by
    rw [Int.mul_emod c1 xi p, h1, cm_mul_emod_inner]
  have e2 : (c2 * xr) % p = 0 := by
    rw [Int.mul_emod c2 xr p, h2, Int.zero_mul, Int.zero_emod]
  rw [Int.add_emod (c2 * xr) (c1 * xi) p, e2, e1, Int.zero_add, Int.emod_emod]

/-! ### Exponent combination (exact Nat identity, then one reduction lemma) -/

theorem exp_combP (X i j k : Nat) (hi : i < X) : (X - i) * k + k * j = (j + X - i) * k := by
  rw [Nat.sub_mul, Nat.mul_comm k j, Nat.sub_mul, Nat.add_mul]
  have h : i * k ≤ X * k := Nat.mul_le_mul_right k (Nat.le_of_lt hi)
  revert h
  generalize i * k = a
  generalize X * k = b
  generalize j * k = c
  intro h
  omega

theorem hXYP (m : Nat) (hm : m ≤ 7) (i j k : Fin (16 ^ m)) :
    cMulM31 (cPowM31 (rootP m) (((16 ^ m - i.val) * k.val) % 16 ^ m)) (cPowM31 (rootP m) ((k.val * j.val) % 16 ^ m)) =
      cPowM31 (rootP m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m) := by
  rw [← z_modP m hm ((16 ^ m - i.val) * k.val), ← z_modP m hm (k.val * j.val), ← cPow_add,
    exp_combP (16 ^ m) i.val j.val k.val i.isLt, ← nat_mulmodP (j.val + 16 ^ m - i.val) k.val (16 ^ m),
    ← z_modP m hm ((j.val + 16 ^ m - i.val) * k.val)]

/-! ### Orthogonality at every level -/

theorem htermP_re (m : Nat) (hm : m ≤ 7) (i j : Fin (16 ^ m)) : ∀ k : Fin (16 ^ m),
    (inttReP m i k * nttReP m k j - inttImP m i k * nttImP m k j) % pM31Int =
      (invP m * (cPowM31 (rootP m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m)).1) % pM31Int := by
  intro k
  rw [← hXYP m hm i j k]
  unfold inttReP inttImP nttReP nttImP
  rw [scalP_re]
  try rfl

theorem htermP_im (m : Nat) (hm : m ≤ 7) (i j : Fin (16 ^ m)) : ∀ k : Fin (16 ^ m),
    (inttReP m i k * nttImP m k j + inttImP m i k * nttReP m k j) % pM31Int =
      (invP m * (cPowM31 (rootP m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m)).2) % pM31Int := by
  intro k
  rw [← hXYP m hm i j k]
  unfold inttReP inttImP nttReP nttImP
  rw [scalP_im]
  try rfl

theorem orthoP (m : Nat) (hm : m ≤ 7) : ∀ i j : Fin (16 ^ m),
    (sumP m (fun k => inttReP m i k * nttReP m k j - inttImP m i k * nttImP m k j)) % pM31Int =
        (if i = j then 1 else 0) ∧
      (sumP m (fun k => inttReP m i k * nttImP m k j + inttImP m i k * nttReP m k j)) % pM31Int = 0 := by
  intro i j
  have hg := geoP m hm ((j.val + 16 ^ m - i.val) % 16 ^ m) (Nat.mod_lt _ (pos16 m))
  constructor
  · rw [sumP_mod_congr pM31Int m _ _ (htermP_re m hm i j), sumP_mul_left,
      ← cm_mul_emod_inner (invP m)
        (sumP m (fun k => (cPowM31 (rootP m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m)).1)) pM31Int,
      hg.1]
    by_cases h : i = j
    · have h0 : (j.val + 16 ^ m - i.val) % 16 ^ m = 0 := by
        rw [h, Nat.add_sub_cancel_left, Nat.mod_self]
      rw [ite_eq_left h0, ite_eq_left h, Int.mul_comm]
      exact invP_ok m hm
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
  · rw [sumP_mod_congr pM31Int m _ _ (htermP_im m hm i j), sumP_mul_left,
      ← cm_mul_emod_inner (invP m)
        (sumP m (fun k => (cPowM31 (rootP m) (((j.val + 16 ^ m - i.val) % 16 ^ m * k.val) % 16 ^ m)).2)) pM31Int,
      hg.2, Int.mul_zero, Int.zero_emod]

/-! ### Sum swap and delta at every level (by induction) -/

theorem s16_sP_swap : ∀ (m : Nat) (F : Fin 16 → Fin (16 ^ m) → Int),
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

theorem sP_swap : ∀ (m : Nat) (F : Fin (16 ^ m) → Fin (16 ^ m) → Int),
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
            (s16_sP_swap m (fun b' a => sumP m (fun a' => F (idxP m a b) (idxP m a' b')))).symm)
      _ = sum16 (fun b => sum16 (fun b' => sumP m (fun a' => sumP m (fun a => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_congr_c (fun b => sum16_congr_c (fun b' => ih _))
      _ = sum16 (fun b' => sum16 (fun b => sumP m (fun a' => sumP m (fun a => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_sum16_swap_c _
      _ = sum16 (fun b' => sumP m (fun a' => sum16 (fun b => sumP m (fun a => F (idxP m a b) (idxP m a' b'))))) :=
          sum16_congr_c (fun b' => s16_sP_swap m _)

theorem sumP_delta : ∀ (m : Nat) (i : Fin (16 ^ m)) (x : Fin (16 ^ m) → Int),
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
          rw [← sumP_mul_left]
          apply sumP_congr; intro a
          rw [deltaP m i a b, Int.mul_assoc]
      _ = sum16 (fun b => (if loP m i = b then (1 : Int) else 0) * x (idxP m (hiP m i) b)) := by
          apply sum16_congr_c; intro b
          rw [ih (hiP m i) (fun a => x (idxP m a b))]
      _ = x (idxP m (hiP m i) (loP m i)) := sum16_delta_select_c (loP m i) (fun b => x (idxP m (hiP m i) b))
      _ = x i := by rw [idxP_hi_lo m i]

theorem expand_reP (m : Nat) (A B N M : Fin (16 ^ m) → Fin (16 ^ m) → Int) (xr xi : Fin (16 ^ m) → Int)
    (i : Fin (16 ^ m)) :
    sumP m (fun k => A i k * sumP m (fun j => N k j * xr j - M k j * xi j)
                  - B i k * sumP m (fun j => N k j * xi j + M k j * xr j)) =
    sumP m (fun j => sumP m (fun k => A i k * N k j - B i k * M k j) * xr j
                  - sumP m (fun k => A i k * M k j + B i k * N k j) * xi j) := by
  calc sumP m (fun k => A i k * sumP m (fun j => N k j * xr j - M k j * xi j)
                  - B i k * sumP m (fun j => N k j * xi j + M k j * xr j))
      = sumP m (fun k => sumP m (fun j => A i k * (N k j * xr j - M k j * xi j)
                  - B i k * (N k j * xi j + M k j * xr j))) :=
        sumP_congr _ _ _ (fun k => pull_inP m _ _ _ _)
    _ = sumP m (fun j => sumP m (fun k => A i k * (N k j * xr j - M k j * xi j)
                  - B i k * (N k j * xi j + M k j * xr j))) := sP_swap m _
    _ = sumP m (fun j => sumP m (fun k => (A i k * N k j - B i k * M k j) * xr j
                  - (A i k * M k j + B i k * N k j) * xi j)) :=
        sumP_congr _ _ _ (fun j => sumP_congr _ _ _ (fun k => pointP_re _ _ _ _ _ _))
    _ = sumP m (fun j => sumP m (fun k => A i k * N k j - B i k * M k j) * xr j
                  - sumP m (fun k => A i k * M k j + B i k * N k j) * xi j) :=
        sumP_congr _ _ _ (fun j => pull_outP m _ _ _ _)

theorem expand_imP (m : Nat) (A B N M : Fin (16 ^ m) → Fin (16 ^ m) → Int) (xr xi : Fin (16 ^ m) → Int)
    (i : Fin (16 ^ m)) :
    sumP m (fun k => A i k * sumP m (fun j => N k j * xi j + M k j * xr j)
                  + B i k * sumP m (fun j => N k j * xr j - M k j * xi j)) =
    sumP m (fun j => sumP m (fun k => A i k * M k j + B i k * N k j) * xr j
                  + sumP m (fun k => A i k * N k j - B i k * M k j) * xi j) := by
  calc sumP m (fun k => A i k * sumP m (fun j => N k j * xi j + M k j * xr j)
                  + B i k * sumP m (fun j => N k j * xr j - M k j * xi j))
      = sumP m (fun k => sumP m (fun j => A i k * (N k j * xi j + M k j * xr j)
                  + B i k * (N k j * xr j - M k j * xi j))) :=
        sumP_congr _ _ _ (fun k => pull_in_addP m _ _ _ _)
    _ = sumP m (fun j => sumP m (fun k => A i k * (N k j * xi j + M k j * xr j)
                  + B i k * (N k j * xr j - M k j * xi j))) := sP_swap m _
    _ = sumP m (fun j => sumP m (fun k => (A i k * M k j + B i k * N k j) * xr j
                  + (A i k * N k j - B i k * M k j) * xi j)) :=
        sumP_congr _ _ _ (fun j => sumP_congr _ _ _ (fun k => pointP_im _ _ _ _ _ _))
    _ = sumP m (fun j => sumP m (fun k => A i k * M k j + B i k * N k j) * xr j
                  + sumP m (fun k => A i k * N k j - B i k * M k j) * xi j) :=
        sumP_congr _ _ _ (fun j => pull_out_addP m _ _ _ _)

/-! ### Round trip at every level -/

/-- **For every m <= 7**, the level-m inverse recovers every canonical complex input exactly. -/
theorem roundtripP (m : Nat) (hm : m ≤ 7) (xRe xIm : Fin (16 ^ m) → Int)
    (hRe : ∀ c : Fin (16 ^ m), 0 ≤ xRe c ∧ xRe c < pM31Int)
    (hIm : ∀ c : Fin (16 ^ m), 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ m)) :
    idftReP m (dftReP m xRe xIm) (dftImP m xRe xIm) i = xRe i ∧
    idftImP m (dftReP m xRe xIm) (dftImP m xRe xIm) i = xIm i := by
  have horth := orthoP m hm
  unfold idftReP idftImP dftReP dftImP
  constructor
  · rw [sumP_mod_congr pM31Int m _
          (fun k => inttReP m i k * sumP m (fun j => nttReP m k j * xRe j - nttImP m k j * xIm j)
                  - inttImP m i k * sumP m (fun j => nttReP m k j * xIm j + nttImP m k j * xRe j))
          (fun k => cm_sub_congr (cm_mul_emod_inner _ _ _) (cm_mul_emod_inner _ _ _)),
        expand_reP m (inttReP m) (inttImP m) (nttReP m) (nttImP m) xRe xIm i,
        sumP_mod_congr pM31Int m _ (fun j => (if i = j then (1 : Int) else 0) * xRe j)
          (fun j => term_congr_subP (xRe j) (xIm j) (horth i j).1 (horth i j).2),
        sumP_delta m i xRe]
    exact Int.emod_eq_of_lt (hRe i).1 (hRe i).2
  · rw [sumP_mod_congr pM31Int m _
          (fun k => inttReP m i k * sumP m (fun j => nttReP m k j * xIm j + nttImP m k j * xRe j)
                  + inttImP m i k * sumP m (fun j => nttReP m k j * xRe j - nttImP m k j * xIm j))
          (fun k => cm_add_congr (cm_mul_emod_inner _ _ _) (cm_mul_emod_inner _ _ _)),
        expand_imP m (inttReP m) (inttImP m) (nttReP m) (nttImP m) xRe xIm i,
        sumP_mod_congr pM31Int m _ (fun j => (if i = j then (1 : Int) else 0) * xIm j)
          (fun j => term_congr_addP (xRe j) (xIm j) (horth i j).1 (horth i j).2),
        sumP_delta m i xIm]
    exact Int.emod_eq_of_lt (hIm i).1 (hIm i).2

/-- **Round trip through the depth-m network**, for every m <= 7. -/
theorem netP_roundtrip (m : Nat) (hm : m ≤ 7) (xRe xIm : Fin (16 ^ m) → Int)
    (hRe : ∀ c : Fin (16 ^ m), 0 ≤ xRe c ∧ xRe c < pM31Int)
    (hIm : ∀ c : Fin (16 ^ m), 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ m)) :
    idftReP m (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i = xRe i ∧
    idftImP m (fun k => (netP m xRe xIm k).1) (fun k => (netP m xRe xIm k).2) i = xIm i := by
  have h1 : (fun k => (netP m xRe xIm k).1) = dftReP m xRe xIm :=
    funext fun k => (netP_eq_dftP m hm xRe xIm k).1
  have h2 : (fun k => (netP m xRe xIm k).2) = dftImP m xRe xIm :=
    funext fun k => (netP_eq_dftP m hm xRe xIm k).2
  rw [h1, h2]
  exact roundtripP m hm xRe xIm hRe hIm i

theorem roundtrip256P (xRe xIm : Fin (16 ^ 2) → Int)
    (hRe : ∀ c, 0 ≤ xRe c ∧ xRe c < pM31Int) (hIm : ∀ c, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ 2)) :
    idftReP 2 (fun k => (netP 2 xRe xIm k).1) (fun k => (netP 2 xRe xIm k).2) i = xRe i ∧
    idftImP 2 (fun k => (netP 2 xRe xIm k).1) (fun k => (netP 2 xRe xIm k).2) i = xIm i :=
  netP_roundtrip 2 (by decide) xRe xIm hRe hIm i

theorem roundtrip4096P (xRe xIm : Fin (16 ^ 3) → Int)
    (hRe : ∀ c, 0 ≤ xRe c ∧ xRe c < pM31Int) (hIm : ∀ c, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ 3)) :
    idftReP 3 (fun k => (netP 3 xRe xIm k).1) (fun k => (netP 3 xRe xIm k).2) i = xRe i ∧
    idftImP 3 (fun k => (netP 3 xRe xIm k).1) (fun k => (netP 3 xRe xIm k).2) i = xIm i :=
  netP_roundtrip 3 (by decide) xRe xIm hRe hIm i

/-- N = 16^5 = 2^20. -/
theorem roundtrip2p20P (xRe xIm : Fin (16 ^ 5) → Int)
    (hRe : ∀ c, 0 ≤ xRe c ∧ xRe c < pM31Int) (hIm : ∀ c, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin (16 ^ 5)) :
    idftReP 5 (fun k => (netP 5 xRe xIm k).1) (fun k => (netP 5 xRe xIm k).2) i = xRe i ∧
    idftImP 5 (fun k => (netP 5 xRe xIm k).1) (fun k => (netP 5 xRe xIm k).2) i = xIm i :=
  netP_roundtrip 5 (by decide) xRe xIm hRe hIm i

end ZKFieldOMMAM31Param
