/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBParamINet

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The lab-defined cyclic convolution (mod X^N - 1), stated directly -/

def cconvB (m : Nat) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  (sumP m (fun a => sumP m (fun b =>
    (if (a.val + b.val) % 16 ^ m = r.val then (1 : Int) else 0) * (x a * y b)))) % pBBInt

/-- Pointwise product of two stated transforms (reduced). -/
def pwB (m : Nat) (x y : Fin (16 ^ m) → Int) (k : Fin (16 ^ m)) : Int := (dftB m x k * dftB m y k) % pBBInt

/-! ### Exponent identity: w^((N-r)k) w^(ka) w^(kb) = w^(((a + b + N - r) mod N) k) -/

theorem conv_expB (m : Nat) (r k a b : Fin (16 ^ m)) :
    (16 ^ m - r.val) * k.val + k.val * a.val + k.val * b.val = (a.val + b.val + 16 ^ m - r.val) * k.val := by
  have hr := r.isLt
  rw [show a.val + b.val + 16 ^ m - r.val = (16 ^ m - r.val) + a.val + b.val by omega, Nat.add_mul, Nat.add_mul,
    Nat.mul_comm a.val k.val, Nat.mul_comm b.val k.val]

theorem hconvE (m : Nat) (hm : m ≤ 6) (r k a b : Fin (16 ^ m)) :
    bMul (bMul (bPow (rootBB m) (((16 ^ m - r.val) * k.val) % 16 ^ m)) (bPow (rootBB m) ((k.val * a.val) % 16 ^ m)))
        (bPow (rootBB m) ((k.val * b.val) % 16 ^ m)) =
      bPow (rootBB m) (((a.val + b.val + 16 ^ m - r.val) % 16 ^ m * k.val) % 16 ^ m) := by
  rw [← z_modB m hm ((16 ^ m - r.val) * k.val), ← z_modB m hm (k.val * a.val), ← z_modB m hm (k.val * b.val),
    ← bPow_add, ← bPow_add, conv_expB m r k a b, ← nat_mulmodB (a.val + b.val + 16 ^ m - r.val) k.val (16 ^ m),
    ← z_modB m hm ((a.val + b.val + 16 ^ m - r.val) * k.val)]

/-! ### Exact triple-sum expansion -/

theorem mod4B (u s t p : Int) : ((u % p) * (((s % p) * (t % p)) % p)) % p = (u * (s * t)) % p := by
  rw [Int.mul_emod u (s * t) p, Int.mul_emod s t p]

theorem expand3B (m : Nat) (c : Int) (W : Fin (16 ^ m) → Int) (A : Fin (16 ^ m) → Fin (16 ^ m) → Int)
    (x y : Fin (16 ^ m) → Int) :
    sumP m (fun k => c * W k * (sumP m (fun a => A k a * x a) * sumP m (fun b => A k b * y b))) =
      sumP m (fun a => sumP m (fun b => c * sumP m (fun k => W k * A k a * A k b) * (x a * y b))) := by
  have hk : ∀ k, c * W k * (sumP m (fun a => A k a * x a) * sumP m (fun b => A k b * y b)) =
      sumP m (fun a => sumP m (fun b => c * W k * A k a * A k b * (x a * y b))) := by
    intro k
    rw [← sumP_mul_right, ← sumP_mul_leftB]
    apply sumP_congr; intro a
    rw [← sumP_mul_leftB, ← sumP_mul_leftB]
    apply sumP_congr; intro b
    ac_rfl
  refine (sumP_congr _ _ _ hk).trans ?_
  refine (sP_swapB m _).trans ?_
  apply sumP_congr; intro a
  refine (sP_swapB m _).trans ?_
  apply sumP_congr; intro b
  rw [← sumP_mul_leftB, ← sumP_mul_right]
  exact sumP_congr _ _ _ (fun k => by ac_rfl)

/-- The stated inverse of a pointwise product, expanded into a triple sum (mod p_BB). -/
theorem idft_prod_expandB (m : Nat) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    idftB m (pwB m x y) r =
      (sumP m (fun a => sumP m (fun b => invBB m *
        sumP m (fun k => bPow (rootBB m) (((16 ^ m - r.val) * k.val) % 16 ^ m) * nttB m k a * nttB m k b) *
          (x a * y b)))) % pBBInt := by
  unfold idftB
  refine (sumP_mod_congr pBBInt m _
    (fun k => invBB m * bPow (rootBB m) (((16 ^ m - r.val) * k.val) % 16 ^ m) *
      (sumP m (fun a => nttB m k a * x a) * sumP m (fun b => nttB m k b * y b)))
    (fun k => mod4B _ _ _ _)).trans ?_
  exact congrArg (· % pBBInt)
    (expand3B m (invBB m) (fun k => bPow (rootBB m) (((16 ^ m - r.val) * k.val) % 16 ^ m)) (nttB m) x y)

/-! ### Feasibility spot check (kernel): the theorem's m = 1 instance on fixed inputs at one output index -/

theorem conv_spot1 : idftB 1 (pwB 1 (fun c => (c.val : Int) + 1) (fun c => 2 * (c.val : Int) + 3)) ⟨5, by decide⟩ =
    cconvB 1 (fun c => (c.val : Int) + 1) (fun c => 2 * (c.val : Int) + 3) ⟨5, by decide⟩ := by
  decide +kernel

end ZKFieldOMMABBParam
