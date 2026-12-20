/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMABBConv

namespace ZKFieldOMMABBParam

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-- "Multiply by network": forward networks, pointwise product, dedicated inverse network. -/
def mulNetB (m : Nat) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  iNetB m (fun k => (netB m x k * netB m y k) % pBBInt) r

/-- The same with the reversal inverse. -/
def mulNetLB (m : Nat) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) : Int :=
  invNetB m (fun k => (netB m x k * netB m y k) % pBBInt) r

theorem pw_netB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) :
    (fun k => (netB m x k * netB m y k) % pBBInt) = pwB m x y := by
  funext k
  rw [netB_eq_dftB m hm x k, netB_eq_dftB m hm y k]
  rfl

/-- **Network convolution, every m <= 6** (dedicated inverse): mulNetB m x y = cconvB m x y for every integer input. -/
theorem mulNetB_eq_cconvB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    mulNetB m x y r = cconvB m x y r := by
  unfold mulNetB
  rw [pw_netB m hm x y]
  exact (iNetB_eq_idftB m hm (pwB m x y) r).trans (cconv_thmB m hm x y r)

/-- **Network convolution, every m <= 6** (reversal inverse). -/
theorem mulNetLB_eq_cconvB (m : Nat) (hm : m ≤ 6) (x y : Fin (16 ^ m) → Int) (r : Fin (16 ^ m)) :
    mulNetLB m x y r = cconvB m x y r := by
  unfold mulNetLB
  rw [pw_netB m hm x y]
  exact (invNetB_eq_idftB m hm (pwB m x y) r).trans (cconv_thmB m hm x y r)

theorem mulNetBB256_eq (x y : Fin (16 ^ 2) → Int) (r : Fin (16 ^ 2)) : mulNetB 2 x y r = cconvB 2 x y r :=
  mulNetB_eq_cconvB 2 (by decide) x y r

theorem mulNetBB4096_eq (x y : Fin (16 ^ 3) → Int) (r : Fin (16 ^ 3)) : mulNetB 3 x y r = cconvB 3 x y r :=
  mulNetB_eq_cconvB 3 (by decide) x y r

/-- N = 16^5 = 2^20. -/
theorem mulNetBB2p20_eq (x y : Fin (16 ^ 5) → Int) (r : Fin (16 ^ 5)) : mulNetB 5 x y r = cconvB 5 x y r :=
  mulNetB_eq_cconvB 5 (by decide) x y r

theorem cconv_thmBB2p20 (x y : Fin (16 ^ 5) → Int) (r : Fin (16 ^ 5)) : idftB 5 (pwB 5 x y) r = cconvB 5 x y r :=
  cconv_thmB 5 (by decide) x y r

end ZKFieldOMMABBParam
