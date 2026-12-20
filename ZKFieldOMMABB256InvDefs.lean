/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMA

namespace ZKFieldOMMABB256Inv

open ZKFieldOMMA

def fastPowAux : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else fastPowAux fuel ((b * b) % pBBInt) (e / 2) (if e % 2 = 1 then (acc * b) % pBBInt else acc)

def fastPowBB (b : Int) (e : Nat) : Int := fastPowAux 64 (b % pBBInt) e (1 % pBBInt)

def omega256 : Int := fastPowBB 31 ((pBB - 1) / 256)
def pow256 (e : Nat) : Int := fastPowBB omega256 e

def idx (n1 n2 : Fin 16) : Fin 256 :=
  ⟨16 * n1.val + n2.val, by have := n1.isLt; have := n2.isLt; omega⟩
def hi (i : Fin 256) : Fin 16 := ⟨i.val / 16, by have := i.isLt; omega⟩
def lo (i : Fin 256) : Fin 16 := ⟨i.val % 16, by have := i.isLt; omega⟩

def sum256 (f : Fin 256 → Int) : Int := sum16 (fun n2 => sum16 (fun n1 => f (idx n1 n2)))

def inv256 : Int := fastPowBB 256 (pBB - 2)
def ntt256 (r c : Fin 256) : Int := pow256 ((r.val * c.val) % 256)
theorem bb256_root_half : pow256 128 = pBBInt - 1 := by
  decide +kernel

theorem inv256_ok : (256 * inv256) % pBBInt = 1 := by
  decide +kernel

theorem idx_hi_lo : ∀ i : Fin 256, idx (hi i) (lo i) = i := by
  decide +kernel

end ZKFieldOMMABB256Inv
