/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 parametric prime-field NTT / circle-FFT module.
-/
import ZKFieldOMMAM31C256Defs

namespace ZKFieldOMMAM31C4096

open ZKFieldOMMA ZKFieldOMMAM31C256

def zeta4096M31 : Int × Int := (42377256, 503366787)

/-- `4096⁻¹ mod p`: `4096 * 2^19 = 2^31 ≡ 1 (mod p)`. -/
def inv4096M31 : Int := 524288

def idx4096 (m : Fin 256) (n : Fin 16) : Fin 4096 :=
  ⟨16 * m.val + n.val, by have := m.isLt; have := n.isLt; omega⟩
def hi4096 (i : Fin 4096) : Fin 256 := ⟨i.val / 16, by have := i.isLt; omega⟩
def lo4096 (i : Fin 4096) : Fin 16 := ⟨i.val % 16, by have := i.isLt; omega⟩

def sum4096 (f : Fin 4096 → Int) : Int := sum16 (fun n => sum256 (fun m => f (idx4096 m n)))

theorem zeta4096_on_circle :
    (zeta4096M31.1 * zeta4096M31.1 + zeta4096M31.2 * zeta4096M31.2) % pM31Int = 1 := by
  decide +kernel

/-- The 4096-point root restricts to the lab's 256-point root (depth-16 closed fact). -/
theorem zeta4096_pow16 : cPowM31 zeta4096M31 16 = zeta256M31 := by
  decide +kernel

theorem inv4096_ok : (4096 * inv4096M31) % pM31Int = 1 := by
  decide +kernel

/-! ### Structural index certificate (no case table) -/

theorem idx4096_hi_lo (i : Fin 4096) : idx4096 (hi4096 i) (lo4096 i) = i := by
  apply Fin.ext
  show 16 * (i.val / 16) + i.val % 16 = i.val
  omega

theorem delta_split4096 (i : Fin 4096) (m : Fin 256) (n : Fin 16) :
    (if i = idx4096 m n then (1 : Int) else 0) =
      (if lo4096 i = n then (1 : Int) else 0) * (if hi4096 i = m then (1 : Int) else 0) := by
  have hv : (i = idx4096 m n) ↔ (lo4096 i = n ∧ hi4096 i = m) := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    show i.val = 16 * m.val + n.val ↔ i.val % 16 = n.val ∧ i.val / 16 = m.val
    have := n.isLt
    first
      | omega
      | exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
  by_cases h1 : lo4096 i = n <;> by_cases h2 : hi4096 i = m
  · rw [if_pos (hv.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, Int.mul_one]
  · rw [if_neg (fun h => h2 (hv.1 h).2), if_pos h1, if_neg h2, Int.mul_zero]
  · rw [if_neg (fun h => h1 (hv.1 h).1), if_neg h1, if_pos h2, Int.zero_mul]
  · rw [if_neg (fun h => h1 (hv.1 h).1), if_neg h1, if_neg h2, Int.zero_mul]

/-- Structural replacement for the step-1 256-level `delta_split` table (same statement). -/
theorem delta_split_s (i : Fin 256) (n1 n2 : Fin 16) :
    (if i = idx n1 n2 then (1 : Int) else 0) =
      (if lo i = n2 then (1 : Int) else 0) * (if hi i = n1 then (1 : Int) else 0) := by
  have hv : (i = idx n1 n2) ↔ (lo i = n2 ∧ hi i = n1) := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    show i.val = 16 * n1.val + n2.val ↔ i.val % 16 = n2.val ∧ i.val / 16 = n1.val
    have := n2.isLt
    first
      | omega
      | exact ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
  by_cases h1 : lo i = n2 <;> by_cases h2 : hi i = n1
  · rw [if_pos (hv.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, Int.mul_one]
  · rw [if_neg (fun h => h2 (hv.1 h).2), if_pos h1, if_neg h2, Int.mul_zero]
  · rw [if_neg (fun h => h1 (hv.1 h).1), if_neg h1, if_pos h2, Int.zero_mul]
  · rw [if_neg (fun h => h1 (hv.1 h).1), if_neg h1, if_neg h2, Int.zero_mul]

end ZKFieldOMMAM31C4096
