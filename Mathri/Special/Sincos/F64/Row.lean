/-
A quarter turn of a row of the `sin`/`cos` table (`Mathri.Sin.ShRow`): what a kernel proves of the sine from
`(s, c)`, it proves of the cosine from `(c, -s)`, on the same reduction.
-/
module

public import Mathri.Sin.F64.ShortRow
public import Mathri.Sin.F64.Short
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.Sin Mathri.F64 FloatLib.Floats

/-- The row a quarter turn on. -/
theorem row_turn {sh sl ch cl : Binary64} {S C : ℝ} (h : ShRow sh sl ch cl S C) :
    ShRow ch cl (-sh) (-sl) C (-S) := by
  have e0 := val_neg h.f0
  have e1 := val_neg h.f1
  have hp : ShPair (val ch) (val cl) (-val sh) (-val sl) := by
    rcases h.pC with ⟨a, b, c, d⟩ | a
    · exact .inl ⟨a, b, by rw [abs_neg]; exact c, by rw [d, neg_zero]⟩
    · exact .inr a
  have hn : ShPair (-val sh) (-val sl) (val ch) (val cl) := by
    rcases h.pS with ⟨a, b, c, d⟩ | a
    · exact .inl ⟨by rw [a, neg_zero], by rw [b, neg_zero], c, d⟩
    · exact .inr (by rw [abs_neg]; exact a)
  exact {
    f0 := h.f2, f1 := h.f3, f2 := neg_fin h.f0, f3 := neg_fin h.f1
    bS := h.bC, bC := by rw [abs_neg]; exact h.bS
    bs := h.bc, bc := by rw [e0, abs_neg]; exact h.bs
    bsl := h.bcl, bcl := by rw [e1, abs_neg]; exact h.bsl
    rsl := h.rcl, rcl := by rw [e0, e1, abs_neg, abs_neg]; exact h.rsl
    tS := h.tC
    tC := by
      rw [e0, e1, show -val sh + -val sl - -S = -(val sh + val sl - S) by ring, abs_neg, abs_neg]
      exact h.tS
    pS := by rw [e0, e1]; exact hp
    pC := by rw [e0, e1]; exact hn }

/-- The angle of the cosine as that of a sine. -/
theorem sin_turn (K : ℤ) (ρ : ℝ) :
    Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + ρ) = Real.cos (K * Real.pi / 128 + ρ) := by
  rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring

theorem sin_turn0 (K : ℤ) : Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128) = Real.cos (K * Real.pi / 128) := by
  have := sin_turn K 0; rwa [add_zero, add_zero] at this

/-- `cos(a + ρ)` as the kernels sum it. -/
theorem cos_split (a ρ : ℝ) :
    Real.cos (a + ρ) = Real.cos a * Real.cos ρ + -Real.sin a * Real.sin ρ := by
  rw [Real.cos_add]; ring

/-- The row of the table at `K`, for the cosine. -/
theorem cos_row {T : D1Tab} (hT : ShTab T) {i : BitVec 32} {K : ℤ} (hi : (i.toNat : ℤ) % 256 = K % 256) :
    ShRow (shWord T.ws i 2#32) (shWord T.ws i 3#32) (-shWord T.ws i 0#32) (-shWord T.ws i 1#32)
      (Real.cos (K * Real.pi / 128)) (-Real.sin (K * Real.pi / 128)) := row_turn (sh_row hT hi)

theorem sq_turn (a : ℝ) : Real.cos a * Real.cos a + -Real.sin a * -Real.sin a = 1 := by
  have := Real.sin_sq_add_cos_sq a; rw [sq, sq] at this; linarith only [this]

end Mathri.Special.Sincos
