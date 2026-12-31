/-
The last step of the faithful any-mode programs of the binary32 modified Bessel functions whose values may
overflow: a binary64 `y > 0` within `2^-26` of the value, rounded to nearest on its words below the largest finite
binary32, `+∞` from there on (`topIR`, `top_close`).
-/
module

public import Mathri.F32.RndW
public import Mathri.Special.BesselI.F32.Rel
public import Mathri.IR
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.BesselI.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The largest finite binary32, in binary64. -/
def wMax : ℕ := 0x47efffffe0000000

/-- `y ≥ 0` rounded to nearest on its words, `+∞` from the largest finite binary32 on. -/
def topIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .ite (.lt64 (v# 0) (.f64 wMax)) (F32.rndWIR (v# 0))
    (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32)))

/-- `topIR`. -/
def topF (y : Binary64) : Binary32 :=
  if y < (ExecFloat.Binary.ofNatBits wMax : Binary64) then F32.rndWF y
  else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat

theorem topIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    topIR.evalM m pool (.cons y ρ) = topF y := by
  simp only [topIR, topF, Exp.evalM, Env.get, decide_eq_true_eq, F32.rndWIR_evalM]

/-- `topF` of a positive value. -/
theorem top_close {y : Binary64} {v : ℝ} (hy : Rl y v (1 / 2 ^ 26)) (v0 : 0 ≤ v) : Pow.Close32 (topF y) v 0 := by
  obtain ⟨fM, vM⟩ := of_decodes (w := wMax) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  push_cast at vM
  obtain ⟨e1, e2⟩ := abs_le.1 hy.2
  have hy0 : 0 ≤ val y := by
    have : (1 : ℝ) / 2 ^ 26 * v ≤ 1 * v := mul_le_mul_of_nonneg_right (by norm_num) v0
    linarith only [e1, this]
  unfold topF
  by_cases c : y < (ExecFloat.Binary.ofNatBits wMax : Binary64)
  · rw [ite_eq_left c]
    have := (lt_iff hy.1 fM).1 c
    rw [vM] at this
    refine hy.rndW le_rfl ?_ v0
    rw [abs_of_nonneg hy0, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]; exact this.le
  · rw [ite_eq_right c]
    have h1 : (16777215 : ℝ) * 2 ^ 104 ≤ val y := by
      rw [← vM]; exact not_lt.1 fun h => c ((lt_iff hy.1 fM).2 h)
    have v1 : 0 < v := by
      rcases v0.lt_or_eq with h | h
      · exact h
      · rw [← h] at e2; norm_num at h1 e2; linarith only [h1, e2]
    right
    refine ⟨?_, ?_⟩
    · rw [Pow.infOf32, ite_eq_right (not_lt.2 v0)]; rfl
    · rw [Pow.max32, abs_of_pos v1, zpow_zero, one_mul]
      have u1 := F32.ulp_ge v
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num, abs_of_pos v1] at u1
      norm_num at h1 u1 e2 ⊢
      linarith only [h1, u1, e2, v1]

end Mathri.Special.BesselI.F32
