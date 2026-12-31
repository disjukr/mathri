/-
Within `2^p` ulp, `±∞` past the largest finite value included (`Mathri.F64.Close64`, `Mathri.Pow.Close32`), is within `2^p·(1 + κ)` ulp
(`CondClose`), and within `2^p` ulp or units of an amplitude (`AmpClose`).
-/
module

public import Mathri.Promise.Cond
public import Mathri.Promise.Amp
public import Mathri.Pow.Spec

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri

open FloatLib.Floats

theorem F64.Close64.cond {z : Binary64} {r D : ℝ} {p : ℤ} (h : F64.Close64 z r p) (D0 : 0 ≤ D) : F64.CondClose z r D p := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .of_ulp a b D0
  · have k : (0 : ℝ) ≤ 2 ^ p * (2 ^ (-53 : ℤ) * D) := by positivity
    rw [F64.max64_def] at b
    unfold F64.infOf64 at a
    unfold F64.CondClose
    rw [mul_add]
    split_ifs at a with c
    · refine .inr (.inr ⟨a, ?_⟩)
      rw [abs_of_neg c] at b
      linarith only [b, k]
    · refine .inr (.inl ⟨a, ?_⟩)
      rw [abs_of_nonneg (not_lt.1 c)] at b
      linarith only [b, k]

theorem Pow.Close32.cond {z : Binary32} {r D : ℝ} {p : ℤ} (h : Pow.Close32 z r p) (D0 : 0 ≤ D) : F32.CondClose z r D p := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .of_ulp a b D0
  · have k : (0 : ℝ) ≤ 2 ^ p * (2 ^ (-24 : ℤ) * D) := by positivity
    rw [Pow.max32_def] at b
    unfold Pow.infOf32 at a
    unfold F32.CondClose
    rw [mul_add]
    split_ifs at a with c
    · refine .inr (.inr ⟨a, ?_⟩)
      rw [abs_of_neg c] at b
      linarith only [b, k]
    · refine .inr (.inl ⟨a, ?_⟩)
      rw [abs_of_nonneg (not_lt.1 c)] at b
      linarith only [b, k]

theorem F64.Close64.amp {z : Binary64} {r : ℝ} {p : ℤ} (h : F64.Close64 z r p) (A : ℝ) : F64.AmpClose z r A p := by
  have k : (2 : ℝ) ^ p * F64.ulp r ≤ 2 ^ p * max (F64.ulp r) (2 ^ (-53 : ℤ) * A) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, b.trans k⟩
  · rw [F64.max64_def] at b
    unfold F64.infOf64 at a
    split_ifs at a with c
    · refine .inr (.inr ⟨a, ?_⟩)
      rw [abs_of_neg c] at b
      linarith only [b, k]
    · refine .inr (.inl ⟨a, ?_⟩)
      rw [abs_of_nonneg (not_lt.1 c)] at b
      linarith only [b, k]

end Mathri
