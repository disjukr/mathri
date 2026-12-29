/-
The replaced and the scaled arguments together: `Π` at the arguments of the program (`νs`, `rm m`), times the scale `fs`, against `Π(ν, X)`.
-/
module

public import Mathri.Special.Ellint3.F64.Args
public import Mathri.Special.Ellint3.F64.Scale
import Mathri.Special.Ellint3.F64.ScalePos
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real _root_.Real

variable {ν m X t : ℝ}

/-- The scale of the result: `t` with `ν < 0`, `t²` with `0 < ν`. -/
noncomputable def fs (ν t : ℝ) : ℝ := if 0 < ν then t ^ 2 else t

/-- What the arguments are to satisfy. -/
structure Dm (ν m X : ℝ) : Prop where
  rep : Rep ν m X
  hs : 1 / 2 ^ 62 ≤ |sin X|
  h1 : m = 1 ∨ m ≤ 1 - 1 / 2 ^ 53

/-- `Δ` of the replaced modulus. -/
private theorem rm_dl (h : Dm ν m X) : Sca (rm m) X := by
  obtain ⟨a, b⟩ := rm_pos h.rep.m1
  have m0 : 0 ≤ rm m := le_trans (by positivity) a
  have key : ∀ θ, 1 / 2 ^ 120 ≤ 1 - rm m * sin θ ^ 2 → 1 / 2 ^ 60 ≤ dl (rm m) θ := fun θ q =>
    Real.le_sqrt_of_sq_le (le_of_eq_of_le (by norm_num) q)
  have far : m < 1 → ∀ θ, 1 / 2 ^ 60 ≤ dl (rm m) θ := fun u θ => by
    have : rm m ≤ 1 - 1 / 2 ^ 53 := by
      rcases h.h1 with t | t
      · exact absurd t u.ne
      · unfold rm; split_ifs
        · norm_num
        · next c => exact absurd c u.ne
        · exact t
    refine key θ ?_
    have := mul_le_mul this (sin_sq_le_one θ) (sq_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  refine ⟨m0, b.le, h.rep.X0, h.hs, h.rep.hc, ?_, ?_⟩
  · rcases h.rep.dom with ⟨-, c⟩ | ⟨c, -⟩
    · refine key X ?_
      have c2 := pow_le_pow_left₀ (by positivity) c 2
      have := mul_le_mul_of_nonneg_right b.le (sq_nonneg (sin X))
      have e := sin_sq_add_cos_sq X
      norm_num at c2 ⊢; linarith only [c2, this, e]
    · exact far c X
  · rcases h.rep.dom with ⟨c, -⟩ | ⟨c, -⟩
    · exact .inl c
    · exact .inr ⟨b, far c _⟩

/-- **No scale.** -/
theorem cold_one (h : Dm ν m X) : 1 - rn ν * sin X ^ 2 ≠ 0 ∧
    (ν ≤ 1 → |incP (rn ν) (rm m) X - incP ν m X| ≤ 1 / 2 ^ 70 * incP ν m X) ∧
    (1 < ν → |incP (rn ν) (rm m) X - incP ν m X| ≤ 101 / 100 / 2 ^ 60 * gD ν m X ∧ gD (rn ν) (rm m) X ≤ (1 + 1 / 2 ^ 59) * gD ν m X) := by
  obtain ⟨w, -, -, g, -⟩ := repl_ends h.rep
  obtain ⟨a, b, -⟩ := repl_ok h.rep
  have G := gD_nn ν m X
  refine ⟨w, a, fun t => ⟨(b t).trans (mul_le_mul_of_nonneg_right (by norm_num) G), g.trans (mul_le_mul_of_nonneg_right (by norm_num) G)⟩⟩

/-- **A large `ν`.** -/
theorem cold_big (h : Dm ν m X) (t0 : 0 < t) (t1 : t ≤ 1) (hν : 2 ^ 249 ≤ |ν| * t ^ 2) : 1 - ν * t ^ 2 * sin X ^ 2 ≠ 0 ∧
    (ν ≤ 1 → |fs ν t * incP (ν * t ^ 2) (rm m) X - incP ν m X| ≤ 1 / 2 ^ 59 * incP ν m X) ∧
    (1 < ν → |fs ν t * incP (ν * t ^ 2) (rm m) X - incP ν m X| ≤ 101 / 100 / 2 ^ 60 * gD ν m X ∧
      fs ν t * gD (ν * t ^ 2) (rm m) X ≤ (1 + 1 / 2 ^ 59) * gD ν m X) := by
  have S := rm_dl h
  have tt : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
  have tp := pow_pos t0 2
  have h9 : 2 ^ 249 ≤ |ν| := hν.trans (mul_le_of_le_one_right (abs_nonneg _) tt)
  have er : rn ν = ν := by
    unfold rn
    rw [ite_eq_right (not_lt.2 (le_trans (by norm_num) h9)), ite_eq_right]
    rintro rfl; rw [abs_one] at h9; norm_num at h9
  obtain ⟨-, -, -, g, -⟩ := repl_ends h.rep
  obtain ⟨a, b, -⟩ := repl_ok h.rep
  rw [er] at a b g
  rcases le_or_gt ν 0 with n | n
  · have an := abs_of_nonpos n
    rw [an] at h9 hν
    have l1 : ν ≤ -2 ^ 249 := by linarith only [h9]
    have l2 : ν * t ^ 2 ≤ -2 ^ 249 := by linarith only [hν]
    have c := big_neg S t0 l1 l2
    have ef : fs ν t = t := ite_eq_right (not_lt.2 n)
    rw [ef]
    refine ⟨?_, fun u => ?_, fun u => absurd (n.trans_lt one_pos) u.asymm⟩
    · have := mul_nonneg (neg_nonneg.2 (l2.trans (by norm_num))) (sq_nonneg (sin X))
      exact (by linarith only [this] : 0 < 1 - ν * t ^ 2 * sin X ^ 2).ne'
    · have a := a u
      have P : 0 ≤ incP ν m X := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans a) (by positivity)
      have q := abs_sub_le (t * incP (ν * t ^ 2) (rm m) X) (incP ν (rm m) X) (incP ν m X)
      have a' := (abs_le.1 a).2
      norm_num at a a' c ⊢; linarith only [a, a', c, q, P]
  · rw [abs_of_pos n] at h9 hν
    have ef : fs ν t = t ^ 2 := ite_eq_left n
    have n1 : 1 < ν := lt_of_lt_of_le (by norm_num) h9
    rw [ef]
    obtain ⟨-, w', c, -⟩ := big_pos S h9 hν
    have d := (big_den (m := rm m) S.hs (lt_of_lt_of_le (by positivity) S.hd) h9 hν).1
    have G := gD_nn ν m X
    refine ⟨w', fun u => absurd n1 (not_lt.2 u), fun u => ⟨?_, ?_⟩⟩
    · have q := abs_sub_le (t ^ 2 * incP (ν * t ^ 2) (rm m) X) (incP ν (rm m) X) (incP ν m X)
      have b := b n1
      generalize gD ν (rm m) X = G' at *
      norm_num at b c g ⊢; linarith only [b, c, g, q, G]
    · generalize gD ν (rm m) X = G' at *
      refine d.trans ?_
      norm_num at g ⊢; linarith only [g, G]

end Mathri.Special.Ellint3.F64
