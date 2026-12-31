/-
What an evaluation of `log I_x(a, b)` at a point gives to the step (`Ev`), and how the errors of a residual `R` and of a factor `P ≈ 1/g` make it.
-/
module

public import Mathri.Special.GammaInc.Rel
public import Mathri.Special.GammaInc.Loops
import Mathri.Special.GammaInc.LoopsErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc

/-- `U` for `L/g`, the first order step, and `G` for the slope `g`. -/
structure Ev (U G : Binary64) (L g : ℝ) : Prop where
  fU : Fin64 U
  fG : Fin64 G
  U : |val U - L / g| ≤ min (24 / 25 / 2 ^ 26) (1 / 2 ^ 25 / g) + 1 / 2 ^ 25 * |L / g|
  G : |val G - g| ≤ 1 / 2 ^ 23 * g

/-- The logarithm of a value with a relative error. -/
theorem log_rel {y z e : ℝ} (z0 : 0 < z) (h : |y - z| ≤ e * z) (e1 : e ≤ 1 / 2 ^ 20) :
    0 < y ∧ |Real.log y - Real.log z| ≤ (1 + 1 / 2 ^ 19) * e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e0 : 0 ≤ e := by
    by_contra hh; have := mul_neg_of_neg_of_pos (not_le.1 hh) z0; linarith only [this, h1, h2]
  have q := mul_le_mul_of_nonneg_right e1 z0.le
  have y0 : 0 < y := by norm_num at q; linarith only [q, h1, z0]
  refine ⟨y0, ?_⟩
  have a1 := Real.log_le_sub_one_of_pos (div_pos y0 z0)
  have a2 := Real.log_le_sub_one_of_pos (div_pos z0 y0)
  rw [Real.log_div y0.ne' z0.ne'] at a1
  rw [Real.log_div z0.ne' y0.ne'] at a2
  have b1 : y / z ≤ 1 + e := by rw [div_le_iff₀ z0]; linarith only [h2]
  have b2 : z / y ≤ 1 + (1 + 1 / 2 ^ 19) * e := by
    rw [div_le_iff₀ y0]
    have t := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + (1 + 1 / 2 ^ 19) * e)
    have s : 0 ≤ e * z * (1 / 2 ^ 20 - e) := mul_nonneg (mul_nonneg e0 z0.le) (by linarith only [e1])
    have s2 := mul_nonneg (mul_nonneg e0 z0.le) e0
    norm_num at t s ⊢; linarith only [t, s, s2, mul_nonneg e0 z0.le]
  rw [abs_le]; constructor
  · linarith only [a2, b2]
  · have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 19) e0; linarith only [a1, b1, this]

private theorem big' {z : ℝ} (h : |z| ≤ 2 ^ 400) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- From a residual and `J = 1/g`. -/
theorem ev_of {R P : Binary64} {L J ρ : ℝ} (fR : Fin64 R) (hR : |val R - L| ≤ ρ) (fP : Fin64 P) (hP : |val P - J| ≤ 3 / 2 ^ 27 * J)
    (J0 : 1 / 2 ^ 140 ≤ J) (J1 : J ≤ 32) (hρ : ρ * J ≤ 19 / 20 / 2 ^ 26) (hρ' : ρ ≤ 9 / 10 / 2 ^ 25) (hL : |L| ≤ 2 ^ 200) : Ev (R * P) (cN 1 / P) L (1 / J) := by
  have Jp : 0 < J := lt_of_lt_of_le (by positivity) J0
  have ρ0 := (abs_nonneg _).trans hR
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  have P0 : 0 < val P := by norm_num at p1; linarith only [p1, Jp]
  have eL : L / (1 / J) = L * J := by field_simp
  have n1 := mul_nonneg ρ0 Jp.le
  have n2 := mul_nonneg (abs_nonneg L) Jp.le
  have t70 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have k : |val R * val P - L * J| ≤ (1 + 3 / 2 ^ 27) * (ρ * J) + 3 / 2 ^ 27 * (|L| * J) := by
    rw [show val R * val P - L * J = (val R - L) * val P + L * (val P - J) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos P0]
    have a := mul_le_mul hR (by linarith only [p2] : val P ≤ (1 + 3 / 2 ^ 27) * J) P0.le ρ0
    have b := mul_le_mul_of_nonneg_left hP (abs_nonneg L)
    linarith only [a, b]
  have LJ : |L| * J ≤ 2 ^ 205 := (mul_le_mul hL J1 Jp.le (by positivity)).trans (by norm_num)
  have fM := mul_fin fR fP (big' (by
    have := abs_sub_abs_le_abs_sub (val R * val P) (L * J)
    rw [abs_mul L, abs_of_pos Jp] at this
    have t : |val R * val P| ≤ 2 ^ 206 := by
      generalize |val R * val P| = M at *
      norm_num at k hρ LJ ⊢; linarith only [this, k, hρ, LJ, n2]
    exact t.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  obtain ⟨f1, v1⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at v1
  -- the slope
  have q : |1 / val P - 1 / J| ≤ 1 / 2 ^ 25 * (1 / J) := by
    rw [show 1 / val P - 1 / J = (J - val P) / (val P * J) by field_simp, abs_div, abs_of_pos (mul_pos P0 Jp), abs_sub_comm,
      div_le_iff₀ (mul_pos P0 Jp), show 1 / 2 ^ 25 * (1 / J) * (val P * J) = 1 / 2 ^ 25 * val P by field_simp]
    norm_num at hP p1 ⊢; linarith only [hP, p1, Jp]
  have Ji : 0 < 1 / J := by positivity
  have Ju : 1 / J ≤ 2 ^ 140 := by rw [div_le_iff₀ Jp]; have := mul_le_mul_of_nonneg_left J0 (by positivity : (0 : ℝ) ≤ 2 ^ 140); rwa [mul_one_div_cancel (by positivity)] at this
  have Jl : 1 / 32 ≤ 1 / J := one_div_le_one_div_of_le Jp J1
  have fD := div_fin f1 fP P0.ne' (big' (by
    rw [v1, abs_of_pos (by positivity)]
    have := (abs_le.1 q).2
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 141 ≤ 2 ^ 400)
    generalize 1 / val P = z at *
    generalize 1 / J = w at *
    norm_num at Ju this ⊢; linarith only [Ju, this, Ji]))
  refine ⟨fM, fD, ?_, ?_⟩
  · rw [eL, mul_val fM, abs_mul L, abs_of_pos Jp]
    have r := rn64 (val R * val P)
    have t := abs_sub_le (Model.roundAt fmt (val R * val P)) (val R * val P) (L * J)
    have s := abs_sub_abs_le_abs_sub (val R * val P) (L * J)
    rw [abs_mul L, abs_of_pos Jp] at s
    have t70' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 140) := by
      rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have m2 := mul_le_mul_of_nonneg_right hρ' Jp.le
    rw [div_div_eq_mul_div, div_one]
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize (1 : ℝ) / 2 ^ 140 = z' at *
    generalize |Model.roundAt fmt (val R * val P) - val R * val P| = r1 at *
    generalize |val R * val P| = r2 at *
    rw [← sub_le_iff_le_add]
    refine le_min ?_ ?_
    · norm_num at r t70 k hρ ⊢; linarith only [r, t, s, k, hρ, t70, n1, n2]
    · norm_num at r t70' k m2 ⊢; linarith only [r, t, s, k, m2, t70', n1, n2, J0]
  · rw [div_val fP fD, v1]
    have r := rn64 (1 / val P)
    have t := abs_sub_le (Model.roundAt fmt (1 / val P)) (1 / val P) (1 / J)
    have s := abs_sub_abs_le_abs_sub (1 / val P) (1 / J)
    rw [abs_of_pos Ji] at s
    have t70' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    generalize |1 / val P - 1 / J| = r3 at *
    generalize |Model.roundAt fmt (1 / val P) - 1 / val P| = r1 at *
    generalize |1 / val P| = r2 at *
    generalize |Model.roundAt fmt (1 / val P) - 1 / J| = r4 at *
    generalize 1 / J = j at *
    norm_num at r t70' q Jl ⊢; linarith only [r, t, s, q, t70', Jl]

/-- From a residual and the slope. -/
theorem ev_div {R G : Binary64} {L g : ℝ} (fR : Fin64 R) (hR : |val R - L| ≤ 17 / 2 ^ 30) (fG : Fin64 G) (hG : |val G - g| ≤ 17 / 2 ^ 30 * g)
    (g0 : 5 / 4 ≤ g) (g1 : g ≤ 2 ^ 140) (hL : |L| ≤ 2 ^ 200) : Ev (R / G) G L g := by
  have gp : 0 < g := by linarith only [g0]
  obtain ⟨p1, p2⟩ := abs_le.1 hG
  have G0 : 0 < val G := by norm_num at p1; linarith only [p1, gp]
  have i0 : 0 < 1 / g := by positivity
  have i1 : 1 / g ≤ 4 / 5 := by rw [div_le_iff₀ gp]; linarith only [g0]
  have i2 : 1 / 2 ^ 140 ≤ 1 / g := one_div_le_one_div_of_le gp g1
  have q : |1 / val G - 1 / g| ≤ 171 / 10 / 2 ^ 30 * (1 / g) := by
    rw [show 1 / val G - 1 / g = (g - val G) / (val G * g) by field_simp, abs_div, abs_of_pos (mul_pos G0 gp), abs_sub_comm,
      div_le_iff₀ (mul_pos G0 gp), show 171 / 10 / 2 ^ 30 * (1 / g) * (val G * g) = 171 / 10 / 2 ^ 30 * val G by field_simp]
    norm_num at hG p1 ⊢; linarith only [hG, p1, gp]
  have k : |val R / val G - L / g| ≤ 171 / 10 / 2 ^ 30 * (1 / g) + 171 / 10 / 2 ^ 30 * (|L| * (1 / g)) := by
    rw [show val R / val G - L / g = (val R - L) * (1 / val G) + L * (1 / val G - 1 / g) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 G0)]
    have a := mul_le_mul hR (by linarith only [(abs_le.1 q).2] : 1 / val G ≤ (1 + 171 / 10 / 2 ^ 30) * (1 / g)) (one_div_pos.2 G0).le (by positivity)
    have b := mul_le_mul_of_nonneg_left q (abs_nonneg L)
    rw [show |L| * (171 / 10 / 2 ^ 30 * (1 / g)) = 171 / 10 / 2 ^ 30 * (|L| * (1 / g)) by ring] at b
    generalize 1 / g = j at *
    generalize |L| * j = l at *
    norm_num at a b ⊢; linarith only [a, b, i0]
  have eL : |L / g| = |L| * (1 / g) := by rw [abs_div, abs_of_pos gp]; ring
  have LJ : |L| * (1 / g) ≤ 2 ^ 200 := (mul_le_mul hL i1 i0.le (by positivity)).trans (by norm_num)
  have n2 := mul_nonneg (abs_nonneg L) i0.le
  have s := abs_sub_abs_le_abs_sub (val R / val G) (L / g)
  rw [eL] at s
  have fD := div_fin fR fG G0.ne' (big' (by
    have t : |val R / val G| ≤ 2 ^ 206 := by
      generalize |val R / val G| = M at *
      generalize 1 / g = j at *
      generalize |L| * j = l at *
      norm_num at k LJ i1 ⊢; linarith only [s, k, LJ, n2, i1, i0]
    exact t.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨fD, fG, ?_, hG.trans (mul_le_mul_of_nonneg_right (by norm_num) gp.le)⟩
  rw [eL, div_val fG fD]
  have r := rn64 (val R / val G)
  have t := abs_sub_le (Model.roundAt fmt (val R / val G)) (val R / val G) (L / g)
  have t70 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 140) := by
    rw [one_div_mul_one_div, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [← sub_le_iff_le_add, show (1 : ℝ) / 2 ^ 25 / g = 1 / 2 ^ 25 * (1 / g) by ring]
  generalize |Model.roundAt fmt (val R / val G) - val R / val G| = r1 at *
  generalize |val R / val G| = r2 at *
  generalize |val R / val G - L / g| = r3 at *
  generalize (1 : ℝ) / 2 ^ 1000 = z at *
  generalize (1 : ℝ) / 2 ^ 140 = z' at *
  generalize 1 / g = j at *
  generalize |L| * j = l at *
  refine le_min ?_ ?_ <;> (norm_num at r t70 k ⊢; linarith only [r, t, s, k, t70, n2, i0, i1, i2])

end Mathri.Special.BetaincInv.F32
