/-
`Flow` (Env.lean) for the regularized incomplete beta function: `f t = log I_x(a, b)` at `x = mv x0 t`, the point `t` away from `x0` in `log(x/(1-x))`.
-/
module

public import Mathri.Special.BetaincInv.Env
public import Mathri.Special.BetaincReg.Dens
public import Mathri.Special.BetaincReg.Loss
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.BetaincInv

open FloatLib.Numerics Mathri.Special.BetaincReg

/-- `x0` moved by `t` in `log(x/(1-x))`. -/
noncomputable def mv (x0 t : ℝ) : ℝ := x0 * Real.exp t / (1 - x0 + x0 * Real.exp t)

variable {a b x0 : ℝ}

theorem mv_den (h0 : 0 < x0) (h1 : x0 < 1) (t : ℝ) : 0 < 1 - x0 + x0 * Real.exp t := by
  have := Real.exp_pos t
  have : 0 < 1 - x0 := by linarith only [h1]
  positivity

theorem mv_pos (h0 : 0 < x0) (h1 : x0 < 1) (t : ℝ) : 0 < mv x0 t := div_pos (mul_pos h0 (Real.exp_pos t)) (mv_den h0 h1 t)

theorem mv_lt (h0 : 0 < x0) (h1 : x0 < 1) (t : ℝ) : mv x0 t < 1 := by
  rw [mv, div_lt_one (mv_den h0 h1 t)]; linarith only [h1]

theorem mv_zero (x0 : ℝ) : mv x0 0 = x0 := by simp [mv]

theorem mv_der (h0 : 0 < x0) (h1 : x0 < 1) (t : ℝ) : HasDerivAt (mv x0) (mv x0 t * (1 - mv x0 t)) t := by
  have hd := (mv_den h0 h1 t).ne'
  have he := (Real.hasDerivAt_exp t).const_mul x0
  refine (he.div (he.const_add (1 - x0)) hd).congr_deriv ?_
  unfold mv; field_simp

/-- `f`, `g`, `n`, `m`, `s` for `I_x(a, b)`. -/
noncomputable def fI (a b x0 t : ℝ) : ℝ := Real.log (betainc a b (mv x0 t))
noncomputable def gI (a b x0 t : ℝ) : ℝ := dn a b (mv x0 t) / betainc a b (mv x0 t)
noncomputable def nI (a b x0 t : ℝ) : ℝ := a - (a + b) * mv x0 t
noncomputable def mI (a b x0 t : ℝ) : ℝ := (a + b) * (mv x0 t * (1 - mv x0 t))
noncomputable def sI (x0 t : ℝ) : ℝ := 1 - 2 * mv x0 t

theorem flow (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x0) (h1 : x0 < 1) (D : ℝ) : Flow (fI a b x0) (gI a b x0) (nI a b x0) (mI a b x0) (sI x0) D := by
  have p := mv_pos h0 h1
  have q := mv_lt h0 h1
  have hx := mv_der h0 h1
  have hI : ∀ t, 0 < betainc a b (mv x0 t) := fun t => betainc_pos ha hb (p t) (q t).le
  have hi : ∀ t, HasDerivAt (fun t => betainc a b (mv x0 t)) (dn a b (mv x0 t)) t := fun t => by
    have h2 : 0 < 1 - mv x0 t := by linarith only [q t]
    have h3 := p t
    refine ((inc_der ha (p t) (q t)).comp t (hx t)).congr_deriv ?_
    field_simp
  have hD : ∀ t, HasDerivAt (fun t => dn a b (mv x0 t)) (dn a b (mv x0 t) * nI a b x0 t) t := fun t => by
    have h2 : 0 < 1 - mv x0 t := by linarith only [q t]
    have h3 := p t
    refine ((dn_der (p t) (q t)).comp t (hx t)).congr_deriv ?_
    unfold nI; field_simp
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · exact (hi t).log (hI t).ne'
  · refine ((hD t).div (hi t) (hI t).ne').congr_deriv ?_
    have := (hI t).ne'
    unfold gI; field_simp
  · refine (((hx t).const_mul (a + b)).const_sub a).congr_deriv ?_
    unfold mI; ring
  · refine (((hx t).mul ((hx t).const_sub 1)).const_mul (a + b)).congr_deriv ?_
    unfold mI sI; ring
  · refine (((hx t).const_mul 2).const_sub 1).congr_deriv ?_
    unfold sI; ring
  · exact div_pos (dn_pos ha hb (p t) (q t)) (hI t)
  · have : 0 < 1 - mv x0 t := by linarith only [q t]
    have := p t
    unfold mI; positivity
  · have := p t; have := q t
    unfold sI; rw [abs_le]; constructor <;> linarith

end Mathri.Special.BetaincInv
