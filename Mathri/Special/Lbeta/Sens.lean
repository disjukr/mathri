/-
`log B(a, b)` changes with its arguments: `|a·∂/∂a log B| + |b·∂/∂b log B| ≥ 1` (`one_le_sens`), as
`a·(ψ(a + b) - ψ(a)) ≥ b/(a + b)`. So the condition number of `lbeta` is at least `1/|log B|`, and a fixed error of `2^-53` is within
`κ` ulp.
-/
module

public import Mathri.Special.Beta.Real
import Mathri.Special.Digamma.Real

@[expose] public section

namespace Mathri.Special.Lbeta

open Mathri.Special.Beta Mathri.Special.Digamma

private theorem gammaD {x : ℝ} (hx : 0 < x) : HasDerivAt Real.Gamma (psi x * Real.Gamma x) x := by
  have h := (Real.differentiableAt_Gamma (reg_pos hx)).hasDerivAt
  rw [psi, div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']
  exact h

private theorem deriv_lb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun t => Real.log (betaR t b)) a = psi a - psi (a + b) := by
  have ga := Real.Gamma_pos_of_pos ha
  have gb := Real.Gamma_pos_of_pos hb
  have gs := Real.Gamma_pos_of_pos (add_pos ha hb)
  have h1 := (gammaD ha).mul_const (Real.Gamma b)
  have h2 := (gammaD (add_pos ha hb)).comp_add_const a b
  have h := (h1.div h2 gs.ne').log (betaR_pos ha hb).ne'
  refine h.deriv.trans ?_
  simp only [Pi.div_apply]
  field_simp

private theorem psi_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b / (a + b) ≤ a * (psi (a + b) - psi a) := by
  have hs := add_pos ha hb
  have h1 := psi_step (reg_pos ha)
  have h2 := psi_step (reg_pos hs)
  have h3 := psi_mono (x := a + 1) (y := a + b + 1) (by linarith only [ha]) (by linarith only [hb])
  have h4 : 1 / a - 1 / (a + b) ≤ psi (a + b) - psi a := by linarith only [h1, h2, h3]
  have h5 := mul_le_mul_of_nonneg_left h4 ha.le
  have e : a * (1 / a - 1 / (a + b)) = b / (a + b) := by field_simp; ring
  rwa [e] at h5

/-- `|a·∂/∂a log B(a, b)| ≥ b/(a + b)`. -/
private theorem sens_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b / (a + b) ≤ |a * deriv (fun t => Real.log (betaR t b)) a| := by
  rw [deriv_lb ha hb, show a * (psi a - psi (a + b)) = -(a * (psi (a + b) - psi a)) by ring, abs_neg]
  exact (psi_gap ha hb).trans (le_abs_self _)

theorem one_le_sens {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ |a * deriv (fun t => Real.log (betaR t b)) a| + |b * deriv (fun t => Real.log (betaR a t)) b| := by
  have h1 := sens_left ha hb
  have h2 := sens_left hb ha
  simp only [betaR_comm _ a] at h2
  have e : b / (a + b) + a / (b + a) = 1 := by
    have := add_pos ha hb; rw [add_comm b a]; field_simp; ring
  linarith only [h1, h2, e]

end Mathri.Special.Lbeta
