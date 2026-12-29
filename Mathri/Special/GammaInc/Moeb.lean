/-
The variable of the outer polynomials: `v = r₂·(2+z)/(H·d(z))`, `d(z) = 2(r₁+r₂) + (r₂-r₁)·z`, takes `z ∈ [-2, 2]` to `v ∈ [0, 1/H]`
(`mz` is its inverse), `v = x/a` for the series and `a/x` for the fraction. The ratio `r₁/r₂` evens out the terms of the polynomials
over the cells.
-/
module

public import Mathri.Special.GammaInc.Cheb
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Cheb

noncomputable def mz (r1 r2 H : ℕ) (v : ℝ) : ℝ := (2 * (r1 + r2) * (H * v) - 2 * r2) / (r2 + (r1 - r2) * (H * v))

/-- `d(z)·p`. -/
def dm (r1 r2 : ℕ) (p : Poly) : Poly := pz (2 * (r1 + r2)) (r2 - r1) p

theorem ev_dm (r1 r2 : ℕ) (p : Poly) (t z : ℝ) : ev (dm r1 r2 p) t z = (2 * (r1 + r2) + (r2 - r1) * z) * ev p t z := by
  simp only [dm, ev_pz]; push_cast; ring

/-- A row as a polynomial in `t` alone. -/
def lift : Row → Poly
  | [] => []
  | a :: p => [a] :: lift p

theorem ev_lift (t z : ℝ) : ∀ p : Row, ev (lift p) t z = rv p t
  | [] => rfl
  | a :: p => by simp only [lift, ev, rv, ev_lift t z p]; ring

theorem mz_den {r1 r2 H : ℕ} {v : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (v0 : 0 ≤ v) (v1 : H * v ≤ 1) :
    0 < (r2 + (r1 - r2) * (H * v) : ℝ) := by
  have p1 : (0 : ℝ) < r1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < r2 := by exact_mod_cast h2
  have w0 : 0 ≤ H * v := by positivity
  rcases w0.eq_or_lt with e | e
  · rw [← e]; linarith only [p2]
  · have k1 := mul_pos p1 e
    have k2 := mul_nonneg p2.le (sub_nonneg.2 v1)
    linarith only [k1, k2]

theorem mz_spec {r1 r2 H : ℕ} {v : ℝ} (e0 : 0 < (r2 + (r1 - r2) * (H * v) : ℝ)) :
    2 + mz r1 r2 H v = 4 * r1 * (H * v) / (r2 + (r1 - r2) * (H * v)) ∧
      2 * (r1 + r2) + (r2 - r1) * mz r1 r2 H v = 4 * r1 * r2 / (r2 + (r1 - r2) * (H * v)) := by
  unfold mz
  constructor
  · rw [eq_div_iff e0.ne', add_mul, div_mul_cancel₀ _ e0.ne']; ring
  · rw [eq_div_iff e0.ne', add_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ e0.ne']; ring

theorem mz_abs {r1 r2 H : ℕ} {v : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (v0 : 0 ≤ v) (v1 : H * v ≤ 1) : |mz r1 r2 H v| ≤ 2 := by
  have e0 := mz_den h1 h2 v0 v1
  have p2 : (0 : ℝ) < r2 := by exact_mod_cast h2
  obtain ⟨a, -⟩ := mz_spec e0
  have w0 : 0 ≤ 4 * r1 * (H * v) / (r2 + (r1 - r2) * (H * v)) := by positivity
  have w1 : 4 * r1 * (H * v) / (r2 + (r1 - r2) * (H * v)) ≤ 4 := by
    rw [div_le_iff₀ e0]
    have := mul_nonneg p2.le (sub_nonneg.2 v1)
    linarith only [this]
  rw [abs_le]; constructor <;> linarith only [a, w0, w1]

theorem hasDerivAt_mz {r1 r2 H : ℕ} {v : ℝ} (e0 : 0 < (r2 + (r1 - r2) * (H * v) : ℝ)) :
    HasDerivAt (mz r1 r2 H) (4 * r1 * r2 * H / (r2 + (r1 - r2) * (H * v)) ^ 2) v := by
  have l := (hasDerivAt_id v).const_mul (H : ℝ)
  have h := ((l.const_mul (2 * (r1 + r2) : ℝ)).sub_const (2 * r2 : ℝ)).div ((l.const_mul (r1 - r2 : ℝ)).const_add (r2 : ℝ)) e0.ne'
  refine h.congr_deriv ?_
  simp only [id]
  congr 1; ring

/-- `d ≥ 4·m`. -/
theorem mz_dlow {r1 r2 H m : ℕ} {v : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) (v0 : 0 ≤ v) (v1 : H * v ≤ 1) (m1 : m ≤ r1) (m2 : m ≤ r2) :
    4 * (m : ℝ) ≤ 4 * r1 * r2 / (r2 + (r1 - r2) * (H * v)) := by
  have e0 := mz_den h1 h2 v0 v1
  have p1 : (m : ℝ) ≤ r1 := by exact_mod_cast m1
  have p2 : (m : ℝ) ≤ r2 := by exact_mod_cast m2
  have m0 : (0 : ℝ) ≤ m := by positivity
  have w0 : 0 ≤ H * v := by positivity
  rw [le_div_iff₀ e0]
  have k1 := mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ r2)
  have k2 := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ r1)
  have k3 := mul_le_mul_of_nonneg_left k2 w0
  have k4 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 v1)
  linarith only [k3, k4]

end Mathri.Special.GammaInc
