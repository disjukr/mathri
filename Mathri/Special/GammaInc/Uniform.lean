/-
The uniform approximation of `P(a, x)`, `λ = x/a` (Temme's form),

    τ = 1, λ ≥ 1:    P ≈ 1 - (erfc(√(a·φ(λ)))/2 + e(a, λ)·s(λ))
    τ = -1, λ ≤ 1:   P ≈      erfc(√(a·φ(λ)))/2 - e(a, λ)·s(λ)

for a differentiable `s`. Its derivative in `x` is `e/λ` times `g(λ) + (λ-1)·s(λ) - λ·s'(λ)/a`,
`g(λ) = |λ-1|/√(2φ(λ))` (`hasDerivAt_app`), and the density of `P` is `e/λ` times `1/G(a)`. So the error of the
approximation follows from an inequality between the two factors, with no exponential in it (`piece`).
-/
module

public import Mathri.Special.GammaInc.Cmp
public import FloatLib.Numerics.SpecialFunctions.Erf
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set

/-- `|λ - 1|/√(2φ(λ))`. -/
noncomputable def gg (l : ℝ) : ℝ := |l - 1| / √(2 * phi l)

/-- The approximation, without its constant `(1 + τ)/2`. -/
noncomputable def app (τ a : ℝ) (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(τ / 2) * erfc √(a * phi (x / a)) - ee a (x / a) * s (x / a)

theorem hasDerivAt_erfc (y : ℝ) : HasDerivAt erfc (-(2 / √Real.pi * Real.exp (-y ^ 2))) y := by
  exact (hasDerivAt_erf y).const_sub 1

theorem hasDerivAt_ee {a l : ℝ} (hl : 0 < l) : HasDerivAt (ee a) (-(a * ((l - 1) / l)) * ee a l) l := by
  have h := (((hasDerivAt_phi hl).const_mul a).neg.exp).div_const √(2 * Real.pi * a)
  refine h.congr_deriv ?_
  unfold ee
  simp only [Pi.neg_apply]
  ring

/-- In `λ`. -/
private theorem deriv_l {τ a l s' : ℝ} {s : ℝ → ℝ} (ha : 0 < a) (hl : 0 < l) (h1 : l ≠ 1)
    (hτ : τ * (l - 1) = |l - 1|) (hs : HasDerivAt s s' l) :
    HasDerivAt (fun l => -(τ / 2) * erfc √(a * phi l) - ee a l * s l)
      (a * (ee a l / l * (gg l + (l - 1) * s l - l * s' / a))) l := by
  have hp := phi_pos hl h1
  have hap : 0 < a * phi l := mul_pos ha hp
  have hpi := Real.pi_pos
  have d1 := ((hasDerivAt_phi hl).const_mul a).sqrt hap.ne'
  have d2 := (hasDerivAt_erfc √(a * phi l)).comp l d1
  have d3 := (d2.const_mul (-(τ / 2))).sub ((hasDerivAt_ee (a := a) hl).mul hs)
  refine d3.congr_deriv ?_
  rw [Real.sq_sqrt hap.le]
  have e1 : gg l = τ * (l - 1) / √(2 * phi l) := by rw [hτ]; rfl
  have e2 : √(2 * Real.pi * a) * √(2 * phi l) = 2 * (√Real.pi * √(a * phi l)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * a * (2 * phi l) = 2 ^ 2 * (Real.pi * (a * phi l)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have p1 : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  have p2 : 0 < √(a * phi l) := Real.sqrt_pos.2 hap
  have p3 : 0 < √(2 * phi l) := Real.sqrt_pos.2 (by positivity)
  have p4 : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by positivity)
  have e3 : a * (ee a l / l * gg l) = Real.exp (-(a * phi l)) * a * τ * (l - 1) / (l * (2 * (√Real.pi * √(a * phi l)))) := by
    rw [← e2, e1]; unfold ee; field_simp
  have e4 : a * (ee a l / l * (gg l + (l - 1) * s l - l * s' / a)) =
      a * (ee a l / l * gg l) + (a * ((l - 1) / l) * ee a l * s l - ee a l * s') := by
    field_simp
    ring
  rw [e4, e3]
  have e5 : -(τ / 2) * (-(2 / √Real.pi * Real.exp (-(a * phi l))) * (a * ((l - 1) / l) / (2 * √(a * phi l)))) =
      Real.exp (-(a * phi l)) * a * τ * (l - 1) / (l * (2 * (√Real.pi * √(a * phi l)))) := by
    field_simp
  rw [e5]
  ring

theorem hasDerivAt_app {τ a l s' : ℝ} {s : ℝ → ℝ} (ha : 0 < a) (hl : 0 < l) (h1 : l ≠ 1)
    (hτ : τ * (l - 1) = |l - 1|) (hs : HasDerivAt s s' l) :
    HasDerivAt (app τ a s) (ee a l / l * (gg l + (l - 1) * s l - l * s' / a)) (a * l) := by
  have e : a * l / a = l := mul_div_cancel_left₀ l ha.ne'
  have h := deriv_l ha hl h1 hτ hs
  rw [← e] at h
  have h2 := h.comp (a * l) ((hasDerivAt_id (a * l)).div_const a)
  rw [e] at h2
  refine HasDerivAt.congr_deriv h2 ?_
  field_simp

theorem continuousOn_app {τ a lo hi : ℝ} {s : ℝ → ℝ} (ha : 0 < a) (hlo : 0 < lo) (hs : ContinuousOn s (Icc lo hi)) :
    ContinuousOn (app τ a s) (Icc (a * lo) (a * hi)) := by
  have hm : MapsTo (fun x => x / a) (Icc (a * lo) (a * hi)) (Icc lo hi) := fun x hx =>
    ⟨by rw [le_div_iff₀ ha, mul_comm]; exact hx.1, by rw [div_le_iff₀ ha, mul_comm]; exact hx.2⟩
  have cd : ContinuousOn (fun x : ℝ => x / a) (Icc (a * lo) (a * hi)) := (continuous_id.div_const a).continuousOn
  have cp : ContinuousOn phi (Icc lo hi) := fun l hl =>
    (hasDerivAt_phi (hlo.trans_le hl.1)).continuousAt.continuousWithinAt
  have ce : ContinuousOn (ee a) (Icc lo hi) := fun l hl =>
    (hasDerivAt_ee (hlo.trans_le hl.1)).continuousAt.continuousWithinAt
  have cf : Continuous erfc := continuous_iff_continuousAt.2 fun y => (hasDerivAt_erfc y).continuousAt
  have c : ContinuousOn (fun l => -(τ / 2) * erfc √(a * phi l) - ee a l * s l) (Icc lo hi) :=
    ((cf.comp_continuousOn (cp.const_mul a).sqrt).const_mul _).sub (ce.mul hs)
  exact c.comp cd hm

/-- **One piece**: between `λ = lo` and `λ = hi` the error changes by at most `ε` times what `P` does. -/
theorem piece {τ a lo hi ε : ℝ} {s s' : ℝ → ℝ} (ha : 0 < a) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hs : ∀ l ∈ Icc lo hi, HasDerivAt s (s' l) l) (hτ : ∀ l ∈ Ioo lo hi, l ≠ 1 ∧ τ * (l - 1) = |l - 1|)
    (hr : ∀ l ∈ Ioo lo hi, |gg l + (l - 1) * s l - l * s' l / a - Real.exp (-lnG a)| ≤ ε * Real.exp (-lnG a)) :
    |(igamma a (a * hi) - app τ a s (a * hi)) - (igamma a (a * lo) - app τ a s (a * lo))| ≤
      ε * (igamma a (a * hi) - igamma a (a * lo)) := by
  refine cmp (F' := fun x => ee a (x / a) / (x / a) *
    (gg (x / a) + (x / a - 1) * s (x / a) - x / a * s' (x / a) / a)) ha (mul_pos ha hlo)
    (mul_le_mul_of_nonneg_left hlh ha.le)
    (continuousOn_app ha hlo fun l hl => (hs l hl).continuousAt.continuousWithinAt) ?_ ?_
  all_goals
    intro x hx
    have m : x / a ∈ Ioo lo hi := ⟨by rw [lt_div_iff₀ ha, mul_comm]; exact hx.1, by rw [div_lt_iff₀ ha, mul_comm]; exact hx.2⟩
    have e : x = a * (x / a) := by field_simp
    have l0 := hlo.trans m.1
  · have h := hasDerivAt_app ha l0 (hτ _ m).1 (hτ _ m).2 (hs _ ⟨m.1.le, m.2.le⟩)
    rwa [← e] at h
  · have hd : dens a x = ee a (x / a) / (x / a) * Real.exp (-lnG a) := by
      conv_lhs => rw [e]
      exact dens_eq ha l0
    have p : 0 < ee a (x / a) / (x / a) := div_pos (ee_pos ha _) l0
    rw [hd, ← mul_sub, abs_mul, abs_of_pos p]
    calc _ ≤ ee a (x / a) / (x / a) * (ε * Real.exp (-lnG a)) := mul_le_mul_of_nonneg_left (hr _ m) p.le
      _ = _ := by ring

end Mathri.Special.GammaInc
