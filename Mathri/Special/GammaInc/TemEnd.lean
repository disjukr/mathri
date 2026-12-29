/-
**Temme's form on a cell**, relatively: from its end `λ = L`, where `Q` is known by the fraction, down to `1` (`tem_right`), and from
`λ = l₀`, where `P` is known by the series, up to `1` (`tem_left`). At the ends `erfc(√(aφ(λ)))/2 = e(a, λ)·J(a)`
(`Mathri.Special.GammaInc.jj_erfc`), so that polynomials are compared. All is against `K = 1/(c·G(a))` times the form, `c` the polynomial
for `1/G`; as the two halves add to `1` at `x = a`, `K` is near `1` (`tem_norm`).
-/
module

public import Mathri.Special.GammaInc.EndCell
public import Mathri.Special.GammaInc.Uniform
import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set

/-- `λ ≥ 1`. -/
theorem tem_right {a L c C J ε ε' η η' x : ℝ} {s : ℝ → ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L) (c0 : 0 < c) (hx : a ≤ x) (hx2 : x ≤ L * a)
    (hp : ∀ lo hi : ℝ, 1 ≤ lo → lo ≤ hi → hi ≤ L →
      |(igamma a (a * hi) - Real.exp (-lnG a) / c * app 1 a s (a * hi)) - (igamma a (a * lo) - Real.exp (-lnG a) / c * app 1 a s (a * lo))| ≤
        ε * (igamma a (a * hi) - igamma a (a * lo)))
    (hC : |dens a (L * a) * (C / c) - igammac a (L * a)| ≤ ε' * igammac a (L * a))
    (hJ : |jj (phi L) a - J| ≤ η) (hE : |J + s L - C / L| ≤ η') (hη : L * (η + η') ≤ (ε - ε') * c) :
    |Real.exp (-lnG a) / c * (erfc √(a * phi (x / a)) / 2 + ee a (x / a) * s (x / a)) - igammac a x| ≤ ε * igammac a x := by
  have a0 : 0 < a := by linarith only [ha]
  have L0 : 0 < L := by linarith only [hL]
  have e0 := ee_pos a0 L
  have hQ := dens_le_Q ha (by positivity : 0 < L * a)
  have d2 := dens_eq (l := L) a0 L0
  rw [mul_comm a L] at d2
  rw [d2] at hQ hC
  set E := Real.exp (-lnG a)
  have E0 : 0 < E := Real.exp_pos _
  have m := hp (x / a) L ((one_le_div a0).2 hx) ((div_le_iff₀ a0).2 hx2) le_rfl
  rw [show a * (x / a) = x by field_simp] at m
  have ap : ∀ y, igamma a y - E / c * app 1 a s y =
      E / c * (erfc √(a * phi (y / a)) / 2 + ee a (y / a) * s (y / a)) - igammac a y + 1 := fun y => by
    unfold app igammac; ring
  rw [ap, ap, show a * L / a = L by field_simp, mul_comm a L] at m
  have w : |E / c * (erfc √(a * phi L) / 2 + ee a L * s L) - igammac a (L * a)| ≤ ε * igammac a (L * a) := by
    rw [jj_erfc a0 L0]
    have e : E / c * (ee a L * jj (phi L) a + ee a L * s L) - igammac a (L * a) =
        ee a L * E / c * ((jj (phi L) a - J) + (J + s L - C / L)) + (ee a L / L * E * (C / c) - igammac a (L * a)) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < ee a L * E / c)]
    have s3 := mul_le_mul_of_nonneg_left ((abs_add_le (jj (phi L) a - J) (J + s L - C / L)).trans (add_le_add hJ hE))
      (by positivity : 0 ≤ ee a L * E / c)
    have s4 := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ ee a L / L * E / c)
    have η0 : 0 ≤ η + η' := add_nonneg ((abs_nonneg _).trans hJ) ((abs_nonneg _).trans hE)
    have s5 : 0 ≤ ε - ε' := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) c0
      linarith only [this, hη, mul_nonneg L0.le η0]
    have s6 := mul_le_mul_of_nonneg_left hQ s5
    have e1 : ee a L / L * E / c * (L * (η + η')) = ee a L * E / c * (η + η') := by field_simp
    have e2 : ee a L / L * E / c * ((ε - ε') * c) = (ε - ε') * (ee a L / L * E) := by field_simp
    rw [e1, e2] at s4
    linarith only [s3, s4, s6, hC]
  have s := abs_sub_abs_le_abs_sub (E / c * (erfc √(a * phi (x / a)) / 2 + ee a (x / a) * s (x / a)) - igammac a x)
    (E / c * (erfc √(a * phi L) / 2 + ee a L * s L) - igammac a (L * a))
  rw [show ∀ p q : ℝ, q + 1 - (p + 1) = -(p - q) by intros; ring, abs_neg] at m
  have eQ : igamma a (L * a) - igamma a x = igammac a x - igammac a (L * a) := by unfold igammac; ring
  rw [eQ] at m
  linarith only [s, m, w]

/-- `λ ≤ 1`. -/
theorem tem_left {a l c C J ε ε' η η' x : ℝ} {s : ℝ → ℝ} (ha : 0 < a) (l0 : 0 < l) (c0 : 0 < c) (hx : l * a ≤ x) (hx2 : x ≤ a)
    (hp : ∀ lo hi : ℝ, l ≤ lo → lo ≤ hi → hi ≤ 1 →
      |(igamma a (a * hi) - Real.exp (-lnG a) / c * app (-1) a s (a * hi)) -
        (igamma a (a * lo) - Real.exp (-lnG a) / c * app (-1) a s (a * lo))| ≤ ε * (igamma a (a * hi) - igamma a (a * lo)))
    (hC : |l * a * dens a (l * a) / a * (C / c) - igamma a (l * a)| ≤ ε' * igamma a (l * a))
    (hJ : |jj (phi l) a - J| ≤ η) (hE : |J - s l - C| ≤ η') (hη : η + η' ≤ (ε - ε') * c) :
    |Real.exp (-lnG a) / c * (erfc √(a * phi (x / a)) / 2 - ee a (x / a) * s (x / a)) - igamma a x| ≤ ε * igamma a x := by
  have e0 := ee_pos ha l
  have hQ := xdens_le_P ha (by positivity : 0 < l * a)
  have d2 := dens_eq (l := l) ha l0
  set E := Real.exp (-lnG a)
  have E0 : 0 < E := Real.exp_pos _
  have dd : l * a * dens a (l * a) / a = ee a l * E := by
    rw [mul_comm l a, d2]; field_simp
  rw [dd] at hQ hC
  have m := hp l (x / a) le_rfl ((le_div_iff₀ ha).2 hx) ((div_le_one ha).2 hx2)
  rw [show a * (x / a) = x by field_simp] at m
  have ap : ∀ y, igamma a y - E / c * app (-1) a s y =
      -(E / c * (erfc √(a * phi (y / a)) / 2 - ee a (y / a) * s (y / a)) - igamma a y) := fun y => by unfold app; ring
  rw [ap, ap, show a * l / a = l by field_simp, mul_comm a l] at m
  have w : |E / c * (erfc √(a * phi l) / 2 - ee a l * s l) - igamma a (l * a)| ≤ ε * igamma a (l * a) := by
    rw [jj_erfc ha l0]
    have e : E / c * (ee a l * jj (phi l) a - ee a l * s l) - igamma a (l * a) =
        ee a l * E / c * ((jj (phi l) a - J) + (J - s l - C)) + (ee a l * E * (C / c) - igamma a (l * a)) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < ee a l * E / c)]
    have s3 := mul_le_mul_of_nonneg_left ((abs_add_le (jj (phi l) a - J) (J - s l - C)).trans (add_le_add hJ hE))
      (by positivity : 0 ≤ ee a l * E / c)
    have s4 := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ ee a l * E / c)
    have η0 : 0 ≤ η + η' := add_nonneg ((abs_nonneg _).trans hJ) ((abs_nonneg _).trans hE)
    have s5 : 0 ≤ ε - ε' := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) c0
      linarith only [this, hη, η0]
    have s6 := mul_le_mul_of_nonneg_left hQ s5
    have e2 : ee a l * E / c * ((ε - ε') * c) = (ε - ε') * (ee a l * E) := by field_simp
    rw [e2] at s4
    linarith only [s3, s4, s6, hC]
  have s := abs_sub_abs_le_abs_sub (E / c * (erfc √(a * phi (x / a)) / 2 - ee a (x / a) * s (x / a)) - igamma a x)
    (E / c * (erfc √(a * phi l) / 2 - ee a l * s l) - igamma a (l * a))
  rw [show ∀ p q : ℝ, -p - -q = -(p - q) by intros; ring, abs_neg] at m
  linarith only [s, m, w]

/-- `K` is near `1`. -/
theorem tem_norm {a K σ ε : ℝ} (h1 : |K * (erfc √(a * phi (a / a)) / 2 + σ) - igammac a a| ≤ ε * igammac a a)
    (h2 : |K * (erfc √(a * phi (a / a)) / 2 - σ) - igamma a a| ≤ ε * igamma a a) (ha : 0 < a) : |K - 1| ≤ ε := by
  have e : erfc √(a * phi (a / a)) = 1 := by
    rw [div_self ha.ne', show phi 1 = 0 by unfold phi; rw [Real.log_one]; ring, mul_zero, Real.sqrt_zero, erfc, erf_zero, sub_zero]
  rw [e] at h1 h2
  have : K - 1 = (K * (1 / 2 + σ) - igammac a a) + (K * (1 / 2 - σ) - igamma a a) := by unfold igammac; ring
  rw [this]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold igammac; ring

end Mathri.Special.GammaInc
