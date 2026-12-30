/-
The equation of the order `n` in the variable `σ` of a function `Z(σ)`, `|Z| < 1`: with `x = n·√((1 + Z)/(1 - Z))` (`xL`), so that
`x²/n² - 1 = 2Z/(1 - Z)`, `x' = x·S` for `S = Z'/(1 - Z²)` (`sL`), and `Φ = y/√S` satisfies `Φ'' = -(n²·S²·2Z/(1 - Z) - ψ)·Φ`, `ψ = L²/4 - L'/2`,
`L = S'/S` (`lang_has`). For the solution `Z ~ σ` of `S²·Z/(1 - Z) = σ` this is Langer's form `Φ'' = -(2n²σ - ψ)·Φ`; a polynomial that nearly
solves it does as well, as the difference is a relative error of the coefficient, and all of `S`, `L` and `ψ` are rational in it.

`Φ` against `A·P + B·P'/θ²`, `θ³ = 2n²`, `P'' = -t·P` at `t = θσ`: `airy_form`. The difference `E` of the two satisfies `E' = V + r₀`,
`V' = -v·E + r`; `osc_growth` bounds it from an edge to either side.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN

/-- `x`. -/
noncomputable def xL (n Z : ℝ) : ℝ := n * √((1 + Z) / (1 - Z))

/-- `S = d(ln x)/dσ`. -/
noncomputable def sL (Z Z₁ : ℝ) : ℝ := Z₁ / (1 - Z ^ 2)

/-- `L = S'/S`. -/
noncomputable def lL (Z Z₁ Z₂ : ℝ) : ℝ := Z₂ / Z₁ + 2 * Z * Z₁ / (1 - Z ^ 2)

/-- `L'`. -/
noncomputable def mL (Z Z₁ Z₂ Z₃ : ℝ) : ℝ :=
  (Z₃ * Z₁ - Z₂ ^ 2) / Z₁ ^ 2 + 2 * ((Z₁ ^ 2 + Z * Z₂) * (1 - Z ^ 2) + 2 * Z ^ 2 * Z₁ ^ 2) / (1 - Z ^ 2) ^ 2

/-- `ψ`. -/
noncomputable def psL (Z Z₁ Z₂ Z₃ : ℝ) : ℝ := lL Z Z₁ Z₂ ^ 2 / 4 - mL Z Z₁ Z₂ Z₃ / 2

/-- `Φ' = √S·d - L/2·y/√S`, `d = x·dy/dx`. -/
noncomputable def vL (y d Z Z₁ Z₂ : ℝ) : ℝ := √(sL Z Z₁) * d - lL Z Z₁ Z₂ / 2 * (y / √(sL Z Z₁))

private theorem one_sub_sq {z : ℝ} (h : |z| < 1) : 0 < 1 - z ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one z).2 h; linarith only [this]

theorem sL_pos {z z₁ : ℝ} (h : |z| < 1) (h1 : 0 < z₁) : 0 < sL z z₁ := div_pos h1 (one_sub_sq h)

theorem xL_pos {n z : ℝ} (hn : 0 < n) (h : |z| < 1) : 0 < xL n z := by
  obtain ⟨a, b⟩ := abs_lt.1 h
  exact mul_pos hn (Real.sqrt_pos.2 (div_pos (by linarith only [a]) (by linarith only [b])))

theorem xL_sq {n z : ℝ} (h : |z| < 1) : xL n z ^ 2 = n ^ 2 * (1 + 2 * z / (1 - z)) := by
  obtain ⟨a, b⟩ := abs_lt.1 h
  have b' : 0 < 1 - z := by linarith only [b]
  rw [xL, mul_pow, Real.sq_sqrt (div_nonneg (by linarith only [a]) b'.le)]
  field_simp; ring

variable {n σ : ℝ} {Z Z₁ Z₂ Z₃ : ℝ → ℝ}

theorem xL_has (h : |Z σ| < 1) (h1 : HasDerivAt Z (Z₁ σ) σ) :
    HasDerivAt (fun σ => xL n (Z σ)) (xL n (Z σ) * sL (Z σ) (Z₁ σ)) σ := by
  obtain ⟨a, b⟩ := abs_lt.1 h
  have a' : 0 < 1 + Z σ := by linarith only [a]
  have b' : 0 < 1 - Z σ := by linarith only [b]
  have q := div_pos a' b'
  refine (((h1.const_add 1).div (h1.const_sub 1) b'.ne').sqrt q.ne' |>.const_mul n).congr_deriv ?_
  have s := Real.sq_sqrt q.le
  have s0 := Real.sqrt_pos.2 q
  rw [xL, sL, show 1 - Z σ ^ 2 = (1 + Z σ) * (1 - Z σ) by ring]
  generalize √((1 + Z σ) / (1 - Z σ)) = r at *
  have s' : r ^ 2 * (1 - Z σ) = 1 + Z σ := by rw [s]; field_simp
  field_simp
  linear_combination (-2 * n * Z₁ σ) * s'

theorem sL_has (h : |Z σ| < 1) (h0 : 0 < Z₁ σ) (h1 : HasDerivAt Z (Z₁ σ) σ) (h2 : HasDerivAt Z₁ (Z₂ σ) σ) :
    HasDerivAt (fun σ => sL (Z σ) (Z₁ σ)) (lL (Z σ) (Z₁ σ) (Z₂ σ) * sL (Z σ) (Z₁ σ)) σ := by
  have o := one_sub_sq h
  refine (h2.div ((h1.pow 2).const_sub 1) o.ne').congr_deriv ?_
  rw [lL, sL]; simp only [Pi.pow_apply]; field_simp; push_cast; ring

theorem lL_has (h : |Z σ| < 1) (h0 : 0 < Z₁ σ) (h1 : HasDerivAt Z (Z₁ σ) σ) (h2 : HasDerivAt Z₁ (Z₂ σ) σ) (h3 : HasDerivAt Z₂ (Z₃ σ) σ) :
    HasDerivAt (fun σ => lL (Z σ) (Z₁ σ) (Z₂ σ)) (mL (Z σ) (Z₁ σ) (Z₂ σ) (Z₃ σ)) σ := by
  have o := one_sub_sq h
  refine ((h3.div h2 h0.ne').add (((h1.const_mul 2).mul h2).div ((h1.pow 2).const_sub 1) o.ne')).congr_deriv ?_
  rw [mL]; simp only [Pi.pow_apply, Pi.mul_apply]; field_simp; push_cast; ring

/-- **The equation in `σ`.** -/
theorem lang_has {y d : ℝ → ℝ} (h : |Z σ| < 1) (h0 : 0 < Z₁ σ) (h1 : HasDerivAt Z (Z₁ σ) σ) (h2 : HasDerivAt Z₁ (Z₂ σ) σ)
    (h3 : HasDerivAt Z₂ (Z₃ σ) σ) (hn : 0 < n) (hy : HasDerivAt y (d (xL n (Z σ)) / xL n (Z σ)) (xL n (Z σ)))
    (hd : HasDerivAt d ((n ^ 2 - xL n (Z σ) ^ 2) * y (xL n (Z σ)) / xL n (Z σ)) (xL n (Z σ))) :
    HasDerivAt (fun σ => y (xL n (Z σ)) / √(sL (Z σ) (Z₁ σ))) (vL (y (xL n (Z σ))) (d (xL n (Z σ))) (Z σ) (Z₁ σ) (Z₂ σ)) σ ∧
    HasDerivAt (fun σ => vL (y (xL n (Z σ))) (d (xL n (Z σ))) (Z σ) (Z₁ σ) (Z₂ σ))
      (-(n ^ 2 * sL (Z σ) (Z₁ σ) ^ 2 * (2 * Z σ / (1 - Z σ)) - psL (Z σ) (Z₁ σ) (Z₂ σ) (Z₃ σ)) *
        (y (xL n (Z σ)) / √(sL (Z σ) (Z₁ σ)))) σ := by
  have x0 := (xL_pos hn h).ne'
  have s0 := sL_pos h h0
  have q0 := Real.sqrt_pos.2 s0
  have qs := Real.sq_sqrt s0.le
  have X := xL_has (n := n) h h1
  have dy := (hy.comp σ X).congr_deriv (show _ = sL (Z σ) (Z₁ σ) * d (xL n (Z σ)) by field_simp)
  have dd := (hd.comp σ X).congr_deriv (show _ = -(n ^ 2 * (2 * Z σ / (1 - Z σ))) * sL (Z σ) (Z₁ σ) * y (xL n (Z σ)) by
    rw [xL_sq h] at *; field_simp; ring)
  have dq := ((sL_has h h0 h1 h2).sqrt s0.ne').congr_deriv (show _ = lL (Z σ) (Z₁ σ) (Z₂ σ) / 2 * √(sL (Z σ) (Z₁ σ)) by
    field_simp; rw [qs])
  have dl := lL_has h h0 h1 h2 h3
  have dp : HasDerivAt (fun σ => y (xL n (Z σ)) / √(sL (Z σ) (Z₁ σ))) (vL (y (xL n (Z σ))) (d (xL n (Z σ))) (Z σ) (Z₁ σ) (Z₂ σ)) σ := by
    refine (dy.div dq q0.ne').congr_deriv ?_
    rw [vL]
    simp only [Function.comp_apply]
    generalize √(sL (Z σ) (Z₁ σ)) = q at *
    rw [← qs]; field_simp
  refine ⟨dp, ((dq.mul dd).sub ((dl.div_const 2).mul dp)).congr_deriv ?_⟩
  rw [vL, psL]
  simp only [Function.comp_apply]
  generalize √(sL (Z σ) (Z₁ σ)) = q at *
  rw [← qs]; field_simp; ring

/-- **The form**: `A·P(θσ) + B·P'(θσ)/θ²` has the derivative `(A' - σB)·P + θ(A + B'/θ³)·P'`, and solves `Φ'' = -(θ³σ - ψ)Φ` up to `r₁·P + θ·r₂·P'`. -/
theorem airy_form {θ ψ : ℝ} (hθ : 0 < θ) {P P₁ A A₁ B B₁ : ℝ → ℝ} {A₂ B₂ e : ℝ} (hP : HasDerivAt P (P₁ (θ * σ)) (θ * σ))
    (hP₁ : HasDerivAt P₁ (-(θ * σ) * P (θ * σ) + e) (θ * σ)) (a1 : HasDerivAt A (A₁ σ) σ) (a2 : HasDerivAt A₁ A₂ σ)
    (b1 : HasDerivAt B (B₁ σ) σ) (b2 : HasDerivAt B₁ B₂ σ) :
    HasDerivAt (fun σ => A σ * P (θ * σ) + B σ * P₁ (θ * σ) / θ ^ 2)
      ((A₁ σ - σ * B σ) * P (θ * σ) + θ * (A σ + B₁ σ / θ ^ 3) * P₁ (θ * σ) + B σ * e / θ) σ ∧
    HasDerivAt (fun σ => (A₁ σ - σ * B σ) * P (θ * σ) + θ * (A σ + B₁ σ / θ ^ 3) * P₁ (θ * σ))
      (-(θ ^ 3 * σ - ψ) * (A σ * P (θ * σ) + B σ * P₁ (θ * σ) / θ ^ 2) + (A₂ - B σ - 2 * σ * B₁ σ - ψ * A σ) * P (θ * σ) +
        θ * (2 * A₁ σ + (B₂ - ψ * B σ) / θ ^ 3) * P₁ (θ * σ) + θ ^ 2 * (A σ + B₁ σ / θ ^ 3) * e) σ := by
  have t : HasDerivAt (fun σ => θ * σ) θ σ := ((hasDerivAt_id σ).const_mul θ).congr_deriv (mul_one θ)
  have p := hP.comp σ t
  have p1 := hP₁.comp σ t
  constructor
  · refine ((a1.mul p).add ((b1.mul p1).div_const (θ ^ 2))).congr_deriv ?_
    simp only [Function.comp_apply]; field_simp; ring
  · refine (((a2.sub ((hasDerivAt_id σ).mul b1)).mul p).add (((a1.add (b2.div_const (θ ^ 3))).const_mul θ).mul p1)).congr_deriv ?_
    simp only [Function.comp_apply, id, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; field_simp; ring

/-- `H = (μE)² + V²` has the derivative `D` with `|D| ≤ (κ + η)·H + ρ²/η`. -/
private theorem energy {μ κ η ρ E V v r₀ r : ℝ} (hη : 0 < η) (hκ : |μ ^ 2 - v| ≤ κ * μ) (hr : (μ * r₀) ^ 2 + r ^ 2 ≤ ρ ^ 2) (hμ : 0 < μ) :
    |2 * μ ^ 2 * E * (V + r₀) + 2 * V * (-(v * E) + r)| ≤ (κ + η) * ((μ * E) ^ 2 + V ^ 2) + ρ ^ 2 / η := by
  have e : 2 * μ ^ 2 * E * (V + r₀) + 2 * V * (-(v * E) + r) = 2 * (E * V) * (μ ^ 2 - v) + (2 * (μ * E) * (μ * r₀) + 2 * V * r) := by ring
  have a : |2 * (E * V) * (μ ^ 2 - v)| ≤ κ * ((μ * E) ^ 2 + V ^ 2) := by
    have κ0 : 0 ≤ κ * μ := (abs_nonneg _).trans hκ
    rw [abs_mul, abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left hκ (by positivity)).trans ?_
    have k0 : 0 ≤ κ := nonneg_of_mul_nonneg_left κ0 hμ
    have q := two_mul_le_add_sq (μ * |E|) |V|
    rw [mul_pow, sq_abs, sq_abs] at q
    have := mul_le_mul_of_nonneg_left q k0
    rw [abs_mul, mul_pow]
    linarith only [this]
  have b : ∀ x y : ℝ, |2 * x * y| ≤ η * x ^ 2 + y ^ 2 / η := fun x y => by
    have h1 := sq_nonneg (η * x - y)
    have h2 := sq_nonneg (η * x + y)
    have h3 : η * (η * x ^ 2 + y ^ 2 / η) = (η * x) ^ 2 + y ^ 2 := by field_simp
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_left ?_ hη <;> linarith only [h1, h2, h3]
  have b1 := b (μ * E) (μ * r₀)
  have b2 := b V r
  have c := div_le_div_of_nonneg_right hr hη.le
  rw [add_div] at c
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a (abs_add_le _ _)).trans ?_)
  linarith only [b1, b2, c]

/-- **The growth of the error**: from `a` to either side, `H + c ≤ e^(k|t-a|)·(H(a) + c)`, `k = κ + η`, `c = ρ²/(ηk)`. -/
theorem osc_growth {l h μ κ η ρ : ℝ} {E V v r₀ r : ℝ → ℝ} (hη : 0 < η) (hκ0 : 0 ≤ κ) (hμ : 0 < μ)
    (hE : ∀ t, l ≤ t → t ≤ h → HasDerivAt E (V t + r₀ t) t) (hV : ∀ t, l ≤ t → t ≤ h → HasDerivAt V (-(v t * E t) + r t) t)
    (hκ : ∀ t, l ≤ t → t ≤ h → |μ ^ 2 - v t| ≤ κ * μ) (hr : ∀ t, l ≤ t → t ≤ h → (μ * r₀ t) ^ 2 + r t ^ 2 ≤ ρ ^ 2)
    {a t : ℝ} (a1 : l ≤ a) (a2 : a ≤ h) (t1 : l ≤ t) (t2 : t ≤ h) :
    (μ * E t) ^ 2 + V t ^ 2 + ρ ^ 2 / (η * (κ + η)) ≤
      Real.exp ((κ + η) * |t - a|) * ((μ * E a) ^ 2 + V a ^ 2 + ρ ^ 2 / (η * (κ + η))) := by
  set k := κ + η with hkd
  have k0 : 0 < k := by positivity
  set c := ρ ^ 2 / (η * k) with hc
  have kc : k * c = ρ ^ 2 / η := by rw [hc]; field_simp
  have dH : ∀ t, l ≤ t → t ≤ h → HasDerivAt (fun t => (μ * E t) ^ 2 + V t ^ 2 + c)
      (2 * μ ^ 2 * E t * (V t + r₀ t) + 2 * V t * (-(v t * E t) + r t)) t := fun t a b => by
    refine ((((hE t a b).const_mul μ).pow 2).add ((hV t a b).pow 2) |>.add_const c).congr_deriv ?_
    push_cast; ring
  have en := fun t (a : l ≤ t) (b : t ≤ h) => energy (E := E t) (V := V t) hη (hκ t a b) (hr t a b) hμ
  have dx : ∀ s t : ℝ, HasDerivAt (fun t => Real.exp (s * t)) (Real.exp (s * t) * s) t := fun s t =>
    (((hasDerivAt_id t).const_mul s).exp).congr_deriv (by simp)
  have dP : ∀ s t, l ≤ t → t ≤ h → HasDerivAt (fun t => Real.exp (s * t) * ((μ * E t) ^ 2 + V t ^ 2 + c))
      (Real.exp (s * t) * s * ((μ * E t) ^ 2 + V t ^ 2 + c) +
        Real.exp (s * t) * (2 * μ ^ 2 * E t * (V t + r₀ t) + 2 * V t * (-(v t * E t) + r t))) t := fun s t a b => (dx s t).mul (dH t a b)
  have up : MonotoneOn (fun t => Real.exp (k * t) * ((μ * E t) ^ 2 + V t ^ 2 + c)) (Set.Icc l h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc l h) (fun t ht => (dP k t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => (dP k t (interior_subset ht).1 (interior_subset ht).2).differentiableAt.differentiableWithinAt) (fun t ht => by
        have ht := interior_subset ht
        rw [(dP k t ht.1 ht.2).deriv, mul_assoc, ← mul_add]
        have := (abs_le.1 (en t ht.1 ht.2)).1
        exact mul_nonneg (Real.exp_pos _).le (by rw [mul_add, kc]; linarith only [this]))
  have dn : AntitoneOn (fun t => Real.exp (-k * t) * ((μ * E t) ^ 2 + V t ^ 2 + c)) (Set.Icc l h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc l h) (fun t ht => (dP (-k) t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => (dP (-k) t (interior_subset ht).1 (interior_subset ht).2).differentiableAt.differentiableWithinAt) (fun t ht => by
        have ht := interior_subset ht
        rw [(dP (-k) t ht.1 ht.2).deriv, mul_assoc, ← mul_add]
        have := (abs_le.1 (en t ht.1 ht.2)).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by rw [neg_mul, mul_add, kc]; linarith only [this]))
  have fin : ∀ s : ℝ, Real.exp (s * t) * ((μ * E t) ^ 2 + V t ^ 2 + c) ≤ Real.exp (s * a) * ((μ * E a) ^ 2 + V a ^ 2 + c) →
      (μ * E t) ^ 2 + V t ^ 2 + c ≤ Real.exp (s * (a - t)) * ((μ * E a) ^ 2 + V a ^ 2 + c) := fun s q => by
    have := mul_le_mul_of_nonneg_left q (Real.exp_pos (-(s * t))).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      show -(s * t) + s * a = s * (a - t) by ring] at this
    exact this
  rcases le_total t a with q | q
  · rw [abs_of_nonpos (sub_nonpos.2 q), neg_sub]
    exact fin k (up ⟨t1, t2⟩ ⟨a1, a2⟩ q)
  · rw [abs_of_nonneg (sub_nonneg.2 q), show k * (t - a) = -k * (a - t) by ring]
    exact fin (-k) (dn ⟨a1, a2⟩ ⟨t1, t2⟩ q)

/-- **The phase at an edge**: `w(0) = 0` and `w' = ρ·√σ` with `ρ` within `e` of `c` give `w(s)` within `(2/3)·e·s^(3/2)` of `(2/3)·c·s^(3/2)`. -/
theorem phase_edge {s c e : ℝ} {w ρ : ℝ → ℝ} (hs : 0 ≤ s) (hc : ContinuousOn w (Set.Icc 0 s)) (h0 : w 0 = 0)
    (hw : ∀ σ, 0 < σ → σ < s → HasDerivAt w (ρ σ * √σ) σ) (hρ : ∀ σ, 0 < σ → σ < s → |ρ σ - c| ≤ e) :
    |w s - 2 / 3 * c * (s * √s)| ≤ 2 / 3 * e * (s * √s) := by
  have dq : ∀ σ : ℝ, 0 < σ → HasDerivAt (fun σ => 2 / 3 * (σ * √σ)) (√σ) σ := fun σ h => by
    refine (((hasDerivAt_id σ).mul (Real.hasDerivAt_sqrt h.ne')).const_mul (2 / 3)).congr_deriv ?_
    have q := Real.sq_sqrt h.le
    have q0 := Real.sqrt_pos.2 h
    simp only [id]
    generalize √σ = r at *
    rw [← q]; field_simp; ring
  have cq : Continuous fun σ : ℝ => 2 / 3 * (σ * √σ) := by fun_prop
  have m : ∀ k : ℝ, (∀ σ, 0 < σ → σ < s → 0 ≤ (ρ σ + k)) → 0 ≤ w s + k * (2 / 3 * (s * √s)) := fun k hk => by
    have := monotoneOn_of_deriv_nonneg (f := fun σ => w σ + k * (2 / 3 * (σ * √σ))) (convex_Icc 0 s)
      (hc.add (cq.const_mul k).continuousOn)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((hw t ht.1 ht.2).add ((dq t ht.1).const_mul k)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have d : HasDerivAt (fun σ => w σ + k * (2 / 3 * (σ * √σ))) (ρ t * √t + k * √t) t := (hw t ht.1 ht.2).add ((dq t ht.1).const_mul k)
        rw [d.deriv, ← add_mul]
        exact mul_nonneg (hk t ht.1 ht.2) (Real.sqrt_nonneg t)) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    simpa [h0] using this
  have m' : 0 ≤ -w s + (c + e) * (2 / 3 * (s * √s)) := by
    have := monotoneOn_of_deriv_nonneg (f := fun σ => -w σ + (c + e) * (2 / 3 * (σ * √σ))) (convex_Icc 0 s)
      (hc.neg.add (cq.const_mul (c + e)).continuousOn)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((hw t ht.1 ht.2).neg.add ((dq t ht.1).const_mul (c + e))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have d : HasDerivAt (fun σ => -w σ + (c + e) * (2 / 3 * (σ * √σ))) (-(ρ t * √t) + (c + e) * √t) t :=
          (hw t ht.1 ht.2).neg.add ((dq t ht.1).const_mul (c + e))
        rw [d.deriv, ← neg_mul, ← add_mul]
        have := (abs_le.1 (hρ t ht.1 ht.2)).2
        exact mul_nonneg (by linarith only [this]) (Real.sqrt_nonneg t)) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
    simpa [h0] using this
  have m1 := m (e - c) fun σ a b => by have := (abs_le.1 (hρ σ a b)).1; linarith only [this]
  rw [abs_le]
  constructor
  · linarith only [m1]
  · linarith only [m']

end Mathri.Special.BesselN
