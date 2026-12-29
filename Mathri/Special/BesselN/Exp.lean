/-
Below the transition, `0 < x < n`: `r = √(n² - x²)`, `u = 1/r`, `g = n²·u³`, `ω = 1 - x²/n²` (`u = ω·g`), `η = n·ln((n + r)/x) - r` and the
amplitude `a = √u·e^(σ·η)` (`aE`), with their derivatives. For a function `W` of `ω` and `g`, with `W₁ = E W`, `W₂ = E W₁`,
`E = -2ω·∂_ω + 3g·∂_g`, `a·W` satisfies the equation of the order `n` up to `a·(1-ω)/ω²·R` (`form_has`).
-/
module

public import Mathri.Special.BesselN.Rec
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

noncomputable def rE (n x : ℝ) : ℝ := √(n ^ 2 - x ^ 2)
noncomputable def wE (n x : ℝ) : ℝ := 1 - x ^ 2 / n ^ 2
noncomputable def gE (n x : ℝ) : ℝ := n ^ 2 / rE n x ^ 3
noncomputable def etaE (n x : ℝ) : ℝ := n * (Real.log (n + rE n x) - Real.log x) - rE n x
noncomputable def aE (σ n x : ℝ) : ℝ := √(1 / rE n x) * Real.exp (σ * etaE n x)

section
variable {n x : ℝ}

private theorem sq_lt (hx : 0 < x) (h : x < n) : 0 < n ^ 2 - x ^ 2 := by
  have := mul_pos (sub_pos.2 h) (add_pos (hx.trans h) hx)
  linarith only [this]

theorem rE_pos (hx : 0 < x) (h : x < n) : 0 < rE n x := Real.sqrt_pos.2 (sq_lt hx h)

theorem rE_sq (hx : 0 < x) (h : x < n) : rE n x ^ 2 = n ^ 2 - x ^ 2 := Real.sq_sqrt (sq_lt hx h).le

theorem gE_pos (hx : 0 < x) (h : x < n) : 0 < gE n x := by
  have := rE_pos hx h; have : 0 < n := hx.trans h
  rw [gE]; positivity

theorem wE_eq (hx : 0 < x) (h : x < n) : wE n x = rE n x ^ 2 / n ^ 2 := by
  have : 0 < n := hx.trans h
  rw [wE, rE_sq hx h]; field_simp

theorem wE_pos (hx : 0 < x) (h : x < n) : 0 < wE n x := by
  have := rE_pos hx h; have : 0 < n := hx.trans h
  rw [wE_eq hx h]; positivity

theorem wE_lt (hx : 0 < x) (h : x < n) : wE n x < 1 := by
  have : 0 < n := hx.trans h
  have : 0 < x ^ 2 / n ^ 2 := by positivity
  rw [wE]; linarith only [this]

/-- `ω·g·r = 1`. -/
theorem wgr (hx : 0 < x) (h : x < n) : wE n x * gE n x * rE n x = 1 := by
  have := rE_pos hx h; have : 0 < n := hx.trans h
  rw [wE_eq hx h, gE]; field_simp

theorem x_wE (hx : 0 < x) (h : x < n) : x ^ 2 * wE n x = (1 - wE n x) * rE n x ^ 2 := by
  have : 0 < n := hx.trans h
  rw [rE_sq hx h, wE]; field_simp; ring

/-- `(1 - ω)/ω = x²/r²`. -/
noncomputable def kE (n x : ℝ) : ℝ := (1 - wE n x) / wE n x

theorem kE_pos (hx : 0 < x) (h : x < n) : 0 < kE n x := div_pos (sub_pos.2 (wE_lt hx h)) (wE_pos hx h)

theorem kE_eq (hx : 0 < x) (h : x < n) : kE n x = x ^ 2 / rE n x ^ 2 := by
  have := (wE_pos hx h).ne'; have := (rE_pos hx h).ne'
  rw [kE, div_eq_div_iff ‹_› (by positivity)]; exact (x_wE hx h).symm

theorem rE_has (hx : 0 < x) (h : x < n) : HasDerivAt (rE n) (-(rE n x * kE n x) / x) x := by
  have r0 := rE_pos hx h
  refine (((hasDerivAt_pow 2 x).const_sub (n ^ 2)).sqrt (sq_lt hx h).ne').congr_deriv ?_
  rw [show √(n ^ 2 - x ^ 2) = rE n x from rfl, kE_eq hx h]; push_cast; field_simp

theorem wE_has (hx : 0 < x) (h : x < n) : HasDerivAt (wE n) (kE n x * (-2 * wE n x) / x) x := by
  have := (wE_pos hx h).ne'; have : 0 < n := hx.trans h
  refine (((hasDerivAt_pow 2 x).div_const (n ^ 2)).const_sub 1).congr_deriv ?_
  rw [show kE n x * (-2 * wE n x) = -2 * (1 - wE n x) by rw [kE]; field_simp, wE]
  push_cast; field_simp; ring

theorem gE_has (hx : 0 < x) (h : x < n) : HasDerivAt (gE n) (kE n x * (3 * gE n x) / x) x := by
  have r0 := rE_pos hx h
  refine ((hasDerivAt_const x (n ^ 2)).div ((rE_has hx h).fun_pow 3) (by positivity)).congr_deriv ?_
  rw [gE]; push_cast; field_simp; ring

theorem etaE_has (hx : 0 < x) (h : x < n) : HasDerivAt (etaE n) (-rE n x / x) x := by
  have r0 := rE_pos hx h; have n0 : 0 < n := hx.trans h
  have s := rE_sq hx h
  refine ((((((rE_has hx h).const_add n).log (by positivity)).sub (Real.hasDerivAt_log hx.ne')).const_mul n).sub (rE_has hx h)).congr_deriv ?_
  rw [kE_eq hx h]
  field_simp
  linear_combination rE n x * s

theorem aE_pos (σ : ℝ) (hx : 0 < x) (h : x < n) : 0 < aE σ n x := by
  have := rE_pos hx h
  rw [aE]; positivity

theorem aE_has (σ : ℝ) (hx : 0 < x) (h : x < n) : HasDerivAt (aE σ n) (aE σ n x * (kE n x / 2 - σ * rE n x) / x) x := by
  have r0 := rE_pos hx h
  refine ((((hasDerivAt_const x (1 : ℝ)).div (rE_has hx h) r0.ne').sqrt (one_div_pos.2 r0).ne').mul ((etaE_has hx h).const_mul σ).exp).congr_deriv ?_
  have s : 0 < √(1 / rE n x) := by positivity
  have e : 1 / rE n x = √(1 / rE n x) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have e' : rE n x * √(1 / rE n x) ^ 2 = 1 := by rw [← e]; field_simp
  rw [aE]
  generalize √(1 / rE n x) = S at *
  field_simp
  linear_combination (-kE n x) * e'

theorem kE_has (hx : 0 < x) (h : x < n) : HasDerivAt (kE n) (2 * kE n x / wE n x / x) x := by
  have w0 := wE_pos hx h
  refine (((wE_has hx h).const_sub 1).div (wE_has hx h) w0.ne').congr_deriv ?_
  rw [kE]; field_simp; ring

/-- The residual of `a·W`. -/
noncomputable def resE (σ w g W W₁ W₂ : ℝ) : ℝ := (1 - w) * W₂ + (3 - w - 2 * σ / g) * W₁ + (5 - w) / 4 * W

/-- `x·(a·W)'`. -/
noncomputable def fD (σ n x W W₁ : ℝ) : ℝ := aE σ n x * ((kE n x / 2 - σ * rE n x) * W + kE n x * W₁)

theorem form_has (σ : ℝ) (hσ : σ ^ 2 = 1) {W W₁ W₂ : ℝ → ℝ} (hx : 0 < x) (h : x < n) (h1 : HasDerivAt W (kE n x * W₁ x / x) x)
    (h2 : HasDerivAt W₁ (kE n x * W₂ x / x) x) :
    HasDerivAt (fun x => aE σ n x * W x) (fD σ n x (W x) (W₁ x) / x) x ∧
      HasDerivAt (fun x => fD σ n x (W x) (W₁ x)) ((rE n x ^ 2 * (aE σ n x * W x) +
        aE σ n x * (kE n x / wE n x) * resE σ (wE n x) (gE n x) (W x) (W₁ x) (W₂ x)) / x) x := by
  have r0 := rE_pos hx h
  have w0 := wE_pos hx h
  have g0 := gE_pos hx h
  have a := aE_has σ hx h
  constructor
  · refine (a.mul h1).congr_deriv ?_
    rw [fD]; ring
  · have k := kE_has hx h
    refine (a.mul ((((k.div_const 2).sub ((rE_has hx h).const_mul σ)).mul h1).add (k.mul h2))).congr_deriv ?_
    have e : 1 / gE n x = wE n x * rE n x := by
      rw [div_eq_iff g0.ne']; linear_combination -(wgr hx h)
    have kw : kE n x * wE n x = 1 - wE n x := by rw [kE]; field_simp
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [resE, show 2 * σ / gE n x = 2 * σ * (1 / gE n x) by ring, e]
    generalize aE σ n x = A at *
    generalize kE n x = K at *
    generalize rE n x = r at *
    generalize wE n x = w at *
    have w' : w ≠ 0 := w0.ne'
    field_simp
    linear_combination A * K * (16 * W₂ x + 16 * W₁ x + 4 * W x) * kw + 16 * A * r ^ 2 * w * W x * hσ

/-! ## A quotient whose derivative is small -/

/-- `|f'| ≤ B'` on `[l, h]`. -/
theorem abs_sub_le_of {l r : ℝ} {f f' B B' : ℝ → ℝ} (hf : ∀ t, l ≤ t → t ≤ r → HasDerivAt f (f' t) t)
    (hB : ∀ t, l ≤ t → t ≤ r → HasDerivAt B (B' t) t) (hb : ∀ t, l ≤ t → t ≤ r → |f' t| ≤ B' t) {t : ℝ} (h1 : l ≤ t) (h2 : t ≤ r) :
    |f t - f r| ≤ B r - B t := by
  have m : ∀ g g' : ℝ → ℝ, (∀ t, l ≤ t → t ≤ r → HasDerivAt g (g' t) t) → (∀ t, l ≤ t → t ≤ r → 0 ≤ g' t) → g t ≤ g r := fun g g' hg h0 =>
    monotoneOn_of_deriv_nonneg (convex_Icc l r) (fun s hs => (hg s hs.1 hs.2).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs).1 (interior_subset hs).2).differentiableAt.differentiableWithinAt)
      (fun s hs => by have hs := interior_subset hs; rw [(hg s hs.1 hs.2).deriv]; exact h0 s hs.1 hs.2) ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩ h2
  have a := m (fun s => B s - f s) _ (fun s a b => (hB s a b).sub (hf s a b)) (fun s a b => by linarith only [(abs_le.1 (hb s a b)).2])
  have b := m (fun s => B s + f s) _ (fun s a b => (hB s a b).add (hf s a b)) (fun s a b => by linarith only [(abs_le.1 (hb s a b)).1])
  rw [abs_le]; constructor <;> linarith only [a, b]

/-- `|f'| ≤ P' + M·Q'` on `[l, r]` for every bound `M` of `|f|`, `P` and `Q` increasing. -/
theorem quot_var {l r : ℝ} (hlr : l ≤ r) {f f' P P' Q Q' : ℝ → ℝ} (hf : ∀ t, l ≤ t → t ≤ r → HasDerivAt f (f' t) t)
    (hP : ∀ t, l ≤ t → t ≤ r → HasDerivAt P (P' t) t) (hQ : ∀ t, l ≤ t → t ≤ r → HasDerivAt Q (Q' t) t)
    (hP0 : ∀ t, l ≤ t → t ≤ r → 0 ≤ P' t) (hQ0 : ∀ t, l ≤ t → t ≤ r → 0 ≤ Q' t) (hb : ∀ M, (∀ s, l ≤ s → s ≤ r → |f s| ≤ M) → ∀ t, l ≤ t → t ≤ r → |f' t| ≤ P' t + M * Q' t)
    {p q e : ℝ} (hp : P r - P l ≤ p) (hq : Q r - Q l ≤ q) (q1 : q < 1) {c : ℝ} (he : |f r - c| ≤ e) :
    |f l - c| ≤ e + p + (|c| + e + p) / (1 - q) * q ∧ ∀ t, l ≤ t → t ≤ r → |f t| ≤ (|c| + e + p) / (1 - q) := by
  obtain ⟨m, hm, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨l, le_rfl, hlr⟩
    (f := fun t => |f t|) (fun t ht => (hf t ht.1 ht.2).continuousAt.abs.continuousWithinAt)
  have hM : ∀ t, l ≤ t → t ≤ r → |f t| ≤ |f m| := fun t a b => hM ⟨a, b⟩
  have k := fun t (a : l ≤ t) (b : t ≤ r) => abs_sub_le_of (B := fun t => P t + |f m| * Q t) hf
    (fun s a b => (hP s a b).add ((hQ s a b).const_mul |f m|))
    (hb _ hM) a b
  have up : ∀ B B' : ℝ → ℝ, (∀ t, l ≤ t → t ≤ r → HasDerivAt B (B' t) t) → (∀ t, l ≤ t → t ≤ r → 0 ≤ B' t) → B l ≤ B m := fun B B' hB h0 => by
    have := (abs_nonneg _).trans (abs_sub_le_of (l := l) (r := m) (fun s a b => hB s a (b.trans hm.2)) (fun s a b => hB s a (b.trans hm.2))
      (fun s a b => (abs_of_nonneg (h0 s a (b.trans hm.2))).le) le_rfl hm.1)
    linarith only [this]
  have pm := up P P' hP hP0
  have qm := up Q Q' hQ hQ0
  have M0 := abs_nonneg (f m)
  have a := k m hm.1 hm.2
  have b := k l le_rfl hlr
  have c1 := abs_le.1 he
  have c2 := abs_sub_abs_le_abs_sub (f m) (f r)
  have c3 := abs_sub_abs_le_abs_sub (f r) c
  have q2 := mul_le_mul_of_nonneg_left (show Q r - Q m ≤ q by linarith only [qm, hq]) M0
  have q3 := mul_le_mul_of_nonneg_left hq M0
  have M1 : |f m| ≤ (|c| + e + p) / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.2 q1)]
    linarith only [a, c2, c3, he, q2, pm, hp]
  have q0 : 0 ≤ q := by linarith only [up Q Q' hQ hQ0, hq, (abs_nonneg _).trans (abs_sub_le_of hQ hQ (fun s a b => (abs_of_nonneg (hQ0 s a b)).le) hm.1 hm.2)]
  have := mul_le_mul_of_nonneg_right M1 q0
  exact ⟨by linarith only [abs_sub_le (f l) (f r) c, b, he, hp, q3, this], fun t a b => (hM t a b).trans M1⟩

/-! ## The quotient of a solution by the form -/

/-- A solution `y` of the order `n`, `d = x·y'`, and a form `a·W` with the residual at most `K`, where `I` holds up to `e < n`. -/
structure Along (σ n e K : ℝ) (y d W W₁ W₂ : ℝ → ℝ) (I : ℝ → Prop) : Prop where
  l0 : ∀ x, I x → 0 < x
  en : e < n
  sq : σ ^ 2 = 1
  hy : ∀ x, I x → x ≤ e → HasDerivAt y (d x / x) x
  hd : ∀ x, I x → x ≤ e → HasDerivAt d (rE n x ^ 2 * y x / x) x
  h1 : ∀ x, I x → x ≤ e → HasDerivAt W (kE n x * W₁ x / x) x
  h2 : ∀ x, I x → x ≤ e → HasDerivAt W₁ (kE n x * W₂ x / x) x
  hW : ∀ x, I x → x ≤ e → 0 < W x
  hR : ∀ x, I x → x ≤ e → |resE σ (wE n x) (gE n x) (W x) (W₁ x) (W₂ x)| ≤ K

/-- `a·W·d - y·x·(a·W)'`. -/
noncomputable def zE (σ n : ℝ) (y d W W₁ : ℝ → ℝ) (x : ℝ) : ℝ := aE σ n x * W x * d x - y x * fD σ n x (W x) (W₁ x)

variable {σ e K : ℝ} {y d W W₁ W₂ : ℝ → ℝ} {I : ℝ → Prop}

theorem Along.z_has (h : Along σ n e K y d W W₁ W₂ I) (h1 : I x) (h2 : x ≤ e) :
    HasDerivAt (zE σ n y d W W₁) (-(y x * (aE σ n x * (kE n x / wE n x) * resE σ (wE n x) (gE n x) (W x) (W₁ x) (W₂ x))) / x) x := by
  have F := form_has σ h.sq (h.l0 x h1) (h2.trans_lt h.en) (h.h1 x h1 h2) (h.h2 x h1 h2)
  exact ((F.1.mul (h.hd x h1 h2)).sub ((h.hy x h1 h2).mul F.2)).congr_deriv (by ring)

theorem Along.q_has (h : Along σ n e K y d W W₁ W₂ I) (h1 : I x) (h2 : x ≤ e) :
    HasDerivAt (fun x => y x / (aE σ n x * W x)) (zE σ n y d W W₁ x / (aE σ n x * W x) ^ 2 / x) x := by
  have F := form_has σ h.sq (h.l0 x h1) (h2.trans_lt h.en) (h.h1 x h1 h2) (h.h2 x h1 h2)
  have a0 := (aE_pos σ (h.l0 x h1) (h2.trans_lt h.en)).ne'
  have w0 := (h.hW x h1 h2).ne'
  have x0 := (h.l0 x h1).ne'
  refine ((h.hy x h1 h2).div F.1 (mul_ne_zero a0 w0)).congr_deriv ?_
  rw [zE]; field_simp

theorem Along.z_le (h : Along σ n e K y d W W₁ W₂ I) (h1 : I x) (h2 : x ≤ e) {M : ℝ} (hM : |y x| ≤ M) :
    |-(y x * (aE σ n x * (kE n x / wE n x) * resE σ (wE n x) (gE n x) (W x) (W₁ x) (W₂ x))) / x| ≤
      M * (aE σ n x * (kE n x / wE n x) * K) / x := by
  have x0 := h.l0 x h1
  have xn := h2.trans_lt h.en
  have a0 := aE_pos σ x0 xn
  have k0 := div_pos (kE_pos x0 xn) (wE_pos x0 xn)
  have c0 := mul_pos a0 k0
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos c0, abs_of_pos x0]
  refine div_le_div_of_nonneg_right ?_ x0.le
  exact mul_le_mul hM (mul_le_mul_of_nonneg_left (h.hR x h1 h2) c0.le) (by positivity) ((abs_nonneg _).trans hM)

end
end Mathri.Special.BesselN
