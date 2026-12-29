/-
The run of Gauss's transformation from `a = 1`, `b² = 1 - m` on (`GRun`), and its end (`GRun.F_end`, `GRun.E_end`):
`F` and `E` of `nπ ± r` from the scaled values after some steps, `μ = 1 - b²/a²` being small. The sine and the cosine it
starts from may be off by a relative `ε`: they are those of an angle `r'`, and `F(r') - F(r)`, `E(r') - E(r)` are below
`2.05·ε` relatively, whatever `m < 1` (`incF_near`, `incE_near`).
-/
module

public import Mathri.Special.Real.EllGaussSt
public import Mathri.Special.Real.EllGaussEnd
public import Mathri.Special.Real.EllRed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set

variable {m b₀ s a b U V C r r' W T : ℝ} {i : ℕ}

theorem gD_one (hb : b₀ ^ 2 = 1 - m) (θ : ℝ) : gD 1 b₀ θ = 1 - m * sin θ ^ 2 := by
  unfold gD; rw [hb, cos_sq']; ring

theorem incF_gau (hb : b₀ ^ 2 = 1 - m) (φ : ℝ) : incF m φ = gauG 1 b₀ φ := by unfold incF gauG; simp only [gD_one hb]

theorem incE_gau (hb : b₀ ^ 2 = 1 - m) (φ : ℝ) : incE m φ = gauJ 1 b₀ φ := by unfold incE gauJ; simp only [gD_one hb]

/-- `π/2` stays. -/
theorem gauA_half (hb : 0 < b) (hab : b ≤ a) : gauA a b (π / 2) = π / 2 := by
  have ha := hb.trans_le hab
  unfold gauA gauS gD
  rw [sin_pi_div_two, cos_pi_div_two]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_pow, mul_one, zero_add]
  rw [Real.sqrt_sq hb.le, div_self (by positivity), arcsin_one]

/-- **The state after `i` steps**, started at the angle `r'` with `a = 1` and `b = b₀`: `F` is unchanged, and
`E = 2^i·J + (W - 2^i·(a² + b²)/2)·F + T`. The same holds of the complete integrals without `T`. -/
structure GRun (b₀ r' : ℝ) (i : ℕ) (s a b U V C W T : ℝ) : Prop extends GSt s a b U V C where
  G : gauG 1 b₀ r' = gauG a b (gAng s a U)
  Gc : gauG 1 b₀ (π / 2) = gauG a b (π / 2)
  J : gauJ 1 b₀ r' = 2 ^ i * gauJ a b (gAng s a U) + (W - 2 ^ i * ((a ^ 2 + b ^ 2) / 2)) * gauG 1 b₀ r' + T
  Jc : gauJ 1 b₀ (π / 2) = 2 ^ i * gauJ a b (π / 2) + (W - 2 ^ i * ((a ^ 2 + b ^ 2) / 2)) * gauG 1 b₀ (π / 2)

theorem GRun.start (h : GSt s 1 b U V C) : GRun b (gAng s 1 U) 0 s 1 b U V C ((1 + b ^ 2) / 2) 0 :=
  ⟨h, rfl, rfl, by ring, by ring⟩

/-- **A step.** -/
theorem GRun.next (h : GRun b₀ r' i s a b U V C W T) :
    GRun b₀ r' (i + 1) s ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C)
      (W - 2 ^ i * ((a - b) / 2) ^ 2) (T + 2 ^ i * ((a ^ 2 - b ^ 2) * s * C / (U * (U + V)))) := by
  have g := h.toGSt
  have p2 : 0 ≤ π / 2 := by positivity
  have hc := gauG_step g.b0 g.ab p2 le_rfl
  have jc := gauJ_step g.b0 g.ab p2 le_rfl
  rw [gauA_half g.b0 g.ab] at hc jc
  rw [cos_pi_div_two, mul_zero, zero_mul, add_zero] at jc
  have sq := Real.sq_sqrt (mul_nonneg g.a0.le g.b0.le)
  refine ⟨g.next, h.G.trans g.G_next, h.Gc.trans hc, ?_, ?_⟩
  · have j := g.J_next
    rw [← h.G] at j
    have k := h.J
    rw [j] at k
    rw [sq]
    linear_combination k
  · have k := h.Jc
    rw [jc, ← hc, ← h.Gc] at k
    rw [sq]
    linear_combination k

/-- **The end of `F`**: `n` turns and the angle `σ·r'`, `|σ| = 1`. -/
theorem GRun.F_end (h : GRun b₀ r' i s a b U V C W T) {μ : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2)
    {n : ℝ} (n0 : 0 ≤ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    |a * (2 * n * gauG 1 b₀ (π / 2) + σ * gauG 1 b₀ r') -
        ((n * π + σ * gAng s a U) * ellP μ - σ * (a * s / U * (C / U) * μ * ellX μ ((a * s / U) ^ 2)))| ≤
      27 / 100 * μ ^ 6 * (n * π + gAng s a U) := by
  have g := h.toGSt
  have e1 := gauG_end g.a0 m0 m1 hμ g.ang_nonneg
  have e2 := gauG_end g.a0 m0 m1 hμ (show 0 ≤ π / 2 by positivity)
  rw [← h.G, g.sin, g.cos] at e1
  rw [← h.Gc, cos_pi_div_two, mul_zero, zero_mul, zero_mul, sub_zero] at e2
  have k := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * n by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2 * n by positivity), ← abs_mul, abs_of_nonneg (show 0 ≤ 2 * n by positivity)] at k
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 k
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2]

/-! ## A sine and a cosine that are off -/

/-- The angle of a sine and a cosine off by `ε`. -/
theorem ang_near {S C' ε : ℝ} (r0 : 0 < r) (r1 : r ≤ π / 2) (c0 : 0 < cos r) (hS : |S - sin r| ≤ ε * sin r) (hC : |C' - cos r| ≤ ε * cos r)
    (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 40) :
    |arcsin (1 * S / √(S ^ 2 + C' ^ 2)) - r| ≤ (2 + 1 / 2 ^ 20) * ε * (sin r * cos r) := by
  have s0 := sin_pos_of_pos_of_lt_pi r0 (by linarith only [r1, pi_pos])
  have e2 : ε ≤ 1 / 8 := e1.trans (by norm_num)
  have es : ε * sin r ≤ 1 / 2 ^ 40 * sin r := mul_le_mul_of_nonneg_right e1 s0.le
  have ec : ε * cos r ≤ 1 / 2 ^ 40 * cos r := mul_le_mul_of_nonneg_right e1 c0.le
  have hS' := abs_le.1 hS
  have hC' := abs_le.1 hC
  have S0 : 0 < S := by linarith only [hS'.1, es, s0]
  have C0 : 0 < C' := by linarith only [hC'.1, ec, c0]
  have N0 : 0 < S ^ 2 + C' ^ 2 := by positivity
  have R0 := Real.sqrt_pos.2 N0
  have RR := Real.sq_sqrt N0.le
  -- the norm is near 1
  have Rl : 1 - 1 / 2 ^ 38 ≤ √(S ^ 2 + C' ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 - 1 / 2 ^ 40) * sin r ≤ S := by linarith only [hS'.1, es]
    have h2 : (1 - 1 / 2 ^ 40) * cos r ≤ C' := by linarith only [hC'.1, ec]
    have h3 := pow_le_pow_left₀ (mul_nonneg (by norm_num) s0.le) h1 2
    have h4 := pow_le_pow_left₀ (mul_nonneg (by norm_num) c0.le) h2 2
    have h5 : ((1 - 1 / 2 ^ 40) * sin r) ^ 2 + ((1 - 1 / 2 ^ 40) * cos r) ^ 2 = (1 - 1 / 2 ^ 40) ^ 2 := by
      linear_combination (1 - 1 / 2 ^ 40) ^ 2 * sin_sq_add_cos_sq r
    refine le_trans ?_ (h5 ▸ add_le_add h3 h4)
    norm_num
  set R := √(S ^ 2 + C' ^ 2)
  have q0 : 0 ≤ 1 * S / R := by positivity
  have q1 : 1 * S / R ≤ 1 := by
    rw [one_mul, div_le_one R0]; exact le_of_sq_le_sq (by rw [RR]; linarith only [sq_nonneg C']) R0.le
  set t := arcsin (1 * S / R) with ht
  have st : sin t = S / R := by rw [ht, sin_arcsin (by linarith only [q0]) q1, one_mul]
  have ct : cos t = C' / R := by
    rw [ht, cos_arcsin, show 1 - (1 * S / R) ^ 2 = (C' / R) ^ 2 by field_simp; linear_combination RR]
    exact Real.sqrt_sq (by positivity)
  have t0 : 0 ≤ t := arcsin_nonneg.2 q0
  have t1 : t ≤ π / 2 := arcsin_le_pi_div_two _
  have sd : |sin (t - r)| ≤ (2 + 1 / 2 ^ 30) * ε * (sin r * cos r) := by
    have e : sin (t - r) = ((S - sin r) * cos r - (C' - cos r) * sin r) / R := by
      rw [sin_sub, st, ct]; field_simp; ring
    have p0 : 0 ≤ ε * (sin r * cos r) := by positivity
    rw [e, abs_div, abs_of_pos R0, div_le_iff₀ R0]
    have h1 : |(S - sin r) * cos r - (C' - cos r) * sin r| ≤ 2 * (ε * (sin r * cos r)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos c0, abs_of_pos s0]
      have i1 := mul_le_mul_of_nonneg_right hS c0.le
      have i2 := mul_le_mul_of_nonneg_right hC s0.le
      linarith only [i1, i2]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left Rl (show 0 ≤ (2 + 1 / 2 ^ 30) * ε * (sin r * cos r) by positivity)
    refine le_trans ?_ h2
    linarith only [p0]
  have sc : sin r * cos r ≤ 1 / 2 := by
    have := sin_le_one (2 * r); rw [sin_two_mul] at this; linarith only [this]
  have small : (2 + 1 / 2 ^ 30) * ε * (sin r * cos r) ≤ 1 / 2 ^ 39 := by
    have := mul_le_mul e1 sc (by positivity) (by positivity)
    linarith only [this]
  -- `|x| ≤ (1 + 2^-25)·|sin x|` for the small difference
  set x := t - r with hx
  have x1 : |x| ≤ π / 2 := by rw [abs_le]; constructor <;> linarith only [t0, t1, r0, r1, hx]
  have j := mul_abs_le_abs_sin x1
  have x2 : |x| ≤ 1 / 2 ^ 38 := by
    have h1 : 1 / 2 * |x| ≤ 2 / π * |x| := mul_le_mul_of_nonneg_right (by
      rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith only [pi_le_four]) (abs_nonneg _)
    linarith only [j, h1, sd, small]
  have hc : |x| * (1 - 1 / 2 ^ 30) ≤ |sin x| := by
    have h3 := sin_gt_sub_cube (x := |x|)
    rcases (abs_nonneg x).eq_or_lt with z | z
    · rw [← z, zero_mul]; exact abs_nonneg _
    · have h4 := h3 z
      have h5 : |sin x| = sin |x| := by
        rcases abs_cases x with ⟨e, h⟩ | ⟨e, h⟩
        · rw [e, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith only [(abs_le.1 x1).2, pi_pos]))]
        · rw [e, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h.le (by linarith only [(abs_le.1 x1).1, pi_pos]))]
      have h6 : |x| ^ 3 ≤ 1 / 2 ^ 76 * |x| := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ z.le x2 2).trans (by norm_num)) z.le
      rw [h5]; linarith only [h4, h6, z]
  have p0 : 0 ≤ ε * (sin r * cos r) := by positivity
  linarith only [hc, sd, p0, abs_nonneg x]

/-- Between `r` and a near `r'` the cosine stays. -/
theorem cos_near {δ : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ π / 2) (hd : δ ≤ 1 / 2 ^ 38) (h : |r' - r| ≤ δ * (sin r * cos r)) (d0 : 0 ≤ δ) {θ : ℝ}
    (hθ : |θ - r| ≤ |r' - r|) : (1 - 1 / 2 ^ 30) * cos r ≤ cos θ := by
  have s0 := sin_nonneg_of_nonneg_of_le_pi r0 (by linarith only [r1, pi_pos])
  have c0 := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [r0, pi_pos]) r1
  have b : |θ - r| ≤ δ * (sin r * cos r) := hθ.trans h
  have b1 : |θ - r| ≤ δ * cos r := b.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left c0 (sin_le_one r)) d0)
  have b2 : |θ - r| ≤ 1 / 2 ^ 38 := b1.trans (by
    have := mul_le_mul hd (cos_le_one r) c0 (by positivity)
    linarith only [this])
  have e : cos θ = cos r * cos (θ - r) - sin r * sin (θ - r) := by rw [← cos_add]; congr 1; ring
  have h1 := one_sub_sq_div_two_le_cos (x := θ - r)
  have h2 : (θ - r) ^ 2 ≤ 1 / 2 ^ 76 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) b2 2).trans (by norm_num)
  have h3 : sin r * sin (θ - r) ≤ δ * cos r := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg s0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sin_le_one r)).trans (abs_sin_le_abs.trans b1)
  have h4 := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 77 ≤ cos (θ - r) by linarith only [h1, h2]) c0
  have h5 := mul_le_mul_of_nonneg_right hd c0
  rw [e]; linarith only [h3, h4, h5, c0]

/-- `F` at a near angle, `m = 1` included. -/
theorem incF_near_one (h : Ang m r) (an : Ang m r') (c0 : 0 < cos r) {δ : ℝ} (d0 : 0 ≤ δ) (hd : δ ≤ 1 / 2 ^ 38)
    (hr : |r' - r| ≤ δ * (sin r * cos r)) : |incF m r' - incF m r| ≤ (1 + 1 / 2 ^ 20) * δ * sin r := by
  have s0 := sin_nonneg_of_nonneg_of_le_pi h.p0 (by linarith only [h.p1, pi_pos])
  unfold incF
  rw [integral_interval_sub_left (incF_integrable an) (incF_integrable h)]
  have b := norm_integral_le_of_norm_le_const (a := r) (b := r') (f := fun θ => (√(1 - m * sin θ ^ 2))⁻¹) (C := ((1 - 1 / 2 ^ 30) * cos r)⁻¹) (by
    intro θ hθ
    have w : |θ - r| ≤ |r' - r| := by
      rw [uIoc, mem_Ioc] at hθ
      rcases le_total r r' with q | q
      · rw [min_eq_left q, max_eq_right q] at hθ
        rw [abs_of_nonneg (by linarith only [hθ.1]), abs_of_nonneg (by linarith only [q])]; linarith only [hθ.2]
      · rw [min_eq_right q, max_eq_left q] at hθ
        rw [abs_of_nonpos (by linarith only [hθ.2]), abs_of_nonpos (by linarith only [q])]; linarith only [hθ.1]
    have c := cos_near h.p0 h.p1 hd hr d0 w
    have cp : 0 < (1 - 1 / 2 ^ 30) * cos r := mul_pos (by norm_num) c0
    rw [Real.norm_of_nonneg (by positivity)]
    refine inv_anti₀ cp (Real.le_sqrt_of_sq_le ?_)
    have q := pow_le_pow_left₀ cp.le c 2
    have := mul_le_mul_of_nonneg_right h.m1 (sq_nonneg (sin θ))
    linarith only [q, this, sin_sq_add_cos_sq θ])
  rw [Real.norm_eq_abs] at b
  refine b.trans ?_
  rw [inv_mul_eq_div, div_le_iff₀ (mul_pos (by norm_num) c0)]
  refine hr.trans ?_
  have : 0 ≤ δ * (sin r * cos r) := mul_nonneg d0 (mul_nonneg s0 c0.le)
  linarith only [this]

/-- **`F` at a near angle.** -/
theorem incF_near (h : Ang m r) (r1' : 0 ≤ r' ∧ r' ≤ π / 2) (m1 : m < 1) (c0 : 0 < cos r) {δ : ℝ} (d0 : 0 ≤ δ) (hd : δ ≤ 1 / 2 ^ 38)
    (hr : |r' - r| ≤ δ * (sin r * cos r)) : |incF m r' - incF m r| ≤ (1 + 1 / 2 ^ 20) * δ * sin r :=
  incF_near_one h ⟨h.m0, h.m1, r1'.1, r1'.2, by
    have := mul_le_mul_of_nonneg_left (sin_sq_le_one r') h.m0; linarith only [this, m1]⟩ c0 d0 hd hr

/-- **`E` at a near angle.** -/
theorem incE_near (m0 : 0 ≤ m) (s0 : 0 ≤ sin r) {δ : ℝ} (d0 : 0 ≤ δ)
    (hr : |r' - r| ≤ δ * (sin r * cos r)) : |incE m r' - incE m r| ≤ δ * sin r := by
  have c : Continuous fun θ => √(1 - m * sin θ ^ 2) := by fun_prop
  unfold incE
  rw [integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have b := norm_integral_le_of_norm_le_const (a := r) (b := r') (f := fun θ => √(1 - m * sin θ ^ 2)) (C := 1) (by
    intro θ _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (by have := mul_nonneg m0 (sq_nonneg (sin θ)); linarith only [this]))
  rw [Real.norm_eq_abs, one_mul] at b
  refine b.trans (hr.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right s0 (cos_le_one r)) d0))

/-- **The end of `E`.** -/
theorem GRun.E_end (h : GRun b₀ r' i s a b U V C W T) {μ : ℝ} (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hμ : a ^ 2 - b ^ 2 = μ * a ^ 2)
    {n : ℝ} (n0 : 0 ≤ n) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    |2 * n * gauJ a b (π / 2) + σ * gauJ a b (gAng s a U) -
        a * ((n * π + σ * gAng s a U) * ellQ μ - σ * (a * s / U * (C / U) * μ * ellY μ ((a * s / U) ^ 2)))| ≤
      a * (13 / 25 * μ ^ 6 * (n * π + gAng s a U)) := by
  have g := h.toGSt
  have e1 := gauJ_end g.a0 m0 m1 hμ g.ang_nonneg
  have e2 := gauJ_end g.a0 m0 m1 hμ (show 0 ≤ π / 2 by positivity)
  rw [g.sin, g.cos] at e1
  rw [cos_pi_div_two, mul_zero, zero_mul, zero_mul, sub_zero] at e2
  have k := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * n by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2 * n by positivity), ← abs_mul, abs_of_nonneg (show 0 ≤ 2 * n by positivity)] at k
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 k
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2]

end Mathri.Real
