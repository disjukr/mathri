/-
The left end `S = -s²`, `s = 34/27`, of the transition region (`Mathri.Special.BesselJV.Trans`), where the exponential form starts: there `r = s/q`,
`g = 1/s³`, `ω = s²·q` and `η = etA q` (`edgeA`), which is near a polynomial `τ` for which `(1 - s²q)·(3τ + 2qτ')` is near `s³` (`etA_near`);
`e^(σ·τ)` is near a polynomial `X` with `X' ≈ σ·τ'·X` (`exA_near`). `edge_val`: the quotient by the form and `Z` there.
-/
module

public import Mathri.Special.BesselN.ExpFin
public import Mathri.Special.BesselJV.Trans
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding edge_val

/-- `34/27`. -/
noncomputable def sA : ℝ := 34 / 27

/-- `a·ln((a + r)/x) - r` at `S = -s²`. -/
noncomputable def etA (q : ℝ) : ℝ := ((Real.log (1 + sA * √q) - Real.log (1 - sA * √q)) / 2 - sA * √q) / √q ^ 3

theorem s_lt {t : ℝ} (h : t ^ 2 ≤ 10 / 33) : sA * t ≤ 7 / 10 := by
  have : t ≤ 111 / 200 := by by_contra c; have := pow_lt_pow_left₀ (not_le.1 c) (by norm_num) (by norm_num : 2 ≠ 0); linarith only [this, h]
  rw [sA]; linarith only [this]

theorem edgeA {n : ℝ} (n0 : 0 < n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 10 / 33) (h3 : q ^ 3 * n ^ 2 = 1) :
    (0 < xT n q (-sA ^ 2) ∧ xT n q (-sA ^ 2) < n) ∧ rE n (xT n q (-sA ^ 2)) = sA / q ∧ gE n (xT n q (-sA ^ 2)) = 1 / sA ^ 3 ∧
      wE n (xT n q (-sA ^ 2)) = sA ^ 2 * q ∧ etaE n (xT n q (-sA ^ 2)) = etA q := by
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have s0 : 0 < sA := by rw [sA]; norm_num
  have st := s_lt (t2.trans_le hq1)
  have st0 := mul_pos s0 t0
  have z : 1 + q * -sA ^ 2 = (1 + sA * √q) * (1 - sA * √q) := by linear_combination -sA ^ 2 * t2.symm
  have z0 : 0 < 1 + q * -sA ^ 2 := by rw [z]; exact mul_pos (by linarith only [st0]) (by linarith only [st])
  have x0 := xT_pos n0 z0
  have xs := xT_sq (a := n) z0
  have nt : n * √q ^ 3 = 1 := by
    refine (sq_eq_sq₀ (by positivity) zero_le_one).1 ?_
    have : (√q ^ 3) ^ 2 = q ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, t2]
    rw [mul_pow, this]; linarith only [h3]
  have r : rE n (xT n q (-sA ^ 2)) = sA / q := by
    have : n ^ 2 - xT n q (-sA ^ 2) ^ 2 = (sA / q) ^ 2 := by
      rw [xs]; field_simp; linear_combination sA ^ 2 * h3
    rw [rE, this, Real.sqrt_sq (by positivity)]
  refine ⟨⟨x0, ?_⟩, r, ?_, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 n0.le ?_
    rw [xs]
    have : 0 < n ^ 2 * (q * sA ^ 2) := by positivity
    linarith only [this]
  · rw [gE, r]; field_simp; linear_combination h3
  · rw [wE, xs]; field_simp; ring
  · have rn : sA / q = n * (sA * √q) := by
      rw [div_eq_iff hq.ne']
      calc sA = sA * (n * √q ^ 3) := by rw [nt, mul_one]
        _ = n * (sA * √q) * √q ^ 2 := by ring
        _ = _ := by rw [t2]
    have e3 : n = 1 / √q ^ 3 := by rw [eq_div_iff (by positivity)]; exact nt
    have p1 : 0 < 1 + sA * √q := by linarith only [st0]
    have p2 : 0 < 1 - sA * √q := by linarith only [st]
    have l : Real.log (xT n q (-sA ^ 2)) = Real.log n + (Real.log (1 + sA * √q) + Real.log (1 - sA * √q)) / 2 := by
      rw [xT, z, Real.log_mul n0.ne' (Real.sqrt_pos.2 (mul_pos p1 p2)).ne', Real.log_sqrt (mul_pos p1 p2).le, Real.log_mul p1.ne' p2.ne']
    rw [etaE, r, rn, show n + n * (sA * √q) = n * (1 + sA * √q) by ring, Real.log_mul n0.ne' p1.ne', l, etA, e3]
    ring

theorem etA_near {f f' : ℝ → ℝ} {ε : ℝ} (hf : ∀ q, HasDerivAt f (f' q) q)
    (h : ∀ q, 0 ≤ q → q ≤ 10 / 33 → |(1 - sA ^ 2 * q) * (3 * f q + 2 * q * f' q) - sA ^ 3| ≤ ε) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 10 / 33) :
    |f q - etA q| ≤ ε := by
  have t0 := Real.sqrt_pos.2 hq
  have t2 := Real.sq_sqrt hq.le
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h q hq.le hq1)
  have s0 : 0 < sA := by rw [sA]; norm_num
  have q1 : ∀ t, 0 ≤ t → t ≤ √q → t ^ 2 ≤ 10 / 33 := fun t a b => ((pow_le_pow_left₀ a b 2).trans_eq t2).trans hq1
  have := abs_sub_le_of (l := 0) (r := √q)
    (f := fun t => t ^ 3 * f (t ^ 2) - ((Real.log (1 + sA * t) - Real.log (1 - sA * t)) / 2 - sA * t))
    (f' := fun t => t ^ 2 * ((1 - sA ^ 2 * t ^ 2) * (3 * f (t ^ 2) + 2 * t ^ 2 * f' (t ^ 2)) - sA ^ 3) / (1 - sA ^ 2 * t ^ 2))
    (B := fun t => ε * t ^ 3) (B' := fun t => ε * (3 * t ^ 2)) (fun t a b => by
      have st := s_lt (q1 t a b)
      have st0 := mul_nonneg s0.le a
      have p1 : 1 + sA * t ≠ 0 := by linarith only [st0]
      have p2 : 1 - sA * t ≠ 0 := by linarith only [st]
      have m := (hasDerivAt_id t).const_mul sA
      have b := ((hasDerivAt_pow 3 t).mul ((hf (t ^ 2)).comp t (hasDerivAt_pow 2 t))).sub
        ((((m.const_add 1).log p1).sub ((m.const_sub 1).log p2)).div_const 2 |>.sub m)
      refine b.congr_deriv ?_
      have p3 : 1 - sA ^ 2 * t ^ 2 = (1 + sA * t) * (1 - sA * t) := by ring
      have p4 : 1 - sA ^ 2 * t ^ 2 ≠ 0 := by rw [p3]; exact mul_ne_zero p1 p2
      simp only [id, Function.comp]
      have i1 : 1 / (1 + sA * t) * (1 + sA * t) = 1 := one_div_mul_cancel p1
      have i2 : 1 / (1 - sA * t) * (1 - sA * t) = 1 := one_div_mul_cancel p2
      rw [eq_div_iff p4, show sA * 1 / (1 + sA * t) = sA * (1 / (1 + sA * t)) by ring, show -(sA * 1) / (1 - sA * t) = -sA * (1 / (1 - sA * t)) by ring]
      generalize 1 / (1 + sA * t) = I₁ at *
      generalize 1 / (1 - sA * t) = I₂ at *
      push_cast
      linear_combination -(sA / 2 * (1 - sA * t)) * i1 - sA / 2 * (1 + sA * t) * i2)
    (fun t _ _ => ((hasDerivAt_pow 3 t).const_mul ε).congr_deriv (by push_cast; ring)) (fun t a b => by
      have st := s_lt (q1 t a b)
      have st0 := mul_nonneg s0.le a
      have z : 1 / 3 ≤ 1 - sA ^ 2 * t ^ 2 := by
        have := mul_le_mul st st st0 (by norm_num); linarith only [this]
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith only [z] : 0 < 1 - sA ^ 2 * t ^ 2),
        div_le_iff₀ (by linarith only [z])]
      have a1 := mul_le_mul_of_nonneg_left (h (t ^ 2) (sq_nonneg t) (q1 t a b)) (sq_nonneg t)
      have a2 := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ ε * (3 * t ^ 2))
      linarith only [a1, a2]) (t := 0) le_rfl t0.le
  have z : (0 : ℝ) ^ 3 * f (0 ^ 2) - ((Real.log (1 + sA * 0) - Real.log (1 - sA * 0)) / 2 - sA * 0) = 0 := by simp
  rw [z, zero_sub, abs_neg, t2] at this
  have t3 : 0 < √q ^ 3 := by positivity
  have e : f q - etA q = (√q ^ 3 * f q - ((Real.log (1 + sA * √q) - Real.log (1 - sA * √q)) / 2 - sA * √q)) / √q ^ 3 := by
    rw [etA]; field_simp
  rw [e, abs_div, abs_of_pos t3, div_le_iff₀ t3]
  linarith only [this]

theorem exA_near {τ τ' X X' : ℝ → ℝ} {σ ε ε₀ : ℝ} (hσ : |σ| = 1) (hτ : ∀ b, HasDerivAt τ (τ' b) b) (hX : ∀ b, HasDerivAt X (X' b) b)
    (h : ∀ b, 0 ≤ b → b ≤ 1 → |X' b - σ * τ' b * X b| ≤ ε) (h0 : |X 0 - Real.exp (σ * τ 0)| ≤ ε₀)
    (hd : ∀ b c, 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 → |τ b - τ c| ≤ 1) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) : |X b - Real.exp (σ * τ b)| ≤ 3 * (ε + ε₀) := by
  have ε1 : 0 ≤ ε := (abs_nonneg _).trans (h 0 le_rfl zero_le_one)
  have ε2 : 0 ≤ ε₀ := (abs_nonneg _).trans h0
  have E : ∀ s, 0 ≤ s → s ≤ 1 → Real.exp (σ * τ b) * Real.exp (-(σ * τ s)) ≤ 3 := fun s a c => by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have t := hd b s b0 b1 a c
    calc σ * τ b + -(σ * τ s) = σ * (τ b - τ s) := by ring
      _ ≤ |σ * (τ b - τ s)| := le_abs_self _
      _ ≤ 1 := by rw [abs_mul, hσ, one_mul]; exact t
  have D : ∀ s, HasDerivAt (fun s => Real.exp (σ * τ b) * (X s * Real.exp (-(σ * τ s))))
      (Real.exp (σ * τ b) * Real.exp (-(σ * τ s)) * (X' s - σ * τ' s * X s)) s := fun s =>
    (((hX s).mul (((hτ s).const_mul σ).neg.exp)).const_mul _).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have v := abs_sub_le_of (l := 0) (r := b) (fun s _ _ => (D s).neg.congr_deriv rfl) (B := fun s => 3 * ε * s) (B' := fun _ => 3 * ε)
    (fun s _ _ => ((hasDerivAt_id s).const_mul (3 * ε)).congr_deriv (by ring)) (fun s a c => by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (E s a (c.trans b1)) (h s a (c.trans b1)) (abs_nonneg _) (by norm_num)) le_rfl b0
  have e1 : Real.exp (σ * τ b) * (X b * Real.exp (-(σ * τ b))) = X b := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have e2 : Real.exp (σ * τ b) * (X 0 * Real.exp (-(σ * τ 0))) - Real.exp (σ * τ b) =
      Real.exp (σ * τ b) * Real.exp (-(σ * τ 0)) * (X 0 - Real.exp (σ * τ 0)) := by
    have : Real.exp (-(σ * τ 0)) * Real.exp (σ * τ 0) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination Real.exp (σ * τ b) * this
  have w : |Real.exp (σ * τ b) * Real.exp (-(σ * τ 0)) * (X 0 - Real.exp (σ * τ 0))| ≤ 3 * ε₀ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul (E 0 le_rfl zero_le_one) h0 (abs_nonneg _) (by norm_num)
  rw [← e2] at w
  simp only [Pi.neg_apply] at v
  rw [e1] at v
  have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 3 * ε)
  rw [abs_le] at v w ⊢
  constructor <;> linarith only [v.1, v.2, w.1, w.2, b2]

theorem edge_val {f df : ℝ → ℝ} {n : ℝ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 10 / 33) (h3 : q ^ 3 * n ^ 2 = 1) {c κ σ : ℝ}
    (hc : c ≠ 0) (hκ : K0 * √sA = c * κ) (W W₁ : ℝ → ℝ) (w0 : 0 < W (xT n q (-sA ^ 2))) :
    f (xT n q (-sA ^ 2)) / c / (aE σ n (xT n q (-sA ^ 2)) * W (xT n q (-sA ^ 2))) =
        κ * (fT n q f (-sA ^ 2)) * Real.exp (-(σ * etA q)) / W (xT n q (-sA ^ 2)) ∧
      zE σ n (fun x => f x / c) (fun x => df x / c) W W₁ (xT n q (-sA ^ 2)) =
        κ * Real.exp (-(σ * etA q)) / sA ^ 3 * (sA ^ 2 * W (xT n q (-sA ^ 2)) * (vT n q df (-sA ^ 2)) - fT n q f (-sA ^ 2) *
          (((1 - wE n (xT n q (-sA ^ 2))) / 2 - σ * sA ^ 3) * W (xT n q (-sA ^ 2)) + (1 - wE n (xT n q (-sA ^ 2))) * W₁ (xT n q (-sA ^ 2)))) *
        (aE σ n (xT n q (-sA ^ 2)) ^ 2 * rE n (xT n q (-sA ^ 2))) := by
  obtain ⟨⟨x0, xn⟩, r, g, -, et⟩ := edgeA hn hq hq1 h3
  have k := (k_r x0 xn).1
  have s0 : 0 < sA := by rw [sA]; norm_num
  have ss := Real.sqrt_pos.2 s0
  have sq := Real.sqrt_pos.2 hq
  have s2 := Real.sq_sqrt s0.le
  have q2 := Real.sq_sqrt hq.le
  have k0 := K0_pos
  have ex : Real.exp (σ * etA q) * Real.exp (-(σ * etA q)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have a : aE σ n (xT n q (-sA ^ 2)) = √q / √sA * Real.exp (σ * etA q) := by
    rw [aE, r, et, one_div_div, Real.sqrt_div hq.le]
  have fe : f (xT n q (-sA ^ 2)) = K0 * √q * (fT n q f (-sA ^ 2)) := by rw [fT]; field_simp
  have de : df (xT n q (-sA ^ 2)) = K0 * √q / q * (vT n q df (-sA ^ 2)) := by rw [vT]; field_simp
  have κe : κ = K0 * √sA / c := by rw [hκ]; field_simp
  have ey := (Real.exp_pos (σ * etA q)).ne'
  have ei : Real.exp (-(σ * etA q)) = 1 / Real.exp (σ * etA q) := by rw [eq_div_iff ey, mul_comm]; exact ex
  constructor
  · rw [a, fe, κe, ei]; field_simp
  · rw [zE, fD, k, g, r, a, fe, de, κe, ei]
    generalize fT n q f (-sA ^ 2) = Φ
    generalize vT n q df (-sA ^ 2) = V
    generalize W (xT n q (-sA ^ 2)) = w
    generalize W₁ (xT n q (-sA ^ 2)) = w₁
    generalize wE n (xT n q (-sA ^ 2)) = ω
    generalize Real.exp (σ * etA q) = X at *
    have e1 : √sA ^ 4 = sA ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, s2]
    generalize √sA = u at *
    generalize √q = v at *
    rw [← s2, ← q2]
    field_simp

theorem edge_yA {κ : ℝ} {Φ pΦ X ex w M' dΦ Ke ε : ℝ} (hΦ : |Φ - pΦ| ≤ dΦ) (hX : |X - ex| ≤ ε) (w0 : 0 ≤ w) (w1 : w ≤ M') (h1 : |κ * pΦ - X * w| ≤ Ke) :
    |κ * Φ - ex * w| ≤ |κ| * dΦ + Ke + ε * M' := by
  rw [show κ * Φ - ex * w = κ * (Φ - pΦ) + (κ * pΦ - X * w) + (X - ex) * w by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg w0]
  linarith only [mul_le_mul_of_nonneg_left hΦ (abs_nonneg κ), h1, mul_le_mul hX w1 w0 ((abs_nonneg _).trans hX)]

theorem edge_zA {σ : ℝ} {Φ V pΦ pV w w₁ M' M₁ ω dΦ dV Kz : ℝ} (hΦ : |Φ - pΦ| ≤ dΦ) (hV : |V - pV| ≤ dV)
    (w0 : 0 ≤ w) (w1 : w ≤ M') (hw : |w₁| ≤ M₁) (o0 : 0 ≤ ω) (o1 : ω ≤ 1) (hσ : |σ| = 1)
    (h2 : |sA ^ 2 * w * pV - pΦ * (((1 - ω) / 2 - σ * sA ^ 3) * w + (1 - ω) * w₁)| ≤ Kz) :
    |sA ^ 2 * w * V - Φ * (((1 - ω) / 2 - σ * sA ^ 3) * w + (1 - ω) * w₁)| ≤ Kz + sA ^ 2 * M' * dV + dΦ * ((1 / 2 + sA ^ 3) * M' + M₁) := by
  have s0 : 0 < sA := by rw [sA]; norm_num
  have M0 := w0.trans w1
  rw [show sA ^ 2 * w * V - Φ * (((1 - ω) / 2 - σ * sA ^ 3) * w + (1 - ω) * w₁) =
    (sA ^ 2 * w * pV - pΦ * (((1 - ω) / 2 - σ * sA ^ 3) * w + (1 - ω) * w₁)) + sA ^ 2 * w * (V - pV) +
      -((Φ - pΦ) * (((1 - ω) / 2 - σ * sA ^ 3) * w + (1 - ω) * w₁)) by ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_mul (sA ^ 2 * w), abs_mul (Φ - pΦ), abs_of_nonneg (by positivity : 0 ≤ sA ^ 2 * w)]
  have a : |((1 - ω) / 2 - σ * sA ^ 3) * w + (1 - ω) * w₁| ≤ (1 / 2 + sA ^ 3) * M' + M₁ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (sub_nonneg.2 o1)]
    have b : |(1 - ω) / 2 - σ * sA ^ 3| ≤ 1 / 2 + sA ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity : 0 < sA ^ 3), abs_of_nonneg (by linarith only [o1])]
      linarith only [o0]
    have c := mul_le_mul b w1 w0 (by positivity)
    have d := mul_le_mul (by linarith only [o0] : 1 - ω ≤ 1) hw (abs_nonneg _) zero_le_one
    linarith only [c, d]
  linarith only [h2, mul_le_mul (mul_le_mul_of_nonneg_left w1 (sq_nonneg sA)) hV (abs_nonneg _) (by positivity),
    mul_le_mul hΦ a (abs_nonneg _) ((abs_nonneg _).trans hΦ)]

end Mathri.Special.BesselJV
