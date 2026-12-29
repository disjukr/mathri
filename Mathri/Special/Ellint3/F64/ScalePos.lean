/-
Scaling of a large `ν > 0`, `ν ≥ 2^249`, `ν' = ν·t²` still that large: `ν·Π(ν, φ)` is near `Δ·cot φ - ∫ m sin²/Δ` in the first quadrant
(`pos_quad`), so `t²·Π(ν')` is `Π(ν)` within `2^-60·|φ·∂Π/∂φ|` (`big_pos`), and with `gG` in place of that in the first quadrant.
-/
module

public import Mathri.Special.Ellint3.F64.Scale
import Mathri.Special.Ellint3.F32.Size
import Mathri.Special.Real.EllPRed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real Filter Topology intervalIntegral

variable {ν m X φ t : ℝ}

/-- `∫ m sin²/Δ`. -/
private noncomputable def jI (m φ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..φ, m * sin θ ^ 2 * (√(1 - m * sin θ ^ 2))⁻¹

private theorem xj_near {N x D d : ℝ} (hν : 2 ^ 249 ≤ ν) (hN : N = m / ν) (m0 : 0 ≤ m) (m1 : m ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 1) (hd : 1 / 2 ^ 60 ≤ d) (hD : d ≤ D) :
    |ν * (N * x * ((1 - N * x) * D)⁻¹) - m * x * D⁻¹| ≤ 1 / 2 ^ 187 := by
  have n0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) (hd.trans hD)
  have N0 : 0 ≤ N := by rw [hN]; exact div_nonneg m0 n0.le
  have N1 : N ≤ 1 / 2 ^ 249 := by rw [hN]; exact div_le_div₀ zero_le_one m1 (by positivity) hν
  have a0 : 0 ≤ N * x := mul_nonneg N0 x0
  have a1 : N * x ≤ 1 / 2 ^ 249 := (mul_le_of_le_one_right N0 x1).trans N1
  have e : m = N * ν := by rw [hN]; field_simp
  have y : 1 / 2 ≤ 1 - N * x := by norm_num at a1 ⊢; linarith only [a1]
  have i1 : D⁻¹ ≤ 2 ^ 60 := (inv_anti₀ (by positivity) (hd.trans hD)).trans (by norm_num)
  have i2 : (1 - N * x)⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) y).trans (by norm_num)
  have mx1 : m * x ≤ 1 := (mul_le_mul m1 x1 x0 zero_le_one).trans (mul_one 1).le
  have y0 : 1 - N * x ≠ 0 := by linarith only [y]
  rw [show ν * (N * x * ((1 - N * x) * D)⁻¹) - m * x * D⁻¹ = m * x * D⁻¹ * (N * x * (1 - N * x)⁻¹) by rw [e]; field_simp; ring]
  have p1 : 0 ≤ m * x := mul_nonneg m0 x0
  have p2 : 0 ≤ (1 - N * x)⁻¹ := inv_nonneg.2 (by linarith only [y])
  rw [abs_of_nonneg (by positivity)]
  have u1 := mul_le_mul mx1 i1 (inv_nonneg.2 D0.le) zero_le_one
  have u2 := mul_le_mul a1 i2 p2 (by positivity)
  exact (mul_le_mul u1 u2 (mul_nonneg a0 p2) (by positivity)).trans (by norm_num)

/-- **`ν·X(m/ν, φ)`.** -/
private theorem X_pos (h : Ang m φ) (hd : 1 / 2 ^ 60 ≤ dl m φ) (hν : 2 ^ 249 ≤ ν) : |ν * incX (m / ν) m φ - jI m φ| ≤ 1 / 2 ^ 180 := by
  have n0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have n1 : 1 < ν := lt_of_lt_of_le (by norm_num) hν
  have i := incX_integrable ((div_lt_one n0).2 (h.m1.trans_lt n1)) h
  have k : IntervalIntegrable (fun θ => m * sin θ ^ 2 * (√(1 - m * sin θ ^ 2))⁻¹) MeasureTheory.volume 0 φ := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun θ ht => ?_))
    rw [Set.uIcc_of_le h.p0] at ht
    exact (Real.sqrt_pos.2 (h.sub ht.1 ht.2).d).ne'
  unfold incX jI
  rw [← integral_const_mul, ← integral_sub (i.const_mul ν) k]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := φ) (C := 1 / 2 ^ 187)
    (f := fun θ => ν * (m / ν * sin θ ^ 2 * ((1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) - m * sin θ ^ 2 * (√(1 - m * sin θ ^ 2))⁻¹) fun θ ht => by
      rw [Set.uIoc_of_le h.p0] at ht
      exact xj_near hν rfl h.m0 h.m1 (sq_nonneg _) (sin_sq_le_one θ) hd (dl_anti h ht.1.le ht.2)
  rw [sub_zero, abs_of_nonneg h.p0] at this
  refine (Real.norm_eq_abs _).symm.le.trans (this.trans ?_)
  have := mul_le_mul_of_nonneg_left (h.p1.trans (show π / 2 ≤ 2 by linarith only [pi_hi])) (show (0 : ℝ) ≤ 1 / 2 ^ 187 by positivity)
  exact this.trans (by norm_num)

/-- `1.42·2^-62`, more than `1/(√ν·sin φ)` twice. -/
private theorem log_two_sided {K s E : ℝ} (s0 : 0 < s) (E0 : 0 < E) (E1 : E ≤ 1) (K0 : 0 < K) (hK : K ^ 2 ≤ ν) (hK' : (1 - 1 / 2 ^ 247) * ν ≤ K ^ 2)
    (hKs : 1.4141 * 2 ^ 62 ≤ K * s) :
    |ν * (s * tL (K * s) E) - E / s| ≤ 0.71 / 2 ^ 62 * (E / s) := by
  have b0 : 0 < K * s := mul_pos K0 s0
  have hb : E < K * s := lt_of_lt_of_le (lt_of_le_of_lt E1 (by norm_num)) hKs
  have w : 0 < K * s - E := sub_pos.2 hb
  have ν0 : 0 < ν := lt_of_lt_of_le (by positivity) hK
  -- `E ≤ δ·K·s`
  have k1 : K * E ≤ 0.7072 / 2 ^ 62 * (K ^ 2 * s) := by
    have a := mul_le_mul_of_nonneg_left hKs (by positivity : 0 ≤ 0.7072 / 2 ^ 62 * K)
    have b := mul_le_mul_of_nonneg_left E1 K0.le
    norm_num at a ⊢; linarith only [a, b, K0]
  have eT : s * tL (K * s) E = log (1 + 2 * E / (K * s - E)) / (2 * K) := by
    unfold tL
    rw [min_eq_right hb.le, max_eq_left hb.le, abs_sub_comm, abs_of_pos (by nlinarith only [w, E0, b0] : 0 < (K * s) ^ 2 - E ^ 2)]
    rw [show 2 * E * (K * s + E) / ((K * s) ^ 2 - E ^ 2) = 2 * E / (K * s - E) by
      rw [show (K * s) ^ 2 - E ^ 2 = (K * s - E) * (K * s + E) by ring, mul_div_mul_right _ _ (by positivity)]]
    field_simp
  have a0 : 0 < 2 * E / (K * s - E) := by positivity
  have up : log (1 + 2 * E / (K * s - E)) ≤ 2 * E / (K * s - E) := by
    have := log_le_sub_one_of_pos (show 0 < 1 + 2 * E / (K * s - E) by positivity); linarith only [this]
  have lo : 2 * E / (K * s + E) ≤ log (1 + 2 * E / (K * s - E)) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * E / (K * s - E) by positivity)
    rwa [show 1 - (1 + 2 * E / (K * s - E))⁻¹ = 2 * E / (K * s + E) by
      rw [show 1 + 2 * E / (K * s - E) = (K * s + E) / (K * s - E) by field_simp; ring, inv_div]; field_simp; ring] at this
  rw [eT]
  generalize log (1 + 2 * E / (K * s - E)) = L at *
  have M0 : 0 < K ^ 2 * s := by positivity
  have m1 := mul_le_mul_of_nonneg_right hK s0.le
  have m2 := mul_le_mul_of_nonneg_right hK' s0.le
  have g1 : ν * (L / (2 * K)) ≤ (1 + 0.71 / 2 ^ 62) * (E / s) := by
    have a : ν * (L / (2 * K)) ≤ ν * (2 * E / (K * s - E) / (2 * K)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right up (by positivity)) ν0.le
    refine a.trans ?_
    rw [show ν * (2 * E / (K * s - E) / (2 * K)) = ν * E / (K ^ 2 * s - K * E) by field_simp, ← mul_div_assoc,
      div_le_div_iff₀ (by have := mul_pos K0 w; linarith only [this]) s0]
    have c : ν * s ≤ (1 + 0.71 / 2 ^ 62) * (K ^ 2 * s - K * E) := by
      generalize K ^ 2 * s = Z at *
      generalize K * E = Y at *
      have : (1 - 1 / 2 ^ 247) * (ν * s) ≤ Z := by linarith only [m2]
      norm_num at *; linarith only [this, k1, M0]
    have := mul_le_mul_of_nonneg_left c E0.le
    linarith only [this]
  have g2 : (1 - 0.71 / 2 ^ 62) * (E / s) ≤ ν * (L / (2 * K)) := by
    have a : ν * (2 * E / (K * s + E) / (2 * K)) ≤ ν * (L / (2 * K)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lo (by positivity)) ν0.le
    refine le_trans ?_ a
    rw [show ν * (2 * E / (K * s + E) / (2 * K)) = ν * E / (K ^ 2 * s + K * E) by field_simp, ← mul_div_assoc,
      div_le_div_iff₀ s0 (by positivity)]
    have c : (1 - 0.71 / 2 ^ 62) * (K ^ 2 * s + K * E) ≤ ν * s := by
      generalize K ^ 2 * s = Z at *
      generalize K * E = Y at *
      norm_num at *; linarith only [m1, k1, M0]
    have := mul_le_mul_of_nonneg_left c E0.le
    linarith only [this]
  rw [abs_le]
  constructor
  · linarith only [g2]
  · linarith only [g1]

/-- **`ν·Π`** in the open quadrant. -/
private theorem pos_quad (h : In0 m φ) (hs : 1 / 2 ^ 62 ≤ sin φ) (hd : 1 / 2 ^ 60 ≤ dl m φ) (hν : 2 ^ 249 ≤ ν) :
    1 - ν * sin φ ^ 2 ≠ 0 ∧ |ν * incP ν m φ - (dl m φ * cos φ / sin φ - jI m φ)| ≤ 0.71 / 2 ^ 62 * (dl m φ * cos φ / sin φ) + 1 / 2 ^ 180 := by
  have n0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have n1 : 1 < ν := lt_of_lt_of_le (by norm_num) hν
  have N1 : m / ν < 1 := (div_lt_one n0).2 (h.m1.trans_lt n1)
  have S0 := h.S0
  have hw : 1 - ν * sin φ ^ 2 ≠ 0 := by
    have := mul_le_mul hν (pow_le_pow_left₀ (by positivity) hs 2) (by positivity) n0.le
    intro t; norm_num at this; linarith only [this, t]
  refine ⟨hw, ?_⟩
  have E0 : 0 < dl m φ * cos φ := mul_pos h.D0 h.C0
  have E1 : dl m φ * cos φ ≤ 1 :=
    (mul_le_mul (Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 (sq_nonneg (sin φ))])) (cos_le_one φ) h.C0.le zero_le_one).trans (mul_one 1).le
  have K0 : 0 < (ν - 1) * (1 - m / ν) := mul_pos (by linarith only [n1]) (by linarith only [N1])
  have q0 : 0 ≤ m / ν := div_nonneg h.m0 n0.le
  have eK : (ν - 1) * (1 - m / ν) = ν - 1 - m + m / ν := by field_simp; ring
  have k1 : √((ν - 1) * (1 - m / ν)) ^ 2 ≤ ν := by rw [Real.sq_sqrt K0.le, eK]; linarith only [div_le_self h.m0 n1.le]
  have k2 : (1 - 1 / 2 ^ 247) * ν ≤ √((ν - 1) * (1 - m / ν)) ^ 2 := by
    rw [Real.sq_sqrt K0.le, eK]; norm_num at hν ⊢; linarith only [q0, h.m1, hν]
  have k3 : 1.4141 * 2 ^ 124 ≤ √((ν - 1) * (1 - m / ν)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [eK]; norm_num at hν ⊢; linarith only [q0, h.m1, hν]
  have hb : bR ν m (sin φ ^ 2) = √((ν - 1) * (1 - m / ν)) * sin φ := by
    unfold bR; rw [abs_of_pos K0, Real.sqrt_mul K0.le, Real.sqrt_sq S0.le]
  have T := log_two_sided S0 E0 E1 (Real.sqrt_pos.2 K0) k1 k2 (le_trans (by norm_num) (mul_le_mul k3 hs (by positivity) (Real.sqrt_nonneg _)))
  have hX := X_pos h.toAng hd hν
  rw [piT h n0.ne' N1 hw]
  unfold tR
  rw [ite_eq_right n1.not_gt, ite_eq_right n1.ne', hb]
  rw [show ∀ a b c d : ℝ, ν * (a - b) - (c - d) = (ν * a - c) - (ν * b - d) from fun a b c d => by ring]
  exact (abs_sub _ _).trans (add_le_add T hX)

/-- `1 ≤ ν·gG` and `Δ·cot φ ≤ ν·gG`. -/
private theorem gG_ge (h : In0 m φ) (hν : 2 ^ 249 ≤ ν) (hs : 1 / 2 ^ 62 ≤ sin φ) :
    dl m φ * cos φ / sin φ ≤ ν * gG ν m φ ∧ 1 ≤ ν * gG ν m φ := by
  have n0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have S0 := h.S0
  have D0 := h.D0
  have D1 : dl m φ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 (sq_nonneg (sin φ))])
  have hw : 1 < ν * sin φ ^ 2 := lt_of_lt_of_le (by norm_num) (mul_le_mul hν (pow_le_pow_left₀ (by positivity) hs 2) (by positivity) n0.le)
  have k : 1 / (sin φ * dl m φ) ≤ ν * gG ν m φ := by
    unfold gG
    rw [abs_of_pos S0, abs_of_neg (by linarith only [hw]), ← mul_div_assoc, div_le_div_iff₀ (by positivity) (mul_pos (by linarith only [hw]) D0)]
    have := mul_pos S0 D0
    linarith only [D0]
  have q0 : 0 < sin φ * dl m φ := by positivity
  constructor
  · refine le_trans ?_ k
    rw [div_le_div_iff₀ S0 q0]
    have a := mul_le_mul (mul_le_mul D1 (cos_le_one φ) h.C0.le zero_le_one) D1 D0.le (by norm_num)
    have := mul_le_mul_of_nonneg_left a S0.le
    linarith only [this]
  · refine le_trans ?_ k
    rw [le_div_iff₀ q0]
    have := mul_le_mul (sin_le_one φ) D1 D0.le zero_le_one
    linarith only [this]

/-- `ν·Π(φ)` is near a number that does not depend on `ν`. -/
private theorem pos_lim (h : Sca m X) : ∃ L δ : ℝ, (∀ {ν : ℝ}, 2 ^ 249 ≤ ν → 1 - ν * sin X ^ 2 ≠ 0 ∧ |ν * incP ν m X - L| ≤ δ ∧
    2 * δ ≤ 1 / 2 ^ 60 * (ν * gD ν m X) ∧ (X < π / 2 → 2 * δ ≤ 1 / 2 ^ 60 * (ν * gG ν m X))) := by
  obtain ⟨j, r, e, hr, j0, jq, i, s, d⟩ := h.red
  rcases Nat.eq_zero_or_pos j with q | q
  · have t : r = X := j0 q
    rw [t, abs_of_pos h.X0] at i s d
    refine ⟨_, _, fun {ν} hν => ⟨(pos_quad i s d hν).1, (pos_quad i s d hν).2, ?_⟩⟩
    obtain ⟨g1, g2⟩ := gG_ge i hν s
    have k : 2 * (0.71 / 2 ^ 62 * (dl m X * cos X / sin X) + 1 / 2 ^ 180) ≤ 1 / 2 ^ 60 * (ν * gG ν m X) := by
      norm_num; linarith only [g1, g2]
    have n0 : 0 ≤ ν := le_trans (by positivity) hν
    exact ⟨k.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gG_le ν m X) n0) (by positivity)), fun _ => k⟩
  · have nq : ¬ X < π / 2 := fun t => q.ne' (jq t)
    obtain ⟨m1, d1⟩ := h.dom.resolve_left nq
    have J : (1 : ℝ) ≤ j := by exact_mod_cast q
    refine ⟨-(2 * j * jI m (π / 2)) + SignType.sign r * (dl m |r| * cos |r| / sin |r| - jI m |r|),
      2 * j * (1 / 2 ^ 180) + (0.71 / 2 ^ 62 * (dl m |r| * cos |r| / sin |r|) + 1 / 2 ^ 180), fun {ν} hν => ?_⟩
    obtain ⟨hw, b⟩ := pos_quad i s d hν
    have n0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
    have n1 : 1 < ν := lt_of_lt_of_le (by norm_num) hν
    refine ⟨by rw [(sin_red e).1]; exact hw, ?_, ?_, fun t => absurd t nq⟩
    · have E := incP_shift m1 (comp_lim h.m0 m1 n1.ne') (lim_odd i hw) j
      push_cast at E
      rw [← e, (comp_gt h.m0 m1 n1).1] at E
      have a := X_pos (ang_top h.m0 m1) d1 hν
      rw [E, show ∀ p q s u : ℝ, ν * (2 * j * -p + s * q) - (-(2 * j * jI m (π / 2)) + s * u) = -(2 * j * (ν * p - jI m (π / 2))) + s * (ν * q - u) from
        fun p q s u => by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul (2 * (j : ℝ)), abs_mul (SignType.sign r : ℝ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * j)]
      exact add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) ((mul_le_of_le_one_left (abs_nonneg _) (sg_abs (r := r))).trans b)
    · obtain ⟨g1, g2⟩ := gG_ge i hν s
      have g3 := mul_le_mul_of_nonneg_left (gG_le ν m X) n0.le
      rw [gG_red e] at g3
      -- `j ≤ X ≤ ν·gD`
      have X0 : (j : ℝ) ≤ X := by
        have := mul_le_mul_of_nonneg_right J (show 0 ≤ π / 2 by positivity)
        have k := mul_le_mul_of_nonneg_left (show 1 ≤ π / 2 by linarith only [pi_lo]) (show (0 : ℝ) ≤ j by positivity)
        linarith only [e, (abs_lt.1 hr).1, this, k]
      have g4 : X ≤ ν * gD ν m X := by
        have D1 : dl m X ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 (sq_nonneg (sin X))])
        have D0 : 0 < dl m X := lt_of_lt_of_le (by positivity) h.hd
        have w : |1 - ν * sin X ^ 2| ≤ ν := by
          rw [abs_le]
          exact ⟨by linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one X) n0.le], by linarith only [mul_nonneg n0.le (sq_nonneg (sin X)), n1]⟩
        have w0 : 0 < |1 - ν * sin X ^ 2| := abs_pos.2 (by rw [(sin_red e).1]; exact hw)
        unfold gD
        rw [abs_of_pos h.X0, ← mul_div_assoc, le_div_iff₀ (mul_pos w0 D0)]
        have := mul_le_mul_of_nonneg_left ((mul_le_mul w D1 D0.le n0.le).trans (mul_one ν).le) h.X0.le
        linarith only [this]
      have g5 := X0.trans g4
      generalize ν * gD ν m X = G at *
      generalize dl m |r| * cos |r| / sin |r| = U at *
      norm_num; linarith only [g1, g2, g3, g5]

/-- **A large `ν > 0`.** -/
theorem big_pos (h : Sca m X) (hν : 2 ^ 249 ≤ ν) (hν' : 2 ^ 249 ≤ ν * t ^ 2) :
    1 - ν * sin X ^ 2 ≠ 0 ∧ 1 - ν * t ^ 2 * sin X ^ 2 ≠ 0 ∧ |t ^ 2 * incP (ν * t ^ 2) m X - incP ν m X| ≤ 1 / 2 ^ 60 * gD ν m X ∧
      (X < π / 2 → |t ^ 2 * incP (ν * t ^ 2) m X - incP ν m X| ≤ 1 / 2 ^ 60 * gG ν m X) := by
  obtain ⟨L, δ, k⟩ := pos_lim h
  have n0 : 0 < ν := lt_of_lt_of_le (by positivity) hν
  obtain ⟨w, a, a1, a2⟩ := k hν
  obtain ⟨w', b, -, -⟩ := k hν'
  have key : ν * |t ^ 2 * incP (ν * t ^ 2) m X - incP ν m X| ≤ 2 * δ := by
    rw [← abs_of_pos n0, ← abs_mul, abs_of_pos n0,
      show ν * (t ^ 2 * incP (ν * t ^ 2) m X - incP ν m X) = (ν * t ^ 2 * incP (ν * t ^ 2) m X - L) - (ν * incP ν m X - L) by ring]
    exact (abs_sub _ _).trans (by linarith only [a, b])
  refine ⟨w, w', le_of_mul_le_mul_left (key.trans (a1.trans (le_of_eq (by ring)))) n0, fun q => ?_⟩
  exact le_of_mul_le_mul_left (key.trans ((a2 q).trans (le_of_eq (by ring)))) n0

/-- What the bound of the scaled `Π` is worth for the true one. -/
theorem big_den (hs : 1 / 2 ^ 62 ≤ |sin X|) (hd : 0 < dl m X) (hν : 2 ^ 249 ≤ ν) (hν' : 2 ^ 249 ≤ ν * t ^ 2) :
    t ^ 2 * gD (ν * t ^ 2) m X ≤ (1 + 1 / 2 ^ 60) * gD ν m X ∧ t ^ 2 * gG (ν * t ^ 2) m X ≤ (1 + 1 / 2 ^ 60) * gG ν m X := by
  have s2 := pow_le_pow_left₀ (by positivity) hs 2
  rw [sq_abs] at s2
  have a := mul_le_mul hν' s2 (by positivity) (le_trans (by positivity) hν')
  have b : 2 ^ 124 ≤ ν * t ^ 2 * sin X ^ 2 := le_trans (by norm_num) a
  have c : 1 < ν * sin X ^ 2 := lt_of_lt_of_le (by norm_num) (mul_le_mul hν s2 (by positivity) (le_trans (by positivity) hν))
  have key : ∀ S : ℝ, 0 ≤ S → t ^ 2 * (S / (|1 - ν * t ^ 2 * sin X ^ 2| * dl m X)) ≤ (1 + 1 / 2 ^ 60) * (S / (|1 - ν * sin X ^ 2| * dl m X)) := fun S S0 => by
    have w' : 0 < ν * t ^ 2 * sin X ^ 2 - 1 := by norm_num at b; linarith only [b]
    have w : 0 < ν * sin X ^ 2 - 1 := by linarith only [c]
    rw [abs_sub_comm, abs_of_pos w', abs_sub_comm, abs_of_pos w, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (mul_pos w' hd) (mul_pos w hd)]
    have q : t ^ 2 * (ν * sin X ^ 2 - 1) ≤ (1 + 1 / 2 ^ 60) * (ν * t ^ 2 * sin X ^ 2 - 1) := by
      norm_num at b ⊢; linarith only [b, sq_nonneg t]
    have := mul_le_mul_of_nonneg_left q (mul_nonneg S0 hd.le)
    linarith only [this]
  exact ⟨key _ (abs_nonneg _), key _ (abs_nonneg _)⟩

end Mathri.Special.Ellint3.F64
