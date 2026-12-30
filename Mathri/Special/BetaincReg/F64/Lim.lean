/-
For `A ≥ 2^88` and `s = A·y ≤ 2^12`, `I_y(B, A)` and `I_(1-y)(A, B)` depend on `A` and `y` only through `s`, up to `2^-59` relatively (and `2^-4000`):
`inc_lim`, `co_lim`. The densities in `s` are compared, and beyond `s = 2^13` there is nothing left. For a tiny `A·y`, `I_y(B, A)` is as `y^B`
(`inc_tiny`).
-/
module

public import Mathri.Special.BetaincReg.Cmp
import Mathri.Special.BetaincReg.Loss
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Set

set_option exponentiation.threshold 5000

variable {A B s : ℝ}

/-- The increments of `log Γ`. -/
private theorem lgam (hA : 1 < A) (hB : 0 < B) : B * Real.log (A - 1) ≤ Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) ∧
    Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) ≤ B * Real.log (A + B) := by
  have C := Real.convexOn_log_Gamma
  have m : ∀ {z : ℝ}, 0 < z → z ∈ Ioi (0 : ℝ) := fun h => h
  have A1 : 0 < A - 1 := by linarith only [hA]
  have AB : 0 < A + B := by linarith only [hA, hB]
  have h1 := C.slope_mono_adjacent (x := A - 1) (y := A) (z := A + B) (m A1) (m AB) (by linarith only) (by linarith only [hB])
  have h2 := C.slope_mono_adjacent (x := A) (y := A + B) (z := A + B + 1) (m (by linarith only [hA])) (m (by linarith only [AB])) (by linarith only [hB]) (by
    linarith only)
  simp only [Function.comp_apply] at h1 h2
  have g1 : Real.log (Real.Gamma A) = Real.log (A - 1) + Real.log (Real.Gamma (A - 1)) := by
    have := Real.Gamma_add_one A1.ne'
    rw [sub_add_cancel] at this
    rw [this, Real.log_mul A1.ne' (Real.Gamma_pos_of_pos A1).ne']
  have g2 : Real.log (Real.Gamma (A + B + 1)) = Real.log (A + B) + Real.log (Real.Gamma (A + B)) := by
    rw [Real.Gamma_add_one AB.ne', Real.log_mul AB.ne' (Real.Gamma_pos_of_pos AB).ne']
  rw [g1, show A - (A - 1) = 1 by ring, div_one, add_sub_cancel_right, add_sub_cancel_left, le_div_iff₀ hB] at h1
  rw [g2, show A + B + 1 - (A + B) = 1 by ring, div_one, add_sub_cancel_right, add_sub_cancel_left, div_le_iff₀ hB] at h2
  rw [g1]
  exact ⟨by linarith only [h1], by linarith only [h2, g1]⟩

/-- The density in `s`. -/
private noncomputable def fA (A B s : ℝ) : ℝ := dn B A (s / A) / (s / A * (1 - s / A)) * (1 / A)
/-- Its limit. -/
private noncomputable def gB (B s : ℝ) : ℝ := Real.exp (-s + (B - 1) * Real.log s - Real.log (Real.Gamma B))

private theorem inc_ders (hA : 0 < A) (hB : 0 < B) (h0 : 0 < s) (h1 : s < A) : HasDerivAt (fun s => betainc B A (s / A)) (fA A B s) s := by
  have := (inc_der (a := B) (b := A) hB (div_pos h0 hA) ((div_lt_one hA).2 h1)).comp s ((hasDerivAt_id s).div_const A)
  exact this

private theorem fA_near (hA : 2 ^ 88 ≤ A) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < s) (h1 : s ≤ 2 ^ 13) :
    ∃ θ : ℝ, |θ| ≤ 1 / 2 ^ 61 + 1 / 2 ^ 70 ∧ fA A B s = gB B s * Real.exp θ := by
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have A1 : 1 < A := lt_of_lt_of_le (by norm_num) hA
  have sA : s / A ≤ 1 / 2 ^ 75 := by rw [div_le_div_iff₀ A0 (by positivity)]; linarith only [h1, hA]
  have s0 : 0 < s / A := div_pos h0 A0
  have q : 0 < 1 - s / A := by linarith only [sA, (by norm_num : (1 : ℝ) / 2 ^ 75 < 1)]
  have iA : 1 / A ≤ 1 / 2 ^ 88 := one_div_le_one_div_of_le (by positivity) hA
  have i0 : 0 < 1 / A := by positivity
  have g1 := Real.Gamma_pos_of_pos A0
  have g2 := Real.Gamma_pos_of_pos hB
  have g3 := Real.Gamma_pos_of_pos (by linarith only [A0, hB] : 0 < A + B)
  have lA : Real.log (s / A) = Real.log s - Real.log A := Real.log_div h0.ne' A0.ne'
  refine ⟨Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) - B * Real.log A + ((A - 1) * Real.log (1 - s / A) + s), ?_, ?_⟩
  · have u1 : Real.log (1 - s / A) ≤ -(s / A) := by linarith only [Real.log_le_sub_one_of_pos q]
    have u2 : -(s / A) - (s / A) ^ 2 * 2 ≤ Real.log (1 - s / A) := by
      have := Real.one_sub_inv_le_log_of_pos q
      refine le_trans ?_ this
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ q]
      have := mul_nonneg (sq_nonneg (s / A)) (by linarith only [sA, (by norm_num : (1 : ℝ) / 2 ^ 75 < 1 / 2)] : 0 ≤ 1 - 2 * (s / A))
      linarith only [this]
    have v1 : 0 < A - 1 := by linarith only [A1]
    have w1 := mul_le_mul_of_nonneg_left u1 v1.le
    have w2 := mul_le_mul_of_nonneg_left u2 v1.le
    have e : A * (s / A) = s := by field_simp
    have ss : s * (s / A) ≤ 2 ^ 13 * (1 / 2 ^ 75) := mul_le_mul h1 sA s0.le (by positivity)
    obtain ⟨k1, k2⟩ := lgam A1 hB
    have k3 : Real.log (A + B) - Real.log A ≤ 8 * (1 / A) := by
      rw [← Real.log_div (by linarith only [A0, hB]) A0.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show (A + B) / A - 1 = B * (1 / A) by field_simp; ring]
      exact mul_le_mul_of_nonneg_right B8 i0.le
    have k4 : -(2 * (1 / A)) ≤ Real.log (A - 1) - Real.log A := by
      rw [← Real.log_div v1.ne' A0.ne']
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div, show 1 - A / (A - 1) = -(1 / (A - 1)) by field_simp; ring, neg_le_neg_iff, mul_one_div]
      rw [div_le_div_iff₀ v1 A0]
      linarith only [hA, (by norm_num : (2 : ℝ) ≤ 2 ^ 88)]
    have k5 := mul_le_mul_of_nonneg_left k3 hB.le
    have k6 := mul_le_mul_of_nonneg_left k4 hB.le
    have k7 : B * (1 / A) ≤ 8 * (1 / 2 ^ 88) := mul_le_mul B8 iA i0.le (by norm_num)
    have n1 : (2 : ℝ) ^ 13 * (1 / 2 ^ 75) = 1 / 2 ^ 62 := by norm_num
    have n2 : (8 : ℝ) * (1 / 2 ^ 88) * 8 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 70 := by norm_num
    have w3 : (A - 1) * (-(s / A) - (s / A) ^ 2 * 2) = -(A * (s / A)) + s / A - 2 * (A * (s / A) * (s / A)) + 2 * (s / A) ^ 2 := by ring
    have w4 : (A - 1) * -(s / A) = -(A * (s / A)) + s / A := by ring
    rw [w3, e] at w2
    rw [w4, e] at w1
    have sq := sq_nonneg (s / A)
    have bi := mul_pos hB i0
    exact abs_le.2 ⟨by linarith only [k1, k6, k7, w2, sq, ss, n1, n2, bi, s0], by linarith only [k2, k5, k7, w1, sA, n1, n2, bi, s0]⟩
  · have hL : 0 < fA A B s := by unfold fA dn; have := ProbabilityTheory.beta_pos hB A0; positivity
    rw [gB, ← Real.exp_add, ← Real.exp_log hL]
    congr 1
    unfold fA dn ProbabilityTheory.beta
    have p1 : 0 < (s / A) ^ B := Real.rpow_pos_of_pos s0 _
    have p2 : 0 < (1 - s / A) ^ A := Real.rpow_pos_of_pos q _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_div
      (by positivity) (by positivity),
      Real.log_mul p1.ne' p2.ne', Real.log_mul s0.ne' q.ne', Real.log_mul g2.ne' g1.ne', Real.log_rpow s0, Real.log_rpow q, one_div A, Real.log_inv,
        Real.log_div h0.ne' A0.ne', add_comm B A]
    ring

/-- Two of the densities. -/
private theorem fA_le {A₁ A₂ : ℝ} (h1 : 2 ^ 88 ≤ A₁) (h2 : 2 ^ 88 ≤ A₂) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < s) (hs : s ≤ 2 ^ 13) :
    fA A₁ B s ≤ (1 + 1 / 2 ^ 59) * fA A₂ B s := by
  obtain ⟨θ, t1, e1⟩ := fA_near h1 hB B8 h0 hs
  obtain ⟨η, t2, e2⟩ := fA_near h2 hB B8 h0 hs
  have g : 0 < gB B s := Real.exp_pos _
  have t1 := abs_le.1 t1
  have t2 := abs_le.1 t2
  have k : Real.exp (θ - η) ≤ 1 + 1 / 2 ^ 59 := by
    have b : θ - η ≤ 1 / 2 ^ 60 + 1 / 2 ^ 69 := by linarith only [t1.2, t2.1]
    refine (Real.exp_le_exp.2 b).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2 ^ 60 + 1 / 2 ^ 69) (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  rw [e1, e2, show θ = θ - η + η by ring, Real.exp_add]
  have := mul_le_mul_of_nonneg_left k (mul_pos g (Real.exp_pos η)).le
  linarith only [this]

private theorem cont (hA : 0 < A) (hB : 0 < B) {S : ℝ} (hS : S < A) : ContinuousOn (fun s => betainc B A (s / A)) (Icc 0 S) := by
  by_cases h : 0 ≤ S
  · have := (inc_cont (b := A) hB (div_nonneg h hA.le) ((div_lt_one hA).2 hS))
    refine this.comp (continuous_id.div_const A).continuousOn fun s hs => ⟨div_nonneg hs.1 hA.le, div_le_div_of_nonneg_right hs.2 hA.le⟩
  · rw [Icc_eq_empty h]; exact continuousOn_empty _

private theorem anti {A₁ A₂ : ℝ} (h1 : 2 ^ 88 ≤ A₁) (h2 : 2 ^ 88 ≤ A₂) (hB : 0 < B) (B8 : B ≤ 8) :
    AntitoneOn (fun s => betainc B A₁ (s / A₁) - (1 + 1 / 2 ^ 59) * betainc B A₂ (s / A₂)) (Icc 0 (2 ^ 13)) := by
  have a1 : 0 < A₁ := lt_of_lt_of_le (by positivity) h1
  have a2 : 0 < A₂ := lt_of_lt_of_le (by positivity) h2
  have l1 : (2 : ℝ) ^ 13 < A₁ := lt_of_lt_of_le (by norm_num) h1
  have l2 : (2 : ℝ) ^ 13 < A₂ := lt_of_lt_of_le (by norm_num) h2
  have d : ∀ t ∈ interior (Icc (0 : ℝ) (2 ^ 13)), HasDerivAt (fun s => betainc B A₁ (s / A₁) - (1 + 1 / 2 ^ 59) * betainc B A₂ (s / A₂))
      (fA A₁ B t - (1 + 1 / 2 ^ 59) * fA A₂ B t) t := fun t ht => by
    rw [interior_Icc] at ht
    exact (inc_ders a1 hB ht.1 (ht.2.trans l1)).sub ((inc_ders a2 hB ht.1 (ht.2.trans l2)).const_mul _)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((cont a1 hB l1).sub (continuousOn_const.mul (cont a2 hB l2)))
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [(d t ht).deriv]
  rw [interior_Icc] at ht
  linarith only [fA_le h1 h2 hB B8 ht.1 ht.2.le]

/-- **`I_y(B, A)` depends on `A·y` only.** -/
theorem inc_lim {A₁ A₂ : ℝ} (h1 : 2 ^ 88 ≤ A₁) (h2 : 2 ^ 88 ≤ A₂) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < s) (hs : s ≤ 2 ^ 12) :
    betainc B A₁ (s / A₁) ≤ (1 + 1 / 2 ^ 59) * betainc B A₂ (s / A₂) := by
  have := anti h1 h2 hB B8 ⟨le_rfl, by positivity⟩ ⟨h0.le, hs.trans (by norm_num)⟩ h0.le
  simp only [zero_div, betainc_zero] at this
  linarith only [this]

/-- Beyond `2^13`. -/
private theorem tail (hA : 2 ^ 88 ≤ A) (hB : 0 < B) (B8 : B ≤ 8) : 1 - betainc B A (2 ^ 13 / A) ≤ 1 / 2 ^ 4000 := by
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have A2 : 0 < A / 2 := by positivity
  have l : (2 : ℝ) ^ 13 < A := lt_of_lt_of_le (by norm_num) hA
  obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ 13 / A := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y < 1 := by rw [hy]; exact (div_lt_one A0).2 l
  have yA : y * A = 2 ^ 13 := by rw [hy]; field_simp
  rw [← hy]
  have s1 := betainc_add_betainc (a := B) (b := A) hB A0 y0.le y1.le
  have b1 := ProbabilityTheory.beta_pos A0 hB
  have b2 := ProbabilityTheory.beta_pos A2 hB
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - y := ⟨_, rfl⟩
  have x0 : 0 < x := by linarith only [hx, y1]
  have x1 : x < 1 := by linarith only [hx, y0]
  obtain ⟨M, hM⟩ : ∃ M, M = ProbabilityTheory.beta (A / 2) B / ProbabilityTheory.beta A B := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have key : betainc A B x ≤ M * x ^ (A / 2) * betainc (A / 2) B x := by
    have d : ∀ t ∈ interior (Icc 0 x), HasDerivAt (fun t => M * x ^ (A / 2) * betainc (A / 2) B t - betainc A B t)
        (M * x ^ (A / 2) * (dn (A / 2) B t / (t * (1 - t))) - dn A B t / (t * (1 - t))) t := fun t ht => by
      rw [interior_Icc] at ht
      exact ((inc_der A2 ht.1 (ht.2.trans x1)).const_mul _).sub (inc_der A0 ht.1 (ht.2.trans x1))
    have m : MonotoneOn (fun t => M * x ^ (A / 2) * betainc (A / 2) B t - betainc A B t) (Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      ((continuousOn_const.mul (inc_cont (b := B) A2 x0.le x1)).sub (inc_cont (b := B) A0 x0.le x1))
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(d t ht).deriv]
        rw [interior_Icc] at ht
        have t1 : 0 < 1 - t := by linarith only [ht.2, x1]
        have e : t ^ A = t ^ (A / 2) * t ^ (A / 2) := by rw [← Real.rpow_add ht.1, add_halves]
        have c := Real.rpow_le_rpow ht.1.le ht.2.le A2.le
        have p := Real.rpow_pos_of_pos ht.1 (A / 2)
        have p2 := Real.rpow_pos_of_pos t1 B
        have t0 := ht.1
        rw [show M * x ^ (A / 2) * (dn (A / 2) B t / (t * (1 - t))) - dn A B t / (t * (1 - t)) =
          t ^ (A / 2) * (1 - t) ^ B / ProbabilityTheory.beta A B * (x ^ (A / 2) - t ^ (A / 2)) / (t * (1 - t)) by rw [dn, dn, e, hM]; field_simp]
        have := sub_nonneg.2 c
        positivity
    have := m ⟨le_rfl, x0.le⟩ ⟨x0.le, le_rfl⟩ x0.le
    simp only [betainc_zero] at this
    linarith only [this]
  have one := betainc_le_one (a := A / 2) (b := B) A2 hB x0.le x1.le
  have X0 := Real.rpow_pos_of_pos x0 (A / 2)
  have hX : x ^ (A / 2) ≤ 1 / 2 ^ 4096 := by
    rw [Real.rpow_def_of_pos x0]
    have u : Real.log x ≤ -y := by linarith only [Real.log_le_sub_one_of_pos x0, hx]
    have v := mul_le_mul_of_nonneg_right u A2.le
    have w : -y * (A / 2) = -((4096 : ℕ) : ℝ) := by push_cast; linarith only [yA]
    rw [w] at v
    refine (Real.exp_le_exp.2 v).trans ?_
    rw [Real.exp_neg, ← one_div, ← Real.exp_one_pow]
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) ?_ _)
    linarith only [Real.exp_one_gt_d9]
  have hM2 : M ≤ 2 ^ 32 := by
    have g1 := Real.Gamma_pos_of_pos A0
    have g2 := Real.Gamma_pos_of_pos hB
    have g3 := Real.Gamma_pos_of_pos (by linarith only [A0, hB] : 0 < A + B)
    have g4 := Real.Gamma_pos_of_pos A2
    have g5 := Real.Gamma_pos_of_pos (by linarith only [A2, hB] : 0 < A / 2 + B)
    have big : (100 : ℝ) ≤ A := le_trans (by norm_num) hA
    have h1 := (lgam (by linarith only [big] : 1 < A) hB).2
    have h2 := (lgam (by linarith only [big] : 1 < A / 2) hB).1
    have e : Real.log M = Real.log (Real.Gamma (A + B)) - Real.log (Real.Gamma A) - (Real.log (Real.Gamma (A / 2 + B)) - Real.log (Real.Gamma (A / 2))) := by
      rw [hM, ProbabilityTheory.beta, ProbabilityTheory.beta, Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) g5.ne', Real.log_div
        (by positivity) g3.ne',
        Real.log_mul g4.ne' g2.ne', Real.log_mul g1.ne' g2.ne']
      ring
    have h3 : Real.log (A + B) ≤ Real.log (A / 2 - 1) + Real.log 4 := by
      rw [← Real.log_mul (by linarith only [big]) (by norm_num)]
      exact Real.log_le_log (by linarith only [A0, hB]) (by linarith only [big, B8])
    have h4 := mul_le_mul_of_nonneg_left h3 hB.le
    have h5 : B * Real.log 4 ≤ 8 * Real.log 4 := mul_le_mul_of_nonneg_right B8 (Real.log_nonneg (by norm_num))
    rw [← Real.log_le_log_iff M0 (by positivity), show (2 : ℝ) ^ 32 = 4 ^ 16 by norm_num, Real.log_pow]
    have h6 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    push_cast
    linarith only [e, h1, h2, h4, h5, h6]
  have f1 := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ M * x ^ (A / 2))
  have f2 := mul_le_mul hM2 hX X0.le (by positivity)
  have f3 : (2 : ℝ) ^ 32 * (1 / 2 ^ 4096) ≤ 1 / 2 ^ 4000 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [← hx] at s1
  linarith only [s1, key, f1, f2, f3]

/-- **`I_x(A, B)` depends on `A·(1-x)` only.** -/
theorem co_lim {A₁ A₂ : ℝ} (h1 : 2 ^ 88 ≤ A₁) (h2 : 2 ^ 88 ≤ A₂) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < s) (hs : s ≤ 2 ^ 12) :
    1 - betainc B A₁ (s / A₁) ≤ (1 + 1 / 2 ^ 59) * (1 - betainc B A₂ (s / A₂)) + 1 / 2 ^ 4000 := by
  have := anti h1 h2 hB B8 ⟨h0.le, hs.trans (by norm_num)⟩ ⟨by positivity, le_rfl⟩ (hs.trans (by norm_num))
  dsimp only at this
  have t := tail h1 hB B8
  have a2 : 0 < A₂ := lt_of_lt_of_le (by positivity) h2
  have l2 : (2 : ℝ) ^ 13 < A₂ := lt_of_lt_of_le (by norm_num) h2
  have p : 0 ≤ 1 - betainc B A₂ (2 ^ 13 / A₂) := by
    linarith only [betainc_le_one (a := B) (b := A₂) (x := 2 ^ 13 / A₂) hB a2 (by positivity) ((div_le_one a2).2 l2.le)]
  linarith only [this, t, p]

/-- **A tiny `y`.** The leading term, with an error that has the factor `B`. -/
theorem inc_lead {y : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (h0 : 0 < y) (h1 : y < 1) :
    y ^ B / (B * ProbabilityTheory.beta B A) * (1 - B * A * y) ≤ betainc B A y ∧ betainc B A y ≤ y ^ B / (B * ProbabilityTheory.beta B A) := by
  have A0 : 0 < A := by linarith only [hA]
  have b := ProbabilityTheory.beta_pos hB A0
  obtain ⟨C, hC⟩ : ∃ C, C = 1 / (B * ProbabilityTheory.beta B A) := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have c1 : ContinuousOn (fun t : ℝ => t ^ B) (Icc 0 y) := fun t _ => (Real.continuousAt_rpow_const t B (.inr hB.le)).continuousWithinAt
  have ci := inc_cont (b := A) hB h0.le h1
  have dp : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => t ^ B) (B * t ^ (B - 1)) t := fun t ht => Real.hasDerivAt_rpow_const (.inl ht.ne')
  have di : ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt (fun t => betainc B A t) (C * (B * t ^ (B - 1)) * (1 - t) ^ (A - 1)) t := fun t t0 t1 => by
    refine (inc_der (b := A) hB t0 t1).congr_deriv ?_
    have q : 0 < 1 - t := by linarith only [t1]
    rw [dn, Real.rpow_sub_one t0.ne', Real.rpow_sub_one q.ne', hC]
    field_simp
  have z : (0 : ℝ) ^ B = 0 := Real.zero_rpow hB.ne'
  constructor
  · have d : ∀ t ∈ interior (Icc 0 y), HasDerivAt (fun t => betainc B A t - C * (t ^ B * (1 - B * A * t)))
        (C * (B * t ^ (B - 1)) * (1 - t) ^ (A - 1) - C * (B * t ^ (B - 1) * (1 - B * A * t) + t ^ B * -(B * A))) t := fun t ht => by
      rw [interior_Icc] at ht
      have l : HasDerivAt (fun t : ℝ => 1 - B * A * t) (-(B * A)) t := (((hasDerivAt_id t).const_mul (B * A)).const_sub 1).congr_deriv (by ring)
      exact (di t ht.1 (ht.2.trans h1)).sub (((dp t ht.1).mul l).const_mul C)
    have m : MonotoneOn (fun t => betainc B A t - C * (t ^ B * (1 - B * A * t))) (Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (ci.sub (continuousOn_const.mul (c1.mul (by fun_prop))))
        (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(d t ht).deriv]
        rw [interior_Icc] at ht
        have t0 := ht.1
        have e : t ^ B = t ^ (B - 1) * t := by rw [Real.rpow_sub_one t0.ne']; field_simp
        have p := Real.rpow_pos_of_pos t0 (B - 1)
        have q : 0 < 1 - t := by linarith only [ht.2, h1]
        have k : 1 - A * t ≤ (1 - t) ^ (A - 1) := by
          have k1 := one_add_mul_self_le_rpow_one_add (s := -t) (by linarith only [q]) hA
          rw [← sub_eq_add_neg] at k1
          have k2 : (1 - t) ^ A ≤ (1 - t) ^ (A - 1) := Real.rpow_le_rpow_of_exponent_ge q (by linarith only [t0]) (by linarith only)
          linarith only [k1, k2]
        have w : C * (B * t ^ (B - 1)) * (1 - t) ^ (A - 1) - C * (B * t ^ (B - 1) * (1 - B * A * t) + t ^ B * -(B * A)) =
            C * (B * t ^ (B - 1)) * ((1 - t) ^ (A - 1) - (1 - A * t) + B * A * t) := by rw [e]; ring
        rw [w]
        have := sub_nonneg.2 k
        have : 0 ≤ B * A * t := by positivity
        positivity
    have := m ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
    simp only [betainc_zero, z, zero_mul, mul_zero, sub_zero] at this
    rw [show y ^ B / (B * ProbabilityTheory.beta B A) = C * y ^ B by rw [hC]; field_simp]
    linarith only [this]
  · have d : ∀ t ∈ interior (Icc 0 y), HasDerivAt (fun t => C * t ^ B - betainc B A t) (C * (B * t ^ (B - 1)) - C * (B * t ^ (B - 1)) * (1 - t) ^ (A - 1)) t
      := fun t ht => by
      rw [interior_Icc] at ht
      exact ((dp t ht.1).const_mul C).sub (di t ht.1 (ht.2.trans h1))
    have m : MonotoneOn (fun t => C * t ^ B - betainc B A t) (Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ((continuousOn_const.mul c1).sub ci) (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(d t ht).deriv]
        rw [interior_Icc] at ht
        have p := Real.rpow_pos_of_pos ht.1 (B - 1)
        have k : (1 - t) ^ (A - 1) ≤ 1 := Real.rpow_le_one (by linarith only [ht.2, h1]) (by linarith only [ht.1]) (by linarith only [hA])
        have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ C * (B * t ^ (B - 1)))
        linarith only [this]
    have := m ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
    simp only [betainc_zero, z, mul_zero, sub_zero] at this
    rw [show y ^ B / (B * ProbabilityTheory.beta B A) = C * y ^ B by rw [hC]; field_simp]
    linarith only [this]

/-- Two tiny `y`: `I` is as `y^B`. -/
theorem inc_tiny {y c : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < y) (hc : 1 ≤ c) (h : A * (c * y) ≤ 1 / 2 ^ 290) :
    |betainc B A (c * y) / c ^ B - betainc B A y| ≤ 1 / 2 ^ 285 * betainc B A y := by
  have A0 : 0 < A := by linarith only [hA]
  have c0 : 0 < c := by linarith only [hc]
  have z0 : 0 < c * y := mul_pos c0 h0
  have cb := Real.rpow_pos_of_pos c0 B
  have n : (1 : ℝ) / 2 ^ 290 < 1 := by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by norm_num)
  have z1 : c * y < 1 := by
    have := le_mul_of_one_le_left z0.le hA
    linarith only [this, h, n]
  have yz : y ≤ c * y := le_mul_of_one_le_left h0.le hc
  obtain ⟨a1, a2⟩ := inc_lead (y := y) hA hB h0 (by linarith only [yz, z1])
  obtain ⟨b1, b2⟩ := inc_lead (y := c * y) hA hB z0 z1
  rw [Real.mul_rpow c0.le h0.le, mul_div_assoc] at b1 b2
  have P : 0 < y ^ B / (B * ProbabilityTheory.beta B A) := by
    have := ProbabilityTheory.beta_pos hB A0
    have := Real.rpow_pos_of_pos h0 B
    positivity
  generalize y ^ B / (B * ProbabilityTheory.beta B A) = M at *
  have e1 : B * A * (c * y) ≤ 1 / 2 ^ 287 := by
    have := mul_le_mul B8 h (by positivity) (by norm_num)
    rw [← mul_assoc] at this
    exact this.trans (by norm_num)
  have e2 : B * A * y ≤ B * A * (c * y) := mul_le_mul_of_nonneg_left yz (by positivity)
  have m1 := mul_le_mul_of_nonneg_left e1 P.le
  have m2 := mul_le_mul_of_nonneg_left (e2.trans e1) P.le
  have q1 : M * (1 - B * A * (c * y)) ≤ betainc B A (c * y) / c ^ B := by rw [le_div_iff₀ cb]; linarith only [b1]
  have q2 : betainc B A (c * y) / c ^ B ≤ M := by rw [div_le_iff₀ cb]; linarith only [b2]
  have n2 : M * (1 / 2 ^ 287) ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by norm_num)) P.le
  have n3 : (1 : ℝ) / 2 ^ 285 = 4 * (1 / 2 ^ 287) := by norm_num
  rw [n3]
  have k := mul_le_mul_of_nonneg_left (by linarith only [a1, m2, n2] : M / 2 ≤ betainc B A y) (by positivity : (0 : ℝ) ≤ 4 * (1 / 2 ^ 287))
  exact abs_le.2 ⟨by linarith only [q1, a2, m1, k, P], by linarith only [q2, a1, m2, k, P]⟩

end Mathri.Special.BetaincReg.F64
