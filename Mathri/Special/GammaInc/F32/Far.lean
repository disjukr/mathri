/-
`a ≥ 8` away from `x = a` (`x ≤ a/2` or `x ≥ 2a`): the exponent (`fe_near`), the series of `P` (`farP_ok`) and the fraction of `Q`
(`farQ_ok`).
-/
module

public import Mathri.Special.GammaInc.F32.BigS
public import Mathri.Special.GammaInc.F32.Low8
import Mathri.Special.GammaInc.F32.FracCert
import Mathri.Special.GammaInc.Top

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data

/-- `|l - 1| + |log l| ≤ 7·φ(l)`. -/
theorem phi_far {l : ℝ} (l0 : 0 < l) (h : l ≤ 1 / 2 ∨ 2 ≤ l) :
    |l - 1| + |Real.log l| ≤ 7 * phi l ∧ |l - 1| ≤ 4 * phi l ∧ 1 / 2 ≤ |l - 1| ∧ 69 / 100 ≤ |Real.log l| := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  unfold phi
  rcases h with h | h
  · have k : Real.log l ≤ -Real.log 2 - (1 - 2 * l) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * l)
      rw [Real.log_mul (by norm_num) l0.ne'] at this; linarith only [this]
    rw [abs_of_neg (by linarith only [h] : l - 1 < 0), abs_of_neg (by linarith only [k, h2, h] : Real.log l < 0)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [k, h2, h]
  · have k : Real.log l ≤ Real.log 2 + (l / 2 - 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < l / 2)
      rw [Real.log_div l0.ne' (by norm_num)] at this; linarith only [this]
    have k2 := Real.log_le_log (by norm_num) h
    rw [abs_of_pos (by linarith only [h] : 0 < l - 1), abs_of_pos (by linarith only [k2, h2] : 0 < Real.log l)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [k, k2, h2, h3, h]

/-- The exponent. -/
theorem fe_near {K : Ker} (hK : KerOK K) {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128)
    (x0 : 1 / 2 ^ 150 ≤ val X) (xM : val X ≤ 2 ^ 128) (h : 2 * val X ≤ val A ∨ 2 * val A ≤ val X) :
    Nr 57 ((X - A) - A * K.lg.run (X / A)) (val A * phi (val X / val A)) := by
  have a0 : 0 < val A := by linarith only [a8]
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  set l := val X / val A with hl
  have l0 : 0 < l := by positivity
  have xl : val X = val A * l := by rw [hl]; field_simp
  obtain ⟨p1, p2, p3, p4⟩ := phi_far l0 (by
    rcases h with h | h
    · left; rw [hl, div_le_iff₀ a0]; linarith only [h]
    · right; rw [hl, le_div_iff₀ a0]; exact h)
  have lm : 1 / 2 ^ 278 ≤ l := by
    rw [hl, le_div_iff₀ a0]
    exact le_trans ((mul_le_mul_of_nonneg_left aM (by positivity)).trans (by norm_num)) x0
  have lM : l ≤ 2 ^ 128 := (div_le_self xp.le (by linarith only [a8])).trans xM
  have T := (Nr.exact fX xp.le 0).div (Nr.exact fA a0.le 0) a0 (mid_of (n := 278) (by norm_num) lm (lM.trans (by norm_num))) (by norm_num)
  rw [← hl] at T
  obtain ⟨T1, -, T2⟩ := T
  obtain ⟨t1, t2⟩ := abs_le.1 T2
  norm_num at t1 t2
  have v0 : 0 < val (X / A) := by linarith only [t1, l0]
  obtain ⟨L1, L2⟩ := lg_ab hK T1 v0
  have q : |Real.log (val (X / A)) - Real.log l| ≤ 11 / 10 / 2 ^ 52 := by
    rw [← Real.log_div v0.ne' l0.ne']
    have r0 : 0 < val (X / A) / l := by positivity
    have r1 : val (X / A) / l ≤ 1 + 1 / 2 ^ 52 := by rw [div_le_iff₀ l0]; norm_num; linarith only [t2]
    have r2 : 1 - 1 / 2 ^ 52 ≤ val (X / A) / l := by rw [le_div_iff₀ l0]; norm_num; linarith only [t1]
    have u1 := Real.log_le_sub_one_of_pos r0
    have u2 := Real.one_sub_inv_le_log_of_pos r0
    have u3 : (val (X / A) / l)⁻¹ ≤ 1 + 11 / 10 / 2 ^ 52 := by
      refine (inv_anti₀ (by norm_num) r2).trans (by norm_num)
    generalize val (X / A) / l = y at *
    generalize y⁻¹ = yi at *
    rw [abs_le]; norm_num at r1 u3 ⊢; constructor <;> linarith only [u1, u2, u3, r1]
  have hL : Ab 6 (K.lg.run (X / A)) (Real.log l) |Real.log l| := by
    refine ⟨L1, le_rfl, ?_⟩
    have s1 := abs_sub_le (val (K.lg.run (X / A))) (Real.log (val (X / A))) (Real.log l)
    have s2 := abs_sub_abs_le_abs_sub (Real.log (val (X / A))) (Real.log l)
    have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = zz at *
    generalize |Real.log (val (X / A))| = b1 at *
    generalize |Real.log l| = b2 at *
    norm_num at L2 q z ⊢
    linarith only [L2, s1, s2, q, z, p4]
  have ph : 0 < phi l := by linarith only [p2, p3]
  have dl : val X - val A = val A * (l - 1) := by rw [xl]; ring
  have dl' : |val X - val A| = val A * |l - 1| := by rw [dl, abs_mul, abs_of_pos a0]
  have dle : |val X - val A| ≤ 2 ^ 129 := by rw [abs_le]; constructor <;> linarith only [aM, a0, xp, xM]
  have dge : 4 ≤ |val X - val A| := by
    rw [dl']; have := mul_le_mul a8 p3 (by norm_num) a0.le; linarith only [this]
  have hD : Ab 8 (X - A) (val X - val A) |val X - val A| := by
    have f := sub_fin fX fA (dle.trans (by norm_num))
    refine ⟨f, le_rfl, ?_⟩
    rw [sub_val f]
    refine (rn64 _).trans ?_
    have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1 : ℝ) / 2 ^ 1000 = zz at *
    generalize |val X - val A| = b at *
    norm_num at z ⊢; linarith only [z, dge]
  have pM : phi l ≤ 2 ^ 129 := by
    have k := Real.log_le_log (by positivity) lm
    rw [one_div, Real.log_inv, Real.log_pow] at k
    have k2 := Real.log_two_lt_d9
    have k3 : (278 : ℝ) ≤ 2 ^ 128 := by norm_num
    unfold phi; push_cast at k; linarith only [k, k2, k3, lM]
  have lU : |Real.log l| ≤ 7 * phi l := by linarith only [p1, abs_nonneg (l - 1)]
  have AL := (Nr.exact fA a0.le 1).mul hL (mid_ge (by have := mul_le_mul a8 p4 (by norm_num) a0.le; linarith only [this])
    ((mul_le_mul aM (lU.trans (mul_le_mul_of_nonneg_left pM (by norm_num))) (abs_nonneg _) (by positivity)).trans (by norm_num))) (by norm_num)
  have e : val A * phi l = val X - val A - val A * Real.log l := by unfold phi; rw [xl]; ring
  rw [e]
  refine hD.subK (K := 7) AL ?_ ?_ ?_ (by norm_num)
  · rw [← e]
    refine mid_ge (by have := mul_le_mul a8 (by linarith only [p2, p3] : 1 / 8 ≤ phi l) (by norm_num) a0.le; linarith only [this])
      ((mul_le_mul aM pM ph.le (by positivity)).trans (by norm_num))
  · rw [← e, abs_of_pos (by positivity)]
  · rw [← e, dl']; push_cast
    have := mul_le_mul_of_nonneg_left p1 a0.le
    linarith only [this]

/-- What `E ≤ 150` says of the arguments. -/
theorem far_small {a x : ℝ} {E : Binary64} (a8 : 8 ≤ a) (x0 : 0 < x) (h : 2 * x ≤ a ∨ 2 * a ≤ x) (hE : Nr 57 E (a * phi (x / a)))
    (h130 : val E ≤ 150) : a * phi (x / a) ≤ 151 ∧ |val E - a * phi (x / a)| ≤ 1 / 2 ^ 38 ∧ a + x ≤ 2000 := by
  have a0 : 0 < a := by linarith only [a8]
  obtain ⟨-, p2, p3, -⟩ := phi_far (l := x / a) (by positivity) (by
    rcases h with h | h
    · left; rw [div_le_iff₀ a0]; linarith only [h]
    · right; rw [le_div_iff₀ a0]; exact h)
  have ph : 1 / 8 ≤ phi (x / a) := by linarith only [p2, p3]
  have e0 : 0 < a * phi (x / a) := by positivity
  have m := hE.2.2
  have m1 := (abs_le.1 m).1
  have b : a * phi (x / a) ≤ 151 := by norm_num at m1; linarith only [m1, h130, e0]
  refine ⟨b, m.trans (by norm_num; linarith only [b]), ?_⟩
  have q := mul_le_mul_of_nonneg_left p2 a0.le
  rw [show a * |x / a - 1| = |x - a| by rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0]; congr 1; field_simp] at q
  have q1 := mul_le_mul_of_nonneg_left p3 a0.le
  rw [show a * |x / a - 1| = |x - a| by rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0]; congr 1; field_simp] at q1
  rcases h with h | h
  · rw [abs_of_neg (by linarith only [h, x0, a0])] at q q1; linarith only [q, q1, b, h, a0]
  · rw [abs_of_pos (by linarith only [h, x0, a0])] at q q1; linarith only [q, q1, b, h, a0]

private theorem ee_low {a l : ℝ} (a8 : 8 ≤ a) (aM : a ≤ 2000) (h : a * phi l ≤ 151) : 1 / 2 ^ 250 ≤ ee a l := by
  have a0 : 0 < a := by linarith only [a8]
  have s1 : √(2 * Real.pi * a) ≤ 2 ^ 8 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_le_mul (by linarith only [Real.pi_lt_four] : 2 * Real.pi ≤ 8) aM a0.le (by norm_num)
    exact this.trans (by norm_num)
  have e1 : Real.exp 151 ≤ 2 ^ 242 := by
    have := pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) 151
    rw [← Real.exp_nat_mul] at this; norm_num at this ⊢; linarith only [this]
  have e2 : 1 / 2 ^ 242 ≤ Real.exp (-(a * phi l)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg h))
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) e1
  unfold ee
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  refine le_trans (mul_le_mul_of_nonneg_left s1 (by positivity)) (le_trans (by norm_num) e2)

/-- `D`, with no absolute part. -/
private theorem dF_far {K : Ker} (hK : KerOK K) {A E : Binary64} {x : ℝ} (fA : Fin64 A) (a8 : 8 ≤ val A) (aM : val A ≤ 2000) (x0 : 0 < x)
    (fE : Fin64 E) (hE : |val E - val A * phi (x / val A)| ≤ 1 / 2 ^ 38) (h151 : val A * phi (x / val A) ≤ 151) :
    Rt (1 / 2 ^ 30) 0 (dF K A E) (x * dens (val A) x / val A) ∧ x * dens (val A) x / val A ≤ 2 := by
  have a0 : 0 < val A := by linarith only [a8]
  have l0 : 0 < x / val A := by positivity
  have xl : val A * (x / val A) = x := by field_simp
  have h := dF_ok hK fA a8 (aM.trans (by norm_num)) l0 fE hE (by norm_num)
  obtain ⟨-, g2, g3⟩ := gOK a8
  have e : val A * (x / val A) * dens (val A) (val A * (x / val A)) / val A = ee (val A) (x / val A) * Real.exp (-lnG (val A)) := by
    rw [dens_eq a0 l0]; field_simp
  have lo := ee_low a8 aM h151
  have hi : ee (val A) (x / val A) ≤ 1 := by
    unfold ee
    have q1 : 1 ≤ √(2 * Real.pi * val A) := Real.one_le_sqrt.2 (by
      have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le a0.le
      linarith only [this, a8])
    exact (div_le_self (Real.exp_pos _).le q1).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg a0.le (phi_nonneg l0))))
  rw [e] at h
  rw [← xl, e]
  refine ⟨(h.low (by norm_num) ?_).mono (by norm_num) le_rfl, ?_⟩
  · refine le_trans ?_ (mul_le_mul lo g2 (by norm_num) (by linarith only [lo, (by positivity : (0 : ℝ) < 1 / 2 ^ 250)]))
    norm_num
  · refine (mul_le_mul hi g3 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- **The series**, `x ≤ a/2`. -/
theorem farP_ok {K : Ker} (hK : KerOK K) {A X E : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A)
    (x0 : 1 / 2 ^ 150 ≤ val X) (h : 2 * val X ≤ val A) (hE : Nr 57 E (val A * phi (val X / val A))) (h130 : val E ≤ 150) :
    Rt (49 / 10 ^ 10) 1 (dF K A E * serH A X) (igamma (val A) (val X)) := by
  have a0 : 0 < val A := by linarith only [a8]
  have xp : 0 < val X := lt_of_lt_of_le (by positivity) x0
  obtain ⟨b, eE, ax⟩ := far_small a8 xp (Or.inl h) hE h130
  obtain ⟨D, D2⟩ := dF_far hK fA a8 (by linarith only [ax, xp]) xp hE.1 eE b
  have S := serH_near fA fX a0 x0 ax
  have s1 := one_le_serT a0 xp.le 28
  have s2 := serT_le (B := 1) a0 xp.le (by linarith only [h, xp]) le_rfl 28
  have N := D.mul (nr_rt S (by linarith only [s1]) 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (D2.trans (by norm_num))
    (s2.trans (by norm_num)) (by norm_num)
  obtain ⟨n1, n2⟩ := ser_near a0 xp 28 (by push_cast; linarith only [h, xp])
  have P0 := igamma_pos a0 xp
  have t := term_le (B := 1 / 2) a0 xp.le (by linarith only [h]) (by norm_num) 28
  have r : val X ^ (28 + 1) / (ris (val A) 28 * (val A + (28 : ℕ) + 1 - val X)) ≤ 1 / 2 ^ 28 := by
    have rp := ris_pos a0 28
    have y0 : 0 < val A + (28 : ℕ) + 1 - val X := by push_cast; linarith only [h, xp]
    rw [pow_succ, mul_div_mul_comm]
    have : val X / (val A + (28 : ℕ) + 1 - val X) ≤ 1 := by rw [div_le_one y0]; push_cast; linarith only [h]
    refine (mul_le_mul t this (by positivity) (by norm_num)).trans (by norm_num)
  refine (N.near (d := 1 / 2 ^ 28) (by norm_num) (by norm_num) P0.le (by norm_num) ?_).mono (by norm_num) le_rfl
  have n3 := n2.trans (mul_le_mul_of_nonneg_right r P0.le)
  rw [abs_le]; constructor
  · linarith only [n3]
  · linarith only [n1, P0]

/-- **The fraction**, `x ≥ 2a`. -/
theorem farQ_ok {K : Ker} (hK : KerOK K) {A X E : Binary64} (nA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A)
    (h : 2 * val A ≤ val X) (hE : Nr 57 E (val A * phi (val X / val A))) (h130 : val E ≤ 150) :
    Rt (49 / 10 ^ 10) 2 (dF K A E * A * cfF 10 A X) (igammac (val A) (val X)) := by
  have a0 : 0 < val A := by linarith only [a8]
  have xp : 0 < val X := by linarith only [h, a0]
  obtain ⟨b, eE, ax⟩ := far_small a8 xp (Or.inr h) hE h130
  obtain ⟨D, D2⟩ := dF_far hK nA a8 (by linarith only [ax, xp]) xp hE.1 eE b
  have hxa : val A ≤ val X := by linarith only [h, a0]
  have F := cfF_near nA fX a0 hxa ax
  have g1 := (fA_grw a0 hxa 11).2.1
  have g2 := (fB_grw a0 hxa 11).2.1
  have hF := nr_rt F (by positivity) 1
  have Q0 := (igammac_pos a0 xp.le).le
  have n1 := (frac_near a0 hxa 12).trans (mul_le_mul_of_nonneg_right (frac12_far a8 h) Q0)
  have a2 : val A ≤ 2000 := by linarith only [ax, xp]
  have M := D.mul (nr_rt (Nr.exact nA a0.le 0) a0.le 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (D2.trans (by norm_num))
    (a2.trans (by norm_num)) (by norm_num)
  have d0 := D.2.1
  set d := val X * dens (val A) (val X) / val A with hd
  set R := fA (val A) (val X) 12 / fB (val A) (val X) 12
  have e : val X * dens (val A) (val X) * R = d * val A * R := by rw [hd]; field_simp
  have R1 : R ≤ 2 ^ 121 := (div_le_self (by linarith only [g1]) g2).trans (fA_le a0 hxa (by linarith only [ax, a0]) 11 (by norm_num))
  have N := M.mul hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((mul_le_mul D2 a2 a0.le (by norm_num)).trans (by norm_num))
    (R1.trans (by norm_num)) (by norm_num)
  rw [e] at n1
  exact (N.near (d := 1 / 10 ^ 13) (by norm_num) (by norm_num) Q0 (by norm_num) n1).mono (by norm_num) le_rfl

end Mathri.Special.GammaInc.F32
