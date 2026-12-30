/-
The error of the series of `Mathri.Special.BetaincReg.F64.GamSer`: the sum of its steps from `l` on (`gs_near`).
-/
module

public import Mathri.Special.BetaincReg.F64.GamSer
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Special.BetaincReg

private theorem t1_scl (w : ℝ) (j : ℤ) : ∀ r : List ℤ, t1 Alg.re w (r.map (· * j)) = j * t1 Alg.re w r
  | [] => by simp [t1, tab, re_c]
  | [a] => by simp [t1, tab, re_c, mul_comm]
  | a :: c :: l => by
    have i := t1_scl w j (c :: l)
    simp only [t1, List.map_cons, tab, re_fo, re_add, re_mul, re_c] at i ⊢
    rw [i]; push_cast; ring

private theorem ser_deriv (w x : ℝ) : ∀ (L : List (List ℤ)) (j : ℕ), HasDerivAt (fun x => x ^ (2 * j + 2) * tab Alg.re (x ^ 2) (t1 Alg.re w) L)
    (2 * x ^ (2 * j + 1) * tab Alg.re (x ^ 2) (t1 Alg.re w) (sclT (j + 1) L)) x
  | [], j => by simpa [tab, re_c, sclT] using hasDerivAt_const x (0 : ℝ)
  | [a], j => by
    simp only [tab, sclT, t1_scl]
    refine ((hasDerivAt_pow (2 * j + 2) x).mul_const _).congr_deriv ?_
    push_cast; ring
  | a :: c :: l, j => by
    have i := ser_deriv w x (c :: l) (j + 1)
    have h := ((hasDerivAt_pow (2 * j + 2) x).mul_const (t1 Alg.re w a)).add i
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [tab, re_fo, re_add, re_mul, Pi.add_apply]; ring
    · simp only [sclT, tab, re_fo, re_add, re_mul, t1_scl]
      push_cast; ring

private theorem gsV_deriv (w x : ℝ) : HasDerivAt (gsV w) (2 * x * tab Alg.re (x ^ 2) (t1 Alg.re w) gsE / gsD) x := by
  have := (ser_deriv w x gsT 0).div_const (gsD : ℝ)
  rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, pow_one] at this
  exact this

/-- `log Γ(l + (1+B)/2) - log Γ(l + (1-B)/2) - B·log l` without its series. -/
noncomputable def gsF (B l : ℝ) : ℝ :=
  Real.log (Real.Gamma (l + (1 + B) / 2)) - Real.log (Real.Gamma (l + (1 - B) / 2)) - B * Real.log l - B * gsV (B ^ 2) (1 / l)

private noncomputable def ph (B x : ℝ) : ℝ :=
  Real.log (1 + (1 + B) / 2 * x) - Real.log (1 + (1 - B) / 2 * x) - B * Real.log (1 + x) - B * (gsV (B ^ 2) (x / (1 + x)) - gsV (B ^ 2) x)

private theorem ph_deriv {B x : ℝ} (B0 : 0 < B) (x0 : 0 ≤ x) (hq : 0 < 1 + (1 - B) / 2 * x) : HasDerivAt (ph B) (B * gsD1 (B ^ 2) x) x := by
  have hp : 0 < 1 + (1 + B) / 2 * x := by have := mul_nonneg B0.le x0; linarith only [this, hq]
  have hr : 0 < 1 + x := by linarith only [x0]
  have l1 : ∀ p : ℝ, HasDerivAt (fun x => 1 + p * x) p x := fun p => by simpa using ((hasDerivAt_id x).const_mul p).const_add 1
  have l2 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have d := (hasDerivAt_id x).div l2 hr.ne'
  have v := (gsV_deriv (B ^ 2) (x / (1 + x))).comp x d
  have h := ((((l1 ((1 + B) / 2)).log hp.ne').sub ((l1 ((1 - B) / 2)).log hq.ne')).sub ((l2.log hr.ne').const_mul B)).sub
    ((v.sub (gsV_deriv (B ^ 2) x)).const_mul B)
  refine h.congr_deriv ?_
  unfold gsD1
  have D0 : (gsD : ℝ) ≠ 0 := by norm_num [gsD]
  have e : 1 + x + (1 - B ^ 2) / 4 * x ^ 2 = (1 + (1 + B) / 2 * x) * (1 + (1 - B) / 2 * x) := by ring
  have e1 : (1 + B) / 2 / (1 + (1 + B) / 2 * x) - (1 - B) / 2 / (1 + (1 - B) / 2 * x) =
      B * (1 / ((1 + (1 + B) / 2 * x) * (1 + (1 - B) / 2 * x))) := by
    generalize ha : 1 + (1 + B) / 2 * x = a at *
    generalize hb : 1 + (1 - B) / 2 * x = b at *
    have a0 := hp.ne'
    have b0 := hq.ne'
    field_simp
    rw [← ha, ← hb]; ring
  rw [e, e1]
  simp only [id]
  have r0 := hr.ne'
  field_simp; ring

private theorem ph_le {B C X : ℝ} (B0 : 0 < B) (hq : 0 < 1 + (1 - B) / 2 * X) (H : ∀ x, 0 ≤ x → x ≤ X → |gsD1 (B ^ 2) x| ≤ C * gsD2 x)
    (X0 : 0 ≤ X) : |ph B X| ≤ B * C * (X ^ 34 - (X / (1 + X)) ^ 34) := by
  have q0 : ∀ x, 0 ≤ x → x ≤ X → 0 < 1 + (1 - B) / 2 * x := fun x h0 h1 => by
    rcases le_total 0 ((1 - B) / 2) with h | h
    · have := mul_nonneg h h0; linarith only [this]
    · have := mul_le_mul_of_nonpos_left h1 h; linarith only [this, hq]
  have dp : ∀ x, 0 ≤ x → HasDerivAt (fun x : ℝ => B * C * (x ^ 34 - (x / (1 + x)) ^ 34)) (B * (C * gsD2 x)) x := fun x x0 => by
    have hr : 0 < 1 + x := by linarith only [x0]
    have l2 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    refine (((hasDerivAt_pow 34 x).sub (((hasDerivAt_id x).div l2 hr.ne').pow 34)).const_mul (B * C)).congr_deriv ?_
    unfold gsD2
    have r0 := hr.ne'
    simp only [id, Pi.div_apply]
    rw [show (1 : ℝ) * (1 + x) - x * 1 = 1 by ring]
    generalize 1 + x = r at r0
    push_cast; rw [div_pow]
    field_simp
  have mono : ∀ σ : ℝ, |σ| = 1 → 0 ≤ B * C * (X ^ 34 - (X / (1 + X)) ^ 34) + σ * ph B X := fun σ hs => by
    have hd : ∀ x, 0 ≤ x → x ≤ X → HasDerivAt (fun x => B * C * (x ^ 34 - (x / (1 + x)) ^ 34) + σ * ph B x)
        (B * (C * gsD2 x) + σ * (B * gsD1 (B ^ 2) x)) x := fun x h0 h1 => (dp x h0).add ((ph_deriv B0 h0 (q0 x h0 h1)).const_mul σ)
    have m := monotoneOn_of_deriv_nonneg (convex_Icc 0 X) (f := fun x => B * C * (x ^ 34 - (x / (1 + x)) ^ 34) + σ * ph B x)
      (fun x hx => (hd x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hd x hx.1.le hx.2.le).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hd x hx.1.le hx.2.le).deriv]
        have k := H x hx.1.le hx.2.le
        have : |σ * gsD1 (B ^ 2) x| ≤ C * gsD2 x := by rw [abs_mul, hs, one_mul]; exact k
        have := mul_nonneg B0.le (by linarith only [(abs_le.1 this).1] : 0 ≤ C * gsD2 x + σ * gsD1 (B ^ 2) x)
        linarith only [this])
    have := m (Set.left_mem_Icc.2 X0) (Set.right_mem_Icc.2 X0) X0
    simpa [ph] using this
  rw [abs_le]
  constructor
  · linarith only [mono 1 (by simp)]
  · linarith only [mono (-1) (by simp)]

private theorem gsF_step {B l : ℝ} (B0 : 0 < B) (l0 : 0 < l) (hq : 0 < l + (1 - B) / 2) : gsF B (l + 1) - gsF B l = ph B (1 / l) := by
  have hp : 0 < l + (1 + B) / 2 := by linarith only [hq, B0]
  have g : ∀ z : ℝ, 0 < z → Real.log (Real.Gamma (z + 1)) = Real.log z + Real.log (Real.Gamma z) := fun z z0 => by
    rw [Real.Gamma_add_one z0.ne', Real.log_mul z0.ne' (Real.Gamma_pos_of_pos z0).ne']
  have k : ∀ p : ℝ, 0 < l + p → Real.log (1 + p * (1 / l)) = Real.log (l + p) - Real.log l := fun p h => by
    rw [← Real.log_div h.ne' l0.ne']; congr 1; field_simp
  have k1 : Real.log (1 + 1 / l) = Real.log (l + 1) - Real.log l := by
    have := k 1 (by linarith only [l0]); rwa [one_mul] at this
  have e : 1 / l / (1 + 1 / l) = 1 / (l + 1) := by field_simp
  unfold gsF ph
  rw [show l + 1 + (1 + B) / 2 = l + (1 + B) / 2 + 1 by ring, show l + 1 + (1 - B) / 2 = l + (1 - B) / 2 + 1 by ring, g _ hp, g _ hq,
    k _ hp, k _ hq, k1, e]
  ring

open Filter Topology in
private theorem lg_lim {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => Real.log (Real.Gamma (x + (n + 1 : ℕ))) - x * Real.log n - Real.log (n.factorial : ℝ)) atTop (𝓝 0) := by
  have h := (Real.BohrMollerup.tendsto_log_gamma hx).const_sub (Real.log (Real.Gamma x))
  rw [sub_self] at h
  have s : ∀ n : ℕ, Real.log (Real.Gamma (x + n)) = Real.log (Real.Gamma x) + ∑ m ∈ Finset.range n, Real.log (x + m) := fun n => by
    induction n with
    | zero => simp
    | succ n i =>
      have p : 0 < x + n := by positivity
      rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one p.ne', Real.log_mul p.ne' (Real.Gamma_pos_of_pos p).ne', i]
      ring
  refine h.congr fun n => ?_
  rw [s, Real.BohrMollerup.logGammaSeq]; ring

open Filter Topology in
private theorem gsF_lim {B l : ℝ} (B0 : 0 < B) (l0 : 0 < l) (hq : 0 < l + (1 - B) / 2) : Tendsto (fun n : ℕ => gsF B (l + n)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hp : 0 < l + (1 + B) / 2 := by linarith only [hq, B0]
  have a : Tendsto (fun n : ℕ => l + ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have b : Tendsto (fun n : ℕ => 1 / (l + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp a
  have c : Tendsto (fun n : ℕ => gsV (B ^ 2) (1 / (l + ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have := (gsV_deriv (B ^ 2) 0).continuousAt.tendsto.comp b
    rwa [show gsV (B ^ 2) 0 = 0 by simp [gsV]] at this
  have d : Tendsto (fun n : ℕ => Real.log (l + ((n + 1 : ℕ) : ℝ)) - Real.log n) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => (l + 1) / (n : ℝ) + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (l + 1)).add_const 1
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp q
    rw [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp, ← Real.log_div (by positivity) n0.ne']
    congr 1; push_cast; field_simp; ring
  have := (((lg_lim hp).sub (lg_lim hq)).sub (d.const_mul B)).sub (c.const_mul B)
  simp only [sub_zero, mul_zero] at this
  refine this.congr fun n => ?_
  unfold gsF
  rw [show l + ((n + 1 : ℕ) : ℝ) + (1 + B) / 2 = l + (1 + B) / 2 + ((n + 1 : ℕ) : ℝ) by ring,
    show l + ((n + 1 : ℕ) : ℝ) + (1 - B) / 2 = l + (1 - B) / 2 + ((n + 1 : ℕ) : ℝ) by ring]
  ring

private theorem tele {a t : ℕ → ℝ} (ha : Filter.Tendsto a Filter.atTop (nhds 0)) (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (h : ∀ n, |a (n + 1) - a n| ≤ t n - t (n + 1)) : |a 0| ≤ t 0 := by
  have key : ∀ σ : ℝ, |σ| = 1 → 0 ≤ t 0 + σ * a 0 := fun σ hs => by
    have l := ht.add (ha.const_mul σ)
    rw [mul_zero, add_zero] at l
    have an : Antitone fun n : ℕ => t n + σ * a n := antitone_nat_of_succ_le fun n => by
      have : |σ * (a (n + 1) - a n)| ≤ t n - t (n + 1) := by rw [abs_mul, hs, one_mul]; exact h n
      linarith only [(abs_le.1 this).2]
    exact an.le_of_tendsto l 0
  rw [abs_le]
  constructor
  · linarith only [key 1 (by simp)]
  · linarith only [key (-1) (by simp)]

/-- The series is within `B·C/l^34`. -/
theorem gs_near {B C X l : ℝ} (B0 : 0 < B) (H : ∀ x, 0 ≤ x → x ≤ X → |gsD1 (B ^ 2) x| ≤ C * gsD2 x) (l0 : 0 < l) (hl : 1 / l ≤ X)
    (hq : 0 < l + (1 - B) / 2) : |gsF B l| ≤ B * C / l ^ 34 := by
  have st : ∀ n : ℕ, |gsF B (l + (n + 1 : ℕ)) - gsF B (l + n)| ≤ B * C / (l + n) ^ 34 - B * C / (l + (n + 1 : ℕ)) ^ 34 := fun n => by
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m0 : 0 < l + n := by linarith only [l0, n0]
    have hq' : 0 < l + n + (1 - B) / 2 := by linarith only [hq, n0]
    have hx : 1 / (l + n) ≤ X := (one_div_le_one_div_of_le l0 (by linarith only [n0])).trans hl
    rw [Nat.cast_succ, ← add_assoc, gsF_step B0 m0 hq']
    refine (ph_le B0 ?_ (fun x h0 h1 => H x h0 (h1.trans hx)) (by positivity)).trans (le_of_eq ?_)
    · have := div_pos hq' m0
      rwa [add_div, div_self m0.ne', div_eq_mul_one_div] at this
    · rw [show 1 / (l + n) / (1 + 1 / (l + n)) = 1 / (l + n + 1) by field_simp]
      rw [one_div_pow, one_div_pow, mul_sub, mul_one_div, mul_one_div]
  have a : Filter.Tendsto (fun n : ℕ => (l + (n : ℝ)) ^ 34) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).comp (Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have := tele (a := fun n => gsF B (l + n)) (t := fun n => B * C / (l + n) ^ 34) (gsF_lim B0 l0 hq) (a.const_div_atTop _) st
  simpa only [Nat.cast_zero, add_zero] using this

end Mathri.Special.BetaincReg.F64
