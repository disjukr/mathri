/-
The value of the program below the transition keeps the promise (`expoV_ok`): `J` and `Y` for every order from 16 to `2^31`, their underflow and overflow.
-/
module

public import Mathri.Special.BesselN.F64.ExpVal
public import Mathri.Special.BesselN.F64.ExpForm
import Mathri.Special.BesselN.F64.ExpNear
import Mathri.Special.BesselN.F64.ExpFar
import Mathri.Special.BesselN.F64.Rnd
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Log2 Mathri.Special.F64 Mathri.F64 FloatLib.Floats Mathri.Special.BesselN.F64.ExpFit Mathri.Special.BesselN Mathri.Special.BesselJ
open Border (Ph)

set_option exponentiation.threshold 2000

private theorem l2 : (69314 / 100000 : ℝ) < Real.log 2 ∧ Real.log 2 < 69315 / 100000 :=
  ⟨by linarith only [Real.log_two_gt_d9], by linarith only [Real.log_two_lt_d9]⟩

private theorem k_of {k eh : ℝ} (h : |k - eh * 64 / Real.log 2| ≤ 51 / 100) : |k * Real.log 2 - eh * 64| ≤ 36 / 100 := by
  have p : 0 < Real.log 2 := by linarith only [l2.1]
  have a := mul_le_mul_of_nonneg_right h p.le
  rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, div_mul_cancel₀ _ p.ne'] at a
  linarith only [a, l2.2]

private theorem cam_bd (y : Bool) : 1 / 2 ≤ cam true ∧ cam y ≤ 1 := by
  obtain ⟨p0, p1⟩ : 3 < Real.pi ∧ Real.pi < 4 := ⟨Real.pi_gt_three, Real.pi_lt_four⟩
  constructor
  · rw [cam, ite_eq_left rfl]
    exact Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith only [p1])
  · cases y
    · simp only [cam, Bool.false_eq_true, ite_false]
      rw [div_le_one₀ (by positivity)]; exact Real.one_le_sqrt.2 (by linarith only [p0])
    · simp only [cam, ite_true]
      exact Real.sqrt_le_one.2 (by rw [div_le_one₀ (by positivity)]; linarith only [p0])

private theorem exp_two {q : ℕ} {t : ℝ} (h : (q : ℝ) * (69315 / 100000) ≤ t) : (2 : ℝ) ^ q ≤ Real.exp t := by
  have : (2 : ℝ) ^ q = Real.exp (q * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [this]
  exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left l2.2.le (Nat.cast_nonneg q)).trans h)

/-- Far: `J` is below the least double, `Y` beyond the greatest. -/
private theorem far_sz (y : Bool) {n : ℕ} (hn : 16 ≤ n) (n1 : n ≤ 2 ^ 31) {x : ℝ} (x0 : 0 < x) (h : n ^ 6 * 510 < Ph n x) (R : Rg n x) (hη : etL y ≤ etaE n x) :
    if y then yR n x ≤ -2 ^ (1024 : ℤ) else 0 ≤ jR n x ∧ jR n x ≤ 2 ^ (-1074 : ℤ) := by
  have s := form_sz y hn x0 h R
  have rp : 0 < rE n x := by linarith only [R.r0]
  obtain ⟨c1, c2⟩ := cam_bd y
  cases y with
  | false =>
    simp only [Bool.false_eq_true, ite_false, sgV, etL, one_mul, ampE] at s hη ⊢
    have a0 := aE_pos (-1) x0 R.xn
    have c0 : 0 < cam false := by simp only [cam, Bool.false_eq_true, ite_false]; positivity
    refine ⟨le_trans (by positivity) s.1, s.2.trans ?_⟩
    have q : √(1 / rE n x) ≤ 1 := Real.sqrt_le_one.2 (by rw [div_le_one₀ rp]; linarith only [R.r0])
    have e : Real.exp (-1 * etaE n x) ≤ 1 / 2 ^ 1080 := by
      rw [neg_one_mul, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (exp_two (by push_cast; linarith only [hη]))
    have a1 : aE (-1) n x ≤ 1 / 2 ^ 1080 := by
      rw [aE]; exact (mul_le_mul q e (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have := mul_le_mul c2 a1 a0.le (by norm_num)
    have t : 11 / 10 * (1 / 2 ^ 1080 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by norm_num
    linarith only [this, t]
  | true =>
    simp only [ite_true, sgV, etL, neg_neg, ampE] at s hη ⊢
    have q : 1 / 2 ^ 16 ≤ √(1 / rE n x) := by
      refine Real.le_sqrt_of_sq_le ?_
      have nr1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast n1
      rw [le_div_iff₀ rp]; linarith only [R.rn, nr1]
    have e : (2 : ℝ) ^ 1045 ≤ Real.exp (1 * etaE n x) := exp_two (by push_cast; linarith only [hη])
    have a1 := mul_le_mul q e (by positivity) (Real.sqrt_nonneg _)
    have a2 := mul_le_mul c1 a1 (by positivity) (le_trans (by norm_num) c1)
    rw [← aE] at a2
    have t : (2 : ℝ) ^ (1024 : ℤ) ≤ 9 / 10 * (1 / 2 * (1 / 2 ^ 16 * 2 ^ 1045)) := by norm_num
    linarith only [s.1, a2, t]

/-- The point where the program runs, in the region too. -/
private theorem x1_rg {n : ℕ} (hn : 16 ≤ n) {x : Binary64} (fx : Fin64 x) (xn : val x < n) (h : n ^ 6 * 510 < Ph n (val x)) :
    0 < val (x1V x) ∧ val (x1V x) < n ∧ n ^ 6 * 510 < Ph n (val (x1V x)) := by
  obtain ⟨-, z0, zz⟩ := x1_ok fx
  refine ⟨lt_of_lt_of_le (by positivity) z0, ?_⟩
  rcases zz with e | ⟨-, e⟩
  · rw [e]; exact ⟨xn, h⟩
  · rw [e]
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨lt_of_lt_of_le (by norm_num) this, ph_far hn⟩

/-- The cell of the program is one of the six. -/
theorem cell_lt (C : Certs) (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {n : ℕ} (hn : 16 ≤ n)
    (n1 : n ≤ 2 ^ 31) {m x : Binary64} (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (xn : val x < n) (h : n ^ 6 * 510 < Ph n (val x)) :
    cellN (geoV b m (x1V x)).g (geoV b m (x1V x)).u < 6 := by
  obtain ⟨zp, zn, hz⟩ := x1_rg hn fx xn h
  have Rz := rg hn n1 zp zn hz
  obtain ⟨hu, hw, hg, -⟩ := geo_ok b hI hn n1 fm vm (x1_ok fx).1 (x1_ok fx).2.1 Rz
  exact (form_ok C b false hn zp hz Rz hg hw hu).1

/-- **The program below the transition.** -/
theorem expoV_ok (C : Certs) (b y : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {n : ℕ} (hn : 16 ≤ n)
    (n1 : n ≤ 2 ^ 31) {m x : Binary64} (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x) (xn : val x < n) (h : n ^ 6 * 510 < Ph n (val x)) :
    F64.CondClose (expoV b y W m x) ((if y then yR else jR) n (val x)) |val x * deriv ((if y then yR else jR) n) (val x)| 0 := by
  have R := rg hn n1 x0 xn h
  have nr1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast n1
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have eL : etL y ≤ 760 ∧ 725 ≤ etL y := by cases y <;> norm_num [etL]
  -- the program runs at `z`
  obtain ⟨fz, z0, zz⟩ := x1_ok fx
  obtain ⟨zp, zn, hz⟩ := x1_rg hn fx xn h
  unfold expoV
  dsimp only
  generalize x1V x = z at *
  have Rz := rg hn n1 zp zn hz
  obtain ⟨hu, hw, hg, f1, f2, tl, he⟩ := geo_ok b hI hn n1 fm vm fz z0 Rz
  obtain ⟨-, fE, P, e, δ, κ, hP, e0, e4, δ0, δ1, κ0, hE, hf, hD, B⟩ := form_ok C b y hn zp hz Rz hg hw hu
  have r0 : 1 ≤ rE n (val z) := by linarith only [Rz.r0]
  have r1 := Rz.rn.trans nr1
  have η0 := Rz.η0
  have tl' := abs_le.1 tl
  have he' := abs_le.1 he
  by_cases c : etaE n (val x) < etL y
  · -- near
    have zx : z = x := by
      rcases zz with e | ⟨a, -⟩
      · exact e
      · linarith only [eta_far hn x0 a, c, eL.1]
    subst zx
    obtain ⟨g1, g2, w1, w2⟩ := cap_near y f1 f2 (by linarith only [tl'.1, he'.2, c, eL.1, r1, η0])
    have sσ : (if y then 1 else -1 : ℝ) = -sgV y := by cases y <;> simp [sgV]
    rw [sσ] at w1 w2
    have a1 : |val (ecV y (etaV b W m z)).1| ≤ 1000 := by
      rw [w1, abs_mul, abs_neg, sg_abs, one_mul, abs_le]; constructor <;> linarith only [tl'.1, tl'.2, he'.1, he'.2, c, eL.1, r1, η0]
    have a2 : |val (ecV y (etaV b W m z)).2| ≤ 1 / 2 ^ 12 := by
      rw [w2, abs_mul, abs_neg, sg_abs, one_mul]; linarith only [tl, c, eL.1, r1, η0]
    obtain ⟨s1, s2, k, a, d, Ev, T', kb, S⟩ := sum_ok b y hu r0 r1 g1 g2 a1 a2 e4 hP fE hE
    have kw := (kb_ok kb S.k1).1
    have k1 := abs_le.1 S.k1
    have N := near_ok S rfl r0 r1 e0 hP δ0 δ1 η0 (by linarith only [c, eL.1]) (by
      rw [w1, w2, ← mul_add, ← mul_sub, abs_mul, abs_neg, sg_abs, one_mul]; exact he) hf hD (B c.le)
    obtain ⟨n1', n2, n3⟩ := N
    have big : (5 : ℝ) ≤ 2 ^ 1000 := by norm_num
    obtain ⟨fa, va, -⟩ := op_add s1 s2 (S.A1.trans big)
    have n1'' := n1'.trans (mul_le_mul_of_nonneg_left (le_max_right ((1 / 2 ^ 53 * |(if y then yR else jR) n (val z)| + 1 / 2 ^ 53 * |val z * deriv ((if y then yR else jR) n) (val z)|) / 2) _) (by norm_num : (0 : ℝ) ≤ 99 / 100))
    have ko := abs_le.1 (k_of S.kd)
    have A0 := S.A0
    rw [w1] at ko
    have p2 : (0 : ℝ) < 1 / 2 ^ 19 := by positivity
    cases y with
    | false =>
      have k0 : k ≤ 0 := by
        by_contra q
        have q : (1 : ℝ) ≤ k := by exact_mod_cast (not_le.1 q : 0 < k)
        have := mul_le_mul_of_nonneg_right q (by linarith only [l2.1] : 0 ≤ Real.log 2)
        simp only [sgV, Bool.false_eq_true, ite_false] at ko
        linarith only [this, ko.2, l2.1, tl'.2, he'.1, r1, η0, c, eL.1]
      simp only [sgV, Bool.false_eq_true, ite_false, one_mul] at A0
      refine sc2_dn (by rw [kw]; omega) fa va (by omega) ?_ (S.A1.trans (by norm_num)) (abs_nonneg _) n1'' (.inl (by omega))
      rw [abs_of_pos (by linarith only [A0, p2])]
      exact le_trans (by norm_num) A0
    | true =>
      have k0 : 0 ≤ k := by
        by_contra q
        have q : (k : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt (not_le.1 q))
        have := mul_le_mul_of_nonneg_right q (by linarith only [l2.1] : 0 ≤ Real.log 2)
        simp only [sgV, ite_true, neg_neg, one_mul] at ko
        linarith only [this, ko.1, l2.1, tl'.2, he'.1, r1, η0, c, eL.1]
      simp only [sgV, ite_true, neg_one_mul] at A0 n3
      have kq : 0 ≤ k / 64 := by omega
      have pk : (1 : ℝ) ≤ 2 ^ (k / 64) := one_le_zpow₀ (by norm_num) kq
      refine sc2_up (by rw [kw]; omega) fa va (by omega) (S.A1.trans (by norm_num)) (abs_nonneg _) n1'' (.inl ?_) fun _ => ⟨?_, ?_⟩
      · have q1 := mul_le_mul_of_nonneg_right pk (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 20)
        have q2 : 9 / 10 * (1 / 2 ^ 20) ≤ κ * rE n (val z) * |(if true then yR else jR) n (val z)| := by
          refine mul_le_mul (κ0.trans (le_mul_of_one_le_right (by linarith only [κ0]) r0)) (by linarith only [q1, n2]) (by positivity) (mul_nonneg (by linarith only [κ0]) (by linarith only [r0]))
        refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left (q2.trans hD) (by positivity))
      · exact (le_neg_of_le_neg A0).trans (by norm_num)
      · refine (le_neg_of_le_neg (n2.trans n3.ge)).trans (neg_le_neg ?_)
        rw [zpow_sub₀ two_ne_zero, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by linarith only [pk])
  · -- far
    have c := not_lt.1 c
    have ηz : etL y ≤ etaE n (val z) := by
      rcases zz with rfl | ⟨-, e⟩
      · exact c
      · rw [e]; exact eL.1.trans (eta_far hn (by positivity) le_rfl)
    obtain ⟨g1, g2, ⟨E, E0, E1, w1⟩, w2⟩ := cap_far y f1 f2 (L := etL y - 1 / 1000) (t := 1 / 2 ^ 12) (by linarith only [eL.1]) (by linarith only [tl'.2, he'.1, ηz, eL.1, r1, η0]) (by positivity) fun q => by
      linarith only [tl, tl'.2, he'.1, q, r1, η0]
    have a1 : |val (ecV y (etaV b W m z)).1| ≤ 1000 := by
      rw [w1, abs_mul, show |(if y then 1 else -1 : ℝ)| = 1 by cases y <;> simp, one_mul, abs_of_nonneg (by linarith only [E0, eL.2])]; exact E1
    obtain ⟨s1, s2, k, a, d, Ev, T', kb, S⟩ := sum_ok b y hu r0 r1 g1 g2 a1 w2 e4 hP fE hE
    have kw := (kb_ok kb S.k1).1
    have k1 := abs_le.1 S.k1
    have big : (5 : ℝ) ≤ 2 ^ 1000 := by norm_num
    obtain ⟨fa, -, va⟩ := op_add s1 s2 (S.A1.trans big)
    have va := abs_le.1 va
    have A1 := S.A1
    have A1' := abs_le.1 A1
    have ko := abs_le.1 (k_of S.kd)
    rw [w1] at ko
    have A0 := S.A0
    have sz := far_sz y hn n1 x0 h R c
    have kp := fun h : (0 : ℝ) ≤ k => mul_le_mul_of_nonneg_left l2.2.le h
    have kn := fun h : (k : ℝ) ≤ 0 => mul_le_mul_of_nonpos_left l2.2.le h
    cases y with
    | false =>
      simp only [sgV, etL, Bool.false_eq_true, ite_false, one_mul] at A0 ko sz E0
      have kl : (k : ℝ) < -70100 := by
        by_contra q
        have q := mul_le_mul_of_nonneg_right (not_lt.1 q) (by linarith only [l2.1] : 0 ≤ Real.log 2)
        linarith only [q, ko.2, E0, l2.2]
      have kl : k < -70100 := by exact_mod_cast kl
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) A0)] at va
      have T' := (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)
      refine far_dn (by omega) fa ?_ (by linarith only [va.2, A1'.2, T]) sz.1 sz.2 (abs_nonneg _)
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 19) := by norm_num
      linarith only [va.1, A0, t]
    | true =>
      simp only [sgV, etL, ite_true, one_mul, neg_one_mul] at A0 ko sz E0
      have kl : 66900 < (k : ℝ) := by
        by_contra q
        have q := mul_le_mul_of_nonneg_right (not_lt.1 q) (by linarith only [l2.1] : 0 ≤ Real.log 2)
        linarith only [q, ko.1, E0, l2.2]
      have kl : 66900 < k := by exact_mod_cast kl
      rw [abs_of_neg (by linarith only [A0, show (0 : ℝ) < 1 / 2 ^ 19 by positivity])] at va
      refine far_up (by omega) (by omega) fa ?_ sz (abs_nonneg _)
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 19) := by norm_num
      have t' : -(1 / 2 * (1 / 2 ^ 19)) ≤ (-2 ^ (-20 : ℤ) : ℝ) := by norm_num
      refine le_trans ?_ t'
      linarith only [va.2, A0, t]

end Mathri.Special.BesselN.F64
