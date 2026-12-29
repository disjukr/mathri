/-
`e^(±E)` as the programs compute it (`ex_ok`): with a relative error of at most about `gapE`, or both the exponent and the computed value
beyond `±299`.
-/
module

public import Mathri.Special.BesselV.F32.PreSpec
public import Mathri.Special.BesselV.Gap
public import Mathri.Special.BesselV.F32.ExSpec
import Mathri.F64.Err
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {a x : Binary64}

theorem aE_bd (h : Ar a x) : |aE (val a) (val x)| ≤ 2 ^ 137 ∧ aE (val a) (val x) ≤ aR (val a) (val x) := by
  obtain ⟨b1, b2⟩ := aR_bd h
  have a0 := h.a0
  have xp := h.xp
  have q1 : 1 ≤ (val a + 1 / 2 + aR (val a) (val x)) / val x := by
    rw [le_div_iff₀ xp]; linarith only [x_le_aR (val a) (val x), a0]
  have q2 : (val a + 1 / 2 + aR (val a) (val x)) / val x ≤ 2 ^ 280 := by
    rw [div_le_iff₀ xp]
    have := mul_le_mul_of_nonneg_left h.x0 (by positivity : (0 : ℝ) ≤ 2 ^ 280)
    rw [show (2 : ℝ) ^ 280 * (1 / 2 ^ 149) = 2 ^ 131 by rw [show (2 : ℝ) ^ 280 = 2 ^ 131 * 2 ^ 149 by rw [← pow_add]]; field_simp] at this
    linarith only [this, b2, h.a1]
  have l0 := Real.log_nonneg q1
  have l1 : Real.log ((val a + 1 / 2 + aR (val a) (val x)) / val x) ≤ 200 := by
    refine (Real.log_le_log (by positivity) q2).trans ?_
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith only [this]
  have m := mul_le_mul h.a1 l1 l0 (by positivity)
  have m0 := mul_nonneg a0 l0
  unfold aE
  exact ⟨abs_le.2 ⟨by linarith only [m, b1], by linarith only [m0, b2]⟩, by linarith only [m0]⟩

private theorem c300 : Fin64 (f64w 0x4072c00000000000) ∧ val (f64w 0x4072c00000000000) = 300 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4072c00000000000) (q := 300) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem cm300 : Fin64 (f64w 0xc072c00000000000) ∧ val (f64w 0xc072c00000000000) = -300 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xc072c00000000000) (q := -300) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem c54 : Fin64 (f64w 0x4350000000000000) ∧ val (f64w 0x4350000000000000) = 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4350000000000000) (q := 2 ^ 54) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem c50 : Fin64 (f64w 0x3cd0000000000000) ∧ val (f64w 0x3cd0000000000000) = 1 / 2 ^ 50 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3cd0000000000000) (q := 1 / 2 ^ 50) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem c0 : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

theorem hiF_ok {v : Binary64} (fv : Fin64 v) : Fin64 (hiF v) ∧ val (hiF v) = min (val v) 300 := by
  unfold hiF
  by_cases h : v < f64w 0x4072c00000000000
  · rw [ite_eq_left h]
    rw [lt_iff fv c300.1, c300.2] at h
    exact ⟨fv, (min_eq_left h.le).symm⟩
  · rw [ite_eq_right h]
    rw [lt_iff fv c300.1, c300.2, not_lt] at h
    exact ⟨c300.1, by rw [c300.2, min_eq_right h]⟩

theorem clF_ok {v : Binary64} (fv : Fin64 v) : Fin64 (clF v) ∧ val (clF v) = max (min (val v) 300) (-300) := by
  obtain ⟨f, e⟩ := hiF_ok fv
  unfold clF
  by_cases h : f64w 0xc072c00000000000 < hiF v
  · rw [ite_eq_left h]
    rw [lt_iff cm300.1 f, cm300.2, e] at h
    exact ⟨f, by rw [e, max_eq_left h.le]⟩
  · rw [ite_eq_right h]
    rw [lt_iff cm300.1 f, cm300.2, e, not_lt] at h
    exact ⟨cm300.1, by rw [cm300.2, max_eq_right h]⟩

theorem bV_ok (fma : Bool) (h : Ar a x) : Fin64 (bV (rV fma a x)) ∧
    ((val (bV (rV fma a x)) = 0 ∧ aR (val a) (val x) ≤ 101 / 100 * 2 ^ 54) ∨ (99 / 100 * 2 ^ 54 ≤ aR (val a) (val x) ∧
      799 / 100 / 2 ^ 53 * aR (val a) (val x) ≤ val (bV (rV fma a x)) ∧ val (bV (rV fma a x)) ≤ 801 / 100 / 2 ^ 53 * aR (val a) (val x))) := by
  obtain ⟨fR, eR⟩ := rV_ok fma h
  obtain ⟨b1, b2⟩ := aR_bd h
  set R := aR (val a) (val x)
  have R0 : 0 < R := by linarith only [b1]
  have p := eR.pos R0 (by norm_num)
  unfold bV
  by_cases c : f64w 0x4350000000000000 < rV fma a x
  · rw [ite_eq_left c]
    rw [lt_iff c54.1 fR, c54.2] at c
    have hR : 99 / 100 * 2 ^ 54 ≤ R := by linarith only [c, p.2]
    obtain ⟨f, e⟩ := rl_mul fR c50.1 eR (by rw [c50.2]; exact Rl.refl _ : Rl _ (1 / 2 ^ 50) 0) (by norm_num) (by norm_num) (by norm_num)
      (mid_of (m := 1) (n := 129) (by linarith only [hR]) (by linarith only [b2]) (by norm_num) (by norm_num))
    have q := e.pos (by positivity) (by norm_num)
    exact ⟨f, .inr ⟨hR, by linarith only [q.1, R0], by linarith only [q.2, R0]⟩⟩
  · rw [ite_eq_right c]
    rw [lt_iff c54.1 fR, c54.2, not_lt] at c
    exact ⟨c0.1, .inl ⟨c0.2, by linarith only [c, p.1]⟩⟩

theorem ex_ok (fma n : Bool) (h : Ar a x) :
    let D := if n then -aE (val a) (val x) else aE (val a) (val x)
    let w := exV fma (clF ((if n then -eV fma a x (rV fma a x) else eV fma a x (rV fma a x)) - bV (rV fma a x)))
    Fin64 w ∧ Real.exp (-301) ≤ val w ∧ val w ≤ Real.exp 301 ∧
      (|val w - Real.exp D| ≤ (gapE (aR (val a) (val x)) (val a) * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 40) * Real.exp D ∨
        (300 ≤ D ∧ Real.exp 299 ≤ val w) ∨ (D ≤ -300 ∧ val w ≤ Real.exp (-299))) := by
  intro D w
  obtain ⟨fe, ee⟩ := eV_ok fma h
  obtain ⟨fb, eb⟩ := bV_ok fma h
  obtain ⟨b1, b2⟩ := aR_bd h
  have bd := (aE_bd h).1
  have aR' := (b_lt_aR (val a) h.xp).le
  have a0 := h.a0
  have hs : ∃ e : Binary64, Fin64 e ∧ (if n then -eV fma a x (rV fma a x) else eV fma a x (rV fma a x)) = e ∧
      |val e - D| ≤ (506 / 100 * aR (val a) (val x) + 219 / 100 * val a + 304 / 100 * |D|) / 2 ^ 53 ∧ |D| ≤ 2 ^ 137 := by
    cases n
    · exact ⟨_, fe, rfl, ee, bd⟩
    · refine ⟨_, neg_fin fe, rfl, ?_, by simp only [D, ite_true, abs_neg]; exact bd⟩
      simp only [D, ite_true, val_neg fe, abs_neg]
      rw [show ∀ p q : ℝ, -p - -q = -(p - q) from fun p q => by ring, abs_neg]; exact ee
  obtain ⟨e, f1, e1, d1, D1⟩ := hs
  simp only [w, e1]
  set R := aR (val a) (val x)
  have R0 : 0 < R := by linarith only [b1]
  set b := bV (rV fma a x)
  have hb0 : 0 ≤ val b := eb.elim (fun h => h.1.ge) fun h => le_trans (by positivity) h.2.1
  have hb1 : val b ≤ 801 / 100 / 2 ^ 53 * R := eb.elim (fun h => h.1.trans_le (by positivity)) fun h => h.2.2
  have t1 := abs_add_three D (val e - D) (-val b)
  rw [show D + (val e - D) + -val b = val e - val b by ring, abs_neg, abs_of_nonneg hb0] at t1
  have big : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact p2_le (by norm_num)
  have D0 := abs_nonneg D
  have f2 := sub_fin f1 fb (by linarith only [t1, D1, d1, hb1, b2, aR', big])
  have r2 := roundAt_err (val e - val b)
  rw [← sub_val f2, u_eq, show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl] at r2
  have e0 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 80 := i2_le (by norm_num)
  have t2 := abs_sub_le (val (e - b)) (val e - val b) (D - val b)
  rw [show val e - val b - (D - val b) = val e - D by ring, show val (e - b) - (D - val b) = val (e - b) + val b - D by ring] at t2
  have hc := clamp_gap (R := R) (a := val a) (D := D) (t := val (e - b)) (b := val b) a0 (by linarith only [aR']) (by
    linarith only [t2, r2, t1, d1, hb1, e0, b1, D0, aR', a0]) eb
  obtain ⟨f3, v3⟩ := clF_ok f2
  rw [← v3] at hc
  have c1 : |val (clF (e - b))| ≤ 300 := by
    rw [v3, abs_le]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩
  obtain ⟨f4, e4⟩ := exV_ok fma f3 (c1.trans (by norm_num))
  set c := val (clF (e - b))
  have C0 := Real.exp_pos c
  obtain ⟨s1, s2⟩ := abs_le.1 e4
  have p1 : Real.exp (-1) ≤ 1 / 2 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have mul1 : ∀ s, Real.exp (s - 1) ≤ 1 / 2 * Real.exp s := fun s => by
    rw [show s - 1 = -1 + s by ring, Real.exp_add]; exact mul_le_mul_of_nonneg_right p1 (Real.exp_pos s).le
  refine ⟨f4, ?_, ?_, ?_⟩
  · have m1 := mul1 (-300)
    have m := Real.exp_le_exp.2 (abs_le.1 c1).1
    rw [show (-300 : ℝ) - 1 = -301 by norm_num] at m1
    linarith only [s1, m1, m, C0]
  · have m1 := mul1 301
    have m := Real.exp_le_exp.2 ((abs_le.1 c1).2.trans (by norm_num : (300 : ℝ) ≤ 301 - 1))
    generalize Real.exp (301 - 1) = p at m1 m
    have p3 := Real.exp_pos 301
    linarith only [s2, m1, m, C0, p3]
  · refine hc.imp (fun hc => ?_) (.imp (fun hc => ⟨hc.1, ?_⟩) fun hc => ⟨hc.1, ?_⟩)
    · have t := abs_sub_le (val (exV fma (clF (e - b)))) (Real.exp c) (Real.exp D)
      have := (abs_le.1 hc).2
      have m := mul_le_mul_of_nonneg_left (by linarith only [this] : Real.exp c ≤ gapE R (val a) * Real.exp D + Real.exp D)
        (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44)
      have g0 : 0 ≤ gapE R (val a) * Real.exp D := (abs_nonneg _).trans hc
      have := Real.exp_pos D
      linarith only [t, m, hc, e4, g0, this]
    · have := mul1 300
      rw [show (300 : ℝ) - 1 = 299 by norm_num, ← hc.2] at this
      linarith only [this, s1, C0]
    · have := mul1 (-299)
      rw [show (-299 : ℝ) - 1 = -300 by norm_num, ← hc.2] at this
      linarith only [this, s2, C0]

end Mathri.Special.BesselV.F32
