/-
The kernel of `cotpif` in binary64, in round-to-nearest, with FMA or without: for `0 < |t| < 1/2`, `t` of 24 bits,

    kV b t = ((1/4 - z)·Q(z))/t,  z = t²,

is within `2^-26` of `cot(πt)`, relatively (`kV_err`). The square is exact and so is, near the zeros `±1/2`, the
difference; `kV (±1/2) = ±0`.
-/
module

public import Mathri.F64.MulAdd
public import Mathri.Special.Cotpi.Data
public import Mathri.Special.Cotpi.Spec
import Mathri.Special.Cotpi.Real
import Mathri.Complex.Err
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Cotpi.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Cotpi.Data

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- `Q(z)`, by Estrin's scheme. -/
def pQ (b : Bool) (z : Binary64) : Binary64 :=
  ma b (z * z * (z * z)) (ma b (z * z) (ma b (d64 wQ7) z (d64 wQ6)) (ma b (d64 wQ5) z (d64 wQ4)))
    (ma b (z * z) (ma b (d64 wQ3) z (d64 wQ2)) (ma b (d64 wQ1) z (d64 wQ0)))

/-- The kernel. -/
def kV (b : Bool) (t : Binary64) : Binary64 := (d64 wQu - t * t) * pQ b (t * t) / t

/-- `kV` in the context `[t, …]`. -/
def kIR {Γ : List Ty} (b : Bool) : Exp (.f64 :: Γ) .f64 :=
  .let_ "z" (.mul64 (v# 0) (v# 0))
  -- [z2, z, t, …]
  (.let_ "z2" (.mul64 (v# 0) (v# 0))
  (.let_ "q" (maIR b (.mul64 (v# 0) (v# 0))
      (maIR b (v# 0) (maIR b (.f64 wQ7) (v# 1) (.f64 wQ6)) (maIR b (.f64 wQ5) (v# 1) (.f64 wQ4)))
      (maIR b (v# 0) (maIR b (.f64 wQ3) (v# 1) (.f64 wQ2)) (maIR b (.f64 wQ1) (v# 1) (.f64 wQ0))))
    (.div64 (.mul64 (.sub64 (.f64 wQu) (v# 2)) (v# 0)) (v# 3))))

theorem kIR_eval {Γ : List Ty} (b : Bool) (t : Binary64) (ρ : Env Γ) :
    (kIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = kV b t := by
  cases b <;> rfl

private theorem coef {w : ℕ} {q : ℚ} (h : decodes w q = true) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  exact_mod_cast hB

/-- The roundings of `Q`. -/
private theorem pQ_err (b : Bool) {z : Binary64} (fz : Fin64 z) (h0 : |val z| ≤ 1 / 4) :
    Fin64 (pQ b z) ∧ |val (pQ b z) - polyQ (val z)| ≤ 1 / 2 ^ 47 := by
  obtain ⟨f0, e0, b0⟩ := coef qQ0_ok (13 / 10) (by unfold qQ0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef qQ1_ok 1 (by unfold qQ1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef qQ2_ok 1 (by unfold qQ2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef qQ3_ok 1 (by unfold qQ3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef qQ4_ok 1 (by unfold qQ4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef qQ5_ok (11 / 10) (by unfold qQ5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef qQ6_ok (1 / 10) (by unfold qQ6; norm_num [abs_le])
  obtain ⟨f7, e7, b7⟩ := coef qQ7_ok 3 (by unfold qQ7; norm_num [abs_le])
  push_cast at b0 b1 b2 b3 b4 b5 b6 b7
  have ez : |val z - val z| ≤ 0 := by simp
  obtain ⟨g2, h2, -⟩ := rn_mul fz fz h0 h0 (by norm_num)
  have k2 : |val z * val z| ≤ 1 / 16 := (pm h0 h0).trans (by norm_num)
  have h2' : |val (z * z) - val z * val z| ≤ 1 / 2 ^ 56 := by
    have := mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ u)
    exact h2.trans ((add_le_add_left this _).trans (by norm_num [u, η]))
  have hzz : |val (z * z)| ≤ 1 / 16 + 1 / 2 ^ 56 := (abs_le_of_sub h2').trans (add_le_add_left k2 _)
  obtain ⟨g4, h4, -⟩ := rn_mul g2 g2 hzz hzz (by norm_num)
  have k4 : |val z * val z * (val z * val z)| ≤ 1 / 256 := (pm k2 k2).trans (by norm_num)
  have h4' : |val (z * z * (z * z)) - val z * val z * (val z * val z)| ≤ 1 / 2 ^ 57 := by
    rw [show val (z * z * (z * z)) - val z * val z * (val z * val z) =
      (val (z * z * (z * z)) - val (z * z) * val (z * z)) +
      ((val (z * z) - val z * val z) * (val (z * z) - val z * val z) +
        2 * (val z * val z * (val (z * z) - val z * val z))) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h4 (abs_add_le _ _)).trans ?_)
    rw [abs_mul 2]
    have k1 := mul_le_mul_of_nonneg_left (pm hzz hzz) (by norm_num [u] : (0 : ℝ) ≤ u)
    exact (add_le_add (add_le_add_left k1 _) (add_le_add (pm h2' h2')
      (mul_le_mul_of_nonneg_left (pm k2 h2') (abs_nonneg _)))).trans (by norm_num [u, η])
  unfold pQ
  obtain ⟨p1, q1⟩ := maE b f1 fz f0 e1 ez e0 b1 h0 b0 (by norm_num)
  replace q1 := q1.trans (show _ ≤ (1 : ℝ) / 2 ^ 50 by norm_num)
  have r1 := (abs_add_le _ _).trans ((add_le_add (pm b1 h0) b0).trans (show _ ≤ (8 / 5 : ℝ) by norm_num))
  obtain ⟨p3, q3⟩ := maE b f3 fz f2 e3 ez e2 b3 h0 b2 (by norm_num)
  replace q3 := q3.trans (show _ ≤ (1 : ℝ) / 2 ^ 50 by norm_num)
  have r3 := (abs_add_le _ _).trans ((add_le_add (pm b3 h0) b2).trans (show _ ≤ (5 / 4 : ℝ) by norm_num))
  obtain ⟨p5, q5⟩ := maE b f5 fz f4 e5 ez e4 b5 h0 b4 (by norm_num)
  replace q5 := q5.trans (show _ ≤ (1 : ℝ) / 2 ^ 50 by norm_num)
  have r5 := (abs_add_le _ _).trans ((add_le_add (pm b5 h0) b4).trans (show _ ≤ (13 / 10 : ℝ) by norm_num))
  obtain ⟨p7, q7⟩ := maE b f7 fz f6 e7 ez e6 b7 h0 b6 (by norm_num)
  replace q7 := q7.trans (show _ ≤ (1 : ℝ) / 2 ^ 50 by norm_num)
  have r7 := (abs_add_le _ _).trans ((add_le_add (pm b7 h0) b6).trans (show _ ≤ (1 : ℝ) by norm_num))
  obtain ⟨p8, q8⟩ := maE b g2 p7 p5 h2' q7 q5 k2 r7 r5 (by norm_num)
  replace q8 := q8.trans (show _ ≤ (1 : ℝ) / 2 ^ 49 by norm_num)
  have r8 := (abs_add_le _ _).trans ((add_le_add (pm k2 r7) r5).trans (show _ ≤ (14 / 10 : ℝ) by norm_num))
  obtain ⟨p9, q9⟩ := maE b g2 p3 p1 h2' q3 q1 k2 r3 r1 (by norm_num)
  replace q9 := q9.trans (show _ ≤ (1 : ℝ) / 2 ^ 49 by norm_num)
  have r9 := (abs_add_le _ _).trans ((add_le_add (pm k2 r3) r1).trans (show _ ≤ (17 / 10 : ℝ) by norm_num))
  obtain ⟨p10, q10⟩ := maE b g4 p8 p9 h4' q8 q9 k4 r8 r9 (by norm_num)
  refine ⟨p10, ?_⟩
  rw [show polyQ (val z) = val z * val z * (val z * val z) * (val z * val z * ((qQ7 : ℝ) * val z + qQ6) +
      ((qQ5 : ℝ) * val z + qQ4)) + (val z * val z * ((qQ3 : ℝ) * val z + qQ2) + ((qQ1 : ℝ) * val z + qQ0)) by
    unfold polyQ; ring]
  exact q10.trans (by norm_num)

private theorem qu_spec : Fin64 (d64 wQu) ∧ val (d64 wQu) = 1 / 4 := by
  obtain ⟨f, v⟩ := of_decodes qQu_ok
  refine ⟨f, ?_⟩
  rw [v]; unfold qQu; norm_num

/-- What the reduction gives: a number of 24 bits. -/
def B24 (T : ℝ) : Prop := ∃ m e : ℤ, T = m * 2 ^ e ∧ |m| ≤ 2 ^ 24 ∧ -149 ≤ e

/-- The square is exact. -/
private theorem sq_ex {t : Binary64} (ft : Fin64 t) (hb : B24 (val t)) (h2 : |val t| ≤ 1 / 2) :
    Fin64 (t * t) ∧ val (t * t) = val t * val t := by
  obtain ⟨m, e, h, hm, he⟩ := hb
  have f : Fin64 (t * t) := mul_fin ft ft (big64 ((pm h2 h2).trans (by norm_num)))
  refine ⟨f, ?_⟩
  rw [mul_val f]
  refine roundAt_of_onGrid ?_
  rw [h, show (m : ℝ) * 2 ^ e * (m * 2 ^ e) = ((m * m : ℤ) : ℝ) * 2 ^ (e + e) by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  refine onGrid_of_int_le (m * m) (e + e) ?_ (by omega)
  rw [abs_mul]
  exact (mul_le_mul hm hm (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- `1/4 - t²` is not small. -/
private theorem gap {T : ℝ} (hb : B24 T) (h2 : |T| < 1 / 2) : 1 / 2 ^ 30 ≤ 1 / 4 - T * T := by
  rw [← abs_mul_abs_self]
  have h0 := abs_nonneg T
  rcases le_total |T| (1 / 4) with h | h
  · have := mul_le_mul h h h0 (by norm_num); norm_num at this ⊢; linarith only [this]
  · obtain ⟨m, e, hT, hm, he⟩ := hb
    have ha : |T| = ((|m| : ℤ) : ℝ) * 2 ^ e := by rw [hT, abs_mul, abs_of_pos (two_zpow_pos e), Int.cast_abs]
    have e0 : -26 ≤ e := by
      by_contra hc
      have : (2 : ℝ) ^ e ≤ 2 ^ (-27 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have k : ((|m| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm
      have := mul_le_mul k this (two_zpow_pos e).le (by norm_num)
      rw [← ha] at this; norm_num at this; linarith only [this, h]
    have e1 : e ≤ -1 := by
      by_contra hc
      have p1 : (1 : ℝ) ≤ 2 ^ e := one_le_zpow₀ (by norm_num) (by omega)
      have m0 : |m| ≠ 0 := fun hz => by rw [ha, hz] at h; norm_num at h
      have k : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs (abs_ne_zero.1 m0)
      have := mul_le_mul k p1 (by norm_num) (by linarith only [k])
      rw [← ha] at this; linarith only [this, h2]
    -- `|T|` is a multiple of `2^-26` below `1/2`
    obtain ⟨j, hj⟩ : ∃ j : ℕ, e = -26 + j := ⟨(e + 26).toNat, by omega⟩
    have hq : |T| = ((|m| * 2 ^ j : ℤ) : ℝ) / 2 ^ 26 := by
      rw [ha, hj, zpow_add₀ (by norm_num), zpow_natCast]; push_cast
      rw [show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num]; ring
    have hN : |m| * 2 ^ j < (2 ^ 25 : ℤ) := by
      have : ((|m| * 2 ^ j : ℤ) : ℝ) < ((2 ^ 25 : ℤ) : ℝ) := by
        rw [hq] at h2; push_cast at h2 ⊢; norm_num at h2 ⊢; linarith only [h2]
      exact_mod_cast this
    have hN' : ((|m| * 2 ^ j : ℤ) : ℝ) ≤ 2 ^ 25 - 1 := by
      have : |m| * 2 ^ j ≤ (2 ^ 25 - 1 : ℤ) := by omega
      exact_mod_cast this
    have hT2 : |T| ≤ 1 / 2 - 1 / 2 ^ 26 := by
      rw [hq]; generalize ((|m| * 2 ^ j : ℤ) : ℝ) = N at *; norm_num at hN' ⊢; linarith only [hN']
    have := mul_le_mul hT2 hT2 h0 (by norm_num)
    norm_num at this ⊢; linarith only [this]

/-- **The kernel.** -/
theorem kV_err (b : Bool) {t : Binary64} (ft : Fin64 t) (hb : B24 (val t)) (h0 : val t ≠ 0)
    (h2 : |val t| < 1 / 2) :
    Fin64 (kV b t) ∧ |val (kV b t) - cotpiR (val t)| ≤ 2 ^ (-26 : ℤ) * |cotpiR (val t)| := by
  obtain ⟨fz, vz⟩ := sq_ex ft hb h2.le
  have g := gap hb h2
  obtain ⟨f4, v4⟩ := qu_spec
  have z0 := mul_self_nonneg (val t)
  have z1 : val t * val t ≤ 1 / 4 := by linarith only [g, show (0 : ℝ) < 1 / 2 ^ 30 by norm_num]
  obtain ⟨fQ, eQ⟩ := pQ_err b fz (by rw [vz, abs_of_nonneg z0]; exact z1)
  rw [vz] at eQ
  obtain ⟨q0, q1⟩ := polyQ_range z0 z1
  have rQ : Mathri.Complex.Rel (pQ b (t * t)) (polyQ (val t * val t)) (1 / 2 ^ 47) :=
    ⟨fQ, eQ.trans (by rw [abs_of_nonneg (by linarith only [q0])]; norm_num; linarith only [q0])⟩
  have hd : |val (d64 wQu) - val (t * t)| ≤ 1 := by
    rw [v4, vz, abs_of_nonneg (by linarith only [z1])]; linarith only [z0]
  obtain ⟨fn, vn⟩ := sub_ok f4 fz (hd.trans (by norm_num))
  have small : ∀ {v : ℝ}, 1 / 2 ^ 40 ≤ v → (2 : ℝ) ^ (-1021 : ℤ) ≤ v := fun h =>
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1021 : ℤ) ≤ -40)).trans (by norm_num)).trans h
  have rn : Mathri.Complex.Rel (d64 wQu - t * t) (1 / 4 - val t * val t) (1 / 2 ^ 53) := by
    refine ⟨fn, ?_⟩
    rw [vn, v4, vz]
    have := Mathri.Complex.rn_rel (v := 1 / 4 - val t * val t) (by
      rw [abs_of_nonneg (by linarith only [z1])]
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -30)).trans (le_trans (by norm_num) g))
    rwa [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have big : (2 : ℝ) ^ 160 ≤ 2 ^ (1022 : ℤ) := by
    rw [show (2 : ℝ) ^ 160 = 2 ^ (160 : ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have bP0 : 1 / 2 ^ 30 ≤ (1 / 4 - val t * val t) * polyQ (val t * val t) := by
    have := mul_le_mul g q0 (by norm_num) (by linarith only [z1]); linarith only [this]
  have bP1 : (1 / 4 - val t * val t) * polyQ (val t * val t) ≤ 1 := by
    have := mul_le_mul (show 1 / 4 - val t * val t ≤ 1 / 4 by linarith only [z0]) q1 (by linarith only [q0]) (by norm_num)
    norm_num at this; linarith only [this]
  have rP := rn.mul rQ (l := 1 / 2 ^ 46) (by norm_num) (by norm_num)
    (.inr ⟨by rw [abs_of_nonneg (le_trans (by norm_num) bP0)]; exact small (le_trans (by norm_num) bP0),
      by rw [abs_of_nonneg (le_trans (by norm_num) bP0)]; exact bP1.trans ((by norm_num : (1 : ℝ) ≤ 2 ^ 160).trans big)⟩)
    (by norm_num)
  have t0 := abs_pos.2 h0
  have t1 : 1 / 2 ^ 149 ≤ |val t| := by
    obtain ⟨m, e, hT, -, he⟩ := hb
    have m0 : m ≠ 0 := fun hz => h0 (by rw [hT, hz]; simp)
    have k : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m0
    have h3 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    rw [hT, abs_mul, abs_of_pos (two_zpow_pos e)]
    have := mul_le_mul k h3 (by positivity) (abs_nonneg _)
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; linarith only [this]
  set P := (1 / 4 - val t * val t) * polyQ (val t * val t) with hP
  have aV : |P / val t| = P / |val t| := by rw [abs_div, abs_of_nonneg (le_trans (by norm_num) bP0)]
  have rV := rP.div (Mathri.Complex.Rel.exact ft) (l := 1 / 2 ^ 45) h0 (by norm_num) (by norm_num)
    (.inr ⟨by
        rw [aV]; refine small ?_
        rw [le_div_iff₀ t0]; norm_num at bP0 ⊢; linarith only [bP0, h2], by
        rw [aV]; refine le_trans ?_ big
        rw [div_le_iff₀ t0]
        have := mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 2 ^ 160)
        have e : (1 : ℝ) ≤ 2 ^ 160 * (1 / 2 ^ 149) := by norm_num
        linarith only [this, e, bP1]⟩)
    (by norm_num)
  refine ⟨rV.1, ?_⟩
  have c := polyQ_cot h0 h2
  rw [sq, ← hP] at c
  have r := rV.2
  change |val (kV b t) - _| ≤ _ at r
  have s1 := abs_sub_le (val (kV b t)) (P / val t) (cotpiR (val t))
  have s2 := abs_sub_abs_le_abs_sub (P / val t) (cotpiR (val t))
  have s3 := abs_nonneg (cotpiR (val t))
  rw [show (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 by norm_num]
  norm_num at c r ⊢
  linarith only [c, r, s1, s2, s3]

end Mathri.Special.Cotpi.F32
