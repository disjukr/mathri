/-
The end of `Mathri.Sinh.thCR`: given the sums `s + l` and `ch + cl` and the width's `W`, the
quotient and its test return NaN or `tanh x` rounded in the mode (`th_end`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhCrFn
public import Mathri.F64.Mode
import Mathri.Sinh.F64.AnyMode.TanhCrQuot
import Mathri.Sinh.F64.AnyMode.TanhCrReal
import Mathri.Expm1.F64.AnyMode.Poly
import Mathri.Expm1.F64.AnyMode.Ends
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (zwF zw_spec isRound_fin polyArm PolyOK poly_spec polyD expArm ArmOK expArm_spec
  armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)
open Mathri.Tan (qtDD)

set_option exponentiation.threshold 2000

theorem th_big : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem th_word {w : Nat} {q : ℚ} (h : decodes w q = true) :
    Fin64 (d64 w) ∧ val (d64 w) = q := of_decodes h

/-- The test on the quotient, given the two sums and their errors. -/
theorem th_end (m : Mode) {s l ch cl W x : Binary64} {sg : BitVec 64} {σ E F : ℝ}
    (fs : Fin64 s) (fl : Fin64 l) (fc : Fin64 ch) (fcl : Fin64 cl) (fW : Fin64 W)
    (hσ : |σ| = 1) (sgn : ∀ y : Binary64, Fin64 y → Fin64 (thSign sg y) ∧
      val (thSign sg y) = σ * val y)
    (htanh : Real.tanh (val x) = σ * (E / F))
    (hE : 1 / 2 ^ 60 ≤ E) (hEF : E ≤ F) (hF : 99 / 100 ≤ F) (hF8 : F ≤ 4)
    (hS : |val s + val l - E| ≤ val W) (hS' : |val s + val l - E| ≤ E / 2 ^ 40)
    (hC : |val ch + val cl - F| ≤ val W + 1 / 2 ^ 90)
    (hC' : |val ch + val cl - F| ≤ F / 2 ^ 40)
    (hch : |val ch - (val ch + val cl)| ≤ (val ch + val cl) / 2 ^ 10)
    (ls : |val l| ≤ |val s| / 4) (lc : |val cl| ≤ |val ch| / 4)
    (hW0 : 1 / 2 ^ 130 ≤ val W) (hW1 : val W ≤ 1) :
    thEnd m sg s l ch cl W = altNaN64 ∨
      IsRound m (Real.tanh (val x)) (thEnd m sg s l ch cl W) := by
  have E0 : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have F0 : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have h1 := abs_le.1 hS'
  have h2 := abs_le.1 hC'
  have S0 : 0 < val s + val l := by linarith only [h1.1, E0]
  have C0 : 0 < val ch + val cl := by linarith only [h2.1, F0]
  have C1 : 98 / 100 ≤ val ch + val cl := by linarith only [h2.1, hF]
  have C5 : val ch + val cl ≤ 5 := by linarith only [h2.2, hF8]
  obtain ⟨fq, ft, hqt, ht⟩ := qtDD_wide m fs fl fc fcl
    (by rw [abs_of_pos S0]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 70 ≤
      1 / 2 ^ 60 / 2) (by linarith only [h1.1, hE, E0]))
    (by rw [abs_of_pos S0]; linarith only [h1.2, hEF, hF8])
    (by rw [abs_of_pos C0]; exact le_trans (by norm_num) C1)
    (by rw [abs_of_pos C0]; linarith only [C5])
    ls lc
  set p := qtDD m s l ch cl with hp
  obtain ⟨fWw, vWw⟩ := th_word (w := wThW) (q := 9 / 8) (by decide +kernel)
  obtain ⟨fTF, vTF⟩ := th_word (w := wThF) (q := 1 / 2 ^ 80) (by decide +kernel)
  -- the roundings of the width, for `q` and `W` in range
  have rnd : ∀ z : ℝ, |Model.roundAt fmt z m - z| ≤
      1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
    intro z
    have := rndM (m := m) (r := Model.roundAt fmt z m) (z := z) rfl le_rfl
    refine this.trans (add_le_add (le_of_eq (by ring)) ?_)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `q` is small
  have qb : |val p.1| ≤ 8 := by
    have S8 : (val s + val l) / (val ch + val cl) ≤ 5 := by
      rw [div_le_iff₀ C0]
      linarith only [h1.2, hEF, hF8, C1, E0]
    have r0 : 0 < (val s + val l) / (val ch + val cl) := div_pos S0 C0
    rw [abs_of_pos r0] at hqt ht
    refine abs_le.2 ?_
    have a := abs_le.1 hqt
    have b := abs_le.1 ht
    constructor
    · linarith only [a.1, b.2, r0, S8]
    · linarith only [a.2, b.1, r0, S8]
  have hn : |val p.1 * val W + val W| ≤ 16 := by
    have : |val p.1 * val W| ≤ 8 * 1 := by
      rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hW0)]
      exact mul_le_mul qb hW1 (le_trans (by norm_num) hW0) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (le_trans (by norm_num) hW0)]
    linarith only [this, hW1]
  obtain ⟨fp, vp⟩ := fmaM_val m fq fW fW (hn.trans (le_trans (by norm_num) th_big))
  have ep := rnd (val p.1 * val W + val W)
  rw [← vp] at ep
  set pn := ExecFloat.Binary.fma p.1 W W m with hpn
  have hcv := abs_le.1 hch
  have ch0 : 97 / 100 ≤ val ch := by linarith only [hcv.1, C1, C5]
  have pb : |val pn| ≤ 17 := by
    have := abs_le_of_sub ep
    linarith only [this, hn, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 by norm_num]
  have hdz : |val pn / val ch| ≤ 18 := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) ch0),
      div_le_iff₀ (lt_of_lt_of_le (by norm_num) ch0)]
    linarith only [pb, ch0]
  have q0 : 1 / 2 ^ 70 ≤ val p.1 := by
    have h3 : 1 / 2 ^ 64 ≤ (val s + val l) / (val ch + val cl) := by
      rw [le_div_iff₀ C0]
      linarith only [h1.1, C5, hE, E0]
    have r0 : 0 < (val s + val l) / (val ch + val cl) := lt_of_lt_of_le (by positivity) h3
    rw [abs_of_pos r0] at hqt ht
    have a := abs_le.1 hqt
    have b := abs_le.1 ht
    linarith only [a.1, b.2, r0, h3]
  have nlo : 1 / 2 ^ 131 ≤ val pn := by
    have hqW : 0 ≤ val p.1 * val W :=
      mul_nonneg (le_trans (by norm_num) q0) (le_trans (by norm_num) hW0)
    have a := abs_le.1 ep
    rw [abs_of_nonneg (add_nonneg hqW (le_trans (by norm_num) hW0))] at a
    linarith only [a.1, hqW, hW0]
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val pn / val ch| := by
    have h3 : 1 / 2 ^ 135 ≤ val pn / val ch := by
      rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) ch0)]
      have h4 := abs_le.1 hch
      linarith only [h4.2, C5, nlo]
    refine le_trans ?_ (h3.trans (le_abs_self _))
    rw [show (1 : ℝ) / 2 ^ 135 = 2 ^ (-135 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, ed⟩ := divM_relErr m fp fc (ne_of_gt (lt_of_lt_of_le (by norm_num) ch0)) hlo
    (hdz.trans (le_trans (by norm_num) th_big))
  rw [show 2 * u = 1 / 4503599627370496 by rw [u_eq]; norm_num] at ed
  set d := ExecFloat.Binary.div pn ch m with hd
  have gz : |val p.1 * val (d64 wThF)| ≤ 1 := by
    rw [vTF, abs_mul]
    refine (mul_le_mul_of_nonneg_right qb (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg (by positivity)]; norm_num
  obtain ⟨fg, vg⟩ := mulM_spec m fq fTF (gz.trans (le_trans (by norm_num) th_big))
  have eg := rnd (val p.1 * val (d64 wThF))
  rw [← vg] at eg
  rw [vTF] at eg
  set g := ExecFloat.Binary.mul p.1 (d64 wThF) m with hg
  have db : |val d| ≤ 19 := by
    have := abs_le_of_sub ed
    linarith only [this, hdz]
  have gb : |val g| ≤ 2 := by
    have := abs_le_of_sub eg
    rw [vTF] at gz
    push_cast at this gz
    linarith only [this, gz, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 by norm_num]
  have wz : |val d * val (d64 wThW) + val g| ≤ 32 := by
    rw [vWw]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    linarith only [db, gb]
  obtain ⟨fw, vw⟩ := fmaM_val m fd fWw fg (wz.trans (le_trans (by norm_num) th_big))
  have ew := rnd (val d * val (d64 wThW) + val g)
  rw [← vw] at ew
  rw [vWw] at ew
  set w := ExecFloat.Binary.fma d (d64 wThW) g m with hw
  push_cast at eg ew
  obtain ⟨main, wb, qb2, tb, key⟩ := th_quot (S := val s + val l) (C := val ch + val cl)
    (E := E) (F := F) (W := val W) (ch := val ch) (q := val p.1) (t := val p.2) (p := val pn)
    (d := val d) (g := val g) (w := val w) hE hEF hF hF8 hS hS' hC hC' hch hqt ht ep ed eg ew
    hW0 hW1
  have key2 : thEnd m sg s l ch cl W = zwF m (thSign sg p.1) (thSign sg p.2) w id := rfl
  rw [key2]
  obtain ⟨f1, v1⟩ := sgn p.1 fq
  obtain ⟨f2, v2⟩ := sgn p.2 ft
  have ab : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσ, one_mul]
  have h80 : (8 : ℝ) ≤ 2 ^ 80 := by norm_num
  rcases zw_spec m (V := σ * (E / F))
      (δ := val W * (1 + E / F) / (val ch + val cl) + val p.1 / 2 ^ 88) id f1 f2 fw
      (by rw [v1, ab]; exact qb2.trans (le_trans (by norm_num) h80))
      (by rw [v2, ab]; exact tb.trans (le_trans (by norm_num) h80)) (wb.trans h80)
      (by rw [v1, v2, ← mul_add, ← mul_sub, ab]; exact main)
      (by rw [v2, ab]; exact key) with h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  · rw [e, htanh]
    refine Or.inr (isRound_fin fy vy ?_)
    rw [ab, abs_of_pos (div_pos E0 F0)]
    have h3 : 1 / 2 ^ 62 ≤ E / F := by
      rw [le_div_iff₀ F0]
      linarith only [hE, hF8]
    refine le_trans ?_ h3
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `tanh a = (e^(2a) - 1)/(e^(2a) + 1)`. -/
theorem tanh_expm1 (a : ℝ) :
    Real.tanh a = (Real.exp (2 * a) - 1) / (Real.exp (2 * a) + 1) := by
  have e : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [two_mul, Real.exp_add]
  have p := Real.exp_pos a
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e]
  field_simp

end Mathri.Sinh
