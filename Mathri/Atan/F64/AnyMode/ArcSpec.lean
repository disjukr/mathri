/-
**The specification of the binary64 `asin` and `acos` in every rounding mode**: `asinHL_spec` and
`acosHL_spec`, double-doubles within `11·2^-66` of the functions; `asinF`, `acosF` within an ulp,
and `asinCR`, `acosCR` rounded in the mode or NaN.
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F64.AnyMode.ArcFn
public import Mathri.Atan.F64.AnyMode.AcosFn
public import Mathri.Atan.F64.AnyMode.Spec
public import Mathri.F64.ModeOut
public import Mathri.Promise.Alt64
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.AnyMode.ArcRed
import Mathri.Atan.F64.SpecWord
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem ar_big : (64 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem ar_zero : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
  have := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `0 + 0` and `h + l`: exact. -/
theorem ar_comb0 (m : Mode) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (hh : |val h| ≤ 2) (hl : |val l| ≤ 2) :
    Fin64 (arComb m (d64 wZero64) (d64 wZero64) h l).1 ∧
      Fin64 (arComb m (d64 wZero64) (d64 wZero64) h l).2 ∧
      val (arComb m (d64 wZero64) (d64 wZero64) h l).1 = val h ∧
      val (arComb m (d64 wZero64) (d64 wZero64) h l).2 = val l := by
  obtain ⟨fz, vz⟩ := ar_zero
  have big := ar_big
  unfold arComb
  dsimp only
  generalize d64 wZero64 = z at *
  obtain ⟨fs, vs⟩ := addM_spec m fz fh (by rw [vz, zero_add]; linarith only [hh, big])
  rw [vz, zero_add, roundAtM_of_onGrid m (onGrid_val fh)] at vs
  generalize ExecFloat.Binary.add z h m = s at *
  have g1 : OnGrid (val z - val s) := by rw [vz, vs, zero_sub]; exact onGrid_neg (onGrid_val fh)
  obtain ⟨fd, vd⟩ := subM_exact m fz fs (by
    rw [vz, vs, zero_sub, abs_neg]; linarith only [hh, big]) g1
  rw [vz, vs, zero_sub] at vd
  generalize ExecFloat.Binary.sub z s m = d at *
  obtain ⟨fe, ve⟩ := addM_spec m fd fh (by
    rw [vd, neg_add_cancel, abs_zero]; linarith only [big])
  rw [vd, neg_add_cancel, roundAtM_of_onGrid m (by simpa using onGrid_int 0 (by norm_num))] at ve
  generalize ExecFloat.Binary.add d h m = e at *
  obtain ⟨fc, vc⟩ := addM_spec m fz fl (by rw [vz, zero_add]; linarith only [hl, big])
  rw [vz, zero_add, roundAtM_of_onGrid m (onGrid_val fl)] at vc
  generalize ExecFloat.Binary.add z l m = c at *
  obtain ⟨fr, vr⟩ := addM_spec m fe fc (by rw [ve, vc, zero_add]; linarith only [hl, big])
  rw [ve, vc, zero_add, roundAtM_of_onGrid m (onGrid_val fl)] at vr
  exact ⟨fs, fr, vs, vr⟩

/-- `Ch + Cl` with `3/2 ≤ Ch` plus a small `H + L`. -/
theorem ar_comb (m : Mode) {Ch Cl H L : Binary64} (fC : Fin64 Ch) (fD : Fin64 Cl)
    (fH : Fin64 H) (fL : Fin64 L) (C0 : 3 / 2 ≤ val Ch) (C1 : val Ch ≤ 4)
    (hD : |val Cl| ≤ 1 / 2 ^ 50) (hH : |val H| ≤ 1) (hL : |val L| ≤ 1 / 2 ^ 16) :
    Fin64 (arComb m Ch Cl H L).1 ∧ Fin64 (arComb m Ch Cl H L).2 ∧
      |val (arComb m Ch Cl H L).1 + val (arComb m Ch Cl H L).2 -
        (val Ch + val Cl + (val H + val L))| ≤ 9 / 2 ^ 70 ∧
      |val (arComb m Ch Cl H L).2| ≤ 1 / 2 ^ 15 := by
  have big := ar_big
  have Cp : 0 < val Ch := by linarith only [C0]
  have Cb : |val Ch| ≤ 4 := by rw [abs_of_pos Cp]; exact C1
  have sCH : |val Ch + val H| ≤ 5 := (abs_add_le _ _).trans (by linarith only [Cb, hH])
  unfold arComb
  dsimp only
  have r0 : |val Ch + val H| ≤ 2 ^ (1023 : ℤ) := by linarith only [sCH, big]
  obtain ⟨fs, es'⟩ := addM_err m fC fH r0
  have vs := (addM_spec m fC fH r0).2
  have es := am_weaken es'
  have gs : OnGrid (val Ch - val (ExecFloat.Binary.add Ch H m)) := by
    rw [vs]
    refine f2s_first_onGrid m (onGrid_val fC) (onGrid_val fH) ?_ ?_
    · rw [abs_of_pos Cp]; linarith only [hH, C0]
    · rw [abs_of_pos Cp]
      exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by linarith only [C0])
  generalize ExecFloat.Binary.add Ch H m = s at *
  have es2 : |val s - (val Ch + val H)| ≤ 1 / 2 ^ 49 := by linarith only [es, sCH]
  have bs : |val s| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val s) (val Ch + val H)
    linarith only [this, es2, sCH]
  obtain ⟨fd, vd⟩ := subM_exact m fC fs
    (((abs_sub _ _).trans (add_le_add Cb bs)).trans (le_trans (by norm_num) big)) gs
  generalize ExecFloat.Binary.sub Ch s m = d at *
  have dH : val d + val H = (val Ch + val H) - val s := by rw [vd]; ring
  have bdH : |val d + val H| ≤ 1 / 2 ^ 49 := by rw [dH, abs_sub_comm]; exact es2
  have bd : |val d| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val d) (-val H)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, bdH, hH]
  obtain ⟨fe, ee'⟩ := addM_err m fd fH
    (((abs_add_le _ _).trans (add_le_add bd hH)).trans (le_trans (by norm_num) big))
  have ee := am_weaken ee'
  generalize ExecFloat.Binary.add d H m = e at *
  have ee2 : |val e - (val d + val H)| ≤ 1 / 2 ^ 100 := by linarith only [ee, bdH]
  have be : |val e| ≤ 1 / 2 ^ 48 := by
    have := abs_sub_abs_le_abs_sub (val e) (val d + val H)
    linarith only [this, ee2, bdH]
  have sDL : |val Cl + val L| ≤ 1 / 2 ^ 16 + 1 / 2 ^ 50 :=
    (abs_add_le _ _).trans (by linarith only [hD, hL])
  obtain ⟨fc, ec'⟩ := addM_err m fD fL (sDL.trans (le_trans (by norm_num) big))
  have ec := am_weaken ec'
  generalize ExecFloat.Binary.add Cl L m = c at *
  have ec2 : |val c - (val Cl + val L)| ≤ 1 / 2 ^ 68 + 1 / 2 ^ 100 := by
    linarith only [ec, sDL]
  have bc : |val c| ≤ 1 / 2 ^ 16 + 1 / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val c) (val Cl + val L)
    linarith only [this, ec2, sDL]
  have sec : |val e + val c| ≤ 1 / 2 ^ 16 + 1 / 2 ^ 47 :=
    (abs_add_le _ _).trans (by linarith only [be, bc])
  obtain ⟨fr, er'⟩ := addM_err m fe fc (sec.trans (le_trans (by norm_num) big))
  have er := am_weaken er'
  generalize ExecFloat.Binary.add e c m = r at *
  have er2 : |val r - (val e + val c)| ≤ 1 / 2 ^ 68 + 1 / 2 ^ 98 := by linarith only [er, sec]
  refine ⟨fs, fr, ?_, ?_⟩
  · have a1 := abs_le.1 ee2
    have a2 := abs_le.1 ec2
    have a3 := abs_le.1 er2
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, vd]
  · have := abs_sub_abs_le_abs_sub (val r) (val e + val c)
    linarith only [this, er2, sec]

/-- `π/2` and `π` as double-doubles. -/
theorem ar_pi2 : Fin64 (d64 wPI2h) ∧ Fin64 (d64 wPI2l) ∧ 3 / 2 ≤ val (d64 wPI2h) ∧
    val (d64 wPI2h) ≤ 4 ∧ |val (d64 wPI2l)| ≤ 1 / 2 ^ 50 ∧
    |val (d64 wPI2h) + val (d64 wPI2l) - π / 2| ≤ 1 / 2 ^ 90 := by
  refine ⟨sp64_PI2h.1, sp64_PI2l.1, ?_, ?_, ?_, sp64_pi2.1⟩
  · rw [sp64_PI2h.2]; norm_num
  · rw [sp64_PI2h.2]; norm_num
  · rw [sp64_PI2l.2]; norm_num [abs_of_nonneg]

theorem ar_pi : Fin64 (d64 wPIh) ∧ Fin64 (d64 wPIl) ∧ 3 / 2 ≤ val (d64 wPIh) ∧
    val (d64 wPIh) ≤ 4 ∧ |val (d64 wPIl)| ≤ 1 / 2 ^ 50 ∧
    |val (d64 wPIh) + val (d64 wPIl) - π| ≤ 1 / 2 ^ 90 := by
  refine ⟨sp64_PIh.1, sp64_PIl.1, ?_, ?_, ?_, sp64_pi.1⟩
  · rw [sp64_PIh.2]; norm_num
  · rw [sp64_PIh.2]; norm_num
  · rw [sp64_PIl.2]; norm_num [abs_of_nonneg]

/-- What the reduction gives for `|x|`: `T = arctan Q` and how it stands to the arcs. -/
private theorem ar_red (m : Mode) {a : Binary64} (fa : Fin64 a) (a0 : 1 / 2 ^ 27 ≤ val a)
    (a1 : val a < 1) :
    ∃ T : ℝ, Fin64 (arK m a).1 ∧ Fin64 (arK m a).2 ∧
      |val (arK m a).1 + val (arK m a).2 - T| ≤ T * (33 / 32) / 2 ^ 63 ∧
      |val (arK m a).2| ≤ T * (33 / 32) / 2 ^ 16 ∧ |val (arK m a).1| ≤ 1 ∧
      |val (arK m a).2| ≤ 1 / 2 ^ 16 ∧ 1 / 2 ^ 33 ≤ T ∧
      ((bits64 a).toNat < wArMid → arcsin (val a) = T ∧ arccos (val a) = π / 2 - T ∧
        T ≤ π / 4) ∧
      (¬ (bits64 a).toNat < wArMid → arcsin (val a) = π / 2 - T ∧ arccos (val a) = T ∧
        T ≤ 82 / 100) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f1, f2, e, el, lo, c1, c2⟩ := arK_spec m fa a0 a1
  obtain ⟨T, hT⟩ : ∃ T, T = arctan (arQuot a) := ⟨_, rfl⟩
  rw [← hT] at e el lo
  have sq : val a ^ 2 = val a * val a := sq _
  have small : (bits64 a).toNat < wArMid → T ≤ π / 4 := fun h => by
    have := arctan_strictMono.monotone (c1 h).2
    rw [arctan_one] at this
    rw [hT]; exact this
  have large : ¬ (bits64 a).toNat < wArMid → T ≤ 82 / 100 := fun h => by
    have mono := arctan_strictMono.monotone (c2 h).2
    have d := Mathri.Real.abs_arctan_sub_le (a := 105 / 100) (b := 1) (by norm_num)
    rw [arctan_one] at d
    have d' := (abs_le.1 (d.trans (show |(105 / 100 : ℝ) - 1| / (1 + 105 / 100 * 1) ≤ 25 / 1000 by
      rw [abs_of_nonneg] <;> norm_num))).2
    rw [hT]; linarith only [mono, d', pi_lt_d4]
  have T1 : T ≤ 82 / 100 := by
    by_cases h : (bits64 a).toNat < wArMid
    · exact (small h).trans (by linarith only [pi_lt_d4])
    · exact large h
  have bl : |val (arK m a).2| ≤ 1 / 2 ^ 16 := el.trans (by linarith only [T1])
  have bh : |val (arK m a).1| ≤ 1 := by
    have h1 := abs_le.1 e
    have h2 := abs_le.1 bl
    have T0 : 0 ≤ T := le_trans (by positivity) lo
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, T1, T0]
  refine ⟨T, f1, f2, e, el, bh, bl, lo, fun h => ?_, fun h => ?_⟩
  · have eQ : arQuot a = val a / √(1 - val a ^ 2) := by
      unfold arQuot; rw [ite_eq_left h, sq]
    have s : arcsin (val a) = T := by
      rw [hT, eQ]; exact Mathri.Real.arcsin_eq_atan_div ap.le a1
    exact ⟨s, by rw [arccos_eq_pi_div_two_sub_arcsin, s], small h⟩
  · have eQ : arQuot a = √(1 - val a ^ 2) / val a := by
      unfold arQuot; rw [ite_eq_right h, sq]
    have s : arccos (val a) = T := by
      rw [hT, eQ]; exact Mathri.Real.arccos_eq_atan_div ap
    refine ⟨?_, s, large h⟩
    rw [← s, arccos_eq_pi_div_two_sub_arcsin]; ring

/-- The word of `|x|`, for `2^-27 ≤ |x|`. -/
private theorem ar_abs {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ Fin64 (d64 (absW x).toNat) ∧
      val (d64 (absW x).toNat) = |val x| := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h2 := abs_val_lt_of_word (x := x) (by omega)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 27 := by norm_num
    exact absurd (h2.trans h3) (not_lt.2 h0)
  obtain ⟨fa, -, va, vx⟩ := sp64_abs hx hn
  exact ⟨hn, fa, by rw [va, vx]⟩

private theorem ar_sgn {x r : Binary64} (hr : Fin64 r) :
    Fin64 (a64Sgn r x) ∧
      val (a64Sgn r x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * val r := by
  rw [sp64_sgn]
  split_ifs
  · exact ⟨hr, (one_mul _).symm⟩
  · exact ⟨neg_fin hr, by rw [val_neg hr, neg_one_mul]⟩

/-- `x ≤ arcsin x` on `[0, 1]`. -/
private theorem ar_le_arcsin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ arcsin t := by
  have s : sin (arcsin t) = t := sin_arcsin (by linarith only [h0]) h1
  have := sin_le (arcsin_nonneg.2 h0)
  rwa [s] at this

/-- **`(h, l)` of `arcsin`**, within `11·2^-66`, in every rounding mode. -/
theorem asinHL_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 27 ≤ |val x|)
    (h1 : |val x| < 1) :
    Fin64 (asinHL m x).1 ∧ Fin64 (asinHL m x).2 ∧
      |val (asinHL m x).1 + val (asinHL m x).2 - arcsin (val x)| ≤
        11 / 2 ^ 66 * |arcsin (val x)| ∧
      |val (asinHL m x).2| ≤ |arcsin (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ |arcsin (val x)| := by
  obtain ⟨hn, fa, va⟩ := ar_abs hx h0
  have vx := sp64_val_sign hx hn
  rw [← (sp64_abs hx hn).2.2.2] at vx
  unfold asinHL
  dsimp only
  generalize d64 (absW x).toNat = a at *
  rw [← va] at h0 h1 vx
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨T, f1, f2, e, el, bh, bl, T0, small, large⟩ := ar_red m fa h0 h1
  -- the arc of `|x|`
  obtain ⟨c, hc⟩ : ∃ c, c = (if (bits64 a).toNat < wArMid then
      arComb m (d64 wZero64) (d64 wZero64) (arK m a).1 (arK m a).2
    else arComb m (d64 wPI2h) (d64 wPI2l) (-(arK m a).1) (-(arK m a).2)) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨R, hR⟩ : ∃ R, R = arcsin (val a) := ⟨_, rfl⟩
  have Rlo : 1 / 2 ^ 27 ≤ R := by rw [hR]; exact h0.trans (ar_le_arcsin ap.le h1.le)
  have Rp : 0 < R := lt_of_lt_of_le (by positivity) Rlo
  have main : Fin64 c.1 ∧ Fin64 c.2 ∧ |val c.1 + val c.2 - R| ≤ 11 / 2 ^ 66 * R ∧
      |val c.2| ≤ R / 2 ^ 14 := by
    by_cases h : (bits64 a).toNat < wArMid
    · rw [ite_eq_left h] at hc
      obtain ⟨g1, g2, v1, v2⟩ := ar_comb0 m f1 f2 (bh.trans (by norm_num))
        (bl.trans (by norm_num))
      have ST : R = T := by rw [hR]; exact (small h).1
      rw [hc]
      refine ⟨g1, g2, ?_, ?_⟩
      · rw [v1, v2, ST]
        exact e.trans (by linarith only [T0])
      · rw [v2, ST]
        exact el.trans (by linarith only [T0])
    · rw [ite_eq_right h] at hc
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
      have nh := neg_fin f1
      have nl := neg_fin f2
      obtain ⟨g1, g2, g3, g4⟩ := ar_comb m p1 p2 nh nl p3 p4 p5 (by rwa [val_neg f1, abs_neg])
        (by rwa [val_neg f2, abs_neg])
      rw [val_neg f1, val_neg f2] at g3
      obtain ⟨s, -, T1⟩ := large h
      rw [← hR] at s
      have R75 : 75 / 100 ≤ R := by linarith only [s, T1, pi_gt_d4]
      have TR : T ≤ R * (1094 / 1000) := by linarith only [R75, T1, s, pi_gt_d4]
      rw [hc]
      refine ⟨g1, g2, ?_, g4.trans (by linarith only [R75])⟩
      have a1 := abs_le.1 g3
      have a2 := abs_le.1 e
      have a3 := abs_le.1 p6
      rw [abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, s, TR, R75]
  obtain ⟨g1, g2, g3, g4⟩ := main
  obtain ⟨s1, v1⟩ := ar_sgn (x := x) g1
  obtain ⟨s2, v2⟩ := ar_sgn (x := x) g2
  refine ⟨s1, s2, ?_⟩
  rw [v1, v2]
  obtain ⟨σ, hσ, hv⟩ : ∃ σ : ℝ,
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (1 : ℝ) else -1) = σ ∧
      val x = σ * val a := ⟨_, rfl, vx⟩
  rw [hσ]
  have σ1 : σ = 1 ∨ σ = -1 := by rw [← hσ]; split_ifs <;> simp
  have aR : arcsin (val x) = σ * R := by
    rw [hv, hR]
    rcases σ1 with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, arcsin_neg]
  have aσ : |σ| = 1 := by rcases σ1 with rfl | rfl <;> simp
  rw [aR, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_mul, aσ, one_mul, one_mul, one_mul,
    abs_of_pos Rp]
  exact ⟨g3, g4, le_trans (by norm_num) Rlo⟩

/-- `|arcsin t - t| ≤ 2|t|³` below `2^-27`. -/
private theorem ar_tiny_arcsin {t : ℝ} (h : |t| < 1 / 2 ^ 27) :
    |t - arcsin t| ≤ |t| / 2 ^ 53 ∧ |t| ≤ |arcsin t| := by
  have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 27 → y ≤ arcsin y ∧ arcsin y - y ≤ y / 2 ^ 53 := by
    intro y y0 y1
    have y2 : y ≤ 1 := y1.le.trans (by norm_num)
    have le := ar_le_arcsin y0 y2
    refine ⟨le, ?_⟩
    obtain ⟨s, hs⟩ : ∃ s, s = arcsin y := ⟨_, rfl⟩
    have sy : sin s = y := by rw [hs]; exact sin_arcsin (by linarith only [y0]) y2
    rw [← hs] at le ⊢
    have s0 : 0 ≤ s := by rw [hs]; exact arcsin_nonneg.2 y0
    have s1 : s ≤ 1 / 2 ^ 26 := by
      have m : y ≤ sin (1 / 2 ^ 26) := by
        have := Real.sin_ge_sub_cube (x := 1 / 2 ^ 26) (by positivity)
        exact y1.le.trans (le_trans (by norm_num) this)
      rw [hs]
      refine (arcsin_le_iff_le_sin ⟨by linarith only [y0], y2⟩ ⟨?_, ?_⟩).2 m
      · have := pi_pos
        linarith only [this, show (0 : ℝ) ≤ 1 / 2 ^ 26 by positivity]
      · have := pi_gt_three
        linarith only [this, show (1 : ℝ) / 2 ^ 26 ≤ 1 by norm_num]
    have c := Real.sin_ge_sub_cube s0
    rw [sy] at c
    have s2 : s * s ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) := mul_le_mul s1 s1 s0 (by positivity)
    have s3 : s ^ 3 ≤ 1 / 2 ^ 52 * s := by
      calc s ^ 3 = s * s * s := by ring
        _ ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) * s := mul_le_mul_of_nonneg_right s2 s0
        _ = _ := by ring
    linarith only [c, s3, s0]
  rcases le_total 0 t with t0 | t0
  · rw [abs_of_nonneg t0] at h ⊢
    obtain ⟨k1, k2⟩ := key t t0 h
    rw [abs_of_nonneg (t0.trans k1), abs_sub_comm, abs_of_nonneg (by linarith only [k1])]
    exact ⟨k2, k1⟩
  · rw [abs_of_nonpos t0] at h ⊢
    obtain ⟨k1, k2⟩ := key (-t) (by linarith only [t0]) h
    rw [arcsin_neg] at k1 k2
    rw [abs_of_nonpos (by linarith only [k1, t0] : arcsin t ≤ 0),
      abs_of_nonneg (by linarith only [k1] : 0 ≤ t - arcsin t)]
    exact ⟨by linarith only [k2], k1⟩

/-- **`(h, l)` of `arccos`**, within `11·2^-66`, in every rounding mode. -/
theorem acosHL_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (acosHL m x).1 ∧ Fin64 (acosHL m x).2 ∧
      |val (acosHL m x).1 + val (acosHL m x).2 - arccos (val x)| ≤
        11 / 2 ^ 66 * |arccos (val x)| ∧
      |val (acosHL m x).2| ≤ |arccos (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ |arccos (val x)| := by
  have big := ar_big
  have acos0 : 0 ≤ arccos (val x) := arccos_nonneg _
  rw [abs_of_nonneg acos0]
  unfold acosHL
  dsimp only
  have htiny : (bits64 (d64 (absW x).toNat)).toNat < (0x3e40000000000000#64).toNat ↔
      |val x| < 1 / 2 ^ 27 := by
    have hw := toNatBits_lt64 x
    have e : (bits64 (d64 (absW x).toNat)).toNat =
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat := by
      rw [sp64_bits, sp64_absW, toNatBits_ofNatBits_lt _ (by omega)]
    rw [e]
    exact ⟨(am_lo_cond hx).1, fun h => by
      by_contra hc
      exact absurd ((am_lo_cond hx).2 hc) (not_le.2 h)⟩
  by_cases ht : (bits64 (d64 (absW x).toNat)).toNat < (0x3e40000000000000#64).toNat
  · rw [ite_eq_left ht]
    have hb := htiny.1 ht
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
    obtain ⟨k1, k2⟩ := ar_tiny_arcsin hb
    have bx : |val x| ≤ 1 := h1.le
    have d1 : |val (d64 wPI2l) - val x| ≤ 1 / 2 ^ 27 + 1 / 2 ^ 50 :=
      (abs_sub _ _).trans (by linarith only [p5, hb])
    obtain ⟨fl, el'⟩ := subM_err m p2 hx (d1.trans (le_trans (by norm_num) big))
    have el := am_weaken el'
    have el2 : |val (ExecFloat.Binary.sub (d64 wPI2l) x m) - (val (d64 wPI2l) - val x)| ≤
        1 / 2 ^ 78 := by linarith only [el, d1]
    have bl : |val (ExecFloat.Binary.sub (d64 wPI2l) x m)| ≤ 1 / 2 ^ 26 := by
      have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.sub (d64 wPI2l) x m))
        (val (d64 wPI2l) - val x)
      linarith only [this, el2, d1]
    have e : arccos (val x) = π / 2 - arcsin (val x) := arccos_eq_pi_div_two_sub_arcsin _
    have as1 : |arcsin (val x)| ≤ 1 / 2 ^ 26 := by
      have := abs_sub_abs_le_abs_sub (arcsin (val x)) (val x)
      rw [abs_sub_comm] at this
      linarith only [this, k1, hb]
    have R1 : 3 / 2 ≤ arccos (val x) := by
      have := (abs_le.1 as1).2
      linarith only [e, this, pi_gt_d4]
    refine ⟨p1, fl, ?_, bl.trans (by linarith only [R1]), le_trans (by norm_num) R1⟩
    have a1 := abs_le.1 el2
    have a2 := abs_le.1 p6
    have a3 := abs_le.1 (show |val x - arcsin (val x)| ≤ 1 / 2 ^ 80 by
      exact k1.trans (by linarith only [hb]))
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, e, R1]
  · rw [ite_eq_right ht]
    have h0 : 1 / 2 ^ 27 ≤ |val x| := not_lt.1 fun h => ht (htiny.2 h)
    obtain ⟨hn, fa, va⟩ := ar_abs hx h0
    have vx := sp64_val_sign hx hn
    rw [← (sp64_abs hx hn).2.2.2] at vx
    generalize d64 (absW x).toNat = a at *
    rw [← va] at h0 h1 vx
    have ap : 0 < val a := lt_of_lt_of_le (by positivity) h0
    obtain ⟨T, f1, f2, e, el, bh, bl, T0, small, large⟩ := ar_red m fa h0 h1
    have T0' : 0 ≤ T := le_trans (by positivity) T0
    have nh := neg_fin f1
    have nl := neg_fin f2
    have bnh : |val (-(arK m a).1)| ≤ 1 := by rwa [val_neg f1, abs_neg]
    have bnl : |val (-(arK m a).2)| ≤ 1 / 2 ^ 16 := by rwa [val_neg f2, abs_neg]
    -- a combination with `π/2` or `π`, for an arc from `7/10`
    have comb : ∀ (Ch Cl H L : Binary64) (C R σ : ℝ), Fin64 Ch → Fin64 Cl → Fin64 H → Fin64 L →
        3 / 2 ≤ val Ch → val Ch ≤ 4 → |val Cl| ≤ 1 / 2 ^ 50 →
        |val Ch + val Cl - C| ≤ 1 / 2 ^ 90 → |val H| ≤ 1 → |val L| ≤ 1 / 2 ^ 16 →
        (σ = 1 ∨ σ = -1) → val H = σ * val (arK m a).1 → val L = σ * val (arK m a).2 →
        R = C + σ * T → 7 / 10 ≤ R → T ≤ R →
        Fin64 (arComb m Ch Cl H L).1 ∧ Fin64 (arComb m Ch Cl H L).2 ∧
          |val (arComb m Ch Cl H L).1 + val (arComb m Ch Cl H L).2 - R| ≤ 11 / 2 ^ 66 * R ∧
          |val (arComb m Ch Cl H L).2| ≤ R / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ R := by
      intro Ch Cl H L C R σ fC fD fH fL c0 c1 cl cs hH hL hσ vH vL eR R7 TR
      obtain ⟨g1, g2, g3, g4⟩ := ar_comb m fC fD fH fL c0 c1 cl hH hL
      refine ⟨g1, g2, ?_, g4.trans (by linarith only [R7]), le_trans (by norm_num) R7⟩
      have k : |val H + val L - σ * T| ≤ T * (33 / 32) / 2 ^ 63 := by
        rw [vH, vL, ← mul_add, ← mul_sub, abs_mul,
          show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
        exact e
      have a1 := abs_le.1 g3
      have a2 := abs_le.1 k
      have a3 := abs_le.1 cs
      rw [abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, eR, TR, R7]
    -- an arctangent itself
    have zero : ∀ R : ℝ, R = T →
        Fin64 (arComb m (d64 wZero64) (d64 wZero64) (arK m a).1 (arK m a).2).1 ∧
          Fin64 (arComb m (d64 wZero64) (d64 wZero64) (arK m a).1 (arK m a).2).2 ∧
          |val (arComb m (d64 wZero64) (d64 wZero64) (arK m a).1 (arK m a).2).1 +
            val (arComb m (d64 wZero64) (d64 wZero64) (arK m a).1 (arK m a).2).2 - R| ≤
              11 / 2 ^ 66 * R ∧
          |val (arComb m (d64 wZero64) (d64 wZero64) (arK m a).1 (arK m a).2).2| ≤ R / 2 ^ 14 ∧
          1 / 2 ^ 40 ≤ R := by
      intro R eR
      obtain ⟨g1, g2, v1, v2⟩ := ar_comb0 m f1 f2 (bh.trans (by norm_num))
        (bl.trans (by norm_num))
      rw [v1, v2, eR]
      exact ⟨g1, g2, e.trans (by linarith only [T0']), el.trans (by linarith only [T0']),
        le_trans (by norm_num) T0⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ar_pi2
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ar_pi
    have pos : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔
        ExecFloat.Binary.toNatBits x < 2 ^ 63 := by rw [sp64_bits]; rfl
    by_cases hs : (bits64 x).toNat < (0x8000000000000000#64).toNat
    · rw [ite_eq_left hs]
      rw [ite_eq_left (pos.1 hs), one_mul] at vx
      rw [vx]
      by_cases h : (bits64 a).toNat < wArMid
      · rw [ite_eq_left h]
        obtain ⟨-, c, T1⟩ := small h
        exact comb _ _ _ _ (π / 2) _ (-1) p1 p2 nh nl p3 p4 p5 p6 bnh bnl (.inr rfl)
          (by rw [val_neg f1, neg_one_mul]) (by rw [val_neg f2, neg_one_mul])
          (by rw [c]; ring) (by linarith only [c, T1, pi_gt_d4])
          (by linarith only [c, T1, pi_gt_d4])
      · rw [ite_eq_right h]
        exact zero _ (large h).2.1
    · rw [ite_eq_right hs]
      rw [ite_eq_right (mt pos.2 hs), neg_one_mul] at vx
      rw [vx, arccos_neg]
      by_cases h : (bits64 a).toNat < wArMid
      · rw [ite_eq_left h]
        obtain ⟨-, c, T1⟩ := small h
        exact comb _ _ _ _ (π / 2) _ 1 p1 p2 f1 f2 p3 p4 p5 p6 bh bl (.inl rfl)
          (one_mul _).symm (one_mul _).symm (by rw [c]; ring)
          (by linarith only [c, T1, T0', pi_gt_d4]) (by linarith only [c, T1, pi_gt_d4])
      · rw [ite_eq_right h]
        obtain ⟨-, c, T1⟩ := large h
        exact comb _ _ _ _ π _ (-1) q1 q2 nh nl q3 q4 q5 q6 bnh bnl (.inr rfl)
          (by rw [val_neg f1, neg_one_mul]) (by rw [val_neg f2, neg_one_mul])
          (by rw [c]; ring) (by linarith only [c, T1, pi_gt_d4])
          (by linarith only [c, T1, pi_gt_d4])

/-- The word of `1`, the end of the domain of `asin` and `acos`. -/
def wArHi : BitVec 64 := 0x3ff0000000000000#64

theorem ar_hi_cond {x : Binary64} (h : alt64Cond wArHi x) : Fin64 x ∧ |val x| < 1 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wArHi.toNat = 1023 * 2 ^ 52 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have := abs_lt_of_word hf (T := 1023) (by norm_num) (by omega)
  rw [show ((1023 : ℕ) : ℤ) - 1023 = 0 by norm_num, zpow_zero] at this
  exact ⟨hf, this⟩

/-- The faithful ending on a double-double of an arc. -/
private theorem ar_fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    {v : ℝ} (fh : Fin64 h) (fl : Fin64 l) (e : |val h + val l - v| ≤ 11 / 2 ^ 66 * |v|)
    (el : |val l| ≤ |v| / 2 ^ 14) (v0 : 1 / 2 ^ 40 ≤ |v|) (v1 : |v| ≤ 4) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  have t1 := abs_sub_abs_le_abs_sub v (val h + val l)
  have t2 := abs_sub_abs_le_abs_sub (val h + val l) v
  have t3 := abs_add_le (val h) (val l)
  have t4 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_sub_comm] at t1
  rw [abs_neg, sub_neg_eq_add] at t4
  have hlo : |v| / 2 ≤ |val h| := by linarith only [t1, t3, e, el, v0]
  have hhi : |val h| ≤ |v| * 2 := by linarith only [t2, t4, e, el, v0]
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 41 := by norm_num
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact fixDD_faithful hm fh fl (small.trans (by linarith only [hlo, v0]))
    ((hhi.trans (by linarith only [v1])).trans big) (by linarith only [el, hlo, v0])
    (small.trans (le_trans (by norm_num) v0))
    (e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-- The rounded ending on a double-double of an arc. -/
private theorem ar_ziv (m : Mode) {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (e : |val h + val l - v| ≤ 11 / 2 ^ 66 * |v|) (el : |val l| ≤ |v| / 2 ^ 14)
    (v0 : 1 / 2 ^ 40 ≤ |v|) (v1 : |v| ≤ 4) :
    zivDD m (ExecFloat.Binary.ofNatBits wAmE) h l =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m v (zivDD m (ExecFloat.Binary.ofNatBits wAmE) h l) := by
  obtain ⟨fE, vE⟩ : Fin64 (ExecFloat.Binary.ofNatBits wAmE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAmE : Binary64) = 1 / 2 ^ 62 := by
    have := of_decodes (w := wAmE) (q := 1 / 2 ^ 62) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  exact zivDD_spec m fh fl fE vE (by norm_num) (B := 11 / 2 ^ 66) (by norm_num) (by norm_num) e
    (el.trans (by linarith only [abs_nonneg v])) (le_trans (by norm_num) v0)
    (v1.trans (by norm_num))

private theorem ar_arcsin_le (t : ℝ) : |arcsin t| ≤ 4 := by
  have h1 := arcsin_le_pi_div_two t
  have h2 := neg_pi_div_two_le_arcsin t
  rw [abs_le]
  constructor <;> linarith only [h1, h2, pi_lt_d2]

private theorem ar_arccos_le (t : ℝ) : |arccos t| ≤ 4 := by
  rw [abs_of_nonneg (arccos_nonneg _)]
  exact (arccos_le_pi _).trans (by linarith only [pi_lt_d2])

/-- **`asin` in a directed mode**, within an ulp, for `|x| < 1`. -/
theorem asinF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wArHi x) :
    Fin64 (asinF m x) ∧ |val (asinF m x) - arcsin (val x)| ≤ ulp (arcsin (val x)) ∧
      (val x = 0 → asinF m x = x) := by
  obtain ⟨hx, hhi⟩ := ar_hi_cond hc
  by_cases h : alt64Cond wAmLo x
  · have e : asinF m x = x := by unfold alt64Cond at h; exact ite_eq_left h
    rw [e]
    have hb := (am_lo_cond hx).1 h
    obtain ⟨k1, k2⟩ := ar_tiny_arcsin hb
    refine ⟨hx, le_trans ?_ (ulp_ge _), fun _ => rfl⟩
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    linarith only [k1, k2]
  · have hlo := (am_lo_cond hx).2 h
    have e : asinF m x = fixDD m (asinHL m x).1 (asinHL m x).2 := by
      unfold alt64Cond at h; exact ite_eq_right h
    rw [e]
    obtain ⟨f1, f2, er, el, v0⟩ := asinHL_spec m hx hlo hhi
    have r := ar_fix hm f1 f2 er el v0 (ar_arcsin_le _)
    refine ⟨r.1, r.2, fun h0 => ?_⟩
    rw [h0, abs_zero] at hlo; norm_num at hlo

/-- **`asin` rounded in any mode**, or NaN, for `2^-27 ≤ |x| < 1`. -/
theorem asinCR_spec (m : Mode) {x : Binary64} (hl : ¬ alt64Cond wAmLo x) (hc : alt64Cond wArHi x) :
    asinCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arcsin (val x)) (asinCR m x) := by
  obtain ⟨hx, hhi⟩ := ar_hi_cond hc
  obtain ⟨f1, f2, er, el, v0⟩ := asinHL_spec m hx ((am_lo_cond hx).2 hl) hhi
  exact ar_ziv m f1 f2 er el v0 (ar_arcsin_le _)

/-- **`acos` in a directed mode**, within an ulp, for `|x| < 1`. -/
theorem acosF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wArHi x) :
    Fin64 (acosF m x) ∧ |val (acosF m x) - arccos (val x)| ≤ ulp (arccos (val x)) := by
  obtain ⟨hx, hhi⟩ := ar_hi_cond hc
  obtain ⟨f1, f2, er, el, v0⟩ := acosHL_spec m hx hhi
  exact ar_fix hm f1 f2 er el v0 (ar_arccos_le _)

/-- **`acos` rounded in any mode**, or NaN, for `|x| < 1`. -/
theorem acosCR_spec (m : Mode) {x : Binary64} (hc : alt64Cond wArHi x) :
    acosCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (arccos (val x)) (acosCR m x) := by
  obtain ⟨hx, hhi⟩ := ar_hi_cond hc
  obtain ⟨f1, f2, er, el, v0⟩ := acosHL_spec m hx hhi
  exact ar_ziv m f1 f2 er el v0 (ar_arccos_le _)

/-- A program of `asin` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `asinFn` below
`1` (`Mathri.AltMode64`). -/
theorem asin_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AsinSpec64 (f.runAlt64 (asinFn name) wArHi m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 (asinFn name) wArHi m x = f.run x ∨
      (alt64Cond wArHi x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (asinFn name) wArHi m x = asinF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, asinFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2, -⟩ := asinF_spec hd hc
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd ⟨(ar_hi_cond hc).1, (ar_hi_cond hc).2.le⟩ hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (asinF_spec hd hc).2.2 h0

/-- A program of `acos` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `acosFn` below
`1` (`Mathri.AltMode64`). -/
theorem acos_alt64_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcosSpec64 f.run p) (name : String)
    (m : Mode) (hm : m.InC) : AcosSpec64 (f.runAlt64 (acosFn name) wArHi m) p := by
  obtain ⟨h1, h2⟩ := hf
  have key : ∀ x, f.runAlt64 (acosFn name) wArHi m x = f.run x ∨
      (alt64Cond wArHi x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (acosFn name) wArHi m x = acosF m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, acosFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx hx1
    · obtain ⟨g1, g2⟩ := acosF_spec hd hc
      refine ⟨g1, g2.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd ⟨(ar_hi_cond hc).1, (ar_hi_cond hc).2.le⟩ hx

end Mathri.Atan
