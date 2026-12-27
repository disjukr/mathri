/-
`mathri_log1pmxf_p0_any` (`anyFn`): `log1pmxf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_log1pmxf_p0` runs outside round-to-nearest, in binary64 in the caller's
mode: `log(1 + x) - x` with the logarithm of the kernel of `mathri_log1pf_cr`
(`Mathri.Log1p.lpKerM`), and `x^2 (x/3 - 1/2)` for `|x| < 2^-16`, rounded to nearest on its words.
-/
module

public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Exprel.F32.P0.Inst
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
public import Mathri.Log1p.F32.CR.Fn
public import Mathri.Asinh.F32.CR.CellPoly.Inst
import Mathri.Log1p.F32.CR.Spec
import Mathri.Special.Exprel.F32.P0.Spec
import Mathri.Special.Logistic.F64.Err
import Mathri.F64.Mode
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Word

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Exprel.F32.P0.AnyLp

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel Mathri.Special Mathri.Special.Logistic
open Mathri.Special.F32 (rndW_faithful rndW_faithful_max)
open Mathri.Log1p (lpKerM lpKerIR lpKerIR_evalM)
open Mathri.Asinh (CPWords)
open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW)

/-- `y^2 (y/3 - 1/2)`, `y` at variable 0. -/
def serIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (.mul64 (v# 0) (v# 0))
    (.sub64 (.mul64 (v# 0) (.f64 wThird)) (.f64 0x3fe0000000000000))

/-- The program, `[x]`. -/
def anyIR (W : CPWords) : Exp [.f32] .f32 :=
  .note (.rem "log(1 + x) - x in binary64 in the current mode, rounded to nearest on its words.") <|
  .let_ "y" (.ext (v# 0))
  (.ite (.expect (.ult (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.lt64 (.f64 0xbff0000000000000) (v# 0))
      (.ite (.ite (.lt64 (v# 0) (.f64 0)) (.bconst true) (.lt64 (.f64 0) (v# 0)))
        (.ite (.ite (.lt64 (.f64 wM16) (v# 0)) (.lt64 (v# 0) (.f64 w16)) (.bconst false))
          (.note (.rem "|x| < 2^-16: the series.") <|
            .let_ "s" serIR (F32.rndWIR (v# 0)))
          (.let_ "L" (.let_ "ux" (.bits (v# 1)) (lpKerIR W))
            (.let_ "d" (.sub64 (v# 0) (v# 1)) (F32.rndWIR (v# 0)))))
        (.ofBits (.word 0#32)))
      (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
        (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))))
  (.ite (.eq (.bits (v# 1)) (.word 0x7f800000#32)) (.ofBits (.word 0xff800000#32))
  (.ite (.eq (.bits (v# 1)) (.word 0xff800000#32))
    (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_log1pmxf_p0_any", anyIR atanhfW⟩

/-- The series in the mode `m`. -/
def serM (m : Mode) (y : Binary64) : Binary64 :=
  mul64M m (mul64M m y y)
    (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
      (ExecFloat.Binary.ofNatBits 0x3fe0000000000000))

/-- The logarithm less `y` in the mode `m`. -/
noncomputable def logM (m : Mode) (x : Binary32) (y : Binary64) : Binary64 :=
  sub64M m (lpKerM m atanhfW (F32.wordOf x)) y

/-- The body in the mode `m`, a finite `x`. -/
noncomputable def bodyM (m : Mode) (x : Binary32) (y : Binary64) : Binary32 :=
  if decide ((ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) < y) then
    if (if decide (y < ExecFloat.Binary.ofNatBits 0) then true
        else decide ((ExecFloat.Binary.ofNatBits 0 : Binary64) < y)) then
      if (if decide ((ExecFloat.Binary.ofNatBits wM16 : Binary64) < y)
          then decide (y < ExecFloat.Binary.ofNatBits w16) else false) then F32.rndWF (serM m y)
      else F32.rndWF (logM m x y)
    else cF32 0#32
  else if decide (y < ExecFloat.Binary.ofNatBits 0xbff0000000000000) then cF32 0x7fc00000#32
  else cF32 0xff800000#32

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  shG (fun x _ => bodyM m x (extM m x)) 0xff800000#32 0x7fc00000#32 x

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF shG bodyM serM logM F32.wordOf
  simp only [serIR, Exp.evalM, Env.get, F32.rndWIR_evalM, lpKerIR_evalM, decide_eq_true_eq]
  rfl

private theorem big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2 : ℝ) ^ 200 ≤ 2 ^ (200 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem eta_le : 2 * η ≤ 1 / 2 ^ 500 := by
  unfold η
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-501 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 500 = 2 * 2 ^ (-501 : ℤ) by norm_num]
  linarith only [this]

/-- The series within `2^-26` of `log(1 + y) - y`. -/
theorem ser_spec (m : Mode) {y : Binary64} (hy : Fin64 y) (h : |val y| ≤ 1 / 2 ^ 16)
    (h0 : 1 / 2 ^ 149 ≤ |val y|) :
    Fin64 (serM m y) ∧ |val (serM m y) - log1pmx (val y)| ≤ 1 / 2 ^ 26 * |log1pmx (val y)| := by
  obtain ⟨h1, h2⟩ := half_spec
  obtain ⟨c1, c2⟩ := third_spec
  change Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) at h1
  change val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 at h2
  change Fin64 (ExecFloat.Binary.ofNatBits wThird) at c1
  change |val (ExecFloat.Binary.ofNatBits wThird : Binary64) - 1 / 3| ≤ _ at c2
  have n1 := log1pmx_near h
  have x1 : -1 < val y := by
    have := (abs_le.1 h).1; norm_num at this; linarith only [this]
  have n2 := log1pmx_ge x1
  unfold serM
  set x := val y with hxv
  set c := val (ExecFloat.Binary.ofNatBits wThird : Binary64) with hcv
  have hx : |x| ≤ 1 := h.trans (by norm_num)
  have xx : x * x = x ^ 2 := by ring
  have x2 : 0 < x ^ 2 := by
    have : 0 < |x| := lt_of_lt_of_le (by positivity) h0
    rw [← sq_abs]; positivity
  have x2lo : 1 / 2 ^ 298 ≤ x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h0 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have x2hi : x ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at this; linarith only [this]
  have hF : 1 / 8 * x ^ 2 ≤ -log1pmx x := by
    refine le_trans ?_ n2
    rw [le_div_iff₀ (by linarith only [abs_nonneg x])]
    have : x ^ 2 * |x| ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx x2.le
    linarith only [this]
  have hη := eta_le
  -- the square
  obtain ⟨pf, pv⟩ := mulM_err m hy hy (by
    rw [← hxv, xx, abs_of_pos x2]; exact x2hi.trans (le_trans (one_le_pow₀ (by norm_num)) big))
  rw [u2, ← hxv, xx, abs_of_pos x2] at pv
  change Fin64 (mul64M m y y) at pf
  change |val (mul64M m y y) - x ^ 2| ≤ _ at pv
  set p := val (mul64M m y y) with hpv
  have pv' : |p - x ^ 2| ≤ 1 / 2 ^ 51 * x ^ 2 := by
    have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 * x ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left x2lo (by positivity))
      norm_num
    linarith only [pv, hη, this]
  obtain ⟨p1, p2⟩ := abs_le.1 pv'
  -- the second factor
  have cb : |x * c - x * (1 / 3)| ≤ 1 / 2 ^ 50 := by
    rw [← mul_sub, abs_mul]
    calc |x| * |c - 1 / 3| ≤ 1 * (1 / 2 ^ 50) := mul_le_mul hx c2 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hx' := abs_le.1 h
  have cb' := abs_le.1 cb
  norm_num at hx' cb' p1 p2
  have xc : |x * c| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, cb'.1, cb'.2]
  obtain ⟨mf, mv⟩ := mulM_err m hy c1 (by
    rw [← hxv, ← hcv]; exact xc.trans (le_trans (by norm_num) big))
  rw [u2, ← hxv, ← hcv] at mv
  change Fin64 (mul64M m y (ExecFloat.Binary.ofNatBits wThird)) at mf
  change |val (mul64M m y (ExecFloat.Binary.ofNatBits wThird)) - x * c| ≤ _ at mv
  set t := val (mul64M m y (ExecFloat.Binary.ofNatBits wThird)) with htv
  have mv' : |t - x * c| ≤ 1 / 2 ^ 49 := by
    have h3 := mul_le_mul_of_nonneg_left xc (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h4 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [mv, hη, h3, h4]
  have mv'' := abs_le.1 mv'
  norm_num at mv''
  have th : |t - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, cb'.1, cb'.2, mv''.1, mv''.2]
  obtain ⟨af, av⟩ := subM_err m mf h1 (by
    rw [h2, ← htv]; exact th.trans (le_trans (one_le_pow₀ (by norm_num)) big))
  rw [u2, h2, ← htv] at av
  change Fin64 (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)) at af
  change |val (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)) - (t - 1 / 2)| ≤ _ at av
  set a := val (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)) with hav
  set A := x * (1 / 3) - 1 / 2 with hA
  have av' : |a - (t - 1 / 2)| ≤ 1 / 2 ^ 51 := by
    have h3 := mul_le_mul_of_nonneg_left th (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h4 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [av, hη, h3, h4]
  have av'' := abs_le.1 av'
  norm_num at av''
  have da : |a - A| ≤ 1 / 2 ^ 47 := by
    rw [abs_le]; norm_num
    constructor <;>
      linarith only [cb'.1, cb'.2, mv''.1, mv''.2, av''.1, av''.2, hA]
  have da' := abs_le.1 da
  norm_num at da'
  have alo : 1 / 4 ≤ |a| := by
    rw [abs_of_neg (by linarith only [hx'.2, da'.2, hA])]; linarith only [hx'.2, da'.2, hA]
  have ahi : |a| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, da'.1, da'.2, hA]
  have pp : 0 < p := by linarith only [p1, x2]
  have pa : |p * a| ≤ 2 * x ^ 2 := by
    rw [abs_mul, abs_of_pos pp]
    calc p * |a| ≤ p * 1 := mul_le_mul_of_nonneg_left ahi pp.le
      _ ≤ 2 * x ^ 2 := by linarith only [p2, x2]
  have palo : 1 / 8 * x ^ 2 ≤ |p * a| := by
    rw [abs_mul, abs_of_pos pp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left alo pp.le)
    linarith only [p1, x2]
  obtain ⟨rf, rv⟩ := mulM_err m pf af (by
    rw [← hpv, ← hav]
    exact (pa.trans (by linarith only [x2hi] : 2 * x ^ 2 ≤ 2)).trans (le_trans (by norm_num) big))
  rw [u2, ← hpv, ← hav] at rv
  change Fin64 (mul64M m (mul64M m y y) (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000))) at rf
  change |val (mul64M m (mul64M m y y) (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000))) - p * a| ≤ _ at rv
  refine ⟨rf, ?_⟩
  set r := val (mul64M m (mul64M m y y) (sub64M m (mul64M m y (ExecFloat.Binary.ofNatBits wThird))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)))
  have t1 : |p * a - x ^ 2 * A| ≤ 1 / 2 ^ 45 * x ^ 2 := by
    rw [show p * a - x ^ 2 * A = (p - x ^ 2) * a + x ^ 2 * (a - A) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos x2]
    have b1 : |p - x ^ 2| * |a| ≤ 1 / 2 ^ 51 * x ^ 2 * 1 :=
      mul_le_mul pv' ahi (abs_nonneg _) (by positivity)
    have b2 : x ^ 2 * |a - A| ≤ x ^ 2 * (1 / 2 ^ 47) := mul_le_mul_of_nonneg_left da x2.le
    norm_num at b1 b2 ⊢; linarith only [b1, b2, x2]
  have t2 : |r - p * a| ≤ 1 / 2 ^ 45 * x ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left pa (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h4 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 * x ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left x2lo (by positivity))
      norm_num
    linarith only [rv, hη, h3, h4, x2]
  rw [abs_of_neg (by linarith only [hF, x2] : log1pmx x < 0)]
  rw [abs_sub_comm] at n1
  have s1 := abs_sub_le r (p * a) (x ^ 2 * A)
  have s2 := abs_sub_le r (x ^ 2 * A) (log1pmx x)
  norm_num at t1 t2 n1 ⊢
  linarith only [s1, s2, t1, t2, n1, hF, x2]

/-- The kernel's logarithm less `x`, from `2^-16` on. -/
private theorem log_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (ht : 1 / 2 ^ 16 ≤ |F32.val x|) :
    Fin64 (logM m x (extM m x)) ∧
      |val (logM m x (extM m x)) - log1pmx (F32.val x)| ≤ 1 / 2 ^ 26 * |log1pmx (F32.val x)| ∧
      |val (logM m x (extM m x))| ≤ 16777215 * 2 ^ (104 : ℤ) := by
  obtain ⟨yf, yv⟩ := extM_spec m hx
  obtain ⟨lf, lv⟩ := Mathri.Log1p.lpKer_ok m
    (Mathri.Asinh.cpWordsOK_spec Mathri.Asinh.F32.CR.CellPoly.Inst.atanhf_words) hx
    (le_trans (by norm_num) ht) h1
  unfold Mathri.TMD.asinhfCellB at lv
  unfold logM
  set v := F32.val x with hv
  set L := lpKerM m atanhfW (F32.wordOf x)
  have n2 := log1pmx_ge h1
  have v0 := abs_nonneg v
  have hF0 : 0 ≤ -log1pmx v := le_trans (by positivity) n2
  have eF : |log1pmx v| = -log1pmx v := by
    rw [← abs_neg]; exact abs_of_nonneg hF0
  -- `|x|` against `|F|`
  have hvF : |v| ≤ 2 ^ 19 * |log1pmx v| := by
    rw [eF]
    have h3 := (div_le_iff₀ (by positivity : 0 < 4 * (1 + |v|))).1 n2
    rw [← sq_abs] at h3
    rcases le_total |v| 1 with h | h
    · have h4 : |v| ^ 2 ≤ -log1pmx v * 8 :=
        h3.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) hF0)
      have h5 := mul_le_mul_of_nonneg_left ht v0
      rw [← sq] at h5
      linarith only [h4, h5, v0, hF0]
    · have h4 : |v| ^ 2 ≤ -log1pmx v * (8 * |v|) :=
        h3.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) hF0)
      have h5 : |v| ≤ -log1pmx v * 8 := by
        refine le_of_mul_le_mul_right ?_ (lt_of_lt_of_le one_pos h)
        rw [← sq]; linarith only [h4]
      linarith only [h5, hF0]
  have hlog : |Real.log (1 + v)| ≤ |log1pmx v| + |v| := by
    have := abs_add_le (log1pmx v) v
    rwa [show log1pmx v + v = Real.log (1 + v) by unfold log1pmx; ring] at this
  have hvb : |v| ≤ 2 ^ 128 := by exact_mod_cast (F32.abs_val_lt x hx).le
  have hFb : |log1pmx v| ≤ 2 ^ 130 := by
    have hl := Mathri.Log1p.lp_abs_le hx h1
    rw [← hv] at hl
    have h3 := abs_sub (Real.log (1 + v)) v
    rw [show Real.log (1 + v) - v = log1pmx v by unfold log1pmx; ring] at h3
    have h4 : (2 : ℝ) ^ 25 + 2 ^ 128 ≤ 2 ^ 130 := by norm_num
    linarith only [h3, hl, hvb, h4]
  have F0 := abs_nonneg (log1pmx v)
  have eL : |val L - Real.log (1 + v)| ≤ 1 / 2 ^ 28 * |log1pmx v| := by
    have h3 := mul_le_mul_of_nonneg_left (hlog.trans (add_le_add le_rfl hvF))
      (by positivity : (0 : ℝ) ≤ 3 / 2 ^ 50)
    linarith only [lv, h3, F0]
  have hz : |val L - val (extM m x) - log1pmx v| ≤ 1 / 2 ^ 28 * |log1pmx v| := by
    rw [yv, show val L - v - log1pmx v = val L - Real.log (1 + v) by unfold log1pmx; ring]
    exact eL
  have hz2 : |val L - val (extM m x)| ≤ 2 * |log1pmx v| := by
    have h3 := abs_sub_abs_le_abs_sub (val L - val (extM m x)) (log1pmx v)
    linarith only [h3, hz, F0]
  obtain ⟨df, dv⟩ := subM_spec m lf yf
    ((hz2.trans (mul_le_mul_of_nonneg_left hFb (by norm_num))).trans (le_trans (by norm_num) big))
  change Fin64 (sub64M m L (extM m x)) at df
  change val (sub64M m L (extM m x)) = _ at dv
  have hFlo : 1 / 2 ^ 200 ≤ |log1pmx v| := by
    have h3 := le_trans ht hvF
    linarith only [h3, show (2 : ℝ) ^ 19 * (1 / 2 ^ 200) ≤ 1 / 2 ^ 16 by norm_num]
  refine ⟨df, ?_, ?_⟩
  · rw [dv]
    have r := roundAtM_err m (val L - val (extM m x))
    rw [u2] at r
    have h3 := abs_sub_le (Model.roundAt fmt (val L - val (extM m x)) m)
      (val L - val (extM m x)) (log1pmx v)
    have hη := eta_le
    have h4 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 60 * |log1pmx v| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hFlo (by positivity))
      norm_num
    have h5 := mul_le_mul_of_nonneg_left hz2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [h3, r, hz, h4, h5, hη, F0]
  · rcases le_or_gt v (2 ^ 100) with h | h
    · have hb : |log1pmx v| ≤ 2 ^ 101 := by
        have h3 := abs_sub (Real.log (1 + v)) v
        rw [show Real.log (1 + v) - v = log1pmx v by unfold log1pmx; ring] at h3
        have hl := Mathri.Log1p.lp_abs_le hx h1
        rw [← hv] at hl
        have h4 : |v| ≤ 2 ^ 100 := by
          rw [abs_le]
          have : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
          exact ⟨by linarith only [h1, this], h⟩
        linarith only [h3, hl, h4, show (2 : ℝ) ^ 25 + 2 ^ 100 ≤ 2 ^ 101 by norm_num]
      have h3 : |val (sub64M m L (extM m x))| ≤ 2 ^ 103 := by
        rw [dv]
        have r := roundAtM_err m (val L - val (extM m x))
        rw [u2] at r
        have h4 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (val L - val (extM m x)) m)
          (val L - val (extM m x))
        have h5 := hz2.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
        have hη := eta_le
        have h6 : (1 : ℝ) / 2 ^ 500 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
        linarith only [r, h4, h5, h6, h7, hη, show (2 : ℝ) * 2 ^ 101 + 2 ≤ 2 ^ 103 by norm_num,
          show (1 : ℝ) / 2 ^ 52 * (2 * 2 ^ 101) + 2 * 2 ^ 101 + 1 ≤ 2 ^ 103 by norm_num]
      exact h3.trans (le_trans (by norm_num : (2 : ℝ) ^ 103 ≤ 16777215 * 2 ^ 104)
        (le_of_eq (by norm_num)))
    · -- a large `x`: rounding keeps `[-x, 0]`
      have hv0 : 0 < v := lt_trans (by positivity) h
      have hl := Mathri.Log1p.lp_abs_le hx h1
      rw [← hv] at hl
      have l0 : (1 : ℝ) / 2 ≤ Real.log (1 + v) := by
        have h3 := log1p_ge (a := 1) (by norm_num) le_rfl
        have h4 : Real.log (1 + 1) ≤ Real.log (1 + v) :=
          Real.log_le_log (by norm_num) (by
            have : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
            linarith only [h, this])
        exact h3.trans h4
      have eL' := lv
      rw [abs_of_pos (lt_of_lt_of_le (by norm_num) l0)] at eL' hl
      obtain ⟨e1, e2⟩ := abs_le.1 eL'
      have a0 : 0 ≤ val L := by
        have h3 := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 2 ^ 50 ≤ 1 by norm_num)
          (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) l0)
        linarith only [e1, h3]
      have a1 : val L ≤ v := by
        have h3 := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 2 ^ 50 ≤ 1 by norm_num)
          (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) l0)
        have h4 : (2 : ℝ) * 2 ^ 25 ≤ 2 ^ 100 := by norm_num
        linarith only [e2, h3, h4, h, hl]
      have g0 : OnGrid (-v) := by
        have := onGrid_val (neg_fin yf)
        rwa [val_neg yf, yv] at this
      have hr := roundAtM_between m g0 onGrid_zero (z := val L - val (extM m x))
        (by rw [yv]; linarith only [a0]) (by rw [yv]; linarith only [a1])
      rw [← dv] at hr
      have hm : v ≤ 16777215 * 2 ^ (104 : ℤ) := by
        have h3 := (abs_le.1 (F32.abs_val_le_max hx)).2
        rw [F32.maxR, F32.posMax_eq, ← hv] at h3
        exact h3
      rw [abs_le]; exact ⟨by linarith only [hr.1, hm], by
        refine hr.2.trans ?_; positivity⟩

/-- **`log1pmxf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 LpDom log1pmx LpEnds (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  have hbody : ∀ x : Binary32, F32.Fin32 x → anyF m x =
      if -1 < F32.val x then
        if F32.val x ≠ 0 then
          if (if decide (-(1 / 2 ^ 16) < F32.val x) then decide (F32.val x < 1 / 2 ^ 16) else false)
            then F32.rndWF (serM m (extM m x))
          else F32.rndWF (logM m x (extM m x))
        else cF32 0#32
      else if F32.val x < -1 then cF32 0x7fc00000#32 else cF32 0xff800000#32 := by
    intro x hx
    obtain ⟨yf, yv⟩ := extM_spec m hx
    have c0 := w_lt yf dM1
    have c1 := lt_w yf dM1
    have c2 := w_lt yf dM16
    have c3 := lt_w yf d16
    push_cast at c0 c1 c2 c3
    have c4 := nz_test yf
    rw [anyF, shG_fin hx]
    unfold bodyM
    change (if decide (f64w 0xbff0000000000000 < extM m x) then
      (if (if decide (extM m x < f64w 0) then true else decide (f64w 0 < extM m x)) then
        (if (if decide (f64w wM16 < extM m x) then decide (extM m x < f64w w16) else false)
          then _ else _) else _)
      else if decide (extM m x < f64w 0xbff0000000000000) then _ else _) = _
    rw [c4]
    simp only [c0, c1, c2, c3, yv, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_,
    fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 < F32.val x := hd
    rw [hbody x hx, ite_eq_left hd', zpow_zero, one_mul]
    obtain ⟨yf, yv⟩ := extM_spec m hx
    obtain ⟨-, b2⟩ := val_bounds hx
    by_cases h0 : F32.val x = 0
    · rw [ite_eq_right (not_not.2 h0)]
      have e : log1pmx (F32.val x) = 0 := by rw [h0]; unfold log1pmx; simp
      obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f, ?_⟩
      change |F32.val (ExecFloat.Binary.ofNatBits 0) - _| ≤ _
      rw [v, e, Rat.cast_zero, sub_zero, abs_zero]
      have := F32.ulp_ge 0; rw [abs_zero, mul_zero] at this; exact this
    rw [ite_eq_left h0]
    simp only [Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hs
    · have hs' : |F32.val x| ≤ 1 / 2 ^ 16 := by rw [abs_le]; exact ⟨hs.1.le, hs.2.le⟩
      obtain ⟨sf, sv⟩ := ser_spec m yf (by rw [yv]; exact hs') (by rw [yv]; exact b2 h0)
      rw [yv] at sv
      refine rndW_faithful sf ?_
        (sv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
      have h3 := log1pmx_near hs'
      have h4 := abs_sub_abs_le_abs_sub (log1pmx (F32.val x))
        (F32.val x ^ 2 * (F32.val x * (1 / 3) - 1 / 2))
      have h5 : |F32.val x| ≤ 1 := hs'.trans (by norm_num)
      have h6 : F32.val x ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h5 2
        rwa [sq_abs, one_pow] at this
      have h7 : |F32.val x ^ 2 * (F32.val x * (1 / 3) - 1 / 2)| ≤ 1 * 1 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul h6 ?_ (abs_nonneg _) zero_le_one
        obtain ⟨a, b⟩ := abs_le.1 h5
        rw [abs_le]; constructor <;> linarith only [a, b]
      have h8 : (2 : ℝ) ≤ 2 ^ 126 := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 126 by norm_num)
        rwa [pow_one] at this
      have h9 : (1 : ℝ) / 2 ^ 30 * F32.val x ^ 2 ≤ 1 := by
        have := mul_le_mul (show (1 : ℝ) / 2 ^ 30 ≤ 1 by norm_num) h6 (sq_nonneg _) zero_le_one
        rwa [one_mul] at this
      linarith only [h3, h4, h7, h8, h9]
    · have hs' : 1 / 2 ^ 16 ≤ |F32.val x| := by
        by_contra hc
        rw [not_le, abs_lt] at hc
        exact hs hc
      obtain ⟨lf, lv, lb⟩ := log_spec m hx hd' hs'
      exact rndW_faithful_max lf lb
        (lv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by linarith only [h]), ite_eq_right (by linarith only [h])]; rfl
  · rw [hbody x hx, ite_eq_left (by linarith only [h]), ite_eq_right (not_not.2 h)]; rfl
  · rw [anyF, shG_inf]; rfl
  · rw [anyF, shG_ninf]; exact nan32

/-! ## The registrations -/

def certified : Certified32 LpDom log1pmx LpEnds where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.AnyLp.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := log1pmxf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 LpDom log1pmx LpEnds f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLog1pmxf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Exprel.F32.P0.AnyLp.anyFn_spec"

theorem log1pmxf_alt_any (p : Certified32 LpDom log1pmx LpEnds) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 LpDom log1pmx LpEnds (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of both ladders. -/
def altP0 : AltMode32 where
  F := log1pmxf
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofLog1pmxf Exprel.F32.P0.Inst.log1pmxf_p0
  alt := alt
  anyMode := log1pmxf_alt_any Exprel.F32.P0.Inst.log1pmxf_p0 rfl
  theorem_ := "Mathri.Special.Exprel.F32.P0.AnyLp.log1pmxf_alt_any"

end Mathri.Special.Exprel.F32.P0.AnyLp
