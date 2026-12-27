/-
`mathri_sqrt1pm1f_p0_any` (`anyFn`): `sqrt1pm1f` within an ulp in every rounding mode, without FMA
and with no axiom, which `mathri_sqrt1pm1f_p0` runs outside round-to-nearest: `x/(sqrt(1 + x) + 1)`
in binary64 in the caller's mode, rounded to nearest on its words.
-/
module

public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Exprel.F32.P0.Inst
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
public import Mathri.F64.ModeSqrt
import Mathri.Special.Exprel.F32.P0.Spec
import Mathri.Special.Logistic.F64.Err
import Mathri.Special.Real.RelErr
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Exprel.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel Mathri.Special Mathri.Special.Logistic
open Mathri.Special.F32 (rndW_faithful)

/-- `y/(sqrt(1 + y) + 1)`, `y` at variable 0. -/
def quotIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .div64 (v# 0) (.add64 (.sqrt64 (.add64 (.f64 0x3ff0000000000000) (v# 0)))
    (.f64 0x3ff0000000000000))

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "sqrt(1 + x) - 1 = x/(sqrt(1 + x) + 1), in binary64 in the current mode.") <|
  .let_ "y" (.ext (v# 0))
  (.ite (.expect (.ult (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
      (.ite (.ite (.lt64 (v# 0) (.f64 0)) (.bconst true) (.lt64 (.f64 0) (v# 0)))
        (.let_ "q" quotIR (F32.rndWIR (v# 0))) (v# 1)))
  (.ite (.eq (.bits (v# 1)) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
  (.ite (.eq (.bits (v# 1)) (.word 0xff800000#32))
    (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_sqrt1pm1f_p0_any", anyIR⟩

/-- `y/(sqrt(1 + y) + 1)` in the mode `m`. -/
def quotM (m : Mode) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.div y (add64M m (ExecFloat.Binary.sqrt (add64M m
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y) m)
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) m

/-- The body in the mode `m`, a finite `x`. -/
def bodyM (m : Mode) (x : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < ExecFloat.Binary.ofNatBits 0xbff0000000000000) then cF32 0x7fc00000#32
  else if (if decide (y < ExecFloat.Binary.ofNatBits 0) then true
      else decide ((ExecFloat.Binary.ofNatBits 0 : Binary64) < y)) then F32.rndWF (quotM m y)
  else x

/-- The program in the mode `m`. -/
def anyF (m : Mode) (x : Binary32) : Binary32 :=
  shG (fun x _ => bodyM m x (extM m x)) 0x7f800000#32 0x7fc00000#32 x

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF shG bodyM quotM
  simp only [quotIR, Exp.evalM, Env.get, F32.rndWIR_evalM, decide_eq_true_eq]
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

/-- **The quotient** within `2^-26` of `sqrt(1 + y) - 1`. -/
theorem quot_spec (m : Mode) {y : Binary64} (hy : Fin64 y) (hg : F32.OnGrid (val y))
    (h1 : -1 ≤ val y) (h0 : 1 / 2 ^ 149 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 128) :
    Fin64 (quotM m y) ∧ |val (quotM m y) - sqrt1pm1 (val y)| ≤ 1 / 2 ^ 26 * |sqrt1pm1 (val y)| := by
  obtain ⟨o1, o2⟩ := one_spec
  change Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) at o1
  change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 at o2
  have a0 : 0 ≤ 1 + val y := by linarith only [h1]
  have ahi : 1 + val y ≤ 2 ^ 129 := by
    have := (abs_le.1 h2).2
    have e : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 129 := by norm_num
    linarith only [this, e]
  have hη := eta_le
  obtain ⟨wf, wv⟩ := addM_spec m o1 hy (by
    rw [o2, abs_of_nonneg a0]; exact (ahi.trans (by norm_num)).trans big)
  rw [o2] at wv
  change Fin64 (add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y) at wf
  change val (add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y) = _ at wv
  set w := add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y
  set a := 1 + val y with had
  set s := Real.sqrt a with hsd
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s * s = a := Real.mul_self_sqrt a0
  have shi : s ≤ 2 ^ 65 := by
    rw [hsd, show (2 : ℝ) ^ 65 = Real.sqrt (2 ^ 65 * 2 ^ 65) from
      (Real.sqrt_mul_self (by positivity)).symm]
    exact Real.sqrt_le_sqrt (ahi.trans (by norm_num))
  -- `√w` against `√(1 + y)`
  have key : 0 ≤ val w ∧ |Real.sqrt (val w) - s| ≤ 1 / 2 ^ 50 * (s + 1) := by
    rcases eq_or_lt_of_le a0 with h | h
    · have hw : val w = 0 := by rw [wv, ← h]; exact roundAtM_of_onGrid m onGrid_zero
      have hs : s = 0 := by rw [hsd, ← h, Real.sqrt_zero]
      rw [hw, hs, Real.sqrt_zero]; norm_num
    · have hge := gap_m1 hg (by linarith only [h, had])
      have hr := roundAtM_err m a
      rw [u2, ← wv, abs_of_pos h] at hr
      have hr' : |val w - a| ≤ 1 / 2 ^ 51 * a := by
        have h3 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 * a := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hge (by positivity))
          norm_num
        linarith only [hr, hη, h3]
      obtain ⟨r1, r2⟩ := abs_le.1 hr'
      norm_num at r1 r2
      have w0 : 0 ≤ val w := by linarith only [r1, h]
      have sp : 0 < s := Real.sqrt_pos.2 h
      have t0 := Real.sqrt_nonneg (val w)
      have tt := Real.mul_self_sqrt w0
      set t := Real.sqrt (val w)
      refine ⟨w0, ?_⟩
      have e : (t - s) * (t + s) = val w - a := by rw [← tt, ← ss]; ring
      have mm : |t - s| * s ≤ 1 / 2 ^ 51 * s * s := by
        have h3 : |t - s| * (t + s) = |val w - a| := by
          rw [← e, abs_mul, abs_of_nonneg (by linarith only [t0, sp] : 0 ≤ t + s)]
        have h4 : |t - s| * s ≤ |t - s| * (t + s) :=
          mul_le_mul_of_nonneg_left (by linarith only [t0]) (abs_nonneg _)
        rw [h3] at h4
        refine h4.trans (hr'.trans ?_)
        rw [mul_assoc, ss]
      have := le_of_mul_le_mul_right mm sp
      norm_num at this ⊢; linarith only [this, s0]
  obtain ⟨w0, kt⟩ := key
  obtain ⟨tf, te⟩ := sqrtM_err m wf w0
  have t0 := Real.sqrt_nonneg (val w)
  set t := Real.sqrt (val w)
  rw [u2, abs_of_nonneg t0] at te
  set T := ExecFloat.Binary.sqrt w m
  obtain ⟨k1, k2⟩ := abs_le.1 kt
  obtain ⟨e1, e2⟩ := abs_le.1 te
  have hη' : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 60 := by norm_num
  norm_num at k1 k2 e1 e2 hη hη'
  have b1 : 1 / 2 ≤ val T + 1 := by linarith only [k1, k2, e1, e2, hη, hη', s0]
  have b2 : val T + 1 ≤ 2 ^ 67 := by
    norm_num at shi ⊢; linarith only [k1, k2, e1, e2, hη, hη', s0, shi]
  obtain ⟨df, de⟩ := addM_err m tf o1 (by
    rw [o2, abs_of_pos (by linarith only [b1])]; exact (b2.trans (by norm_num)).trans big)
  rw [u2, o2, abs_of_pos (by linarith only [b1] : 0 < val T + 1)] at de
  change Fin64 (add64M m T (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) at df
  change |val (add64M m T (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) - _| ≤ _ at de
  set D := add64M m T (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) with hD
  obtain ⟨d1, d2⟩ := abs_le.1 de
  norm_num at d1 d2
  have hd : |val D - (s + 1)| ≤ 1 / 2 ^ 48 * |s + 1| := by
    rw [abs_of_pos (by linarith only [s0] : 0 < s + 1), abs_le]
    norm_num; constructor <;> linarith only [k1, k2, e1, e2, hη, hη', s0, d1, d2]
  have sp1 : |s + 1| = s + 1 := abs_of_pos (by linarith only [s0])
  obtain ⟨D0, hq⟩ := Mathri.Real.quot_err (N := val y) (D := val D) (n := val y) (d := s + 1)
    (α := 1 / 2 ^ 48) (β := 0) (δ := 1) (by positivity) (by norm_num) le_rfl one_pos
    (by rw [sp1]; linarith only [s0]) (by
      rw [sub_self, abs_zero, add_zero]; positivity) hd
  rw [mul_zero, zero_div, add_zero] at hq
  have hF : sqrt1pm1 (val y) = val y / (s + 1) := sqrt1pm1_eq h1
  rw [← hF] at hq
  set F := sqrt1pm1 (val y)
  have hFlo : 1 / 2 ^ 216 ≤ |F| := by
    rw [hF, abs_div, sp1, le_div_iff₀ (by linarith only [s0])]
    refine le_trans (mul_le_mul_of_nonneg_left
      (show s + 1 ≤ 2 ^ 66 by norm_num at shi ⊢; linarith only [shi]) (by positivity))
      (le_trans (by norm_num) h0)
  have hFhi : |F| ≤ 2 ^ 128 := by
    rw [hF, abs_div, sp1, div_le_iff₀ (by linarith only [s0])]
    exact h2.trans (le_mul_of_one_le_right (by positivity) (by linarith only [s0]))
  set q := val y / val D with hqd
  have hq2 : |q| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub q F
    have h3 : 3 * (1 / 2 ^ 48) * |F| ≤ 1 * |F| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [this, hq, h3]
  obtain ⟨qf, qe⟩ := divM_err m hy df D0 (by
    rw [← hqd]
    exact (hq2.trans (mul_le_mul_of_nonneg_left hFhi (by norm_num))).trans
      (le_trans (by norm_num) big))
  rw [u2, ← hqd] at qe
  refine ⟨qf, ?_⟩
  change |val (ExecFloat.Binary.div y D m) - F| ≤ _
  have h3 := abs_sub_le (val (ExecFloat.Binary.div y D m)) q F
  have h4 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 60 * |F| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hFlo (by positivity))
    norm_num
  have h5 := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have h6 := abs_nonneg F
  linarith only [h3, h4, h5, h6, hη, qe, hq]

/-- **`sqrt1pm1f` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 SqDom sqrt1pm1 SqEnds (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  have hbody : ∀ x : Binary32, F32.Fin32 x → anyF m x =
      if F32.val x < -1 then cF32 0x7fc00000#32 else
        if F32.val x ≠ 0 then F32.rndWF (quotM m (extM m x)) else x := by
    intro x hx
    obtain ⟨yf, yv⟩ := extM_spec m hx
    have c1 := lt_w yf dM1
    push_cast at c1
    have c2 := nz_test yf
    rw [anyF, shG_fin hx]
    unfold bodyM
    change (if decide (extM m x < f64w 0xbff0000000000000) then _ else
      if (if decide (extM m x < f64w 0) then true else decide (f64w 0 < extM m x)) then _ else x) = _
    rw [c2]
    simp only [c1, yv, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : -1 ≤ F32.val x := hd
    rw [hbody x hx, ite_eq_right (not_lt.2 hd')]
    obtain ⟨yf, yv⟩ := extM_spec m hx
    obtain ⟨b1, b2⟩ := val_bounds hx
    rw [zpow_zero, one_mul]
    by_cases h0 : F32.val x = 0
    · rw [ite_eq_right (not_not.2 h0)]
      refine ⟨hx, ?_⟩
      rw [h0, show sqrt1pm1 0 = 0 by unfold sqrt1pm1; rw [add_zero, Real.sqrt_one, sub_self],
        sub_zero, abs_zero]
      have := F32.ulp_ge 0; rw [abs_zero, mul_zero] at this; exact this
    · rw [ite_eq_left h0]
      obtain ⟨qf, qv⟩ := quot_spec m yf (by rw [yv]; exact F32.onGrid_val hx) (by rw [yv]; exact hd')
        (by rw [yv]; exact b2 h0) (by rw [yv]; exact b1)
      rw [yv] at qv
      refine rndW_faithful qf ?_
        (qv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
      unfold sqrt1pm1
      have s0 := Real.sqrt_nonneg (1 + F32.val x)
      have s1 : Real.sqrt (1 + F32.val x) ≤ 2 ^ 65 := by
        rw [show (2 : ℝ) ^ 65 = Real.sqrt (2 ^ 65 * 2 ^ 65) from
          (Real.sqrt_mul_self (by positivity)).symm]
        refine Real.sqrt_le_sqrt (le_trans ?_ (by norm_num : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 65 * 2 ^ 65))
        linarith only [(abs_le.1 b1).2]
      have e : (2 : ℝ) ^ 65 ≤ 2 ^ 126 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have e1 : (1 : ℝ) ≤ 2 ^ 65 := one_le_pow₀ (by norm_num)
      rw [abs_le]; constructor <;> linarith only [s0, s1, e, e1]
  · rw [hbody x hx, ite_eq_left h]; exact nan32
  · rw [hbody x hx, ite_eq_right (by rw [h]; norm_num), ite_eq_right (not_not.2 h)]
  · rw [anyF, shG_inf]; rfl
  · rw [anyF, shG_ninf]; exact nan32

/-! ## The registrations -/

def certified : Certified32 SqDom sqrt1pm1 SqEnds where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := sqrt1pm1f
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 SqDom sqrt1pm1 SqEnds f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofSqrt1pm1f certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Exprel.F32.P0.Any.anyFn_spec"

theorem sqrt1pm1f_alt_any (p : Certified32 SqDom sqrt1pm1 SqEnds) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 SqDom sqrt1pm1 SqEnds (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of both ladders. -/
def altP0 : AltMode32 where
  F := sqrt1pm1f
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofSqrt1pm1f Exprel.F32.P0.Inst.sqrt1pm1f_p0
  alt := alt
  anyMode := sqrt1pm1f_alt_any Exprel.F32.P0.Inst.sqrt1pm1f_p0 rfl
  theorem_ := "Mathri.Special.Exprel.F32.P0.Any.sqrt1pm1f_alt_any"

end Mathri.Special.Exprel.F32.P0.Any
