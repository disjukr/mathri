/-
`mathri_softmax2f_p0_any` (`anyFn`): `softmax2f` within an ulp in every rounding mode, without FMA
and with no axiom, which `mathri_softmax2f_p0` runs outside round-to-nearest: the program of the
name with `exp`'s table and polynomial of every mode (`Mathri.Exp.expE`), in binary64 in the
caller's mode, and rounded to nearest on its words.
-/
module

public import Mathri.Special.Softmax2.Promise
public import Mathri.Special.Softmax2.F32.P0.Gen
public import Mathri.Special.Softmax2.F32.P0.Spec
public import Mathri.Registry.Base
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.Special.F32.AnyRel
public import Mathri.F32.RndW
import Mathri.Special.F32.RoundClose
import Mathri.F32.EFT
import Mathri.F32.Ops
import Mathri.F64.Err

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Softmax2.F32.P0.Any

open Mathri.IR Mathri.F64 Mathri.Special Mathri.Special.AnyRel FloatLib.Floats
open Mathri.Special.Softmax2 Mathri.Special.Softmax2.F32
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

/-- `1/(1 + e^(y - x))` on `[y, x]`, rounded on the words. -/
def kerIR : Exp [.f32, .f32] .f32 :=
  -- d: [d, y, x]
  .note (.rem "1/(1 + e^(y - x)) in binary64 in the current mode.") <|
  .let_ "d" (.sub64 (.ext (v# 0)) (.ext (v# 1)))
  -- c: [c, d, y, x]
  (.let_ "c" (.ite (.lt64 (.f64 w200) (v# 0)) (.f64 w200) (v# 0))
  -- c': [c', c, d, y, x]
  (.let_ "cp" (.ite (.lt64 (v# 0) (.f64 wm200)) (.f64 wm200) (v# 0))
  (.let_ "E" (Exp.expEIR T512)
  (.let_ "r" (.div64 (.f64 F64.wOne64) (.add64 (.f64 F64.wOne64) (v# 0)))
    (F32.rndWIR (v# 0))))))

def anyFn : Fn2 := ⟨"mathri_softmax2f_p0_any", sm2IR "_any" kerIR⟩

/-- The kernel's binary64 value in the mode `m`. -/
noncomputable def kerZ (m : Mode) (x y : Binary32) : Binary64 :=
  ExecFloat.Binary.div (d64 F64.wOne64)
    (add64M m (d64 F64.wOne64) (Exp.expE T512 m (clamp (sub64M m (extM m y) (extM m x))))) m

private theorem kerIR_evalM (m : Mode) (x y : Binary32) :
    kerIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      F32.rndWF (kerZ m x y) := by
  simp only [kerIR, kerZ, clamp, Exp.evalM, Env.get, Exp.expEIR_evalM, F32.rndWIR_evalM,
    decide_eq_true_eq, d64]
  rfl

private theorem sm2IR_evalM (m : Mode) (sfx : String) (ker : Exp [.f32, .f32] .f32)
    {kerF : Binary32 → Binary32 → Binary32}
    (h : ∀ x y : Binary32, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) = kerF x y) (x y : Binary32) :
    (sm2IR sfx ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      sm2Shell kerF x y := by
  obtain rfl : kerF = fun x y => ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) := funext₂ fun x y => (h x y).symm
  rfl

theorem anyFn_runM (m : Mode) (x y : Binary32) :
    anyFn.runM m x y = sm2Shell (fun x y => F32.rndWF (kerZ m x y)) x y :=
  sm2IR_evalM m "_any" kerIR (kerIR_evalM m) x y

/-- **The kernel** is within an ulp. -/
private theorem ker_spec (m : Mode) {x y : Binary32} (fx : F32.Fin32 x) (fy : F32.Fin32 y) :
    F32.Fin32 (F32.rndWF (kerZ m x y)) ∧
      |F32.val (F32.rndWF (kerZ m x y)) - value (F32.val x) (F32.val y)| ≤
        F32.ulp (value (F32.val x) (F32.val y)) := by
  obtain ⟨gx, wx⟩ := extM_spec m fx
  obtain ⟨gy, wy⟩ := extM_spec m fy
  have bx := (F32.abs_val_lt x fx).le
  have by' := (F32.abs_val_lt y fy).le
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 from zpow_natCast 2 128] at bx by'
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1001 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * 2 ^ (-1001 : ℤ) by norm_num]
    linarith only [this]
  have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  obtain ⟨fd, hd⟩ := subM_err m gy gx (by
    rw [wx, wy]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg]
    refine le_trans (b := 2 ^ 129) ?_ (le_trans (by norm_num : (2 : ℝ) ^ 129 ≤ 2 ^ (129 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have : (2 : ℝ) ^ 128 + 2 ^ 128 = 2 ^ 129 := by rw [← two_mul, ← pow_succ']
    linarith only [bx, by', this])
  rw [wx, wy, u2] at hd
  obtain ⟨fc, hc, hcD⟩ := clamp_spec fd (hd.trans (add_le_add_right hη _))
  set c := clamp (sub64M m (extM m y) (extM m x)) with hcdef
  set D := F32.val y - F32.val x with hD
  obtain ⟨fE, hE, hV⟩ := Exp.expE_spec tab512OK m fc (hc.trans_lt (by norm_num))
  have pc := Real.exp_pos (val c)
  have sc := sg_pos (val c)
  have sD := sg_pos D
  have hcl := sg_clamp hcD
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have e200 : Real.exp 200 ≤ 2 ^ 400 := by
    have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le h4 200
    rw [← Real.exp_nat_mul, mul_one, show (4 : ℝ) ^ 200 = 2 ^ 400 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]] at h
    exact h
  have Ehi : Real.exp (val c) ≤ 2 ^ 400 := (Real.exp_le_exp.2 c2).trans e200
  have rE : Rel (Exp.expE T512 m c) (Real.exp (val c)) (5 / 2 ^ 54) :=
    ⟨fE, by rw [abs_of_pos pc]; exact hE⟩
  have one : Rel (d64 F64.wOne64) 1 0 := rel_one
  have mid : ∀ w : ℝ, 1 / 2 ^ 402 ≤ w → w ≤ 2 ^ 402 → Mid w := fun w a b => by
    have w0 : 0 < w := lt_of_lt_of_le (by positivity) a
    rw [show Mid w ↔ 1 / 2 ^ 500 ≤ |w| ∧ |w| ≤ 2 ^ 500 from ⟨fun h => ⟨h.lo, h.hi⟩,
      fun h => ⟨h.1, h.2⟩⟩, abs_of_pos w0]
    exact ⟨le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) a,
      b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have h402 : 1 + Real.exp (val c) ≤ 2 ^ 402 := by
    have e : (2 : ℝ) ^ 402 = 4 * 2 ^ 400 := by rw [show (402 : ℕ) = 400 + 2 from rfl, pow_add]; ring
    have h1 : (1 : ℝ) ≤ 2 ^ 400 := one_le_pow₀ (by norm_num)
    linarith only [e, h1, Ehi]
  have l402 : (1 : ℝ) / 2 ^ 402 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have S := Rel.add m (e := 1 / 2 ^ 49) (one.mono (e' := 5 / 2 ^ 54) (by positivity)) rE
    (by norm_num) zero_le_one pc.le
    (mid _ (by linarith only [l402, pc]) h402) (by norm_num)
  have T0 : 0 < 1 + Real.exp (val c) := by linarith only [pc]
  have Q := Rel.div m (e := 1 / 2 ^ 47) one S le_rfl (by positivity) (by norm_num) (by norm_num)
    T0.ne' (mid _ (one_div_le_one_div_of_le T0 h402)
      (le_trans (by rw [div_le_one T0]; linarith only [pc]) (one_le_pow₀ (by norm_num))))
    (by norm_num)
  change Rel (kerZ m x y) (sg (val c)) (1 / 2 ^ 47) at Q
  have hz := Q.err
  rw [abs_of_pos sc] at hz
  have e1 : (1 : ℝ) / 2 ^ 199 + 1 / 2 ^ 199 ≤ 1 / 2 ^ 152 := by norm_num
  have hz' : |val (kerZ m x y) - sg D| ≤ 1 / 2 ^ 26 * |sg D| + 1 / 2 ^ 152 := by
    rw [abs_of_pos sD]
    have tri := abs_sub_le (val (kerZ m x y)) (sg (val c)) (sg D)
    have := (abs_le.1 hcl).2
    have ha : (0 : ℝ) ≤ 1 / 2 ^ 199 := by positivity
    generalize (1 : ℝ) / 2 ^ 199 = a at *
    generalize (1 : ℝ) / 2 ^ 152 = b at *
    linarith only [tri, hz, hcl, this, sD, e1, ha]
  have h1 := sg_le D
  have zb : |val (kerZ m x y)| ≤ 4 := by
    have := abs_le.1 hz'
    rw [abs_of_pos sD] at this
    have e2 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [this.1, this.2, h1, sD, e2]
  obtain ⟨f, near⟩ := F32.rndWF_spec Q.fin (by
    rw [F32.posMax_eq]; exact zb.trans (by norm_num))
  rw [sg_eq]
  exact ⟨f, F32.faithful_of_le near (F32.half_ulp_of_close hz')⟩

/-- **`softmax2f` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Softmax2Spec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = sm2Shell (fun x y => F32.rndWF (kerZ m x y)) from
    funext₂ fun x y => anyFn_runM m x y]
  refine ⟨fun x y fx fy => ?_, sm2Shell_ends _⟩
  rw [sm2Shell_fin _ fx fy, zpow_zero, one_mul]
  exact ker_spec m fx fy

/-! ## The registrations -/

open Mathri.Registry

def certified : CertifiedSoftmax2f :=
  ⟨anyFn, 0, "Mathri.Special.Softmax2.F32.P0.Any.certified",
    (funext₂ anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32Of2 where
  F := Softmax2.softmax2f
  onRun f a := match a with
    | .cr => Softmax2Spec32CR f
    | .p n => Softmax2Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Softmax2.ofSoftmax2f certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Softmax2.F32.P0.Any.anyFn_spec"

/-- `mathri_softmax2f_p0`, `alt` outside round-to-nearest. -/
def altP0 : AltMode32Of2 :=
  alt.alt (Softmax2.ofSoftmax2f Gen.certified) rfl "Mathri.Special.Softmax2.F32.P0.Any.altP0"

/-- The same without FMA. -/
def altP0NoFma : AltMode32Of2 :=
  alt.alt (Softmax2.ofSoftmax2f Gen.noFma) rfl "Mathri.Special.Softmax2.F32.P0.Any.altP0NoFma"

end Mathri.Special.Softmax2.F32.P0.Any
