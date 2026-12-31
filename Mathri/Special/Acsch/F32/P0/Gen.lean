/-
`mathri_acschf_p0` (`anyFn`): `acschf` within an ulp in every rounding mode, without FMA and
with no axiom: `log(t + sqrt(t^2 + 1))`,
`t = 1/|x|`, in binary64 in the caller's mode, on the FMA-free `log` of every mode, with the sign of
`x`, rounded to nearest on its words; from `|x| = 2^14` on, `1/x`.
-/
module

public import Mathri.Special.Acsch.Promise
public import Mathri.Registry.Base
public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Special.F32.AnyLarge
public import Mathri.F32.Cmp
public import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.Special.F32.LogNear

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Acsch.F32.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Special Mathri.Special.AnyRel FloatLib.Floats
open Mathri.Special.F32 (LogAt logAt_any)

/-- The `log` of the caller's mode. -/
def logAny : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "acschf_log_any"

/-- `asinh t` with the sign of `x`, `t` at variable 0, around the `log` `L`. -/
def midIR (L : Fn1D) : Exp [.f64, .u32, .u32, .f32] .f64 :=
  .let_ "w" (.add64 (v# 0)
    (.sqrt64 (.add64 (.mul64 (v# 0) (v# 0)) (.f64 0x3ff0000000000000))))
  (.let_ "y" (call1 "acschf_log_any" L (v# 0))
  (.ite (.ult (v# 4) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))))

/-- The program, `[x]`, around the `log` `L`. -/
def anyIR (L : Fn1D) : Exp [.f32] .f32 :=
  .note (.rem "acsch x = asinh t = log(t + sqrt(t^2 + 1)), t = 1/x, in binary64 in the current mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x46800000#32))
    (.ite (.eq (v# 0) (.word 0#32))
      (.flag .divByZero (v# 2)
        (.ofBits (.or (.and (v# 1) (.word 0x80000000#32)) (.word 0x7f800000#32))))
      (.let_ "t" (.div64 (.f64 0x3ff0000000000000) (.ext (.abs (v# 2))))
        (.let_ "r" (midIR L) (F32.rndWIR (v# 0)))))
    (.ite (.ult (v# 0) (.word 0x7f800001#32))
      (.note (.rem "From |x| = 2^14 on acsch x is 1/x to 2^-27.") <|
        F32.rndWIR (.div64 (.f64 0x3ff0000000000000) (.ext (v# 2))))
      (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_acschf_p0", anyIR logAny⟩

/-- `t + sqrt(t^2 + 1)` in the mode `m`. -/
noncomputable def argM (m : Mode) (t : Binary64) : Binary64 :=
  add64M m t (ExecFloat.Binary.sqrt (add64M m (mul64M m t t)
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) m)

/-- The main path in the mode `m`. -/
noncomputable def midM (m : Mode) (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let t := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (extM m (ExecFloat.Binary.abs x)) m
  F32.rndWF (if (F32.wordOf x).toNat < (0x80000000#32).toNat then L (argM m t) else -(L (argM m t)))

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := F32.wordOf x
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < (0x46800000#32).toNat then
    if ax = 0#32 then ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32 ||| 0x7f800000#32).toNat
    else midM m L x
  else if ax.toNat < (0x7f800001#32).toNat then invM m x
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m (logAny.runM m) x := by
  unfold anyFn Fn1.runM anyIR anyF midM argM invM F32.wordOf
  simp only [midIR, Exp.evalM, Env.get, call1_evalM, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-- **The main path**, `2^-14 ≤ t`. -/
private theorem mid (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) {t : Binary64} {T : ℝ}
    (ht : Rel t T (1 / 2 ^ 50)) (lo : 1 / 2 ^ 14 ≤ T) (hi : T ≤ 2 ^ 149) :
    Rel (L (argM m t)) (Real.arsinh T) (1 / 2 ^ 27) ∧ |Real.arsinh T| ≤ 2 ^ 126 := by
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) lo
  have one := rel_one
  have T2 : T * T ≤ 2 ^ 298 := by
    have := mul_le_mul hi hi T0.le (by positivity)
    exact this.trans (by norm_num)
  have T2l : 1 / 2 ^ 28 ≤ T * T := by
    have := mul_le_mul lo lo (by positivity) T0.le
    exact le_trans (by norm_num) this
  have c500 : ∀ z : ℝ, 1 / 2 ^ 28 ≤ z → z ≤ 2 ^ 300 → Mid z := fun z a b => by
    have z0 : 0 ≤ z := le_trans (by positivity) a
    refine ⟨?_, ?_⟩ <;> rw [abs_of_nonneg z0]
    · exact le_trans (by norm_num) a
    · exact b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s := Rel.mul m (e := 1 / 2 ^ 48) ht ht (by positivity) (by norm_num) (by norm_num)
    (c500 _ T2l (T2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by norm_num)
  have s1 : 1 ≤ T * T + 1 := le_add_of_nonneg_left (mul_self_nonneg T)
  have s2 : T * T + 1 ≤ 2 ^ 300 := by
    have e : (2 : ℝ) ^ 298 + 1 ≤ 2 ^ 300 := by norm_num
    linarith only [e, T2]
  have r := Rel.add m (e := 1 / 2 ^ 47) s (one.mono (by positivity)) (by norm_num)
    (mul_self_nonneg T) zero_le_one (c500 _ (le_trans (by norm_num) s1) s2) (by norm_num)
  set q := Real.sqrt (T * T + 1) with hq
  have q1 : 1 ≤ q := by
    have := Real.sqrt_le_sqrt s1
    rwa [Real.sqrt_one] at this
  have qhi : q ≤ 2 ^ 150 := by
    have := Real.sqrt_le_sqrt s2
    rwa [show (2 : ℝ) ^ 300 = 2 ^ 150 * 2 ^ 150 by rw [← pow_add],
      Real.sqrt_mul_self (by positivity)] at this
  have u := Rel.sqrt m (e := 1 / 2 ^ 46) r (by norm_num) (le_trans zero_le_one s1)
    (c500 q (le_trans (by norm_num) q1) (qhi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by norm_num)
  rw [← hq] at u
  have Thi : T ≤ 2 ^ 150 := hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have Wl : 1 + T ≤ T + q := by linarith only [q1]
  have Wh : T + q ≤ 2 ^ 151 := by
    have e : (2 : ℝ) ^ 150 + 2 ^ 150 = 2 ^ 151 := by norm_num
    linarith only [Thi, qhi, e]
  have W1 : 1 ≤ T + q := by linarith only [Wl, T0]
  have w := Rel.add m (e := 1 / 2 ^ 45) (ht.mono (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 46)) u
    (by norm_num) T0.le (le_trans zero_le_one q1)
    (c500 _ (le_trans (by norm_num) W1) (Wh.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by norm_num)
  have eR : Real.arsinh T = Real.log (T + q) := by
    rw [Real.arsinh, hq, add_comm (T * T), sq]
  have W0 : 0 < T + q := lt_of_lt_of_le one_pos W1
  have llo : 1 / 2 ^ 16 ≤ Real.log (T + q) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos W0)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ W0]
    have h1 : 1 + 1 / 2 ^ 14 ≤ T + q := by linarith only [Wl, lo]
    have h2 := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 16 by norm_num)
    refine le_trans ?_ h2
    norm_num
  have lhi : Real.log (T + q) ≤ 2 ^ 126 := by
    have h1 := Real.log_le_log W0 Wh
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    push_cast at h1
    have h3 : (151 : ℝ) ≤ 2 ^ 126 := by norm_num
    linarith only [h1, h2, h3]
  have l0 : 0 ≤ Real.log (T + q) := le_trans (by positivity) llo
  rw [eR]
  refine ⟨Rel.log hL w le_rfl (le_trans (by norm_num) W1) ?_, ?_⟩
  · rw [abs_of_nonneg l0]; exact llo
  · rw [abs_of_nonneg l0]; exact lhi

/-- **`acschf` within an ulp** in every mode. -/
theorem anyF_spec (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) :
    AcschSpec32 (anyF m L) 0 := by
  have ax : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat
  have c2 : (0x7f800001#32).toNat = 0x7f800001 := rfl
  have c1 : (0x46800000#32).toNat = 0x46800000 := rfl
  have far : F32.wordAbs32 0x46800000 = 2 ^ 14 := by unfold F32.wordAbs32; norm_num
  have nan : ExecFloat.Binary.isNaN
      (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by decide
  have z : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32 = 0#32) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := fun x => by
    rw [← BitVec.toNat_inj, ax]; exact Iff.rfl
  refine ⟨fun x hx h0 => ?_, by cases m <;> rfl, by cases m <;> rfl,
    (show anyF m L F32.inf32 = invM m F32.inf32 from rfl).trans (inv_inf m),
    (show anyF m L F32.ninf32 = invM m F32.ninf32 from rfl).trans (inv_ninf m), fun x hx => ?_⟩
  · have n0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h =>
      h0 (F32.zero_of_magword h).2
    have nf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := by
      have := (F32.fin_iff_word x).1 hx
      have := F32.bits32_lt x; omega
    have X0 : 0 < |F32.val x| := abs_pos.2 h0
    unfold anyF
    simp only [ax, z, c1, c2, ite_eq_right n0, ite_eq_left nf]
    rw [zpow_zero, one_mul]
    by_cases hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x46800000
    · rw [ite_eq_left hf]
      have hi := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).1 hf
      rw [far] at hi
      obtain ⟨af, av⟩ := extM_spec m (F32.abs_fin hx)
      rw [F32.val_abs hx] at av
      have one := rel_one
      have Xlo := abs_lo hx h0
      set X := F32.val x with hX
      set T := 1 / |X| with hT
      have Tlo : 1 / 2 ^ 14 ≤ T := one_div_le_one_div_of_le X0 hi.le
      have Thi : T ≤ 2 ^ 149 := by
        rw [hT, div_le_iff₀ X0]
        have := mul_le_mul_of_nonneg_left Xlo (by positivity : (0 : ℝ) ≤ 2 ^ 149)
        exact le_trans (by norm_num) this
      have aT : |T| = T := abs_of_pos (by positivity)
      have t := Rel.div m (e := 1 / 2 ^ 50) one (.exact af av) le_rfl le_rfl (by positivity)
        (by positivity) X0.ne' ⟨by rw [← hT, aT]; exact le_trans (by norm_num) Tlo,
          by rw [← hT, aT]; exact Thi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
        (by norm_num)
      rw [← hT] at t
      obtain ⟨r, b⟩ := mid m hL t Tlo Thi
      have sg : (F32.wordOf x).toNat < (0x80000000#32).toNat ↔ 0 < X := by
        rw [F32.wordOf_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
        have s := F32.val_word_sign x hx
        constructor
        · intro h; exact lt_of_le_of_ne (s.1 h) (Ne.symm h0)
        · intro h
          by_contra c
          exact absurd (s.2.1 (not_lt.1 c)) (not_le.2 h)
      have odd : Real.arsinh X⁻¹ = if 0 < X then Real.arsinh T else -Real.arsinh T := by
        split
        · rename_i h; rw [hT, abs_of_pos h, one_div]
        · rename_i h
          have h' : X < 0 := lt_of_le_of_ne (not_lt.1 h) h0
          rw [hT, abs_of_neg h', one_div, inv_neg, Real.arsinh_neg, neg_neg]
      unfold midM
      simp only [sg, acschR, odd]
      split
      · exact r.faithful (by norm_num) b
      · refine (show Rel (-(L (argM m _))) (-Real.arsinh T) (1 / 2 ^ 27) from
          ⟨neg_fin r.fin, ?_⟩).faithful (by norm_num) (by rwa [abs_neg])
        rw [val_neg r.fin, abs_neg, neg_sub_neg, abs_sub_comm]; exact r.err
    · rw [ite_eq_right hf]
      have hi : 2 ^ 14 ≤ |F32.val x| := by
        rcases lt_or_eq_of_le (not_lt.1 hf) with h | h
        · have := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).2.2 h
          rw [far] at this; exact this.le
        · have := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).2.1 h.symm
          rw [far] at this; exact this.ge
      refine large m hx hi ?_
      rw [acschR]
      refine arsinh_near ?_
      rw [abs_inv, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hi
  · have n1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := by
      have := F32.nan_ax hx; rwa [ax, c2] at this
    unfold anyF
    simp only [ax, c1, c2,
      ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x46800000 by omega),
      ite_eq_right n1]
    exact nan

theorem anyFn_spec (m : Mode) : AcschSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m (logAny.runM m) from funext (anyFn_runM m)]
  exact anyF_spec m (logAt_any _ m)

/-! ## The registration -/

open Mathri.Registry

def certified : CertifiedAcschf :=
  ⟨anyFn, 0, "Mathri.Special.Acsch.F32.P0.Gen.certified",
    (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32 where
  F := acschf
  onRun f a := match a with
    | .cr => False
    | .p n => AcschSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAcschf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Acsch.F32.P0.Gen.anyFn_spec"

end Mathri.Special.Acsch.F32.P0.Gen
