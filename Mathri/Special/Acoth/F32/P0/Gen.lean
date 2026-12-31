/-
`mathri_acothf_p0` (`anyFn`): `acothf` within an ulp in every rounding mode, without FMA and
with no axiom: `log((x + 1)/(x - 1))/2` in
binary64 in the caller's mode, on the FMA-free `log` of every mode, rounded to nearest on its words;
from `|x| = 2^14` on, `1/x`.
-/
module

public import Mathri.Special.Acoth.Promise
public import Mathri.Special.F32.AnyLarge
public import Mathri.Registry.Base
public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.LogNear
import Mathri.F32.Class
public import Mathri.F32.Cmp
public import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.Sign

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Acoth.F32.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Special Mathri.Special.AnyRel FloatLib.Floats
open Mathri.Special.F32 (LogAt logAt_any)

/-- The `log` of the caller's mode. -/
def logAny : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "acothf_log_any"

/-- `log((y + 1)/(y - 1))/2`, `y` at variable 0. -/
def midIR (L : Fn1D) : Exp [.f64, .u32, .u32, .f32] .f64 :=
  .let_ "w" (.div64 (.add64 (v# 0) (.f64 0x3ff0000000000000))
    (.sub64 (v# 0) (.f64 0x3ff0000000000000)))
  (.mul64 (call1 "acothf_log_any" L (v# 0)) (.f64 0x3fe0000000000000))

/-- The program, `[x]`, around the `log` `L`. -/
def anyIR (L : Fn1D) : Exp [.f32] .f32 :=
  .note (.rem "acoth x = log((x + 1)/(x - 1))/2, in binary64 in the current mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.word 0x3f800000#32) (v# 0))
    (.ite (.ult (v# 0) (.word 0x46800000#32))
      (.let_ "y" (.ext (v# 2)) (.let_ "r" (midIR L) (F32.rndWIR (v# 0))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.note (.rem "From |x| = 2^14 on acoth x is 1/x to 2^-27.") <|
          F32.rndWIR (.div64 (.f64 0x3ff0000000000000) (.ext (v# 2))))
        (.ofBits (.word 0x7fc00000#32))))
    (.ite (.eq (v# 0) (.word 0x3f800000#32))
      (.flag .divByZero (v# 2)
        (.ofBits (.or (.and (v# 1) (.word 0x80000000#32)) (.word 0x7f800000#32))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

def anyFn : Fn1 := ⟨"mathri_acothf_p0", anyIR logAny⟩

/-- `log((y + 1)/(y - 1))/2` in the mode `m`. -/
noncomputable def midM (m : Mode) (L : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  mul64M m (L (ExecFloat.Binary.div (add64M m y (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))
      (sub64M m y (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) m))
    (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := F32.wordOf x
  let ax := ux &&& 0x7fffffff#32
  if (0x3f800000#32).toNat < ax.toNat then
    if ax.toNat < (0x46800000#32).toNat then F32.rndWF (midM m L (extM m x))
    else if ax.toNat < (0x7f800001#32).toNat then invM m x
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if ax = 0x3f800000#32 then
    ExecFloat.Binary.ofNatBits (ux &&& 0x80000000#32 ||| 0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m (logAny.runM m) x := by
  unfold anyFn Fn1.runM anyIR anyF midM invM F32.wordOf
  simp only [midIR, Exp.evalM, Env.get, call1_evalM, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-- `(X + 1)/(X - 1)` for `1 + 2^-23 ≤ |X| ≤ 2^14`. -/
private theorem quot_bounds {X : ℝ} (h1 : 1 + 1 / 2 ^ 23 ≤ |X|) (h2 : |X| ≤ 2 ^ 14) :
    1 / 2 ^ 100 ≤ (X + 1) / (X - 1) ∧ 1 / 2 ^ 16 ≤ |Real.log ((X + 1) / (X - 1))| ∧
      |Real.log ((X + 1) / (X - 1))| ≤ 2 ^ 101 ∧ 1 / 2 ^ 23 ≤ |X + 1| ∧ |X + 1| ≤ 2 ^ 15 ∧
      1 / 2 ^ 23 ≤ |X - 1| ∧ |X - 1| ≤ 2 ^ 15 := by
  have pm : ∀ a : ℝ, 1 + 1 / 2 ^ 23 ≤ a → a ≤ 2 ^ 14 →
      1 / 2 ^ 100 ≤ (a + 1) / (a - 1) ∧ 1 / 2 ^ 100 ≤ (a - 1) / (a + 1) ∧
      1 / 2 ^ 16 ≤ Real.log ((a + 1) / (a - 1)) ∧ Real.log ((a + 1) / (a - 1)) ≤ 2 ^ 101 := by
    intro a a1 a2
    have am : 1 / 2 ^ 23 ≤ a - 1 := by linarith only [a1]
    have am0 : 0 < a - 1 := lt_of_lt_of_le (by positivity) am
    have ap : 0 < a + 1 := by linarith only [am0]
    have q1 : 1 ≤ (a + 1) / (a - 1) := by rw [one_le_div am0]; linarith only []
    have qhi : (a + 1) / (a - 1) ≤ 2 ^ 39 := by
      rw [div_le_iff₀ am0]
      have := mul_le_mul_of_nonneg_left am (by positivity : (0 : ℝ) ≤ 2 ^ 39)
      have e : (2 : ℝ) ^ 39 * (1 / 2 ^ 23) = 2 ^ 16 := by norm_num
      have e' : (2 : ℝ) ^ 14 + 1 ≤ 2 ^ 16 := by norm_num
      linarith only [this, e, e', a2]
    have q0 : 0 < (a + 1) / (a - 1) := lt_of_lt_of_le one_pos q1
    refine ⟨le_trans (by norm_num) q1, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ ap]
      refine le_trans ?_ am
      have := mul_le_mul_of_nonneg_left (show a + 1 ≤ 2 ^ 15 by
        have e' : (2 : ℝ) ^ 14 + 1 ≤ 2 ^ 15 := by norm_num
        linarith only [e', a2]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
      exact this.trans (by norm_num)
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos q0)
      have e : 1 - ((a + 1) / (a - 1))⁻¹ = 2 / (a + 1) := by
        have : a + 1 ≠ 0 := ap.ne'
        rw [inv_div]; field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) ap]
      have e' : (2 : ℝ) ^ 14 + 1 ≤ 2 * 2 ^ 16 := by norm_num
      linarith only [e', a2]
    · refine (Real.log_le_sub_one_of_pos q0).trans ?_
      have e : (2 : ℝ) ^ 39 ≤ 2 ^ 101 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [e, qhi]
  have e15 : (2 : ℝ) ^ 14 + 1 ≤ 2 ^ 15 := by norm_num
  have e23 : (1 : ℝ) / 2 ^ 23 ≤ 1 := by norm_num
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 23 := by positivity
  rcases le_total 0 X with h | h
  · rw [abs_of_nonneg h] at h1 h2
    obtain ⟨a, -, c, d⟩ := pm X h1 h2
    have l0 : (0 : ℝ) ≤ Real.log ((X + 1) / (X - 1)) := le_trans (by positivity) c
    rw [abs_of_nonneg l0, abs_of_nonneg (show 0 ≤ X + 1 by linarith only [h]),
      abs_of_nonneg (show 0 ≤ X - 1 by linarith only [h1, e0])]
    exact ⟨a, c, d, by linarith only [h, e23], by linarith only [h2, e15], by linarith only [h1],
      by linarith only [h2, e15]⟩
  · rw [abs_of_nonpos h] at h1 h2
    obtain ⟨-, b, c, d⟩ := pm (-X) h1 h2
    have e : (X + 1) / (X - 1) = (-X - 1) / (-X + 1) := by
      rw [show -X - 1 = -(X + 1) by ring, show -X + 1 = -(X - 1) by ring, neg_div_neg_eq]
    have el : Real.log ((X + 1) / (X - 1)) = -Real.log ((-X + 1) / (-X - 1)) := by
      rw [e, ← Real.log_inv, inv_div]
    have l0 : (0 : ℝ) ≤ Real.log ((-X + 1) / (-X - 1)) := le_trans (by positivity) c
    rw [el, abs_neg, abs_of_nonneg l0, e, abs_of_nonpos (show X + 1 ≤ 0 by linarith only [h1, e0]),
      abs_of_nonpos (show X - 1 ≤ 0 by linarith only [h])]
    exact ⟨b, c, d, by linarith only [h1], by linarith only [h2, h, e15], by linarith only [h, e23],
      by linarith only [h2, e15]⟩

/-- **The middle range**, `1 + 2^-23 ≤ |x| ≤ 2^14`. -/
private theorem mid (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) {y : Binary64}
    (hy : Fin64 y) (h1 : 1 + 1 / 2 ^ 23 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 14) :
    Rel (midM m L y) (acothR (val y)) (1 / 2 ^ 25) ∧ |acothR (val y)| ≤ 2 ^ 126 := by
  set X := val y with hX
  obtain ⟨q1, l1, l2, p1, p2, m1, m2⟩ := quot_bounds h1 h2
  have X1 : 1 < |X| := lt_of_lt_of_le (lt_add_of_pos_right 1 (by positivity)) h1
  have X0 : X ≠ 0 := abs_pos.1 (one_pos.trans X1)
  have xm : X - 1 ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) m1)
  set Q := (X + 1) / (X - 1) with hQ
  have eR : acothR X = Real.log Q * (1 / 2) := by
    have hi : |X⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ X1.le
    rw [acothR, Real.artanh_eq_half_log (abs_le.1 hi), mul_comm]
    congr 2
    rw [hQ]; field_simp
  have big : (2 : ℝ) ^ 101 ≤ 2 ^ 126 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have c500 : ∀ z : ℝ, 1 / 2 ^ 101 ≤ |z| → |z| ≤ 2 ^ 101 → Mid z := fun z a b =>
    ⟨le_trans (by norm_num) a, b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have small : ∀ z : ℝ, 1 / 2 ^ 23 ≤ |z| → |z| ≤ 2 ^ 15 → Mid z := fun z a b =>
    c500 z (le_trans (by norm_num) a) (b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have one := rel_one
  have ry : Rel y X 0 := .exact hy hX.symm
  have a := Rel.addx m (e := 1 / 2 ^ 50) ry one (small _ p1 p2) le_rfl
  have b := Rel.subx m (e := 1 / 2 ^ 50) ry one (small _ m1 m2) le_rfl
  have Qa : |Q| = |X + 1| / |X - 1| := by rw [hQ, abs_div]
  have q := Rel.div m (e := 1 / 2 ^ 45) a b (by positivity) (by positivity) (by norm_num)
    (by norm_num) xm (c500 Q (by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) q1)]; exact le_trans (by norm_num) q1) (by
      rw [Qa, div_le_iff₀ (lt_of_lt_of_le (by positivity) m1)]
      refine p2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left m1 (by positivity)))
      norm_num)) (by norm_num)
  have l := Rel.log hL q le_rfl q1 l1
  have half : Rel (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) (1 / 2) 0 :=
    .word (q := 1 / 2) (by decide +kernel) (by norm_num)
  have lh : Mid (Real.log Q * (1 / 2)) := by
    have e : |Real.log Q * (1 / 2)| = |Real.log Q| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    refine ⟨?_, ?_⟩
    · rw [e]
      exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 16 / 2)
        (div_le_div_of_nonneg_right l1 (by norm_num))
    · rw [e]
      have := abs_nonneg (Real.log Q)
      exact le_trans (show |Real.log Q| / 2 ≤ 2 ^ 101 by linarith only [this, l2])
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [eR]
  refine ⟨Rel.mul m (e := 1 / 2 ^ 25) l half (by positivity) (by norm_num) (by norm_num) lh
    (by norm_num), ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := abs_nonneg (Real.log Q)
  linarith only [this, l2, big]

/-- **`acothf` within an ulp** in every mode. -/
theorem anyF_spec (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) :
    AcothSpec32 (anyF m L) 0 := by
  have one : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  have one' : F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by unfold F32.wordAbs32; norm_num
  have far : F32.wordAbs32 0x46800000 = 2 ^ 14 := by unfold F32.wordAbs32; norm_num
  have ax : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat
  have en : ∀ x : Binary32, (F32.wordOf x &&& 0x7fffffff#32 = 0x3f800000#32) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := fun x => by
    rw [← BitVec.toNat_inj, ax]; exact Iff.rfl
  have c0 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have c1 : (0x46800000#32).toNat = 0x46800000 := rfl
  have c2 : (0x7f800001#32).toNat = 0x7f800001 := rfl
  have nan : ExecFloat.Binary.isNaN
      (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by decide
  refine ⟨fun x hx h1 => ?_, by cases m <;> rfl, by cases m <;> rfl,
    (show anyF m L F32.inf32 = invM m F32.inf32 from rfl).trans (inv_inf m),
    (show anyF m L F32.ninf32 = invM m F32.ninf32 from rfl).trans (inv_ninf m),
    fun x hx h1 => ?_, fun x hx => ?_⟩
  · have fw := (F32.fin_iff_word x).1 hx
    have n1 : 0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra c
      rcases lt_or_eq_of_le (not_lt.1 c) with h | h
      · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 h
        rw [one] at this; exact lt_asymm h1 this
      · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 h
        rw [one] at this; exact h1.ne' this
    have lo : 1 + 1 / 2 ^ 23 ≤ |F32.val x| := by
      rcases lt_or_eq_of_le (show 0x3f800001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 from n1) with
        h | h
      · have := (F32.word_cmp32 hx (c := 0x3f800001) (by norm_num)).2.2 h
        rw [one'] at this; exact this.le
      · have := (F32.word_cmp32 hx (c := 0x3f800001) (by norm_num)).2.1 h.symm
        rw [one'] at this; exact this.ge
    have nf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := by
      have := F32.bits32_lt x; omega
    unfold anyF
    simp only [ax, c0, c1, c2, ite_eq_left n1, ite_eq_left nf]
    by_cases hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x46800000
    · rw [ite_eq_left hf]
      have hi := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).1 hf
      rw [far] at hi
      obtain ⟨yf, yv⟩ := extM_spec m hx
      obtain ⟨r, b⟩ := mid m hL yf (by rw [yv]; exact lo) (by rw [yv]; exact hi.le)
      rw [yv] at r b
      rw [zpow_zero, one_mul]
      exact r.faithful le_rfl b
    · rw [ite_eq_right hf]
      have hi : 2 ^ 14 ≤ |F32.val x| := by
        rcases lt_or_eq_of_le (not_lt.1 hf) with h | h
        · have := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).2.2 h
          rw [far] at this; exact this.le
        · have := (F32.word_cmp32 hx (c := 0x46800000) (by norm_num)).2.1 h.symm
          rw [far] at this; exact this.ge
      rw [zpow_zero, one_mul]
      refine large m hx hi ?_
      rw [acothR]
      refine artanh_near ?_
      rw [abs_inv, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hi
  · have n1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
      by_contra c
      rcases lt_or_eq_of_le (not_lt.1 c) with h | h
      · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.2 h
        rw [one] at this; exact lt_asymm h1 this
      · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 h.symm
        rw [one] at this; exact h1.ne this
    unfold anyF
    simp only [ax, en, c0, ite_eq_right (not_lt.2 n1.le), ite_eq_right n1.ne]
    exact nan
  · have n1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800001 := by
      have := F32.nan_ax hx; rwa [ax, c2] at this
    unfold anyF
    simp only [ax, c0, c1, c2,
      ite_eq_left (show 0x3f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega),
      ite_eq_right (show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x46800000 by omega),
      ite_eq_right n1]
    exact nan

/-- **`acothf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : AcothSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m (logAny.runM m) from funext (anyFn_runM m)]
  exact anyF_spec m (logAt_any _ m)

/-! ## The registration -/

open Mathri.Registry

def certified : CertifiedAcothf :=
  ⟨anyFn, 0, "Mathri.Special.Acoth.F32.P0.Gen.certified",
    (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32 where
  F := acothf
  onRun f a := match a with
    | .cr => False
    | .p n => AcothSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAcothf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Acoth.F32.P0.Gen.anyFn_spec"

end Mathri.Special.Acoth.F32.P0.Gen
