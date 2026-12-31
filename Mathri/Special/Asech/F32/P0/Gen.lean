/-
`mathri_asechf_p0` (`anyFn`): `asechf` within an ulp in every rounding mode, without FMA and
with no axiom:
`log((1 + sqrt((1 - x)(1 + x)))/x)` in binary64 in the caller's mode, on the FMA-free `log` of every
mode, rounded to nearest on its words.
-/
module

public import Mathri.Special.Asech.Promise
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

namespace Mathri.Special.Asech.F32.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Special Mathri.Special.AnyRel FloatLib.Floats
open Mathri.Special.F32 (LogAt logAt_any)

/-- The `log` of the caller's mode. -/
def logAny : Fn1D := Mathri.Log.F64.AnyMode.NoFma.Inst.any "asechf_log_any"

/-- `log((1 + sqrt((1 - y)(1 + y)))/y)`, `y` at variable 0. -/
def midIR (L : Fn1D) : Exp [.f64, .u32, .f32] .f64 :=
  .let_ "s" (.sqrt64 (.mul64 (.sub64 (.f64 0x3ff0000000000000) (v# 0))
    (.add64 (.f64 0x3ff0000000000000) (v# 0))))
  (.let_ "w" (.div64 (.add64 (.f64 0x3ff0000000000000) (v# 0)) (v# 1))
  (call1 "asechf_log_any" L (v# 0)))

/-- The program, `[x]`, around the `log` `L`. -/
def anyIR (L : Fn1D) : Exp [.f32] .f32 :=
  .note (.rem "asech x = log((1 + sqrt((1 - x)(1 + x)))/x), in binary64 in the current mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (v# 0) (.word 0x3f800000#32))
    (.ite (.eq (v# 0) (.word 0#32))
      (.flag .divByZero (v# 1) (.ofBits (.word 0x7f800000#32)))
      (.let_ "y" (.ext (v# 1)) (.let_ "r" (midIR L) (F32.rndWIR (v# 0)))))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.ofBits (.word 0#32))
      (.ite (.eq (v# 0) (.word 0x80000000#32))
        (.flag .divByZero (v# 1) (.ofBits (.word 0x7f800000#32)))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

def anyFn : Fn1 := ⟨"mathri_asechf_p0", anyIR logAny⟩

/-- `(1 + sqrt((1 - y)(1 + y)))/y` in the mode `m`. -/
noncomputable def argM (m : Mode) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.div (add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (ExecFloat.Binary.sqrt (mul64M m
      (sub64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y)
      (add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y)) m)) y m

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := F32.wordOf x
  if ux.toNat < (0x3f800000#32).toNat then
    if ux = 0#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else F32.rndWF (L (argM m (extM m x)))
  else if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
  else if ux = 0x80000000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m (logAny.runM m) x := by
  unfold anyFn Fn1.runM anyIR anyF argM F32.wordOf
  simp only [midIR, Exp.evalM, Env.get, call1_evalM, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-- **The main path**, `0 < x < 1`. -/
private theorem mid (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) {y : Binary64} {X : ℝ}
    (hy : Rel y X 0) (lo : 1 / 2 ^ 149 ≤ X) (hi : X ≤ 1 - 1 / 2 ^ 24) :
    Rel (L (argM m y)) (Real.arcosh X⁻¹) (1 / 2 ^ 27) ∧ |Real.arcosh X⁻¹| ≤ 2 ^ 126 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  have one := rel_one
  have X1 : X ≤ 1 := hi.trans (sub_le_self 1 (by positivity))
  have d1 : 1 / 2 ^ 24 ≤ 1 - X := by linarith only [hi]
  have d2 : 1 - X ≤ 1 := by linarith only [X0]
  have s1 : 1 ≤ 1 + X := by linarith only [X0]
  have s2 : 1 + X ≤ 2 := by linarith only [X1]
  have c500 : ∀ z : ℝ, 1 / 2 ^ 30 ≤ z → z ≤ 2 ^ 300 → Mid z := fun z a b => by
    have z0 : 0 ≤ z := le_trans (by positivity) a
    refine ⟨?_, ?_⟩ <;> rw [abs_of_nonneg z0]
    · exact le_trans (by norm_num) a
    · exact b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ≤ 2 ^ 300 := le_self_pow₀ (by norm_num) (by norm_num)
  have one_big : (1 : ℝ) ≤ 2 ^ 300 := one_le_pow₀ (by norm_num)
  have a := Rel.subx m (e := 1 / 2 ^ 50) one hy
    (c500 _ (le_trans (by norm_num) d1) (d2.trans one_big)) le_rfl
  have b := Rel.addx m (e := 1 / 2 ^ 50) one hy
    (c500 _ (le_trans (by norm_num) s1) (s2.trans big)) le_rfl
  set p := (1 - X) * (1 + X) with hp
  have p1 : 1 / 2 ^ 24 ≤ p := by
    have := mul_le_mul d1 s1 zero_le_one (le_trans (by positivity) d1)
    rwa [mul_one] at this
  have p2 : p ≤ 2 := by
    have := mul_le_mul d2 s2 (le_trans zero_le_one s1) zero_le_one
    rwa [one_mul] at this
  have pr := Rel.mul m (e := 1 / 2 ^ 48) a b (by positivity) (by norm_num) (by norm_num)
    (c500 p (le_trans (by norm_num) p1) (p2.trans big)) (by norm_num)
  set q := Real.sqrt p with hq
  have q1 : 1 / 2 ^ 12 ≤ q := by
    have := Real.sqrt_le_sqrt p1
    rwa [show (1 : ℝ) / 2 ^ 24 = (1 / 2 ^ 12) * (1 / 2 ^ 12) by rw [div_mul_div_comm, ← pow_add, one_mul],
      Real.sqrt_mul_self (by positivity)] at this
  have q2 : q ≤ 2 := by
    have := Real.sqrt_le_sqrt (p2.trans (show (2 : ℝ) ≤ 2 * 2 by norm_num))
    rwa [Real.sqrt_mul_self (by norm_num)] at this
  have q0 : 0 ≤ q := le_trans (by positivity) q1
  have u := Rel.sqrt m (e := 1 / 2 ^ 47) pr (by norm_num) (le_trans (by positivity) p1)
    (c500 q (le_trans (by norm_num) q1) (q2.trans big)) (by norm_num)
  rw [← hq] at u
  have n := Rel.add m (e := 1 / 2 ^ 46) (one.mono (by positivity)) u (by norm_num) zero_le_one q0
    (c500 (1 + q) (le_trans (by norm_num) (le_add_of_nonneg_right q0))
      (le_trans (show 1 + q ≤ 4 by linarith only [q2])
        (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ 300 by norm_num)))))
    (by norm_num)
  set W := (1 + q) / X with hW
  have Wl : 1 + q ≤ W := by
    rw [hW, le_div_iff₀ X0]
    exact mul_le_of_le_one_right (le_trans zero_le_one (le_add_of_nonneg_right q0)) X1
  have Wh : W ≤ 2 ^ 151 := by
    rw [hW, div_le_iff₀ X0]
    have h1 := mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ 2 ^ 151)
    have e : (2 : ℝ) ^ 151 * (1 / 2 ^ 149) = 4 := by norm_num
    linarith only [h1, e, q2]
  have W1 : 1 ≤ W := le_trans (le_add_of_nonneg_right q0) Wl
  have w := Rel.div m (e := 1 / 2 ^ 45) n hy
    (by positivity) le_rfl (by norm_num) (by positivity) X0.ne'
    (c500 W (le_trans (by norm_num) W1) (Wh.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (by norm_num)
  have eR : Real.arcosh X⁻¹ = Real.log W := by
    have e : (X⁻¹) ^ 2 - 1 = p / (X * X) := by rw [hp]; field_simp; ring
    rw [Real.arcosh, e, Real.sqrt_div (le_trans (by positivity) p1), Real.sqrt_mul_self X0.le,
      ← hq, hW]
    congr 1
    field_simp
  have W0 : 0 < W := lt_of_lt_of_le one_pos W1
  have llo : 1 / 2 ^ 16 ≤ Real.log W := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos W0)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ W0]
    have h1 : 1 + 1 / 2 ^ 12 ≤ W := by linarith only [Wl, q1]
    have h2 := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 16 by norm_num)
    refine le_trans ?_ h2
    norm_num
  have lhi : Real.log W ≤ 2 ^ 126 := by
    have h1 := Real.log_le_log W0 Wh
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    push_cast at h1
    have h3 : (151 : ℝ) ≤ 2 ^ 126 := by norm_num
    linarith only [h1, h2, h3]
  have l0 : 0 ≤ Real.log W := le_trans (by positivity) llo
  rw [eR]
  refine ⟨Rel.log hL w le_rfl (le_trans (by norm_num) W1) ?_, ?_⟩
  · rw [abs_of_nonneg l0]; exact llo
  · rw [abs_of_nonneg l0]; exact lhi

/-- **`asechf` within an ulp** in every mode. -/
theorem anyF_spec (m : Mode) {L : Binary64 → Binary64} (hL : LogAt L) :
    AsechSpec32 (anyF m L) 0 := by
  have c0 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have one : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  have nan : ExecFloat.Binary.isNaN
      (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat : Binary32) = true := by decide
  have eq : ∀ (x : Binary32) (w : ℕ), w < 2 ^ 32 →
      (F32.wordOf x = BitVec.ofNat 32 w ↔ ExecFloat.Binary.toNatBits x = w) := fun x w hw => by
    rw [← BitVec.toNat_inj, F32.wordOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  -- the words of `[0, 1)`
  have low : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.val x < 1 →
      ExecFloat.Binary.toNatBits x < 0x3f800000 ∧ ExecFloat.Binary.toNatBits x ≠ 0 := by
    intro x hx h0 h1
    have s := F32.val_word_sign x hx
    have n31 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra c
      exact absurd (s.2.1 (not_lt.1 c)) (not_le.2 h0)
    have em : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt n31
    refine ⟨?_, fun h => h0.ne' (s.2.2.2 (by rw [em, h]))⟩
    by_contra c
    rcases lt_or_eq_of_le (not_lt.1 c) with h | h
    · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.2 (by rwa [em])
      rw [one, abs_of_pos h0] at this; exact lt_asymm h1 this
    · have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 (by rw [em, h])
      rw [one, abs_of_pos h0] at this; exact h1.ne this
  refine ⟨fun x hx h0 h1 => ?_, by cases m <;> rfl, fun x hx h0 => ?_, fun x h => ?_⟩
  · obtain ⟨n1, n0⟩ := low x hx h0 h1
    unfold anyF
    simp only [F32.wordOf_toNat, c0, ite_eq_left n1,
      ite_eq_right (mt (eq x 0 (by norm_num)).1 n0)]
    obtain ⟨yf, yv⟩ := extM_spec m hx
    have lo := abs_lo hx h0.ne'
    rw [abs_of_pos h0] at lo
    have hi : F32.val x ≤ 1 - 1 / 2 ^ 24 := by
      have n31 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 :=
        lt_of_le_of_lt (Nat.mod_le _ _) n1
      have := F32.word_lt_le32 hx (c := 0x3f800000) (by norm_num) n31
      rw [abs_of_pos h0, show F32.wordAbs32 (0x3f800000 - 1) = 1 - 1 / 2 ^ 24 by
        unfold F32.wordAbs32; norm_num] at this
      exact this
    obtain ⟨r, b⟩ := mid m hL (.exact yf yv) lo hi
    rw [zpow_zero, one_mul, asechR]
    exact r.faithful (by norm_num) b
  · have s := F32.val_word_sign x hx
    have w0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra c; exact s.2.2.1 c h0
    have := F32.bits32_lt x
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
        ExecFloat.Binary.toNatBits x = 0x80000000) with h | h
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; cases m <;> rfl
    · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; cases m <;> rfl
  · have hw := F32.bits32_lt x
    have n1 : ¬ ExecFloat.Binary.toNatBits x < 0x3f800000 := by
      intro c
      have em : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
        Nat.mod_eq_of_lt (by omega)
      have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
      have s := F32.val_word_sign x hx
      have le := F32.word_lt_le32 hx (c := 0x3f800000) (by norm_num) (by rw [em]; exact c)
      rw [show F32.wordAbs32 (0x3f800000 - 1) = 1 - 1 / 2 ^ 24 by
        unfold F32.wordAbs32; norm_num] at le
      refine h ⟨hx, s.1 (by omega), ?_⟩
      exact (le_abs_self _).trans (le.trans (sub_le_self 1 (by positivity)))
    have n2 : ExecFloat.Binary.toNatBits x ≠ 0x3f800000 := by
      intro c
      have em : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by omega
      have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
      have s := F32.val_word_sign x hx
      have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).2.1 em
      rw [one] at this
      have p := s.1 (by omega)
      rw [abs_of_nonneg p] at this
      exact h ⟨hx, p, this.le⟩
    have n3 : ExecFloat.Binary.toNatBits x ≠ 0x80000000 := by
      intro c
      have em : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by omega
      obtain ⟨hx, hv⟩ := F32.zero_of_magword em
      exact h ⟨hx, hv.ge, hv.le.trans zero_le_one⟩
    unfold anyF
    simp only [F32.wordOf_toNat, c0, ite_eq_right n1,
      ite_eq_right (mt (eq x 0x3f800000 (by norm_num)).1 n2),
      ite_eq_right (mt (eq x 0x80000000 (by norm_num)).1 n3)]
    exact nan

theorem anyFn_spec (m : Mode) : AsechSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m (logAny.runM m) from funext (anyFn_runM m)]
  exact anyF_spec m (logAt_any _ m)

/-! ## The registration -/

open Mathri.Registry

def certified : CertifiedAsechf :=
  ⟨anyFn, 0, "Mathri.Special.Asech.F32.P0.Gen.certified",
    (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest⟩

def alt : AnyMode32 where
  F := asechf
  onRun f a := match a with
    | .cr => False
    | .p n => AsechSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAsechf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Asech.F32.P0.Gen.anyFn_spec"

end Mathri.Special.Asech.F32.P0.Gen
