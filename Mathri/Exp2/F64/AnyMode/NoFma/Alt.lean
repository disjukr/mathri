/-
The fast path of the directed roundings of `exp_cr`, `exp2_cr` and `exp10_cr` without FMA (`altIR`),
over the FMA-free any-mode kernel of the base: below the word `T` one step off `1`
(`Mathri.F64.oneStepM`), else the rounding test of `Mathri.Exp.acTest` on the kernel's `(th, fl, sb)`.
The kernel runs on `1` in the tiny lanes, where its products do not underflow.
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.F64.TinyStep
public import Mathri.F64.Scale
public import Mathri.Promise.AltDir64
import Mathri.Exp.F64.CR.AnySpec
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Exp (acTest acTest_spec isRound_of_normal wE61)

/-- A kernel: `(th, fl, sb)`. -/
abbrev Ker := Mode → Binary64 → Binary64 × Binary64 × BitVec 64

/-- A kernel program. -/
abbrev KerIR := ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])

/-- `kerIR` computes `ker`. -/
def Computes (ker : Ker) (kerIR : KerIR) : Prop :=
  ∀ (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    (kerIR (Γ := Γ)).evalM m pool (.cons x ρ) = ((ker m x).1, (ker m x).2.1, (ker m x).2.2, ())

/-- The program on `x` (variable 0), with tiny arguments below the word `T`. -/
def altIR (kerIR : KerIR) (T : BitVec 64) : Exp [.f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- y: [y, ax, x]
  (.note (.rem "Tiny arguments take one step off 1 below; the kernel runs on 1 in their place.") <|
    .let_ "y" (.ite (.ult (v# 0) (.word T)) (.f64 0x3ff0000000000000) (v# 1))
  -- [sb, fl, th, y, ax, x]
  (.unpack (names := ["th", "fl", "sb"]) kerIR
  (.note (.rem "Rounding test: lb and ub are th + fl moved down and up by e = th*2^-61.") <|
    .let_ "e" (.mul64 (v# 2) (.f64 wE61))
  -- lb: [e, sb, fl, th, y, ax, x]
  (.let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0)))
  -- ub: [lb, e, sb, fl, th, y, ax, x]
  (.let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1)))
  -- [ub, lb, e, sb, fl, th, y, ax, x]
  (.note (.rem "If they round differently, return NaN (undecided), else scale lb by 2^ie.") <|
    .let_ "r" (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (scaleIR (v# 1) (v# 3)))
  -- [r, ub, lb, e, sb, fl, th, y, ax, x]
  (.ite (.ult (v# 8) (.word T))
    (.note (.rem "Tiny x: the value is 1 moved toward x's side by less than half a step.") <|
      .ite (.ult (.bits64 (v# 9)) (.word 0x8000000000000000#64))
        (oneStepIR true (.and (v# 8) (.word 0x3fffffffffffffff#64)))
        (oneStepIR false (.and (v# 8) (.word 0x3fffffffffffffff#64))))
    (v# 0))))))))

/-- The program, named `name`. -/
def altFn (kerIR : KerIR) (T : BitVec 64) (name : String) : Fn1D := ⟨name, altIR kerIR T⟩

theorem altFn_runM {ker : Ker} {kerIR : KerIR} (hk : Computes ker kerIR) (T : BitVec 64)
    (name : String) (m : Mode) (x : Binary64) :
    (altFn kerIR T name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < T.toNat
      then
        if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 then oneStepM m true
        else oneStepM m false
      else acTest m (ker m x) := by
  have hm : ∀ a : BitVec 64, (a &&& 0x3fffffffffffffff#64).toNat < 2 ^ 62 := fun a => by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have h63 : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  unfold altFn altIR Fn1D.runM
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < T.toNat
  · rw [ite_eq_left h]
    simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true h, ite_true]
    refine (ite_eq_left (show decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < T.toNat) = true from decide_eq_true h)).trans ?_
    by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63
    · rw [ite_eq_left hs]
      refine (ite_eq_left (show decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
        (0x8000000000000000#64 : BitVec 64).toNat) = true from decide_eq_true (h63 ▸ hs))).trans ?_
      refine oneStepIR_evalM m _ true _ _ ?_
      exact hm _
    · rw [ite_eq_right hs]
      refine (ite_eq_right (show ¬ decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
        (0x8000000000000000#64 : BitVec 64).toNat) = true by
          rw [decide_eq_true_eq, h63]; exact hs)).trans ?_
      refine oneStepIR_evalM m _ false _ _ ?_
      exact hm _
  · rw [ite_eq_right h]
    simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_false h, ite_false, Bool.false_eq_true]
    erw [hk m]
    refine (ite_eq_right (show ¬ decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat < T.toNat) = true by rwa [decide_eq_true_eq])).trans ?_
    refine (ite_congr decide_eq_true_eq (fun _ => rfl) (fun _ => rfl)).trans ?_
    rfl

/-- What the kernel gives at `x` for the value `F`: `th + fl ≈ V` and `V·2^ie = F`, normal. -/
def KerAt (r : Binary64 × Binary64 × BitVec 64) (F : ℝ) : Prop :=
  ∃ (ie : ℤ) (V : ℝ), ie ≤ 1021 ∧ (r.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
    Fin64 r.1 ∧ Fin64 r.2.1 ∧ 1 ≤ val r.1 ∧ val r.1 ≤ 2 ∧ |val r.2.1| ≤ val r.1 / 2 ^ 12 ∧
    |val r.1 + val r.2.1 - V| ≤ 27 * val r.1 / 2 ^ 66 ∧ V * (2 : ℝ) ^ ie = F ∧
    (2 : ℝ) ^ (-1022 : ℤ) ≤ F

/-- **The program in a directed mode**: NaN, or `e^(x·λ)` rounded in the mode, for `x ≠ 0` with the
kernel's facts at `x`, the tiny arguments below the word `T` (`|x|·λ ≤ 2^-55`). -/
theorem altFn_isRound {ker : Ker} {kerIR : KerIR} (hk : Computes ker kerIR) {T : BitVec 64}
    {lam : ℝ} (hlam : 0 < lam) (hT : 2 ^ 52 ≤ T.toNat) (hTv : wordAbs T.toNat * lam ≤ 1 / 2 ^ 55)
    (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hx0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0)
    (hK : KerAt (ker m x) (Real.exp (val x * lam))) :
    (altFn kerIR T name).runM m x = altNaN64 ∨
      F64.IsRound m (Real.exp (val x * lam)) ((altFn kerIR T name).runM m x) := by
  rw [altFn_runM hk, word64_abs_toNat,
    show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]]
  split
  · next htiny =>
    right
    have hax : |val x| < wordAbs T.toNat := (word_cmp hx hT).1 htiny
    have ht : |val x * lam| ≤ 1 / 2 ^ 55 := by
      rw [abs_mul, abs_of_pos hlam]
      exact (mul_le_mul_of_nonneg_right hax.le hlam.le).trans hTv
    have hclose : |Real.exp (val x * lam) - 1| ≤ 1 / 2 ^ 54 := by
      have := Real.abs_exp_sub_one_le (x := val x * lam) (ht.trans (by norm_num))
      linarith only [this, ht]
    obtain ⟨s1, s2, s3, -⟩ := val_word_sign x hx
    have hne := s3 hx0
    split
    · next hs =>
      have hpos : 0 < val x := lt_of_le_of_ne (s1 hs) (Ne.symm hne)
      refine oneStepM_isRound hm (out := true) ?_ hclose
      have : 1 < Real.exp (val x * lam) := Real.one_lt_exp_iff.2 (mul_pos hpos hlam)
      rw [ite_eq_left rfl]; linarith only [this]
    · next hs =>
      have hneg : val x < 0 := lt_of_le_of_ne (s2 (not_lt.1 hs)) hne
      refine oneStepM_isRound hm (out := false) ?_ hclose
      have : Real.exp (val x * lam) < 1 :=
        Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hneg hlam)
      rw [ite_eq_right Bool.false_ne_true]; linarith only [this]
  · obtain ⟨ie, V, hie, hsc, fth, ffl, h1, h2, hfl, hv, hVe, hexp⟩ := hK
    rcases acTest_spec m hie hsc fth ffl h1 h2 hfl hv hVe hexp with h | ⟨hf, hv', hb1, hb2⟩
    · exact Or.inl h
    · exact Or.inr (isRound_of_normal hf hv' hb1 hb2)

end Mathri.Exp2.NoFmaAlt
