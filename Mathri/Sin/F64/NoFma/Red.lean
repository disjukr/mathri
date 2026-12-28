/-
A signed reduction of the binary64 arguments without FMA, on all of `2^-26 ≤ |x| < 2^1024`:
Cody–Waite (`nfCWF`) below 64 and Payne–Hanek (`nfPHR`) on `|x|` above, whose index and remainder are
negated for a negative `x`. So one kernel follows both, and no sign has to be put back:

    x = K·π/128 + r,  i ≡ K mod 256,  rh + rl ≈ r

`nfRedIR` is the program. Its Payne–Hanek part is `nfPHRIR`.
-/
module

public import Mathri.IR
public import Mathri.Sin.F64.NoFma.CW
public import Mathri.Sin.F64.NoFma.FnIR
public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.NoFma.PHR
import Mathri.F64.Word

@[expose] public section

namespace Mathri.NoFma

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats

/-- The index, `rh` and `rl` of the reduction. -/
def nfRed (x : Binary64) : BitVec 32 × Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x4050000000000000#64).toNat then
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfCWF x).1)).setWidth 32, (nfCWF x).2.1,
      (nfCWF x).2.2)
  else
    (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (nfPHR x).1 else 0#32 - (nfPHR x).1,
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (nfPHR x).2.1 else -(nfPHR x).2.1,
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
        (nfPHR x).2.2 else -(nfPHR x).2.2)

set_option maxRecDepth 10000 in
/-- **The reduction.** -/
theorem nfRed_ok {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    ∃ K : ℤ, ((nfRed x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (nfRed x).2.1 ∧ Fin64 (nfRed x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧ |val (nfRed x).2.1| ≤ 1 / 80 ∧
      |val (nfRed x).2.2| ≤ 1 / 2 ^ 51 * |val (nfRed x).2.1| + 1 / 2 ^ 76 ∧
      (val (nfRed x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (nfRed x).2.1|) ∧
      |val (nfRed x).2.1 + val (nfRed x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 69 * |val x - K * Real.pi / 128| + 1 / 2 ^ 126 := by
  have c3 : (0x4050000000000000#64).toNat = 1029 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  unfold nfRed
  rw [F64.word64_abs_toNat, c3, hux, c4]
  by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1029 * 2 ^ 52
  · simp only [hc, ↓reduceIte]
    have hhi := abs_lt_of_word hx (T := 1029) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1029 : ℕ) - 1023 : ℤ) = 64 by norm_num] at hhi
    obtain ⟨K, hidx, h⟩ := nfCW_oks hx hlo hhi
    exact ⟨K, cw_idx hidx, h⟩
  · simp only [hc, ↓reduceIte]
    obtain ⟨h6, hpos, hneg⟩ := le_abs_of_word hx (T := 1029) (by norm_num) (by omega)
    have hP := nfPH_spec hx (by refine le_trans ?_ h6; norm_num)
    generalize nfPHR x = P at hP ⊢
    obtain ⟨i, rh, rl⟩ := P
    dsimp only at hP ⊢
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hP
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at hr hred
      exact ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      have e : |val x| - K * Real.pi / 128 = -(val x - ((-K : ℤ) : ℝ) * Real.pi / 128) := by
        rw [hn]; push_cast; ring
      rw [e, abs_neg] at hr hred
      refine ⟨-K, ?_, neg_fin frh, neg_fin frl, hr, ?_, ?_, ?_, ?_⟩
      · rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
        have := i.isLt
        omega
      · rwa [val_neg frh, abs_neg]
      · rwa [val_neg frh, val_neg frl, abs_neg, abs_neg]
      · rwa [val_neg frh, abs_neg, neg_eq_zero]
      · rw [val_neg frh, val_neg frl, ← abs_neg]
        refine le_trans (le_of_eq ?_) hred
        congr 1; ring

/-! ## The program -/

/-- Cody–Waite without FMA (`nfCWF`), in the context `[ax, ux, x]`. -/
def nfCWRIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .note (.rem "Cody-Waite without FMA, |x| < 64: kf = round(x*128/pi), and rh + rl = x - kf*pi/128 by") <|
  .note (.rem "pieces of the constant whose products are exact.") <|
  .let_ "kf0" (.add64 (.mul64 (v# 2) (.f64 wMK)) (.f64 wC))
  (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
  (.let_ "r1" (.sub64 (v# 4) (.mul64 (v# 0) (.f64 wCW1)))
  (.let_ "w" (.mul64 (v# 1) (.f64 wCW2))
  (.let_ "rh" (.sub64 (v# 1) (v# 0))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1)) (.mul64 (v# 3) (.f64 wCW3)))
    (.tcons (.trunc (.bits64 (v# 5))) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))

/-- The reduction, in the context `[ax, ux, x]`. -/
def nfRedIR : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]) :=
  .ite (.expect (.ult (v# 0) (.word (0x4050000000000000#64))) true) nfCWRIR
    (.unpack (names := ["i", "rh", "rl"]) (ts := [.u32, .f64, .f64]) nfPHRIR
      -- [rl, rh, i, ax, ux, x]
      (.note (.rem "That was on |x|: negate the index and the remainder for x < 0.") <|
       .let_ "ni" (.isub (.word 0#32) (v# 2))
      (.let_ "nrh" (.neg64 (v# 2))
      (.let_ "nrl" (.neg64 (v# 2))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 5) (v# 2))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 4) (v# 1))
        (.tcons (.ite (.ult (v# 7) (.word (0x8000000000000000#64))) (v# 3) (v# 0)) .tnil)))))))

private theorem ite3 {c : Prop} [Decidable c] {A B C : Type} (p q : A × B × C) :
    (if c then (p.1, p.2.1, p.2.2, ()) else (q.1, q.2.1, q.2.2, ()) : A × B × C × Unit) =
      ((if c then p else q).1, (if c then p else q).2.1, (if c then p else q).2.2, ()) := by
  split_ifs <;> rfl

private theorem nfCWRIR_eval (x : Binary64) :
    nfCWRIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (nfCWF x).1)).setWidth 32, (nfCWF x).2.1,
        (nfCWF x).2.2, ()) := by
  simp only [nfCWRIR, Exp.evalP, Env.get]
  rfl

theorem nfRedIR_eval (x : Binary64) :
    nfRedIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      ((nfRed x).1, (nfRed x).2.1, (nfRed x).2.2, ()) := by
  rw [nfRed, ← ite3, nfRedIR]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, nfCWRIR_eval, nfPHRIR_eval, Env.pushT, List.reverseAux]

end Mathri.NoFma
