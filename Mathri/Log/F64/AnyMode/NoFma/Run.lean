/-
The interval program without FMA of every rounding mode of the binary64 logarithms keeps the promise in
every mode (`lnaInFn_spec`).
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.In
import Mathri.IR.LinMode
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.IN.Spec
import Mathri.Log10.F64.Pow
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Fn
public import Mathri.Log2.F64.IN.Fn

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN Mathri.NoFma FloatLib.Floats

set_option maxRecDepth 20000

private theorem truncEnds_free {Γ : List Ty} {z : Exp Γ .f64} (hz : z.noRnd = true) :
    (truncEndsIR z).noRnd = true := by
  simp only [truncEndsIR, Exp.noRnd, hz, Bool.true_and]
  exact rfl

private theorem lnaInKer_evalM (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF)
    (hnr : ∀ Γ, (acc Γ).noRnd = true) (x : Binary64) :
    (lfCoreNIR e P N (.let_ "h" (v# 2) (.let_ "l" (v# 1) (.let_ "w" (lnaWidthAtIR P)
        (endsWIR (truncEndsIR (.let_ "ux" (v# 21) (acc _)))))))).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lnaInCore m e P N accF x).1, (lnaInCore m e P N accF x).2, ()) := by
  rw [lnaCore_evalM]
  refine endsWIR_evalM m _ _ _ _ _ (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))
    fun d ub lb => ?_
  rw [Exp.evalM_of_noRnd m _ _ (truncEnds_free (by simp only [Exp.noRnd, hnr, Bool.and_self]))]
  refine truncEndsIR_eval _ _ ?_
  simp only [Exp.evalP, Env.get]
  exact hacc _ _ _

private theorem lnaInRest_evalM (m : Mode) (p2 : Bool)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF)
    (hnr : ∀ Γ, (acc Γ).noRnd = true) {x : Binary64} (hn : ¬ LnaNorm x) :
    (lnaInRestIR p2 acc).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if LnaSub x then
        ((lnaInSub m p2 accF (ExecFloat.Binary.mul x (d64 w2p52) m)).1,
          (lnaInSub m p2 accF (ExecFloat.Binary.mul x (d64 w2p52) m)).2, ())
      else (l64Shell id x, l64Shell id x, ()) := by
  have c : (Exp.ult (.isub (.bits64 (v# 0)) (.word 1#64)) (.word 0x000fffffffffffff#64) :
      Exp [.f64] .bool).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔
      LnaSub x := by
    simp only [Exp.evalM, Env.get, LnaSub, decide_eq_true_eq]
  unfold lnaInRestIR
  rw [lna_ite_evalM]
  by_cases hs : LnaSub x
  · rw [ite_eq_left (c.2 hs), ite_eq_left hs]
    have sub : ∀ xp : Binary64, (lnaSubIR acc).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons xp (.cons (t := .f64) x .nil)) =
          ((truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xp) ||| 0x8000000000000000#64))).1,
            (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xp) ||| 0x8000000000000000#64))).2,
            ()) := by
      intro xp
      unfold lnaSubIR
      rw [Exp.evalM_of_noRnd m _ _ (truncEnds_free (by simp only [Exp.noRnd, hnr, Bool.and_self]))]
      refine truncEndsIR_eval _ _ ?_
      simp only [Exp.evalP, Env.get]
      exact hacc _ _ _
    simp only [Exp.evalM, Env.get]
    unfold lnaInSub
    cases p2
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      exact sub _
    · simp only [true_and, ↓reduceIte]
      rw [lna_ite_evalM]
      have d : (Exp.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64) :
          Exp [.f64, .f64] .bool).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
            (.cons (ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits w2p52) m)
              (.cons (t := .f64) x .nil)) = true ↔
          LnaPow2 (ExecFloat.Binary.mul x (d64 w2p52) m) := by
        simp only [Exp.evalM, Env.get, LnaPow2, d64, decide_eq_true_eq]
      by_cases hp : LnaPow2 (ExecFloat.Binary.mul x (d64 w2p52) m)
      · rw [ite_eq_left (d.2 hp), ite_eq_left hp]
        rfl
      · rw [ite_eq_right (mt d.1 hp), ite_eq_right hp]
        exact sub _
  · rw [ite_eq_right (mt c.1 hs), ite_eq_right hs]
    have h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat := by
      intro h
      obtain ⟨h1, h2⟩ := (l64Test _ (toNatBits_lt64 x)).1 h
      rw [lna_norm_iff] at hn
      rw [lna_sub_iff] at hs
      omega
    unfold l64Shell
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    rw [ite_eq_right h]

private theorem lnaExact_evalM (m : Mode) (p2 p10 : Bool) (body : Exp [.f64] (.tup [.f64, .f64]))
    (x : Binary64) (b : Binary64 × Binary64)
    (hb : body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (b.1, b.2, ())) :
    (lnaExactIR p2 p10 body).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lnaExact m p2 p10 x b).1, (lnaExact m p2 p10 x b).2, ()) := by
  unfold lnaExactIR lnaExact
  cases p10
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [lna_ite_evalM]
    have c : (Exp.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64) : Exp [.f64] .bool).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 := by
      simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64
    · rw [ite_eq_left (c.2 h1), ite_eq_left h1]
      simp only [Exp.evalM, d64]
    · rw [ite_eq_right (mt c.1 h1), ite_eq_right h1]
      cases p2
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        exact hb
      · simp only [true_and, ↓reduceIte]
        rw [lna_ite_evalM]
        have d : (Exp.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64) :
            Exp [.f64] .bool).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔
            LnaPow2 x := by
          simp only [Exp.evalM, Env.get, LnaPow2, decide_eq_true_eq]
        by_cases hp : LnaPow2 x
        · rw [ite_eq_left (d.2 hp), ite_eq_left hp]
          rfl
        · rw [ite_eq_right (mt d.1 hp), ite_eq_right hp]
          exact hb
  · simp only [↓reduceIte]
    show (Exp.note _ _).evalM _ _ _ = _
    simp only [Exp.evalM, Env.get, LnaHit, Mathri.Log10.lgPowI, decide_eq_true_eq]
    rw [show Mathri.Log10.lgPowT.length = 128 from rfl, show Mathri.Log10.lgPowK.length = 128 from rfl]
    by_cases h : Mathri.Log10.lgPowT.getD
        ((BitVec.setWidth 32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 52)).toNat % 128) 0 =
          BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact hb

theorem lnaInFn_runM (m : Mode) (e p2 p10 : Bool) (P : LFWords) (N : LFWordsN)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF)
    (hnr : ∀ Γ, (acc Γ).noRnd = true) (name : String) (x : Binary64) :
    (lnaInFn e p2 p10 P N acc name).runM m x = lnaInF m e p2 p10 P N accF x := by
  have c1 : (Exp.expect (lnaNormIR (Γ := [.f64]) (v# 0)) true).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true ↔ LnaNorm x := by
    simp only [lnaNormIR, Exp.evalM, Env.get, LnaNorm, decide_eq_true_eq]
  have e : (lnaInFn e p2 p10 P N acc name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = ((lnaInF m e p2 p10 P N accF x).1, (lnaInF m e p2 p10 P N accF x).2, ()) := by
    unfold lnaInFn lnaInF
    dsimp only
    show (Exp.note _ _).evalM _ _ _ = _
    rw [Exp.evalM, lna_ite_evalM]
    by_cases h1 : LnaNorm x
    · rw [ite_eq_left (c1.2 h1), ite_eq_left h1]
      exact lnaExact_evalM m p2 p10 _ x _ (lnaInKer_evalM m _ P N hacc hnr x)
    · rw [ite_eq_right (mt c1.1 h1), ite_eq_right h1, lnaInRest_evalM m p2 hacc hnr h1]
      split_ifs <;> rfl
  unfold Fn1DI.runM
  rw [e]

/-! ## The words `log_in`'s accurate path takes -/

theorem lna_pre_norm {x : Binary64} (hN : 2 ^ (-1022 : ℤ) ≤ val x) (hx : Fin64 x) :
    l64Pre x = (x, d64 w1024, 0#64) := by
  obtain ⟨w1, w2, -⟩ := l64_word hx hN
  unfold l64Pre
  rw [ite_eq_right]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), show wMinN.toNat = 2 ^ 52 from rfl]
  omega

theorem lna_pre_sub {x : Binary64} (hs : LnaSub x) :
    l64Pre x = (x * d64 w2p52, d64 w1076, 0x8000000000000000#64) := by
  rw [lna_sub_iff] at hs
  unfold l64Pre
  rw [ite_eq_left]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), show wMinN.toNat = 2 ^ 52 from rfl]
  exact hs.2

theorem lna_word_norm {x : Binary64} (hN : 2 ^ (-1022 : ℤ) ≤ val x) (hx : Fin64 x) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2 =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) := by
  rw [lna_pre_norm hN hx]
  simp

theorem lna_word_sub {x : Binary64} (hs : LnaSub x) :
    Fin64 x ∧ 0 < val x ∧ val x ≠ 1 ∧
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (l64Pre x).1) ||| (l64Pre x).2.2 =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 w2p52)) ||| 0x8000000000000000#64 := by
  have h := lna_pre_sub hs
  rw [lna_sub_iff] at hs
  obtain ⟨hx, hpos⟩ := lna_pos (x := x) ⟨hs.1, lt_trans hs.2 (by norm_num)⟩
  refine ⟨hx, hpos, fun h1 => ?_, by rw [h]⟩
  obtain ⟨-, -, l, u⟩ := lna_xp .nearest hs
  have e : ExecFloat.Binary.mul x (d64 w2p52) (.nearest : Mode) = x * d64 w2p52 := rfl
  have v := (lna_xp .nearest hs).2.1
  rw [e] at l u v
  rw [v, h1, one_mul] at u
  have : (2 : ℝ) ^ (-970 : ℤ) ≤ 2 ^ 52 := (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans
    (by norm_num)
  linarith only [u, this]

theorem lna_pow2_of {y : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& wFrac64).toNat < (1#64).toNat) :
    LnaPow2 y := by
  unfold LnaPow2
  apply BitVec.eq_of_toNat_eq
  rw [show (1#64).toNat = 1 from rfl, show wFrac64 = 0x000fffffffffffff#64 from rfl] at h
  rw [show (0#64).toNat = 0 from rfl]
  omega

end Mathri.Log
