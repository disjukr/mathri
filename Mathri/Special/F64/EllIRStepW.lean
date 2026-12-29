/-
The program of the incomplete elliptic integrals in binary64, part 5a: the last steps of the slow path of
`E`, the end of the body `slowWB` of `Mathri.Special.F64.EllIRStepE`.
-/
module

public import Mathri.Special.F64.EllIRStep

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.Ci.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/- The functions of the bindings stay closed from here on. -/
attribute [local irreducible] pMul pAd2 pDiv pSqrt gMeanA pOneSub pNorm gStart gStep endS tAccA eStep slowL slowS slowW argF redZ scP tHalf at8 thP
  sTh fEnd eEnd fastT atPair fTh fastTT fastTA lnPair

/-- The end of `slowWB`, after three of its steps. -/
def slowWT (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a4h", "a4l", "b4h", "b4l", "U4h", "U4l", "V4h", "V4l", "C4h", "C4l", "D4h", "D4l", "T4h", "T4l", "W4h", "W4l", "u4"]) (eStepC b (v# 72) (v# 71) (v# 70) (v# 69) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["a5h", "a5l", "b5h", "b5l", "U5h", "U5l", "V5h", "V5l", "C5h", "C5l", "D5h", "D5l", "T5h", "T5l", "W5h", "W5l", "u5"]) (eStepC b (v# 89) (v# 88) (v# 87) (v# 86) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "f", "Mh", "Ml", "Eh", "El"]) (slowLC b (v# 106) (v# 105) (v# 104) (v# 103) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Xh", "Xl"]) (pF2C (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Rh", "Rl"]) (tAccC b (v# 115) (v# 114) (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 9)) <|
  .tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))))

/-- What `slowWB` returns, from the state after its five steps. -/
def slowO (b : Bool) (s z : Pair) (e : EV) : Ty.denote (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  let l := slowL b s z e.g
  let X := pF2 e.W.1 e.W.2
  let R := tAccA b s e.g.U e.g.V e.g.C2 e.D e.T e.pw
  (l.a.1, l.a.2, l.f, l.U.1, l.U.2, l.C.1, l.C.2, X.1, X.2, R.1, R.2, ())

/-- `slowWT` from the state after three steps; `(sh, sl)` and `(zh, zl)` are the variables 55 … 52 below it. -/
theorem slowWT_eval (b : Bool) (ah al bh bl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl Wh Wl u : Binary64) (ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :
    (slowWT b).evalP rwPool (.cons u (.cons Wl (.cons Wh (.cons Tl (.cons Th (.cons Dl (.cons Dh (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah ρ))))))))))))))))) =
      slowO b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) (eStep b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) (eStep b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) ⟨⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩, (Dh, Dl), (Th, Tl), (Wh, Wl), u⟩)) := by
  unfold slowWT slowO
  dsimp only
  refine unpack17_ev (show _ = tV (eStep b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) ⟨⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩, (Dh, Dl), (Th, Tl), (Wh, Wl), u⟩) from eStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize eStep b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) ⟨⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩, (Dh, Dl), (Th, Tl), (Wh, Wl), u⟩ = q9
  refine unpack17_ev (show _ = tV (eStep b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) q9) from eStepC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize eStep b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) q9 = q10
  refine unpack7_ev (show _ = tN (slowL b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) q10.g) from slowLC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize slowL b (⟪v# 55⟫, ⟪v# 54⟫) (⟪v# 53⟫, ⟪v# 52⟫) q10.g = q11
  refine unpack2_ev (show _ = tP (pF2 q10.W.1 q10.W.2) from pF2C_eval _ _ _) ?_
  generalize pF2 q10.W.1 q10.W.2 = q12
  refine unpack2_ev (show _ = tP (tAccA b (⟪v# 55⟫, ⟪v# 54⟫) q10.g.U q10.g.V q10.g.C2 q10.D q10.T q10.pw) from tAccC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize tAccA b (⟪v# 55⟫, ⟪v# 54⟫) q10.g.U q10.g.V q10.g.C2 q10.D q10.T q10.pw = q13
  rfl

end Mathri.Special.F64
