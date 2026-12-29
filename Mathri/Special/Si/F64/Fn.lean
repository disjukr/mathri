/-
`si` in binary64 as a MathriIR program, in round-to-nearest, with FMA (`b`) or without; `a = |x|` (docs/si.md):

    0 < a < 1/4     x + x·x²·q(x²) (`nearF`)
    1/4 ≤ a < 8     the row of a: Si(c + z), z = a - c exact
    8 ≤ a < 2^54    π/2 - (F·cos a + G·sin a)/a (`farF`), with a faithful sincos
    2^54 ≤ a        RN(π/2)

with the sign of `x` for the last three, and `x` itself for `±0`.
-/
module

public import Mathri.Special.Si.F64.Near
public import Mathri.Special.Si.F64.Far
public import Mathri.Special.Shi.F64.Body
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 FloatLib.Floats
open Mathri.Special.Shi.F64 (rowCall rowCall_eval rowUnpack_eval)

/-- The words of `2^54` and `RN(π/2)`. -/
def wH : BitVec 64 := 0x4350000000000000#64
def wP2 : BitVec 64 := 0x3ff921fb54442d18#64

/-- `Si(x)`, `sc` a sine and cosine. -/
def siF (b : Bool) (T : List (BitVec 64)) (sc : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let g := bw x &&& wSgn
  let a := ofW u
  if (u - wQ).toNat < (w8 - wQ).toNat then ofW (bw (dirF b T (topIdx 0x3fd0#32 u) a) ^^^ g)
  else if (u - w8).toNat < (wH - w8).toNat then ofW (bw (farF T b (sc a).1 (sc a).2 a) ^^^ g)
  else if (u - 1#64).toNat < (wQ - 1#64).toNat then nearF b x
  else if wInf.toNat < u.toNat then ofW 0x7ff8000000000000#64
  else if u = 0#64 then x
  else ofW (wP2 ^^^ g)

/-! ## The program -/

/-- `farF`, on `[c, s, a, …]`. -/
def farIR (T : List (BitVec 64)) (b : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "u" (.div64 (.f64 wOne) (v# 2)) <|
  .unpack (names := ["F", "f"]) (rowCall "si" b T (v# 0) (rowIdxIR (.f64 wM7) (.word 80#32) (v# 0))) <|
  .unpack (names := ["G", "g"]) (rowCall "si" b T (v# 2) (rowIdxIR (.f64 wM7) (.word 97#32) (v# 2))) <|
  -- [g, G, f, F, u, c, s, a, …]
  .let_ "d" (.add64 (.mul64 (v# 2) (v# 5)) (.mul64 (.add64 (v# 1) (v# 0)) (v# 6))) <|
  .let_ "t" (if b then .fma64 (v# 4) (v# 6) (v# 0) else .add64 (.mul64 (v# 4) (v# 6)) (v# 0)) <|
  .note (.rem "pi/2 = P + Q, the product small beside it.") <|
  .sub64 (.f64 wP2h) (.sub64 (.mul64 (v# 0) (v# 6)) (.f64 wP2l))

theorem farIR_eval (T : List (BitVec 64)) (b : Bool) {Γ : List Ty} (s c a : Binary64) (ρ : Env Γ) :
    (farIR T b).evalP rwPool (.cons c (.cons s (.cons a ρ))) = farF T b s c a := by
  unfold farIR
  rw [let_eval]
  refine (rowUnpack_eval "si" b T _ _ _ _ _).trans ?_
  refine (rowUnpack_eval "si" b T _ _ _ _ _).trans ?_
  cases b <;> rfl

/-- The sine and cosine, called. -/
def scCall {Γ : List Ty} (b : Bool) (sc : Fn1DI) (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "si_sincos") .dontCare sc.body (.tcons a .tnil)

theorem scCall_eval {Γ : List Ty} (b : Bool) (sc : Fn1DI) (a : Exp Γ .f64) (ρ : Env Γ) :
    (scCall b sc a).evalP rwPool ρ = ((sc.run (a.evalP rwPool ρ)).1, (sc.run (a.evalP rwPool ρ)).2, ()) := rfl

/-- `Si`. -/
def siFn (b : Bool) (T : List (BitVec 64)) (sc : Fn1DI) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "g" (.and (v# 1) (.word wSgn)) <|
  -- [g, u, ux, x]
  .note (.rem "1/4 <= |x| < 8: a table of centers c, 16 to a binade; Si(c + z), z = |x| - c exact.") <|
  .ite (.ult (.isub (v# 1) (.word wQ)) (.word (w8 - wQ)))
    (.let_ "a" (.ofBits64 (v# 1)) <|
     .let_ "r" (.shl (.isub (.trunc (.shr (v# 2) 48)) (.word 0x3fd0#32)) 4) <|
     .unpack (names := ["s", "l"]) (rowCall "si" b T (v# 1) (v# 0)) <|
     .let_ "y" (.add64 (v# 1) (v# 0)) <|
     .ofBits64 (.xor (.bits64 (v# 0)) (v# 5))) <|
  .note (.rem "\n8 <= |x| < 2^54: Si(a) = pi/2 - (F*cos(a) + G*sin(a))/a, a = |x|, F and G from rows of the table at u = 1/a.") <|
  .ite (.ult (.isub (v# 1) (.word w8)) (.word (wH - w8)))
    (.let_ "a" (.ofBits64 (v# 1)) <|
     .unpack (names := ["s", "c"]) (scCall b sc (v# 0)) <|
     .let_ "y" (farIR T b) <| .ofBits64 (.xor (.bits64 (v# 0)) (v# 4))) <|
  .note (.rem "\n|x| < 1/4: Si(x) = x + x*r, r = x^2*(-1/18 + x^2/600 - ...).") <|
  .ite (.ult (.isub (v# 1) (.word 1#64)) (.word (wQ - 1#64)))
    (.let_ "x1" (v# 3) (nearIR b)) <|
  .note (.rem "\nBeyond, pi/2; and +-0.") <|
  .ite (.expect (.ult (.word wInf) (v# 1)) false)
    (.flag .invalid (v# 3) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.expect (.eq (v# 1) (.word 0#64)) false) (v# 3)
    (.ofBits64 (.xor (.word wP2) (v# 0)))⟩

theorem siFn_run (b : Bool) (T : List (BitVec 64)) (sc : Fn1DI) (name : String) (x : Binary64) :
    (siFn b T sc name).run x = siF b T sc.run x := by
  unfold siFn siF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval, let_eval, note_eval]
  refine ite_eval rfl ?_ ?_
  · rw [let_eval, let_eval]
    exact (rowUnpack_eval "si" b T _ _ _ _ _).trans rfl
  · rw [note_eval]
    refine ite_eval rfl ?_ ?_
    · rw [let_eval]
      show ofW (bw ((farIR T b).evalP rwPool _) ^^^ _) = _
      exact congrArg (fun y => ofW (bw y ^^^ (bw x &&& wSgn))) (farIR_eval T b _ _ _ _)
    · rw [note_eval]
      refine ite_eval rfl ?_ ?_
      · rw [let_eval]
        exact nearIR_eval b _ _ _
      · rw [note_eval]
        exact ite_eval rfl rfl (ite_eval rfl rfl rfl)

end Mathri.Special.Si.F64
