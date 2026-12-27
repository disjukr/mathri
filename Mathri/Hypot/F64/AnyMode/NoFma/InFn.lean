/-
The program of `mathri_hypot_in` in any rounding mode (`inFn`): `Mathri.F64.endsDD` on the kernel without
an FMA of `…NoFma.Fn`, and the integer program of `…NoFma.IntFn` for a far smaller operand out of range,
the extreme exponents, the infinities, NaN, zeros and where the test fails. `inF` is what it computes
(`inFn_runM`), `intF` what the integer program computes.
-/
module

public import Mathri.Hypot.F64.AnyMode.NoFma.Fn
public import Mathri.Hypot.F64.AnyMode.NoFma.IntFn
public import Mathri.F64.ModeEnds
public import Mathri.IR.ModeIn
import Mathri.Hypot.F64.AnyMode.NoFma.Kernel
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Hypot.F64.AnyMode

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The integer program by a call, on `x` and `y`. -/
def intCall {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) "hypot_in_int" .cold intIR
    (.tcons x (.tcons y .tnil))

/-- The NaN pair that `endsDDIR` gives where its test fails. -/
def nanPairIR {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff8000000000000#64)) .tnil)

/-- The ends scaled back, on `[hi, lo, l, h, B, A, ki, k, wb, wa, swap, wy, wx, y, x]`. -/
def tailIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .bool, .u64, .u64,
    .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "\nScaled back, exactly. NaN: the rounding test failed.") <|
    .ite (.expect (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
        (.word 0x7ff0000000000000#64)) true)
      (.tcons (.mul64 (v# 1) (v# 6)) (.tcons (.mul64 (v# 0) (v# 6)) .tnil))
      (intCall (v# 14) (v# 13))

/-- The program after the words `wa >= wb`, on `[wb, wa, swap, wy, wx, y, x]`. -/
def bodyIR : Exp [.u64, .u64, .bool, .u64, .u64, .f64, .f64] (.tup [.f64, .f64]) :=
.note (.rem "\nThe double-double path needs a in [2^-962, 2^1022).") <|
     .ite (.expect (.ult (.isub (v# 1) (.word 0x03d0000000000000#64))
         (.word 0x7c00000000000000#64)) true)
       (.note (.rem "b < 2^-27 a: the root lies strictly between a and the next double (b = 0: it \
            is a).") <|
        .ite (.ult (.word 0x01bfffffffffffff#64) (.isub (v# 1) (v# 0)))
          (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64
            (.iadd (v# 1) (.ite (.eq (v# 0) (.word 0#64)) (.word 0#64) (.word 1#64)))) .tnil))
          (.note (.rem "\nScale a into [2^-422, 2^500), so that the squares are exact with their \
              errors.") <|
            .let_ "k" (.ite (.ult (v# 1) (.word 0x5f30000000000000#64))
              (.ite (.ult (v# 1) (.word 0x26f0000000000000#64)) (.f64 0x6570000000000000)
                (.f64 0x3ff0000000000000)) (.f64 0x1a70000000000000))
          (.let_ "ki" (.ite (.ult (v# 2) (.word 0x5f30000000000000#64))
              (.ite (.ult (v# 2) (.word 0x26f0000000000000#64)) (.f64 0x1a70000000000000)
                (.f64 0x3ff0000000000000)) (.f64 0x6570000000000000))
          (.let_ "A" (.mul64 (.ofBits64 (v# 3)) (v# 1))
          (.let_ "B" (.mul64 (.ofBits64 (v# 3)) (v# 2))
            (anCallNf (v# 1) (v# 0)
              (.unpack (ts := [.f64, .f64]) (names := ["lo", "hi"])
                (endsDDIR wAnE nanPairIR)
                tailIR)))))))
       (intCall (v# 6) (v# 5))

/-- The program, on `[y, x]`. -/
def inIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode. wa >= wb are the words of |x|, |y|.") <|
    .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "swap" (.ult (v# 1) (v# 0))
  (.let_ "wa" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "wb" (.ite (v# 1) (v# 3) (v# 2))
    bodyIR))))

def inFn : Fn2DI := ⟨"mathri_hypot_in", inIR⟩

/-! ## The model -/

/-- `x`'s exponent field, `1` for a subnormal. -/
def expo (w : BitVec 64) : BitVec 64 := w >>> 52 + (if w >>> 52 = 0#64 then 1#64 else 0#64)

/-- What the integer program computes. -/
noncomputable def intF (x y : Binary64) : Binary64 × Binary64 :=
  if (anHi x y).toNat < (0x7ff0000000000000#64).toNat then
    if (0x01bfffffffffffff#64).toNat < ((anHi x y) - (anLo x y)).toNat then
      (ExecFloat.Binary.ofNatBits (anHi x y).toNat,
        ExecFloat.Binary.ofNatBits ((anHi x y) + (if (anLo x y) = 0#64 then 0#64 else 1#64)).toNat)
    else
      rootF ((anHi x y) - (expo (anHi x y) - 1#64) <<< 52) ((anLo x y) - (expo (anLo x y) - 1#64) <<< 52)
        ((expo (anHi x y) - expo (anLo x y)) <<< 1) (expo (anHi x y))
  else if (anHi x y) = 0x7ff0000000000000#64 ∨ (anLo x y) = 0x7ff0000000000000#64 then
    (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
  else
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

theorem intIR_evalP (pool : Nat → Binary32) (x y : Binary64) :
    intIR.evalP pool (.cons y (.cons x .nil)) = ((intF x y).1, (intF x y).2, ()) := by
  simp only [intIR, Exp.evalP, Env.get, rootCall_evalP, decide_eq_true_eq]
  change _ = ((intF x y).1, (intF x y).2, ())
  unfold intF expo anHi anLo anW
  split_ifs <;> first | rfl | (exfalso; tauto)

private theorem evalM_call {Γ ps : List Ty} {t : Ty} (name : String) (hint : Inline)
    (body : Exp (ps.reverseAux []) t) (args : Exp Γ (.tup ps)) (params : List String)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (Exp.call name hint body args params).evalM m pool ρ =
      body.evalM m pool (Env.pushT (args.evalM m pool ρ) .nil) := by
  simp only [Exp.evalM]

private theorem intCall_evalM {Γ : List Ty} (X Y : Exp Γ .f64) (m : Mode) (ρ : Env Γ) :
    (intCall X Y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((intF (X.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (Y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (intF (X.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (Y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := by
  have h : ∀ x y : Binary64, intIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (Env.pushT (Γ := []) (ts := [.f64, .f64]) (x, y, ()) .nil) =
      ((intF x y).1, (intF x y).2, ()) := fun x y =>
    (Exp.evalM_of_noRnd m _ intIR intIR_noRnd _).trans (intIR_evalP _ x y)
  unfold intCall
  refine (evalM_call _ _ _ _ _ _ _ _).trans ?_
  exact h _ _

/-- The pair without an FMA and before scaling, at the two scaled words. -/
noncomputable def scaled (m : Mode) (wa wb : BitVec 64) : Binary64 × Binary64 :=
  anKerNf m (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wa.toNat) (anK wa) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wb.toNat) (anK wa) m)

/-- The ends of the double-double path before scaling, NaN where the test fails. -/
noncomputable def fastR (m : Mode) (wa wb : BitVec 64) : Binary64 × Binary64 :=
  endsDD m (ExecFloat.Binary.ofNatBits wAnE) (scaled m wa wb).1
    (scaled m wa wb).2
    (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

/-- What the program computes, from the words `wa >= wb`. -/
noncomputable def inG (m : Mode) (x y : Binary64) (wa wb : BitVec 64) : Binary64 × Binary64 :=
  if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    if (0x01bfffffffffffff#64).toNat < (wa - wb).toNat then
      (ExecFloat.Binary.ofNatBits wa.toNat,
        ExecFloat.Binary.ofNatBits (wa + (if wb = 0#64 then 0#64 else 1#64)).toNat)
    else
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (fastR m wa wb).1) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then
        (ExecFloat.Binary.mul (fastR m wa wb).1 (anKi wa) m, ExecFloat.Binary.mul (fastR m wa wb).2 (anKi wa) m)
      else intF x y
  else intF x y

/-- What the program computes. -/
noncomputable def inF (m : Mode) (x y : Binary64) : Binary64 × Binary64 :=
  inG m x y (anHi x y) (anLo x y)

/-- A pair as `Exp` returns it. -/
def trip (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

private theorem tailIR_evalM (m : Mode) (x y hi lo l h B A ki k : Binary64)
    (wb wa wy wx : BitVec 64) (sw : Bool) :
    tailIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons hi (.cons lo (.cons l (.cons h (.cons B (.cons A (.cons ki (.cons k (.cons wb
          (.cons wa (.cons sw (.cons wy (.cons wx (.cons y (.cons x .nil))))))))))))))) =
      trip (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then
        (ExecFloat.Binary.mul lo ki m, ExecFloat.Binary.mul hi ki m)
      else intF x y) := by
  simp only [tailIR, Exp.evalM, Env.get, intCall_evalM, decide_eq_true_eq, apply_ite trip]
  rfl

private theorem bodyIR_evalM (m : Mode) (x y : Binary64) (wa wb wy wx : BitVec 64) (sw : Bool) :
    bodyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons wb (.cons wa (.cons sw (.cons wy (.cons wx (.cons y (.cons x .nil))))))) =
      trip (inG m x y wa wb) := by
    have hnan : ∀ {Γ : List Ty} (h l : Binary64) (ρ : Env Γ),
        (endsDDIR wAnE nanPairIR).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons l (.cons h ρ)) =
          ((endsDD m (ExecFloat.Binary.ofNatBits wAnE) h l (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)).1,
            (endsDD m (ExecFloat.Binary.ofNatBits wAnE) h l (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)).2, ()) :=
      fun h l ρ => endsDDIR_evalM m wAnE nanPairIR h l ρ (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) (fun _ _ _ _ => rfl)
    simp only [bodyIR, Exp.evalM, Env.get, anCallNf_evalM, Env.pushT, hnan, intCall_evalM,
      decide_eq_true_eq]
    unfold inG fastR scaled anK anKi
    simp only [apply_ite trip]
    erw [tailIR_evalM]
    unfold trip
    split_ifs <;> rfl

theorem inFn_runM (m : Mode) (x y : Binary64) : inFn.runM m x y = inF m x y := by
  have key : inIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      trip (inF m x y) := by
    let wx := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 9223372036854775807#64
    let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 9223372036854775807#64
    let sw := decide (wx.toNat < wy.toNat)
    have e : inIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        bodyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (if sw = true then wx else wy) (.cons (if sw = true then wy else wx)
            (.cons sw (.cons wy (.cons wx (.cons y (.cons x .nil))))))) := by
      simp only [inIR, Exp.evalM, Env.get, sw, wx, wy]
    have e1 : (if sw = true then wy else wx) = anHi x y := by
      simp only [sw, decide_eq_true_eq]; rfl
    have e2 : (if sw = true then wx else wy) = anLo x y := by
      simp only [sw, decide_eq_true_eq]; rfl
    rw [e, e1, e2, bodyIR_evalM]
    rfl
  unfold inFn Fn2DI.runM
  rw [key]
  rfl

end Mathri.Hypot.F64.AnyMode.NoFma
