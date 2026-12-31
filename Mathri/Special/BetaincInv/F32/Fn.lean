/-
`betainc_reg_invf(a, b, p)`, the `x` with `I_x(a, b) = p`, and `betaincc_reg_invf(a, b, q)`, the one with `1 - I_x(a, b) = q`, in binary64 with one
rounding to binary32 (docs/betainc_reg_inv.md): a start from a rational, `log I` and its slope there by the parts of `betainc_regf`, and one step of
order 5 in `log(x/(1-x))` that checks itself. `p` and `q = 1 - p` are both given, one of them exactly.
-/
module

public import Mathri.Special.BetaincInv.F32.Prog
public import Mathri.Special.BetaincInv.Spec

@[expose] public section

namespace Mathri.Special.BetaincInv.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32

/-! ## The ends, on the words -/

def nan32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7fc00000

/-- Finite and positive. -/
def posW (u : BitVec 32) : Bool := decide ((u - 1#32).toNat < (0x7f7fffff#32).toNat)

def endsF (c : Bool) (ua ub up : BitVec 32) : Binary32 :=
  if (if posW ua then posW ub else false) then
    (if decide (up &&& 0x7fffffff#32 = 0#32) then at0 c else if decide (up = 0x3f800000#32) then at0 (!c) else nan32)
  else nan32

/-- `a` and `b` finite and positive, `0 < p < 1`. -/
def goodW (ua ub up : BitVec 32) : Bool :=
  if (if posW ua then posW ub else false) then decide ((up - 1#32).toNat < (0x3f7fffff#32).toNat) else false

/-! ## The program -/

def nanIR {Γ : List Ty} : Exp Γ .f32 := .f32 0x7fc00000
def posIR {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool := .ult (.isub (.var u) (.word 1#32)) (.word 0x7f7fffff#32)
/-- `at0`. -/
def e0 (c : Bool) {Γ : List Ty} : Exp Γ .f32 := .f32 (if c then 0x3f800000 else 0)

/-- `endsF`, on `[up, ub, ua]`. -/
def endsIR (c : Bool) : Exp [.u32, .u32, .u32] .f32 :=
  .note (.rem "The ends 0 and 1 of p; NaN outside the domain.") <|
  .ite (.ite (posIR (.succ (.succ .zero))) (posIR (.succ .zero)) (.bconst false))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (e0 c) (.ite (.eq (v# 0) (.word 0x3f800000#32)) (e0 (!c)) nanIR)) nanIR

/-- In the domain, on `[up, ub, ua, p, b, a]`. -/
def inIR (n : Nms) (f c : Bool) : Exp [.u32, .u32, .u32, .f32, .f32, .f32] .f32 :=
  .let_ "A" (.ext (v# 5)) <| .let_ "B" (.ext (v# 5)) <| .let_ "y" (.ext (v# 5)) <| .let_ "yc" (.sub64 (.f64 (wN 1)) (v# 0)) <|
  coreC n f (v# 3) (v# 2) (if c then v# 0 else v# 1) (if c then v# 1 else v# 0)

/-- The program: `a` is the first argument. -/
def fn (name ends : String) (n : Nms) (f c : Bool) : Fn3 :=
  ⟨name, .let_ "ua" (.bits (v# 2)) <| .let_ "ub" (.bits (v# 2)) <| .let_ "up" (.bits (v# 2)) <|
    .ite (.ite (.ite (posIR (.succ (.succ .zero))) (posIR (.succ .zero)) (.bconst false)) (.ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)) (.bconst false))
      (inIR n f c)
      (.call (ps := [.u32, .u32, .u32]) (params := ["ua", "ub", "up"]) ends .cold (endsIR c) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))⟩

end Mathri.Special.BetaincInv.F32
