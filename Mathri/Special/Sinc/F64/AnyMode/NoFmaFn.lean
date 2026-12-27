/-
`sinc` of every rounding mode without FMA, faithful in the directed modes for `|x| < 2^900`: `1`
below `2^-27`, else `(h + l)/x` for the double-double of `sin` (`Mathri.Special.F64.qmF`), with `x`
and the result scaled by `2^-640` from `2^380` up.
-/
module

public import Mathri.Special.F64.TrigQuotM

@[expose] public section

namespace Mathri.Special.Sinc.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin FloatLib.Floats

set_option maxRecDepth 20000

/-- The word of `2^-27`. -/
def wLo : BitVec 64 := 0x3e40000000000000#64

/-- The word of `2^380`. -/
def wMid : BitVec 64 := 0x57b0000000000000#64

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- `2^-640`. -/
def wDown : Nat := 0x17f0000000000000

/-- The scale. -/
noncomputable def sincK (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wMid.toNat then
    ExecFloat.Binary.ofNatBits wOne
  else ExecFloat.Binary.ofNatBits wDown

/-- The model. -/
noncomputable def siF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat then
    ExecFloat.Binary.ofNatBits wOne
  else
    ExecFloat.Binary.mul
      (qmF m (tqN m (anNfHL ws m 0#32 x).1 (anNfHL ws m 0#32 x).2)
        (tqE m (anNfHL ws m 0#32 x).1 (anNfHL ws m 0#32 x).2)
        (ExecFloat.Binary.mul x (sincK x) m) (ExecFloat.Binary.ofNatBits 0)) (sincK x) m

/-- The program. -/
def siFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wLo)) false)
      (.note (.rem "sinc x rounds to 1 or its neighbour below 2^-27.") (.f64 wOne))
      (.let_ "k" (.ite (.ult (v# 0) (.word wMid)) (.f64 wOne) (.f64 wDown))
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "sin_any_nf_hl" .hot
            (anNfHLIR ws 0#32) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
          (tqNormIR (.mul64 (.let_ "N" (v# 1) (.let_ "Ne" (v# 1) (.let_ "D" (.mul64 (v# 9) (v# 6))
            (.let_ "De" (.f64 0) qmIR)))) (v# 4)))))))⟩

theorem siFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (siFn ws name).runM m x = siF ws m x := by
  have h := anNfHLIR_evalM ws 0#32 m x
  unfold env3 at h
  simp only [siFn, Fn1D.runM, siF, sincK, tqNormIR, Exp.evalM, Env.get, Env.pushT,
    List.reverseAux, decide_eq_true_eq]
  simp only [h, qmIR_evalM]
  split_ifs <;> rfl

end Mathri.Special.Sinc.F64.AnyMode
