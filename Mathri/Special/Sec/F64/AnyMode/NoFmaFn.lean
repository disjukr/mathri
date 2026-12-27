/-
`sec` of every rounding mode without FMA: `1` below `2^-27`, else `1/(h + l)` for the double-double
of `cos` (`Mathri.Special.F64.qmF`), faithful in the directed modes.
-/
module

public import Mathri.Special.F64.TrigQuotM

@[expose] public section

namespace Mathri.Special.Sec.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Sin FloatLib.Floats

set_option maxRecDepth 20000

/-- The word of `2^-27`. -/
def wLo : BitVec 64 := 0x3e40000000000000#64

/-- The word of `∞`. -/
def wInf : BitVec 64 := 0x7ff0000000000000#64

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- The model. -/
noncomputable def scF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLo.toNat then
    ExecFloat.Binary.ofNatBits wOne
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wInf.toNat then
    qmF m (ExecFloat.Binary.ofNatBits wOne) (ExecFloat.Binary.ofNatBits 0)
      (tqN m (anNfHL ws m 64#32 x).1 (anNfHL ws m 64#32 x).2)
      (tqE m (anNfHL ws m 64#32 x).1 (anNfHL ws m 64#32 x).2)
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The program. -/
def scFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wLo)) false)
      (.note (.rem "sec x rounds to 1 or its neighbour below 2^-27.") (.f64 wOne))
      (.ite (.expect (.ult (v# 0) (.word wInf)) true)
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) (anNfHLIR ws 64#32)
          (tqNormIR (.let_ "N" (.f64 wOne) (.let_ "Ne" (.f64 0)
            (.let_ "D" (v# 3) (.let_ "De" (v# 3) qmIR))))))
        (.note (.rem "sec of an infinity or a NaN.")
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))⟩

theorem scFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (scFn ws name).runM m x = scF ws m x := by
  have h := anNfHLIR_evalM ws 64#32 m x
  unfold env3 at h
  simp only [scFn, Fn1D.runM, scF, tqNormIR, Exp.evalM, Env.get, Env.pushT,
    List.reverseAux, decide_eq_true_eq]
  simp only [h, qmIR_evalM]
  split_ifs <;> rfl

end Mathri.Special.Sec.F64.AnyMode
