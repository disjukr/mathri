/-
What the program of `Mathri.Erfc.ntFn` computes in the mode `m` from `|x| = 26` up: `Mathri.Erfc.ntM`.
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.Tail
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (e64Fin e64FinIR_evalM)
open Mathri.Exp10m1 (hornerIR_evalM)

theorem ntFinIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (q : Binary64) (ρ : Env Γ) :
    ntFinIR.evalM m pool (.cons q ρ) = ntFin m q := by
  simp only [ntFinIR, ntFin, ntW, Exp.evalM, Env.get, decide_eq_true_eq,
    show (BitVec.ofNat 64 ntSub).toNat = ntSub from rfl]

theorem ntSubIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (ntSubIR Mathri.Erfc.F64.Data.words).evalM m pool
        (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = ntSubM m x := by
  unfold ntSubIR ntSubM c64BigM c64Comb c64U c64W c64Z c64Sh c64Sq c64J
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, c64CellIR_evalM, hornerIR_evalM,
    e64FinIR_evalM, ntFinIR_evalM]
  rfl

theorem ntFn_runM (m : Mode) (name : String) {x : Binary64} (hx : wAlt ≤ (absW x).toNat) :
    (ntFn name).runM m x = ntM m x := by
  have hsub := ntSubIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w) x
  unfold ntFn Fn1D.runM ntIR ntM
  rw [ite_eq_right (c := (absW x).toNat < ntLo) (by unfold ntLo; unfold wAlt at hx; omega),
    ite_eq_right (c := (absW x).toNat < wAlt) (by omega)]
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, hsub, decide_eq_true_eq,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 wZero).toNat = wZero from rfl]

end Mathri.Erfc
