/-
The power of 2 of a pair as one function of the printed program (`x2C`): the paths of the binary64 `betainc_reg` share it.
-/
module

public import Mathri.Special.BetaincReg.F64.LogExp
public import Mathri.Special.F64.EllIR

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- `xp2`, one copy. -/
def x2C {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) (nm b "betainc_exp2") .dontCare (xp2C b (v# 1) (v# 0)) (.tcons ph (.tcons pl .tnil))

theorem x2C_eval {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) : (x2C b ph pl).evalP rwPool ρ =
    ((xp2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)).1, (xp2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)).2.1, (xp2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (xp2C_eval b _ _ _)

end Mathri.Special.BetaincReg.F64
