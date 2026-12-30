/-
**The binary64 `betainc_reg` within 8 ulp** (`prog_spec`), from the program of the start of its recurrence and the kernel for two parameters at least 8.
-/
module

public import Mathri.Special.BetaincReg.F64.Fn
public import Mathri.Special.BetaincReg.F64.KerK
import Mathri.Special.BetaincReg.F64.Ends

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Beta (Pos64)

/-- The whole program, on `[ux, ub, ua, x, b, a]` its core. -/
def prog (b : Bool) (I : StE) (J : K2E) (name : String) : Fn3D := fnE b (sideC b I J (v# 5) (v# 4) (v# 3)) name

theorem prog_spec (b : Bool) {I : StE} (hI : StEv I (kSt b)) {J : K2E} {K2 : K2F} (hJ : K2Ev J K2) (h : K2OK K2) (name : String) : Spec64 (prog b I J name).run 3 := by
  have e : (prog b I J name).run = fnF (sideF (fun bo a B y x => ker1 b bo (kSt b) a B y x) K2) := by
    funext x y z
    exact fnE_run b name (fun _ _ _ _ _ _ => sideC_eval b hI hJ _ _ _ _) x y z
  rw [e]
  exact fn_spec fun a B x ha hB hx x1 => side_ok (fun k => ker1_ok b k) h ha.1 hB.1 hx.1 ha.2 hB.2 hx.2 x1

end Mathri.Special.BetaincReg.F64
