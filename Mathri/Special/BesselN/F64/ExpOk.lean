/-
`expo_ok`: the program below the transition, `expoE`, keeps the promise of `J_n` and `Y_n` for every order `16 ≤ n ≤ 2^31`, where `n⁶·510 < w³·…`
(`Mathri.Special.BesselN.F64.Border.Ph`).
-/
module

public import Mathri.Special.BesselN.F64.ExpFn
public import Mathri.Special.BesselN.F64.Border
public import Mathri.Special.BesselN.Order
public import Mathri.Log2.F64.Data
public import Mathri.Promise.Cond
import Mathri.Special.BesselN.F64.ExpMain
import Mathri.Special.BesselN.F64.ExpEval
import Mathri.Special.BesselN.F64.Cert.ExpF
import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Border (Ph)

private theorem certs : Certs :=
  ⟨Cert.ExpF.allJ, fun j m hj hm k hk => Cert.ExpF.allY k j m hk hj hm⟩

/-- **`J_n` and `Y_n` below the transition**, `16 ≤ n ≤ 2^31`. -/
theorem expo_ok (b y : Bool) {n : ℕ} {m x : Binary64} (hn : 16 ≤ n) (n1 : n ≤ 2 ^ 31) (fm : Fin64 m) (vm : val m = n) (fx : Fin64 x) (x0 : 0 < val x) (xn : val x < n)
    (h : n ^ 6 * 510 < Ph n (val x)) {Γ : List Ty} {en ex : Exp Γ .f64} {ρ : Env Γ} (hm : en.evalP rw32 ρ = m) (hx : ex.evalP rw32 ρ = x) :
    F64.CondClose ((expoE b y Log2.F64.Data.W en ex).evalP rw32 ρ) ((if y then yR else jR) n (val x)) |val x * deriv ((if y then yR else jR) n) (val x)| 0 := by
  rw [expo_eval b y _ hm hx (cell_lt certs b Log2.F64.Inst.inst hn n1 fm vm fx xn h)]
  exact expoV_ok certs b y Log2.F64.Inst.inst hn n1 fm vm fx x0 xn h

end Mathri.Special.BesselN.F64
