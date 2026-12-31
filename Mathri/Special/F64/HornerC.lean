/-
Horner's scheme in any rounding mode with FMA or without, by a `Bool`, for the special functions
whose two ladders differ in it (`gelu`, `erfi`): `hornerC fm` of a list of words, with its promise
`Mathri.Erf.HornerErr`, and the MathriIR of the two shapes, a list of constants (`hornerCIR`) and a
list of tables (`hornerTCIR`).
-/
module

public import Mathri.Erf.F32.HornerFma

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM hornerTFIR hornerTFIR_evalM HornerErr)
open Mathri.Exp10m1 (hornerM hornerFM hornerIR hornerFIR hornerIR_evalM hornerFIR_evalM)

/-- Horner's scheme with FMA (`fm`) or without. -/
noncomputable def hornerC (fm : Bool) : Mode → Binary64 → List Nat → Binary64 :=
  if fm then hornerFM else hornerM

theorem hornerC_err (fm : Bool) : HornerErr (hornerC fm) := by
  cases fm
  · exact Mathri.Erf.hornerM_HornerErr
  · exact Mathri.Erf.hornerFM_HornerErr

def hornerCIR (fm : Bool) {Γ : List Ty} (r : Exp Γ .f64) (cs : List Nat) : Exp Γ .f64 :=
  if fm then hornerFIR r cs else hornerIR r cs

theorem hornerCIR_evalM (fm : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (r : Exp Γ .f64) (ρ : Env Γ) (cs : List Nat) :
    (hornerCIR fm r cs).evalM m pool ρ = hornerC fm m (r.evalM m pool ρ) cs := by
  cases fm
  · exact hornerIR_evalM m pool r ρ cs
  · exact hornerFIR_evalM m pool r ρ cs

def hornerTCIR (fm : Bool) {Γ : List Ty} (r : Exp Γ .f64) (i : Exp Γ .u32)
    (Ts : List (List (BitVec 64))) : Exp Γ .f64 :=
  if fm then hornerTFIR r i Ts else hornerTIR r i Ts

theorem hornerTCIR_evalM (fm : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (r : Exp Γ .f64) (i : Exp Γ .u32) (ρ : Env Γ) (Ts : List (List (BitVec 64))) :
    (hornerTCIR fm r i Ts).evalM m pool ρ =
      hornerC fm m (r.evalM m pool ρ) (Ts.map fun T => erfTab T (i.evalM m pool ρ)) := by
  cases fm
  · exact hornerTIR_evalM m pool r i ρ Ts
  · exact hornerTFIR_evalM m pool r i ρ Ts

end Mathri.F64
