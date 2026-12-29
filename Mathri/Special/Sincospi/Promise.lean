/-
The families `sincospif` and `sincospi`: programs of two results (`Mathri.InFamily.sincos`).
-/
module

public import Mathri.Promise
public import Mathri.Special.Sincospi.Spec

@[expose] public section

namespace Mathri.Special.Sincospi

open Mathri

def sincospif : InFamily IR.Fn1I where
  name := "sincospif"
  progs := .f32
  promise f := Spec32 f.run 0
  sincos := some (.p 0)
  doc := "for every finite binary32 x, .sin is within 1 ulp of sin(pi x) and .cos of cos(pi x); sin(pi x)
   is a zero with the sign of x at an integer, cos(pi x) is +0 at n + 1/2; NaN and infinities give NaN in both."

def sincospi : InFamily IR.Fn1DI where
  name := "sincospi"
  progs := .f64
  promise f := Spec64 f.run 0
  sincos := some (.p 0)
  doc := "for every finite binary64 x, .sin is within 1 ulp of sin(pi x) and .cos of cos(pi x); sin(pi x)
   is a zero with the sign of x at an integer, cos(pi x) is +0 at n + 1/2; NaN and infinities give NaN in both."

/-- A program with FMA and one without. -/
def ofSincospif (c n : Certified32) : InImpl sincospif :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofSincospi (c n : Certified64) : InImpl sincospi :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Special.Sincospi
