/-
The families `sincosf` and `sincos`: programs of two results (`Mathri.InFamily.sincos`).
-/
module

public import Mathri.Promise
public import Mathri.Special.Sincos.Spec

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri

def sincosf : InFamily IR.Fn1I where
  name := "sincosf"
  progs := .f32
  promise f := Spec32 f.run 0
  sincos := some (.p 0)
  doc := "for every finite binary32 x, .sin is within 1 ulp of sin(x) and .cos of cos(x), both finite;
   NaN and infinities give NaN in both; +-0 gives +-0 and 1."

def sincos : InFamily IR.Fn1DI where
  name := "sincos"
  progs := .f64
  promise f := Spec64 f.run 0
  sincos := some (.p 0)
  doc := "for every finite binary64 x, .sin is within 1 ulp of sin(x) and .cos of cos(x), both finite;
   NaN and infinities give NaN in both; +-0 gives +-0 and 1."

/-- A program with FMA and one without. -/
def ofSincosf (c n : Certified32) : InImpl sincosf :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

def ofSincos (c n : Certified64) : InImpl sincos :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Special.Sincos
