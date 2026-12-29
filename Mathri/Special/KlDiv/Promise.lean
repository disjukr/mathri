/-
The `kl_divf` and `kl_div` families (`Mathri.Promise`), whose promises are those of `rel_entr` with
`k = true`.
-/
module

public import Mathri.Special.RelEntr.Promise

@[expose] public section

namespace Mathri.Special.KlDiv

open Mathri.Special.RelEntr

def kl_divf : Family IR.Fn2 where
  name := "kl_divf"
  progs := .f32x2
  promise := promise32 true
  weaken := promise32_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "kl_div(x, y) = x log(x/y) - x + y: for finite binary32 x, y > 0, mathri_kl_divf_pN(x, y) is within
   2^N ulp of it, or +inf where a value within 2^N ulp of it is beyond the largest finite one.
   x = +-0 with y >= 0 (+inf included) gives |y|; a negative argument, x > 0 with y = +-0, and
   exactly one of x and y being +inf with the other finite and positive give +inf; a NaN and
   (+inf, +inf) give NaN."

def ofKl_divf (c : Certified32 true) : Impl kl_divf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def kl_div : Family IR.Fn2D where
  name := "kl_div"
  progs := .f64x2
  promise := promise64 true
  weaken := promise64_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "kl_div(x, y) = x log(x/y) - x + y: for finite binary64 x, y > 0, mathri_kl_div_pN(x, y) is within
   2^N ulp of it, or +inf where a value within 2^N ulp of it is beyond the largest finite one.
   x = +-0 with y >= 0 (+inf included) gives |y|; a negative argument, x > 0 with y = +-0, and
   exactly one of x and y being +inf with the other finite and positive give +inf; a NaN and
   (+inf, +inf) give NaN."

def ofKl_div (c : Certified64 true) : Impl kl_div := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.KlDiv
