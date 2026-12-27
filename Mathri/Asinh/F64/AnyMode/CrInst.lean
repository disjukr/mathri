/-
The instances of `Mathri.AltDir64` for binary64 `asinh`, `acosh` and `atanh`: in the directed
modes, NaN or the result rounded in the mode, for `2^-40 ≤ |x| < 2^1021` (`asinh`),
`1 + 2^-16 ≤ |x| < 2^1021` (`acosh`) and `2^-40 ≤ |x| < 1` (`atanh`).
-/
module

public import Mathri.Asinh.F64.AnyMode.CrGen
public import Mathri.Asinh.F64.AnyMode.CrFinal
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.CrInst

open Mathri Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Asinh.CrAny Mathri.Asinh.F64.AnyMode.CrGen

def asinhAltDir : AltDir64 where
  func := "asinh"
  F := .mk Real.arsinh
  alt := asinhCr
  lo := wCraTiny
  bound := wCraHuge
  anyMode := fun m _ x hx hlo hb => by
    rw [asinhCr, asmCrFn_runM, Erased.out_mk]
    exact asm_cr64 m hx hlo hb
  theorem_ := "In the directed modes mathri_asinh_cr returns the correctly rounded value or NaN \
    for 2^-40 <= |x| < 2^1021."

def acoshAltDir : AltDir64 where
  func := "acosh"
  F := .mk Real.arcosh
  alt := acoshCr
  lo := wCraOne
  bound := wCraHuge
  anyMode := fun m _ x hx hlo hb => by
    rw [acoshCr, acmCrFn_runM, Erased.out_mk]
    exact acm_cr64 m hx hlo hb
  theorem_ := "In the directed modes mathri_acosh_cr returns the correctly rounded value or NaN \
    for 1 + 2^-16 <= x < 2^1021."

def atanhAltDir : AltDir64 where
  func := "atanh"
  F := .mk Real.artanh
  alt := atanhCr
  lo := wCraTiny
  bound := wCraUnit
  anyMode := fun m hm x hx hlo hb => by
    rw [atanhCr, atmCrFn_runM, Erased.out_mk]
    exact atm_cr64 m hm hx hlo hb
  theorem_ := "In the directed modes mathri_atanh_cr returns the correctly rounded value or NaN \
    for 2^-40 <= |x| < 1."

end Mathri.Asinh.F64.AnyMode.CrInst
