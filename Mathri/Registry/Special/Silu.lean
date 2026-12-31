/-
The registration of `siluf` and `silu`, `silu x = x/(1 + e^-x)` (`Mathri.Registry.Base`): the
correctly rounded binary32 programs, with FMA and without, which round in every mode by themselves,
their interval versions, and the binary64 programs.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Silu.F32.CR.Gen
public import Mathri.Special.Silu.F32.IN.Gen
public import Mathri.Special.Silu.F32.CR.Fma
public import Mathri.Special.Silu.F32.IN.Fma
public import Mathri.Special.Silu.F64.P3.Gen
public import Mathri.Special.Silu.F64.AnyMode.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def siluf : Fam where
  F := Silu.siluf
  ladder := [prog Silu.ofSilufCR Silu.F32.CR.Fma.cr]
  ladderNoFma := [prog Silu.ofSilufCR Silu.F32.CR.Gen.cr]

/-- `siluf_cr` in the directed modes, with FMA. -/
def silufModes : CRMode32 :=
  ⟨Silu.siluf, .mk Silu.silu, fun _ => True, Silu.ofSilufCR Silu.F32.CR.Fma.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Silu.F32.CR.Fma.isRound m x hx hf,
    "Mathri.Special.Silu.F32.CR.Fma.spec"⟩

/-- `siluf_cr` in the directed modes, without FMA. -/
def silufModesNoFma : CRMode32 :=
  ⟨Silu.siluf, .mk Silu.silu, fun _ => True, Silu.ofSilufCR Silu.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Silu.F32.CR.Gen.isRound m x hx hf,
    "Mathri.Special.Silu.F32.CR.Gen.spec"⟩

/-- The binary64 `silu`: one program, with FMA or without. -/
def silu : Fam where
  F := Silu.silu64
  ladder := [prog Silu.ofSilu Silu.F64.P3.Gen.p3]
  ladderNoFma := [prog Silu.ofSilu Silu.F64.P3.Gen.p3NoFma]
  minP := 3

def siluEntries : Entries where
  fams := [siluf, silu]
  inFams := [⟨Silu.silufIn, Silu.ofSilufIn Silu.F32.IN.Fma.certified Silu.F32.IN.Gen.certified⟩]
  crModes32 := [silufModes]
  crModes32NoFma := [silufModesNoFma]
  anyModesIn := [Silu.F32.IN.Fma.any, Silu.F32.IN.Gen.any]
  -- what `mathri_silu_p3` runs outside round-to-nearest
  tryModes := [Silu.F64.AnyMode.alt]
  tryModesNoFma := [Silu.F64.AnyMode.altNoFma]

end Mathri.Registry
