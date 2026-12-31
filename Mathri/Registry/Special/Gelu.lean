/-
The registration of `geluf` and `gelu`, `gelu x = x·Φ(x)` (`Mathri.Registry.Base`): the correctly
rounded binary32 programs, with FMA and without, which round in every mode by themselves, their
interval versions, and the binary64 programs.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Gelu.F32.CR.Gen
public import Mathri.Special.Gelu.F32.IN.Gen
public import Mathri.Special.Gelu.F32.CR.Fma
public import Mathri.Special.Gelu.F32.IN.Fma
public import Mathri.Special.Gelu.F64.P5.Gen
public import Mathri.Special.Gelu.F64.AnyMode.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

def geluf : Fam where
  F := Gelu.geluf
  ladder := [prog Gelu.ofGelufCR Gelu.F32.CR.Fma.cr]
  ladderNoFma := [prog Gelu.ofGelufCR Gelu.F32.CR.Gen.cr]

/-- `geluf_cr` in the directed modes, with FMA. -/
def gelufModes : CRMode32 :=
  ⟨Gelu.geluf, .mk Gelu.gelu, fun _ => True, Gelu.ofGelufCR Gelu.F32.CR.Fma.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Gelu.F32.CR.Fma.isRound m x hx hf,
    "Mathri.Special.Gelu.F32.CR.Fma.spec"⟩

/-- `geluf_cr` in the directed modes, without FMA. -/
def gelufModesNoFma : CRMode32 :=
  ⟨Gelu.geluf, .mk Gelu.gelu, fun _ => True, Gelu.ofGelufCR Gelu.F32.CR.Gen.cr, rfl,
    fun {m} _ x hx _ hf => by
      rw [Erased.out_mk] at hf ⊢; exact Gelu.F32.CR.Gen.isRound m x hx hf,
    "Mathri.Special.Gelu.F32.CR.Gen.spec"⟩

/-- The binary64 `gelu`: one program, with FMA or without. -/
def gelu : Fam where
  F := Gelu.gelu64
  ladder := [prog Gelu.ofGelu Gelu.F64.P5.Gen.p5]
  ladderNoFma := [prog Gelu.ofGelu Gelu.F64.P5.Gen.p5NoFma]
  minP := 5

def geluEntries : Entries where
  fams := [geluf, gelu]
  inFams := [⟨Gelu.gelufIn, Gelu.ofGelufIn Gelu.F32.IN.Fma.certified Gelu.F32.IN.Gen.certified⟩]
  crModes32 := [gelufModes]
  crModes32NoFma := [gelufModesNoFma]
  anyModesIn := [Gelu.F32.IN.Fma.any, Gelu.F32.IN.Gen.any]
  -- what `mathri_gelu_p5` runs outside round-to-nearest
  altModes64 := [Gelu.F64.AnyMode.p5]
  altModes64NoFma := [Gelu.F64.AnyMode.p5NoFma]

end Mathri.Registry
