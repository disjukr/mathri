/-
**The binary64 `asinpi` and `acospi` in every rounding mode**, for `|x| < 1`: the double-double of
`arcsin x` or `arccos x` (`Mathri.Atan.asinHL`, `acosHL`) times `1/π` (`ivMul`). `asinpi` takes
`(x, x³/6)` for the arcsine below `2^-27`, and below `2^-500` the integer toward-zero value of
`|x|/π` (`atpTiny`).
* `atsF` and `atcF` are faithful: the directed modes of every `_pN` (`Mathri.AltMode64`);
* `atsCR` and `atcCR` are rounded in the mode or NaN: those of `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Atan.F64.AnyMode.ArcFn
public import Mathri.Atan.F64.AnyMode.AcosFn
public import Mathri.Atanpi.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- The word of `1/6`. -/
def wIvSixth : Nat := 0x3fc5555555555555

/-! ## The Lean models -/

/-- `(x, x³/6)`, close to `arcsin x` for small `x`. -/
noncomputable def atsSmall (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  (x, ExecFloat.Binary.mul (ExecFloat.Binary.mul (ExecFloat.Binary.mul x x m) x m)
    (d64 wIvSixth) m)

/-- `(h, l)` close to `arcsin x`. -/
noncomputable def atsArc (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then atsSmall m x
  else asinHL m x

/-- The double-double of `asinpi x`. -/
noncomputable def atsHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ivMul m (atsArc m x).1 (atsArc m x).2

/-- The faithful `asinpi`. -/
noncomputable def atsF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny then atpTiny x
  else fixDD m (atsHL m x).1 (atsHL m x).2

/-- The rounded `asinpi`, or NaN. -/
noncomputable def atsCR (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny then
    ExecFloat.Binary.add (atpTiny x) (atpEta x) m
  else zivDD m (ExecFloat.Binary.ofNatBits wIvE) (atsHL m x).1 (atsHL m x).2

/-- The double-double of `acospi x`. -/
noncomputable def atcHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ivMul m (acosHL m x).1 (acosHL m x).2

/-- The faithful `acospi`. -/
noncomputable def atcF (m : Mode) (x : Binary64) : Binary64 :=
  fixDD m (atcHL m x).1 (atcHL m x).2

/-- The word of `2^-61`, below which `acospi x` is next to `1/2`. -/
def wIvNearHalf : Nat := 0x3c20000000000000

/-- `1/2` moved by `2^-1074` against the sign of `x`. -/
noncomputable def atcNear (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (.ofNatBits wIvHalf.toNat)
    (.ofNatBits (0x8000000000000001#64 ^^^ (bits64 x &&& 0x8000000000000000#64)).toNat) m

/-- The rounded `acospi`, or NaN. -/
noncomputable def atcCR (m : Mode) (x : Binary64) : Binary64 :=
  if ((bits64 x &&& 0x7fffffffffffffff#64) - 1#64).toNat < (0x3c1fffffffffffff#64).toNat then
    atcNear m x
  else zivDD m (ExecFloat.Binary.ofNatBits wIvE) (atcHL m x).1 (atcHL m x).2

/-! ## The programs -/

/-- `atsArc`, on `[x]`. -/
def atsArcIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x3e40000000000000#64)) false)
    (.note (.rem "arcsin x = x + x^3/6 up to x^5.") <|
      .tcons (v# 0) (.tcons (.mul64 (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0))
        (.f64 0x3fc5555555555555)) .tnil))
    (asinCall (v# 0) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem atsArcIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    atsArcIR.evalM m pool (.cons x .nil) = ((atsArc m x).1, (atsArc m x).2, ()) := by
  unfold atsArcIR atsArc
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · simp only [Exp.evalM, Env.get, h, decide_true, ↓reduceIte, atsSmall]
    rfl
  · simp only [Exp.evalM, Env.get, h, decide_false, ↓reduceIte, Bool.false_eq_true,
      asinCall_evalM]

/-- The program around the ending `mid`, with `tiny` below `2^-500`. -/
def atsIR (tiny : Exp [.f64] .f64) (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) :
    Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x20b0000000000000#64)) false)
    tiny
    (.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) atsArcIR (atpMid mid))

/-- The faithful program. -/
def atsFn (name : String) : Fn1D := ⟨name, atsIR atpTinyIR fixDDIR⟩

/-- The rounded program. -/
def atsCRFn (name : String) : Fn1D :=
  ⟨name, atsIR (.add64 atpTinyIR (atpEtaIR (v# 0))) (zivDDIR wIvE)⟩

private theorem ats_runM (tiny : Exp [.f64] .f64) (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64)
    (m : Mode) (x : Binary64) (t : Binary64) (g : Binary64 → Binary64 → Binary64)
    (ht : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny →
      tiny.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = t)
    (hm : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (atsHL m x).2 (.cons (atsHL m x).1 (.cons (atsArc m x).2 (.cons (atsArc m x).1
        (.cons x .nil))))) = g (atsHL m x).1 (atsHL m x).2) :
    (atsIR tiny mid).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny then t
      else g (atsHL m x).1 (atsHL m x).2 := by
  have mid_eq : (Exp.unpack (ts := [.f64, .f64]) (names := ["h", "l"]) atsArcIR (atpMid mid)).evalM
      m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        g (atsHL m x).1 (atsHL m x).2 := by
    simp only [atpMid, Exp.evalM, atsArcIR_evalM, ivMulIR_evalM, Env.pushT, List.reverseAux]
    exact hm
  unfold atsIR
  simp only [Exp.evalM, Env.get] at mid_eq ⊢
  rw [mid_eq, show (0x20b0000000000000#64).toNat = wIvTiny from rfl]
  simp only [decide_eq_true_eq]
  by_cases h : (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny
  · rw [ite_eq_left h, ite_eq_left h]
    exact ht h
  · rw [ite_eq_right h, ite_eq_right h]

theorem atsFn_runM (name : String) (m : Mode) (x : Binary64) : (atsFn name).runM m x = atsF m x :=
  ats_runM _ _ m x _ (fixDD m) (fun h => atpTinyIR_evalM m _ x h) (by simp only [fixDDIR_evalM])

theorem atsCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (atsCRFn name).runM m x = atsCR m x :=
  ats_runM _ _ m x _ (zivDD m (ExecFloat.Binary.ofNatBits wIvE)) (fun h => by
    simp only [Exp.evalM, atpTinyIR_evalM m _ x h, atpEtaIR, Env.get, atpEta]) (by
    simp only [zivDDIR_evalM])

/-- `acospi` with the ending `mid`. -/
def atcIR (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) : Exp [.f64] .f64 :=
  acosCall (v# 0) (atpMid mid)

/-- The faithful program. -/
def atcFn (name : String) : Fn1D := ⟨name, atcIR fixDDIR⟩

/-- `atcNear`, on `[x]`. -/
def atcNearIR : Exp [.f64] .f64 :=
  .note (.rem "0 < |x| < 2^-61: acospi x is 1/2 moved by less than 2^-62 against the sign of x.") <|
    .add64 (.ofBits64 (.word wIvHalf)) (.ofBits64 (.xor (.word 0x8000000000000001#64)
      (.and (.bits64 (v# 0)) (.word 0x8000000000000000#64))))

/-- The rounded program. -/
def atcCRFn (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x3c1fffffffffffff#64)) false)
    atcNearIR
    (atcIR (zivDDIR wIvE))⟩

private theorem atc_runM (mid : Exp [.f64, .f64, .f64, .f64, .f64] .f64) (m : Mode) (x : Binary64)
    (g : Binary64 → Binary64 → Binary64)
    (hm : mid.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (atcHL m x).2 (.cons (atcHL m x).1 (.cons (acosHL m x).2 (.cons (acosHL m x).1
        (.cons x .nil))))) = g (atcHL m x).1 (atcHL m x).2) :
    (atcIR mid).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      g (atcHL m x).1 (atcHL m x).2 := by
  unfold atcIR
  rw [acosCall_evalM]
  simp only [atpMid, Exp.evalM, Env.get, ivMulIR_evalM, Env.pushT, List.reverseAux]
  exact hm

theorem atcFn_runM (name : String) (m : Mode) (x : Binary64) : (atcFn name).runM m x = atcF m x :=
  atc_runM _ m x (fixDD m) (by simp only [fixDDIR_evalM])

theorem atcCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (atcCRFn name).runM m x = atcCR m x := by
  have mid := atc_runM (zivDDIR wIvE) m x (zivDD m (ExecFloat.Binary.ofNatBits wIvE))
    (by simp only [zivDDIR_evalM])
  have near : atcNearIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      atcNear m x := by
    simp only [atcNearIR, Exp.evalM, Env.get, atcNear]
  unfold atcCRFn Fn1D.runM atcCR
  simp only [Exp.evalM, Env.get, near, decide_eq_true_eq]
  split_ifs
  · rfl
  · exact mid

end Mathri.Atanpi.F64.AnyMode
