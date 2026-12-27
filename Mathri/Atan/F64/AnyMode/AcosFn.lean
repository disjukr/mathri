/-
**The binary64 `acos` in every rounding mode**, on the reduction `Mathri.Atan.arK` of `asin`:
`acosHL` is a double-double of the function, `acosF` the faithful ending (`Mathri.F64.fixDD`),
`acosCR` the rounded one (`Mathri.F64.zivDD`).
-/
module

public import Mathri.Atan.F64.AnyMode.ArcFn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- `(h, l)` close to `arccos x`, for `|x| < 1`. -/
noncomputable def acosHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let a := d64 (absW x).toNat
  if (bits64 a).toNat < (0x3e40000000000000#64).toNat then
    (d64 wPI2h, ExecFloat.Binary.sub (d64 wPI2l) x m)
  else
    let k := arK m a
    if (bits64 x).toNat < (0x8000000000000000#64).toNat then
      if (bits64 a).toNat < wArMid then arComb m (d64 wPI2h) (d64 wPI2l) (-k.1) (-k.2)
      else arComb m (d64 wZero64) (d64 wZero64) k.1 k.2
    else
      if (bits64 a).toNat < wArMid then arComb m (d64 wPI2h) (d64 wPI2l) k.1 k.2
      else arComb m (d64 wPIh) (d64 wPIl) (-k.1) (-k.2)

/-- The faithful `acos`. -/
noncomputable def acosF (m : Mode) (x : Binary64) : Binary64 :=
  let hl := acosHL m x
  fixDD m hl.1 hl.2

/-- The rounded `acos`, or NaN. -/
noncomputable def acosCR (m : Mode) (x : Binary64) : Binary64 :=
  let hl := acosHL m x
  zivDD m (ExecFloat.Binary.ofNatBits wAmE) hl.1 hl.2

/-! ## The programs -/

/-- `acosHL` from `2^-27`, on `[a, x]`. -/
def acosBigIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  arCall (v# 0)
    -- [kl, kh, a, x]
    (.note (.rem "arccos x = C + H: pi/2 -+ atan below 0.7; atan or pi - atan above.") <|
      .let_ "nh" (.neg64 (v# 1))
    (.let_ "nl" (.neg64 (v# 1))
    (.let_ "H1" (.ite (.ult (.bits64 (v# 5)) (.word 0x8000000000000000#64)) (v# 1) (v# 3))
    (.let_ "L1" (.ite (.ult (.bits64 (v# 6)) (.word 0x8000000000000000#64)) (v# 1) (v# 3))
    (.let_ "H2" (.ite (.ult (.bits64 (v# 7)) (.word 0x8000000000000000#64)) (v# 5) (v# 3))
    (.let_ "L2" (.ite (.ult (.bits64 (v# 8)) (.word 0x8000000000000000#64)) (v# 5) (v# 3))
    (.let_ "H" (.ite (arLo (v# 8)) (v# 3) (v# 1))
    (.let_ "L" (.ite (arLo (v# 9)) (v# 3) (v# 1))
    (.let_ "Cn" (.ite (.ult (.bits64 (v# 11)) (.word 0x8000000000000000#64))
      (.f64 wZero64) (.f64 wPIh))
    (.let_ "Ch" (.ite (arLo (v# 11)) (.f64 wPI2h) (v# 0))
    (.let_ "Dn" (.ite (.ult (.bits64 (v# 13)) (.word 0x8000000000000000#64))
      (.f64 wZero64) (.f64 wPIl))
    (.let_ "Cl" (.ite (arLo (v# 13)) (.f64 wPI2l) (v# 0))
    (.let_ "s" (.add64 (v# 2) (v# 5))
    (.tcons (v# 0)
      (.tcons (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 6)) (.add64 (v# 1) (v# 5)))
        .tnil)))))))))))))))

theorem acosBigIR_evalM (m : Mode) (pool : Nat → Binary32) (a x : Binary64) :
    acosBigIR.evalM m pool (.cons a (.cons x .nil)) =
      (let k := arK m a
       let c := if (bits64 x).toNat < (0x8000000000000000#64).toNat then
          if (bits64 a).toNat < wArMid then arComb m (d64 wPI2h) (d64 wPI2l) (-k.1) (-k.2)
          else arComb m (d64 wZero64) (d64 wZero64) k.1 k.2
        else
          if (bits64 a).toNat < wArMid then arComb m (d64 wPI2h) (d64 wPI2l) k.1 k.2
          else arComb m (d64 wPIh) (d64 wPIl) (-k.1) (-k.2)
       (c.1, c.2, ())) := by
  unfold acosBigIR
  have e : wArMid = (0x3fe6666666666666#64).toNat := rfl
  by_cases h : (bits64 a).toNat < (0x3fe6666666666666#64).toNat <;>
    by_cases hx : (bits64 x).toNat < (0x8000000000000000#64).toNat <;>
    simp only [Exp.evalM, Env.get, arCall_evalM, arLo, e, h, hx, arComb, decide_true,
      decide_false, ↓reduceIte, Bool.false_eq_true]

/-- `acosHL`, on `[x]`. -/
def acosHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ arccos x, for |x| < 1.") <|
    .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0x3e40000000000000#64)) false)
    (.note (.rem "arccos x = pi/2 - x up to x^3.") <|
      .tcons (.f64 wPI2h) (.tcons (.sub64 (.f64 wPI2l) (v# 1)) .tnil))
    acosBigIR)

theorem acosHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    acosHLIR.evalM m pool (.cons x .nil) = ((acosHL m x).1, (acosHL m x).2, ()) := by
  unfold acosHLIR acosHL
  by_cases h : (bits64 (d64 (absW x).toNat)).toNat < (0x3e40000000000000#64).toNat
  · simp only [Exp.evalM, Env.get, h, decide_true, ↓reduceIte]
  · simp only [Exp.evalM, Env.get, h, decide_false, ↓reduceIte, Bool.false_eq_true,
      acosBigIR_evalM]

/-- `(h, l)` by a call of `acos_hl_any` on `x`, then `body` on `[l, h, …]`. -/
def acosCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["x"]) "acos_hl_any" .hot acosHLIR (.tcons x .tnil)) body

theorem acosCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (acosCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (acosHL m (x.evalM m pool ρ)).2
        (.cons (acosHL m (x.evalM m pool ρ)).1 ρ)) :=
  arPair_evalM "acos_hl_any" "x" acosHLIR x body m pool ρ _ _ (acosHLIR_evalM m pool _)

/-- The faithful `acos`. -/
def acosFn (name : String) : Fn1D := ⟨name, acosCall (v# 0) fixDDIR⟩

theorem acosFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acosFn name).runM m x = acosF m x := by
  unfold acosFn Fn1D.runM acosF
  simp only [Exp.evalM, Env.get, acosCall_evalM, fixDDIR_evalM]

/-- The rounded `acos`. -/
def acosCRFn (name : String) : Fn1D := ⟨name, acosCall (v# 0) (zivDDIR wAmE)⟩

theorem acosCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (acosCRFn name).runM m x = acosCR m x := by
  unfold acosCRFn Fn1D.runM acosCR
  simp only [Exp.evalM, Env.get, acosCall_evalM, zivDDIR_evalM]

end Mathri.Atan
