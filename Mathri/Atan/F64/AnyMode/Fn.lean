/-
**The binary64 `atan` in every rounding mode**, on the kernel `Mathri.Atan.amK`.

`amHL` is a double-double of `arctan x`: the kernel at `|x|` below `255`, `π/2` minus the kernel at
`1/|x|` above, then the sign of `x` on both parts.
* `amF` ends with `Mathri.F64.fixDD`, faithful: the directed modes of every `_pN`
  (`Mathri.AltMode64`);
* `amCR` ends with `Mathri.F64.zivDD`, rounded in the mode or NaN: those of `_cr`
  (`Mathri.AltDir64`).
-/
module

public import Mathri.Atan.F64.AnyMode.Kernel
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeDD
public import Mathri.F64.Word
public import Mathri.Atan.F64.XTab
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `(h, l)` close to `arctan a` for `a ≥ 255`, as `π/2 - arctan (1/a)`. -/
noncomputable def amFar (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let q := ExecFloat.Binary.div (d64 wOne64) a m
  let ql := ExecFloat.Binary.mul (ExecFloat.Binary.fma (-q) a (d64 wOne64) m) q m
  let t := amK m q ql
  let h := ExecFloat.Binary.sub (d64 wPI2h) t.1 m
  (h, ExecFloat.Binary.add (ExecFloat.Binary.sub (d64 wPI2l) t.2 m)
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wPI2h) h m) t.1 m) m)

/-- `(h, l)` close to `arctan |x|`. -/
noncomputable def amPos (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let a := d64 (absW x).toNat
  if (bits64 a).toNat < wX255 then amK m a (d64 wZero64) else amFar m a

/-- `(h, l)` close to `arctan x`. -/
noncomputable def amHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let r := amPos m x
  (a64Sgn r.1 x, a64Sgn r.2 x)

/-- The faithful function: `x` below `2^-27`. -/
noncomputable def amF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then x
  else
    let hl := amHL m x
    fixDD m hl.1 hl.2

/-- The width of the rounding test, `2^-62`. -/
def wAmE : Nat := 0x3c10000000000000

/-- The rounded function, or NaN. -/
noncomputable def amCR (m : Mode) (x : Binary64) : Binary64 :=
  let hl := amHL m x
  zivDD m (ExecFloat.Binary.ofNatBits wAmE) hl.1 hl.2

/-! ## The programs -/

/-- The word `y` with the sign of `x` flipped in. -/
def amSgnIR {Γ : List Ty} (y x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 y) (.and (.bits64 x) (.word 0x8000000000000000#64)))

/-- `amFar` on `[a, …]`. -/
def amFarIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "arctan a = pi/2 - arctan(1/a), 1/a = q + ql.") <|
    .let_ "q" (.div64 (.f64 wOne64) (v# 0))
  (.let_ "ql" (.mul64 (.fma64 (.neg64 (v# 0)) (v# 1) (.f64 wOne64)) (v# 0))
  (amCall (v# 1) (v# 0)
    -- [tl, th, ql, q, a]
    (.let_ "h" (.sub64 (.f64 wPI2h) (v# 1))
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (.f64 wPI2l) (v# 1))
      (.sub64 (.sub64 (.f64 wPI2h) (v# 0)) (v# 2))) .tnil)))))

theorem amFarIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    amFarIR.evalM m pool (.cons a ρ) = ((amFar m a).1, (amFar m a).2, ()) := by
  simp only [amFarIR, Exp.evalM, Env.get, amCall_evalM, amFar]

/-- `amHL`, on `[x]`. -/
def amHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ arctan x within 2^-63 of it, for \
      2^-27 <= |x| < 2^400.") <|
    .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.unpack (ts := [.f64, .f64]) (names := ["ph", "pl"])
    (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0x406fe00000000000#64)) true)
      (amCall (v# 0) (.f64 wZero64) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
      amFarIR)
    -- [pl, ph, a, x]
    (.note (.rem "arctan is odd: the sign of x on both parts.") <|
      .tcons (amSgnIR (v# 1) (v# 3)) (.tcons (amSgnIR (v# 0) (v# 3)) .tnil)))

theorem amHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    amHLIR.evalM m pool (.cons x .nil) = ((amHL m x).1, (amHL m x).2, ()) := by
  unfold amHLIR amHL amPos
  by_cases h : (bits64 (d64 (absW x).toNat)).toNat < wX255
  · have h' : decide ((bits64 (d64 (absW x).toNat)).toNat < (0x406fe00000000000#64).toNat) = true :=
      decide_eq_true h
    simp only [Exp.evalM, Env.get, amCall_evalM, amSgnIR, h, h', ↓reduceIte]
    rfl
  · have h' : decide
        ((bits64 (d64 (absW x).toNat)).toNat < (0x406fe00000000000#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, amFarIR_evalM, amSgnIR, h, h', ↓reduceIte, Bool.false_eq_true]
    rfl

/-- `(h, l)` by a call of `atan_hl_any` on `x`, then `body` on `[l, h, …]`. -/
def amHLCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["x"]) "atan_hl_any" .hot amHLIR (.tcons x .tnil)) body

theorem amHLCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (amHLCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (amHL m (x.evalM m pool ρ)).2
        (.cons (amHL m (x.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (amHLIR_evalM m pool (x.evalM m pool ρ))

/-- The faithful program. -/
def amFn (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
      (.word (0x3e40000000000000#64))) false)
    (.note (.rem "atan x rounds to x or its neighbour below 2^-27.") (v# 0))
    (amHLCall (v# 0) fixDDIR)⟩

theorem amFn_runM (name : String) (m : Mode) (x : Binary64) : (amFn name).runM m x = amF m x := by
  unfold amFn Fn1D.runM amF
  simp only [Exp.evalM, Env.get, amHLCall_evalM, fixDDIR_evalM, decide_eq_true_eq]

/-- The rounded program. -/
def amCRFn (name : String) : Fn1D := ⟨name, amHLCall (v# 0) (zivDDIR wAmE)⟩

theorem amCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (amCRFn name).runM m x = amCR m x := by
  unfold amCRFn Fn1D.runM amCR
  simp only [Exp.evalM, Env.get, amHLCall_evalM, zivDDIR_evalM]

end Mathri.Atan
