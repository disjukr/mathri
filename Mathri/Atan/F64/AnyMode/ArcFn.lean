/-
**The binary64 `asin` in every rounding mode**, on the kernel `Mathri.Atan.amK`, and the
reduction it shares with `acos`.

For `a = |x| < 1` the reduction `arQ` gives a double-double of `a/√(1-a²)` below `0.7`, and of
`√(1-a²)/a` from there, so both arcs are a multiple of `π/2` plus or minus an arctangent.
`asinHL` is a double-double of the function, `asinF` the faithful ending (`Mathri.F64.fixDD`),
`asinCR` the rounded one (`Mathri.F64.zivDD`).
-/
module

public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.F64.ModeSqrt

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- The word of `0.7`, where the reduction changes form. -/
def wArMid : Nat := 0x3fe6666666666666

/-- The word of `1/2`. -/
def wArHalf : Nat := 0x3fe0000000000000

/-! ## The Lean models -/

/-- `(qh, ql)` from `y` and `z` with `z - y² = 1 - a²`: see `arQ`. -/
noncomputable def arQB (m : Mode) (lo : Bool) (a y z : Binary64) : Binary64 × Binary64 :=
  let wh := ExecFloat.Binary.fma (-y) y z m
  let wl := ExecFloat.Binary.fma (-y) y (ExecFloat.Binary.sub z wh m) m
  let sh := ExecFloat.Binary.sqrt wh m
  let ish := ExecFloat.Binary.mul sh (ExecFloat.Binary.div (d64 wOne64) wh m) m
  let sl := ExecFloat.Binary.mul
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-sh) sh wh m) wl m)
    (ExecFloat.Binary.mul (d64 wArHalf) ish m) m
  let ia := ExecFloat.Binary.div (d64 wOne64) a m
  let num := if lo then a else sh
  let den := if lo then sh else a
  let R := if lo then ish else ia
  let qh := ExecFloat.Binary.mul num R m
  let rem := ExecFloat.Binary.fma (-qh) den num m
  (qh, ExecFloat.Binary.mul (if lo then ExecFloat.Binary.fma (-qh) sl rem m
    else ExecFloat.Binary.add rem sl m) R m)

/-- The reduction: `qh + ql` close to `a/√(1-a²)` below `0.7`, to `√(1-a²)/a` from there. -/
noncomputable def arQ (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.sub (d64 wOne64) a m
  if (bits64 a).toNat < wArMid then arQB m true a a (d64 wOne64)
  else arQB m false a u (ExecFloat.Binary.add u u m)

/-- The arctangent of the reduction. -/
noncomputable def arK (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  amK m (arQ m a).1 (arQ m a).2

/-- `Ch + Cl` plus `h + l`, by a Fast2Sum of `Ch` and `h`. -/
noncomputable def arComb (m : Mode) (Ch Cl h l : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.add Ch h m
  (s, ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub Ch s m) h m)
    (ExecFloat.Binary.add Cl l m) m)

/-- `(h, l)` close to `arcsin x`, for `2^-27 ≤ |x| < 1`. -/
noncomputable def asinHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let a := d64 (absW x).toNat
  let k := arK m a
  let c := if (bits64 a).toNat < wArMid then arComb m (d64 wZero64) (d64 wZero64) k.1 k.2
    else arComb m (d64 wPI2h) (d64 wPI2l) (-k.1) (-k.2)
  (a64Sgn c.1 x, a64Sgn c.2 x)

/-- The faithful `asin`: `x` below `2^-27`. -/
noncomputable def asinF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then x
  else
    let hl := asinHL m x
    fixDD m hl.1 hl.2

/-- The rounded `asin`, or NaN. -/
noncomputable def asinCR (m : Mode) (x : Binary64) : Binary64 :=
  let hl := asinHL m x
  zivDD m (ExecFloat.Binary.ofNatBits wAmE) hl.1 hl.2

/-! ## The programs -/

/-- `a < 0.7`. -/
def arLo {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.bits64 a) (.word 0x3fe6666666666666#64)

/-- `arK`, on `[a]`. -/
def arKIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "For 2^-27 <= a < 1, in any rounding mode: h + l ~ arctan of a/sqrt(1 - a^2) below \
      0.7, of sqrt(1 - a^2)/a from there.\n1 - a^2 = z - y^2, with y = a, z = 1 below 0.7 and \
      y = 1 - a, z = 2 y (both exact) above.") <|
    .let_ "u" (.sub64 (.f64 wOne64) (v# 0))
  (.let_ "uu" (.add64 (v# 0) (v# 0))
  (.let_ "y" (.ite (arLo (v# 2)) (v# 2) (v# 1))
  (.let_ "z" (.ite (arLo (v# 3)) (.f64 wOne64) (v# 1))
  (.note (.rem "wh + wl = 1 - a^2, sh + sl its square root.") <|
    .let_ "wh" (.fma64 (.neg64 (v# 1)) (v# 1) (v# 0))
  (.let_ "wl" (.fma64 (.neg64 (v# 2)) (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "sh" (.sqrt64 (v# 1))
  (.let_ "ish" (.mul64 (v# 0) (.div64 (.f64 wOne64) (v# 2)))
  (.let_ "sl" (.mul64 (.add64 (.fma64 (.neg64 (v# 1)) (v# 1) (v# 3)) (v# 2))
    (.mul64 (.f64 wArHalf) (v# 0)))
  (.note (.rem "\nThe quotient num/den, den = sh + sl below 0.7 and num = sh + sl above, with R ~ \
      1/den: qh = num R, ql = the remainder times R.") <|
    .let_ "ia" (.div64 (.f64 wOne64) (v# 9))
  (.let_ "num" (.ite (arLo (v# 10)) (v# 10) (v# 3))
  (.let_ "den" (.ite (arLo (v# 11)) (v# 4) (v# 11))
  (.let_ "R" (.ite (arLo (v# 12)) (v# 4) (v# 2))
  (.let_ "qh" (.mul64 (v# 2) (v# 0))
  (.let_ "rem" (.fma64 (.neg64 (v# 0)) (v# 2) (v# 3))
  (.let_ "c1" (.fma64 (.neg64 (v# 1)) (v# 6) (v# 0))
  (.let_ "c2" (.add64 (v# 1) (v# 7))
  (amCall (v# 3) (.mul64 (.ite (arLo (v# 17)) (v# 1) (v# 0)) (v# 4))
    (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))))))))))

theorem arKIR_evalM (m : Mode) (pool : Nat → Binary32) (a : Binary64) :
    arKIR.evalM m pool (.cons a .nil) = ((arK m a).1, (arK m a).2, ()) := by
  unfold arKIR arK arQ
  by_cases h : (bits64 a).toNat < wArMid
  · have h' : decide ((bits64 a).toNat < (0x3fe6666666666666#64).toNat) = true := decide_eq_true h
    simp only [Exp.evalM, Env.get, amCall_evalM, arLo, h, h', arQB, ↓reduceIte]
  · have h' : decide ((bits64 a).toNat < (0x3fe6666666666666#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, amCall_evalM, arLo, h, h', arQB, ↓reduceIte, Bool.false_eq_true]

/-- A call of a program `K` of one argument that returns a pair, then `body`: for any `K`, so that
the programs below need not be unfolded. -/
theorem arPair_evalM {Γ : List Ty} {t : Ty} (name : String) (arg : String)
    (K : Exp [.f64] (.tup [.f64, .f64])) (a : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) (v w : Binary64)
    (h : K.evalM m pool (.cons (a.evalM m pool ρ) .nil) = (v, w, ())) :
    (Exp.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
      (.call (ps := [.f64]) (params := [arg]) name .hot K (.tcons a .tnil)) body).evalM m pool ρ =
      body.evalM m pool (.cons w (.cons v ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ))) h

/-- `(h, l)` by a call of `atan_red_any` on `a`, then `body` on `[l, h, …]`. -/
def arCall {Γ : List Ty} {t : Ty} (a : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["a"]) "atan_red_any" .hot arKIR (.tcons a .tnil)) body

theorem arCall_evalM {Γ : List Ty} {t : Ty} (a : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (arCall a body).evalM m pool ρ =
      body.evalM m pool (.cons (arK m (a.evalM m pool ρ)).2
        (.cons (arK m (a.evalM m pool ρ)).1 ρ)) :=
  arPair_evalM "atan_red_any" "a" arKIR a body m pool ρ _ _ (arKIR_evalM m pool _)

/-- `asinHL`, on `[x]`. -/
def asinHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ arcsin x, for 2^-27 <= |x| < 1.") <|
    .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (arCall (v# 0)
    -- [kl, kh, a, x]
    (.note (.rem "arcsin a = atan below 0.7, pi/2 - atan above: C + H.") <|
      .let_ "nh" (.neg64 (v# 1))
    (.let_ "nl" (.neg64 (v# 1))
    (.let_ "H" (.ite (arLo (v# 4)) (v# 3) (v# 1))
    (.let_ "L" (.ite (arLo (v# 5)) (v# 3) (v# 1))
    (.let_ "Ch" (.ite (arLo (v# 6)) (.f64 wZero64) (.f64 wPI2h))
    (.let_ "Cl" (.ite (arLo (v# 7)) (.f64 wZero64) (.f64 wPI2l))
    (.let_ "s" (.add64 (v# 1) (v# 3))
    (.note (.rem "arcsin is odd: the sign of x on both parts.") <|
      .tcons (amSgnIR (v# 0) (v# 10))
        (.tcons (amSgnIR (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 4)) (.add64 (v# 1) (v# 3)))
          (v# 10)) .tnil))))))))))

theorem asinHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    asinHLIR.evalM m pool (.cons x .nil) = ((asinHL m x).1, (asinHL m x).2, ()) := by
  unfold asinHLIR asinHL
  by_cases h : (bits64 (d64 (absW x).toNat)).toNat < wArMid
  · have h' : decide ((bits64 (d64 (absW x).toNat)).toNat < (0x3fe6666666666666#64).toNat) = true :=
      decide_eq_true h
    simp only [Exp.evalM, Env.get, arCall_evalM, amSgnIR, arLo, h, h', arComb, ↓reduceIte]
    rfl
  · have h' : decide
        ((bits64 (d64 (absW x).toNat)).toNat < (0x3fe6666666666666#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, arCall_evalM, amSgnIR, arLo, h, h', arComb, ↓reduceIte,
      Bool.false_eq_true]
    rfl

/-- `(h, l)` by a call of `asin_hl_any` on `x`, then `body` on `[l, h, …]`. -/
def asinCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["x"]) "asin_hl_any" .hot asinHLIR (.tcons x .tnil)) body

theorem asinCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (asinCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (asinHL m (x.evalM m pool ρ)).2
        (.cons (asinHL m (x.evalM m pool ρ)).1 ρ)) :=
  arPair_evalM "asin_hl_any" "x" asinHLIR x body m pool ρ _ _ (asinHLIR_evalM m pool _)

/-- The faithful `asin`. -/
def asinFn (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
      (.word (0x3e40000000000000#64))) false)
    (.note (.rem "asin x rounds to x or its neighbour below 2^-27.") (v# 0))
    (asinCall (v# 0) fixDDIR)⟩

theorem asinFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinFn name).runM m x = asinF m x := by
  unfold asinFn Fn1D.runM asinF
  simp only [Exp.evalM, Env.get, asinCall_evalM, fixDDIR_evalM, decide_eq_true_eq]

/-- The rounded `asin`. -/
def asinCRFn (name : String) : Fn1D := ⟨name, asinCall (v# 0) (zivDDIR wAmE)⟩

theorem asinCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (asinCRFn name).runM m x = asinCR m x := by
  unfold asinCRFn Fn1D.runM asinCR
  simp only [Exp.evalM, Env.get, asinCall_evalM, zivDDIR_evalM]

end Mathri.Atan
