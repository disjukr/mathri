/-
The binary64 `sin` and `cos` of every rounding mode, as MathriIR programs and their Lean models: for
`|x| < 2^29`, the reduction (`Mathri.Sin.F64.AnyMode.Red`) and the kernel (`Mathri.Sin.F64.AnyMode.Kernel`)
at the table's row `k + off`, `off = 0` for `sin` and `64` for `cos`, give `h + l`; then

* `anFn` ends with `Mathri.F64.fixDD`, faithful: the directed modes of every `_pN` (`Mathri.AltMode64`);
* `anCRFn` ends with `Mathri.F64.zivDD`, rounded in the mode or NaN: those of `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Sin.F64.AnyMode.Red
public import Mathri.Sin.F64.AnyMode.Kernel
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeDD
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- The kernel at the table's row `i mod 256`: `(h, l)`. -/
def anKer (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  let r := ExecFloat.Binary.add rh rl m
  anSide m (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh
    (anPoly m r rl).1 (anPoly m r rl).2

/-- `(h, l)` close to `sin(x + off·π/128)`. -/
noncomputable def anHL (ws : List (BitVec 64)) (m : Mode) (x : Binary64) (off : BitVec 32) :
    Binary64 × Binary64 :=
  let s := anS m x
  let rr := anRR m (near36K m s) x
  anKer ws m ((near36B s >>> 16).setWidth 32 + off) rr.1 rr.2

/-- The faithful function: `x`, or `1` for `cos`, below `2^-27`. -/
noncomputable def anF (ws : List (BitVec 64)) (cos : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e40000000000000#64).toNat then
    if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
  else
    let hl := anHL ws m x (if cos then 64#32 else 0#32)
    fixDD m hl.1 hl.2

/-- The width of the rounding test, `384·2^-69 = 1.5·2^-61`. -/
def wAnE : Nat := 0x3c28000000000000

/-- The rounded function, or NaN. -/
noncomputable def anCR (ws : List (BitVec 64)) (cos : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  let hl := anHL ws m x (if cos then 64#32 else 0#32)
  zivDD m (ExecFloat.Binary.ofNatBits wAnE) hl.1 hl.2

/-! ## The programs -/

/-- `(h, l)`, on `[off, x]`. -/
def anHLIR (ws : List (BitVec 64)) : Exp [.u32, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ sin(x + off*pi/128) within 2^-60.6 of it, for \
      2^-27 <= |x| < 2^29.\nReduction: x = k*pi/128 + rh + rl. s = x*128/pi + 1.5*2^36 keeps 16 bits \
      below the integer part; k rounds it to nearest on its word b, whatever the mode.") <|
    .let_ "s" (.fma64 (v# 1) (.f64 wMK) (.f64 wSh36))
  (.let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.note (.rem "pi/128 = P1 + P2 + P3: r1 = x - k*P1 (exact), k*P2 = w + we (exact).") <|
    .let_ "r1" (.fma64 (v# 0) (.f64 wNP1) (v# 4))
  (.let_ "w" (.mul64 (v# 1) (.f64 wP2))
  (.let_ "we" (.fma64 (v# 2) (.f64 wP2) (.neg64 (v# 0)))
  (.let_ "rh" (.sub64 (v# 2) (v# 1))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.fma64 (v# 4) (.f64 wP3) (v# 1)))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.note (.rem "\nThe table row (k + off) mod 256 holds sin and cos of (k + off)*pi/128 as sh + sl and \
      ch + cl.") <|
    .let_ "j" (.shl (.iadd (.trunc (.shr (v# 7) 16)) (v# 9)) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "\nPolynomials: v ~ sin r - r + rl and c ~ cos r - 1.") <|
    .let_ "z" (.mul64 (v# 5) (v# 5))
  (.let_ "r3" (.mul64 (v# 6) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (.fma64 (v# 1) (.fma64 (v# 2) (.fma64 (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 9))
  (.let_ "c" (.mul64 (v# 3) (.fma64 (v# 1) (.f64 wqC6) (.fma64 (v# 3) (.f64 wqC4) (.f64 wNH))))
  (.note (.rem "\nh = sh + ch*rh, he its rounding error (rounded once more), pe that of ch*rh (exact).") <|
    .let_ "p" (.mul64 (v# 6) (v# 12))
  (.let_ "pe" (.fma64 (v# 7) (v# 13) (.neg64 (v# 0)))
  (.let_ "h" (.add64 (v# 10) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 11) (v# 0)) (v# 2))
    (.note (.rem "l collects all below h: he, sl, cl*rh, sh*(cos r - 1) and ch*(sin r - r + rl).") <|
     .tcons (v# 1) (.tcons (.fma64 (v# 10) (v# 5) (.fma64 (v# 12) (v# 4) (.add64 (.add64 (v# 0) (v# 11))
      (.fma64 (v# 9) (v# 16) (v# 2))))) .tnil))))))))))))))))))))))))

theorem anHLIR_evalM (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (x : Binary64)
    (off : BitVec 32) : (anHLIR ws).evalM m pool (.cons off (.cons x .nil)) =
      ((anHL ws m x off).1, (anHL ws m x off).2, ()) := by
  simp only [anHLIR, Exp.evalM, Env.get, anHL, anKer, anSide, anPoly, anRR, anS, near36K, near36B]

/-- `(h, l)` by a call of `trig64_any` on `x` and `off`, then `body` on `[l, h, …]`. -/
def anCall {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (off : BitVec 32) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .u32]) (params := ["x", "off"]) "trig64_any" .hot (anHLIR ws)
      (.tcons x (.tcons (.word off) .tnil))) body

theorem anCall_evalM {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (off : BitVec 32) (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: Γ) t) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anCall ws off x body).evalM m pool ρ =
      body.evalM m pool (.cons (anHL ws m (x.evalM m pool ρ) off).2
        (.cons (anHL ws m (x.evalM m pool ρ) off).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anHLIR_evalM ws m pool (x.evalM m pool ρ) off)

/-- The faithful program. -/
def anFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
      (.word (0x3e40000000000000#64))) false)
    (.note (.rem (if cos then "cos x rounds to 1 or its neighbour below 2^-27." else
      "sin x rounds to x or its neighbour below 2^-27."))
      (if cos then .f64 0x3ff0000000000000 else (v# 0)))
    (anCall ws (if cos then 64#32 else 0#32) (v# 0) fixDDIR)⟩

theorem anFn_runM (ws : List (BitVec 64)) (cos : Bool) (name : String) (m : Mode) (x : Binary64) :
    (anFn ws cos name).runM m x = anF ws cos m x := by
  unfold anFn Fn1D.runM anF
  cases cos <;>
    simp only [Exp.evalM, Env.get, anCall_evalM, fixDDIR_evalM, decide_eq_true_eq, Bool.false_eq_true,
      ite_true, ite_false]

/-- The rounded program. -/
def anCRFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D := ⟨name,
  anCall ws (if cos then 64#32 else 0#32) (v# 0) (zivDDIR wAnE)⟩

theorem anCRFn_runM (ws : List (BitVec 64)) (cos : Bool) (name : String) (m : Mode) (x : Binary64) :
    (anCRFn ws cos name).runM m x = anCR ws cos m x := by
  unfold anCRFn Fn1D.runM anCR
  simp only [Exp.evalM, Env.get, anCall_evalM, zivDDIR_evalM]

end Mathri.Sin
