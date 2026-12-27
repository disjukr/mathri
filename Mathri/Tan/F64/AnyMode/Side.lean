/-
One row of the kernel of `Mathri.Sin.F64.AnyMode.Kernel` as a program of its own, for the functions
that need two: `anRow ws m i rh v c` is `Mathri.Sin.anKer` at the row `i` once the polynomials `v`
and `c` of the reduced argument are computed (`anKer_eq_anRow`), with FMA (`f`) or without.
-/
module

public import Mathri.Sin.F64.AnyMode.Fn

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- `(h, l)` at the table's row `i mod 256`, from `rh` and the polynomials `v`, `c`. -/
def anRow (ws : List (BitVec 64)) (m : Mode) (f : Bool) (i : BitVec 32) (rh v c : Binary64) :
    Binary64 × Binary64 :=
  anSide m f (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh v c

theorem anKer_eq_anRow (ws : List (BitVec 64)) (m : Mode) (f : Bool) (i : BitVec 32) (rh rl : Binary64) :
    anKer ws m f i rh rl = anRow ws m f i rh (anPoly m f (ExecFloat.Binary.add rh rl m) rl).1
      (anPoly m f (ExecFloat.Binary.add rh rl m) rl).2 := rfl

/-- `anRow`, on `[c, v, rh, i]`. -/
def anRowIR (ws : List (BitVec 64)) (f : Bool) : Exp [.f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "The table row i mod 256 holds sin and cos of i*pi/128 as sh + sl and ch + cl; \
      h + l is \
      sin(i*pi/128 + r), v ~ sin r - r + rl and c ~ cos r - 1.\nh = sh + ch*rh, he its rounding \
      error (rounded once more), pe that of ch*rh (exact).") <|
    .let_ "j" (.shl (v# 3) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.let_ "p" (.mul64 (v# 1) (v# 7))
  (.let_ "pe" (peIR f (v# 2) (v# 8) (v# 0))
  (.let_ "h" (.add64 (v# 5) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 6) (v# 0)) (v# 2))
    (.tcons (v# 1) (.tcons (maIR f (v# 5) (v# 10) (maIR f (v# 7) (v# 9)
      (.add64 (.add64 (v# 0) (v# 6))
      (maIR f (v# 4) (v# 11) (v# 2))))) .tnil))))))))))

theorem anRowIR_evalM (ws : List (BitVec 64)) (f : Bool) (m : Mode) (pool : Nat → Binary32)
    (i : BitVec 32) (rh v c : Binary64) : (anRowIR ws f).evalM m pool (.cons c (.cons v (.cons rh (.cons i .nil)))) =
      ((anRow ws m f i rh v c).1, (anRow ws m f i rh v c).2, ()) := by
  simp only [anRowIR, Exp.evalM, Env.get, anRow, anSide, maIR_evalM, peIR_evalM]

/-- `(k, rh, v, c)`, on `[x]`: the reduction `x = k·π/128 + rh + rl` and the polynomials. -/
noncomputable def anRed (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 × Binary64 :=
  let s := anS m x
  let rr := anRR m (near36K m s) x
  let p := anPoly m true (ExecFloat.Binary.add rr.1 rr.2 m) rr.2
  ((near36B s >>> 16).setWidth 32, rr.1, p.1, p.2)

theorem anHL_eq_anRow (ws : List (BitVec 64)) (m : Mode) (x : Binary64) (off : BitVec 32) :
    anHL ws m x off =
      anRow ws m true ((anRed m x).1 + off) (anRed m x).2.1 (anRed m x).2.2.1 (anRed m x).2.2.2 := rfl

/-- `anRed`, on `[x]`. -/
def anRedIR : Exp [.f64] (.tup [.u32, .f64, .f64, .f64]) :=
  .note (.rem "Reduction, in any rounding mode: x = k*pi/128 + rh + rl. s = x*128/pi + 1.5*2^36 \
      keeps 16 bits below the integer part; k rounds it to nearest on its word b.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wMK) (.f64 wSh36))
  (.let_ "b" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
  (.let_ "kf" (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36))
  (.note (.rem "pi/128 = P1 + P2 + P3: r1 = x - k*P1 (exact), k*P2 = w + we (exact).") <|
    .let_ "r1" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
  (.let_ "w" (.mul64 (v# 1) (.f64 wP2))
  (.let_ "we" (.fma64 (v# 2) (.f64 wP2) (.neg64 (v# 0)))
  (.let_ "rh" (.sub64 (v# 2) (v# 1))
  (.let_ "rl" (.sub64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (.fma64 (v# 4) (.f64 wP3) (v# 1)))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (.note (.rem "\nPolynomials: v ~ sin r - r + rl and c ~ cos r - 1.") <|
    .let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "r3" (.mul64 (v# 1) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (.fma64 (v# 1) (.fma64 (v# 2) (.fma64 (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 4))
  (.let_ "c" (.mul64 (v# 3) (.fma64 (v# 1) (.f64 wqC6) (.fma64 (v# 3) (.f64 wqC4) (.f64 wNH))))
    (.tcons (.trunc (.shr (v# 12) 16)) (.tcons (v# 7) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    )))))))))))))

theorem anRedIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anRedIR.evalM m pool (.cons x .nil) =
      ((anRed m x).1, (anRed m x).2.1, (anRed m x).2.2.1, (anRed m x).2.2.2, ()) := by
  simp only [anRedIR, Exp.evalM, Env.get, anRed, anPoly, maM, anRR, anS, near36K, near36B, ite_true]

/-! ## The calls -/

/-- `anRed` of `x` by a call, then `body` on `[c, v, rh, k, …]`. -/
def anRedCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .u32 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.u32, .f64, .f64, .f64]) (names := ["k", "rh", "v", "c"])
    (.call (ps := [.f64]) (params := ["x"]) "tan64_any_red" .hot anRedIR (.tcons x .tnil)) body

theorem anRedCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .u32 :: Γ) t) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) : (anRedCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (anRed m (x.evalM m pool ρ)).2.2.2
        (.cons (anRed m (x.evalM m pool ρ)).2.2.1 (.cons (anRed m (x.evalM m pool ρ)).2.1
          (.cons (anRed m (x.evalM m pool ρ)).1 ρ)))) :=
  congrArg (fun p : BitVec 32 × Binary64 × Binary64 × Binary64 × Unit =>
      body.evalM m pool (.cons p.2.2.2.1 (.cons p.2.2.1 (.cons p.2.1 (.cons p.1 ρ)))))
    (anRedIR_evalM m pool (x.evalM m pool ρ))

/-- `anRow` by a call, then `body` on `[l, h, …]`. -/
def anRowCall {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (f : Bool) (i : Exp Γ .u32) (rh v c : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "rh", "v", "c"]) (if f then "trig64_any_row" else "trig64_any_nf_row")
      .hot (anRowIR ws f) (.tcons i (.tcons rh (.tcons v (.tcons c .tnil))))) body

theorem anRowCall_evalM {Γ : List Ty} {t : Ty} (ws : List (BitVec 64)) (f : Bool) (i : Exp Γ .u32)
    (rh v c : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) (m : Mode) (pool : Nat → Binary32)
    (ρ : Env Γ) : (anRowCall ws f i rh v c body).evalM m pool ρ =
      body.evalM m pool (.cons (anRow ws m f (i.evalM m pool ρ) (rh.evalM m pool ρ)
          (v.evalM m pool ρ) (c.evalM m pool ρ)).2
        (.cons (anRow ws m f (i.evalM m pool ρ) (rh.evalM m pool ρ) (v.evalM m pool ρ)
          (c.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anRowIR_evalM ws f m pool (i.evalM m pool ρ) (rh.evalM m pool ρ) (v.evalM m pool ρ)
      (c.evalM m pool ρ))

end Mathri.Tan
