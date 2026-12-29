/-
`cathetusf` as MathriIR. With `X = |x|`, `Y = |y|` in binary64 and `Y < X`:

    P = X·X, Q = Y·Y                 exact
    s = P − Q                        RN(x² − y²), correctly rounded: no cancellation
    r = √s, t = bits(r)              within 1.5·2^-53 of h = √(x² − y²), relatively
    t mod 2^29 ∉ 2^28 + [−2, 2]      → r: no binary32 midpoint between r and h
    otherwise (cold)                 → r below 2^-126; else the midpoint m nearest r, and the sign of
                                       x² − y² − m², exactly: m nudged toward h, or m on a tie

`x² − y² − m² = sl − d` with `sl = x² − y² − s = (P − s) − Q` and `d = m² − s`, both exact.
The same program serves targets with and without FMA.
-/
module

public import Mathri.Hypot.F32.CR.Kernel
public import Mathri.Hypot.F32.Fn
public import Mathri.F64.Cvt
public import Mathri.Special.Cathetus.Spec

@[expose] public section

namespace Mathri.Special.Cathetus.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Hypot.F32 (wSub wNear wAbs)

/-! ## The Lean model -/

/-- The cold path: `t` the word of `r = √s`. -/
def hkSlow (P Q s : Binary64) (t : BitVec 64) : Binary64 :=
  if t.toNat < wSub.toNat then ExecFloat.Binary.ofNatBits t.toNat
  else
    let mb := (t >>> 29 <<< 29) + 0x10000000#64
    let m : Binary64 := ExecFloat.Binary.ofNatBits mb.toNat
    let d := m * m - s
    let sl := (P - s) - Q
    let we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sl - d))
    if (we &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat then m
    else if we.toNat < (0x8000000000000000#64).toNat then
      ExecFloat.Binary.ofNatBits (mb + 1#64).toNat
    else ExecFloat.Binary.ofNatBits (mb - 1#64).toNat

/-- The kernel. -/
def hkF (X Y : Binary64) : Binary64 :=
  let P := X * X
  let Q := Y * Y
  let s := P - Q
  let t := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sqrt s))
  if ((t + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then hkSlow P Q s t
  else ExecFloat.Binary.ofNatBits t.toNat

/-- The kernel on `|x|`, `|y|` in binary64, rounded to binary32. -/
def ker (x y : Binary32) : Binary32 :=
  rndF (hkF (extF (ExecFloat.Binary.abs x)) (extF (ExecFloat.Binary.abs y)))

/-- The special inputs around `ker`. -/
def cathF (x y : Binary32) : Binary32 :=
  if decide (((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat < (0x80000000#32).toNat) then
    ker x y
  else if decide (wAbs x < (0x7f800000#32)) then
    if decide (wAbs x = wAbs y) then ExecFloat.Binary.ofNatBits (0#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if decide (wAbs x = 0x7f800000#32) then
    if decide (wAbs y < (0x7f800000#32)) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The cold path, of the parameters `[P, Q, s, t]`. -/
def hkSlowIR : Exp [.u64, .f64, .f64, .f64] .f64 :=
  -- [t, s, Q, P]
  .note (.rem "r = sqrt(P - Q) is near a midpoint of floats: decide the side exactly.") <|
  .note (.rem "Below 2^-126 no midpoint is near the true root, so r is already right.") <|
  .ite (.ult (v# 0) (.word wSub)) (.ofBits64 (v# 0))
  -- mb: [mb, t, s, Q, P]
  (.note (.rem "mb: bits of the midpoint m nearest r (low 29 bits = 2^28).") <|
   .let_ "mb" (.iadd (.shl (.shr (v# 0) 29) 29) (.word 0x10000000#64))
  -- d: [d, mb, t, s, Q, P]
  (.note (.rem "sign of x^2 - y^2 - m^2 = sl - d, with sl = x^2 - y^2 - s and d = m^2 - s, exact.") <|
   .let_ "d" (.sub64 (.mul64 (.ofBits64 (v# 0)) (.ofBits64 (v# 0))) (v# 2))
  -- sl: [sl, d, mb, t, s, Q, P]
  (.let_ "sl" (.sub64 (.sub64 (v# 5) (v# 3)) (v# 4))
  -- we: [we, sl, d, mb, t, s, Q, P]
  (.let_ "we" (.bits64 (.sub64 (v# 0) (v# 1)))
    (.note (.rem "Tie: m itself; else move m by one double toward the true root.") <|
     .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.ofBits64 (v# 3))
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64))
        (.ofBits64 (.iadd (v# 3) (.word 1#64)))
        (.ofBits64 (.isub (v# 3) (.word 1#64)))))))))

/-- The kernel, of the parameters `[X, Y]`. -/
def hkIR : Exp [.f64, .f64] .f64 :=
  -- [Y, X]; P: [P, Y, X]
  .note (.rem "A double z rounding to float like h = sqrt(X^2 - Y^2). P and Q are exact,") <|
  .note (.rem "so s = RN(P - Q) is correctly rounded and r within 1.5*2^-53*h of h.") <|
  .let_ "P" (.mul64 (v# 1) (v# 1))
  -- Q: [Q, P, Y, X]
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  -- s: [s, Q, P, Y, X]
  (.let_ "s" (.sub64 (v# 1) (v# 0))
  -- t: [t, s, Q, P, Y, X]
  (.let_ "t" (.bits64 (.sqrt64 (v# 0)))
    (.note (.rem "Only if the low 29 bits of r are within 2 of 2^28 can a midpoint of floats") <|
     .note (.rem "lie between r and h.") <|
     .ite (.ult (.and (.iadd (v# 0) (.word wNear)) (.word 0x1fffffff#64)) (.word 5#64))
      (.call (ps := [.f64, .f64, .f64, .u64]) (params := ["P", "Q", "s", "t"])
        "cathetusf_mid" .cold hkSlowIR
        (.tcons (v# 3)
          (.tcons (v# 2)
            (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
      (.ofBits64 (v# 0))))))

/-- The program. -/
def crFn : Fn2 := ⟨"mathri_cathetusf_cr",
  -- [y, x]; wx: [wx, y, x]
  .note (.rem "wx, wy: the bits of |x|, |y|.") <|
  .let_ "wx" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  -- wy: [wy, wx, y, x]
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.note (.rem "|y| < |x| < inf (one test): the kernel.") <|
     .ite (.ult (.or (.isub (.isub (v# 1) (v# 0)) (.word 1#32))
        (.iadd (v# 1) (.word 0x800000#32))) (.word 0x80000000#32))
      (.let_ "h" (.rnd (.call (ps := [.f64, .f64]) (params := ["X", "Y"]) "cathetusf_ker" .hot hkIR
          (.tcons (.ext (.abs (v# 3))) (.tcons (.ext (.abs (v# 2))) .tnil))))
        (.flag .underflow (v# 0) (v# 0)))
      (.note (.rem "Else |x| = |y| < inf gives +0, x = inf with finite y gives inf, else NaN.") <|
       .ite (.ult (v# 1) (.word 0x7f800000#32))
        (.ite (.eq (v# 1) (v# 0)) (.ofBits (.word 0#32)) (.ofBits (.word 0x7fc00000#32)))
        (.ite (.eq (v# 1) (.word 0x7f800000#32))
          (.ite (.ult (v# 0) (.word 0x7f800000#32))
            (.ofBits (.word 0x7f800000#32))
            (.ofBits (.word 0x7fc00000#32)))
          (.ofBits (.word 0x7fc00000#32))))))⟩

theorem hkSlowIR_eval (P Q s : Binary64) (t : BitVec 64) :
    hkSlowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons s (.cons Q (.cons P .nil)))) =
      hkSlow P Q s t := by
  simp only [hkSlowIR, hkSlow, Exp.evalP, Env.get, decide_eq_true_eq]

theorem hkIR_eval (X Y : Binary64) :
    hkIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X .nil)) = hkF X Y := by
  simp only [hkIR, hkF, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split
  · exact hkSlowIR_eval _ _ _ _
  · rfl

theorem crFn_run : crFn.run = cathF := by
  funext x y
  unfold cathF ker
  rw [← hkIR_eval]
  rfl

end Mathri.Special.Cathetus.F32
