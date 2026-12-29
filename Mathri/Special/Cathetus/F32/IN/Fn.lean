/-
`cathetusf_in` as MathriIR. For `|y| < |x| < ∞`, `c = cathetusf_cr(x, y)` is the binary32 nearest to
`h = √(x² − y²)`, and the side of `h` is that of `x² − y²` against `c²`: with `s = RN(x² − y²)` and
`sl = x² − y² − s`, both as in `cathetusf_mid`, and `m = c²` (a binary64), that of `d = (s − m) + sl`,
whose first difference is exact. The ends are `c` and its neighbour on that side, two selects. On the other
inputs both ends
are `cathetusf_cr(x, y)`, which is exact there.
-/
module

public import Mathri.Special.Cathetus.F32.Fn
public import Mathri.Special.F32.NearIn
public import Mathri.Hypot.F32.Err

@[expose] public section

namespace Mathri.Special.Cathetus.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Hypot.F32 (wAbs sqF)
open Mathri.Special.NearIn (down up)

/-! ## The Lean model -/

/-- The ends from `c` and `d`, of the sign of `h − c`. -/
def endsF (c : Binary32) (d : Binary64) : Binary32 × Binary32 :=
  (if decide (d < ExecFloat.Binary.ofNatBits 0) then down c else c,
   if decide ((ExecFloat.Binary.ofNatBits 0 : Binary64) < d) then up c else c)

/-- The interval function. -/
def inF (x y : Binary32) : Binary32 × Binary32 :=
  if decide (((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat < (0x80000000#32).toNat) then
    let c := ker x y
    let P := sqF x
    let Q := sqF y
    let s := P - Q
    endsF c ((s - sqF c) + ((P - s) - Q))
  else (cathF x y, cathF x y)

/-! ## The program -/

/-- The program. -/
def inBody (k : Exp [.f64, .f64] .f64) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  -- [y, x]; wx: [wx, y, x]
  .note (.rem "wx, wy: the bits of |x|, |y|.") <|
  .let_ "wx" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  -- wy: [wy, wx, y, x]
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.note (.rem "|y| < |x| < inf (one test): c, the float nearest h = sqrt(x^2 - y^2), and its side.") <|
     .ite (.ult (.or (.isub (.isub (v# 1) (v# 0)) (.word 1#32))
        (.iadd (v# 1) (.word 0x800000#32))) (.word 0x80000000#32))
      -- [c, wy, wx, y, x]
      (.let_ "c" (.rnd (.call (ps := [.f64, .f64]) (params := ["X", "Y"]) "cathetusf_ker" .hot k
          (.tcons (.ext (.abs (v# 3))) (.tcons (.ext (.abs (v# 2))) .tnil))))
      -- [P, c, wy, wx, y, x]
      (.let_ "P" (.mul64 (.ext (.abs (v# 4))) (.ext (.abs (v# 4))))
      -- [Q, P, c, wy, wx, y, x]
      (.let_ "Q" (.mul64 (.ext (.abs (v# 4))) (.ext (.abs (v# 4))))
      -- [s, Q, P, c, wy, wx, y, x]
      (.let_ "s" (.sub64 (v# 1) (v# 0))
      -- [sl, s, Q, P, c, wy, wx, y, x]
      (.note (.rem "sl = x^2 - y^2 - s, and m = c^2: both exact.") <|
       .let_ "sl" (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1))
      -- [C, sl, s, Q, P, c, ...]
      (.let_ "C" (.ext (.abs (v# 4)))
      -- [m, C, sl, s, Q, P, c, ...]
      (.let_ "m" (.mul64 (v# 0) (v# 0))
      -- [d, m, C, sl, s, Q, P, c, ...]
        (.note (.rem "d = (s - m) + sl has the sign of x^2 - y^2 - c^2: s - m is exact.") <|
         .let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
        (.note (.rem "h < c if d < 0, h > c if d > 0.") <|
         .tcons
          (.ite (.lt64 (v# 0) (.f64 0)) (.ofBits (.isub (.bits (v# 7)) (.word 1#32))) (v# 7))
          (.tcons
          (.ite (.lt64 (.f64 0) (v# 0)) (.ofBits (.iadd (.bits (v# 7)) (.word 1#32))) (v# 7))
          .tnil))))))))))
      (.note (.rem "Else both ends are the exact result: +0, inf or NaN.") <|
       .let_ "r" (.ite (.ult (v# 1) (.word 0x7f800000#32))
          (.ite (.eq (v# 1) (v# 0)) (.ofBits (.word 0#32)) (.ofBits (.word 0x7fc00000#32)))
          (.ite (.eq (v# 1) (.word 0x7f800000#32))
            (.ite (.ult (v# 0) (.word 0x7f800000#32))
              (.ofBits (.word 0x7f800000#32))
              (.ofBits (.word 0x7fc00000#32)))
            (.ofBits (.word 0x7fc00000#32))))
        (.tcons (v# 0) (.tcons (v# 0) .tnil)))))

/-- The program. -/
def inFn : Fn2I := ⟨"mathri_cathetusf_in", inBody hkIR⟩

/- As for `hypot3f`, the evaluation is of the body around any kernel `k`. -/
private theorem inBody_eval (k : Exp [.f64, .f64] .f64) (x y : Binary32) :
    let r := (inBody k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
    (r.1, r.2.1) =
      if decide (((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat <
          (0x80000000#32).toNat) then
        let c := rndF (k.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (extF (ExecFloat.Binary.abs y)) (.cons (extF (ExecFloat.Binary.abs x)) .nil)))
        endsF c (((sqF x - sqF y) - sqF c) + ((sqF x - (sqF x - sqF y)) - sqF y))
      else (cathF x y, cathF x y) := by
  intro r
  by_cases h : ((wAbs x - wAbs y - 1#32) ||| (wAbs x + 0x800000#32)).toNat < (0x80000000#32).toNat
  · rw [ite_eq_left (decide_eq_true h)]
    simp only [wAbs] at h
    simp only [r, inBody, Exp.evalP, Env.get, Env.pushT]
    rw [ite_eq_left (decide_eq_true h)]
    rfl
  · have e : cathF x y = if decide (wAbs x < (0x7f800000#32)) then
          if decide (wAbs x = wAbs y) then ExecFloat.Binary.ofNatBits (0#32).toNat
          else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
        else if decide (wAbs x = 0x7f800000#32) then
          if decide (wAbs y < (0x7f800000#32)) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
          else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
        else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
      unfold cathF
      rw [ite_eq_right (fun c => h (of_decide_eq_true c))]
    rw [ite_eq_right (fun c => h (of_decide_eq_true c)), e]
    simp only [wAbs] at h
    simp only [r, inBody, wAbs, Exp.evalP, Env.get, Env.pushT]
    rw [ite_eq_right (fun c => h (of_decide_eq_true c))]
    rfl

theorem inFn_run : inFn.run = inF := by
  funext x y
  change (let r := (inBody hkIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
    (r.1, r.2.1)) = inF x y
  rw [inBody_eval, hkIR_eval]
  rfl

end Mathri.Special.Cathetus.F32
