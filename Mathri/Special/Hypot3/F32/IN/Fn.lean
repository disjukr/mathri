/-
`hypot3f_in` as MathriIR. For finite `x`, `y`, `z`, `c = hypot3f_cr(x, y, z)` is the binary32 nearest
to `h = √(x² + y² + z²)`. For `0 < c < ∞` the side of `h` is found as `hypot3f_cr` finds that of a
midpoint: `hypot3f_side` on `c` in binary64 returns `c`, or `c` moved by one double toward `h`, and the
ends are `c` and its neighbour on that side. `c = 0` is exact; `c = +∞` gives `[max, +∞]`. On the other
inputs both ends are `hypot3f_cr(x, y, z)`.
-/
module

public import Mathri.IR.ThreeIn
public import Mathri.Special.Hypot3.F32.Fn
public import Mathri.Special.F32.NearIn
public import Mathri.Hypot.F32.Err

@[expose] public section

namespace Mathri.Special.Hypot3.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Hypot.F32 (wAbs sqF X64)
open Mathri.Special.NearIn (down up word32)

/-! ## The Lean model -/

/-- The largest finite binary32. -/
def max32 : Binary32 := ExecFloat.Binary.ofNatBits (0x7f7fffff#32).toNat

/-- The ends of a finite `c > 0`, from the squares `P`, `Q`, `R`. -/
def endsF (c : Binary32) (P Q R : Binary64) : Binary32 × Binary32 :=
  let C := X64 c
  let hi := maxW P Q
  let lo := minW P Q
  let tm := minW hi R
  let d := side (word C) (maxW hi R) (maxW lo tm) (minW lo tm)
  (if decide (d < C) then down c else c, if decide (C < d) then up c else c)

/-- The ends from `c = hypot3f_cr(x, y, z)` on finite inputs. -/
def finF (c : Binary32) (P Q R : Binary64) : Binary32 × Binary32 :=
  if decide (word32 c = 0#32) then (c, c)
  else if decide (word32 c = 0x7f800000#32) then (max32, c)
  else endsF c P Q R

/-- The interval function. -/
def inF (x y z : Binary32) : Binary32 × Binary32 :=
  if decide ((((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) ||| (wAbs z + 0x800000#32)).toNat <
      (0x80000000#32).toNat) then
    finF (ker x y z) (sqF x) (sqF y) (sqF z)
  else (hypF x y z, hypF x y z)

/-! ## The program -/

/-- The ends from `c`, of the variables `[c, wz, wy, wx, z, y, x]`. -/
def tailIR : Exp [.f32, .u32, .u32, .u32, .f32, .f32, .f32] (.tup [.f32, .f32]) :=
        (.note (.rem "c = 0 is exact; c = +inf: h is above the largest float.") <|
         .ite (.eq (.bits (v# 0)) (.word 0#32)) (.tcons (v# 0) (.tcons (v# 0) .tnil))
          (.ite (.eq (.bits (v# 0)) (.word 0x7f800000#32))
            (.tcons (.ofBits (.word 0x7f7fffff#32)) (.tcons (v# 0) .tnil))
      -- [P, c, wz, wy, wx, z, y, x]
      (.let_ "P" (.mul64 (.ext (.abs (v# 6))) (.ext (.abs (v# 6))))
      -- [Q, P, c, ...]
      (.let_ "Q" (.mul64 (.ext (.abs (v# 6))) (.ext (.abs (v# 6))))
      -- [R, Q, P, c, ...]
      (.let_ "R" (.mul64 (.ext (.abs (v# 6))) (.ext (.abs (v# 6))))
      (.note (.rem "big >= mid >= sm: the squares in order.") <|
      -- [hi, R, Q, P, c, ...]
       .let_ "hi" (maxIR (v# 2) (v# 1))
      -- [lo, hi, R, Q, P, c, ...]
      (.let_ "lo" (minIR (v# 3) (v# 2))
      -- [tm, lo, hi, R, Q, P, c, ...]
      (.let_ "tm" (minIR (v# 1) (v# 2))
      -- [C, tm, lo, hi, R, Q, P, c, ...]
      (.let_ "C" (.ext (.abs (v# 6)))
      -- [d, C, tm, lo, hi, R, Q, P, c, ...]
      (.let_ "d" (.call (ps := [.u64, .f64, .f64, .f64]) (params := ["mb", "big", "mid", "sm"])
          "hypot3f_side" .cold sideIR
          (.tcons (.bits64 (v# 0))
            (.tcons (maxIR (v# 3) (v# 4))
              (.tcons (maxIR (v# 2) (v# 1))
                (.tcons (minIR (v# 2) (v# 1)) .tnil)))))
        (.note (.rem "d is c, or c moved by one double toward h: take c's neighbour on that side.") <|
         .tcons
          (.ite (.lt64 (v# 0) (v# 1)) (.ofBits (.isub (.bits (v# 8)) (.word 1#32))) (v# 8))
          (.tcons
          (.ite (.lt64 (v# 1) (v# 0)) (.ofBits (.iadd (.bits (v# 8)) (.word 1#32))) (v# 8))
          .tnil))))))))))))

/-- The program's body around the kernel `k`. -/
def inBody (k : Exp [.f64, .f64, .f64] .f64) : Exp [.f32, .f32, .f32] (.tup [.f32, .f32]) :=
  -- [z, y, x]; wx: [wx, z, y, x]
  .note (.rem "wx, wy, wz: the bits of |x|, |y|, |z|.") <|
  .let_ "wx" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  (.let_ "wy" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  -- [wz, wy, wx, z, y, x]
  (.let_ "wz" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
    (.note (.rem "All finite (one test): c, the float nearest h = sqrt(x^2 + y^2 + z^2), and its side.") <|
     .ite (.ult (.or (.or (.iadd (v# 2) (.word 0x800000#32)) (.iadd (v# 1) (.word 0x800000#32)))
        (.iadd (v# 0) (.word 0x800000#32))) (.word 0x80000000#32))
      -- [c, wz, wy, wx, z, y, x]
      (.let_ "c" (.rnd (.call (ps := [.f64, .f64, .f64]) (params := ["X", "Y", "Z"]) "hypot3f_ker" .hot k
          (.tcons (.ext (.abs (v# 5))) (.tcons (.ext (.abs (v# 4)))
            (.tcons (.ext (.abs (v# 3))) .tnil)))))
        tailIR)
      (.note (.rem "Else both ends are the exact result: +inf or NaN.") <|
       .let_ "r" (.ite (.eq (v# 2) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
          (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
            (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
              (.ofBits (.word 0x7fc00000#32)))))
        (.tcons (v# 0) (.tcons (v# 0) .tnil))))))

/-- The program. -/
def inFn : Fn3I := ⟨"mathri_hypot3f_in", inBody hkIR⟩

/- The kernel is never to see `hkIR` while it evaluates a program: hence the body around any `k`. -/
private theorem tailIR_eval (c : Binary32) (wz wy wx : BitVec 32) (z y x : Binary32) :
    let r := tailIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons c (.cons wz (.cons wy (.cons wx (.cons z (.cons y (.cons x .nil)))))))
    (r.1, r.2.1) = finF c (sqF x) (sqF y) (sqF z) := by
  intro r
  simp only [r, tailIR, Exp.evalP, Env.get, Env.pushT, maxIR_eval, minIR_eval]
  unfold finF word32
  by_cases h0 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) = 0#32
  · rw [ite_eq_left (decide_eq_true h0), ite_eq_left (decide_eq_true h0)]
  rw [ite_eq_right (fun h => h0 (of_decide_eq_true h)), ite_eq_right (fun h => h0 (of_decide_eq_true h))]
  by_cases h1 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) = 0x7f800000#32
  · rw [ite_eq_left (decide_eq_true h1), ite_eq_left (decide_eq_true h1)]
    rfl
  rw [ite_eq_right (fun h => h1 (of_decide_eq_true h)), ite_eq_right (fun h => h1 (of_decide_eq_true h))]
  unfold endsF down up word32 word
  dsimp only
  refine Prod.ext ?_ ?_
  · exact ite_congr (congrArg (fun d : Binary64 => decide (d < X64 c) = true) (sideIR_eval _ _ _ _))
      (fun _ => rfl) (fun _ => rfl)
  · exact ite_congr (congrArg (fun d : Binary64 => decide (X64 c < d) = true) (sideIR_eval _ _ _ _))
      (fun _ => rfl) (fun _ => rfl)

private theorem inBody_eval (k : Exp [.f64, .f64, .f64] .f64) (x y z : Binary32) :
    let r := (inBody k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil)))
    (r.1, r.2.1) =
      if decide ((((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) |||
          (wAbs z + 0x800000#32)).toNat < (0x80000000#32).toNat) then
        finF (rndF (k.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (extF (ExecFloat.Binary.abs z)) (.cons (extF (ExecFloat.Binary.abs y))
            (.cons (extF (ExecFloat.Binary.abs x)) .nil))))) (sqF x) (sqF y) (sqF z)
      else (hypF x y z, hypF x y z) := by
  intro r
  by_cases h : (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) |||
      (wAbs z + 0x800000#32)).toNat < (0x80000000#32).toNat
  · rw [ite_eq_left (decide_eq_true h)]
    simp only [wAbs] at h
    simp only [r, inBody, Exp.evalP, Env.get, Env.pushT]
    rw [ite_eq_left (decide_eq_true h)]
    exact tailIR_eval _ _ _ _ _ _ _
  · have e : hypF x y z = if decide (wAbs x = 0x7f800000#32) then
          ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
        else if decide (wAbs y = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
        else if decide (wAbs z = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
        else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
      unfold hypF
      rw [ite_eq_right (fun c => h (of_decide_eq_true c))]
    rw [ite_eq_right (fun c => h (of_decide_eq_true c)), e]
    simp only [wAbs] at h
    simp only [r, inBody, wAbs, Exp.evalP, Env.get, Env.pushT]
    rw [ite_eq_right (fun c => h (of_decide_eq_true c))]
    rfl

private theorem runIn_eq (x y z : Binary32) :
    inFn.run x y z =
      (let r := (inBody hkIR).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons z (.cons y (.cons x .nil)))
      (r.1, r.2.1)) := rfl

theorem inFn_run : inFn.run = inF := by
  funext x y z
  rw [runIn_eq, inBody_eval, hkIR_eval]
  rfl

end Mathri.Special.Hypot3.F32
