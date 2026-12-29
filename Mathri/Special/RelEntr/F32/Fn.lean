/-
`rel_entrf` (`k = false`) and `kl_divf` (`k = true`) as MathriIR, in binary64 with one last rounding, for
finite `x, y > 0`. With `d = x - y`, which is within `2^-53`:

    16·|d| ≤ x    w = d/x,  P = (d·w)·q8(w)      kl_div = P,          rel_entr = P + d
    otherwise     P = x·l(x/y)                   kl_div = P - d,      rel_entr = P

`l` is a binary64 `log` within `2^20` ulp, and `q8` the series of `(-log(1 - w) - w)/w²`.
-/
module

public import Mathri.Special.RelEntr.F32.Shell
public import Mathri.Special.RelEntr.Poly
public import Mathri.F64.Cvt
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.RelEntr.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `16`. -/
def w16 : Nat := 0x4030000000000000

/-- `|d|`. -/
def absF (d : Binary64) : Binary64 := d64 (absW d).toNat

/-- The value before its rounding to binary32, near `x = y`. -/
def nearF (k b : Bool) (X D : Binary64) : Binary64 :=
  let w := D / X
  if k then D * w * q8 b w else ma b (D * w) (q8 b w) D

/-- The same away from it. -/
def farF (k : Bool) (l : Binary64 → Binary64) (X Y D : Binary64) : Binary64 :=
  if k then X * l (X / Y) - D else X * l (X / Y)

/-- The kernel. -/
def ker (k b : Bool) (l : Binary64 → Binary64) (x y : Binary32) : Binary32 :=
  let X := extF x
  let Y := extF y
  let D := X - Y
  if X < d64 w16 * absF D then rndF (farF k l X Y D) else rndF (nearF k b X D)

/-- `ker` on `[y, x]`; `nm` is the C name of `l`. -/
def kerIR (k b : Bool) (nm : String) (l : Fn1D) : Exp [.f32, .f32] .f32 :=
  -- [X, y, x]
  .note (.rem (if k then "x log(x/y) - x + y, in double." else "x log(x/y), in double.")) <|
  .let_ "X" (.ext (v# 1))
  -- [Y, X, y, x]
  (.let_ "Y" (.ext (v# 1))
  -- [d, Y, X, y, x]
  (.let_ "d" (.sub64 (v# 1) (v# 0))
    (.ite (.lt64 (v# 2) (.mul64 (.f64 w16) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))))
      (.note (.rem "\nx and y apart: the logarithm.") <|
      -- [p, d, Y, X, y, x]
      .let_ "p" (.mul64 (v# 2) (.call (ps := [.f64]) nm .hot l.body (.tcons (.div64 (v# 2) (v# 1)) .tnil)))
        (.rnd (if k then .sub64 (v# 0) (v# 1) else v# 0)))
      (.note (.rem (if k then "\nNear x = y: d w q(w), w = d/x, by the series q ~= (-log(1 - w) - w)/w^2."
        else "\nNear x = y: d + d w q(w), w = d/x, by the series q ~= (-log(1 - w) - w)/w^2.")) <|
      -- [w, d, Y, X, y, x]
      .let_ "w" (.div64 (v# 0) (v# 2))
      -- [q, w, d, Y, X, y, x]
      (.let_ "q" (q8IR b)
        (.rnd (if k then .mul64 (.mul64 (v# 2) (v# 1)) (v# 0)
          else maIR b (.mul64 (v# 2) (v# 1)) (v# 0) (v# 2))))))))

/-- The function around a binary64 logarithm `l`, whose C function is `<nm>_log<sfx>`. -/
def reFn (k b : Bool) (nm sfx : String) (l : Fn1D) (name : String) : Fn2 :=
  ⟨name, shellIR nm k (kerIR k b (nm ++ "_log" ++ sfx) l)⟩

private theorem kerIR_eval (k b : Bool) (nm : String) (l : Fn1D) (x y : Binary32) :
    (kerIR k b nm l).eval (.cons y (.cons x .nil)) = ker k b l.run x y := by
  unfold kerIR ker Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, q8IR_eval]
  unfold absF
  refine if_congr Iff.rfl ?_ ?_
  · cases k <;> rfl
  · cases k <;> cases b <;> rfl

theorem reFn_run (k b : Bool) (nm sfx : String) (l : Fn1D) (name : String) (x y : Binary32) :
    (reFn k b nm sfx l name).run x y = shell k (ker k b l.run) x y := by
  unfold Fn2.run reFn Exp.eval
  rw [shellIR_eval]
  exact congrArg (fun g => shell k g x y) (funext₂ fun x y => kerIR_eval k b _ l x y)

end Mathri.Special.RelEntr.F32
