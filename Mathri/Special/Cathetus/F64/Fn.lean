/-
`cathetus` in binary64 as MathriIR, with FMA (`nf = false`) and without. With `a = |x|`, `b = |y|`,
`b < a`, and `a` in `[2^-300, 2^300)`:

    s = a − b, sl = (a − s) − b        s + sl = a − b exactly
    t = a + b, tl = b − (t − a)        t + tl = a + b exactly
    w = fma(s, t, fma(s, tl, sl·t))    within 2^-101 of (a − b)(a + b) = a² − b², relatively
    (without FMA: p = s·t and Dekker's error of it, then w = p + (error + (s·tl + sl·t)))
    √w                                  within one ulp of √(a² − b²)

No cancellation is left: `s` is exact when `b` is near `a`. Outside the range (cold), `b` more than 60
binades below `a` is replaced by 0, both are scaled by `2^±700`, and the root is scaled back.
-/
module

public import Mathri.Hypot.F64.Fn
public import Mathri.F64.TwoProd
public import Mathri.Special.Cathetus.Spec

@[expose] public section

namespace Mathri.Special.Cathetus.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Hypot.F64 (wAbs)

/-! ## The Lean model -/

/-- The radicand: `a² − b²`, nearly exactly. -/
def coreW (nf : Bool) (a b : Binary64) : Binary64 :=
  let s := a - b
  let sl := (a - s) - b
  let t := a + b
  let tl := b - (t - a)
  if nf then
    let p := s * t
    p + (dkP s t p + (s * tl + sl * t))
  else ExecFloat.Binary.fma s t (ExecFloat.Binary.fma s tl (sl * t))

/-- The root. -/
def coreF (nf : Bool) (a b : Binary64) : Binary64 := ExecFloat.Binary.sqrt (coreW nf a b)

/-- The word of the scale `2^700`, `1` or `2^-700`, by the word of `a`. -/
def kW (wx : BitVec 64) : BitVec 64 :=
  if decide (wx.toNat < (0x2d30000000000000#64).toNat) then 0x6bb0000000000000#64
  else if decide (wx.toNat < (0x52b0000000000000#64).toNat) then 0x3ff0000000000000#64
  else 0x1430000000000000#64

/-- The word of its inverse. -/
def kiW (wx : BitVec 64) : BitVec 64 :=
  if decide (wx.toNat < (0x2d30000000000000#64).toNat) then 0x1430000000000000#64
  else if decide (wx.toNat < (0x52b0000000000000#64).toNat) then 0x3ff0000000000000#64
  else 0x6bb0000000000000#64

/-- `b`, or `+0` when more than 60 binades below `a`. -/
def bW (wx wy : BitVec 64) : BitVec 64 :=
  if decide ((wy + 0x3c0000000000000#64).toNat < wx.toNat) then 0#64 else wy

/-- Any `0 ≤ b < a` with `a` finite: scaled into the range of the core. -/
def scaledF (nf : Bool) (wx wy : BitVec 64) : Binary64 :=
  let K : Binary64 := ExecFloat.Binary.ofNatBits (kW wx).toNat
  coreF nf (ExecFloat.Binary.ofNatBits wx.toNat * K)
    (ExecFloat.Binary.ofNatBits (bW wx wy).toNat * K) * ExecFloat.Binary.ofNatBits (kiW wx).toNat

/-- The cold path: outside the range, and the special inputs. -/
def edgeF (nf : Bool) (wx wy : BitVec 64) : Binary64 :=
  if decide (wy.toNat < wx.toNat) then
    if decide (wx.toNat < (0x7ff0000000000000#64).toNat) then scaledF nf wx wy
    else if decide (wx = 0x7ff0000000000000#64) then
      ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if decide (wx = wy) then
    if decide (wx.toNat < (0x7ff0000000000000#64).toNat) then ExecFloat.Binary.ofNatBits (0#64).toNat
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `cathetus`. -/
def cathF (nf : Bool) (x y : Binary64) : Binary64 :=
  if decide ((0x7fffffffffffffff#64).toNat <
      (((wAbs y - wAbs x) &&& (0x2d2fffffffffffff#64 - wAbs x)) &&&
        (wAbs x - 0x52b0000000000000#64)).toNat) then
    coreF nf (ExecFloat.Binary.ofNatBits (wAbs x).toNat) (ExecFloat.Binary.ofNatBits (wAbs y).toNat)
  else edgeF nf (wAbs x) (wAbs y)

/-! ## The program -/

/-- The radicand's root, of the parameters `[a, b]`. -/
def coreIR (nf : Bool) : Exp [.f64, .f64] .f64 :=
  -- [b, a]
  .note (.rem "sqrt(a^2 - b^2) = sqrt((a - b)(a + b)) for 0 <= b < a, within one ulp.") <|
  .note (.rem "s + sl = a - b and t + tl = a + b exactly.") <|
  .let_ "s" (.sub64 (v# 1) (v# 0))
  -- [s, b, a]
  (.let_ "sl" (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- [sl, s, b, a]
  (.let_ "t" (.add64 (v# 3) (v# 2))
  -- [t, sl, s, b, a]
  (.let_ "tl" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
  -- [tl, t, sl, s, b, a]
    (match nf with
     | false =>
       .note (.rem "w = s*t + (s*tl + sl*t), within 2^-101 of (a - b)(a + b).") <|
       .sqrt64 (.fma64 (v# 3) (v# 1) (.fma64 (v# 3) (v# 0) (.mul64 (v# 2) (v# 1))))
     | true =>
       .let_ "p" (.mul64 (v# 3) (v# 1))
       -- [p, tl, t, sl, s, b, a]
       (.note (.rem "w = p + (e + (s*tl + sl*t)), e the error of p (Dekker).") <|
        .sqrt64 (.add64 (v# 0) (.add64 (dkPCall (v# 4) (v# 2) (v# 0))
          (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))))))))

/-- The scaled path, of the parameters `[wx, wy]`. -/
def scaledIR (nf : Bool) : Exp [.u64, .u64] .f64 :=
  -- [wy, wx]
  .note (.rem "b more than 60 binades below a does not count: replace it with 0.") <|
  .let_ "wb" (.ite (.ult (.iadd (v# 0) (.word 0x3c0000000000000#64)) (v# 1)) (.word 0#64) (v# 0))
  -- [wb, wy, wx]
  (.note (.rem "k scales a into [2^-400, 2^400]; ki = 1/k.") <|
   .let_ "k" (.ite (.ult (v# 2) (.word 0x2d30000000000000#64)) (.word 0x6bb0000000000000#64)
      (.ite (.ult (v# 2) (.word 0x52b0000000000000#64)) (.word 0x3ff0000000000000#64)
        (.word 0x1430000000000000#64)))
  -- [k, wb, wy, wx]
  (.let_ "ki" (.ite (.ult (v# 3) (.word 0x2d30000000000000#64)) (.word 0x1430000000000000#64)
      (.ite (.ult (v# 3) (.word 0x52b0000000000000#64)) (.word 0x3ff0000000000000#64)
        (.word 0x6bb0000000000000#64)))
  -- [ki, k, wb, wy, wx]
    (.mul64 (.call (ps := [.f64, .f64]) (params := ["a", "b"]) (if nf then "cathetus_core_nofma" else "cathetus_core") .hot (coreIR nf)
        (.tcons (.mul64 (.ofBits64 (v# 4)) (.ofBits64 (v# 1)))
          (.tcons (.mul64 (.ofBits64 (v# 2)) (.ofBits64 (v# 1))) .tnil)))
      (.ofBits64 (v# 0)))))

/-- The cold path, of the parameters `[wx, wy]`. -/
def edgeIR (nf : Bool) : Exp [.u64, .u64] .f64 :=
  -- [wy, wx]
  .note (.rem "|y| < |x| < inf outside [2^-300, 2^300): scaled. x = inf with |y| < inf: inf.") <|
  .note (.rem "|x| = |y| < inf: +0. Otherwise (|y| > |x|, a NaN, y = inf): NaN.") <|
  .ite (.ult (v# 0) (v# 1))
    (.ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
      (.call (ps := [.u64, .u64]) (params := ["wx", "wy"]) (if nf then "cathetus_scaled_nofma" else "cathetus_scaled") .cold (scaledIR nf)
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))
      (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff8000000000000#64))))
    (.ite (.eq (v# 1) (v# 0))
      (.ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0#64))
        (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- The program. -/
def cathIR (nf : Bool) : Exp [.f64, .f64] .f64 :=
  -- [y, x]; wx: [wx, y, x]
  .note (.rem "wx, wy: the bits of |x|, |y|.") <|
  .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  -- wy: [wy, wx, y, x]
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
    (.note (.rem "One test for |y| < |x| and |x| in [2^-300, 2^300): the sign bits of three differences.") <|
     .ite (.ult (.word 0x7fffffffffffffff#64)
        (.and (.and (.isub (v# 0) (v# 1)) (.isub (.word 0x2d2fffffffffffff#64) (v# 1)))
          (.isub (v# 1) (.word 0x52b0000000000000#64))))
      (.call (ps := [.f64, .f64]) (params := ["a", "b"]) (if nf then "cathetus_core_nofma" else "cathetus_core") .hot (coreIR nf)
        (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (v# 0)) .tnil)))
      (.call (ps := [.u64, .u64]) (params := ["wx", "wy"]) (if nf then "cathetus_edge_nofma" else "cathetus_edge") .cold (edgeIR nf)
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

private theorem coreIR_eval (nf : Bool) (a b : Binary64) (pool : Nat → Binary32) :
    (coreIR nf).evalP pool (.cons b (.cons a .nil)) = coreF nf a b := by
  cases nf
  all_goals simp only [coreIR, coreF, coreW, Exp.evalP, Env.get, dkPCall_eval, Bool.false_eq_true,
    ↓reduceIte]

private theorem scaledIR_eval (nf : Bool) (wx wy : BitVec 64) :
    (scaledIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons wy (.cons wx .nil)) =
      scaledF nf wx wy := by
  simp only [scaledIR, scaledF, kW, kiW, bW, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact congrArg₂ HMul.hMul (coreIR_eval nf _ _ _) rfl

private theorem edgeIR_eval (nf : Bool) (wx wy : BitVec 64) :
    (edgeIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons wy (.cons wx .nil)) =
      edgeF nf wx wy := by
  simp only [edgeIR, edgeF, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => scaledIR_eval nf _ _) (fun _ => rfl))
    (fun _ => rfl)

theorem cathIR_eval (nf : Bool) (x y : Binary64) :
    (cathIR nf).eval (.cons y (.cons x .nil)) = cathF nf x y := by
  unfold Exp.eval
  simp only [cathIR, cathF, wAbs, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact ite_congr (decide_eq_true_eq).symm (fun _ => coreIR_eval nf _ _ _) (fun _ => edgeIR_eval nf _ _)

/-- The program, under `name`. -/
def cathFn (nf : Bool) (name : String) : Fn2D := ⟨name, cathIR nf⟩

theorem cathFn_run (nf : Bool) (name : String) : (cathFn nf name).run = cathF nf := by
  funext x y; exact cathIR_eval nf x y

end Mathri.Special.Cathetus.F64
