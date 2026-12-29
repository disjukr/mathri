/-
`hypot3` in binary64 as MathriIR, with FMA (`nf = false`) and without. With `a` the largest of `|x|`,
`|y|`, `|z|`, `b` and `c` the others, and `a` in `[2^-300, 2^300)`:

    A = a², B = b², C = c² rounded, dA, dB, dC their errors (FMA; without it, Dekker's)
    r1 = A + B, e1 = B − (r1 − A)          r1 + e1 = A + B exactly
    r = r1 + C, e2 = C − (r − r1)          r + e2 = r1 + C exactly
    w = r + (((e1 + e2) + (dA + dB)) + dC)     within 2^-101 of a² + b² + c², relatively
    √w                                     within one ulp of √(a² + b² + c²)

Outside the range (cold), `b` and `c` more than 60 binades below `a` are replaced by 0, the three are
scaled by `2^±700`, and the root is scaled back.
-/
module

public import Mathri.Special.Cathetus.F64.Fn
public import Mathri.F64.Dekker
public import Mathri.Special.Hypot3.Spec

@[expose] public section

namespace Mathri.Special.Hypot3.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Hypot.F64 (wAbs)
open Mathri.Special.Cathetus.F64 (kW kiW bW)

/-! ## The Lean model -/

/-- The word of a nonnegative double. -/
def word (a : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)

/-- The error of the square `p = RN(a²)`. -/
def sqErr (nf : Bool) (a p : Binary64) : Binary64 :=
  if nf then ((dkH a * dkH a - p) + (dkH a + dkH a) * (a - dkH a)) + (a - dkH a) * (a - dkH a)
  else ExecFloat.Binary.fma a a (-p)

/-- Without FMA, `b` far below `a` is replaced by 0: Dekker's square needs `b` not tiny. -/
def near (nf : Bool) (a b : Binary64) : Binary64 :=
  if nf then ExecFloat.Binary.ofNatBits (bW (word a) (word b)).toNat else b

/-- The radicand: `a² + b² + c²`, nearly exactly. -/
def coreW (nf : Bool) (a b c : Binary64) : Binary64 :=
  let b1 := near nf a b
  let c1 := near nf a c
  let A := a * a
  let B := b1 * b1
  let C := c1 * c1
  let r1 := A + B
  let e1 := B - (r1 - A)
  let r := r1 + C
  let e2 := C - (r - r1)
  r + (((e1 + e2) + (sqErr nf a A + sqErr nf b1 B)) + sqErr nf c1 C)

/-- The root. -/
def coreF (nf : Bool) (a b c : Binary64) : Binary64 := ExecFloat.Binary.sqrt (coreW nf a b c)

/-- The larger and the smaller of two words. -/
def maxB (a b : BitVec 64) : BitVec 64 := if decide (a.toNat < b.toNat) then b else a
def minB (a b : BitVec 64) : BitVec 64 := if decide (a.toNat < b.toNat) then a else b

/-- Finite words `0 ≤ b, c ≤ a`, `a ≠ 0`: scaled into the range of the core. -/
def scaledF (nf : Bool) (wa wb wc : BitVec 64) : Binary64 :=
  let K : Binary64 := ExecFloat.Binary.ofNatBits (kW wa).toNat
  coreF nf (ExecFloat.Binary.ofNatBits wa.toNat * K)
    (ExecFloat.Binary.ofNatBits (bW wa wb).toNat * K)
    (ExecFloat.Binary.ofNatBits (bW wa wc).toNat * K) * ExecFloat.Binary.ofNatBits (kiW wa).toNat

/-- The cold path: outside the range, and the special inputs. `a` is the largest word. -/
def edgeF (nf : Bool) (wa wb wc : BitVec 64) : Binary64 :=
  if decide (wa.toNat < (0x7ff0000000000000#64).toNat) then
    if decide (wa = 0#64) then ExecFloat.Binary.ofNatBits (0#64).toNat
    else scaledF nf wa wb wc
  else if decide (wa = 0x7ff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else if decide (wb = 0x7ff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else if decide (wc = 0x7ff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The function of the words of `|x|`, `|y|`, `|z|`. -/
def hypW (nf : Bool) (wx wy wz : BitVec 64) : Binary64 :=
  let hi := maxB wx wy
  let wb := minB wx wy
  let wa := maxB hi wz
  let wc := minB hi wz
  if decide ((wa - 0x2d30000000000000#64).toNat < (0x2580000000000000#64).toNat) then
    coreF nf (ExecFloat.Binary.ofNatBits wa.toNat) (ExecFloat.Binary.ofNatBits wb.toNat)
      (ExecFloat.Binary.ofNatBits wc.toNat)
  else edgeF nf wa wb wc

/-- `hypot3`. -/
def hypF (nf : Bool) (x y z : Binary64) : Binary64 := hypW nf (wAbs x) (wAbs y) (wAbs z)

/-! ## The program -/

/-- Dekker's `a² − p` of the parameters `[a, p]`, `p = RN(a²)`. -/
def dkIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [p, a]
  .note (.rem "Dekker's error of the square p = RN(a^2): a is split into h (26 bits) and l.") <|
  .let_ "h" (.ofBits64 (.shl (.shr (.iadd (.bits64 (v# 1)) (.word 0x4000000#64)) 27) 27))
  -- [h, p, a]
  (.let_ "l" (.sub64 (v# 2) (v# 0))
  -- [l, h, p, a]
    (.add64 (.add64 (.sub64 (.mul64 (v# 1) (v# 1)) (v# 2))
      (.mul64 (.add64 (v# 1) (v# 1)) (v# 0))) (.mul64 (v# 0) (v# 0))))

/-- `sqErr` as an expression. -/
def sqErrIR {Γ : List Ty} (nf : Bool) (a p : Exp Γ .f64) : Exp Γ .f64 :=
  match nf with
  | true => .unpack (ts := [.f64, .f64]) (names := ["a", "p"]) (.tcons a (.tcons p .tnil)) dkIR
  | false => .fma64 a a (.neg64 p)

/-- `near` as an expression. -/
def nearIR {Γ : List Ty} (nf : Bool) (a b : Exp Γ .f64) : Exp Γ .f64 :=
  match nf with
  | true => .ofBits64 (.ite (.ult (.iadd (.bits64 b) (.word 0x3c0000000000000#64)) (.bits64 a))
      (.word 0#64) (.bits64 b))
  | false => b

/-- The radicand's root, of the parameters `[a, b, c]`. -/
def coreIR (nf : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  -- [c, b, a]
  .note (.rem "sqrt(a^2 + b^2 + c^2) for a >= b, c >= 0, within one ulp.") <|
  .let_ "b1" (nearIR nf (v# 2) (v# 1))
  -- [b1, c, b, a]
  (.let_ "c1" (nearIR nf (v# 3) (v# 1))
  -- [c1, b1, c, b, a]
  (.let_ "A" (.mul64 (v# 4) (v# 4))
  (.let_ "B" (.mul64 (v# 2) (v# 2))
  (.let_ "C" (.mul64 (v# 2) (v# 2))
  -- [C, B, A, c1, b1, c, b, a]
  (.note (.rem "r1 + e1 = A + B and r + e2 = r1 + C exactly.") <|
   .let_ "r1" (.add64 (v# 2) (v# 1))
  -- [r1, C, B, A, c1, b1, c, b, a]
  (.let_ "e1" (.sub64 (v# 2) (.sub64 (v# 0) (v# 3)))
  -- [e1, r1, C, B, A, c1, b1, c, b, a]
  (.let_ "r" (.add64 (v# 1) (v# 2))
  -- [r, e1, r1, C, B, A, c1, b1, c, b, a]
  (.let_ "e2" (.sub64 (v# 3) (.sub64 (v# 0) (v# 2)))
  -- [e2, r, e1, r1, C, B, A, c1, b1, c, b, a]
    (.note (.rem "w = r + (the errors of the sums and of the squares).") <|
     .sqrt64 (.add64 (v# 1)
      (.add64 (.add64 (.add64 (v# 2) (v# 0))
          (.add64 (sqErrIR nf (v# 11) (v# 6)) (sqErrIR nf (v# 8) (v# 5))))
        (sqErrIR nf (v# 7) (v# 4)))))))))))))

/-- The scaled path, of the parameters `[wa, wb, wc]`. -/
def scaledIR (nf : Bool) : Exp [.u64, .u64, .u64] .f64 :=
  -- [wc, wb, wa]
  .note (.rem "b, c more than 60 binades below a do not count: replace them with 0.") <|
  .let_ "wb1" (.ite (.ult (.iadd (v# 1) (.word 0x3c0000000000000#64)) (v# 2)) (.word 0#64) (v# 1))
  (.let_ "wc1" (.ite (.ult (.iadd (v# 1) (.word 0x3c0000000000000#64)) (v# 3)) (.word 0#64) (v# 1))
  -- [wc1, wb1, wc, wb, wa]
  (.note (.rem "k scales a into [2^-400, 2^400]; ki = 1/k.") <|
   .let_ "k" (.ite (.ult (v# 4) (.word 0x2d30000000000000#64)) (.word 0x6bb0000000000000#64)
      (.ite (.ult (v# 4) (.word 0x52b0000000000000#64)) (.word 0x3ff0000000000000#64)
        (.word 0x1430000000000000#64)))
  (.let_ "ki" (.ite (.ult (v# 5) (.word 0x2d30000000000000#64)) (.word 0x1430000000000000#64)
      (.ite (.ult (v# 5) (.word 0x52b0000000000000#64)) (.word 0x3ff0000000000000#64)
        (.word 0x6bb0000000000000#64)))
  -- [ki, k, wc1, wb1, wc, wb, wa]
    (.mul64 (.call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "c"]) (if nf then "hypot3_core_nofma" else "hypot3_core") .hot (coreIR nf)
        (.tcons (.mul64 (.ofBits64 (v# 6)) (.ofBits64 (v# 1)))
          (.tcons (.mul64 (.ofBits64 (v# 3)) (.ofBits64 (v# 1)))
            (.tcons (.mul64 (.ofBits64 (v# 2)) (.ofBits64 (v# 1))) .tnil))))
      (.ofBits64 (v# 0))))))

/-- The cold path, of the parameters `[wa, wb, wc]`. -/
def edgeIR (nf : Bool) : Exp [.u64, .u64, .u64] .f64 :=
  -- [wc, wb, wa]
  .note (.rem "a is the largest of |x|, |y|, |z|. All zero: +0. Outside [2^-300, 2^300): scaled.") <|
  .note (.rem "An infinity gives +inf, even with a NaN; else there is a NaN.") <|
  .ite (.ult (v# 2) (.word 0x7ff0000000000000#64))
    (.ite (.eq (v# 2) (.word 0#64)) (.ofBits64 (.word 0#64))
      (.call (ps := [.u64, .u64, .u64]) (params := ["wa", "wb", "wc"]) (if nf then "hypot3_scaled_nofma" else "hypot3_scaled") .cold (scaledIR nf)
        (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
    (.ite (.eq (v# 2) (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
      (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
          (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- The program after the three words, of `[wz, wy, wx, z, y, x]`. -/
def restIR (nf : Bool) : Exp [.u64, .u64, .u64, .f64, .f64, .f64] .f64 :=
  -- [wz, wy, wx, z, y, x]
  .note (.rem "wa the largest of the three; wb, wc the others.") <|
   .let_ "hi" (.ite (.ult (v# 2) (v# 1)) (v# 1) (v# 2))
  -- [hi, wz, wy, wx, z, y, x]
  (.let_ "wb" (.ite (.ult (v# 3) (v# 2)) (v# 3) (v# 2))
  -- [wb, hi, wz, wy, wx, z, y, x]
  (.let_ "wa" (.ite (.ult (v# 1) (v# 2)) (v# 2) (v# 1))
  -- [wa, wb, hi, wz, wy, wx, z, y, x]
  (.let_ "wc" (.ite (.ult (v# 2) (v# 3)) (v# 2) (v# 3))
  -- [wc, wa, wb, hi, wz, wy, wx, z, y, x]
    (.note (.rem "One test for a in [2^-300, 2^300).") <|
     .ite (.ult (.isub (v# 1) (.word 0x2d30000000000000#64)) (.word 0x2580000000000000#64))
      (.call (ps := [.f64, .f64, .f64]) (params := ["a", "b", "c"]) (if nf then "hypot3_core_nofma" else "hypot3_core") .hot (coreIR nf)
        (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (v# 2)) (.tcons (.ofBits64 (v# 0)) .tnil))))
      (.call (ps := [.u64, .u64, .u64]) (params := ["wa", "wb", "wc"]) (if nf then "hypot3_edge_nofma" else "hypot3_edge") .cold (edgeIR nf)
        (.tcons (v# 1) (.tcons (v# 2) (.tcons (v# 0) .tnil))))))))

/-- The program. -/
def hypIR (nf : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  -- [z, y, x]
  .note (.rem "wx, wy, wz: the bits of |x|, |y|, |z|.") <|
  .let_ "wx" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "wz" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  -- [wz, wy, wx, z, y, x]
    (restIR nf)))

private theorem dkIR_eval {Γ : List Ty} (a p : Binary64) (pool : Nat → Binary32) (ρ : Env Γ) :
    dkIR.evalP pool (.cons p (.cons a ρ)) = sqErr true a p := by
  simp only [dkIR, sqErr, Exp.evalP, Env.get]
  rfl

private theorem sqErrIR_eval {Γ : List Ty} (nf : Bool) (a p : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (sqErrIR nf a p).evalP pool ρ = sqErr nf (a.evalP pool ρ) (p.evalP pool ρ) := by
  cases nf
  · simp only [sqErrIR, sqErr, Exp.evalP, Bool.false_eq_true, ↓reduceIte]
  · simp only [sqErrIR, Exp.evalP]
    exact dkIR_eval _ _ _ _

private theorem nearIR_eval {Γ : List Ty} (nf : Bool) (a b : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (nearIR nf a b).evalP pool ρ = near nf (a.evalP pool ρ) (b.evalP pool ρ) := by
  cases nf
  all_goals simp only [nearIR, near, Exp.evalP, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem coreIR_eval (nf : Bool) (a b c : Binary64) (pool : Nat → Binary32) :
    (coreIR nf).evalP pool (.cons c (.cons b (.cons a .nil))) = coreF nf a b c := by
  simp only [coreIR, coreF, coreW, Exp.evalP, Env.get, nearIR_eval, sqErrIR_eval]

private theorem scaledIR_eval (nf : Bool) (wa wb wc : BitVec 64) :
    (scaledIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons wc (.cons wb (.cons wa .nil))) = scaledF nf wa wb wc := by
  simp only [scaledIR, scaledF, kW, kiW, bW, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact congrArg₂ HMul.hMul (coreIR_eval nf _ _ _ _) rfl

private theorem edgeIR_eval (nf : Bool) (wa wb wc : BitVec 64) :
    (edgeIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons wc (.cons wb (.cons wa .nil))) = edgeF nf wa wb wc := by
  simp only [edgeIR, edgeF, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => scaledIR_eval nf _ _ _))
    (fun _ => rfl)

private theorem restIR_eval (nf : Bool) (wx wy wz : BitVec 64) (x y z : Binary64) :
    (restIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons wz (.cons wy (.cons wx (.cons z (.cons y (.cons x .nil)))))) = hypW nf wx wy wz := by
  simp only [restIR, hypW, maxB, minB, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact ite_congr rfl (fun _ => coreIR_eval nf _ _ _ _)
    (fun _ => edgeIR_eval nf _ _ _)

theorem hypIR_eval (nf : Bool) (x y z : Binary64) :
    (hypIR nf).eval (.cons z (.cons y (.cons x .nil))) = hypF nf x y z := by
  unfold Exp.eval hypF wAbs
  simp only [hypIR, Exp.evalP, Env.get]
  exact restIR_eval nf _ _ _ x y z

/-- The program, under `name`. -/
def hypFn (nf : Bool) (name : String) : Fn3D := ⟨name, hypIR nf⟩

theorem hypFn_run (nf : Bool) (name : String) : (hypFn nf name).run = hypF nf := by
  funext x y z; exact hypIR_eval nf x y z

end Mathri.Special.Hypot3.F64
