/-
`hypot3f` as MathriIR. With `X = |x|`, `Y = |y|`, `Z = |z|` in binary64:

    P = X², Q = Y², R = Z²           exact
    s = (P + Q) + R                  within 2·2^-53 of S = x² + y² + z², relatively
    r = √s, t = bits(r)              within about 2·2^-53 of h = √S, relatively
    t mod 2^29 ∉ 2^28 + [−2, 2]      → r: no binary32 midpoint between r and h
    otherwise (cold)                 → r below 2^-126; else the midpoint m nearest r, and the sign of
                                       S − m², exactly: m nudged toward h, or m on a tie

With `big`, `mid`, `sm` the squares in order, `S − m² = sm − ((m² − big) − mid)`, where `m² − big` is
exact. The same program serves targets with and without FMA.
-/
module

public import Mathri.Hypot.F32.CR.Kernel
public import Mathri.Hypot.F32.Fn
public import Mathri.F64.Cvt
public import Mathri.Special.Hypot3.Spec

@[expose] public section

namespace Mathri.Special.Hypot3.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Hypot.F32 (wSub wNear wAbs)

/-! ## The Lean model -/

/-- The word of a double. -/
def word (a : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)

/-- The larger of two nonnegative doubles. -/
def maxW (a b : Binary64) : Binary64 := if decide ((word a).toNat < (word b).toNat) then b else a

/-- The smaller. -/
def minW (a b : Binary64) : Binary64 := if decide ((word a).toNat < (word b).toNat) then a else b

/-- The midpoint `m` against `h`, from `big ≥ mid ≥ sm`: `e = ((m² − big) − mid) − sm`. -/
def side (mb : BitVec 64) (big mid sm : Binary64) : Binary64 :=
  let m : Binary64 := ExecFloat.Binary.ofNatBits mb.toNat
  let we := word (((m * m - big) - mid) - sm)
  if (we &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat then m
  else if we.toNat < (0x8000000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits (mb - 1#64).toNat
  else ExecFloat.Binary.ofNatBits (mb + 1#64).toNat

/-- The cold path: `t` the word of `r = √s`. -/
def hkSlow (P Q R : Binary64) (t : BitVec 64) : Binary64 :=
  if t.toNat < wSub.toNat then ExecFloat.Binary.ofNatBits t.toNat
  else
    let mb := (t >>> 29 <<< 29) + 0x10000000#64
    let hi := maxW P Q
    let lo := minW P Q
    let tm := minW hi R
    side mb (maxW hi R) (maxW lo tm) (minW lo tm)

/-- The kernel. -/
def hkF (X Y Z : Binary64) : Binary64 :=
  let P := X * X
  let Q := Y * Y
  let R := Z * Z
  let s := (P + Q) + R
  let t := word (ExecFloat.Binary.sqrt s)
  if ((t + wNear) &&& 0x1fffffff#64).toNat < (5#64).toNat then hkSlow P Q R t
  else ExecFloat.Binary.ofNatBits t.toNat

/-- The kernel on the magnitudes in binary64, rounded to binary32. -/
def ker (x y z : Binary32) : Binary32 :=
  rndF (hkF (extF (ExecFloat.Binary.abs x)) (extF (ExecFloat.Binary.abs y))
    (extF (ExecFloat.Binary.abs z)))

/-- The special inputs around `ker`. -/
def hypF (x y z : Binary32) : Binary32 :=
  if decide ((((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) ||| (wAbs z + 0x800000#32)).toNat <
      (0x80000000#32).toNat) then
    ker x y z
  else if decide (wAbs x = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if decide (wAbs y = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if decide (wAbs z = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `maxW` and `minW` as selects. -/
def maxIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.ult (.bits64 a) (.bits64 b)) b a
def minIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.ult (.bits64 a) (.bits64 b)) a b

/-- The midpoint against `h`, of the parameters `[mb, big, mid, sm]`. -/
def sideIR : Exp [.f64, .f64, .f64, .u64] .f64 :=
  -- [sm, mid, big, mb]
  .note (.rem "m^2 - big is exact, and the sign of (m^2 - big - mid) - sm is that of m^2 - S.") <|
  .let_ "e" (.sub64 (.sub64 (.sub64 (.mul64 (.ofBits64 (v# 3)) (.ofBits64 (v# 3))) (v# 2)) (v# 1)) (v# 0))
  -- [e, sm, mid, big, mb]
  (.let_ "we" (.bits64 (v# 0))
  -- [we, e, sm, mid, big, mb]
    (.note (.rem "Tie: m itself; else move m by one double toward the true root.") <|
     .ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.ofBits64 (v# 5))
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64))
        (.ofBits64 (.isub (v# 5) (.word 1#64)))
        (.ofBits64 (.iadd (v# 5) (.word 1#64))))))

/-- The cold path, of the parameters `[P, Q, R, t]`. -/
def hkSlowIR : Exp [.u64, .f64, .f64, .f64] .f64 :=
  -- [t, R, Q, P]
  .note (.rem "r = sqrt(s) is near a midpoint of floats: decide the side exactly.") <|
  .note (.rem "Below 2^-126 no midpoint is near the true root, so r is already right.") <|
  .ite (.ult (v# 0) (.word wSub)) (.ofBits64 (v# 0))
  -- mb: [mb, t, R, Q, P]
  (.note (.rem "mb: bits of the midpoint m nearest r (low 29 bits = 2^28).") <|
   .let_ "mb" (.iadd (.shl (.shr (v# 0) 29) 29) (.word 0x10000000#64))
  -- hi: [hi, mb, t, R, Q, P]
  (.note (.rem "big >= mid >= sm: the squares in order.") <|
   .let_ "hi" (maxIR (v# 4) (v# 3))
  -- lo: [lo, hi, mb, t, R, Q, P]
  (.let_ "lo" (minIR (v# 5) (v# 4))
  -- tm: [tm, lo, hi, mb, t, R, Q, P]
  (.let_ "tm" (minIR (v# 1) (v# 4))
    (.call (ps := [.u64, .f64, .f64, .f64]) (params := ["mb", "big", "mid", "sm"])
      "hypot3f_side" .cold sideIR
      (.tcons (v# 3)
        (.tcons (maxIR (v# 2) (v# 5))
          (.tcons (maxIR (v# 1) (v# 0))
            (.tcons (minIR (v# 1) (v# 0)) .tnil)))))))))

/-- The kernel, of the parameters `[X, Y, Z]`. -/
def hkIR : Exp [.f64, .f64, .f64] .f64 :=
  -- [Z, Y, X]; P: [P, Z, Y, X]
  .note (.rem "A double rounding to float like h = sqrt(X^2 + Y^2 + Z^2). The squares are exact,") <|
  .note (.rem "so r is within about 2*2^-53*h of h.") <|
  .let_ "P" (.mul64 (v# 2) (v# 2))
  -- [Q, P, Z, Y, X]
  (.let_ "Q" (.mul64 (v# 2) (v# 2))
  -- [R, Q, P, Z, Y, X]
  (.let_ "R" (.mul64 (v# 2) (v# 2))
  -- [s, R, Q, P, Z, Y, X]
  (.let_ "s" (.add64 (.add64 (v# 2) (v# 1)) (v# 0))
  -- [t, s, R, Q, P, Z, Y, X]
  (.let_ "t" (.bits64 (.sqrt64 (v# 0)))
    (.note (.rem "Only if the low 29 bits of r are within 2 of 2^28 can a midpoint of floats") <|
     .note (.rem "lie between r and h.") <|
     .ite (.ult (.and (.iadd (v# 0) (.word wNear)) (.word 0x1fffffff#64)) (.word 5#64))
      (.call (ps := [.f64, .f64, .f64, .u64]) (params := ["P", "Q", "R", "t"])
        "hypot3f_mid" .cold hkSlowIR
        (.tcons (v# 4)
          (.tcons (v# 3)
            (.tcons (v# 2) (.tcons (v# 0) .tnil)))))
      (.ofBits64 (v# 0)))))))

/-- The program's body around the kernel `k`. -/
def crBody (k : Exp [.f64, .f64, .f64] .f64) : Exp [.f32, .f32, .f32] .f32 :=
  -- [z, y, x]; wx: [wx, z, y, x]
  .note (.rem "wx, wy, wz: the bits of |x|, |y|, |z|.") <|
  .let_ "wx" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  (.let_ "wy" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  -- [wz, wy, wx, z, y, x]
  (.let_ "wz" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
    (.note (.rem "All finite (one test): the kernel.") <|
     .ite (.ult (.or (.or (.iadd (v# 2) (.word 0x800000#32)) (.iadd (v# 1) (.word 0x800000#32)))
        (.iadd (v# 0) (.word 0x800000#32))) (.word 0x80000000#32))
      (.let_ "h" (.rnd (.call (ps := [.f64, .f64, .f64]) (params := ["X", "Y", "Z"]) "hypot3f_ker" .hot k
          (.tcons (.ext (.abs (v# 5))) (.tcons (.ext (.abs (v# 4)))
            (.tcons (.ext (.abs (v# 3))) .tnil)))))
        (.flag .underflow (v# 0) (v# 0)))
      (.note (.rem "An infinity gives +inf, even with a NaN; else there is a NaN.") <|
       .ite (.eq (v# 2) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
          (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
            (.ofBits (.word 0x7fc00000#32))))))))

/-- The program. -/
def crFn : Fn3 := ⟨"mathri_hypot3f_cr", crBody hkIR⟩

theorem sideIR_eval (mb : BitVec 64) (big mid sm : Binary64) :
    sideIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons sm (.cons mid (.cons big (.cons mb .nil)))) =
      side mb big mid sm := by
  simp only [sideIR, side, word, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem maxIR_eval {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (maxIR a b).evalP pool ρ = maxW (a.evalP pool ρ) (b.evalP pool ρ) := by
  simp only [maxIR, maxW, word, Exp.evalP]
  rfl

theorem minIR_eval {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (minIR a b).evalP pool ρ = minW (a.evalP pool ρ) (b.evalP pool ρ) := by
  simp only [minIR, minW, word, Exp.evalP]
  rfl

theorem hkSlowIR_eval (P Q R : Binary64) (t : BitVec 64) :
    hkSlowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons R (.cons Q (.cons P .nil)))) =
      hkSlow P Q R t := by
  simp only [hkSlowIR, hkSlow, maxIR_eval, minIR_eval, Exp.evalP, Env.get, Env.pushT,
    decide_eq_true_eq]
  split
  · rfl
  · exact sideIR_eval _ _ _ _

theorem hkIR_eval (X Y Z : Binary64) :
    hkIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Z (.cons Y (.cons X .nil))) = hkF X Y Z := by
  simp only [hkIR, hkF, word, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  exact ite_congr rfl (fun _ => hkSlowIR_eval _ _ _ _) (fun _ => rfl)

/- The kernel is never to see `crFn` or `hkIR` while it evaluates a program: unfolding them on
variables exhausts its memory. Hence the body around any kernel `k`. -/
private theorem crBody_eval (k : Exp [.f64, .f64, .f64] .f64) (x y z : Binary32) :
    (crBody k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y (.cons x .nil))) =
      if decide ((((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)) |||
          (wAbs z + 0x800000#32)).toNat < (0x80000000#32).toNat) then
        rndF (k.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (extF (ExecFloat.Binary.abs z)) (.cons (extF (ExecFloat.Binary.abs y))
            (.cons (extF (ExecFloat.Binary.abs x)) .nil))))
      else if decide (wAbs x = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
      else if decide (wAbs y = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
      else if decide (wAbs z = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  simp only [crBody, wAbs, Exp.evalP, Env.get, Env.pushT]
  exact ite_congr decide_eq_true_eq.symm (fun _ => rfl)
    (fun _ => ite_congr decide_eq_true_eq.symm (fun _ => rfl)
      (fun _ => ite_congr decide_eq_true_eq.symm (fun _ => rfl)
        (fun _ => ite_congr decide_eq_true_eq.symm (fun _ => rfl) (fun _ => rfl))))

private theorem run_eq (f : Fn3) (x y z : Binary32) :
    f.run x y z = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons z (.cons y (.cons x .nil))) := rfl

theorem crFn_run : crFn.run = hypF := by
  funext x y z
  rw [run_eq, show crFn.body = crBody hkIR from rfl, crBody_eval, hkIR_eval]
  unfold hypF ker
  rfl

end Mathri.Special.Hypot3.F32
