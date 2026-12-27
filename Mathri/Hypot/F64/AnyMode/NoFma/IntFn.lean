/-
The integer program of `mathri_hypot_in` in any rounding mode (`intIR`), on every pair of binary64: a
53-step digit-by-digit square root of the sum of the squared significands, which needs no floating-point
operation. `rootF` is the model of its root part (`rootIR_evalP`), `sqrtLoop` of the digit loop.
-/
module

public import Mathri.IR
public import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR FloatLib.Floats

/-! ## The digit loop -/

/-- The bits `2k` and `2k+1` of the 128-bit `hi:lo`. -/
def pairW (hi lo : BitVec 64) (k : ℕ) : BitVec 64 :=
  (if 64 ≤ 2 * k then hi >>> (2 * k - 64) else lo >>> (2 * k)) &&& 3#64

/-- `k` more digits of the square root `q` with the remainder `r`. -/
def sqrtLoop (hi lo : BitVec 64) : ℕ → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64
  | 0, q, r => (q, r)
  | k + 1, q, r =>
    let r4 := (r <<< 2) ||| pairW hi lo k
    let t := (q <<< 2) ||| 1#64
    sqrtLoop hi lo k (if r4.toNat < t.toNat then q <<< 1 else (q <<< 1) ||| 1#64)
      (if r4.toNat < t.toNat then r4 else r4 - t)

/-- `pairW`. -/
def pairIR {Γ : List Ty} (hi lo : Var Γ .u64) (k : ℕ) : Exp Γ .u64 :=
  .and (if 64 ≤ 2 * k then .shr (.var hi) (2 * k - 64) else .shr (.var lo) (2 * k)) (.word 3#64)

/-- `sqrtLoop`, unrolled. -/
def loopIR : (k : ℕ) → {Γ : List Ty} → (hi lo q r : Var Γ .u64) → Exp Γ (.tup [.u64, .u64])
  | 0, _, _, _, q, r => .tcons (.var q) (.tcons (.var r) .tnil)
  | k + 1, _, hi, lo, q, r =>
    .let_ "r4" (.or (.shl (.var r) 2) (pairIR hi lo k))
    (.let_ "t" (.or (.shl (.var q.succ) 2) (.word 1#64))
    (.let_ "lt" (.ult (v# 1) (v# 0))
    (.let_ "q" (.ite (v# 0) (.shl (.var q.succ.succ.succ) 1)
        (.or (.shl (.var q.succ.succ.succ) 1) (.word 1#64)))
    (.let_ "r" (.ite (v# 1) (v# 3) (.isub (v# 3) (v# 2)))
      (loopIR k hi.succ.succ.succ.succ.succ lo.succ.succ.succ.succ.succ (Var.succ Var.zero)
        Var.zero)))))

theorem loopIR_evalP (pool : Nat → Binary32) (k : ℕ) {Γ : List Ty} (hi lo q r : Var Γ .u64)
    (ρ : Env Γ) :
    (loopIR k hi lo q r).evalP pool ρ =
      ((sqrtLoop (ρ.get hi) (ρ.get lo) k (ρ.get q) (ρ.get r)).1,
        (sqrtLoop (ρ.get hi) (ρ.get lo) k (ρ.get q) (ρ.get r)).2, ()) := by
  induction k generalizing Γ with
  | zero => simp only [loopIR, sqrtLoop, Exp.evalP]
  | succ k ih =>
    have hp : (pairIR hi lo k).evalP pool ρ = pairW (ρ.get hi) (ρ.get lo) k := by
      unfold pairIR pairW
      split_ifs <;> rfl
    simp only [loopIR, Exp.evalP, Env.get, hp, ih, sqrtLoop, decide_eq_true_eq]

theorem loopIR_noRnd (k : ℕ) {Γ : List Ty} (hi lo q r : Var Γ .u64) :
    (loopIR k hi lo q r).noRnd = true := by
  induction k generalizing Γ with
  | zero => simp [loopIR, Exp.noRnd]
  | succ k ih =>
    have hp : (pairIR hi lo k).noRnd = true := by
      unfold pairIR
      split_ifs <;> simp [Exp.noRnd]
    simp [loopIR, Exp.noRnd, hp, ih]

/-! ## The root -/

/-- The result of the root part, on the significands `ma`, `mb`, twice the difference `s` of the
exponents and the exponent `ea` of the larger. -/
def rootF (ma mb s ea : BitVec 64) : Binary64 × Binary64 :=
  let bl := mb * mb
  let bh := BitVec.ofNat 64 (mb.toNat * mb.toNat / 2 ^ 64)
  let tl := (bl >>> (s.toNat % 64)) ||| ((bh <<< ((63#64 - s).toNat % 64)) <<< 1)
  let th := bh >>> (s.toNat % 64)
  let lost := bl &&& ((1#64 <<< (s.toNat % 64)) - 1#64)
  let al := ma * ma
  let ah := BitVec.ofNat 64 (ma.toNat * ma.toNat / 2 ^ 64)
  let lo := al + tl
  let hi := ah + th + (if lo.toNat < al.toNat then 1#64 else 0#64)
  let big := (0x3ffffffffff#64).toNat < hi.toNat
  let st := lost ||| (if big then lo &&& 3#64 else 0#64)
  let lo' := if big then (lo >>> 2) ||| (hi <<< 62) else lo
  let hi' := if big then hi >>> 2 else hi
  let e := ea + (if big then 1#64 else 0#64)
  let qr := sqrtLoop hi' lo' 53 0#64 0#64
  let i := if qr.2 ||| st = 0#64 then 0#64 else 1#64
  let c := ((e - 1#64) <<< 52) + qr.1
  let over := (0x7fefffffffffffff#64).toNat < c.toNat
  let w := if over then 0x7fefffffffffffff#64 else c
  let j := if over then 1#64 else i
  (ExecFloat.Binary.ofNatBits w.toNat, ExecFloat.Binary.ofNatBits (w + j).toNat)

/-- `rootF`, on `[ea, s, mb, ma]`. -/
def rootIR : Exp [.u64, .u64, .u64, .u64] (.tup [.f64, .f64]) :=
  .note (.rem "sqrt(ma^2 + mb^2/2^s) in integers, at the scale of the exponent ea: the two ends.") <|
    .let_ "bl" (.imul (v# 2) (v# 2))
  (.let_ "bh" (.umulhi (v# 3) (v# 3))
  (.let_ "tl" (.or (.shrv (v# 1) (v# 3)) (.shl (.shlv (v# 0) (.isub (.word 63#64) (v# 3))) 1))
  (.let_ "th" (.shrv (v# 1) (v# 4))
  (.let_ "lost" (.and (v# 3) (.isub (.shlv (.word 1#64) (v# 5)) (.word 1#64)))
  (.let_ "al" (.imul (v# 8) (v# 8))
  (.let_ "ah" (.umulhi (v# 9) (v# 9))
  (.let_ "lo" (.iadd (v# 1) (v# 4))
  (.let_ "hi" (.iadd (.iadd (v# 1) (v# 4)) (.ite (.ult (v# 0) (v# 2)) (.word 1#64) (.word 0#64)))
    (.note (.rem "\nKeep the sum below 2^106; st: whether anything was dropped.") <|
     .let_ "big" (.ult (.word 0x3ffffffffff#64) (v# 0))
  (.let_ "st" (.or (v# 5) (.ite (v# 0) (.and (v# 2) (.word 3#64)) (.word 0#64)))
  (.let_ "lo2" (.ite (v# 1) (.or (.shr (v# 3) 2) (.shl (v# 2) 62)) (v# 3))
  (.let_ "hi2" (.ite (v# 2) (.shr (v# 3) 2) (v# 3))
  (.let_ "e" (.iadd (v# 13) (.ite (v# 3) (.word 1#64) (.word 0#64)))
  (.note (.rem "\nThe 53-bit square root q of hi2:lo2, digit by digit, with the remainder r.") <|
    .let_ "zero" (.word 0#64)
  (.unpack (ts := [.u64, .u64]) (names := ["q", "r"])
      (loopIR 53 (.succ (.succ .zero)) (.succ (.succ (.succ .zero))) .zero .zero)
    (.note (.rem "\nThe lower end is the word of q at the exponent e; the upper one is the next word, \
          unless the root is exact.") <|
     .let_ "i" (.ite (.eq (.or (v# 0) (v# 6)) (.word 0#64)) (.word 0#64) (.word 1#64))
    (.let_ "c" (.iadd (.shl (.isub (v# 4) (.word 1#64)) 52) (v# 2))
    (.let_ "over" (.ult (.word 0x7fefffffffffffff#64) (v# 0))
    (.let_ "w" (.ite (v# 0) (.word 0x7fefffffffffffff#64) (v# 1))
    (.let_ "j" (.ite (v# 1) (.word 1#64) (v# 3))
      (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (.iadd (v# 1) (v# 0))) .tnil))))))))))))))))))))))

theorem rootIR_noRnd : rootIR.noRnd = true := by
  simp [rootIR, Exp.noRnd, loopIR_noRnd]

theorem rootIR_evalP (pool : Nat → Binary32) (ma mb s ea : BitVec 64) :
    rootIR.evalP pool (.cons ea (.cons s (.cons mb (.cons ma .nil)))) =
      ((rootF ma mb s ea).1, (rootF ma mb s ea).2, ()) := by
  simp only [rootIR, Exp.evalP, Env.get, Env.pushT, loopIR_evalP]
  unfold rootF
  simp only [decide_eq_true_eq]
  rfl

/-- `rootIR` by a call. -/
def rootCall {Γ : List Ty} (ma mb s ea : Exp Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u64, .u64, .u64, .u64]) (params := ["ma", "mb", "s", "ea"]) "hypot_int_root" .cold
    rootIR (.tcons ma (.tcons mb (.tcons s (.tcons ea .tnil))))

private theorem evalP_call {Γ ps : List Ty} {t : Ty} (name : String) (hint : Inline)
    (body : Exp (ps.reverseAux []) t) (args : Exp Γ (.tup ps)) (params : List String)
    (pool : Nat → Binary32) (ρ : Env Γ) :
    (Exp.call name hint body args params).evalP pool ρ =
      body.evalP pool (Env.pushT (args.evalP pool ρ) .nil) := by
  simp only [Exp.evalP]

theorem rootCall_evalP (pool : Nat → Binary32) {Γ : List Ty} (ma mb s ea : Exp Γ .u64) (ρ : Env Γ) :
    (rootCall ma mb s ea).evalP pool ρ =
      ((rootF (ma.evalP pool ρ) (mb.evalP pool ρ) (s.evalP pool ρ) (ea.evalP pool ρ)).1,
        (rootF (ma.evalP pool ρ) (mb.evalP pool ρ) (s.evalP pool ρ) (ea.evalP pool ρ)).2, ()) := by
  unfold rootCall
  refine (evalP_call _ _ _ _ _ _ _).trans ?_
  exact rootIR_evalP pool _ _ _ _

/-! ## The whole program -/

/-- On `[y, x]`: the infinities and NaN, a far smaller operand, else the root of the significands. -/
def intIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode, with no floating-point operation. wa >= wb are the words of |x|, \
      |y|.") <|
    .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "swap" (.ult (v# 1) (v# 0))
  (.let_ "wa" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "wb" (.ite (v# 1) (v# 3) (v# 2))
    (.ite (.ult (v# 1) (.word 0x7ff0000000000000#64))
      (.ite (.ult (.word 0x01bfffffffffffff#64) (.isub (v# 1) (v# 0)))
        (.note (.rem "b < 2^-27 a: the root lies strictly between a and the next double (b = 0: it is a).")
          <| .tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64
            (.iadd (v# 1) (.ite (.eq (v# 0) (.word 0#64)) (.word 0#64) (.word 1#64)))) .tnil))
        (.note (.rem "\nThe exponents (1 for a subnormal) and the significands.") <|
          .let_ "za" (.shr (v# 1) 52)
        (.let_ "ea" (.iadd (v# 0) (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64)))
        (.let_ "zb" (.shr (v# 2) 52)
        (.let_ "eb" (.iadd (v# 0) (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64)))
        (.let_ "ma" (.isub (v# 5) (.shl (.isub (v# 2) (.word 1#64)) 52))
        (.let_ "mb" (.isub (v# 5) (.shl (.isub (v# 1) (.word 1#64)) 52))
        (.let_ "s" (.shl (.isub (v# 4) (v# 2)) 1)
          (rootCall (v# 2) (v# 1) (v# 0) (v# 5))))))))))
      (.note (.rem "An infinity gives +inf, else NaN.") <|
        .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
          (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) .tnil))
          (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
            (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) .tnil))
            (.tcons (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff8000000000000#64)) .tnil)))))))))

theorem intIR_noRnd : intIR.noRnd = true := by
  simp [intIR, rootCall, Exp.noRnd, rootIR_noRnd]

end Mathri.Hypot.F64.AnyMode.NoFma
