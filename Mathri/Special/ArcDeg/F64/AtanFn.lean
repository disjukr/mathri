/-
The core of the binary64 `atand`, as a Lean model and a MathriIR program, on `a = |x|`, with FMA or without (`b`):
the reduction of `atanpi_p0` (`Mathri.Atanpi.atanN`), with its table, the values of `arctan(t)/π` in two parts,

    t the point of the table next to a, t = 254 (its last) from 255 on, t = 0 below the table
    z = (a - t)/(1 + a·t),  |z| < 1/127
    y = uh·c + (((u - uh) + e)·c + z·(k + z²·Q(z²)))

with `uh` the 26 leading bits of `u`, so that `uh·c` is exact: on the table `u + e` is its entry, `c = 180` and
`k = RN(180/π)`; below it `u = a`, `e = 0`, `c = Kn` holds the 27 leading bits of `180/π` and `k = 180/π - Kn`.
Every choice is a select.
-/
module

public import Mathri.Atanpi.F64.P0.NoFma.AtanFn
public import Mathri.F64.MulAdd
public import Mathri.Special.ArcDeg.F64.AtanData
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Special.ArcDeg.F64

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats

/-- `180`. -/
def wA180 : Nat := 0x4066800000000000

/-- `k + z²·Q(z²)`, `Q` of degree 2. -/
def kaD (b : Bool) (z k : Binary64) : Binary64 :=
  ma b (z * z) (ma b (z * z * (z * z)) (d64 wA7) (ma b (z * z) (d64 wA5) (d64 wA3))) k

/-- The sum. -/
def atD (b : Bool) (z k u e c : Binary64) : Binary64 :=
  hi26 u * c + ma b z (kaD b z k) (((u - hi26 u) + e) * c)

/-- The core. -/
def atanD (b : Bool) (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < (0x3f70200000000000#64).toNat then
    atD b (a / d64 wOne64) (d64 wK180d) a (d64 wZero64) (d64 wK180n)
  else
    let t := d64 (atanNW a).toNat
    let j := (atanNW a - BitVec.ofNat 64 wT02) >>> 46
    atD b ((a - t) / ma b a t (d64 wOne64)) (d64 wK180) (a64Tab Th j) (a64Tab Tl j) (d64 wA180)

variable {Γ : List Ty}

/-- The program, on `[a, …]`. -/
def atanDIR (b : Bool) (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  -- [tw, a], [t, tw, a]
  .let_ "tw" (.note (.rem "t: the table point next to a, the last one from 255 on.") <| .ite (.ult (.bits64 (v# 0)) (.word 0x406fe00000000000#64))
    (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
    (.word 0x406fc00000000000#64))
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n0, j, t, tw, a], [d0, n0, …]
  (.let_ "n0" (.note (.rem "z = (a - t)/(1 + a*t), or a below the table.") (.sub64 (v# 3) (v# 1)))
  (.let_ "d0" (maIR b (v# 4) (v# 2) (.f64 wOne64))
  -- [n, d0, n0, j, t, tw, a], [d, n, …]
  (.let_ "n" (.ite (.ult (.bits64 (v# 5)) (.word 0x3f70200000000000#64)) (v# 5) (v# 1))
  (.let_ "d" (.ite (.ult (.bits64 (v# 6)) (.word 0x3f70200000000000#64)) (.f64 wOne64) (v# 1))
  -- [z, d, n, d0, n0, j, t, tw, a], [w, z, …]
  (.let_ "z" (.div64 (v# 1) (v# 0))
  (.let_ "w" (.mul64 (v# 0) (v# 0))
  -- [th, w, z, d, n, d0, n0, j, t, tw, a], [tl, th, …]
  (.let_ "th" (.note (.rem "atan(t)/pi = u + e and c = 180 on the table; below it u = a and c is 180/pi to 27 bits.") <| .ofBits64 (.table "" Th (v# 6)))
  (.let_ "tl" (.ofBits64 (.table "" Tl (v# 7)))
  -- [u, tl, th, w, z, d, n, d0, n0, j, t, tw, a], [e, u, …], [c, e, u, …], [k, c, e, u, tl, th, w, z, …, a]
  (.let_ "u" (.ite (.ult (.bits64 (v# 11)) (.word 0x3f70200000000000#64)) (v# 11) (v# 1))
  (.let_ "e" (.ite (.ult (.bits64 (v# 12)) (.word 0x3f70200000000000#64)) (.f64 wZero64) (v# 1))
  (.let_ "c" (.ite (.ult (.bits64 (v# 13)) (.word 0x3f70200000000000#64)) (.f64 wK180n) (.f64 wA180))
  (.let_ "k" (.ite (.ult (.bits64 (v# 14)) (.word 0x3f70200000000000#64)) (.f64 wK180d) (.f64 wK180))
  -- [uh, k, c, e, u, tl, th, w, z, …, a]
  (.let_ "uh" (.note (.rem "uh*c is exact: uh has 26 bits.") <| .ofBits64 (.and (.bits64 (v# 3)) (.word 0xfffffffff8000000#64)))
  -- [q, uh, k, c, e, u, tl, th, w, z, …]
  (.let_ "q" (maIR b (.mul64 (v# 7) (v# 7)) (.f64 wA7) (maIR b (v# 7) (.f64 wA5) (.f64 wA3)))
  -- [s, q, uh, k, c, e, u, tl, th, w, z, …]
  (.let_ "s" (maIR b (v# 8) (v# 0) (v# 2))
  (.add64 (.mul64 (v# 2) (v# 4))
    (maIR b (v# 10) (v# 0) (.mul64 (.add64 (.sub64 (v# 6) (v# 2)) (v# 5)) (v# 4)))))))))))))))))))))

private theorem maA_eval (b : Bool) (x y z : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (maIR b x y z).evalP pool ρ = ma b (x.evalP pool ρ) (y.evalP pool ρ) (z.evalP pool ρ) := by
  cases b <;> rfl

theorem atanDIR_eval (b : Bool) (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (atanDIR b Th Tl).evalP pool (.cons a ρ) = atanD b Th Tl a := by
  unfold atanD atanNW atD kaD hi26 a64TW
  simp only [atanDIR, Exp.evalP, maA_eval, Env.get, decide_eq_true_eq]
  by_cases h : (bits64 a).toNat < (0x3f70200000000000#64).toNat
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h,
      ite_eq_right h]
    rfl

end Mathri.Special.ArcDeg.F64
