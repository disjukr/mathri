/-
The binary32 `jn` and `yn` as MathriIR programs and their Lean model, in binary64 for `a = |x|` and `N = |n|`, without a loop:

    N < 2                               the programs of `j0`, `j1`, `y0`, `y1` (`Mathri.Special.BesselJ.F32`)
    a² - N² ≥ 64 and ≥ (100·N⁴)^(1/3)   an amplitude and a phase (`oscF`)
    N < 16                              a polynomial in `a²` for each order, times `a^N` (`rowJ`, `rowY`)
    N² - a² ≥ (16·N⁴)^(1/3)             an exponential (`expF`)
    otherwise                           a polynomial in `(a² - N²)·N^(-4/3)` and `N^(-2/3)` (`trnF`)

The sign follows from the parity of `n` and the signs of `n` and `x`. One rounding to binary32 ends.
-/
module

public import Mathri.Special.BesselJ.F32.Fn
public import Mathri.Special.BesselJ.F32.Data
public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.Rows
public import Mathri.Special.BesselN.F32.RowsData
public import Mathri.Special.BesselN.F32.ExpFn
public import Mathri.Special.BesselN.F32.TrnFn
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselJ.F32 FloatLib.Floats

/-! ## The orders from 2 on -/

/-- `J_N(a)`, or `Y_N(a)` with `y`, for `N ≥ 2`; `ux` is the word of `±a`. -/
noncomputable def midV (fma y : Bool) (a : Binary64) (ux N : BitVec 32) : Binary64 :=
  let m := nF N * nF N
  let s := s2F a (nF N)
  if tstF s m = true then oscF fma hiT midT y a (nF N) m s ux N
  else if N.toNat < (16#32).toNat then
    (if y then rowY fma RowsData.T RowsData.S (N - 2#32) a else rowJ fma RowsData.T RowsData.S (N - 2#32) a)
  else if tstE s m = true then expF fma y a (nF N) m s else trnF fma y (nF N) s

/-- `midV`, on `[a, ux, N, …]`. -/
def midIR (fma y : Bool) {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: Γ) .f64 :=
  .let_ "nd" (.cvt64 (.zext (v# 2))) <|
  .let_ "m" (.mul64 (v# 0) (v# 0)) <|
  -- [s, m, nd, a, ux, N, …]
  .let_ "s" (.let_ "xs" (v# 2) (.let_ "ns" (v# 2) s2IR)) <|
  .ite tstIR
    (.note (.rem "x > n, away from the turning point: sqrt(2*u/pi) * (P*cos + Q*sin) of the phase") <|
     oscIR "jnf_osc_p" "jnf_osc_q" fma hiT midT y)
  (.ite (.ult (v# 5) (.word 16#32))
    (.note (.rem "2 <= n < 16: a row of polynomials for each order") <|
     .let_ "xr" (v# 3) (.let_ "i" (.isub (v# 6) (.word 2#32))
      (if y then rowYIR "jnf_rows" "jnf_rows_scale" fma RowsData.T RowsData.S else rowJIR "jnf_rows" "jnf_rows_scale" fma RowsData.T RowsData.S)))
  (.ite tstEIR
    (.note (.rem "x < n, away from the turning point: an exponential") <| expIR "ynf_exp" fma y)
    (.note (.rem "about the turning point x = n") <|
     .let_ "st" (v# 0) (.let_ "nt" (v# 3) (trnIR (if y then "ynf_turn" else "jnf_turn") "jnf_rcbrt" fma y)))))

theorem midIR_eval (fma y : Bool) {Γ : List Ty} (a : Binary64) (ux N : BitVec 32) (ρ : Env Γ) :
    (midIR fma y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux (.cons N ρ))) = midV fma y a ux N := by
  unfold midIR midV
  cases y <;>
  simp only [Exp.evalM, Env.get, s2IR_eval, tstIR_eval, tstEIR_eval, oscIR_eval, expIR_eval, trnIR_eval, rowJIR_eval, rowYIR_eval,
    decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false] <;> rfl

/-! ## The sign and the order -/

/-- `|n|`, as an unsigned word (`2^31` for the least `n`). -/
def absN (k : BitVec 32) : BitVec 32 := if k.toNat < (0x80000000#32).toNat then k else 0#32 - k

/-- `absN` of the low word of `n`, on `[k, …]`. -/
def absNIR {Γ : List Ty} : Exp (.u32 :: Γ) .u32 := .ite (.ult (v# 0) (.word 0x80000000#32)) (v# 0) (.isub (.word 0#32) (v# 0))

theorem absNIR_eval {Γ : List Ty} (k : BitVec 32) (ρ : Env Γ) :
    (absNIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons k ρ) = absN k := by
  simp only [absNIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl

/-! ## `J` -/

/-- `J_N(a)`. -/
noncomputable def jnV (fma : Bool) (a : Binary64) (ux N : BitVec 32) : Binary64 :=
  if N.toNat < (2#32).toNat then (if N = 0#32 then valJ fma Data.J0 ux a else valJ fma Data.J1 ux a) else midV fma false a ux N

/-- `±0`, `±∞` and NaN: the result's word; `sg` has the sign in its top bit. -/
def coldJ (ux N sg : BitVec 32) : BitVec 32 :=
  if (0x7f800000#32).toNat < (ux &&& 0x7fffffff#32).toNat then 0x7fc00000#32
  else if (ux &&& 0x7fffffff#32) ||| N = 0#32 then 0x3f800000#32 else sg &&& 0x80000000#32

/-- The model of `J_n`; `k` is the low word of `n`. -/
noncomputable def jnF (fma : Bool) (x : Binary32) (k : BitVec 32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let sg := (ux ^^^ k) &&& (k <<< 31)
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
    rndF (sgV sg (jnV fma (extF (ExecFloat.Binary.abs x)) ux (absN k)))
  else ExecFloat.Binary.ofNatBits (coldJ ux (absN k) sg).toNat

/-- The program. -/
def jnFn (fma : Bool) (name : String) : Fn2N := ⟨name,
  .let_ "k" (.trunc (v# 0)) <|
  .let_ "na" absNIR <|
  -- [ux, na, k, n, x]
  .let_ "ux" (.bits (v# 3)) <|
  .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.let_ "a" (.ext (.abs (v# 4))) <|
     .let_ "v" (.ite (.ult (v# 2) (.word 2#32))
        (.ite (.eq (v# 2) (.word 0#32))
          (.note (.rem "n = 0") <| valJIR fma Data.J0) (.note (.rem "|n| = 1") <| valJIR fma Data.J1))
        (midIR fma false)) <|
     .note (.rem "the sign: that of x for an odd n, and changed by a negative odd n") <|
     .rnd (.ofBits64 (.xor (.bits64 (v# 0))
       (.and (.shl (.zext (.and (.xor (v# 2) (v# 4)) (.shl (v# 4) 31))) 32) (.word 0x8000000000000000#64)))))
    (.note (.rem "+-0, +-inf and NaN") <|
     .ofBits (.ite (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) (.word 0x7fc00000#32)
      (.ite (.eq (.or (.and (v# 0) (.word 0x7fffffff#32)) (v# 1)) (.word 0#32)) (.word 0x3f800000#32)
        (.and (.and (.xor (v# 0) (v# 2)) (.shl (v# 2) 31)) (.word 0x80000000#32)))))⟩

theorem jnFn_run (fma : Bool) (name : String) (x : Binary32) (n : BitVec 64) : (jnFn fma name).run x n = jnF fma x (n.setWidth 32) := by
  rw [Fn2N.run, Exp.eval, ← Exp.evalM_nearest]
  unfold jnFn jnF jnV coldJ sgV
  simp only [Exp.evalM, Env.get, absNIR_eval, valJIR_eval, midIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

/-! ## `Y` -/

/-- `Y_N(a)`, `a > 0`. -/
noncomputable def ynV (fma : Bool) (a : Binary64) (ux N : BitVec 32) : Binary64 :=
  if N.toNat < (2#32).toNat then (if N = 0#32 then valY fma 0 Data.Y0 ux a else valY fma 1 Data.Y1 ux a) else midV fma true a ux N

/-- `±0`, `x < 0`, `±∞` and NaN: the result's word. -/
def coldYn (ux sg : BitVec 32) : BitVec 32 :=
  if ux &&& 0x7fffffff#32 = 0#32 then (sg &&& 0x80000000#32) ^^^ 0xff800000#32 else if ux = 0x7f800000#32 then 0#32 else 0x7fc00000#32

/-- The model of `Y_n`; `k` is the low word of `n`. -/
noncomputable def ynF (fma : Bool) (x : Binary32) (k : BitVec 32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let sg := k &&& (k <<< 31)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then rndF (sgV sg (ynV fma (extF x) ux (absN k)))
  else ExecFloat.Binary.ofNatBits (coldYn ux sg).toNat

/-- The program. -/
def ynFn (fma : Bool) (name : String) : Fn2N := ⟨name,
  .let_ "k" (.trunc (v# 0)) <|
  .let_ "na" absNIR <|
  -- [ux, na, k, n, x]
  .let_ "ux" (.bits (v# 3)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.let_ "a" (.ext (v# 4)) <|
     .let_ "v" (.ite (.ult (v# 2) (.word 2#32))
        (.ite (.eq (v# 2) (.word 0#32))
          (.note (.rem "n = 0") <| valYIR fma 0 Data.Y0) (.note (.rem "|n| = 1") <| valYIR fma 1 Data.Y1))
        (midIR fma true)) <|
     .note (.rem "the sign, changed by a negative odd n") <|
     .rnd (.ofBits64 (.xor (.bits64 (v# 0))
       (.and (.shl (.zext (.and (v# 4) (.shl (v# 4) 31))) 32) (.word 0x8000000000000000#64)))))
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.xor (.and (.and (v# 2) (.shl (v# 2) 31)) (.word 0x80000000#32)) (.word 0xff800000#32))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))⟩

theorem ynFn_run (fma : Bool) (name : String) (x : Binary32) (n : BitVec 64) : (ynFn fma name).run x n = ynF fma x (n.setWidth 32) := by
  rw [Fn2N.run, Exp.eval, ← Exp.evalM_nearest]
  unfold ynFn ynF ynV coldYn sgV
  simp only [Exp.evalM, Env.get, absNIR_eval, valYIR_eval, midIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.BesselN.F32
