/-
The `cr` fast path of the binary64 `log`, `log2` and `log10` in the caller's rounding
mode (`lcrFn`):
the tables and the polynomial of the round-to-nearest fast path (`Mathri.Log.F64.CR.FastFn`), every
operation rounding in the mode `m`. On a positive normal `x = 2^k·z`:

    v  = fma(z, R[j], -1)                                  exact
    s  = fma(kk, CH, Lh[j])                                exact, kk = k + 1024
    lo = fma(kk, CL, Ll[j])
    t  = v, a = lo                                         base e
    t  = v·C0h,  a = fma(v, C0h, -t) + fma(v, C0l, lo)     base 2, 10
    h = s + t,  l = fma(v2, q(v), ((s - h) + t) + a)       v2 = v·v
    e  = fma(v2, 2·cE·2^-53, |h|·2^-69)
    lb = h + (l - e),  ub = h + (l + e)

and the result is `lb` if `lb` and `ub` are the same word, NaN (undecided) if not. NaN too on every
`x` that is not positive and normal. The exact results are tested first: `log 1 = +0`, and for
`log2` a power of two gives its exponent.
-/
module

public import Mathri.Log.F64.CR.FastFn
public import Mathri.IR.Mode64
public import Mathri.F64.Mode
public import Mathri.Promise.AltDir64

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `2^-69`. -/
def lcrW69 : Nat := 0x3ba0000000000000

/-! ## The Lean model -/

/-- `v`, in the mode `m`. -/
noncomputable def lcrV (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (lfZ x) (l64Tab P.R (lfI x)) (d64 wMOne64) m

/-- `s`, in the mode `m`. -/
noncomputable def lcrS (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (cvt64M m (lfK x)) (d64 P.wCH) (l64Tab P.Lh (lfI x)) m

/-- `lo`, in the mode `m`. -/
noncomputable def lcrLo (m : Mode) (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (cvt64M m (lfK x)) (d64 P.wCL) (l64Tab P.Ll (lfI x)) m

/-- `t`: `v` in base `e`, `v·C0h` in another. -/
noncomputable def lcrT (m : Mode) (e : Bool) (P : LFWords) (v : Binary64) : Binary64 :=
  if e then v else ExecFloat.Binary.mul v (d64 P.c0h) m

/-- `a`: `lo` in base `e`; in another, the error of `v·C0h` and `v·C0l + lo`. -/
noncomputable def lcrA (m : Mode) (e : Bool) (P : LFWords) (v lo t : Binary64) : Binary64 :=
  if e then lo else
    ExecFloat.Binary.add (ExecFloat.Binary.fma v (d64 P.c0h) (-t) m)
      (ExecFloat.Binary.fma v (d64 P.c0l) lo m) m

/-- `h = s + t`. -/
noncomputable def lcrH (m : Mode) (s t : Binary64) : Binary64 := ExecFloat.Binary.add s t m

/-- The tail `l`. -/
noncomputable def lcrL (m : Mode) (P : LFWords) (v s t a : Binary64) : Binary64 :=
  let v2 := ExecFloat.Binary.mul v v m
  ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2
      (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m)
        (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m) m)
      (ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0) m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub s (lcrH m s t) m) t m) a m) m

/-- The width `e` of the test, `cE` the word of its constant. -/
noncomputable def lcrE (m : Mode) (cE : Nat) (v h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul v v m) (d64 cE)
    (ExecFloat.Binary.mul (lfAbs h) (d64 lcrW69) m) m

/-- The test: `h + (l - e)` if it is `h + (l + e)`, else NaN. -/
noncomputable def lcrTest (m : Mode) (h l e : Binary64) : Binary64 :=
  let lb := ExecFloat.Binary.add h (ExecFloat.Binary.sub l e m) m
  let ub := ExecFloat.Binary.add h (ExecFloat.Binary.add l e m) m
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub) then lb else altNaN64

/-- The kernel and the test from `v`, `s`, `t` and `a`. -/
noncomputable def lcrEnd (m : Mode) (P : LFWords) (cE : Nat) (v s t a : Binary64) : Binary64 :=
  lcrTest m (lcrH m s t) (lcrL m P v s t a) (lcrE m cE v (lcrH m s t))

/-- The main path. -/
noncomputable def lcrMain (m : Mode) (e : Bool) (P : LFWords) (cE : Nat) (x : Binary64) :
    Binary64 :=
  lcrEnd m P cE (lcrV m P x) (lcrS m P x) (lcrT m e P (lcrV m P x))
    (lcrA m e P (lcrV m P x) (lcrLo m P x) (lcrT m e P (lcrV m P x)))

/-- The whole program: `p2` for `log2`, whose powers of two are exact. -/
noncomputable def lcrF (m : Mode) (e p2 : Bool) (P : LFWords) (cE : Nat) (x : Binary64) :
    Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (ix - wMinN).toNat < wNormW.toNat then
    if ix = 0x3ff0000000000000#64 then d64 0
    else if p2 = true ∧ ix &&& 0x000fffffffffffff#64 = 0#64 then
      ExecFloat.Binary.sub (cvt64M m (ix >>> 52)) (d64 0x408ff80000000000) m
    else lcrMain m e P cE x
  else altNaN64

/-! ## The program -/

/-- The kernel and the test on `[a, t, s, v]`. -/
def lcrEndIR (P : LFWords) (cE : Nat) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- l0: [h, a, t, s, v]
  (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- v2: [l0, h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 5) (v# 5))
  -- l: [v2, l0, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 6) (.f64 P.p5) (.f64 P.p4))
          (.fma64 (v# 6) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 6) (.f64 P.p1) (.f64 P.p0)))
      (v# 1))
  -- e: [l, v2, l0, h, a, t, s, v]
  (.let_ "e" (.fma64 (v# 1) (.f64 cE) (.mul64 (.ofBits64 (.and (.bits64 (v# 3))
      (.word 0x7fffffffffffffff#64))) (.f64 lcrW69)))
  -- [e, l, v2, l0, h, a, t, s, v]
  (.note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If \
      they differ, return NaN (undecided).") <|
   .let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))))

theorem lcrEndIR_evalM (P : LFWords) (cE : Nat) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (v s t a : Binary64) (ρ : Env Γ) :
    (lcrEndIR P cE).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) =
      lcrEnd m P cE v s t a := by
  simp only [lcrEndIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem lcrFront_evalM (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (x : Binary64) (ρ : Env Γ) :
    (lfFrontIR P body).evalM m pool (.cons x ρ) = body.evalM m pool
      (.cons (lcrLo m P x) (.cons (lcrS m P x) (.cons (cvt64M m (lfK x)) (.cons (lcrV m P x)
        (.cons (lfI x) (.cons (lfK x)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x ρ))))))))) := by
  simp only [lfFrontIR, l64TabIR, Exp.evalM, Env.get]
  rfl

/-- The main path on `x`. -/
def lcrMainIR (e : Bool) (P : LFWords) (cE : Nat) : Exp [.f64] .f64 :=
  lfFrontIR P
    -- [lo, s, kf, v, …, x]
    (.note (.rem "\nt + a = v times the slope of the log at 1") <|
     .let_ "t" (if e then v# 3 else .mul64 (v# 3) (.f64 P.c0h))
    -- [t, lo, s, kf, v, …]
    (.let_ "a" (if e then v# 1 else .add64 (.fma64 (v# 4) (.f64 P.c0h) (.neg64 (v# 0)))
        (.fma64 (v# 4) (.f64 P.c0l) (v# 1)))
    -- [a, t, lo, s, kf, v, …]
    (.let_ "v" (v# 5) (.let_ "s" (v# 4)
    -- [s, v, a, t, …]
    (.let_ "t'" (v# 3) (.let_ "a'" (v# 3)
      (lcrEndIR P cE)))))))

private theorem lcrMainIR_evalM (e : Bool) (P : LFWords) (cE : Nat) (m : Mode)
    (pool : Nat → Binary32) (x : Binary64) :
    (lcrMainIR e P cE).evalM m pool (.cons x .nil) = lcrMain m e P cE x := by
  unfold lcrMainIR lcrMain
  rw [lcrFront_evalM]
  cases e <;>
    simp only [Exp.evalM, Env.get, lcrEndIR_evalM, lcrT, lcrA, d64, Bool.false_eq_true, ↓reduceIte]

/-- The program, for `log2` (`p2`) with the powers of two. -/
def lcrFn (e p2 : Bool) (P : LFWords) (cE : Nat) (name : String) : Fn1D :=
  ⟨name, .note (.rem "Positive normal x only; NaN (undecided) on all other inputs.") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0)
        (if p2 then
          .ite (.eq (.and (.bits64 (v# 0)) (.word 0x000fffffffffffff#64)) (.word 0#64))
            (.sub64 (.cvt64 (.shr (.bits64 (v# 0)) 52)) (.f64 0x408ff80000000000))
            (lcrMainIR e P cE)
        else lcrMainIR e P cE))
      (.ofBits64 (.word 0x7ff8000000000000#64))⟩

theorem lcrFn_runM (e p2 : Bool) (P : LFWords) (cE : Nat) (name : String) (m : Mode)
    (x : Binary64) : (lcrFn e p2 P cE name).runM m x = lcrF m e p2 P cE x := by
  unfold lcrFn Fn1D.runM lcrF
  cases p2 <;>
    simp only [Exp.evalM, Env.get, lcrMainIR_evalM, decide_eq_true_eq, Bool.false_eq_true,
      ↓reduceIte, false_and, true_and] <;> rfl

end Mathri.Log
