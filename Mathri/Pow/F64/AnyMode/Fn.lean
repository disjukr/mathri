/-
The binary64 powers of every rounding mode, as MathriIR and its Lean model, every operation rounding
in the
mode `m`. From a reduction `log2 x = s0 + ll + log2(1 + r)` (`r`, `s0`, `ll` as the fast path of
`pow_cr`
takes them, `Mathri.Pow.F64.Dd.ddIn`) and an exponent `y`:

    sh + lo ≈ log2 x              that logarithm (`Mathri.Pow.F64.AnyMode.Log`)
    th + tl ≈ y·(sh + lo)         th = y·sh, tl = y·lo + the error of th
    v = (256·y)·m + 1.5·2^36      m ≈ sh + lo; its word gives n, the integer next to 256·y·m in any
    mode
    rr = th - n/256, re = rr + tl
    T·(1 + Tt) ≈ 2^(n/256)        the table of `exp2_p0` (`Mathri.Pow.F64.Fs.fsExp`)
    q ≈ (1 + Tt)·2^(rr + tl) - 1
    h + l = T·(1 + q)             renormalised, so that `l` is below an ulp of `h`

The kernel runs where `|th| < 896` and `|tl| < 2^-6` and ends with `fin` on `[l, h,
tl]`; elsewhere it is
NaN. `fixDD` makes `h + l` faithful, `zivVD` rounds it in the mode or says NaN, with the width
`2^-60 + 2^-49·|tl|`.
-/
module

public import Mathri.Pow.F64.CR.FastPow
public import Mathri.F64.ModeNear
public import Mathri.F64.ModeOut
public import Mathri.IR.Mode
public import Mathri.Promise.Try
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (wAdd)
open Mathri.Pow.F64.Fs (wC1h wC1l wC2 wC3 wC4 wC5 wC6 wC7 wLN wE2 wE3 wE4 wE5 w1 fsLoIR fsqIR
    ddInIR)
open Mathri.Pow.F64.Dd (wM1 wK tabAt)

/-- `896`, `2^-6`, `256`, `2^-8`, `2^-49` and `2^-60`. -/
def wThA : BitVec 64 := 0x408c000000000000#64
def wTlA : BitVec 64 := 0x3f90000000000000#64
def w256 : Nat := 0x4070000000000000
def wI256 : Nat := 0x3f70000000000000
def wZa : Nat := 0x3ce0000000000000
def wZb : Nat := 0x3c30000000000000

/-- NaN: undecided. -/
def nanD : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The reduction -/

section
variable (m : Mode) (T : List (BitVec 64)) (x : Binary64)

/-- `r` of `ddIn` in the mode `m`. -/
noncomputable def rM : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  ExecFloat.Binary.fma
    (ExecFloat.Binary.ofNatBits (ix - ((u >>> 52) <<< 52) + 0x4000000000000000#64).toNat)
    (tabAt T (((u >>> 44) &&& 255#64) <<< 2)) (d64 wM1) m

/-- `s0` of `ddIn` in the mode `m`. -/
noncomputable def s0M : Binary64 :=
  let u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd
  ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + (u >>> 52)).toNat)
      (d64 wK) m)
    (tabAt T ((((u >>> 44) &&& 255#64) <<< 2) + 1#64)) m

/-- `ll` of `ddIn`. -/
noncomputable def llM : Binary64 :=
  let u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd
  tabAt T ((((u >>> 44) &&& 255#64) <<< 2) + 2#64)

end

/-! ## The logarithm -/

section
variable (m : Mode) (r s0 ll : Binary64)

noncomputable def lPh : Binary64 := ExecFloat.Binary.mul r (d64 wC1h) m
noncomputable def lSh : Binary64 := ExecFloat.Binary.add s0 (lPh m r) m
noncomputable def lR2 : Binary64 := ExecFloat.Binary.mul r r m
/-- What `sh` lacks of `C1·r + s0`, and `ll`. -/
noncomputable def lW : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.fma r (d64 wC1h) (-(lPh m r)) m)
      (ExecFloat.Binary.fma r (d64 wC1l) ll m) m)
    (ExecFloat.Binary.sub (lPh m r) (ExecFloat.Binary.sub (lSh m r s0) s0 m) m) m
noncomputable def lQ : Binary64 :=
  ExecFloat.Binary.fma (lR2 m r)
    (ExecFloat.Binary.fma (lR2 m r) (ExecFloat.Binary.fma r (d64 wC7) (d64 wC6) m)
      (ExecFloat.Binary.fma r (d64 wC5) (d64 wC4) m) m)
    (ExecFloat.Binary.fma r (d64 wC3) (d64 wC2) m) m
noncomputable def lLo : Binary64 := ExecFloat.Binary.fma (lR2 m r) (lQ m r) (lW m r s0 ll) m

end

/-! ## The product and the exponential -/

section
variable (E : List (BitVec 64)) (m : Mode) (y r s0 ll : Binary64)

noncomputable def kTh : Binary64 := ExecFloat.Binary.mul y (lSh m r s0) m
noncomputable def kTl : Binary64 :=
  ExecFloat.Binary.fma y (lLo m r s0 ll)
    (ExecFloat.Binary.fma y (lSh m r s0) (-(kTh m y r s0)) m) m
/-- The approximation of `sh + lo` that picks the table index. -/
noncomputable def kM : Binary64 := ExecFloat.Binary.fma (lR2 m r) (d64 wC2) (lSh m r s0) m
noncomputable def kV : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul y (d64 w256) m) (kM m r s0) (d64 wSh36) m
noncomputable def kB : BitVec 64 := near36B (kV m y r s0)
/-- `n/256`. -/
noncomputable def kKd : Binary64 :=
  ExecFloat.Binary.mul
    (ExecFloat.Binary.sub
      (ExecFloat.Binary.ofNatBits (kB m y r s0 &&& 0xffffffffffff0000#64).toNat) (d64 wSh36) m)
    (d64 wI256) m
noncomputable def kRr : Binary64 := ExecFloat.Binary.sub (kTh m y r s0) (kKd m y r s0) m
noncomputable def kW : BitVec 64 := kB m y r s0 >>> 16
noncomputable def kJ : BitVec 64 := (kW m y r s0 &&& 255#64) <<< 1
noncomputable def kT : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((kW m y r s0 <<< 44) + E.getD (((kJ m y r s0).setWidth 32).toNat % E.length) 0).toNat
noncomputable def kTt : Binary64 := tabAt E (kJ m y r s0 + 1#64)
noncomputable def kRe : Binary64 := ExecFloat.Binary.add (kRr m y r s0) (kTl m y r s0 ll) m
noncomputable def kE2 : Binary64 := ExecFloat.Binary.mul (kRe m y r s0 ll) (kRe m y r s0 ll) m
noncomputable def kQ : Binary64 :=
  let re := kRe m y r s0 ll
  let e2 := kE2 m y r s0 ll
  let rr := kRr m y r s0
  ExecFloat.Binary.fma rr (d64 wLN)
    (ExecFloat.Binary.fma e2
      (ExecFloat.Binary.fma e2 (ExecFloat.Binary.fma re (d64 wE5) (d64 wE4) m)
        (ExecFloat.Binary.fma re (d64 wE3) (d64 wE2) m) m)
      (ExecFloat.Binary.fma (kTt E m y r s0) (ExecFloat.Binary.fma rr (d64 wLN) (d64 w1) m)
        (ExecFloat.Binary.mul (kTl m y r s0 ll) (d64 wLN) m) m) m) m
noncomputable def kH : Binary64 := ExecFloat.Binary.fma (kT E m y r s0) (kQ E m y r s0 ll) (kT E m y
    r s0) m
noncomputable def kD : Binary64 := ExecFloat.Binary.sub (kH E m y r s0 ll) (kT E m y r s0) m
noncomputable def kL : Binary64 :=
  ExecFloat.Binary.fma (kT E m y r s0) (kQ E m y r s0 ll) (-(kD E m y r s0 ll)) m

/-- `|th| < 896` and `|tl| < 2^-6`, as the program tests it. -/
noncomputable def kRange (th tl : Binary64) : Prop :=
  ((if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th) &&& 0x7fffffffffffffff#64).toNat <
      wThA.toNat
      then 0#64 else 1#64) |||
    (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits tl) &&& 0x7fffffffffffffff#64).toNat <
        wTlA.toNat
      then 0#64 else 1#64) : BitVec 64) = 0#64

instance (th tl : Binary64) : Decidable (kRange th tl) := by unfold kRange; infer_instance

/-- The kernel, ending with `fin h l tl`; NaN out of range. -/
noncomputable def kRun (fin : Binary64 → Binary64 → Binary64 → Binary64) : Binary64 :=
  if kRange (kTh m y r s0) (kTl m y r s0 ll) then
    fin (kH E m y r s0 ll) (kL E m y r s0 ll) (kTl m y r s0 ll)
  else nanD

end

/-- The ending of `_cr`: `h + l` rounded in the mode, or NaN. -/
noncomputable def zivV (m : Mode) (h l tl : Binary64) : Binary64 :=
  zivDD m (ExecFloat.Binary.fma (ExecFloat.Binary.abs tl) (d64 wZa) (d64 wZb) m) h l

/-! ## The program -/

/-- The ending of `_cr`, on `[l, h, tl]`. -/
def zivVIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: h + l is within e of x^y; lb and ub move it down and up by
      e*h. If") <|
  .note (.rem "they differ, return NaN (undecided).") <|
  .let_ "e" (.fma64 (.ofBits64 (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))) (.f64 wZa)
    (.f64 wZb))
  (.let_ "lb" (.add64 (v# 2) (.fma64 (v# 2) (.neg64 (v# 0)) (v# 1)))
  (.let_ "ub" (.add64 (v# 3) (.fma64 (v# 3) (v# 1) (v# 2)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64)))))

theorem zivVIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (h l tl : Binary64)
    (ρ : Env Γ) : zivVIR.evalM m pool (.cons l (.cons h (.cons tl ρ))) = zivV m h l tl := by
  simp only [zivVIR, Exp.evalM, Env.get, zivV, zivDD, Mathri.Pow.ofBits_abs, decide_eq_true_eq]

/-- The kernel on `[ll, s0, r, y]`, then `fin` on `[l, h, tl]`. -/
def kIR (E : List (BitVec 64)) {Γ : List Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Any rounding mode. sh = s0 + C1*r is about log2 x, lo what it lacks.") <|
  .let_ "ph" (.mul64 (v# 2) (.f64 wC1h))
  (.let_ "sh" (.add64 (v# 2) (v# 0))
  (.let_ "r2" (.mul64 (v# 4) (v# 4))
  (.let_ "lo" (fsLoIR false (v# 0) (v# 5) (v# 1) (v# 4) (v# 2) (v# 3))
  (.note (.rem "th + tl = y*(sh + lo).") <|
  .let_ "th" (.mul64 (v# 7) (v# 2))
  (.let_ "tl" (.fma64 (v# 8) (v# 1) (.fma64 (v# 8) (v# 3) (.neg64 (v# 0))))
  (.ite (.eq (.or
      (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wThA)) (.word 0#64)
        (.word 1#64))
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wTlA)) (.word 0#64)
        (.word 1#64))) (.word 0#64))
    (.note (.rem "v = 256*y*m + 1.5*2^36, m about sh + lo: its word rounds 256*y*m to the integer")
        <|
     .note (.rem "n in any mode. rr = th - n/256.") <|
    .let_ "v" (.fma64 (.mul64 (v# 9) (.f64 w256)) (.fma64 (v# 3) (.f64 wC2) (v# 4)) (.f64 wSh36))
    (.let_ "kb" (.iadd (.bits64 (v# 0)) (.word (0x8000#64)))
    (.let_ "kd" (.mul64 (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64))))
        (.f64 wSh36)) (.f64 wI256))
    (.let_ "rr" (.sub64 (v# 4) (v# 0))
    (.note (.rem "T*(1 + Tt) = 2^(n/256) from the table; the shift puts n's exponent into T.") <|
    .let_ "w" (.shr (v# 2) 16)
    (.let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1)
    (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0)))))
    (.let_ "Tt" (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64)))))
    (.note (.rem "q = (1 + Tt)*2^(rr + tl) - 1.") <|
    .let_ "re" (.add64 (v# 4) (v# 8))
    (.let_ "e2" (.mul64 (v# 0) (v# 0))
    (.let_ "q" (fsqIR false (v# 6) (v# 1) (v# 0) (v# 10) (v# 2))
    (.note (.rem "h + l = T + T*q, renormalised: the difference h - T is exact.") <|
    .let_ "h" (.fma64 (v# 4) (v# 0) (v# 4))
    (.let_ "d" (.sub64 (v# 0) (v# 5))
    (.let_ "l" (.fma64 (v# 6) (v# 2) (.neg64 (v# 0)))
    (.let_ "tl1" (v# 14) (.let_ "h1" (v# 3) (.let_ "l1" (v# 2) (fin _))))))))))))))))))
    (.ofBits64 (.word 0x7ff8000000000000#64))))))))

theorem kIR_evalM (E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (y r s0 ll : Binary64) (ρ : Env Γ) :
    (kIR E fin).evalM m pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      kRun E m y r s0 ll F := by
  unfold kRun kRange
  simp only [kIR, fsLoIR, fsqIR, Mathri.Pow.F64.maIR, Mathri.Pow.pdTPIR, Exp.evalM, Env.get, hF,
    kH, kL, kD, kQ, kE2, kRe, kTt, kT, kJ, kW, kRr, kKd, kB, kV, kM, kTl, kTh,
    lLo, lQ, lW, lSh, lPh, lR2, tabAt, near36B, d64, nanD, decide_eq_true_eq]
  rfl

/-- The reduction in IR: `(y, r, s0, ll)` from the exponent `yv` and `x` on top, then the kernel. -/
def redKIR (T E : List (BitVec 64)) {Γ : List Ty} (yv : Exp (.f64 :: Γ) .f64)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .let_ "y" yv
  (.let_ "" (v# 1)
    (ddInIR false T
      (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["y", "r", "s0", "ll"])
        (.tcons (v# 7) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
        (kIR E fin))))

theorem redKIR_evalM (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (yv : Exp (.f64 :: Γ) .f64) (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x : Binary64) (ρ : Env Γ) :
    (redKIR T E yv fin).evalM m pool (.cons x ρ) =
      kRun E m (yv.evalM m pool (.cons x ρ)) (rM m T x) (s0M m T x) (llM T x) F := by
  simp only [redKIR, ddInIR, Mathri.Pow.F64.Dd.rIR, Exp.evalM, Env.get, Env.pushT,
    List.reverseAux, kIR_evalM E m pool fin F hF]
  rfl

/-! ## The programs of `pow` and `powr` -/

/-- NaN outside the guard of the fast path of `pow`, which is on words; else the reduction of `x`
and the
kernel with `y`. -/
def powIR (T E : List (BitVec 64))
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp [.f64, .f64] .f64 :=
  .ite Mathri.Pow.F64.Fs.powG'
    (.let_ "x" (v# 1) (redKIR T E (v# 1) fin))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The guard. -/
def powDom (x y : Binary64) : Bool :=
  Mathri.Pow.F64.Fs.powG'.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

private theorem powG'_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    Mathri.Pow.F64.Fs.powG'.evalM m pool (.cons y (.cons x .nil)) = powDom x y := rfl

theorem powIR_evalM (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x y : Binary64) :
    (powIR T E fin).evalM m pool (.cons y (.cons x .nil)) =
      if powDom x y = true then kRun E m y (rM m T x) (s0M m T x) (llM T x) F else nanD := by
  simp only [powIR, Exp.evalM, powG'_evalM, Env.get, redKIR_evalM T E m pool _ fin F hF]
  rfl

/-- The faithful program. -/
def powFixFn (T E : List (BitVec 64)) (name : String) : Fn2D :=
  ⟨name, powIR T E fun _ => fixDDIR⟩

/-- The rounded program. -/
def powCrFn (T E : List (BitVec 64)) (name : String) : Fn2D :=
  ⟨name, powIR T E fun _ => zivVIR⟩

theorem powFixFn_runM (T E : List (BitVec 64)) (name : String) (m : Mode) (x y : Binary64) :
    (powFixFn T E name).runM m x y = if powDom x y = true then
      kRun E m y (rM m T x) (s0M m T x) (llM T x) (fun h l _ => fixDD m h l) else nanD := by
  exact powIR_evalM T E m _ _ (fun h l _ => fixDD m h l) (fun _ _ _ _ _ => rfl) x y

theorem powCrFn_runM (T E : List (BitVec 64)) (name : String) (m : Mode) (x y : Binary64) :
    (powCrFn T E name).runM m x y = if powDom x y = true then
      kRun E m y (rM m T x) (s0M m T x) (llM T x) (zivV m) else nanD := by
  exact powIR_evalM T E m _ _ (zivV m) (fun _ h l tl ρ => zivVIR_evalM m _ h l tl ρ) x y

/-! ## The programs of `pown` -/

/-- As `powIR`, on `[n, x]`, under the guard of the fast path of `pown`, with `y = (double)n`. -/
def pownIR (T E : List (BitVec 64))
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp [.u64, .f64] .f64 :=
  .ite Mathri.Pow.F64.Fs.pownG'
    (.let_ "x" (v# 1) (redKIR T E (.cvt64 (v# 1)) fin))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The guard. -/
def pownDom (x : Binary64) (n : BitVec 64) : Bool :=
  Mathri.Pow.F64.Fs.pownG'.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

private theorem pownG'_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    Mathri.Pow.F64.Fs.pownG'.evalM m pool (.cons n (.cons x .nil)) = pownDom x n := rfl

theorem pownIR_evalM (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x : Binary64) (n : BitVec 64) :
    (pownIR T E fin).evalM m pool (.cons n (.cons x .nil)) =
      if pownDom x n = true then
        kRun E m (cvt64M m n) (rM m T x) (s0M m T x) (llM T x) F else nanD := by
  simp only [pownIR, Exp.evalM, pownG'_evalM, Env.get, redKIR_evalM T E m pool _ fin F hF]
  rfl

/-- The faithful program. -/
def pownFixFn (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, pownIR T E fun _ => fixDDIR⟩

/-- The rounded program. -/
def pownCrFn (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, pownIR T E fun _ => zivVIR⟩

theorem pownFixFn_runM (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (pownFixFn T E name).runM m x n = if pownDom x n = true then
      kRun E m (cvt64M m n) (rM m T x) (s0M m T x) (llM T x) (fun h l _ => fixDD m h l) else nanD :=
          by
  exact pownIR_evalM T E m _ _ (fun h l _ => fixDD m h l) (fun _ _ _ _ _ => rfl) x n

theorem pownCrFn_runM (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (pownCrFn T E name).runM m x n = if pownDom x n = true then
      kRun E m (cvt64M m n) (rM m T x) (s0M m T x) (llM T x) (zivV m) else nanD := by
  exact pownIR_evalM T E m _ _ (zivV m) (fun _ h l tl ρ => zivVIR_evalM m _ h l tl ρ) x n

end Mathri.Pow.F64.AnyMode
