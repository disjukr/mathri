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

With `f` the programs use FMA; without it `x·y + z` is a product and a sum (`Mathri.F64.maM`), and the error
of a product is Dekker's (`Mathri.F64.peM`).
-/
module

public import Mathri.Pow.F64.CR.FastPow
public import Mathri.F64.ModeNear
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeEnds
public import Mathri.IR.Mode
public import Mathri.Promise.Try
public import Mathri.F64.Mode
public import Mathri.F64.ProdM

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

/-- `z·R + c`: by FMA, or with `z` split, `z_h·R + c` and `(z - z_h)·R`, where the result is exact. -/
def spM (m : Mode) (f : Bool) (z R c : Binary64) : Binary64 :=
  if f then ExecFloat.Binary.fma z R c m
  else ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.mul (Mathri.Pow.F64.hi26 z) R m) c m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.sub z (Mathri.Pow.F64.hi26 z) m) R m) m

section
variable (m : Mode) (f : Bool) (T : List (BitVec 64)) (x : Binary64)

/-- `r` of `ddIn` in the mode `m`. -/
noncomputable def rM : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  spM m f
    (ExecFloat.Binary.ofNatBits (ix - ((u >>> 52) <<< 52) + 0x4000000000000000#64).toNat)
    (tabAt T (((u >>> 44) &&& 255#64) <<< 2)) (d64 wM1)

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
variable (m : Mode) (f : Bool) (r s0 ll : Binary64)

noncomputable def lPh : Binary64 := ExecFloat.Binary.mul r (d64 wC1h) m
noncomputable def lSh : Binary64 := ExecFloat.Binary.add s0 (lPh m r) m
noncomputable def lR2 : Binary64 := ExecFloat.Binary.mul r r m
/-- What `sh` lacks of `C1·r + s0`, and `ll`. -/
noncomputable def lW : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.add (peM m f r (d64 wC1h) (lPh m r))
      (maM m f r (d64 wC1l) ll) m)
    (ExecFloat.Binary.sub (lPh m r) (ExecFloat.Binary.sub (lSh m r s0) s0 m) m) m
noncomputable def lQ : Binary64 :=
  maM m f (lR2 m r)
    (maM m f (lR2 m r) (maM m f r (d64 wC7) (d64 wC6)) (maM m f r (d64 wC5) (d64 wC4)))
    (maM m f r (d64 wC3) (d64 wC2))
noncomputable def lLo : Binary64 := maM m f (lR2 m r) (lQ m f r) (lW m f r s0 ll)

end

/-! ## The product and the exponential -/

section
variable (E : List (BitVec 64)) (m : Mode) (f : Bool) (y r s0 ll : Binary64)

noncomputable def kTh : Binary64 := ExecFloat.Binary.mul y (lSh m r s0) m
noncomputable def kTl : Binary64 :=
  maM m f y (lLo m f r s0 ll) (peM m f y (lSh m r s0) (kTh m y r s0))
/-- The approximation of `sh + lo` that picks the table index. -/
noncomputable def kM : Binary64 := maM m f (lR2 m r) (d64 wC2) (lSh m r s0)
noncomputable def kV : Binary64 :=
  maM m f (ExecFloat.Binary.mul y (d64 w256) m) (kM m f r s0) (d64 wSh36)
noncomputable def kB : BitVec 64 := near36B (kV m f y r s0)
/-- `n/256`. -/
noncomputable def kKd : Binary64 :=
  ExecFloat.Binary.mul
    (ExecFloat.Binary.sub
      (ExecFloat.Binary.ofNatBits (kB m f y r s0 &&& 0xffffffffffff0000#64).toNat) (d64 wSh36) m)
    (d64 wI256) m
noncomputable def kRr : Binary64 := ExecFloat.Binary.sub (kTh m y r s0) (kKd m f y r s0) m
noncomputable def kW : BitVec 64 := kB m f y r s0 >>> 16
noncomputable def kJ : BitVec 64 := (kW m f y r s0 &&& 255#64) <<< 1
noncomputable def kT : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((kW m f y r s0 <<< 44) + E.getD (((kJ m f y r s0).setWidth 32).toNat % E.length) 0).toNat
noncomputable def kTt : Binary64 := tabAt E (kJ m f y r s0 + 1#64)
noncomputable def kRe : Binary64 := ExecFloat.Binary.add (kRr m f y r s0) (kTl m f y r s0 ll) m
noncomputable def kE2 : Binary64 := ExecFloat.Binary.mul (kRe m f y r s0 ll) (kRe m f y r s0 ll) m
noncomputable def kQ : Binary64 :=
  let re := kRe m f y r s0 ll
  let e2 := kE2 m f y r s0 ll
  let rr := kRr m f y r s0
  maM m f rr (d64 wLN)
    (maM m f e2
      (maM m f e2 (maM m f re (d64 wE5) (d64 wE4)) (maM m f re (d64 wE3) (d64 wE2)))
      (maM m f (kTt E m f y r s0) (maM m f rr (d64 wLN) (d64 w1))
        (ExecFloat.Binary.mul (kTl m f y r s0 ll) (d64 wLN) m)))
noncomputable def kH : Binary64 := maM m f (kT E m f y r s0) (kQ E m f y r s0 ll) (kT E m f y r s0)
noncomputable def kD : Binary64 := ExecFloat.Binary.sub (kH E m f y r s0 ll) (kT E m f y r s0) m
/-- `T·q - (h - T)`: by FMA, or `T·q` rounded less `h - T`, plus the error of that product. -/
noncomputable def kL : Binary64 :=
  let T := kT E m f y r s0
  let q := kQ E m f y r s0 ll
  if f then ExecFloat.Binary.fma T q (-(kD E m f y r s0 ll)) m
  else ExecFloat.Binary.sub (ExecFloat.Binary.mul T q m) (kD E m f y r s0 ll) m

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
  if kRange (kTh m y r s0) (kTl m f y r s0 ll) then
    fin (kH E m f y r s0 ll) (kL E m f y r s0 ll) (kTl m f y r s0 ll)
  else nanD

end

/-- The width of the test without FMA: `|tl|·2^-48 + 2^-60`. -/
def zivE (m : Mode) (tl : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.abs tl) (d64 0x3ce8000000000000) m)
    (d64 0x3c40000000000000) m

/-- The ending of `_cr`: `h + l` rounded in the mode, or NaN. -/
noncomputable def zivV (m : Mode) (f : Bool) (h l tl : Binary64) : Binary64 :=
  if f then zivDD m (ExecFloat.Binary.fma (ExecFloat.Binary.abs tl) (d64 wZa) (d64 wZb) m) h l
  else zivDDN m (zivE m tl) h l

/-! ## The program -/

/-- The ending of `_cr`, on `[l, h, tl]`. -/
def zivVIR (f : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match f with
  | true =>
    .note (.rem "Rounding test: h + l is within e of x^y; lb and ub move it down and up by
      e*h. If") <|
    .note (.rem "they differ, return NaN (undecided).") <|
    .let_ "e" (.fma64 (.ofBits64 (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))) (.f64 wZa)
      (.f64 wZb))
    (.let_ "lb" (.add64 (v# 2) (.fma64 (v# 2) (.neg64 (v# 0)) (v# 1)))
    (.let_ "ub" (.add64 (v# 3) (.fma64 (v# 3) (v# 1) (v# 2)))
      (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
        (.ofBits64 (.word 0x7ff8000000000000#64)))))
  | false =>
    .note (.rem "Rounding test: h + l is within e*h of x^y; lb and ub move it down and up by w = e*h.") <|
    .note (.rem "If they differ, return NaN (undecided).") <|
    .let_ "w" (.mul64 (v# 1) (.add64 (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
        (.word 0x7fffffffffffffff#64))) (.f64 0x3ce8000000000000)) (.f64 0x3c40000000000000)))
    (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
      (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
        (.ofBits64 (.word 0x7ff8000000000000#64)))))

theorem zivVIR_evalM (m : Mode) (f : Bool) (pool : Nat → Binary32) {Γ : List Ty} (h l tl : Binary64)
    (ρ : Env Γ) : (zivVIR f).evalM m pool (.cons l (.cons h (.cons tl ρ))) = zivV m f h l tl := by
  cases f
  · simp only [zivVIR, Exp.evalM, Env.get, Mathri.Pow.ofBits_abs, decide_eq_true_eq]
    change _ = zivDDN m (zivE m tl) h l
    unfold zivDDN
    by_cases hc : zivEq m (ExecFloat.Binary.mul h (zivE m tl) m) h l
    · rw [ite_eq_left hc]; exact ite_eq_left hc
    · rw [ite_eq_right hc]; exact ite_eq_right hc
  · simp only [zivVIR, Exp.evalM, Env.get, zivV, zivDD, Mathri.Pow.ofBits_abs, decide_eq_true_eq,
      ite_true]

/-- The kernel on `[ll, s0, r, y]`, then `fin` on `[l, h, tl]`. -/
def lowIR (f : Bool) {Γ : List Ty} (T q d : Exp Γ .f64) : Exp Γ .f64 :=
  match f with
  | true => .fma64 T q (.neg64 d)
  | false => .sub64 (.mul64 T q) d

def kIRt (f : Bool) (E : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) τ)
    (out : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) τ) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .note (.rem "Any rounding mode. sh = s0 + C1*r is about log2 x, lo what it lacks.") <|
  .let_ "ph" (.mul64 (v# 2) (.f64 wC1h))
  (.let_ "sh" (.add64 (v# 2) (v# 0))
  (.let_ "r2" (.mul64 (v# 4) (v# 4))
  (.let_ "lo" (fsLoIR (!f) (v# 0) (v# 5) (v# 1) (v# 4) (v# 2) (v# 3))
  (.note (.rem "th + tl = y*(sh + lo).") <|
  .let_ "th" (.mul64 (v# 7) (v# 2))
  (.let_ "tl" (Mathri.F64.maIR f (v# 8) (v# 1) (peIR f (v# 8) (v# 3) (v# 0)))
  (.ite (.eq (.or
      (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wThA)) (.word 0#64)
        (.word 1#64))
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wTlA)) (.word 0#64)
        (.word 1#64))) (.word 0#64))
    (.note (.rem "v = 256*y*m + 1.5*2^36, m about sh + lo: its word rounds 256*y*m to the integer")
        <|
     .note (.rem "n in any mode. rr = th - n/256.") <|
    .let_ "v" (Mathri.F64.maIR f (.mul64 (v# 9) (.f64 w256)) (Mathri.F64.maIR f (v# 3) (.f64 wC2) (v# 4)) (.f64 wSh36))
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
    (.let_ "q" (fsqIR (!f) (v# 6) (v# 1) (v# 0) (v# 10) (v# 2))
    (.note (.rem "h + l = T + T*q, renormalised: the difference h - T is exact.") <|
    .let_ "h" (Mathri.F64.maIR f (v# 4) (v# 0) (v# 4))
    (.let_ "d" (.sub64 (v# 0) (v# 5))
    (.let_ "l" (lowIR f (v# 6) (v# 2) (v# 0))
    (.let_ "tl1" (v# 14) (.let_ "h1" (v# 3) (.let_ "l1" (v# 2) (fin _))))))))))))))))))
    (out _)))))))

/-- The kernel, NaN out of range. -/
def kIR (f : Bool) (E : List (BitVec 64)) {Γ : List Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  kIRt f E fin fun _ => .ofBits64 (.word 0x7ff8000000000000#64)

theorem kIRt_evalM (f : Bool) (E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    {τ : Ty} (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) τ)
    (out : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) τ)
    (F : Binary64 → Binary64 → Binary64 → τ.denote) (O : Binary64 → Binary64 → τ.denote)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (hO : ∀ (Δ : List Ty) (tl th : Binary64) (ρ : Env Δ),
      (out Δ).evalM m pool (.cons tl (.cons th ρ)) = O th tl)
    (y r s0 ll : Binary64) (ρ : Env Γ) :
    (kIRt f E fin out).evalM m pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      if kRange (kTh m y r s0) (kTl m f y r s0 ll) then
        F (kH E m f y r s0 ll) (kL E m f y r s0 ll) (kTl m f y r s0 ll)
      else O (kTh m y r s0) (kTl m f y r s0 ll) := by
  unfold kRange
  cases f <;>
  simp only [kIRt, fsLoIR, fsqIR, lowIR, Mathri.Pow.F64.maIR, Mathri.Pow.pdTPIR, Mathri.F64.maIR,
    peIR, Bool.not_true, Bool.not_false, maM, peM, Bool.false_eq_true, ite_true, ite_false,
    dkPCall_evalM, Exp.evalM, Env.get, hF, hO,
    kH, kL, kD, kQ, kE2, kRe, kTt, kT, kJ, kW, kRr, kKd, kB, kV, kM, kTl, kTh,
    lLo, lQ, lW, lSh, lPh, lR2, tabAt, near36B, d64, decide_eq_true_eq] <;>
  rfl

theorem kIR_evalM (f : Bool) (E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (y r s0 ll : Binary64) (ρ : Env Γ) :
    (kIR f E fin).evalM m pool (.cons ll (.cons s0 (.cons r (.cons y ρ)))) =
      kRun E m f y r s0 ll F := by
  unfold kIR kRun
  exact kIRt_evalM f E m pool fin _ F (fun _ _ => nanD) hF (fun _ _ _ _ => rfl) y r s0 ll ρ

/-- The reduction in IR: `(y, r, s0, ll)` from the exponent `yv` and `x` on top, then the kernel. -/
def redKIRt (f : Bool) (T E : List (BitVec 64)) {Γ : List Ty} {τ : Ty} (yv : Exp (.f64 :: Γ) .f64)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) τ)
    (out : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) τ) : Exp (.f64 :: Γ) τ :=
  .let_ "y" yv
  (.let_ "" (v# 1)
    (ddInIR (!f) T
      (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["y", "r", "s0", "ll"])
        (.tcons (v# 7) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
        (kIRt f E fin out))))

/-- `redKIRt`, NaN out of range. -/
def redKIR (f : Bool) (T E : List (BitVec 64)) {Γ : List Ty} (yv : Exp (.f64 :: Γ) .f64)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp (.f64 :: Γ) .f64 :=
  redKIRt f T E yv fin fun _ => .ofBits64 (.word 0x7ff8000000000000#64)

theorem rIR_evalM (m : Mode) (f : Bool) (pool : Nat → Binary32) (T : List (BitVec 64))
    {Γ : List Ty} (ρ : Env Γ) (ix u i : BitVec 64)
    (hi : i = ((u >>> 44) &&& 255#64) <<< 2) :
    (Mathri.Pow.F64.Dd.rIR (!f) T).evalM m pool (.cons i (.cons u (.cons ix ρ))) =
      spM m f (ExecFloat.Binary.ofNatBits (ix - ((u >>> 52) <<< 52) + 0x4000000000000000#64).toNat)
        (tabAt T (((u >>> 44) &&& 255#64) <<< 2)) (d64 wM1) := by
  subst hi
  cases f <;> rfl

theorem redKIRt_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    {Γ : List Ty} {τ : Ty} (yv : Exp (.f64 :: Γ) .f64)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) τ)
    (out : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) τ)
    (F : Binary64 → Binary64 → Binary64 → τ.denote) (O : Binary64 → Binary64 → τ.denote)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (hO : ∀ (Δ : List Ty) (tl th : Binary64) (ρ : Env Δ),
      (out Δ).evalM m pool (.cons tl (.cons th ρ)) = O th tl)
    (x : Binary64) (ρ : Env Γ) :
    (redKIRt f T E yv fin out).evalM m pool (.cons x ρ) =
      if kRange (kTh m (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x))
          (kTl m f (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x) (llM T x)) then
        F (kH E m f (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x) (llM T x))
          (kL E m f (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x) (llM T x))
          (kTl m f (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x) (llM T x))
      else O (kTh m (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x))
        (kTl m f (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x) (llM T x)) := by
  simp only [redKIRt, ddInIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux,
    kIRt_evalM f E m pool fin out F O hF hO]
  cases f <;> rfl

theorem redKIR_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (yv : Exp (.f64 :: Γ) .f64) (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x : Binary64) (ρ : Env Γ) :
    (redKIR f T E yv fin).evalM m pool (.cons x ρ) =
      kRun E m f (yv.evalM m pool (.cons x ρ)) (rM m f T x) (s0M m T x) (llM T x) F := by
  unfold redKIR kRun
  exact redKIRt_evalM f T E m pool yv fin _ F (fun _ _ => nanD) hF (fun _ _ _ _ => rfl) x ρ

/-! ## The programs of `pow` and `powr` -/

/-- NaN outside the guard of the fast path of `pow`, which is on words; else the reduction of `x`
and the
kernel with `y`. -/
def powIR (f : Bool) (T E : List (BitVec 64))
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp [.f64, .f64] .f64 :=
  .ite Mathri.Pow.F64.Fs.powG'
    (.let_ "x" (v# 1) (redKIR f T E (v# 1) fin))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The guard. -/
def powDom (x y : Binary64) : Bool :=
  Mathri.Pow.F64.Fs.powG'.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

private theorem powG'_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary64) :
    Mathri.Pow.F64.Fs.powG'.evalM m pool (.cons y (.cons x .nil)) = powDom x y := rfl

theorem powIR_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x y : Binary64) :
    (powIR f T E fin).evalM m pool (.cons y (.cons x .nil)) =
      if powDom x y = true then kRun E m f y (rM m f T x) (s0M m T x) (llM T x) F else nanD := by
  simp only [powIR, Exp.evalM, powG'_evalM, Env.get, redKIR_evalM f T E m pool _ fin F hF]
  rfl

/-- The faithful program. -/
def powFixFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2D :=
  ⟨name, powIR f T E fun _ => fixDDIR⟩

/-- The rounded program. -/
def powCrFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2D :=
  ⟨name, powIR f T E fun _ => zivVIR f⟩

theorem powFixFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x y : Binary64) :
    (powFixFn f T E name).runM m x y = if powDom x y = true then
      kRun E m f y (rM m f T x) (s0M m T x) (llM T x) (fun h l _ => fixDD m h l) else nanD := by
  exact powIR_evalM f T E m _ _ (fun h l _ => fixDD m h l) (fun _ _ _ _ _ => rfl) x y

theorem powCrFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x y : Binary64) :
    (powCrFn f T E name).runM m x y = if powDom x y = true then
      kRun E m f y (rM m f T x) (s0M m T x) (llM T x) (zivV m f) else nanD := by
  exact powIR_evalM f T E m _ _ (zivV m f) (fun _ h l tl ρ => zivVIR_evalM m f _ h l tl ρ) x y

/-! ## The programs of `pown` -/

/-- As `powIR`, on `[n, x]`, under the guard of the fast path of `pown`, with `y = (double)n`. -/
def pownIR (f : Bool) (T E : List (BitVec 64))
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64) : Exp [.u64, .f64] .f64 :=
  .ite Mathri.Pow.F64.Fs.pownG'
    (.let_ "x" (v# 1) (redKIR f T E (.cvt64 (v# 1)) fin))
    (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The guard. -/
def pownDom (x : Binary64) (n : BitVec 64) : Bool :=
  Mathri.Pow.F64.Fs.pownG'.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))

private theorem pownG'_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    Mathri.Pow.F64.Fs.pownG'.evalM m pool (.cons n (.cons x .nil)) = pownDom x n := rfl

theorem pownIR_evalM (f : Bool) (T E : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: .f64 :: Δ) .f64)
    (F : Binary64 → Binary64 → Binary64 → Binary64)
    (hF : ∀ (Δ : List Ty) (h l tl : Binary64) (ρ : Env Δ),
      (fin Δ).evalM m pool (.cons l (.cons h (.cons tl ρ))) = F h l tl)
    (x : Binary64) (n : BitVec 64) :
    (pownIR f T E fin).evalM m pool (.cons n (.cons x .nil)) =
      if pownDom x n = true then
        kRun E m f (cvt64M m n) (rM m f T x) (s0M m T x) (llM T x) F else nanD := by
  simp only [pownIR, Exp.evalM, pownG'_evalM, Env.get, redKIR_evalM f T E m pool _ fin F hF]
  rfl

/-- The faithful program. -/
def pownFixFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, pownIR f T E fun _ => fixDDIR⟩

/-- The rounded program. -/
def pownCrFn (f : Bool) (T E : List (BitVec 64)) (name : String) : Fn2ND :=
  ⟨name, pownIR f T E fun _ => zivVIR f⟩

theorem pownFixFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (pownFixFn f T E name).runM m x n = if pownDom x n = true then
      kRun E m f (cvt64M m n) (rM m f T x) (s0M m T x) (llM T x) (fun h l _ => fixDD m h l) else nanD :=
          by
  exact pownIR_evalM f T E m _ _ (fun h l _ => fixDD m h l) (fun _ _ _ _ _ => rfl) x n

theorem pownCrFn_runM (f : Bool) (T E : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64)
    (n : BitVec 64) :
    (pownCrFn f T E name).runM m x n = if pownDom x n = true then
      kRun E m f (cvt64M m n) (rM m f T x) (s0M m T x) (llM T x) (zivV m f) else nanD := by
  exact pownIR_evalM f T E m _ _ (zivV m f) (fun _ h l tl ρ => zivVIR_evalM m f _ h l tl ρ) x n

end Mathri.Pow.F64.AnyMode
