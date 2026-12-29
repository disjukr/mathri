/-
The binary32 `iv` and `kv` as MathriIR programs and their Lean model, in binary64, with `a = |v|`:

    h = a + 1/2,  R = √(x² + h²),  E = R - a·log((h + R)/x)
    I_a = P(1/(1 + R), h/R)·√(1/(2πR))·e^E,        K_a = P(1/(1 + R), h/(R + x))·√(π/(2R))·e^(-E)

with polynomials `P` in cells (`Mathri.Special.BesselV.F32.Cell`). `K_a` for `x ≤ 2`, `a < 4` is instead, by the rows of the integer part
`k` of `2a`, `(x/2)^(-a)·(H + (x²/4)^n·G·(1 - (x/2)^(2μ))/(2μ))` with `n` the nearest integer and `μ = a - n`; for `v < 0`,
`I_v = I_a + 2/π·sin(πa)·K_a`. One rounding to binary32 ends.
-/
module

public import Mathri.Special.BesselV.F32.Elem
public import Mathri.Special.BesselV.F32.CellE
public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.OscTst
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

/-! ## The parts -/

/-- The word of a binary64. -/
def bt (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
def fb (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-- The nearest integer and the rest. -/
def ixW (y : Binary64) : BitVec 32 := (bt (mgF y)).setWidth 32
def frF (y : Binary64) : Binary64 := y - (mgF y - f64w wMagic)

/-- `v`, but not beyond `±300`. -/
noncomputable def hiF (v : Binary64) : Binary64 := if v < f64w 0x4072c00000000000 then v else f64w 0x4072c00000000000
noncomputable def clF (v : Binary64) : Binary64 := if f64w 0xc072c00000000000 < hiF v then hiF v else f64w 0xc072c00000000000

/-- `v` with the sign changed by an odd `m`. -/
def flF (m v : Binary64) : Binary64 := fb (bt v ^^^ (bt m <<< 63))

/-! ## `h`, `R`, `1/R`, `1/(1 + R)`, `E` -/

def hV (a : Binary64) : Binary64 := a + f64w 0x3fe0000000000000
def rV (fma : Bool) (a x : Binary64) : Binary64 := ExecFloat.Binary.sqrt (maM .nearest fma x x (hV a * hV a))
def dV (R : Binary64) : Binary64 := f64w 0x3ff0000000000000 / (R * (R + f64w 0x3ff0000000000000))
def wV (R : Binary64) : Binary64 := dV R * (R + f64w 0x3ff0000000000000)
def sV (R : Binary64) : Binary64 := dV R * R
def eV (fma : Bool) (a x R : Binary64) : Binary64 := maM .nearest fma (-a) (lnV fma ((hV a + R) / x)) R

/-- What `E` is lowered by for a large `R`, more than its error. -/
noncomputable def bV (R : Binary64) : Binary64 := if f64w 0x4350000000000000 < R then R * f64w 0x3cd0000000000000 else f64w 0

/-- On `[x, a, …]`, to `[b, e, l, s, w, d, r1, R, h, x, a, …]`. -/
def preIR (nT nC : String) (fma : Bool) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) : Exp (.f64 :: .f64 :: Γ) t :=
  .note (.rem "h = a + 1/2, R = sqrt(x^2 + h^2), w = 1/R, s = 1/(1 + R), e = R - a*log((h + R)/x)") <|
  .let_ "h" (.add64 (v# 1) (.f64 0x3fe0000000000000)) <|
  .let_ "R" (.sqrt64 (maIR fma (v# 1) (v# 1) (.mul64 (v# 0) (v# 0)))) <|
  .let_ "r1" (.add64 (v# 0) (.f64 0x3ff0000000000000)) <|
  .let_ "d" (.div64 (.f64 0x3ff0000000000000) (.mul64 (v# 1) (v# 0))) <|
  .let_ "w" (.mul64 (v# 0) (v# 1)) <|
  .let_ "s" (.mul64 (v# 1) (v# 3)) <|
  .let_ "l" (.let_ "q" (.div64 (.add64 (v# 5) (v# 4)) (v# 6)) (lnVIR nT nC fma)) <|
  .let_ "e" (maIR fma (.neg64 (v# 8)) (v# 0) (v# 5)) <|
  .note (.rem "for a large R the error of e is not small: b is more than it, and taking it off keeps e on its safe side") <|
  .let_ "b" (.let_ "b1" (.mul64 (v# 6) (.f64 0x3cd0000000000000)) (.ite (.lt64 (.f64 0x4350000000000000) (v# 7)) (v# 0) (.f64 0))) <|
  body

theorem preIR_eval (nT nC : String) (fma : Bool) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (a x : Binary64) (ρ : Env Γ) :
    (preIR nT nC fma body).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a ρ)) =
      let R := rV fma a x
      body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (bV R) (.cons (eV fma a x R) (.cons (lnV fma ((hV a + R) / x))
        (.cons (sV R) (.cons (wV R) (.cons (dV R) (.cons (R + f64w 0x3ff0000000000000) (.cons R (.cons (hV a) (.cons x (.cons a ρ)))))))))) ) := by
  simp only [preIR, Exp.evalM, Env.get, maIR_evalM, lnVIR_eval, decide_eq_true_eq]; rfl

/-! ## The polynomials of a cell -/

def cI (fma : Bool) (y z : Binary64) : Binary64 := cwF fma spI 3 4 Data.TI ((((ixW y <<< 1) + ixW z) <<< 6) &&& 0x3c0#32) (frF y) (frF z)
def cK (fma : Bool) (y z : Binary64) : Binary64 := cwF fma spK 3 3 Data.TK ((((ixW y <<< 3) + ixW z) <<< 5) &&& 0x3e0#32) (frF y) (frF z)

/-- `cI` or `cK`, on `[z, y, …]`. -/
def cIR (nm : String) (fma I : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "my" (mgIR (v# 1)) <|
  .let_ "mz" (mgIR (v# 1)) <|
  .let_ "r" (if I then .and (.shl (.iadd (.shl (.trunc (.bits64 (v# 1))) 1) (.trunc (.bits64 (v# 0)))) 6) (.word 0x3c0#32)
    else .and (.shl (.iadd (.shl (.trunc (.bits64 (v# 1))) 3) (.trunc (.bits64 (v# 0)))) 5) (.word 0x3e0#32)) <|
  -- [r, mz, my, z, y, …]
  .let_ "t" (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wMagic))) <|
  .let_ "u" (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wMagic))) <|
  .let_ "t2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  -- [u4, u2, t4, t2, u, t, r, …]
  if I then
    .let_ "u8" (.mul64 (v# 0) (v# 0)) <|
    cwIR fma spI 3 4 nm Data.TI (v# 7) (v# 6) (v# 4) (v# 3) (v# 3) (v# 5) (v# 2) (v# 1) (v# 0)
  else cwIR fma spK 3 3 nm Data.TK (v# 6) (v# 5) (v# 3) (v# 2) (v# 2) (v# 4) (v# 1) (v# 0) (v# 0)

theorem cIR_eval (nm : String) (fma I : Bool) {Γ : List Ty} (y z : Binary64) (ρ : Env Γ) :
    (cIR nm fma I).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons z (.cons y ρ)) = if I then cI fma y z else cK fma y z := by
  cases I
  · simp only [cIR, Bool.false_eq_true, ite_false, mgIR, Exp.evalM, Env.get]
    rw [cwIR_eval fma spK (by norm_num) (by norm_num) nm Data.TK]
    all_goals simp only [Exp.evalM, Env.get]
    · rfl
    all_goals first | rfl | exact .inl le_rfl
  · simp only [cIR, ite_true, mgIR, Exp.evalM, Env.get]
    rw [cwIR_eval fma spI (by norm_num) (by norm_num) nm Data.TI]
    all_goals simp only [Exp.evalM, Env.get]
    · rfl
    all_goals first | rfl | exact .inl le_rfl | exact .inr rfl

/-! ## `I_a` -/

/-- `12·s - 1/2` and `p·(2.6 - 0.6·p) - 1/2`: nearest to the numbers of the cell. -/
def yF (fma : Bool) (s : Binary64) : Binary64 := maM .nearest fma s (f64w 0x4027ffffffffffa0) (f64w 0xbfe0000000000000)
def zF (fma : Bool) (p : Binary64) : Binary64 :=
  maM .nearest fma p (maM .nearest fma p (f64w 0xbfe3333333333333) (f64w 0x4004cccccccccc8d)) (f64w 0xbfe0000000000000)

noncomputable def icV (fma : Bool) (a x R : Binary64) : Binary64 :=
  cI fma (yF fma (sV R)) (zF fma (hV a * wV R)) * ExecFloat.Binary.sqrt (wV R * f64w 0x3fc45f306dc9c883) * exV fma (clF (eV fma a x R - bV R))

/-- `clF`, on `[v, …]`. -/
def clIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "vh" (.ite (.lt64 (v# 0) (.f64 0x4072c00000000000)) (v# 0) (.f64 0x4072c00000000000)) <|
  .ite (.lt64 (.f64 0xc072c00000000000) (v# 0)) (v# 0) (.f64 0xc072c00000000000)

theorem clIR_eval {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (clIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = clF v := by
  simp only [clIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl

/-- `icV`, on `[b, e, l, s, w, d, r1, R, h, …]`. -/
def icIR (nI nE : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "I_a = P*sqrt(w/(2*pi))*e^(e - b), P a polynomial in a cell of 1/(1 + R) and p = h/R") <|
  .let_ "p" (.let_ "y" (maIR fma (v# 3) (.f64 0x4027ffffffffffa0) (.f64 0xbfe0000000000000)) <|
    .let_ "hw" (.mul64 (v# 9) (v# 5)) <|
    .let_ "z" (maIR fma (v# 0) (maIR fma (v# 0) (.f64 0xbfe3333333333333) (.f64 0x4004cccccccccc8d)) (.f64 0xbfe0000000000000)) <|
    .let_ "yy" (v# 2) (.let_ "zz" (v# 1) (cIR nI fma true))) <|
  .let_ "g" (.mul64 (v# 0) (.sqrt64 (.mul64 (v# 5) (.f64 0x3fc45f306dc9c883)))) <|
  .mul64 (v# 0) (.let_ "t" (.sub64 (v# 3) (v# 2)) (.let_ "c" clIR (exVIR nE fma)))

theorem icIR_eval (nI nE : String) (fma : Bool) {Γ : List Ty} (a x l d r1 R : Binary64) (ρ : Env Γ) :
    (icIR nI nE fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (bV R) (.cons (eV fma a x R) (.cons l
      (.cons (sV R) (.cons (wV R) (.cons d (.cons r1 (.cons R (.cons (hV a) ρ))))))))) = icV fma a x R := by
  simp only [icIR, Exp.evalM, Env.get, maIR_evalM, cIR_eval, clIR_eval, exVIR_eval, ite_true]; rfl

/-! ## `K_a`, for `x > 2` or `a ≥ 4` -/

/-- `8·h/(R + x) - 1/2`. -/
def bF (fma : Bool) (b : Binary64) : Binary64 := maM .nearest fma b (f64w 0x401fffffffffff80) (f64w 0xbfe0000000000000)

/-- `K_a` as `g·e^v`: `g`, `v`. -/
def kfG (fma : Bool) (a x R : Binary64) : Binary64 :=
  cK fma (yF fma (sV R)) (bF fma (hV a / (R + x))) * ExecFloat.Binary.sqrt (wV R * f64w 0x3ff921fb54442d18)
noncomputable def kfA (fma : Bool) (a x R : Binary64) : Binary64 := clF (-eV fma a x R - bV R)

/-- `kfG`, on `[b, e, l, s, w, d, r1, R, h, x, …]`. -/
def kfGIR (nK : String) (fma : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "K_a = P*sqrt(w*pi/2)*e^(-e - b), P a polynomial in a cell of 1/(1 + R) and h/(R + x)") <|
  .let_ "y" (maIR fma (v# 3) (.f64 0x4027ffffffffffa0) (.f64 0xbfe0000000000000)) <|
  .let_ "z" (maIR fma (.div64 (v# 9) (.add64 (v# 8) (v# 10))) (.f64 0x401fffffffffff80) (.f64 0xbfe0000000000000)) <|
  .mul64 (cIR nK fma false) (.sqrt64 (.mul64 (v# 6) (.f64 0x3ff921fb54442d18)))

def kfAIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := .let_ "t" (.sub64 (.neg64 (v# 1)) (v# 0)) clIR

theorem kfGIR_eval (nK : String) (fma : Bool) {Γ : List Ty} (a x b e l d r1 R : Binary64) (ρ : Env Γ) :
    (kfGIR nK fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons b (.cons e (.cons l
      (.cons (sV R) (.cons (wV R) (.cons d (.cons r1 (.cons R (.cons (hV a) (.cons x ρ)))))))))) = kfG fma a x R := by
  simp only [kfGIR, Exp.evalM, Env.get, maIR_evalM, cIR_eval, Bool.false_eq_true, ite_false]; rfl

theorem kfAIR_eval (fma : Bool) {Γ : List Ty} (a x R : Binary64) (ρ : Env Γ) :
    (kfAIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons (bV R) (.cons (eV fma a x R) ρ)) = kfA fma a x R := by
  simp only [kfAIR, Exp.evalM, Env.get, clIR_eval]; rfl

/-! ## `K_a`, for `x ≤ 2` and `a < 4` -/

/-- `2a - 1/2`: nearest to the row. -/
def ktF (a : Binary64) : Binary64 := a + a - f64w 0x3fe0000000000000
/-- The integer nearest to `a`. -/
def nW (a : Binary64) : BitVec 32 := (ixW (ktF a) + 1#32) >>> 1
/-- `μ`, not 0. -/
def muF (a : Binary64) : Binary64 := if bt (a - nF (nW a)) <<< 1 = 0#64 then f64w 0x3370000000000000 else a - nF (nW a)
/-- `y^n`. -/
def ynF (n : BitVec 32) (y : Binary64) : Binary64 :=
  (if n &&& 1#32 = 0#32 then f64w 0x3ff0000000000000 else y) * (if n &&& 2#32 = 0#32 then f64w 0x3ff0000000000000 else y * y) *
    (if n &&& 4#32 = 0#32 then f64w 0x3ff0000000000000 else y * y * (y * y))
/-- `(e^(2μ·l) - 1)/(2μ)`. -/
def emF (fma : Bool) (mu l : Binary64) : Binary64 :=
  let z := (mu + mu) * l
  let i := f64w 0x3fe0000000000000 / mu
  maM .nearest fma (exS z - f64w 0x3ff0000000000000) i (exS z * exQ fma (exR z) * (exR z * i))
/-- The start of the row. -/
def rkF (a : Binary64) : BitVec 32 := (ixW (ktF a) &&& 7#32) * 144#32 + 896#32

def cH (fma : Bool) (a y : Binary64) : Binary64 := cwF fma spH 4 4 Data.TK (rkF a) (frF (ktF a)) (y - f64w 0x3fe0000000000000)
def cG (fma : Bool) (a y : Binary64) : Binary64 := cwF fma spG 4 3 Data.TK (rkF a + 80#32) (frF (ktF a)) (y - f64w 0x3fe0000000000000)

def syF (x : Binary64) : Binary64 := x * x * f64w 0x3fd0000000000000
def slF (fma : Bool) (x : Binary64) : Binary64 := lnV fma (x * f64w 0x3fe0000000000000)

/-- `K_a` as `g·e^v`: `g`, `v`. -/
def ksG (fma : Bool) (a x : Binary64) : Binary64 :=
  maM .nearest fma (ynF (nW a) (syF x) * cG fma a (syF x)) (-emF fma (muF a) (slF fma x)) (cH fma a (syF x)) * f64w 0x3fbeb43de8286e10
noncomputable def ksA (fma : Bool) (a x : Binary64) : Binary64 := hiF (-(a * slF fma x))

/-- `emF`, on `[l, mu, …]`. -/
def emIR (nE : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "i" (.div64 (.f64 0x3fe0000000000000) (v# 1)) <|
  .let_ "z" (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) <|
  .let_ "m" exMIR <|
  .let_ "s" (exSIR nE) <|
  .let_ "r" (.let_ "m1" (v# 1) (.let_ "v1" (v# 3) (.let_ "m2" (v# 1) exRIR))) <|
  .let_ "q" (poIR fma 3 exW) <|
  -- [q, r, s, m, z, i, l, mu, …]
  maIR fma (.sub64 (v# 2) (.f64 0x3ff0000000000000)) (v# 5) (.mul64 (.mul64 (v# 2) (v# 0)) (.mul64 (v# 1) (v# 5)))

theorem emIR_eval (nE : String) (fma : Bool) {Γ : List Ty} (l mu : Binary64) (ρ : Env Γ) :
    (emIR nE fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons mu ρ)) = emF fma mu l := by
  simp only [emIR, Exp.evalM, Env.get, maIR_evalM, exMIR_eval, exSIR_eval, exRIR_eval, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

/-- `ksG` and `ksA`, on `[x, a, …]`. -/
def ksIR (nT nC nE nK : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "x <= 2, a < 4: k the integer part of 2*a, n the integer nearest to a, mu = a - n, y = x^2/4,\n     K_a = (x/2)^(-a)*(H(y) + y^n*G(y)*(1 - (x/2)^(2*mu))/(2*mu)), H and G polynomials in a and y") <|
  .let_ "l" (.let_ "hx" (.mul64 (v# 0) (.f64 0x3fe0000000000000)) (lnVIR nT nC fma)) <|
  .let_ "y" (.mul64 (.mul64 (v# 1) (v# 1)) (.f64 0x3fd0000000000000)) <|
  .let_ "kt" (.sub64 (.add64 (v# 3) (v# 3)) (.f64 0x3fe0000000000000)) <|
  .let_ "mk" (mgIR (v# 0)) <|
  .let_ "k" (.trunc (.bits64 (v# 0))) <|
  .let_ "n" (.shr (.iadd (v# 0) (.word 1#32)) 1) <|
  -- [n, k, mk, kt, y, l, x, a, …]
  .let_ "m0" (.sub64 (v# 7) (.cvt64 (.zext (v# 0)))) <|
  .let_ "mu" (.ite (.eq (.shl (.bits64 (v# 0)) 1) (.word 0#64)) (.f64 0x3370000000000000) (v# 0)) <|
  .let_ "em" (.let_ "l1" (v# 7) (emIR nE fma)) <|
  -- [em, mu, m0, n, k, mk, kt, y, l, x, a, …]
  .let_ "y2" (.mul64 (v# 7) (v# 7)) <|
  .let_ "y4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "yn" (.mul64 (.mul64 (.ite (.eq (.and (v# 5) (.word 1#32)) (.word 0#32)) (.f64 0x3ff0000000000000) (v# 9))
      (.ite (.eq (.and (v# 5) (.word 2#32)) (.word 0#32)) (.f64 0x3ff0000000000000) (v# 1)))
    (.ite (.eq (.and (v# 5) (.word 4#32)) (.word 0#32)) (.f64 0x3ff0000000000000) (v# 0))) <|
  -- [yn, y4, y2, em, mu, m0, n, k, mk, kt, y, l, x, a, …]
  .let_ "r" (.iadd (.imul (.and (v# 7) (.word 7#32)) (.word 144#32)) (.word 896#32)) <|
  .let_ "t" (.sub64 (v# 10) (.sub64 (v# 9) (.f64 wMagic))) <|
  .let_ "u" (.sub64 (v# 12) (.f64 0x3fe0000000000000)) <|
  .let_ "t2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u2" (.mul64 (v# 3) (v# 3)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u8" (.mul64 (v# 0) (v# 0)) <|
  -- [u8, u4, u2, t8, t4, t2, u, t, r, yn, y4, y2, em, …]
  .let_ "H" (cwIR fma spH 4 4 nK Data.TK (v# 8) (v# 7) (v# 5) (v# 4) (v# 3) (v# 6) (v# 2) (v# 1) (v# 0)) <|
  .let_ "G" (cwIR fma spG 4 3 nK Data.TK (.iadd (v# 9) (.word 80#32)) (v# 8) (v# 6) (v# 5) (v# 4) (v# 7) (v# 3) (v# 2) (v# 2)) <|
  -- [G, H, u8, u4, u2, t8, t4, t2, u, t, r, yn, y4, y2, em, mu, m0, n, k, mk, kt, y, l, x, a, …]
  .let_ "g" (.mul64 (maIR fma (.mul64 (v# 11) (v# 0)) (.neg64 (v# 14)) (v# 1)) (.f64 0x3fbeb43de8286e10)) <|
  .let_ "v0" (.neg64 (.mul64 (v# 25) (v# 23))) <|
  .tcons (v# 1) (.tcons (.ite (.lt64 (v# 0) (.f64 0x4072c00000000000)) (v# 0) (.f64 0x4072c00000000000)) .tnil)

theorem ksIR_eval (nT nC nE nK : String) (fma : Bool) {Γ : List Ty} (a x : Binary64) (ρ : Env Γ) :
    (ksIR nT nC nE nK fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons a ρ)) =
      (ksG fma a x, ksA fma a x, ()) := by
  simp only [ksIR, mgIR, Exp.evalM, Env.get, maIR_evalM, lnVIR_eval, emIR_eval, decide_eq_true_eq]
  rw [cwIR_eval fma spG (by norm_num) (by norm_num) nK Data.TK, cwIR_eval fma spH (by norm_num) (by norm_num) nK Data.TK]
  all_goals simp only [Exp.evalM, Env.get]
  · rfl
  all_goals first | rfl | exact .inl le_rfl | exact .inr rfl

end Mathri.Special.BesselV.F32
