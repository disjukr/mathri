/-
The binary32 Hurwitz zeta function (docs/zeta.md), in binary64 with one rounding to binary32. For
`s > 1` and `q > 0` finite, with `σ = min(s, 256)` and `x = q + 6`,

    ζ(s, q) ≈ q^-s + Σ_{n=1}^{5} (q+n)^-σ + x^(1-σ)·(1/(σ-1) + v(1/2 + a(B2/2! + g1(B4/4! + g2(…)))))

with `v = 1/x`, `a = σv`, `gk = (a + (2k-1)v)(a + 2kv)`: Euler–Maclaurin's formula to `B12`. Every power
is `2^(-T)`, `T = p·log2 u`, with `T` cut to `[-250, 300]`.

The first power has the relatively accurate logarithm of `powf`, the others `dLog`, accurate
absolutely, which the bound `σ ≤ 256` allows; beyond it they do not count.
-/
module

public import Mathri.Special.Zeta.F32.Log
public import Mathri.Pow.F32.P0.Fn
public import Mathri.F64.MulAdd
public import Mathri.Special.Zeta.F32.Data

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Log2 (L2Words l2Tab l2TabIR wAdd w1024 l2KerIRG)
open Mathri.Exp2 (wSH)

/-- The binary64 constant of the word `w`. -/
abbrev c64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- The tables of the logarithm. -/
abbrev LW : L2Words := Log2.F32.Inst.W

/-! ## The model -/

/-- `log2 (1 + w) + ll`: the tails of `powf`. -/
def tlF (b : Bool) : Binary64 → Binary64 → Binary64 := if b then pqTail else pwLogTail LW

/-- `log2 q`, relatively accurate. -/
def lgF (b : Bool) : Binary32 → Binary64 := if b then pqLog else pwLog LW

/-- `2^t`, `-151 ≤ t < 128`. -/
def exF (b : Bool) : Binary64 → Binary64 := if b then pqE else pwE Exp2.F32.Inst.W

/-- `2^(-T)`, `-250 ≤ T`. -/
def pnF (b : Bool) (T : Binary64) : Binary64 :=
  let e := exF b ((if T < c64 wHi then T else c64 wHi) * c64 wNHalf)
  e * e

/-- The tail's second factor, from `σ - 1`, `v = 1/x` and `a = σ·v`. -/
def innerF (b : Bool) (s1 v a : Binary64) : Binary64 :=
  let g1 := ma b (c64 (wN 1)) v a * ma b (c64 (wN 2)) v a
  let g2 := ma b (c64 (wN 3)) v a * ma b (c64 (wN 4)) v a
  let g3 := ma b (c64 (wN 5)) v a * ma b (c64 (wN 6)) v a
  let g4 := ma b (c64 (wN 7)) v a * ma b (c64 (wN 8)) v a
  let g5 := ma b (c64 (wN 9)) v a * ma b (c64 (wN 10)) v a
  let p := ma b g1 (ma b g2 (ma b g3 (ma b g4 (ma b g5 (c64 wB6) (c64 wB5)) (c64 wB4)) (c64 wB3)) (c64 wB2)) (c64 wB1)
  ma b v (ma b a p (c64 wHalf)) (c64 (wN 1) / s1)

/-- `(q + n)^-σ`. -/
def termF (b : Bool) (σ q : Binary64) (n : ℕ) : Binary64 := pnF b (σ * dLog LW (tlF b) (q + c64 (wN n)))

/-- The tail from `x = q + 6` on. -/
def tailF (b : Bool) (σ q : Binary64) : Binary64 :=
  let x := q + c64 (wN 6)
  let s1 := σ - c64 (wN 1)
  let v := c64 (wN 1) / x
  pnF b (s1 * dLog LW (tlF b) x) * innerF b s1 v (σ * v)

/-- `q^-s`. -/
def headF (b : Bool) (s : Binary64) (q : Binary32) : Binary64 :=
  let T := s * lgF b q
  pnF b (if T < c64 wLo then c64 wLo else T)

/-- The sum. -/
def sumF (b : Bool) (s q : Binary32) : Binary64 :=
  let sd := extF s
  let qd := extF q
  let σ := if sd < c64 w256 then sd else c64 w256
  headF b sd q + ((termF b σ qd 1 + termF b σ qd 2) + (termF b σ qd 3 + termF b σ qd 4) +
    (termF b σ qd 5 + tailF b σ qd))

def pinf : Binary32 := ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
def qnan : Binary32 := ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The rest, from the words of `s` and `q`. -/
def coldF (us uq : BitVec 32) : Binary32 :=
  if (us - 0x3f800000#32).toNat < (0x40000001#32).toNat then
    if us = 0x3f800000#32 then
      if (0x7f800000#32).toNat < (uq &&& 0x7fffffff#32).toNat then qnan else pinf
    else if (uq - 1#32).toNat < (0x7f800000#32).toNat then
      -- `q > 0`, and `s` or `q` infinite
      if uq = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
      else if uq = 0x3f800000#32 then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
      else if uq.toNat < (0x3f800000#32).toNat then pinf
      else ExecFloat.Binary.ofNatBits (0#32).toNat
    else if uq &&& 0x7fffffff#32 = 0#32 then pinf
    else if (uq &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
      if yIntW (uq &&& 0x7fffffff#32) then pinf else qnan
    else qnan
  else qnan

/-- The model. -/
def zetaF (b : Bool) (s q : Binary32) : Binary32 :=
  let us := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)
  let uq := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q)
  if (if (us - 0x3f800001#32).toNat < (0x3fffffff#32).toNat then
      decide ((uq - 1#32).toNat < (0x7f7fffff#32).toNat) else false) then rndF (sumF b s q)
  else coldF us uq

/-! ## The program -/

/-- `dLog`, a function of `X`. -/
def dLogIR (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "log2(X) of a binary64 X >= 1/2, absolutely accurate: X = 2^k z, z in [0.70, 1.40),") <|
  .note (.rem "j the index of the interval of z, w = z R[j] - 1; the result is k + Lh[j] + (log2(1+w) + Ll[j]).") <|
  .let_ "ix" (.bits64 (v# 0)) <|
  .let_ "u" (.iadd (v# 0) (.word wAdd)) <|
  .let_ "kk" (.shr (v# 0) 52) <|
  .let_ "iw" (.shr (v# 1) 45) <|
  .let_ "w" (.sub64 (.mul64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
    (l2TabIR LW.R (v# 0))) (.f64 Mathri.Log2.wOne)) <|
  .let_ "w2" (.mul64 (v# 0) (v# 0)) <|
  .add64 (.add64 (.sub64 (.cvt64 (v# 3)) (.f64 w1024)) (l2TabIR LW.Lh (v# 2)))
    (match b with
    | true => .fma64 (v# 1) (.fma64 (v# 0) (.fma64 (v# 1) (.f64 pqL4) (.f64 pqL3))
        (.fma64 (v# 1) (.f64 pqL2) (.f64 pqL1))) (l2TabIR LW.Ll (v# 2))
    | false => .add64 (.mul64 (v# 1)
        (.add64 (.f64 LW.wC1)
          (.mul64 (v# 1)
            (.add64 (.add64 (.f64 LW.wC2) (.mul64 (v# 1) (.f64 LW.wC3)))
              (.mul64 (v# 0)
                (.add64 (.add64 (.f64 LW.wC4) (.mul64 (v# 1) (.f64 LW.wC5)))
                  (.mul64 (v# 0) (.add64 (.f64 LW.wC6) (.mul64 (v# 1) (.f64 LW.wC7))))))))))
        (l2TabIR LW.Ll (v# 2)))

/-- `pnF`, a function of `T`. -/
def pnIR (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "2^(-T) for T >= -250, as the square of 2^t, t = -min(T, 300)/2.") <|
  .let_ "t" (.mul64 (.ite (.lt64 (v# 0) (.f64 wHi)) (v# 0) (.f64 wHi)) (.f64 wNHalf)) <|
  .let_ "e" (.let_ "S" (.add64 (v# 0) (.f64 wSH)) <|
    .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH))) <|
    .let_ "sb" (.bits64 (v# 1)) <|
    match b with
    | true => pqCoreIR
    | false => pwE2CoreIR Exp2.F32.Inst.W) <|
  .mul64 (v# 0) (v# 0)

def callLog (b : Bool) {Γ : List Ty} (X : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["X"]) (if b then "zetaf_log2" else "zetaf_log2_nofma") .hot (dLogIR b) (.tcons X .tnil)

def callPn (b : Bool) {Γ : List Ty} (T : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["T"]) (if b then "zetaf_exp2" else "zetaf_exp2_nofma") .hot (pnIR b) (.tcons T .tnil)

def callLg (b : Bool) {Γ : List Ty} (q : Exp Γ .f32) (uq : Exp Γ .u32) : Exp Γ .f64 :=
  match b with
  | true => .call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_q_log2" .hot pqLogIR (.tcons q (.tcons uq .tnil))
  | false => .call (ps := [.f32, .u32]) (params := ["x", "ux"]) "powf_log2" .hot (pwLogIR LW) (.tcons q (.tcons uq .tnil))

/-- `termF`. -/
def termIR (b : Bool) {Γ : List Ty} (σ q : Exp Γ .f64) (n : ℕ) : Exp Γ .f64 :=
  callPn b (.mul64 σ (callLog b (.add64 q (.f64 (wN n)))))

/-- `innerF`, a function of `(s1, v, a)`: on `[a, v, s1]`. -/
def innerIR (b : Bool) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "Euler-Maclaurin after the factor x^(1-s): 1/(s-1) + v(1/2 + a(B2/2! + g1(B4/4! + g2(...)))),") <|
  .note (.rem "v = 1/x, a = s v, gk = (a + (2k-1)v)(a + 2k v).") <|
  .let_ "g1" (.mul64 (maIR b (.f64 (wN 1)) (v# 1) (v# 0)) (maIR b (.f64 (wN 2)) (v# 1) (v# 0))) <|
  .let_ "g2" (.mul64 (maIR b (.f64 (wN 3)) (v# 2) (v# 1)) (maIR b (.f64 (wN 4)) (v# 2) (v# 1))) <|
  .let_ "g3" (.mul64 (maIR b (.f64 (wN 5)) (v# 3) (v# 2)) (maIR b (.f64 (wN 6)) (v# 3) (v# 2))) <|
  .let_ "g4" (.mul64 (maIR b (.f64 (wN 7)) (v# 4) (v# 3)) (maIR b (.f64 (wN 8)) (v# 4) (v# 3))) <|
  .let_ "g5" (.mul64 (maIR b (.f64 (wN 9)) (v# 5) (v# 4)) (maIR b (.f64 (wN 10)) (v# 5) (v# 4))) <|
  .let_ "p" (maIR b (v# 4) (maIR b (v# 3) (maIR b (v# 2) (maIR b (v# 1) (maIR b (v# 0) (.f64 wB6) (.f64 wB5))
    (.f64 wB4)) (.f64 wB3)) (.f64 wB2)) (.f64 wB1)) <|
  maIR b (v# 7) (maIR b (v# 6) (v# 0) (.f64 wHalf)) (.div64 (.f64 (wN 1)) (v# 8))

/-- `tailF`, on `[σ, qd, …]`. -/
def tailIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "x" (.add64 (v# 1) (.f64 (wN 6))) <|
  .let_ "s1" (.sub64 (v# 1) (.f64 (wN 1))) <|
  .let_ "v" (.div64 (.f64 (wN 1)) (v# 1)) <|
  .mul64 (callPn b (.mul64 (v# 1) (callLog b (v# 2))))
    (.call (ps := [.f64, .f64, .f64]) (params := ["s1", "v", "a"]) (if b then "zetaf_tail" else "zetaf_tail_nofma") .hot (innerIR b)
      (.tcons (v# 1) (.tcons (v# 0) (.tcons (.mul64 (v# 3) (v# 0)) .tnil))))

/-- `sumF`, on `[uq, us, q, s]`. -/
def sumIR (b : Bool) : Exp [.u32, .u32, .f32, .f32] .f64 :=
  .note (.rem "q^-s, with the logarithm of powf.") <|
  .let_ "sd" (.ext (v# 3)) <|
  .let_ "T" (.mul64 (v# 0) (callLg b (v# 3) (v# 1))) <|
  .let_ "m" (callPn b (.ite (.lt64 (v# 0) (.f64 wLo)) (.f64 wLo) (v# 0))) <|
  .note (.rem "\n(q+n)^-sg for n = 1..5, and the tail from x = q + 6 on. sg = min(s, 256): beyond, they") <|
  .note (.rem "do not count.") <|
  .let_ "qd" (.ext (v# 5)) <|
  .let_ "sg" (.ite (.lt64 (v# 3) (.f64 w256)) (v# 3) (.f64 w256)) <|
  .let_ "r" (.add64 (.add64 (.add64 (termIR b (v# 0) (v# 1) 1) (termIR b (v# 0) (v# 1) 2))
      (.add64 (termIR b (v# 0) (v# 1) 3) (termIR b (v# 0) (v# 1) 4)))
    (.add64 (termIR b (v# 0) (v# 1) 5) (tailIR b))) <|
  .add64 (v# 3) (v# 0)

def pinfIR {Γ : List Ty} : Exp Γ .f32 := .ofBits (.word 0x7f800000#32)

/-- `coldF`, on `[uq, us, q, s]`. -/
def coldIR : Exp [.u32, .u32, .f32, .f32] .f32 :=
  .note (.rem "s = 1, the pole, gives +inf, and s < 1 NaN. An integer q <= 0 gives +inf, any other q < 0 NaN.") <|
  .note (.rem "At s = +inf the limit, and 0 at q = +inf.") <|
  .ite (.ult (.isub (v# 1) (.word 0x3f800000#32)) (.word 0x40000001#32))
    (.ite (.eq (v# 1) (.word 0x3f800000#32))
      (.ite (.ult (.word 0x7f800000#32) (.and (v# 0) (.word 0x7fffffff#32))) (.ofBits (.word 0x7fc00000#32))
        (.flag .divByZero (.f32 0) pinfIR))
      (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
          (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.ofBits (.word 0x3f800000#32))
            (.ite (.ult (v# 0) (.word 0x3f800000#32)) pinfIR (.ofBits (.word 0#32)))))
        (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.flag .divByZero (.f32 0) pinfIR)
          (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
            (.ite (yIntIR (.and (v# 0) (.word 0x7fffffff#32))) (.flag .divByZero (.f32 0) pinfIR)
              (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))
            (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))))
    (.flag .invalid (v# 3) (.ofBits (.word 0x7fc00000#32)))

/-- The program: `s` is the first argument. -/
def fn (b : Bool) (name : String) : Fn2 :=
  ⟨name, .let_ "us" (.bits (v# 1)) <| .let_ "uq" (.bits (v# 1)) <|
    .ite (.ite (.ult (.isub (v# 1) (.word 0x3f800001#32)) (.word 0x3fffffff#32))
        (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) (.bconst false))
      (.rnd (sumIR b))
      (.call (ps := [.f32, .f32, .u32, .u32]) (params := ["s", "q", "us", "uq"]) "zetaf_cold" .cold coldIR
        (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))⟩

/-! ## The program is the model -/

abbrev pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem dLogIR_eval (b : Bool) (X : Binary64) : (dLogIR b).evalP pool (.cons X .nil) = dLog LW (tlF b) X := by
  cases b <;> simp only [dLogIR, l2TabIR, Exp.evalP, Env.get] <;> rfl

theorem pnIR_eval (b : Bool) (T : Binary64) : (pnIR b).evalP pool (.cons T .nil) = pnF b T := by
  cases b
  · simp only [pnIR, Exp.evalP, Env.get, pwE2CoreIR_eval]; rfl
  · simp only [pnIR, Exp.evalP, Env.get, pqCoreIR_eval]; rfl

theorem maIR_eval (b : Bool) {Γ : List Ty} (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (maIR b x y z).evalP pool ρ = ma b (x.evalP pool ρ) (y.evalP pool ρ) (z.evalP pool ρ) := by cases b <;> rfl

theorem callLog_eval (b : Bool) {Γ : List Ty} (X : Exp Γ .f64) (ρ : Env Γ) :
    (callLog b X).evalP pool ρ = dLog LW (tlF b) (X.evalP pool ρ) := dLogIR_eval b _

theorem callPn_eval (b : Bool) {Γ : List Ty} (T : Exp Γ .f64) (ρ : Env Γ) :
    (callPn b T).evalP pool ρ = pnF b (T.evalP pool ρ) := pnIR_eval b _

theorem callLg_eval (b : Bool) {Γ : List Ty} (q : Exp Γ .f32) (uq : Exp Γ .u32) (ρ : Env Γ) :
    (callLg b q uq).evalP pool ρ = lgF b (q.evalP pool ρ) := by
  cases b
  · exact pwLogIR_ok LW _ _
  · exact pqLogIR_ok _ _

theorem termIR_eval (b : Bool) {Γ : List Ty} (σ q : Exp Γ .f64) (n : ℕ) (ρ : Env Γ) :
    (termIR b σ q n).evalP pool ρ = termF b (σ.evalP pool ρ) (q.evalP pool ρ) n := by
  simp only [termIR, callPn_eval, Exp.evalP, callLog_eval]; rfl

theorem innerIR_eval (b : Bool) (s1 v a : Binary64) :
    (innerIR b).evalP pool (.cons a (.cons v (.cons s1 .nil))) = innerF b s1 v a := by
  simp only [innerIR, maIR_eval, Exp.evalP, Env.get]; rfl

theorem tailIR_eval (b : Bool) {Γ : List Ty} (σ q : Binary64) (ρ : Env Γ) :
    (tailIR b).evalP pool (.cons σ (.cons q ρ)) = tailF b σ q := by
  simp only [tailIR, callPn_eval, callLog_eval, Exp.evalP, Env.get]
  exact congrArg _ (innerIR_eval b _ _ _)

theorem sumIR_eval (b : Bool) (uq us : BitVec 32) (q s : Binary32) :
    (sumIR b).evalP pool (.cons uq (.cons us (.cons q (.cons s .nil)))) = sumF b s q := by
  simp only [sumIR, callPn_eval, callLg_eval, termIR_eval, tailIR_eval, Exp.evalP, Env.get]; rfl

private theorem yInt_eval {Γ : List Ty} (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yIntIR ay).evalP pool ρ = yIntW (ay.evalP pool ρ) := by
  simp only [yIntIR, yIntW, yFracZeroIR, yFracZero, yShift, Exp.evalP, Env.get]
  rfl

theorem coldIR_eval (uq us : BitVec 32) (q s : Binary32) :
    coldIR.evalP pool (.cons uq (.cons us (.cons q (.cons s .nil)))) = coldF us uq := by
  simp only [coldIR, pinfIR, yInt_eval, Exp.evalP, Env.get, decide_eq_true_eq]; rfl

/-- **The program is the model.** -/
theorem fn_run (b : Bool) (name : String) (s q : Binary32) : (fn b name).run s q = zetaF b s q := by
  have h1 := sumIR_eval b (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q)) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)) q s
  have h2 := coldIR_eval (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits q)) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)) q s
  change (fn b name).body.evalP pool (.cons q (.cons s .nil)) = _
  unfold fn zetaF
  dsimp only
  rw [← h1, ← h2]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Zeta.F32
