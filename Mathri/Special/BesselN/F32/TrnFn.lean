/-
The binary32 `J_n` and `Y_n` in the transition region, `n ≥ 16` and `-16·n⁴ < (x² - n²)³ < 100·n⁴` (`tstE`, `tstF`), in binary64, with FMA
or without. With `q = n^(-2/3)` and `S = (x² - n²)·q²`

    f = K₀·n^(-1/3)·P(S, q),   K₀ = √(2/π)·√(25/54),

and `P` is a polynomial with 64 terms on 4 cells of `S` for `J_n`, on 8 for `Y_n` (`t2F`; `TrnData.NJ`, `NY`). `n^(-1/3)` is `C·p(n·R - 1)`, `R`
and `C` from a table by the exponent of `n` and two more bits (`cbF`). An error of `S` or `q` is harmless: it moves `x` by a part of itself
that is `q` times as small. The error bound is in `Mathri.Special.BesselN.F32.TrnSpec`.
-/
module

public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.TrnData

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

/-! ## The region -/

/-- Whether `s = x² - n²` is left of the transition region, `s < 0` and `(-s)³ ≥ 16·n⁴`; `m = n²`. -/
def tstE (s m : Binary64) : Bool :=
  if s < f64w 0 then (if (-s) * s * s < f64w 0x4030000000000000 * (m * m) then false else true) else false

/-- `tstE`, on `[s, m, …]`, by selects: one branch. -/
def tstEIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .let_ "s3" (.mul64 (.mul64 (.neg64 (v# 0)) (v# 0)) (v# 0)) <|
  .let_ "lim" (.mul64 (.f64 0x4030000000000000) (.mul64 (v# 2) (v# 2))) <|
  .let_ "far" (.ite (.lt64 (v# 1) (v# 0)) (.word 0#32) (.word 1#32)) <|
  .eq (.ite (.lt64 (v# 3) (.f64 0)) (v# 0) (.word 0#32)) (.word 1#32)

theorem tstEIR_eval {Γ : List Ty} (s m : Binary64) (ρ : Env Γ) :
    (tstEIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons m ρ)) = tstE s m := by
  simp only [tstEIR, Exp.evalM, Env.get, decide_eq_true_eq, tstE, f64w]
  split_ifs <;> first | rfl | contradiction

/-! ## The model -/

/-- `n^(-1/3)`, relatively within `2^-35`. -/
def cbF (fma : Bool) (N : Binary64) : Binary64 :=
  let r := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits N) >>> 49).setWidth 32 &&& 0xfe#32
  est .nearest fma (pw5 (maM .nearest fma N (rwF TrnData.CB r 0) (f64w 0xbff0000000000000))) 3 (fls TrnData.cbW) * rwF TrnData.CB r 1

/-- The rows of the 64 coefficients of a cell: start and length. -/
def spans : List (ℕ × ℕ) := [(0, 10), (10, 10), (20, 9), (29, 8), (37, 8), (45, 7), (52, 6), (58, 4), (62, 2)]

/-- `P` in the cell `r` at `t` and `u`. -/
def t2F (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (t u : Binary64) : Binary64 :=
  est .nearest fma (pw5 t) 4 (spans.map fun p => est .nearest fma (pw5 u) 4 (rowF T r p.1 p.2))

/-- The number of the cell and the place in it, from `-1/2` to `1/2`, are the nearest integer of this and the rest;
`y` says `Y_n`. -/
def tcF (fma y : Bool) (s q : Binary64) : Binary64 :=
  maM .nearest fma (s * q) (q * f64w (if y then 0x3ff1c71c71c71c72 else 0x3fe1c71c71c71c72))
    (f64w (if y then 0x4002872b020c49ba else 0x3fed0e5604189375))

/-- The start of the cell in the table. -/
def txF (y : Bool) (a : Binary64) : BitVec 32 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 <<< 6) &&& (if y then 0x1c0#32 else 0xc0#32)

/-- **The program**: `J_n x`, or `Y_n x` for `y`; `N` is `n`, `s = x² - n²`. -/
def trnF (fma y : Bool) (N s : Binary64) : Binary64 :=
  let c := cbF fma N
  let q := c * c
  let a := tcF fma y s q
  let u := maM .nearest fma q (f64w 0x4029000000000000) (f64w 0xbff0000000000000)
  c * f64w 0x3fe15f5e5f4d07e4 * t2F fma (if y then TrnData.NY else TrnData.NJ) (txF y a) (a - (mgF a - f64w wMagic)) u

/-! ## The program as a term -/

/-- `cbF`, on `[N, …]`; `nC` is the name of the table. -/
def cbIR (nC : String) (fma : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "k" (.and (.trunc (.shr (.bits64 (v# 0)) 49)) (.word 0xfe#32)) <|
  .let_ "t" (maIR fma (v# 1) (rwIR nC TrnData.CB (v# 0) 0) (.f64 0xbff0000000000000)) <|
  .let_ "p" (poIR fma 3 TrnData.cbW) <|
  .mul64 (v# 0) (rwIR nC TrnData.CB (v# 2) 1)

/-- `t2F`, from the powers of the arguments. -/
def t2IR (fma : Bool) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (t t2 t4 t8 u u2 u4 u8 : Exp Γ .f64) : Exp Γ .f64 :=
  estIR fma (sel5 t t2 t4 t8 t8) 4 (spans.map fun p => estIR fma (sel5 u u2 u4 u8 u8) 4 (rowIR nm T r p.1 p.2))

/-- `trnF`, on `[N, s, …]`; `nT` and `nC` are the names of the tables. -/
def trnIR (nT nC : String) (fma y : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "c = n^(-1/3), q = n^(-2/3), by the exponent of n and two more bits") <|
  .let_ "c" (cbIR nC fma) <|
  .let_ "q" (.mul64 (v# 0) (v# 0)) <|
  -- [q, c, N, s, …]
  .note (.rem "the cell of S = (x^2 - n^2)*q^2 and the place in it") <|
  .let_ "sq" (.mul64 (v# 3) (v# 0)) <|
  .let_ "qa" (.mul64 (v# 1) (.f64 (if y then 0x3ff1c71c71c71c72 else 0x3fe1c71c71c71c72))) <|
  .let_ "a" (maIR fma (v# 1) (v# 0) (.f64 (if y then 0x4002872b020c49ba else 0x3fed0e5604189375))) <|
  .let_ "u" (maIR fma (v# 3) (.f64 0x4029000000000000) (.f64 0xbff0000000000000)) <|
  .let_ "ma" (mgIR (v# 1)) <|
  .let_ "i" (.and (.shl (.trunc (.bits64 (v# 0))) 6) (.word (if y then 0x1c0#32 else 0xc0#32))) <|
  .let_ "t" (.sub64 (v# 3) (.sub64 (v# 1) (.f64 wMagic))) <|
  -- [t, i, ma, u, a, qa, sq, q, c, N, s, …]
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u2" (.mul64 (v# 6) (v# 6)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u8" (.mul64 (v# 0) (v# 0)) <|
  -- [u8, u4, u2, t8, t4, t2, t, i, ma, u, a, qa, sq, q, c, N, s, …]
  .let_ "p" (t2IR fma nT (if y then TrnData.NY else TrnData.NJ) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 9) (v# 2) (v# 1) (v# 0)) <|
  .mul64 (.mul64 (v# 15) (.f64 0x3fe15f5e5f4d07e4)) (v# 0)

theorem cbIR_eval (nC : String) (fma : Bool) {Γ : List Ty} (N : Binary64) (ρ : Env Γ) :
    (cbIR nC fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons N ρ) = cbF fma N := by
  simp only [cbIR, Exp.evalM, Env.get, maIR_evalM, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

theorem t2IR_eval (fma : Bool) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (t t2 t4 t8 u u2 u4 u8 : Exp Γ .f64)
    (ρ : Env Γ) (rd : ℕ → Binary32) (h2 : t2.evalM .nearest rd ρ = t.evalM .nearest rd ρ * t.evalM .nearest rd ρ)
    (h4 : t4.evalM .nearest rd ρ = t2.evalM .nearest rd ρ * t2.evalM .nearest rd ρ)
    (h8 : t8.evalM .nearest rd ρ = t4.evalM .nearest rd ρ * t4.evalM .nearest rd ρ)
    (k2 : u2.evalM .nearest rd ρ = u.evalM .nearest rd ρ * u.evalM .nearest rd ρ)
    (k4 : u4.evalM .nearest rd ρ = u2.evalM .nearest rd ρ * u2.evalM .nearest rd ρ)
    (k8 : u8.evalM .nearest rd ρ = u4.evalM .nearest rd ρ * u4.evalM .nearest rd ρ) :
    (t2IR fma nm T r t t2 t4 t8 u u2 u4 u8).evalM .nearest rd ρ =
      t2F fma T (r.evalM .nearest rd ρ) (t.evalM .nearest rd ρ) (u.evalM .nearest rd ρ) := by
  have e : ∀ {a a2 a4 a8 : Exp Γ .f64}, a2.evalM .nearest rd ρ = a.evalM .nearest rd ρ * a.evalM .nearest rd ρ →
      a4.evalM .nearest rd ρ = a2.evalM .nearest rd ρ * a2.evalM .nearest rd ρ →
      a8.evalM .nearest rd ρ = a4.evalM .nearest rd ρ * a4.evalM .nearest rd ρ → ∀ cs,
      est .nearest fma (fun j => (sel5 a a2 a4 a8 a8 j).evalM .nearest rd ρ) 4 cs = est .nearest fma (pw5 (a.evalM .nearest rd ρ)) 4 cs :=
    fun {a a2 a4 a8} h2 h4 h8 cs => est_congr fma 4 cs fun j hj => by
      rw [sel5_eval, h8, h4, h2]
      interval_cases j <;> rfl
  unfold t2IR t2F
  rw [estIR_evalM, e h2 h4 h8, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply, estIR_evalM, e k2 k4 k8, rowIR_eval]

theorem trnIR_eval (nT nC : String) (fma y : Bool) {Γ : List Ty} (N s : Binary64) (ρ : Env Γ) :
    (trnIR nT nC fma y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons N (.cons s ρ)) = trnF fma y N s := by
  simp only [trnIR, mgIR, Exp.evalM, Env.get, maIR_evalM, cbIR_eval]
  rw [t2IR_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
  cases y <;> rfl

end Mathri.Special.BesselN.F32
