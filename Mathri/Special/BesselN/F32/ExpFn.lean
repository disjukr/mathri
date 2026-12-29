/-
The binary32 `J_n` and `Y_n` below the transition region, `n ≥ 16` and `(n² - x²)³ ≥ 16·n⁴` (`tstE`), in binary64, with FMA or without. With
`r = √(n² - x²)`, `u = 1/r`, `g = n²·u³` and `η = n·log((n + r)/x) - r`

    J_n = √(2/π)/2·√u·e^(-η)·P(u, g),   Y_n = -√(2/π)·√u·e^η·P(u, g),

`P` a polynomial in `u` whose coefficients are polynomials in `g`, on one cell for `J_n` and on 8 for `Y_n` (`eP`). `η` above 200
counts as 200: `J_n` underflows there and `Y_n` overflows. Nothing branches. The error bound is in `Mathri.Special.BesselN.F32.ExpSpec`.
-/
module

public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.ExpData
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-! ## The model -/

/-- The coefficients of the powers of `u`: start and length. -/
def spJ : List (ℕ × ℕ) := [(0, 8), (8, 6), (14, 4), (18, 2)]
def spY : List (ℕ × ℕ) := [(0, 5), (5, 5), (10, 5), (15, 4), (19, 3), (22, 2)]

/-- `Σ u^i·(row i at t)`. -/
def e2F (fma : Bool) (k : ℕ) (R : List (List Binary64)) (u t : Binary64) : Binary64 :=
  est .nearest fma (pw5 u) k (R.map fun l => est .nearest fma (pw5 t) 3 l)

/-- The rows for `J_n`, and for `Y_n` in the cell that starts at `r`. -/
def rJ : List (List Binary64) := spJ.map fun p => fls ((ExpData.NJ.drop p.1).take p.2)
def rY (r : BitVec 32) : List (List Binary64) := spY.map fun p => rowF ExpData.NY r p.1 p.2

/-- `P` at `u` and `g`; for `Y_n`, `8·s³·g - 1/2` is nearest to the number of the cell. -/
def eP (fma y : Bool) (u g : Binary64) : Binary64 :=
  let a := maM .nearest fma g (f64w (if y then 0x403f4fcd08387df6 else 0x400f4fcd08387df6)) (f64w 0xbfe0000000000000)
  if y then e2F fma 3 (rY (24#32 * ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 &&& 7#32))) u (a - (mgF a - f64w wMagic))
  else e2F fma 2 rJ u a

/-- `η`, at most 200. -/
def etF (fma : Bool) (x N r : Binary64) : Binary64 :=
  let e := maM .nearest fma N (lg fma ((N + r) / x)) (-r)
  if e < f64w 0x4069000000000000 then e else f64w 0x4069000000000000

/-- **The program**: `J_n x`, or `Y_n x` for `y`; `N` is `n`, `m = n²`, `s = x² - n²`. -/
noncomputable def expF (fma y : Bool) (x N m s : Binary64) : Binary64 :=
  let r := ExecFloat.Binary.sqrt (-s)
  let u := f64w 0x3ff0000000000000 / r
  let g := m * u * (u * u)
  let e := etF fma x N r
  f64w (if y then 0xbfe9884533d43651 else 0x3fd9884533d43651) * ExecFloat.Binary.sqrt u * eP fma y u g *
    Mathri.Exp.expE T512 .nearest (if y then e else -e)

/-! ## The program as a term -/

/-- `e2F`, from the powers of the arguments. -/
def e2IR (fma : Bool) (k : ℕ) {Γ : List Ty} (R : List (List (Exp Γ .f64))) (u u2 u4 t t2 t4 : Exp Γ .f64) : Exp Γ .f64 :=
  estIR fma (sel5 u u2 u4 u4 u4) k (R.map fun l => estIR fma (sel5 t t2 t4 t4 t4) 3 l)

/-- `eP`, on `[g, u, …]`; `nT` is the name of the table. -/
def ePIR (nT : String) (fma y : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  if y then
    .let_ "a" (maIR fma (v# 0) (.f64 0x403f4fcd08387df6) (.f64 0xbfe0000000000000)) <|
    .let_ "ma" (mgIR (v# 0)) <|
    .let_ "i" (.imul (.word 24#32) (.and (.trunc (.bits64 (v# 0))) (.word 7#32))) <|
    .let_ "t" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wMagic))) <|
    -- [t, i, ma, a, g, u, …]
    .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
    .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
    .let_ "u2" (.mul64 (v# 7) (v# 7)) <|
    .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
    e2IR fma 3 (spY.map fun p => rowIR nT ExpData.NY (v# 5) p.1 p.2) (v# 9) (v# 1) (v# 0) (v# 4) (v# 3) (v# 2)
  else
    .let_ "t" (maIR fma (v# 0) (.f64 0x400f4fcd08387df6) (.f64 0xbfe0000000000000)) <|
    .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
    .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
    .let_ "u2" (.mul64 (v# 4) (v# 4)) <|
    e2IR fma 2 (spJ.map fun p => ((ExpData.NJ.drop p.1).take p.2).map fun w => .f64 w) (v# 5) (v# 0) (v# 0) (v# 3) (v# 2) (v# 1)

/-- `expF`, on `[s, m, N, x, …]`. -/
def expIR (nT : String) (fma y : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "r = sqrt(n^2 - x^2), u = 1/r, g = n^2*u^3") <|
  .let_ "r" (.sqrt64 (.neg64 (v# 0))) <|
  .let_ "u" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "g" (.mul64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 0) (v# 0))) <|
  -- [g, u, r, s, m, N, x, …]
  .note (.rem "eta = n*log((n + r)/x) - r; from 200 on, J_n underflows and Y_n overflows") <|
  .let_ "l" (.let_ "q" (.div64 (.add64 (v# 5) (v# 2)) (v# 6)) (lgIR fma)) <|
  .let_ "e" (maIR fma (v# 6) (v# 0) (.neg64 (v# 3))) <|
  .let_ "eta" (.ite (.lt64 (v# 0) (.f64 0x4069000000000000)) (v# 0) (.f64 0x4069000000000000)) <|
  -- [eta, e, l, g, u, r, s, m, N, x, …]
  .note (.rem "the polynomial in u and g") <|
  .let_ "p" (.let_ "ui" (v# 4) (.let_ "gi" (v# 4) (ePIR nT fma y))) <|
  .let_ "a" (.mul64 (.f64 (if y then 0xbfe9884533d43651 else 0x3fd9884533d43651)) (.sqrt64 (v# 5))) <|
  .let_ "ex" (.let_ "h" (if y then v# 2 else .neg64 (v# 2)) (Mathri.Exp.expEIR T512)) <|
  .mul64 (.mul64 (v# 1) (v# 2)) (v# 0)

theorem e2IR_eval (fma : Bool) {k : ℕ} (hk : k ≤ 3) {Γ : List Ty} (R : List (List (Exp Γ .f64))) (u u2 u4 t t2 t4 : Exp Γ .f64)
    (ρ : Env Γ) (rd : ℕ → Binary32) (h2 : u2.evalM .nearest rd ρ = u.evalM .nearest rd ρ * u.evalM .nearest rd ρ)
    (h4 : k ≤ 2 ∨ u4.evalM .nearest rd ρ = u2.evalM .nearest rd ρ * u2.evalM .nearest rd ρ)
    (k2 : t2.evalM .nearest rd ρ = t.evalM .nearest rd ρ * t.evalM .nearest rd ρ)
    (k4 : t4.evalM .nearest rd ρ = t2.evalM .nearest rd ρ * t2.evalM .nearest rd ρ) :
    (e2IR fma k R u u2 u4 t t2 t4).evalM .nearest rd ρ =
      e2F fma k (R.map fun l => l.map fun e => e.evalM .nearest rd ρ) (u.evalM .nearest rd ρ) (t.evalM .nearest rd ρ) := by
  unfold e2IR e2F
  rw [estIR_evalM, List.map_map, List.map_map]
  rw [est_congr fma (Q := pw5 (u.evalM .nearest rd ρ)) k _ fun j hj => by
    rw [sel5_eval]
    have : j < 3 := by omega
    interval_cases j
    · rfl
    · simp only [sel5, h2, pw5]
    · rcases h4 with h4 | h4
      · omega
      · simp only [sel5, h4, h2, pw5]]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  rw [Function.comp_apply, Function.comp_apply, estIR_evalM]
  exact est_congr fma 3 _ fun j hj => by
    rw [sel5_eval, k4, k2]
    interval_cases j <;> rfl

theorem ePIR_eval (nT : String) (fma y : Bool) {Γ : List Ty} (g u : Binary64) (ρ : Env Γ) :
    (ePIR nT fma y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons g (.cons u ρ)) = eP fma y u g := by
  cases y
  · simp only [ePIR, eP, Bool.false_eq_true, ite_false, Exp.evalM]
    rw [e2IR_eval, List.map_map]
    · simp only [Exp.evalM, Env.get, maIR_evalM]
      rw [rJ]
      congr 1
    · norm_num
    · simp only [Exp.evalM, Env.get]; rfl
    · exact .inl le_rfl
    · simp only [Exp.evalM, Env.get]; rfl
    · simp only [Exp.evalM, Env.get]; rfl
  · simp only [ePIR, eP, ite_true, Exp.evalM]
    rw [e2IR_eval, List.map_map]
    · simp only [Exp.evalM, Env.get, maIR_evalM, mgIR, rY]
      congr 1
    · norm_num
    · simp only [Exp.evalM, Env.get]; rfl
    · simp only [Exp.evalM, Env.get]; exact .inr rfl
    · simp only [Exp.evalM, Env.get]; rfl
    · simp only [Exp.evalM, Env.get]; rfl

theorem expIR_eval (nT : String) (fma y : Bool) {Γ : List Ty} (x N m s : Binary64) (ρ : Env Γ) :
    (expIR nT fma y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons m (.cons N (.cons x ρ)))) = expF fma y x N m s := by
  simp only [expIR, Exp.evalM, Env.get, maIR_evalM, lgIR_eval, ePIR_eval, Mathri.Exp.expEIR_evalM, decide_eq_true_eq]
  cases y <;> rfl

end Mathri.Special.BesselN.F32
