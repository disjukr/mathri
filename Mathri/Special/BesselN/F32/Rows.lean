/-
The rows of the binary32 `J_n` and `Y_n`, `2 ≤ n ≤ 15`, where `x² - n²` is below 64 or small against `n^(4/3)`: with `y = x²` and
`t = 2y/Y - 1`,

    J_n = x^n·G(t),   Y_n = (2/π)·log(x)·x^n·G(t) + H(t)/x^n

in binary64, with FMA or without. The power is a product of selected squarings (`pwF`), `G` and `H` have 15 and 21 coefficients in
the table (`RowsData.T`), and nothing branches. `x^n` below `2^-200` counts as `2^-200` in `Y_n`, which overflows there.
-/
module

public import Mathri.Special.BesselK.F32.Small

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats

/-! ## The model -/

/-- `1` or `a`. -/
def selF (m : BitVec 32) (a : Binary64) : Binary64 := if m = 0#32 then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else a

/-- `x^n` for `n < 16`, `y = x²`. -/
def pwF (n : BitVec 32) (x y : Binary64) : Binary64 :=
  let y2 := y * y
  let y4 := y2 * y2
  selF (n &&& 1#32) x * selF (n &&& 2#32) y * (selF (n &&& 4#32) y2 * selF (n &&& 8#32) y4)

/-- `t = y·K - 1`. -/
def tF (fma : Bool) (y K : Binary64) : Binary64 := maM .nearest fma y K (ExecFloat.Binary.ofNatBits 0xbff0000000000000)

/-- The powers `t^(2^j)`, `j < 5`. -/
def pw5 (t : Binary64) : ℕ → Binary64
  | 0 => t
  | 1 => t * t
  | 2 => t * t * (t * t)
  | 3 => t * t * (t * t) * (t * t * (t * t))
  | _ => t * t * (t * t) * (t * t * (t * t)) * (t * t * (t * t) * (t * t * (t * t)))

/-- The polynomials `G` and `H` of the row `i` at `t`. -/
def rowG (fma : Bool) (T : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 :=
  est .nearest fma (pw5 t) 4 ((List.range 15).map fun k => rwF T (36#32 * i) k)

def rowH (fma : Bool) (T : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 :=
  est .nearest fma (pw5 t) 5 ((List.range 21).map fun k => rwF T (36#32 * i) (k + 15))

/-- `J_n x`, `n = i + 2`, `x > 0`. -/
def rowJ (fma : Bool) (T S : List (BitVec 64)) (i : BitVec 32) (x : Binary64) : Binary64 :=
  pwF (i + 2#32) x (x * x) * rowG fma T i (tF fma (x * x) (rwF S i 0))

/-- `a`, but at least `2^-200`. -/
def atL (a : Binary64) : Binary64 :=
  if a < (ExecFloat.Binary.ofNatBits 0x3370000000000000 : Binary64) then ExecFloat.Binary.ofNatBits 0x3370000000000000 else a

/-- `Y_n x` from `q ≈ x^n`, `g ≈ G`, `h ≈ H`. -/
def yV (fma : Bool) (x q g h : Binary64) : Binary64 :=
  maM .nearest fma (lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883) (q * g) (h / q)

/-- `Y_n x`, `n = i + 2`, `x > 0`. -/
def rowY (fma : Bool) (T S : List (BitVec 64)) (i : BitVec 32) (x : Binary64) : Binary64 :=
  let t := tF fma (x * x) (rwF S i 0)
  yV fma x (atL (pwF (i + 2#32) x (x * x))) (rowG fma T i t) (rowH fma T i t)

/-! ## The programs -/

/-- The powers `t^(2^j)` for `estIR`. -/
def sel5 {α : Type} (a b c d e : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

/-- `selF`. -/
def selIR {Γ : List Ty} (n : Exp Γ .u32) (b : BitVec 32) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.eq (.and n (.word b)) (.word 0#32)) (.f64 0x3ff0000000000000) a

/-- `pwF`, on `[n, y, i, x, …]`. -/
def pwIR {Γ : List Ty} : Exp (.u32 :: .f64 :: .u32 :: .f64 :: Γ) .f64 :=
  .let_ "y2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "y4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "p1" (selIR (v# 2) 1#32 (v# 5)) <|
  .let_ "p2" (selIR (v# 3) 2#32 (v# 4)) <|
  .let_ "p4" (selIR (v# 4) 4#32 (v# 3)) <|
  .let_ "p8" (selIR (v# 5) 8#32 (v# 3)) <|
  .mul64 (.mul64 (v# 3) (v# 2)) (.mul64 (v# 1) (v# 0))

/-- `rowJ`, on `[i, x, …]`; `nm` and `nmS` are the names of the tables. -/
def rowJIR (nm nmS : String) (fma : Bool) (T S : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "J_n(x) = x^n*G(t), t = 2*x^2/Y - 1, for the order n = i + 2") <|
  .let_ "y" (.mul64 (v# 1) (v# 1)) <|
  .let_ "n" (.iadd (v# 1) (.word 2#32)) <|
  .let_ "xn" pwIR <|
  -- [t, xn, n, y, i, x, …]
  .let_ "t" (maIR fma (v# 2) (rwIR nmS S (v# 3) 0) (.f64 0xbff0000000000000)) <|
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  -- [r, t8, t4, t2, t, xn, n, y, i, x, …]
  .let_ "r" (.imul (.word 36#32) (v# 7)) <|
  .mul64 (v# 5) (estIR fma (sel5 (v# 4) (v# 3) (v# 2) (v# 1) (v# 1)) 4 ((List.range 15).map fun k => rwIR nm T (v# 0) k))

/-- `rowY`, on `[i, x, …]`. -/
def rowYIR (nm nmS : String) (fma : Bool) (T S : List (BitVec 64)) {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "Y_n(x) = 2/pi*log(x)*x^n*G(t) + H(t)/x^n, t = 2*x^2/Y - 1, for the order n = i + 2") <|
  .let_ "y" (.mul64 (v# 1) (v# 1)) <|
  .let_ "n" (.iadd (v# 1) (.word 2#32)) <|
  .let_ "xn" pwIR <|
  -- [t, xn, n, y, i, x, …]
  .let_ "t" (maIR fma (v# 2) (rwIR nmS S (v# 3) 0) (.f64 0xbff0000000000000)) <|
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t16" (.mul64 (v# 0) (v# 0)) <|
  -- [r, t16, t8, t4, t2, t, xn, n, y, i, x, …]
  .let_ "r" (.imul (.word 36#32) (v# 8)) <|
  .let_ "g" (estIR fma (sel5 (v# 5) (v# 4) (v# 3) (v# 2) (v# 1)) 4 ((List.range 15).map fun k => rwIR nm T (v# 0) k)) <|
  .let_ "h" (estIR fma (sel5 (v# 6) (v# 5) (v# 4) (v# 3) (v# 2)) 5
    ((List.range 21).map fun k => rwIR nm T (v# 1) (k + 15))) <|
  .note (.rem "below 2^-200, Y_n overflows anyway") <|
  -- [q, h, g, r, t16, t8, t4, t2, t, xn, n, y, i, x, …]
  .let_ "q" (.ite (.lt64 (v# 8) (.f64 0x3370000000000000)) (.f64 0x3370000000000000) (v# 8)) <|
  .let_ "l" (.mul64 (.let_ "xl" (v# 13) (lgIR fma)) (.f64 0x3fe45f306dc9c883)) <|
  .let_ "d" (.div64 (v# 2) (v# 1)) <|
  maIR fma (v# 1) (.mul64 (v# 2) (v# 4)) (v# 0)

theorem pwIR_eval {Γ : List Ty} (n i : BitVec 32) (y x : Binary64) (ρ : Env Γ) :
    (pwIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons y (.cons i (.cons x ρ)))) = pwF n x y := by
  simp only [pwIR, selIR, Exp.evalM, Env.get, pwF, selF, decide_eq_true_eq]; rfl

private theorem sel5_eval {Γ : List Ty} (a b c d e : Exp Γ .f64) (ρ : Env Γ) (rd : ℕ → Binary32) (j : ℕ) :
    (sel5 a b c d e j).evalM .nearest rd ρ = sel5 (a.evalM .nearest rd ρ) (b.evalM .nearest rd ρ) (c.evalM .nearest rd ρ)
      (d.evalM .nearest rd ρ) (e.evalM .nearest rd ρ) j := by
  rcases j with _ | _ | _ | _ | j <;> rfl

private theorem est_congr (fma : Bool) {P Q : ℕ → Binary64} : ∀ (k : ℕ) (cs : List Binary64), (∀ j < k, P j = Q j) →
    est .nearest fma P k cs = est .nearest fma Q k cs
  | 0, _, _ => rfl
  | k + 1, cs, h => by
    have ih := fun cs => est_congr fma k cs fun j hj => h j (by omega)
    unfold est
    rw [ih, ih, ih, h k (by omega)]

private theorem rwIR_eval (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (k : ℕ) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rwIR nm T r k).evalM .nearest rd ρ = rwF T (r.evalM .nearest rd ρ) k := rfl

theorem rowJIR_eval (nm nmS : String) (fma : Bool) (T S : List (BitVec 64)) {Γ : List Ty} (i : BitVec 32) (x : Binary64) (ρ : Env Γ) :
    (rowJIR nm nmS fma T S).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons x ρ)) = rowJ fma T S i x := by
  simp only [rowJIR, Exp.evalM, Env.get, pwIR_eval, maIR_evalM, estIR_evalM, List.map_map, sel5_eval, rwIR_eval]
  change _ = pwF (i + 2#32) x (x * x) * rowG fma T i (tF fma (x * x) (rwF S i 0))
  rw [show maM .nearest fma (ExecFloat.Binary.mul x x) (rwF S i 0) (ExecFloat.Binary.ofNatBits 0xbff0000000000000) =
    tF fma (x * x) (rwF S i 0) from rfl]
  generalize tF fma (x * x) (rwF S i 0) = t
  unfold rowG
  rw [est_congr fma (Q := pw5 t) 4 _ fun j hj => by interval_cases j <;> rfl]
  rfl

theorem rowYIR_eval (nm nmS : String) (fma : Bool) (T S : List (BitVec 64)) {Γ : List Ty} (i : BitVec 32) (x : Binary64) (ρ : Env Γ) :
    (rowYIR nm nmS fma T S).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons x ρ)) = rowY fma T S i x := by
  simp only [rowYIR, Exp.evalM, Env.get, pwIR_eval, maIR_evalM, estIR_evalM, List.map_map, sel5_eval, rwIR_eval, lgIR_eval,
    decide_eq_true_eq]
  change _ = yV fma x (atL (pwF (i + 2#32) x (x * x))) (rowG fma T i (tF fma (x * x) (rwF S i 0)))
    (rowH fma T i (tF fma (x * x) (rwF S i 0)))
  rw [show maM .nearest fma (ExecFloat.Binary.mul x x) (rwF S i 0) (ExecFloat.Binary.ofNatBits 0xbff0000000000000) =
    tF fma (x * x) (rwF S i 0) from rfl]
  generalize tF fma (x * x) (rwF S i 0) = t
  unfold rowG rowH
  rw [est_congr fma (Q := pw5 t) 4 _ fun j hj => by interval_cases j <;> rfl,
    est_congr fma (Q := pw5 t) 5 _ fun j hj => by interval_cases j <;> rfl]
  rfl

end Mathri.Special.BesselN.F32
