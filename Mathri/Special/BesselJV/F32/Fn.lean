/-
The binary32 `jv` and `yv` as MathriIR programs and their Lean model, in binary64, with `a = |v| ≤ 2^24` and `d = x² - a²`:

* `osV`, for `d ≥ 34` and `d³ ≥ 25·a⁴`: with `u = 1/√d`, `g = a²u³`, `J_v` or `Y_v` is `√(2u/π)·(P(u, g)·cos θ - Q(u, g)·sin θ)`;
* `smV`, for `a < 6` (then `x < 8.4`): `J_a = (x/2)^a·G(a, x²/4)` and
  `Y_a = H(a, x²/4)/(x/2)^a - J_a·cot(πμ)·((x/2)^(-2μ) - 1)`, `μ` being `a` less the nearest integer;
* `exV`, for `d < 0` and `(-d)³ ≥ 4·a⁴`: with `r = √(-d)`, `u = 1/r`, `g = a²u³`, `E = a·log((a + r)/x) - r`,
  `J_a = √(u/2π)·e^(-E)·P(u, g)`, `Y_a = -√(2u/π)·e^E·P'(u, g)`;
* `trV`, between them: with `c = a^(-1/3)`, `S = d·c⁴`, `J_a` and `Y_a` are `c` times polynomials in `S` and `c²`.

The polynomials are in cells (`Mathri.Special.BesselJV.F32.Data`). For `v < 0` the last three have
`J_v = cos(πa)·J_a - sin(πa)·Y_a`, `Y_v = sin(πa)·J_a + cos(πa)·Y_a`.
-/
module

public import Mathri.Special.BesselV.F32.Fn
public import Mathri.Special.BesselN.F32.TrnFn
public import Mathri.Special.BesselN.F32.PhaseIR
public import Mathri.Special.BesselJV.F32.CellE
public import Mathri.Special.BesselJV.F32.Tab
import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option maxRecDepth 4000

/-! ## The regions -/

/-- `d ≥ 33.9999` and `d³ ≥ 25.0001·m²`, `m = a²`. -/
def tsO (d m : Binary64) : Bool :=
  if d < f64w 0x4040fffcb923a29c then false else if d * d * d < f64w 0x403900068db8bac7 * (m * m) then false else true

/-- `d < 0` and `(-d)³ ≥ 4.0001·m²`. -/
def tsE (d m : Binary64) : Bool :=
  if d < f64w 0 then (if (-d) * d * d < f64w 0x4010001a36e2eb1c * (m * m) then false else true) else false

/-- `tsO`, on `[d, m, …]`, by selects: one branch. -/
def tsOIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .let_ "d3" (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0)) <|
  .let_ "lim" (.mul64 (.f64 0x403900068db8bac7) (.mul64 (v# 2) (v# 2))) <|
  .let_ "far" (.ite (.lt64 (v# 1) (v# 0)) (.word 0#32) (.word 1#32)) <|
  .eq (.ite (.lt64 (v# 3) (.f64 0x4040fffcb923a29c)) (.word 0#32) (v# 0)) (.word 1#32)

def tsEIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .let_ "d3" (.mul64 (.mul64 (.neg64 (v# 0)) (v# 0)) (v# 0)) <|
  .let_ "lim" (.mul64 (.f64 0x4010001a36e2eb1c) (.mul64 (v# 2) (v# 2))) <|
  .let_ "far" (.ite (.lt64 (v# 1) (v# 0)) (.word 0#32) (.word 1#32)) <|
  .eq (.ite (.lt64 (v# 3) (.f64 0)) (v# 0) (.word 0#32)) (.word 1#32)

theorem tsOIR_eval {Γ : List Ty} (d m : Binary64) (ρ : Env Γ) :
    (tsOIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons d (.cons m ρ)) = tsO d m := by
  simp only [tsOIR, Exp.evalM, Env.get, decide_eq_true_eq, tsO, f64w]
  split_ifs <;> first | rfl | contradiction

theorem tsEIR_eval {Γ : List Ty} (d m : Binary64) (ρ : Env Γ) :
    (tsEIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons d (.cons m ρ)) = tsE d m := by
  simp only [tsEIR, Exp.evalM, Env.get, decide_eq_true_eq, tsE, f64w]
  split_ifs <;> first | rfl | contradiction

/-! ## A polynomial of two places -/

/-- `cxF`, on `[t, u, r', r, …]`: the powers of both. -/
def pyIR (fma : Bool) (sp sq : List (ℕ × ℕ)) (kt ku : ℕ) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: .u32 :: Γ) .f64 :=
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "u16" (.mul64 (v# 0) (v# 0)) <|
  -- [u16, u8, u4, u2, t8, t4, t2, t, u, r', r, …]
  cxIR fma sp sq kt ku nm T (v# 10) (v# 9) ⟨v# 7, v# 6, v# 5, v# 4, v# 4⟩ ⟨v# 8, v# 3, v# 2, v# 1, v# 0⟩

theorem pyIR_eval (fma : Bool) (sp sq : List (ℕ × ℕ)) {kt ku : ℕ} (hkt : kt ≤ 4) (hku : ku ≤ 5) (nm : String) (T : List (BitVec 64)) {Γ : List Ty}
    (t u : Binary64) (r r' : BitVec 32) (ρ : Env Γ) :
    (pyIR fma sp sq kt ku nm T).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons u (.cons r' (.cons r ρ)))) =
      cxF fma sp sq kt ku T r r' t u := by
  simp only [pyIR, Exp.evalM, Env.get]
  rw [cxIR_eval]
  · rfl
  · intro j hj
    have : j < 4 := by omega
    interval_cases j <;> rfl
  · intro j hj
    have : j < 5 := by omega
    interval_cases j <;> rfl

/-! ## The oscillating region -/

/-- What the phase has besides, in half turns and less an even number of them: `b` (0 or `a`) or `-v/2`. -/
def ohF (c : Bool) (b v : Binary64) : Binary64 :=
  let h := if c then b else v * f64w 0xbfe0000000000000
  let k := mgF (h * f64w 0x3fe0000000000000) - f64w wMagic
  h - (k + k)

/-- **`d ≥ 34`, `d³ ≥ 25·a⁴`**: `J_v x`, or `Y_v x` for `y`; `b = a` for `v < 0` and 0 otherwise, `ux` the word of `x`. -/
def osV (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) (b v a x d m : Binary64) (ux : BitVec 32) : Binary64 :=
  let r := ExecFloat.Binary.sqrt d
  let u := f64w 0x3ff0000000000000 / r
  let g := m * u * (u * u)
  let c := decide (f64w 0x4008000000000000 * d < m)
  let t := (if c then r else a) / (if c then a else x + r)
  let F := phF (if c then phD y else phU HI MID y ux 0#32) + ohF c b v
  let tu := maM .nearest fma u (f64w 0x40273a92e1600984) (f64w 0xbff0000000000000)
  let tg := maM .nearest fma g (f64w 0x4023e68701460cbc) (f64w 0xbff0000000000000)
  rotF fma (cxF fma spP [] 3 4 Data.TT 768#32 0#32 tu tg) (cxF fma spQ [] 3 4 Data.TT 827#32 0#32 tu tg) u (sF fma c (a * t) (t * t) F)

/-- `osV`, on `[d, m, x, a, v, b, ux, …]`. -/
def osIR (nT : String) (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "far right: r = sqrt(x^2 - a^2), u = 1/r, g = a^2*u^3") <|
  .let_ "r" (.sqrt64 (v# 0)) <|
  .let_ "u" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "g" (.mul64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 0) (v# 0))) <|
  -- [g, u, r, d, m, x, a, v, b, ux, …]
  .note (.rem "the phase in half turns: from t = r/a if 3*r^2 < a^2, else from t = a/(x + r) and x/(2*pi)") <|
  .let_ "c" (.lt64 (.mul64 (.f64 0x4008000000000000) (v# 3)) (v# 4)) <|
  .let_ "xr" (.add64 (v# 6) (v# 3)) <|
  .let_ "tn" (.ite (v# 1) (v# 4) (v# 8)) <|
  .let_ "td" (.ite (v# 2) (v# 9) (v# 1)) <|
  .let_ "t" (.div64 (v# 1) (v# 0)) <|
  -- [t, td, tn, xr, c, g, u, r, d, m, x, a, v, b, ux, …]
  .let_ "y" (.mul64 (v# 11) (v# 0)) <|
  .let_ "w" (.mul64 (v# 1) (v# 1)) <|
  .let_ "U0" (.let_ "k" (v# 16) (.let_ "j" (.word 0#32) (phUIR HI MID y))) <|
  .let_ "U" (.ite (v# 7) (.word (phD y)) (v# 0)) <|
  .let_ "F0" phFIR <|
  -- [F0, U, U0, w, y, t, td, tn, xr, c, g, u, r, d, m, x, a, v, b, ux, …]
  .note (.rem "the order's part of it, less an even number of half turns") <|
  .let_ "hv" (.mul64 (v# 17) (.f64 0xbfe0000000000000)) <|
  .let_ "h" (.ite (v# 10) (v# 19) (v# 0)) <|
  .let_ "kh" (.sub64 (mgIR (.mul64 (v# 0) (.f64 0x3fe0000000000000))) (.f64 wMagic)) <|
  .let_ "F" (.add64 (v# 3) (.sub64 (v# 1) (.add64 (v# 0) (v# 0)))) <|
  .let_ "cc" (v# 13) <|
  -- [cc, F, kh, h, hv, F0, U, U0, w, y, t, td, tn, xr, c, g, u, …]
  .let_ "ph" (.let_ "y1" (v# 9) (.let_ "w1" (v# 9) (.let_ "F1" (v# 3) (.let_ "c1" (v# 3) (sIR fma))))) <|
  -- [ph, cc, F, kh, h, hv, F0, U, U0, w, y, t, td, tn, xr, c, g, u, …]
  .let_ "tu" (maIR fma (v# 17) (.f64 0x40273a92e1600984) (.f64 0xbff0000000000000)) <|
  .let_ "tg" (maIR fma (v# 17) (.f64 0x4023e68701460cbc) (.f64 0xbff0000000000000)) <|
  .let_ "u1" (v# 19) <|
  -- [u1, tg, tu, ph, …]
  .let_ "p" (.let_ "i" (.word 768#32) (.let_ "i1" (.word 0#32) (.let_ "g1" (v# 3) (.let_ "t1" (v# 5) (pyIR fma spP [] 3 4 nT Data.TT))))) <|
  .let_ "q" (.let_ "i" (.word 827#32) (.let_ "i1" (.word 0#32) (.let_ "g1" (v# 4) (.let_ "t1" (v# 6) (pyIR fma spQ [] 3 4 nT Data.TT))))) <|
  .let_ "s" (v# 5) <|
  rotIR fma

theorem osIR_eval (nT : String) (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} (b v a x d m : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (osIR nT fma HI MID y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons m (.cons x (.cons a (.cons v (.cons b (.cons ux ρ))))))) = osV fma HI MID y b v a x d m ux := by
  simp only [osIR, mgIR, Exp.evalM, Env.get, maIR_evalM, phUIR_eval, phFIR_eval, sIR_eval, rotIR_eval,
    pyIR_eval fma spP [] (by norm_num : 3 ≤ 4) (by norm_num : 4 ≤ 5), pyIR_eval fma spQ [] (by norm_num : 3 ≤ 4) (by norm_num : 4 ≤ 5)]
  rfl

end Mathri.Special.BesselJV.F32
