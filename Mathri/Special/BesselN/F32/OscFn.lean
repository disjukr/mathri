/-
The binary32 `J_n` and `Y_n` where they oscillate, `x > n` with `r = √(x² - n²) ≥ 8` and `r³ ≥ 10·n²` (`tstF`), in binary64, with FMA or
without. With `u = 1/r`, `g = n²·u³`

    f = √(2u/π)·(P(u, g)·cos(π·s) - Q(u, g)·sin(π·s)),   π·s = r - n·arctan(r/n) - π/4   (less π/2 for Y_n).

`P` and `Q` are polynomials on `4 × 4` cells (`p2F`; `OscData.NP`, `NQ`). The phase, in half turns, has two forms, and with
`a(t) = arctan t = t + t³·b(t²)` one polynomial `b` serves both (`sF`):

* `3r² < n²`: `-(r·t²·b)/π - 1/4`, `t = r/n`; here the phase may be small while `n` is large, and `n` times an error of `b` would be too much;
* else `(x - n·π/2) + n·(2·arctan t - t)`, `t = n/(x + r)`: the first part modulo 2 from the bits of `x/(2π)` (`phU`), the second as
  `n·t·(1 + 2t²·b)`.

Nothing branches: the form is chosen by selects. The error bound is in `Mathri.Special.BesselN.F32.OscSpec`.
-/
module

public import Mathri.Special.BesselN.F32.Rows
public import Mathri.Special.BesselN.F32.PhaseIR
public import Mathri.Special.BesselN.F32.OscData
public import Mathri.Tgamma.F64.Red

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)

/-! ## The region -/

/-- `n` in binary64. -/
def nF (n : BitVec 32) : Binary64 := cvt64F (n.setWidth 64)

/-- `x² - n²`, from `n` in binary64. -/
def s2F (x N : Binary64) : Binary64 := (x - N) * (x + N)

/-- Whether `s = x² - n²` is in the oscillating region, `s ≥ 64` and `s³ ≥ 100·n⁴`; `m = n²`. -/
def tstF (s m : Binary64) : Bool :=
  if s < f64w 0x4050000000000000 then false else if s * s * s < f64w 0x4059000000000000 * (m * m) then false else true

/-- `s2F`, on `[N, x, …]`. -/
def s2IR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := .mul64 (.sub64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))

/-- `tstF`, on `[s, m, …]`, by selects: one branch. -/
def tstIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .let_ "s3" (.mul64 (.mul64 (v# 0) (v# 0)) (v# 0)) <|
  .let_ "lim" (.mul64 (.f64 0x4059000000000000) (.mul64 (v# 2) (v# 2))) <|
  .let_ "far" (.ite (.lt64 (v# 1) (v# 0)) (.word 0#32) (.word 1#32)) <|
  .eq (.ite (.lt64 (v# 3) (.f64 0x4050000000000000)) (.word 0#32) (v# 0)) (.word 1#32)

theorem s2IR_eval {Γ : List Ty} (N x : Binary64) (ρ : Env Γ) :
    (s2IR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons N (.cons x ρ)) = s2F x N := by
  simp only [s2IR, Exp.evalM, Env.get]; rfl

set_option maxRecDepth 2000 in
theorem tstIR_eval {Γ : List Ty} (s m : Binary64) (ρ : Env Γ) :
    (tstIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons m ρ)) = tstF s m := by
  simp only [tstIR, Exp.evalM, Env.get, decide_eq_true_eq, tstF, f64w]
  split_ifs <;> first | rfl | contradiction

/-! ## The model -/

/-- `a + 1.5·2^52`: the nearest integer, in the low bits. -/
def mgF (a : Binary64) : Binary64 := a + f64w wMagic

/-- `32·u - 1/2` or `4000/101·g - 1/2`: nearest to the number of the cell. -/
def cuF (fma : Bool) (u : Binary64) : Binary64 := maM .nearest fma u (f64w 0x403fffffffffffff) (f64w 0xbfe0000000000000)
def cgF (fma : Bool) (g : Binary64) : Binary64 := maM .nearest fma g (f64w 0x4043cd4e930288df) (f64w 0xbfe0000000000000)

/-- The place in the cell, from `-1` to `1`. -/
def plF (a : Binary64) : Binary64 := (a - (mgF a - f64w wMagic)) + (a - (mgF a - f64w wMagic))

/-- The start of the cell in the table. -/
def ixF (a b : Binary64) : BitVec 32 :=
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 <<< 2 +
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF b))).setWidth 32) <<< 4) &&& 0xf0#32

/-- The entries `r + a, …, r + a + k - 1`. -/
def rowF (T : List (BitVec 64)) (r : BitVec 32) (a k : ℕ) : List Binary64 := (List.range k).map fun j => rwF T r (a + j)

/-- `P` or `Q` in the cell `r` at `t` and `s`. -/
def p2F (fma : Bool) (T : List (BitVec 64)) (r : BitVec 32) (t s : Binary64) : Binary64 :=
  est .nearest fma (pw5 t) 2 [est .nearest fma (pw5 s) 3 (rowF T r 0 5), est .nearest fma (pw5 s) 3 (rowF T r 5 5),
    est .nearest fma (pw5 s) 2 (rowF T r 10 4), est .nearest fma (pw5 s) 1 (rowF T r 14 2)]

/-- A polynomial with the words `W`. -/
def poF (fma : Bool) (k : ℕ) (W : List ℕ) (t : Binary64) : Binary64 := est .nearest fma (pw5 t) k (fls W)

/-- The phase in half turns: `c` for the form `3r² < n²`, `y = n·t` or `r·…`, `F` the part from the bits. -/
def sF (fma c : Bool) (y w F : Binary64) : Binary64 :=
  let k := y * (if c then f64w 0xbfd45f306dc9c883 else f64w 0x3fe45f306dc9c883)
  maM .nearest fma (k * w) (poF fma 4 OscData.atW w) (maM .nearest fma k (if c then f64w 0 else f64w 0x3fe0000000000000) F)

/-- The amplitude with the sign `(-1)^k`, `z` the word of `k + 1.5·2^52`. -/
def ampF (u z : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sqrt (f64w 0x3fe45f306dc9c883 * u))) ^^^
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) <<< 63)).toNat

/-- `(p·cos(π·h) - q·sin(π·h))·a`, `h = s` less the nearest integer. -/
def rotF (fma : Bool) (p q u s : Binary64) : Binary64 :=
  let h := s - (mgF s - f64w wMagic)
  maM .nearest fma p (poF fma 3 OscData.coW (h * h)) (-(q * h * poF fma 3 OscData.siW (h * h))) * ampF u (mgF s)

/-- **The program**: `J_n x`, or `Y_n x` for `y`; `ux` is the word of the binary32 `x > 0`, `N` is `n`, `m = n²`, `s = x² - n²`. -/
def oscF (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) (x N m s : Binary64) (ux n : BitVec 32) : Binary64 :=
  let r := ExecFloat.Binary.sqrt s
  let u := f64w 0x3ff0000000000000 / r
  let g := m * u * (u * u)
  let c := decide (f64w 0x4008000000000000 * s < m)
  let t := (if c then r else N) / (if c then N else x + r)
  let F := phF (if c then phD y else phU HI MID y ux n)
  let a := cuF fma u
  let b := cgF fma g
  rotF fma (p2F fma OscData.NP (ixF a b) (plF a) (plF b)) (p2F fma OscData.NQ (ixF a b) (plF a) (plF b)) u (sF fma c (N * t) (t * t) F)

/-! ## The program as a term -/

/-- `rowF`. -/
def rowIR (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (a k : ℕ) : List (Exp Γ .f64) :=
  (List.range k).map fun j => rwIR nm T r (a + j)

/-- `p2F`, from the powers of the arguments. -/
def p2IR (fma : Bool) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (t t2 s s2 s4 : Exp Γ .f64) : Exp Γ .f64 :=
  estIR fma (sel5 t t2 t2 t2 t2) 2 [estIR fma (sel5 s s2 s4 s4 s4) 3 (rowIR nm T r 0 5), estIR fma (sel5 s s2 s4 s4 s4) 3 (rowIR nm T r 5 5),
    estIR fma (sel5 s s2 s4 s4 s4) 2 (rowIR nm T r 10 4), estIR fma (sel5 s s2 s4 s4 s4) 1 (rowIR nm T r 14 2)]

/-- `poF`, on `[t, …]`, for at most 16 coefficients. -/
def poIR (fma : Bool) (k : ℕ) (W : List ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  if k ≤ 3 then estIR fma (sel5 (v# 2) (v# 1) (v# 0) (v# 0) (v# 0)) k (W.map fun w => .f64 w) else
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  estIR fma (sel5 (v# 3) (v# 2) (v# 1) (v# 0) (v# 0)) k (W.map fun w => .f64 w)

/-- `mgF`. -/
def mgIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 := .add64 a (.f64 wMagic)

/-- `rotF`, on `[s, q, p, u, …]`. -/
def rotIR (fma : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "ks" (mgIR (v# 0)) <|
  .let_ "h" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  -- [z, h, ks, s, q, p, u, …]
  .let_ "co" (.let_ "t" (v# 0) (poIR fma 3 OscData.coW)) <|
  .let_ "si" (.let_ "t" (v# 1) (poIR fma 3 OscData.siW)) <|
  .note (.rem "the amplitude, with the sign of the half turn") <|
  .let_ "a" (.ofBits64 (.xor (.bits64 (.sqrt64 (.mul64 (.f64 0x3fe45f306dc9c883) (v# 8)))) (.shl (.bits64 (v# 4)) 63))) <|
  .mul64 (maIR fma (v# 8) (v# 2) (.neg64 (.mul64 (.mul64 (v# 7) (v# 4)) (v# 1)))) (v# 0)

/-- `sF`, on `[c, F, w, y, …]`. -/
def sIR (fma : Bool) {Γ : List Ty} : Exp (.bool :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "kc" (.ite (v# 0) (.f64 0xbfd45f306dc9c883) (.f64 0x3fe45f306dc9c883)) <|
  .let_ "hc" (.ite (v# 1) (.f64 0) (.f64 0x3fe0000000000000)) <|
  .let_ "k" (.mul64 (v# 5) (v# 1)) <|
  .let_ "b" (.let_ "t" (v# 5) (poIR fma 4 OscData.atW)) <|
  maIR fma (.mul64 (v# 1) (v# 6)) (v# 0) (maIR fma (v# 1) (v# 2) (v# 5))

/-- `oscF`, on `[s, m, N, x, ux, n, …]`; `nH`, `nM`, `nP`, `nQ` … are the names of the tables. -/
def oscIR (nP nQ : String) (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "r = sqrt(x^2 - n^2), u = 1/r, g = n^2*u^3") <|
  .let_ "r" (.sqrt64 (v# 0)) <|
  .let_ "u" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "g" (.mul64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 0) (v# 0))) <|
  -- [g, u, r, s, m, N, x, ux, n, …]
  .note (.rem "the phase in half turns: from t = r/n if 3*r^2 < n^2, else from t = n/(x + r) and x/(2*pi)") <|
  .let_ "c" (.lt64 (.mul64 (.f64 0x4008000000000000) (v# 3)) (v# 4)) <|
  .let_ "xr" (.add64 (v# 7) (v# 3)) <|
  .let_ "tn" (.ite (v# 1) (v# 4) (v# 7)) <|
  .let_ "td" (.ite (v# 2) (v# 8) (v# 1)) <|
  .let_ "t" (.div64 (v# 1) (v# 0)) <|
  -- [t, td, tn, xr, c, g, u, r, s, m, N, x, ux, n, …]
  .let_ "y" (.mul64 (v# 10) (v# 0)) <|
  .let_ "w" (.mul64 (v# 1) (v# 1)) <|
  .let_ "U0" (.let_ "k" (v# 14) (.let_ "j" (v# 16) (phUIR HI MID y))) <|
  .let_ "U" (.ite (v# 7) (.word (phD y)) (v# 0)) <|
  .let_ "F" phFIR <|
  .let_ "cc" (v# 9) <|
  -- [cc, F, U, U0, w, y, t, td, tn, xr, c, g, u, …]
  .let_ "ph" (.let_ "y" (v# 5) (.let_ "w" (v# 5) (.let_ "F" (v# 3) (.let_ "c" (v# 3) (sIR fma))))) <|
  -- [ph, cc, F, U, U0, w, y, t, td, tn, xr, c, g, u, …]
  .note (.rem "the cell and the place in it") <|
  .let_ "a" (maIR fma (v# 13) (.f64 0x403fffffffffffff) (.f64 0xbfe0000000000000)) <|
  .let_ "b" (maIR fma (v# 13) (.f64 0x4043cd4e930288df) (.f64 0xbfe0000000000000)) <|
  .let_ "ma" (mgIR (v# 1)) <|
  .let_ "mb" (mgIR (v# 1)) <|
  .let_ "i" (.and (.shl (.iadd (.shl (.trunc (.bits64 (v# 1))) 2) (.trunc (.bits64 (v# 0)))) 4) (.word 0xf0#32)) <|
  .let_ "da" (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wMagic))) <|
  .let_ "db" (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wMagic))) <|
  .let_ "ta" (.add64 (v# 1) (v# 1)) <|
  .let_ "tb" (.add64 (v# 1) (v# 1)) <|
  .let_ "ta2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "tb2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "tb4" (.mul64 (v# 0) (v# 0)) <|
  -- [tb4, tb2, ta2, tb, ta, db, da, i, mb, ma, b, a, ph, …, u]
  .let_ "u1" (v# 25) <|
  .let_ "p" (p2IR fma nP OscData.NP (v# 8) (v# 5) (v# 3) (v# 4) (v# 2) (v# 1)) <|
  .let_ "q" (p2IR fma nQ OscData.NQ (v# 9) (v# 6) (v# 4) (v# 5) (v# 3) (v# 2)) <|
  .let_ "s1" (v# 15) <|
  rotIR fma

theorem sel5_eval {Γ : List Ty} (a b c d e : Exp Γ .f64) (ρ : Env Γ) (rd : ℕ → Binary32) (j : ℕ) :
    (sel5 a b c d e j).evalM .nearest rd ρ = sel5 (a.evalM .nearest rd ρ) (b.evalM .nearest rd ρ) (c.evalM .nearest rd ρ)
      (d.evalM .nearest rd ρ) (e.evalM .nearest rd ρ) j := by
  rcases j with _ | _ | _ | _ | j <;> rfl

theorem est_congr (fma : Bool) {P Q : ℕ → Binary64} : ∀ (k : ℕ) (cs : List Binary64), (∀ j < k, P j = Q j) →
    est .nearest fma P k cs = est .nearest fma Q k cs
  | 0, _, _ => rfl
  | k + 1, cs, h => by
    have ih := fun cs => est_congr fma k cs fun j hj => h j (by omega)
    unfold est
    rw [ih, ih, ih, h k (by omega)]

theorem rowIR_eval (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (a k : ℕ) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (rowIR nm T r a k).map (fun e => e.evalM .nearest rd ρ) = rowF T (r.evalM .nearest rd ρ) a k := by
  rw [rowIR, List.map_map]; rfl

theorem p2IR_eval (fma : Bool) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (t t2 s s2 s4 : Exp Γ .f64)
    (ρ : Env Γ) (rd : ℕ → Binary32) (h1 : t2.evalM .nearest rd ρ = t.evalM .nearest rd ρ * t.evalM .nearest rd ρ)
    (h2 : s2.evalM .nearest rd ρ = s.evalM .nearest rd ρ * s.evalM .nearest rd ρ)
    (h4 : s4.evalM .nearest rd ρ = s2.evalM .nearest rd ρ * s2.evalM .nearest rd ρ) :
    (p2IR fma nm T r t t2 s s2 s4).evalM .nearest rd ρ =
      p2F fma T (r.evalM .nearest rd ρ) (t.evalM .nearest rd ρ) (s.evalM .nearest rd ρ) := by
  have e : ∀ k ≤ 3, ∀ cs, est .nearest fma (fun j => (sel5 s s2 s4 s4 s4 j).evalM .nearest rd ρ) k cs =
      est .nearest fma (pw5 (s.evalM .nearest rd ρ)) k cs := fun k hk cs => est_congr fma k cs fun j hj => by
    rw [sel5_eval, h4, h2]
    have : j < 3 := by omega
    interval_cases j <;> rfl
  have e' : ∀ cs, est .nearest fma (fun j => (sel5 t t2 t2 t2 t2 j).evalM .nearest rd ρ) 2 cs =
      est .nearest fma (pw5 (t.evalM .nearest rd ρ)) 2 cs := fun cs => est_congr fma 2 cs fun j hj => by
    rw [sel5_eval, h1]
    interval_cases j <;> rfl
  unfold p2IR p2F
  rw [estIR_evalM, e']
  simp only [List.map_cons, List.map_nil]
  rw [estIR_evalM, estIR_evalM, estIR_evalM, estIR_evalM, rowIR_eval, rowIR_eval, rowIR_eval, rowIR_eval, e 3 le_rfl, e 3 le_rfl,
    e 2 (by norm_num), e 1 (by norm_num)]

theorem f64_map {Γ : List Ty} (W : List ℕ) (ρ : Env Γ) (rd : ℕ → Binary32) :
    ((W.map fun w => (Exp.f64 w : Exp Γ .f64)).map fun e => e.evalM .nearest rd ρ) = fls W := by
  rw [List.map_map]; rfl

theorem poIR_eval (fma : Bool) {k : ℕ} (hk : k ≤ 4) (W : List ℕ) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) (rd : ℕ → Binary32) :
    (poIR fma k W).evalM .nearest rd (.cons t ρ) = poF fma k W t := by
  unfold poIR poF
  split_ifs with h
  · simp only [Exp.evalM, Env.get]
    rw [estIR_evalM, f64_map]
    exact est_congr fma k _ fun j hj => by
      rw [sel5_eval]
      have : j < 3 := by omega
      interval_cases j <;> rfl
  · simp only [Exp.evalM, Env.get]
    rw [estIR_evalM, f64_map]
    exact est_congr fma k _ fun j hj => by
      rw [sel5_eval]
      have : j < 4 := by omega
      interval_cases j <;> rfl

theorem rotIR_eval (fma : Bool) {Γ : List Ty} (s q p u : Binary64) (ρ : Env Γ) :
    (rotIR fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons q (.cons p (.cons u ρ)))) = rotF fma p q u s := by
  simp only [rotIR, mgIR, Exp.evalM, Env.get, maIR_evalM, poIR_eval fma (by norm_num : 3 ≤ 4)]; rfl

theorem sIR_eval (fma : Bool) {Γ : List Ty} (c : Bool) (F w y : Binary64) (ρ : Env Γ) :
    (sIR fma).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons c (.cons F (.cons w (.cons y ρ)))) = sF fma c y w F := by
  simp only [sIR, Exp.evalM, Env.get, maIR_evalM, poIR_eval fma le_rfl]; rfl

theorem oscIR_eval (nP nQ : String) (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) {Γ : List Ty} (x N m s : Binary64)
    (ux n : BitVec 32) (ρ : Env Γ) :
    (oscIR nP nQ fma HI MID y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons s (.cons m (.cons N (.cons x (.cons ux (.cons n ρ)))))) = oscF fma HI MID y x N m s ux n := by
  simp only [oscIR, mgIR, Exp.evalM, Env.get, maIR_evalM, phUIR_eval, phFIR_eval, sIR_eval, rotIR_eval]
  rw [p2IR_eval _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl, p2IR_eval _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl]
  rfl

end Mathri.Special.BesselN.F32
