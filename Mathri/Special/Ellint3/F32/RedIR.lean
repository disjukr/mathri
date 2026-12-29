/-
`ellint_3f` from the sine and the cosine of the amplitude (`mainF`), and its program (`mainIR`).
-/
module

public import Mathri.Special.Ellint3.F32.CoreIR
public import Mathri.Special.Ellint3.F32.TauIR
public import Mathri.Special.Ellint3.F32.Main
public import Mathri.Special.Ellint1.F32.ShellIR
public import Mathri.Special.CompEllint3.F32.Fn

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats

variable {Γ : List Ty}

def corAt (b : Bool) (c q s2 m m1 N p Ks : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["c", "q", "s2", "m", "m1", "N", "p0", "Ks"])
    (if b then "ellint_3f_core" else "ellint_3f_nofma_core") .hot
    (.note (.rem "F(phi)/sin(phi) and X/(N sin(phi)^3), X the integral of N sin^2/((1 - N sin^2) Delta), from c = cos(phi), q = 1 - m s2,") <|
     .note (.rem "s2 = sin(phi)^2, m1 = 1 - m, p0 = 1 - N s2 and Ks = N (1 - N)(N - m) s2^3: three halvings of the angle, in Carlson's form,") <|
     .note (.rem "and series about the means.") <| corIR b)
    (.tcons c (.tcons q (.tcons s2 (.tcons m (.tcons m1 (.tcons N (.tcons p (.tcons Ks .tnil))))))))

theorem corAt_eval (pool : ℕ → Binary32) (b : Bool) (c q s2 m m1 N p Ks : Exp Γ .f64) (ρ : Env Γ) :
    (corAt b c q s2 m m1 N p Ks).evalP pool ρ =
      ((corP b (c.evalP pool ρ) (q.evalP pool ρ) (s2.evalP pool ρ) (m.evalP pool ρ) (m1.evalP pool ρ) (N.evalP pool ρ) (p.evalP pool ρ) (Ks.evalP pool ρ)).1,
        (corP b (c.evalP pool ρ) (q.evalP pool ρ) (s2.evalP pool ρ) (m.evalP pool ρ) (m1.evalP pool ρ) (N.evalP pool ρ) (p.evalP pool ρ) (Ks.evalP pool ρ)).2, ()) :=
  corIR_eval (Γ := []) pool b _ _ _ _ _ _ _ _ .nil

/-- `T`; `cold` for the tiny amplitudes. -/
def tauAt (cold : Bool) (c D s2 n1 oN p : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["c", "D", "s2", "n1", "oN", "p0"])
    (if cold then "ellint_3f_tau_tiny" else "ellint_3f_tau") (if cold then .cold else .hot)
    (.note (.rem "The elementary part over sin(phi), with K = (nu - 1)(1 - m/nu), b = sqrt(|K|) sin(phi) and E = Delta cos(phi):") <|
     .note (.rem "artanh(b/E)/b (or of E/b, past the pole) for nu > 1, arctan(b/E)/b for nu < 1.") <| tauIR)
    (.tcons c (.tcons D (.tcons s2 (.tcons n1 (.tcons oN (.tcons p .tnil))))))

theorem tauAt_eval (pool : ℕ → Binary32) (cold : Bool) (c D s2 n1 oN p : Exp Γ .f64) (ρ : Env Γ) :
    (tauAt cold c D s2 n1 oN p).evalP pool ρ =
      tauB (c.evalP pool ρ) (D.evalP pool ρ) (s2.evalP pool ρ) (n1.evalP pool ρ) (oN.evalP pool ρ) (p.evalP pool ρ) :=
  tauIR_eval (Γ := []) pool _ _ _ _ _ _ .nil

/-- A choice by `m < nu^2`, on `vv` and `m`. -/
abbrev farE (vv m a b : Exp Γ .f64) : Exp Γ .f64 := .ite (.lt64 m vv) a b

/-- `redV`, on `[v, m1, m, s2, q, c]`. -/
def redIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "m < nu^2: Pi = T - X(N) with N = m/nu, which is smaller than sqrt(m). Else Pi = F + X(nu).") <|
  .let_ "vv" (.mul64 (v# 0) (v# 0)) <|
  .let_ "d" (farE (v# 0) (v# 3) (v# 1) (.f64 0x3ff0000000000000)) <|
  .let_ "iv" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "Nf" (.mul64 (v# 5) (v# 0)) <|
  .let_ "ov" (.sub64 (.f64 0x3ff0000000000000) (v# 4)) <|
  .let_ "vm" (.sub64 (v# 5) (v# 7)) <|
  .let_ "of" (.mul64 (v# 0) (v# 3)) <|
  .let_ "df" (.mul64 (v# 3) (v# 2)) <|
  -- [df, of, vm, ov, Nf, iv, d, vv, v, m1, m, s2, q, c]
  .let_ "N" (farE (v# 7) (v# 10) (v# 4) (v# 8)) <| .let_ "oN" (farE (v# 8) (v# 11) (v# 2) (v# 4)) <| .let_ "Nm" (farE (v# 9) (v# 12) (v# 2) (v# 4)) <|
  -- [Nm, oN, N, df, of, vm, ov, Nf, iv, d, vv, v, m1, m, s2, q, c]
  .let_ "p0" (.add64 (.mul64 (v# 16) (v# 16)) (.mul64 (v# 1) (v# 14))) <|
  .let_ "Ks" (.mul64 (.mul64 (.mul64 (v# 3) (v# 2)) (v# 1)) (.mul64 (.mul64 (v# 15) (v# 15)) (v# 15))) <|
  -- [Ks, p0, Nm, oN, N, …, vv 12, v 13, m1 14, m 15, s2 16, q 17, c 18]
  .unpack (ts := [.f64, .f64]) (names := ["F", "B"]) (corAt b (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 4) (v# 1) (v# 0)) <|
  .let_ "X" (.mul64 (v# 6) (.mul64 (v# 18) (v# 0))) <|
  -- [X, B, F, Ks, p0, Nm, oN, N, …, vv 15, v 16, m1 17, m 18, s2 19, q 20, c 21]
  .let_ "T" (tauAt false (v# 21) (.sqrt64 (v# 20)) (v# 19) (.sub64 (v# 16) (.f64 0x3ff0000000000000)) (v# 6) (v# 4)) <|
  .let_ "TX" (.sub64 (v# 0) (v# 1)) <| .let_ "FX" (.add64 (v# 4) (v# 2)) <|
  farE (v# 18) (v# 21) (v# 1) (v# 0)

theorem redIR_eval (pool : ℕ → Binary32) (b : Bool) (c q s2 m m1 v : Binary64) (ρ : Env Γ) :
    (redIR b).evalP pool (.cons v (.cons m1 (.cons m (.cons s2 (.cons q (.cons c ρ)))))) = redV b c q s2 m m1 v := by
  unfold redIR redV pP pK pN pO pD
  simp only [e_let, e_ite, e_note, e_add, e_sub, e_mul, e_div, e_lt, e_f64, e_var]
  simp only [Exp.evalP, Env.get, corAt_eval, Env.pushT, tauAt_eval, decide_eq_true_eq]
  by_cases h : m < v * v
  · simp only [ite_eq_left h]
    exact (ite_eq_left (show m < v * v from h)).trans rfl
  · simp only [ite_eq_right h]
    exact (ite_eq_right (show ¬m < v * v from h)).trans rfl

/-- The value from `s = sin φ`, `c = cos φ`, for `ν ≠ 1` or `|φ| < π/2`. -/
def mainF (b : Bool) (x : Binary32) (s c m v : Binary64) : Binary32 :=
  if ax x < 0x3fc90fdb#32 then rndF (smD b s c m (one - m) v) else rndF (bgD b (extF x) s c m (one - m) v)

/-- The complete integral. -/
def compAt (v m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["v", "m"]) "ellint_3f_comp" .dontCare CompEllint3.F32.coreIR (.tcons v (.tcons m .tnil))

theorem compAt_eval (pool : ℕ → Binary32) (v m : Exp Γ .f64) (ρ : Env Γ) :
    (compAt v m).evalP pool ρ = CompEllint3.F32.mainD (m.evalP pool ρ) (v.evalP pool ρ) :=
  CompEllint3.F32.coreIR_eval (Γ := []) pool _ _ .nil

/-- On `[v, m, c, s, x]`. -/
def mainIR (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f32] .f32 :=
  .let_ "m1" (.sub64 (.f64 0x3ff0000000000000) (v# 1)) <| .let_ "s2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "q" (.add64 (.mul64 (v# 4) (v# 4)) (.mul64 (v# 1) (v# 0))) <|
  -- [q, s2, m1, v, m, c, s, x]
  .let_ "ca" (.ite (.lt64 (v# 5) (.f64 0)) (.neg64 (v# 5)) (v# 5)) <|
  .let_ "A" (.let_ "cr" (v# 0) <| .let_ "qr" (v# 2) <| .let_ "sr2" (v# 4) <| .let_ "mr" (v# 8) <| .let_ "mr1" (v# 7) <| .let_ "nu" (v# 9) <| redIR b) <|
  -- [A, ca, q, s2, m1, v, m, c, s, x]
  .ite (.ult (.and (.bits (v# 9)) (.word 0x7fffffff#32)) (.word 0x3fc90fdb#32))
    (.note (.rem "|phi| < pi/2.") <| .rnd (.mul64 (v# 8) (v# 0)))
    (.note (.rem "phi = n pi + r: 2n times the complete integral and the integral to r, whose sine is +-s.") <|
     .let_ "X" (.ext (v# 9)) <|
     .let_ "sr" (.ite (.lt64 (v# 8) (.f64 0)) (.neg64 (v# 9)) (v# 9)) <|
     .let_ "odd" (.ite (.lt64 (v# 9) (.f64 0)) (.f64 0x3ff0000000000000) (.f64 0)) <|
     -- [odd, sr, X, A, ca, q, s2, m1, v, m, c, s, x]
     .let_ "K" (compAt (v# 8) (v# 9)) <|
     .let_ "n" (.let_ "xn" (v# 3) <| .let_ "o" (v# 2) nIR) <|
     -- [n, K, odd, sr, X, A, …]
     .rnd (.add64 (.mul64 (.mul64 (.f64 0x4000000000000000) (v# 0)) (v# 1)) (.mul64 (v# 3) (v# 5))))

theorem mainIR_eval (pool : ℕ → Binary32) (b : Bool) (x : Binary32) (s c m v : Binary64) :
    (mainIR b).evalP pool (.cons v (.cons m (.cons c (.cons s (.cons x .nil))))) = mainF b x s c m v := by
  unfold mainIR mainF smD bgD bgV redA sgF nF nIR ax
  simp only [e_let, e_ite, e_note, e_rnd, e_add, e_sub, e_mul, e_neg, e_lt, e_f64, e_var, e_ext, compAt_eval]
  simp only [Exp.evalP, Env.get, redIR_eval, decide_eq_true_eq]
  rfl

def mainAt (b : Bool) (x : Exp Γ .f32) (s c m v : Exp Γ .f64) : Exp Γ .f32 :=
  .call (ps := [.f32, .f64, .f64, .f64, .f64]) (params := ["phi", "s", "c", "m", "v"]) (if b then "ellint_3f_main" else "ellint_3f_nofma_main") .dontCare (mainIR b)
    (.tcons x (.tcons s (.tcons c (.tcons m (.tcons v .tnil)))))

theorem mainAt_eval (pool : ℕ → Binary32) (b : Bool) (x : Exp Γ .f32) (s c m v : Exp Γ .f64) (ρ : Env Γ) :
    (mainAt b x s c m v).evalP pool ρ = mainF b (x.evalP pool ρ) (s.evalP pool ρ) (c.evalP pool ρ) (m.evalP pool ρ) (v.evalP pool ρ) :=
  mainIR_eval pool b _ _ _ _ _

end Mathri.Special.Ellint3.F32
