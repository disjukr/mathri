/-
The core of `ellint_3f` (`Mathri.Special.Ellint3.F32.Core`) as a program: `corIR`.
-/
module

public import Mathri.Special.Ellint3.F32.ElemIR

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.Special.Ellint2.F32 (pw)
open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats

variable {Γ : List Ty}

/-- What a halving gives: the next `x, y, z, p`, the term (or `S + c·` term), and `Ks` again. -/
def genIR (slow b : Bool) (S : Option (Var Γ .f64 × ℕ)) (X Y Z P p Ks : Var Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64]) :=
  .let_ "a" (.add64 (.var X) (.var Y)) <|
  .let_ "d" (.add64 (.var X.succ) (.var Z.succ)) <|
  .let_ "g" (.add64 (.var Y.succ.succ) (.var Z.succ.succ)) <|
  .let_ "pn" (.add64 (.var p.succ.succ.succ) (.add64 (.mul64 (.var X.succ.succ.succ) (.var Y.succ.succ.succ)) (.mul64 (v# 2) (.var Z.succ.succ.succ)))) <|
  -- [pn, g, d, a, …]
  .let_ "r" (.div64 (.f64 0x3ff0000000000000) (.mul64 (.mul64 (.add64 (.var P.succ.succ.succ.succ) (.var X.succ.succ.succ.succ))
    (.add64 (.var P.succ.succ.succ.succ) (.var Y.succ.succ.succ.succ))) (.add64 (.var P.succ.succ.succ.succ) (.var Z.succ.succ.succ.succ)))) <|
  .let_ "e" (.mul64 (.var Ks.succ.succ.succ.succ.succ) (.mul64 (v# 0) (v# 0))) <|
  .let_ "t" (.mul64 (v# 1) (if slow then
      .let_ "f" (.mul64 (.mul64 (.mul64 (.f64 0x4000000000000000) (.var P.succ.succ.succ.succ.succ.succ)) (v# 2)) (v# 1)) (rcGIR b)
    else rcIR b (v# 0))) <|
  -- [t, e, r, pn, g, d, a, …]
  .tcons (.mul64 (v# 6) (v# 5)) <| .tcons (.mul64 (v# 6) (v# 4)) <| .tcons (.mul64 (v# 5) (v# 4)) <| .tcons (v# 3) <|
  .tcons (match S with
    | none => v# 0
    | some (S, c) => .add64 (.var S.succ.succ.succ.succ.succ.succ.succ) (.mul64 (.f64 c) (v# 0))) <|
  .tcons (.var Ks.succ.succ.succ.succ.succ.succ.succ) .tnil

theorem genIR_eval (pool : ℕ → Binary32) (slow b : Bool) (S : Option (Var Γ .f64 × ℕ)) (X Y Z P p Ks : Var Γ .f64) (ρ : Env Γ) :
    (genIR slow b S X Y Z P p Ks).evalP pool ρ =
      ((ρ.get X + ρ.get Y) * (ρ.get X + ρ.get Z), (ρ.get X + ρ.get Y) * (ρ.get Y + ρ.get Z), (ρ.get X + ρ.get Z) * (ρ.get Y + ρ.get Z),
        nxP (ρ.get X) (ρ.get Y) (ρ.get Z) (ρ.get p),
        (match S with
          | none => trm (rcA slow b) (ρ.get Ks) (ρ.get X) (ρ.get Y) (ρ.get Z) (ρ.get P) (nxP (ρ.get X) (ρ.get Y) (ρ.get Z) (ρ.get p))
          | some (S, c) => ρ.get S + d64 c * trm (rcA slow b) (ρ.get Ks) (ρ.get X) (ρ.get Y) (ρ.get Z) (ρ.get P) (nxP (ρ.get X) (ρ.get Y) (ρ.get Z) (ρ.get p))),
        ρ.get Ks, ()) := by
  unfold genIR trm rD nxP rcA
  cases slow <;> cases S <;> simp only [e_let, e_add, e_mul, e_div, e_f64, e_var, ite_true, ite_false, Bool.false_eq_true] <;>
    simp only [Exp.evalP, Env.get, rcGIR_eval, rcIR_eval] <;> rfl

/-- `n` halvings from the `i`th, on `[Ks, S, p, z, y, x]`. -/
def lpP_IR (slow b : Bool) : ℕ → ℕ → {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64, .f64])
  | 0, _, _ => .tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
  | n + 1, i, _ =>
    .let_ "rx" (.sqrt64 (v# 5)) <| .let_ "ry" (.sqrt64 (v# 5)) <| .let_ "rz" (.sqrt64 (v# 5)) <| .let_ "rp" (.sqrt64 (v# 5)) <|
    -- [rp, rz, ry, rx, Ks, S, p, z, y, x, …]
    .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x", "y", "z", "p", "S", "K"])
      (genIR slow b (some (Var.zero.succ.succ.succ.succ.succ, pw i)) Var.zero.succ.succ.succ Var.zero.succ.succ Var.zero.succ Var.zero
        Var.zero.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ)
      (lpP_IR slow b n (i + 1))

/-- The components. -/
def St5.t (s : St5) : Ty.denoteL [.f64, .f64, .f64, .f64, .f64] := (s.x, s.y, s.z, s.p, s.S, ())

theorem lpP_IR_eval (pool : ℕ → Binary32) (slow b : Bool) (Ks : Binary64) : ∀ (n i : ℕ) {Γ : List Ty} (s : St5) (ρ : Env Γ),
    (lpP_IR slow b n i).evalP pool (.cons Ks (.cons s.S (.cons s.p (.cons s.z (.cons s.y (.cons s.x ρ)))))) = (lpP (rcA slow b) Ks n i s).t
  | 0, _, _, _, _ => rfl
  | n + 1, i, Γ, s, ρ => by
    unfold lpP_IR
    simp only [Exp.evalP, Env.get, genIR_eval]
    exact lpP_IR_eval pool slow b Ks n (i + 1) ⟨_, _, _, _, _⟩ _

/-- All of them, on `[D, Ks, p, N, m1, m, s2, q, c]`. -/
def halvIR (slow b : Bool) (n : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64, .f64]) :=
  .let_ "rz" (.f64 0x3ff0000000000000) <| .let_ "rp" (.sqrt64 (v# 3)) <|
  -- [rp, rz, D, Ks, p, N, m1, m, s2, q, c]
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x", "y", "z", "p", "S", "K"])
    (genIR slow b none Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ Var.zero.succ Var.zero Var.zero.succ.succ.succ.succ Var.zero.succ.succ.succ)
    (lpP_IR slow b n 1)

theorem halvIR_eval (pool : ℕ → Binary32) (slow b : Bool) (n : ℕ) (D Ks p N m1 m s2 q c : Binary64) (ρ : Env Γ) :
    (halvIR slow b n).evalP pool (.cons D (.cons Ks (.cons p (.cons N (.cons m1 (.cons m (.cons s2 (.cons q (.cons c ρ))))))))) =
      (halvP (rcA slow b) Ks n c D p).t := by
  unfold halvIR halvP
  simp only [Exp.evalP, Env.get, genIR_eval]
  exact lpP_IR_eval pool slow b Ks n 1 ⟨_, _, _, _, _⟩ _

/-! ## The core -/

/-- On `[Ks, p, N, m1, m, s2, q, c]`. -/
def armIR3 (slow b : Bool) (n C C5 : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "D" (.sqrt64 (v# 6)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64]) (names := ["xn", "yn", "zn", "pn", "Sn"]) (halvIR slow b n) <|
  -- [S, p, z, y, x, D, Ks, p, N, m1, m, s2, q, c]
  .let_ "t3" (.add64 (.add64 (v# 4) (v# 3)) (v# 2)) <|
  .let_ "W" (.add64 (v# 0) (.mul64 (.f64 0x4000000000000000) (v# 2))) <|
  -- [W, t3, S, p, z, y, x, D, Ks, p, N, m1, m, s2, q, c]
  .let_ "F" (.let_ "t" (.div64 (v# 13) (v# 1)) <| .mul64 (.div64 (.f64 C) (.sqrt64 (v# 2))) (pIR b false (v# 0) (v# 13) (v# 12))) <|
  .let_ "B" (.let_ "t" (.div64 (v# 14) (v# 1)) <|
    .add64 (.mul64 (.f64 0x4000000000000000) (v# 4)) (.mul64 (.div64 (.f64 C5) (.mul64 (v# 2) (.sqrt64 (v# 2)))) (jeIR b (v# 0) (v# 14) (v# 12)))) <|
  .tcons (v# 1) (.tcons (v# 0) .tnil)

theorem armIR3_eval (pool : ℕ → Binary32) (slow b : Bool) (n C C5 : ℕ) (c q s2 m m1 N p Ks : Binary64) (ρ : Env Γ) :
    (armIR3 slow b n C C5).evalP pool (.cons Ks (.cons p (.cons N (.cons m1 (.cons m (.cons s2 (.cons q (.cons c ρ)))))))) =
      ((armP b (rcA slow b) n C C5 c q s2 m m1 N p Ks).1, (armP b (rcA slow b) n C C5 c q s2 m m1 N p Ks).2, ()) := by
  unfold armIR3 armP endF endP
  simp only [Exp.evalP, Env.get, halvIR_eval, St5.t, Env.pushT, jeIR_eval, pIR_eval]
  rfl

/-- `corP`, on `[Ks, p, N, m1, m, s2, q, c]`. -/
def corIR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (v# 6) (.f64 0x3fa999999999999a)) false)
    (.call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["c", "q", "s2", "m", "m1", "N", "p0", "Ks"])
      (if b then "ellint_3f_slow" else "ellint_3f_nofma_slow") .cold
      (.note (.rem "q < 0.05: six halvings.") <| armIR3 (Γ := []) true b 5 0x405bb67ae8584caa 0x40865c55827df1d2)
      (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))
    (armIR3 false b 2 0x402bb67ae8584caa 0x40565c55827df1d2)

theorem corIR_eval (pool : ℕ → Binary32) (b : Bool) (c q s2 m m1 N p Ks : Binary64) (ρ : Env Γ) :
    (corIR b).evalP pool (.cons Ks (.cons p (.cons N (.cons m1 (.cons m (.cons s2 (.cons q (.cons c ρ)))))))) =
      ((corP b c q s2 m m1 N p Ks).1, (corP b c q s2 m m1 N p Ks).2, ()) := by
  have h1 := armIR3_eval (Γ := []) pool true b 5 0x405bb67ae8584caa 0x40865c55827df1d2 c q s2 m m1 N p Ks .nil
  have h2 := armIR3_eval pool false b 2 0x402bb67ae8584caa 0x40565c55827df1d2 c q s2 m m1 N p Ks ρ
  unfold corIR corP
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs with h
  · exact h1
  · exact h2

end Mathri.Special.Ellint3.F32
