/-
The core of `ellint_2f` as a program (`core2`), and what `|k| = 1` gives (`one2IR`): there `E(φ) = sin φ` below `π/2` and `E(π/2) = 1`, so
both quotients by the sine are 1.
-/
module

public import Mathri.Special.Ellint2.F32.Core

@[expose] public section

namespace Mathri.Special.Ellint2.F32

open Mathri.IR Mathri.F64 Mathri.Special.Ellint1.F32 FloatLib.Floats

variable {Γ : List Ty}

private theorem let_eval {nm : String} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (pool : ℕ → Binary32) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalP pool ρ = b.evalP pool (.cons (e.evalP pool ρ) ρ) := rfl

/-- A halving on `[z, y, x, S]`: the next `S, x, y, z`. -/
def stSIR (i : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  .unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) (ts := [.f64, .f64, .f64, .f64]) (names := ["rz", "xh", "yh", "zh"]) stpIR
    (.tcons (.add64 (v# 7) (.div64 (.f64 (pw i)) (.mul64 (v# 0) (v# 3)))) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

def triSIR : ℕ → ℕ → {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64])
  | 0, _, _ => .tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 3) .tnil)))
  | n + 1, i, Γ => .unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) (ts := [.f64, .f64, .f64, .f64]) (names := ["S", "x", "y", "z"]) (stSIR i)
      (triSIR n (i + 1))

theorem triSIR_eval (pool : ℕ → Binary32) : ∀ (n i : ℕ) {Γ : List Ty} (x y z S : Binary64) (ρ : Env Γ),
    (triSIR n i).evalP pool (.cons z (.cons y (.cons x (.cons S ρ)))) =
      ((triS n i x y z S).1, (triS n i x y z S).2.1, (triS n i x y z S).2.2.1, (triS n i x y z S).2.2.2, ())
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, i, Γ, x, y, z, S, ρ => by
    have h := triSIR_eval pool n (i + 1) (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) (stp x y z).2.1 (stp x y z).2.2.1 (stp x y z).2.2.2
      (S + d64 (pw i) / ((stp x y z).2.2.2 * (stp x y z).1)) (.cons z (.cons y (.cons x (.cons S ρ))))
    exact h

theorem triS_unpack (pool : ℕ → Binary32) (n i : ℕ) {t : Ty} (x y z S : Binary64) (ρ : Env Γ) (nms : List String)
    (e : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    (Exp.unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) (ts := [.f64, .f64, .f64, .f64]) (triSIR n i) e nms).evalP pool
        (.cons z (.cons y (.cons x (.cons S ρ)))) =
      e.evalP pool (.cons (triS n i x y z S).2.2.2 (.cons (triS n i x y z S).2.2.1 (.cons (triS n i x y z S).2.1 (.cons (triS n i x y z S).1
        (.cons z (.cons y (.cons x (.cons S ρ)))))))) := by
  show e.evalP pool (Env.pushT (ts := [.f64, .f64, .f64, .f64]) ((triSIR n i).evalP pool (.cons z (.cons y (.cons x (.cons S ρ)))))
    (.cons z (.cons y (.cons x (.cons S ρ))))) = _
  rw [triSIR_eval]; rfl

/-- The kernel of `Q` on `[t, m]`. -/
def qIR (b : Bool) (t m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["m", "t"]) (if b then "ellint_e_ser" else "ellint_e_nofma_ser") .hot
    (kIR (Γ := []) (if b then d3Ops else d3OpsN) d3C 2) (.tcons m (.tcons t .tnil))

theorem qIR_eval (pool : ℕ → Binary32) (b : Bool) (t m : Exp Γ .f64) (ρ : Env Γ) :
    (qIR b t m).evalP pool ρ = d3 b (t.evalP pool ρ) (m.evalP pool ρ) :=
  kIR_eval (Γ := []) (if b then d3Ops else d3OpsN) d3C 2 pool (.cons (t.evalP pool ρ) (.cons (m.evalP pool ρ) .nil))

/-- `armE` on `[m1, m, s2, q, c]`. -/
def armEIR (b : Bool) (n C C5 : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "d" (.sqrt64 (v# 3)) <| .let_ "cd" (.add64 (v# 5) (v# 0)) <| .let_ "c1" (.add64 (v# 6) (.f64 0x3ff0000000000000)) <|
  .let_ "d1" (.add64 (v# 2) (.f64 0x3ff0000000000000)) <|
  -- [d1, c1, cd, d, m1, m, s2, q, c]
  .let_ "z1" (.mul64 (v# 1) (v# 0)) <| .let_ "S1" (.div64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "x0" (.mul64 (v# 4) (v# 3)) <| .let_ "y0" (.mul64 (v# 5) (v# 3)) <| .let_ "z0" (v# 3) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["xn", "yn", "zn", "Sn"]) (triSIR (n - 1) 1) <|
  -- [Sn, zn, yn, xn, z0, y0, x0, S1, z1, d1, c1, cd, d, m1, m, s2, q, c]
  .let_ "xy" (.add64 (v# 3) (v# 2)) <| .let_ "A" (.add64 (v# 0) (v# 2)) <|
  .let_ "W" (.add64 (v# 1) (.mul64 (.f64 0x4008000000000000) (v# 3))) <|
  -- [W, A, xy, Sn, …]
  .let_ "F" (.mul64 (.div64 (.f64 C) (.sqrt64 (v# 1))) (pIR b false (.div64 (v# 18) (v# 1)) (v# 17) (v# 16))) <|
  .let_ "V" (.mul64 (.div64 (.f64 C5) (.mul64 (v# 1) (.sqrt64 (v# 1)))) (qIR b (.div64 (v# 19) (v# 1)) (v# 18))) <|
  .sub64 (v# 1) (.mul64 (.mul64 (v# 19) (v# 20)) (.add64 (v# 5) (v# 0)))

theorem armEIR_eval (pool : ℕ → Binary32) (b : Bool) (n C C5 : ℕ) (c q s2 m m1 : Binary64) (ρ : Env Γ) :
    (armEIR b n C C5).evalP pool (.cons m1 (.cons m (.cons s2 (.cons q (.cons c ρ))))) =
      armE (fun t => p3 b t m m1) (fun t => d3 b t m) n C C5 c q s2 m := by
  unfold armEIR armE endF endV fst
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, let_eval]
  refine (triS_unpack pool (n - 1) 1 _ _ _ _ _ _ _).trans ?_
  refine (let_eval _ _ _ _).trans ((let_eval _ _ _ _).trans ((let_eval _ _ _ _).trans ((let_eval _ _ _ _).trans ((let_eval _ _ _ _).trans ?_))))
  exact congrArg₂ (fun u v : Binary64 => u - v)
    (congrArg₂ (fun u v : Binary64 => u * v) rfl (pIR_eval pool b false _ _ _ _))
    (congrArg₂ (fun u v : Binary64 => u * v) rfl (congrArg₂ (fun u v : Binary64 => u + v) rfl
      (congrArg₂ (fun u v : Binary64 => u * v) rfl (qIR_eval pool b _ _ _))))

/-- On `[m1, m, s2, q, c]`. -/
def corEBody (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "E(phi)/sin(phi) from c = cos(phi), q = 1 - k^2 sin(phi)^2, s2 = sin(phi)^2, m = k^2, m1 = 1 - m:") <|
  .note (.rem "three halvings of the angle, in Carlson's form, and two series: F(phi) less m times the integral of sin^2.") <|
  .ite (.expect (.lt64 (v# 3) (.f64 0x3fa999999999999a)) false)
    (.call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["c", "q", "s2", "m", "m1"]) (if b then "ellint_2f_slow" else "ellint_2f_nofma_slow")
      .cold (.note (.rem "q < 0.05: six halvings.") <| armEIR (Γ := []) b 6 0x405bb67ae8584caa 0x40865c55827df1d2)
      (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
    (armEIR (Γ := []) b 3 0x402bb67ae8584caa 0x40565c55827df1d2)

theorem corEBody_eval (pool : ℕ → Binary32) (b : Bool) (c q s2 m m1 : Binary64) :
    (corEBody b).evalP pool (.cons m1 (.cons m (.cons s2 (.cons q (.cons c .nil))))) = corE b c q s2 m m1 := by
  have h1 := armEIR_eval (Γ := []) pool b 6 0x405bb67ae8584caa 0x40865c55827df1d2 c q s2 m m1 .nil
  have h2 := armEIR_eval (Γ := []) pool b 3 0x402bb67ae8584caa 0x40565c55827df1d2 c q s2 m m1 .nil
  refine Eq.trans ?_ (congrArg₂ (fun u v : Binary64 => if q < d64 0x3fa999999999999a then u else v) h1 h2)
  unfold corEBody
  show (if decide (q < d64 0x3fa999999999999a) = true then _ else _) = _
  simp only [decide_eq_true_eq]
  rfl

def core2 (b : Bool) : CorIR (corE b) :=
  ⟨if b then "ellint_2f_core" else "ellint_2f_nofma_core", corEBody b, fun pool c q s2 m m1 => corEBody_eval pool b c q s2 m m1⟩

/-! ## `|k| = 1` -/

def cor1 : Cor := fun _ _ _ _ _ => d64 0x3ff0000000000000

def one2 : One := fun x s c m m1 => shF cor1 x s c m m1

def one2IR : OneIR one2 where
  body := shCall "ellint_2f_k1_shell" ⟨"ellint_2f_k1_core", .f64 0x3ff0000000000000, fun _ _ _ _ _ _ => rfl⟩ (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)
  ok pool x s c m m1 := by
    rw [shCall_eval]; rfl

end Mathri.Special.Ellint2.F32
