/-
`lPair` and `tPair` of the binary64 `beta` and `lbeta` (docs/beta64.md) as MathriIR programs, with their values, with FMA (`f`)
or without.
-/
module

public import Mathri.Special.Beta.F64.IRFar

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Digamma.F64 Mathri.Pow.F64.Dd FloatLib.Floats

variable {Γ : List Ty}

attribute [local irreducible] quoRV lnCall t2sV subPV quoR lnF t2s addP

/-! ## The whole pair -/

/-- `lnY`, on `[y, x]`. -/
def lnYIR (f : Bool) (Td : List (BitVec 64)) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "b < 1: log(a*b/(a + b)) for a < 1, log b for a >= 1.") <|
  .unpack (names := ["Q", "d"]) (.ite (.lt64 (v# 1) (.f64 w1P))
      (.let_ "p" (.mul64 (v# 1) (v# 0)) <|
       .unpack (names := ["s", "e"]) (t2sV (.succ (.succ .zero)) (.succ .zero)) <|
       -- [e, s, p, y, x]
       .let_ "q" (.div64 (v# 2) (v# 1)) <|
       .tcons (v# 0) (.tcons (.div64 (.add64 (.sub64 (quoRV f .zero (.succ (.succ (.succ .zero))) (.succ (.succ .zero))) (.mul64 (v# 0) (v# 1)))
         (mulEIR f (v# 5) (v# 4) (v# 3))) (v# 3)) .tnil))
      (.tcons (v# 0) (.tcons (.f64 0) .tnil))) <|
  .unpack (names := ["Lh", "Ll"]) (lnCall f Td (v# 1)) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (v# 2)) .tnil)

attribute [local irreducible] mulE in
theorem lnYIR_eval (f : Bool) (Td : List (BitVec 64)) (x y : Binary64) :
    (lnYIR f Td).evalP rwPool (.cons y (.cons x .nil)) = ((lnY f Td x y).1, (lnY f Td x y).2, ()) := by
  unfold lnYIR lnY addLo
  refine (unpack2 (p := yOf f x y) ?_).trans ?_
  · unfold yOf
    refine ite2 (A := (x * y / (t2s x y).1, ((quoR f (x * y / (t2s x y).1) (x * y) (t2s x y).1 - x * y / (t2s x y).1 * (t2s x y).2) +
      mulE f x y (x * y)) / (x * y))) (B := (y, d64 0)) rfl ?_ rfl
    simp only [Exp.evalP, t2sV_eval, quoRV_eval, mulEIR_eval, Env.get, Env.pushT, List.reverseAux]
  · simp only [Exp.evalP, lnCall_eval, Env.get, Env.pushT, List.reverseAux]

/-- `smV` and `farV` called. -/
def smVC (f : Bool) (T : List (BitVec 64)) (x y : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "beta_near") .dontCare (smVIR f T) (.tcons (.var x) (.tcons (.var y) .tnil))
def farVC (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (x y : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f (if z then "beta_far_z" else "beta_far")) .dontCare (farVIR f T Td z)
    (.tcons (.var x) (.tcons (.var y) .tnil))
def lnYC (f : Bool) (Td : List (BitVec 64)) (x y : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "beta_lnb") .dontCare (lnYIR f Td) (.tcons (.var x) (.tcons (.var y) .tnil))

theorem smVC_eval (f : Bool) (T : List (BitVec 64)) (x y : Var Γ .f64) (ρ : Env Γ) :
    (smVC f T x y).evalP rwPool ρ = ((smV f T (ρ.get x) (ρ.get y)).1, (smV f T (ρ.get x) (ρ.get y)).2, ()) := smVIR_eval f T _ _
theorem farVC_eval (f : Bool) (T Td : List (BitVec 64)) (z : Bool) (x y : Var Γ .f64) (ρ : Env Γ) :
    (farVC f T Td z x y).evalP rwPool ρ = ((farV f T Td z (ρ.get x) (ρ.get y)).1, (farV f T Td z (ρ.get x) (ρ.get y)).2, ()) :=
  farVIR_eval f T Td z _ _
theorem lnYC_eval (f : Bool) (Td : List (BitVec 64)) (x y : Var Γ .f64) (ρ : Env Γ) :
    (lnYC f Td x y).evalP rwPool ρ = ((lnY f Td (ρ.get x) (ρ.get y)).1, (lnY f Td (ρ.get x) (ρ.get y)).2, ()) := lnYIR_eval f Td _ _

attribute [local irreducible] smVC farVC lnYC smV farV lnY

/-- `lPair`, on `[y, x]`. -/
def lPairIR (f : Bool) (T Td : List (BitVec 64)) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "log B(a, b) as a pair, a >= b >= 2^-70.") <|
  .unpack (names := ["Vh", "Vl"]) (.ite (.lt64 (v# 1) (.f64 w16)) (smVC f T (.succ .zero) .zero) (farVC f T Td false (.succ .zero) .zero)) <|
  .ite (.lt64 (v# 2) (.f64 w1P))
    (.unpack (names := ["Lh", "Ll"]) (lnYC f Td (.succ (.succ (.succ .zero))) (.succ (.succ .zero))) <|
      subPV (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)
    (.tcons (v# 1) (.tcons (v# 0) .tnil))

theorem lPairIR_eval (f : Bool) (T Td : List (BitVec 64)) (x y : Binary64) :
    (lPairIR f T Td).evalP rwPool (.cons y (.cons x .nil)) = ((lPair f T Td x y).1, (lPair f T Td x y).2, ()) := by
  have h16 : (Exp.lt64 (v# 1) (.f64 w16) : Exp [.f64, .f64] .bool).evalP rwPool (.cons y (.cons x .nil)) = decide (x < d64 w16) := by
    simp only [Exp.evalP, Env.get, d64]
  have h1 : ∀ p q : Binary64, (Exp.lt64 (v# 2) (.f64 w1P) : Exp [.f64, .f64, .f64, .f64] .bool).evalP rwPool
      (.cons q (.cons p (.cons y (.cons x .nil)))) = decide (y < d64 w1P) := fun p q => by simp only [Exp.evalP, Env.get, d64]
  have e := ite2 h16 (smVC_eval f T (.succ .zero) .zero (.cons y (.cons x .nil))) (farVC_eval f T Td false (.succ .zero) .zero (.cons y (.cons x .nil)))
  simp only [Env.get] at e
  unfold lPairIR lPair
  dsimp only
  generalize (if x < d64 w16 then smV f T x y else farV f T Td false x y) = V at e ⊢
  refine (unpack2 e).trans (ite2 (h1 _ _) ?_ ?_)
  · have l := lnYC_eval f Td (.succ (.succ (.succ .zero))) (.succ (.succ .zero))
      (.cons V.2 (.cons V.1 (.cons y (.cons x .nil))) : Env [.f64, .f64, .f64, .f64])
    simp only [Env.get] at l
    generalize lnY f Td x y = L at l ⊢
    refine (unpack2 l).trans ?_
    simp only [List.reverseAux, subPV_eval, Env.get]
  · simp only [Exp.evalP, Env.get]

/-- `lPair` called. -/
def lPairC (f : Bool) (T Td : List (BitVec 64)) (x y : Var Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "beta_pair") .dontCare (lPairIR f T Td) (.tcons (.var x) (.tcons (.var y) .tnil))
theorem lPairC_eval (f : Bool) (T Td : List (BitVec 64)) (x y : Var Γ .f64) (ρ : Env Γ) :
    (lPairC f T Td x y).evalP rwPool ρ = ((lPair f T Td (ρ.get x) (ρ.get y)).1, (lPair f T Td (ρ.get x) (ρ.get y)).2, ()) :=
  lPairIR_eval f T Td _ _

/-! ## The ends -/

/-- `tPair`, on `[y, x]`. -/
def tPairIR (f : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "b < 2^-70: (1/a + 1/b)/S = s + e, S = 2^610 for b < 2^-200, else 1; 1/a only where it counts.") <|
  .let_ "one" (.f64 w1P) <|
  .let_ "S" (.ite (.lt64 (v# 1) (.f64 wM200T)) (.f64 w610) (.f64 w1P)) <|
  .let_ "Y" (.mul64 (v# 2) (v# 0)) <|
  .let_ "cut" (.ite (.lt64 (v# 3) (.f64 wM200T)) (.f64 wM130) (.f64 w1P)) <|
  .let_ "aS" (.mul64 (v# 5) (v# 2)) <|
  .let_ "X" (.ite (.lt64 (v# 6) (v# 1)) (v# 0) (.f64 w482)) <|
  -- [X, aS, cut, Y, S, one, y, x]
  .let_ "q1" (.div64 (v# 5) (v# 3)) <| .let_ "q2" (.div64 (v# 6) (v# 1)) <|
  -- [q2, q1, X, aS, cut, Y, S, one, y, x]
  .unpack (names := ["s", "e"]) (t2sV (.succ .zero) .zero) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (.add64
    (.mul64 (quoRV f (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (v# 3))
    (.mul64 (quoRV f (.succ (.succ .zero)) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.succ (.succ (.succ (.succ .zero))))) (v# 2)))) .tnil)

theorem tPairIR_eval (f : Bool) (x y : Binary64) :
    (tPairIR f).evalP rwPool (.cons y (.cons x .nil)) = ((tPair f x y).1, (tPair f x y).2, ()) := by
  have hX : (if tU x y then x * tS y else d64 w482) = if x < (if y < d64 wM200T then d64 wM130 else d64 w1P) then x * tS y else d64 w482 := by
    unfold tU; by_cases h : y < d64 wM200T <;> simp only [h, ite_true, ite_false, decide_eq_true_eq]
  unfold tPairIR tPair
  rw [hX]
  dsimp only
  refine (let1 (x := d64 w1P) rfl).trans ((let1 (x := tS y) ?_).trans ((let1 (x := y * tS y) rfl).trans
    ((let1 (x := if y < d64 wM200T then d64 wM130 else d64 w1P) ?_).trans ?_)))
  · unfold tS; simp only [Exp.evalP, Env.get, d64, decide_eq_true_eq]
  · simp only [Exp.evalP, Env.get, d64, decide_eq_true_eq]
  · generalize (if y < d64 wM200T then d64 wM130 else d64 w1P) = C
    generalize tS y = s
    refine (let1 (x := x * s) rfl).trans ((let1 (x := if x < C then x * s else d64 w482) ?_).trans ?_)
    · simp only [Exp.evalP, Env.get, d64, decide_eq_true_eq]
    · generalize (if x < C then x * s else d64 w482) = X
      generalize y * s = Y
      generalize d64 w1P = o
      simp only [Exp.evalP, t2sV_eval, quoRV_eval, Env.get, Env.pushT, List.reverseAux]

end Mathri.Special.Beta.F64
