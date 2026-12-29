/-
`beta` in binary64 as a MathriIR program (docs/beta64.md), in round-to-nearest, with FMA (`f`) or without; `a ≥ b > 0` after an
exchange:

    2^-70 ≤ b < 2^11     e^(h + l), h + l = log B(a, b) (`lPairIR`), at the scale 2^200; +0 for h < -745
    b < 2^-70            1/a + 1/b, scaled                                     overflow for a tiny b
    2^11 ≤ b             +0

The special inputs go out of line (`endsIR`).
-/
module

public import Mathri.Special.Beta.F64.Shell
public import Mathri.Special.Beta.F64.IRPair
public import Mathri.Special.Beta.F64.Mid

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.Sech Mathri.Special.F64 Mathri.Pow.F64.Dd FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {Γ : List Ty}

def wM70 : ℕ := 0x3b90000000000000
def w2p11 : ℕ := 0x40a0000000000000

/-- `beta` on `x ≥ y > 0`. -/
def betaF (f : Bool) (K : Ker64) (T Td : List (BitVec 64)) (x y : Binary64) : Binary64 :=
  if y < d64 wM70 then bTiny f x y else if y < d64 w2p11 then bMid f K T Td x y else d64 0

/-- `bTiny`, on `[y, x]`. -/
def bTinyIR (f : Bool) : Exp [.f64, .f64] .f64 :=
  .unpack (names := ["s", "e"]) (tPairIR f) <|
  .let_ "R" (.add64 (v# 1) (v# 0)) <|
  .let_ "S" (.ite (.lt64 (v# 3) (.f64 wM200T)) (.f64 w610) (.f64 w1P)) <|
  .mul64 (v# 1) (v# 0)

/-- `bMid`, on `[y, x, …]`. -/
def bMidIR (f : Bool) (KI : Ker64IR) (T Td : List (BitVec 64)) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (names := ["Lh", "Ll"]) (lPairC f T Td (.succ .zero) .zero) <|
  .unpack (names := ["h", "l"]) (t2sV (.succ .zero) .zero) <|
  .ite (.expect (.lt64 (v# 1) (.f64 wM745)) false) (.f64 0) <|
  .unpack (names := ["Eh", "El"]) (exPairIR KI wP200E) <| .mul64 (.add64 (v# 1) (v# 0)) (.f64 wM200)

/-- `betaF`, on `[y, x, …]`. -/
def betaIR (f : Bool) (KI : Ker64IR) (T Td : List (BitVec 64)) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.expect (.lt64 (v# 0) (.f64 wM70)) false)
    (.call (ps := [.f64, .f64]) (params := ["a", "b"]) (nmB f "beta_tiny") .cold (bTinyIR f) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    (.ite (.lt64 (v# 0) (.f64 w2p11)) (bMidIR f KI T Td) (.f64 0))

/-- **The program.** -/
def betaFn (f : Bool) (KI : Ker64IR) (T Td : List (BitVec 64)) (name : String) : Fn2D :=
  ⟨name, shellIR "beta_ends" (betaIR f KI T Td) 0#64⟩

/-! ## Its value -/

attribute [local irreducible] tPair lPair lPairC tPairIR t2s t2sV exPairIR exPair

theorem bTinyIR_eval (f : Bool) (x y : Binary64) : (bTinyIR f).evalP rwPool (.cons y (.cons x .nil)) = bTiny f x y := by
  unfold bTinyIR bTiny tS
  refine (unpack2 (tPairIR_eval f x y)).trans ?_
  generalize tPair f x y = p
  refine (let1 (x := p.1 + p.2) rfl).trans ?_
  generalize p.1 + p.2 = R
  have h : ∀ ρ : Env [.f64, .f64, .f64, .f64, .f64], ρ.get (.succ (.succ (.succ .zero))) = y →
      (Exp.ite (.lt64 (v# 3) (.f64 wM200T)) (.f64 w610) (.f64 w1P)).evalP rwPool ρ = if y < d64 wM200T then d64 w610 else d64 w1P :=
    fun ρ e => by simp only [Exp.evalP, e, d64, decide_eq_true_eq]
  refine (let1 (h _ rfl)).trans ?_
  generalize (if y < d64 wM200T then d64 w610 else d64 w1P) = C
  rfl

theorem bMidIR_eval (f : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (T Td : List (BitVec 64)) (x y : Binary64) (ρ : Env Γ) :
    (bMidIR f KI T Td).evalP rwPool (.cons y (.cons x ρ)) = bMid f K T Td x y := by
  unfold bMidIR bMid normP
  refine (unpack2 (lPairC_eval f T Td _ _ _)).trans ?_
  simp only [Env.get]
  generalize lPair f T Td x y = p
  refine (unpack2 (t2sV_eval _ _ _)).trans ?_
  simp only [Env.get]
  generalize t2s p.1 p.2 = q
  refine ite_eval rfl rfl ?_
  exact (unpack2 (exPairIR_eval hK _ _ _ _ _)).trans rfl

attribute [local irreducible] bTinyIR bTiny bMidIR bMid

theorem betaIR_eval (f : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (T Td : List (BitVec 64)) (x y : Binary64) (ρ : Env Γ) :
    (betaIR f KI T Td).evalP rwPool (.cons y (.cons x ρ)) = betaF f K T Td x y := by
  unfold betaIR betaF
  exact ite_eval rfl (bTinyIR_eval f x y) (ite_eval rfl (bMidIR_eval f hK T Td x y ρ) rfl)

theorem betaFn_run (f : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (T Td : List (BitVec 64)) (name : String) (a b : Binary64) :
    (betaFn f KI T Td name).run a b = shellF (betaF f K T Td) 0#64 a b :=
  shellIR_eval (fun x y ρ => betaIR_eval f hK T Td x y ρ) a b

end Mathri.Special.Beta.F64
