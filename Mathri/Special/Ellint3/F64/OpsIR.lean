/-
Sums and products of pairs that are not normalised (`rAdd`, `rMul`) in MathriIR, and what the programs of `ellint_3` share. Each is a body `…B`
with its value `…B_eval` and a call `…C`.
-/
module

public import Mathri.Special.CompEllint3.F64.StepIR
public import Mathri.Special.F64.Wp

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- The name of a part of `ellint_3`, with or without FMA. -/
def n3 (b : Bool) (s : String) : String := (if b then "ellint_3_" else "ellint_3_nofma_") ++ s

/-- A choice between two calls. -/
theorem arm_ev {c : Prop} [Decidable c] {x y : (Ty.tup [.f64, .f64]).denote} {p q : Pair} (hx : x = tP p) (hy : y = tP q) :
    (if decide c = true then x else y) = tP (if c then p else q) := by
  by_cases h : c <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, hx, hy]

/-- `rAdd`. -/
def rAddB : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (t2sC (v# 3) (v# 1)) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (v# 4) (v# 2))) .tnil)

@[inherit_doc rAddB]
def rAddC {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) "ellint_3_radd" .hot rAddB (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem rAddB_eval (ph pl qh ql : Binary64) :
    (rAddB).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (rAdd (ph, pl) (qh, ql)) := by
  cel_eval [rAddB, t2sC_eval]

theorem rAddC_eval {Γ : List Ty} (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪rAddC ph pl qh ql⟫ = tP (rAdd (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (rAddB_eval _ _ _ _)

/-- `rMul`. -/
def rMulB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (v# 3) (v# 1)) <|
  .tcons (v# 0) (.tcons (.add64 (mulEIR b (v# 4) (v# 2) (v# 0)) (pFmIR b (v# 4) (v# 1) (.mul64 (v# 3) (v# 2)))) .tnil)

@[inherit_doc rMulB]
def rMulC {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) (n3 b "rmul") .hot (rMulB b) (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem rMulB_eval (b : Bool) (ph pl qh ql : Binary64) :
    (rMulB b).evalP rwPool (.cons ql (.cons qh (.cons pl (.cons ph .nil)))) = tP (rMul b (ph, pl) (qh, ql)) := by
  cel_eval [rMulB]

theorem rMulC_eval {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪rMulC b ph pl qh ql⟫ = tP (rMul b (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (rMulB_eval b _ _ _ _)

end Mathri.Special.Ellint3.F64
