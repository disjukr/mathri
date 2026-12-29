/-
The program of `Mathri.Special.Ellint3.F64.Join`: past `π/2` a call of its own (`perSC`, the C function `ellint_3_per`), each a body `…B` with its
value `…B_eval` and a call `…C`.
-/
module

public import Mathri.Special.Ellint3.F64.Join
public import Mathri.Special.CompEllint3.F64.PairIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `joinP` past `π/2`. -/
def perS (b : Bool) (k n x xs sg : Binary64) (z q : Pair) : Pair :=
  pAd2 (perP b k n x xs z) (sg * xs * q.1, sg * xs * q.2)

/-- `perS`. -/
def perSB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The integral past pi/2: t = (x - z) 2/pi quarter turns of the complete integral, and the last part q with its sign; all times e.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ch", "cl", "s1", "s2"]) (compSC b true (v# 8) (v# 7)) <|
  .unpack (ts := [.f64, .f64]) (names := ["jh", "jl"])
    (pAd2C (.mul64 (v# 10) (v# 9)) (.f64 0x0) (.neg64 (.mul64 (v# 9) (v# 7))) (.neg64 (.mul64 (v# 9) (v# 6)))) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 1) (v# 0) (.f64 0x3fe45f306dc9c883) (.f64 0xbc86b01ec5417056)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pMulC b (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .let_ "w" (.mul64 (v# 14) (v# 15)) <|
  pAd2C (.mul64 (.mul64 (v# 2) (v# 8)) (v# 7)) (.mul64 (.mul64 (v# 1) (v# 8)) (v# 7)) (.mul64 (v# 0) (v# 12)) (.mul64 (v# 0) (v# 11))

@[inherit_doc perSB]
def perSC {Γ : List Ty} (b : Bool) (k n x xs sg zh zl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "n", "x", "e", "s", "zh", "zl", "qh", "ql"])
    (if b then "ellint_3_per" else "ellint_3_nofma_per") .hot (perSB b)
    (.tcons k (.tcons n (.tcons x (.tcons xs (.tcons sg (.tcons zh (.tcons zl (.tcons qh (.tcons ql .tnil)))))))))

theorem perSB_eval (b : Bool) (k n x xs sg zh zl qh ql : Binary64) :
    (perSB b).evalP rwPool (.cons ql (.cons qh (.cons zl (.cons zh (.cons sg (.cons xs (.cons x (.cons n (.cons k .nil))))))))) =
      tP (perS b k n x xs sg (zh, zl) (qh, ql)) := by
  cel_eval [perSB, compSC_eval, pAd2C_eval, pMulC_eval]

theorem perSC_eval {Γ : List Ty} (b : Bool) (k n x xs sg zh zl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪perSC b k n x xs sg zh zl qh ql⟫ = tP (perS b ⟪k⟫ ⟪n⟫ ⟪x⟫ ⟪xs⟫ ⟪sg⟫ (⟪zh⟫, ⟪zl⟫) (⟪qh⟫, ⟪ql⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (perSB_eval b _ _ _ _ _ _ _ _ _)

/-- `joinP`. -/
def joinC {Γ : List Ty} (b : Bool) (k n x xs sg zh zl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .ite (.lt64 (.f64 0x3ff921fb54442d18) x) (perSC b k n x xs sg zh zl qh ql) (.tcons qh (.tcons ql .tnil))

theorem joinC_eval {Γ : List Ty} (b : Bool) (k n x xs sg zh zl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    ⟪joinC b k n x xs sg zh zl qh ql⟫ = tP (joinP b ⟪k⟫ ⟪n⟫ ⟪x⟫ ⟪xs⟫ ⟪sg⟫ (⟪zh⟫, ⟪zl⟫) (⟪qh⟫, ⟪ql⟫)) := by
  simp only [joinC, Exp.evalP, perSC_eval]
  split
  · next h => exact (congrArg tP (ite_eq_left h)).symm
  · next h =>
    show tP (⟪qh⟫, ⟪ql⟫) = _
    exact (congrArg tP (ite_eq_right h)).symm

end Mathri.Special.Ellint3.F64
