/-
`lnF` (`Mathri.Special.BetaincReg.F64.LnF`) in MathriIR, with Horner's scheme `hF` over a list (`hFIR`).
-/
module

public import Mathri.Special.BetaincReg.F64.LnF
public import Mathri.Special.BetaincReg.F64.SmallIR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Tab.LN FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-- `hF`, one expression. -/
def hFIR {β : Type} {Γ : List Ty} (b : Bool) (s : Exp Γ .f64) (F : β → Exp Γ .f64) : List β → Exp Γ .f64
  | [] => .f64 0
  | [a] => F a
  | a :: l => pFmIR b (hFIR b s F l) s (F a)

theorem hFIR_eval {β : Type} {Γ : List Ty} (b : Bool) (s : Exp Γ .f64) (F : β → Exp Γ .f64) (ρ : Env Γ) :
    ∀ l : List β, (hFIR b s F l).evalP rwPool ρ = hF b (s.evalP rwPool ρ) (fun a => (F a).evalP rwPool ρ) l
  | [] => rfl
  | [_] => rfl
  | a :: c :: l => by
    have i := hFIR_eval b s F ρ (c :: l)
    show (pFmIR b (hFIR b s F (c :: l)) s (F a)).evalP rwPool ρ = pFm b _ _ _
    rw [pFmIR_eval, i]

/-- Horner's scheme on words. -/
def hWIR {Γ : List Ty} (b : Bool) (s : Var Γ .f64) (l : List (BitVec 64)) : Exp Γ .f64 := hFIR b (.var s) (fun w => .f64 w.toNat) l

theorem hWIR_eval {Γ : List Ty} (b : Bool) (s : Var Γ .f64) (l : List (BitVec 64)) (ρ : Env Γ) :
    (hWIR b s l).evalP rwPool ρ = hF b (ρ.get s) lnD l := hFIR_eval b _ _ ρ l

/-- `lnF`, on `[n, B]`. -/
def lnFB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "L = log2(Gamma(A+B)/(Gamma(A)*Gamma(1+B)))/B - log2(l) for B <= 1, l = A + (B - 1)/2, n = 1/l^2: a polynomial in") <|
  .note (.rem "s0 = 2B - 1 and s1, a row for each power of s1. Only the first terms are pairs.") <|
  .let_ "s0" (.sub64 (.mul64 (.f64 0x4000000000000000) (v# 1)) (.f64 0x3ff0000000000000)) <|
  .let_ "s1" (.sub64 (.mul64 (v# 1) (.f64 (lnA.getD 1 0).toNat)) (.f64 0x3ff0000000000000)) <|
  .let_ "v0" (hWIR b (.succ .zero) lnR0) <|
  .let_ "r1" (hWIR b (.succ (.succ .zero)) (lnR1.getD 0 [])) <|
  .let_ "r2" (hWIR b (.succ (.succ (.succ .zero))) (lnR1.getD 1 [])) <|
  .let_ "r3" (hWIR b (.succ (.succ (.succ (.succ .zero)))) (lnR1.getD 2 [])) <|
  .let_ "r4" (hWIR b (.succ (.succ (.succ (.succ (.succ .zero))))) (lnR1.getD 3 [])) <|
  .let_ "r5" (hWIR b (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (lnR1.getD 4 [])) <|
  .let_ "r6" (hWIR b (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (lnR1.getD 5 [])) <|
  .let_ "r7" (hWIR b (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (lnR1.getD 6 [])) <|
  .let_ "v1" (hFIR b (v# 8) id [v# 6, v# 5, v# 4, v# 3, v# 2, v# 1, v# 0]) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulDC b (v# 8) (.f64 0) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pAd2C (.f64 (lnT.getD 0 0).toNat) (.f64 (lnA.getD 0 0).toNat) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulDC b (v# 4) (.f64 0) (v# 13)) <|
  pAd2C (v# 3) (v# 2) (v# 1) (v# 0)

def lnFC {Γ : List Ty} (b : Bool) (B n : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["B", "n"]) (nm b "betainc_small_log") .hot (lnFB b) (.tcons B (.tcons n .tnil))

private theorem r1_eq : lnR1 = [lnR1.getD 0 [], lnR1.getD 1 [], lnR1.getD 2 [], lnR1.getD 3 [], lnR1.getD 4 [], lnR1.getD 5 [], lnR1.getD 6 []] := by
  decide +kernel

theorem lnFB_eval (b : Bool) (B n : Binary64) : (lnFB b).evalP rwPool (.cons n (.cons B .nil)) = tP (lnF b B n) := by
  have e : lnV1 b (lnS0 B) (lnS1 n) = hF b (lnS1 n) id [hF b (lnS0 B) lnD (lnR1.getD 0 []), hF b (lnS0 B) lnD (lnR1.getD 1 []),
      hF b (lnS0 B) lnD (lnR1.getD 2 []), hF b (lnS0 B) lnD (lnR1.getD 3 []), hF b (lnS0 B) lnD (lnR1.getD 4 []),
      hF b (lnS0 B) lnD (lnR1.getD 5 []), hF b (lnS0 B) lnD (lnR1.getD 6 [])] := by
    rw [lnV1]; conv_lhs => rw [r1_eq]
    rfl
  rw [lnF, e]
  ir_eval [lnFB, hWIR_eval, hFIR_eval, pMulDC_eval, pAd2C_eval]

theorem lnFC_eval {Γ : List Ty} (b : Bool) (B n : Exp Γ .f64) (ρ : Env Γ) :
    (lnFC b B n).evalP rwPool ρ = tP (lnF b (B.evalP rwPool ρ) (n.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (lnFB_eval b _ _)

end Mathri.Special.BetaincReg.F64
