/-
The parameters of the first quadrant (`parm` of `Mathri.Special.Ellint3.F64.Parm`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.Parm
public import Mathri.Special.Ellint3.F64.OpsIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `parm` with the conditions of the program. -/
def parmI (b : Bool) (far pole u : Bool) (k n : Binary64) : Prm :=
  let m := pSqD b k
  let q := cSel (decide (k < d64 0x3ff0000000000000)) (pOneSub b k) (d64 0x3360000000000000, d64 0)
  let n1 := cSel u (t2s (d64 0x3ff0000000000000) (-n)) (d64 0x3370000000000000, d64 0)
  let nm := pDf n m
  let N := cSel far (pDiv b m (n, d64 0)) (n, d64 0)
  ⟨far, pole, n1, cSel far (pDiv b nm (n, d64 0)) n1, N, cSel far (pMul b N n1) nm, q, m⟩

/-- The conditions of the program, in words: a select does not branch. -/
def farI (x y : Bool) : Bool := BitVec.ult 0#64 (if x = true then (if y = true then 1#64 else 0#64) else 1#64)
@[inherit_doc farI]
def orI (x y : Bool) : Bool := BitVec.ult 0#64 (if x = true then 1#64 else (if y = true then 1#64 else 0#64))

private theorem far_eq (x y : Bool) : (!(x && !y)) = farI x y := by cases x <;> cases y <;> rfl
private theorem or_eq (x y : Bool) : (x || y) = orI x y := by cases x <;> cases y <;> rfl

theorem parm_eq (b : Bool) (k n : Binary64) : parm b k n =
    parmI b (farI (decide (-k < n)) (decide (k < n))) (decide (d64 0x3ff0000000000000 < n))
      (orI (decide (n < d64 0x3ff0000000000000)) (decide (d64 0x3ff0000000000000 < n))) k n := by
  rw [← far_eq, ← or_eq]; rfl

/-- `parm`. -/
def parmB (b : Bool) : Exp [.f64, .f64] (.tup [.bool, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "1 - n, 1 - k^2 and n - k^2; for n <= -k and k < n the program runs on N = k^2/n.") <|
  .let_ "a" (.lt64 (.neg64 (v# 1)) (v# 0)) <|
  .let_ "e" (.lt64 (v# 2) (v# 1)) <|
  .let_ "p" (.ite (v# 0) (.word 1#64) (.word 0#64)) <|
  .let_ "r" (.ite (v# 2) (v# 0) (.word 1#64)) <|
  .let_ "f" (.ult (.word 0#64) (v# 0)) <|
  .let_ "o" (.lt64 (.f64 0x3ff0000000000000) (v# 5)) <|
  .let_ "Q" (.mul64 (v# 7) (v# 7)) <|
  .let_ "m" (mulEIR b (v# 8) (v# 8) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pOneSubC b (v# 9)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (t2sC (.f64 0x3ff0000000000000) (.neg64 (v# 10))) <|
  .let_ "i" (.lt64 (v# 12) (.f64 0x3ff0000000000000)) <|
  .let_ "s" (.ite (v# 7) (.word 1#64) (.word 0#64)) <|
  .let_ "w" (.ite (v# 1) (.word 1#64) (v# 0)) <|
  .let_ "u" (.ult (.word 0#64) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (t2sC (v# 16) (.neg64 (v# 9))) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (t2sC (v# 1) (.sub64 (v# 0) (v# 10))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Nh", "Nl"]) (pDivC b (v# 13) (v# 12) (v# 20) (.f64 0x0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ph", "Pl"]) (pDivC b (v# 3) (v# 2) (v# 22) (.f64 0x0)) <|
  .let_ "n1h" (.ite (v# 8) (v# 13) (.f64 0x3370000000000000)) <|
  .let_ "n1l" (.ite (v# 9) (v# 13) (.f64 0x0)) <|
  .let_ "Mh" (.ite (v# 21) (v# 5) (v# 26)) <|
  .let_ "Ml" (.ite (v# 22) (v# 5) (.f64 0x0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Dh", "Dl"]) (pMulC b (v# 1) (v# 0) (v# 3) (v# 2)) <|
  .let_ "v" (.lt64 (v# 31) (.f64 0x3ff0000000000000)) <|
  .tcons (v# 26) (.tcons (v# 25) (.tcons (v# 6) (.tcons (v# 5) (.tcons (.ite (v# 26) (v# 8) (v# 6)) (.tcons (.ite (v# 26) (v# 7) (v# 5)) (.tcons (v# 4) (.tcons (v# 3) (.tcons (.ite (v# 26) (v# 2) (v# 12)) (.tcons (.ite (v# 26) (v# 1) (v# 11)) (.tcons (.ite (v# 0) (v# 22) (.f64 0x3360000000000000)) (.tcons (.ite (v# 0) (v# 21) (.f64 0x0)) (.tcons (v# 24) (.tcons (v# 23) .tnil)))))))))))))

@[inherit_doc parmB]
def parmC {Γ : List Ty} (b : Bool) (k n : Exp Γ .f64) : Exp Γ (.tup [.bool, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["k", "n"]) (n3 b "parm") .hot (parmB b) (.tcons k (.tcons n .tnil))

theorem parmB_eval (b : Bool) (k n : Binary64) :
    (parmB b).evalP rwPool (.cons n (.cons k .nil)) = ((parm b k n).far, (parm b k n).pole, (parm b k n).n1.1, (parm b k n).n1.2, (parm b k n).P2.1, (parm b k n).P2.2, (parm b k n).N.1, (parm b k n).N.2, (parm b k n).D.1, (parm b k n).D.2, (parm b k n).q.1, (parm b k n).q.2, (parm b k n).m.1, (parm b k n).m.2, ()) := by
  rw [parm_eq, farI, orI]
  cel_eval [parmB, pOneSubC_eval, t2sC_eval, pDivC_eval, pMulC_eval]

theorem parmC_eval {Γ : List Ty} (b : Bool) (k n : Exp Γ .f64) (ρ : Env Γ) :
    ⟪parmC b k n⟫ = ((parm b ⟪k⟫ ⟪n⟫).far, (parm b ⟪k⟫ ⟪n⟫).pole, (parm b ⟪k⟫ ⟪n⟫).n1.1, (parm b ⟪k⟫ ⟪n⟫).n1.2, (parm b ⟪k⟫ ⟪n⟫).P2.1, (parm b ⟪k⟫ ⟪n⟫).P2.2, (parm b ⟪k⟫ ⟪n⟫).N.1, (parm b ⟪k⟫ ⟪n⟫).N.2, (parm b ⟪k⟫ ⟪n⟫).D.1, (parm b ⟪k⟫ ⟪n⟫).D.2, (parm b ⟪k⟫ ⟪n⟫).q.1, (parm b ⟪k⟫ ⟪n⟫).q.2, (parm b ⟪k⟫ ⟪n⟫).m.1, (parm b ⟪k⟫ ⟪n⟫).m.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (parmB_eval b _ _)

end Mathri.Special.Ellint3.F64
