/-
`tinyF` of `Mathri.Special.Ellint3.F64.Tiny` in MathriIR: each part is a body `…B` with its value `…B_eval` and a call `…C`.
-/
module

public import Mathri.Special.Ellint3.F64.Tiny
public import Mathri.Special.Ellint3.F64.AtIR
public import Mathri.Special.Ellint3.F64.LgIR
import Mathri.Special.Ellint3.F64.Words

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW)

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `|x|`. -/
def abE {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (.and (.bits64 x) (.word 0x7fffffffffffffff#64))

theorem abE_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) : ⟪abE x⟫ = ExecFloat.Binary.abs ⟪x⟫ := ofW_aw _

/-- `xf`, `xp`. -/
def xfE {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 := .and (.shr (.bits64 x) 52) (.word 0x7ff#64)
def xpE {Γ : List Ty} (e : Exp Γ .u64) : Exp Γ .f64 := .ofBits64 (.shl e 52)

theorem xfE_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) : ⟪xfE x⟫ = xf ⟪x⟫ := rfl
theorem xpE_eval {Γ : List Ty} (e : Exp Γ .u64) (ρ : Env Γ) : ⟪xpE e⟫ = xp ⟪e⟫ := rfl

/-- `tPre`. -/
def tPreB : Exp [.f64, .f64] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "nu = n1 4^q with 1 <= |n1| < 4, X = 2^q phi, below 2^64 at most: the result is to be multiplied by iu.") <|
  .let_ "q" (.shr (.isub (xfE (v# 1)) (.word 1023#64)) 1) <|
  .let_ "iu" (xpE (.isub (.word 1023#64) (v# 0))) <|
  .let_ "X" (.mul64 (v# 2) (xpE (.iadd (.word 1023#64) (v# 1)))) <|
  .let_ "n1" (.mul64 (.mul64 (v# 4) (v# 1)) (v# 1)) <|
  .let_ "d" (xpE (.isub (.word 1023#64) (.isub (xfE (v# 1)) (.word 1086#64)))) <|
  .ite (.lt64 (v# 2) (.f64 0x43f0000000000000)) (.tcons (v# 1) (.tcons (v# 2) (.tcons (v# 3) .tnil)))
    (.tcons (v# 1) (.tcons (.mul64 (v# 2) (v# 0)) (.tcons (.ite (.lt64 (.f64 0x0) (v# 6)) (.mul64 (v# 3) (v# 0)) (v# 3)) .tnil)))

@[inherit_doc tPreB]
def tPreC {Γ : List Ty} (n x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["n", "x"]) "ellint_3_tiny_scale" .hot tPreB (.tcons n (.tcons x .tnil))

theorem tPreB_eval (n x : Binary64) :
    tPreB.evalP rwPool (.cons x (.cons n .nil)) = ((tPre n x).1, (tPre n x).2.1, (tPre n x).2.2, ()) := by
  simp only [tPreB, xfE_eval, xpE_eval, Exp.evalP, Env.get, tPre, decide_eq_true_eq]
  split <;> rfl

theorem tPreC_eval {Γ : List Ty} (n x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tPreC n x⟫ = ((tPre ⟪n⟫ ⟪x⟫).1, (tPre ⟪n⟫ ⟪x⟫).2.1, (tPre ⟪n⟫ ⟪x⟫).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (tPreB_eval _ _)

/-- `tV`. -/
def tVB (b : Bool) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "nx" (.mul64 (v# 2) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Vh", "Vl"]) (pMulC b (v# 0) (mulEIR b (v# 3) (v# 2) (v# 0)) (v# 2) (.f64 0x0)) <|
  pF2C (v# 1) (.sub64 (v# 0) (.mul64 (.mul64 (v# 1) (v# 3)) (.f64 0x3fd5555555555555)))

@[inherit_doc tVB]
def tVC {Γ : List Ty} (b : Bool) (n x x2 : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["n1", "X", "x2"]) (n3 b "tiny_v") .hot (tVB b) (.tcons n (.tcons x (.tcons x2 .tnil)))

theorem tVB_eval (b : Bool) (n x x2 : Binary64) :
    (tVB b).evalP rwPool (.cons x2 (.cons x (.cons n .nil))) = tP (tV b n x x2) := by
  cel_eval [tVB, pF2C_eval, pMulC_eval]

theorem tVC_eval {Γ : List Ty} (b : Bool) (n x x2 : Exp Γ .f64) (ρ : Env Γ) : ⟪tVC b n x x2⟫ = tP (tV b ⟪n⟫ ⟪x⟫ ⟪x2⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (tVB_eval b _ _ _)

/-- `tY` of `tK`, with `n` for its sign. -/
def tYB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["Kh", "Kl"]) (pF2C (v# 2) (.sub64 (v# 1) (v# 0))) <|
  .let_ "mh" (.neg64 (v# 1)) <|
  .let_ "ml" (.neg64 (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"])
    (pSqrtC b (.ite (.lt64 (.f64 0x0) (v# 7)) (v# 3) (v# 1)) (.ite (.lt64 (.f64 0x0) (v# 7)) (v# 2) (v# 0))) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc tYB]
def tYC {Γ : List Ty} (b : Bool) (n Vh Vl g : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["n", "Vh", "Vl", "g"]) (n3 b "tiny_y") .hot (tYB b) (.tcons n (.tcons Vh (.tcons Vl (.tcons g .tnil))))

theorem tYB_eval (b : Bool) (n Vh Vl g : Binary64) :
    (tYB b).evalP rwPool (.cons g (.cons Vl (.cons Vh (.cons n .nil)))) = tP (tY b (d64 0 < n) (tK (Vh, Vl) g)) := by
  simp only [tYB, pF2C_eval, pSqrtC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  by_cases h : d64 0 < n <;> simp only [tY, h, d64] <;> rfl

theorem tYC_eval {Γ : List Ty} (b : Bool) (n Vh Vl g : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tYC b n Vh Vl g⟫ = tP (tY b (d64 0 < ⟪n⟫) (tK (⟪Vh⟫, ⟪Vl⟫) ⟪g⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tYB_eval b _ _ _ _)

/-- `tW`. -/
def tWB : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|1 - V|, 2^-70 at least.") <|
  .ite (.lt64 (v# 1) (.f64 0x3fe0000000000000)) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  .ite (.lt64 (.f64 0x4000000000000000) (v# 1)) (pAd2C (v# 1) (v# 0) (.neg64 (.f64 0x3ff0000000000000)) (.neg64 (.f64 0x0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (t2sC (.sub64 (v# 1) (.f64 0x3ff0000000000000)) (v# 0)) <|
  .let_ "wh" (.ite (.lt64 (v# 1) (.f64 0x0)) (.neg64 (v# 1)) (v# 1)) <|
  .let_ "wl" (.ite (.lt64 (v# 2) (.f64 0x0)) (.neg64 (v# 1)) (v# 1)) <|
  .ite (.lt64 (v# 1) (.f64 0x3b90000000000000)) (.tcons (.f64 0x3b90000000000000) (.tcons (.f64 0x0) .tnil)) (.tcons (v# 1) (.tcons (v# 0) .tnil))

@[inherit_doc tWB]
def tWC {Γ : List Ty} (Vh Vl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["Vh", "Vl"]) "ellint_3_tiny_w" .hot tWB (.tcons Vh (.tcons Vl .tnil))

theorem tWB_eval (Vh Vl : Binary64) : tWB.evalP rwPool (.cons Vl (.cons Vh .nil)) = tP (tW (Vh, Vl)) := by
  simp only [tWB, pAd2C_eval, t2sC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, tW, pNeg, decide_eq_true_eq]
  change (if Vh < d64 0x3fe0000000000000 then _ else _) = _
  by_cases c1 : Vh < d64 0x3fe0000000000000
  · simp only [c1, ite_true]
  simp only [c1, ite_false]
  change (if d64 0x4000000000000000 < Vh then _ else _) = _
  by_cases c2 : d64 0x4000000000000000 < Vh
  · simp only [c2, ite_true]
  simp only [c2, ite_false]
  change (if (if (t2s (Vh - d64 0x3ff0000000000000) Vl).1 < d64 0 then _ else _) < d64 0x3b90000000000000 then _ else _) = _
  generalize t2s (Vh - d64 0x3ff0000000000000) Vl = z
  by_cases c3 : z.1 < d64 0
  · simp only [c3, ite_true]
    by_cases c4 : -z.1 < d64 0x3b90000000000000
    · simp only [c4, ite_true]
    · simp only [c4, ite_false]
  · simp only [c3, ite_false]
    by_cases c4 : z.1 < d64 0x3b90000000000000
    · simp only [c4, ite_true]
    · simp only [c4, ite_false]

theorem tWC_eval {Γ : List Ty} (Vh Vl : Exp Γ .f64) (ρ : Env Γ) : ⟪tWC Vh Vl⟫ = tP (tW (⟪Vh⟫, ⟪Vl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tWB_eval _ _)

/-- `tO`. -/
def tOB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (v# 5) (v# 4) (v# 3) (v# 2)) <|
  pMulC b (v# 1) (v# 0) (v# 3) (.mul64 (.mul64 (v# 3) (v# 2)) (.f64 0xbfc5555555555555))

@[inherit_doc tOB]
def tOC {Γ : List Ty} (b : Bool) (th tl Yh Yl X x2 : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["th", "tl", "Yh", "Yl", "X", "x2"]) (n3 b "tiny_o") .hot (tOB b)
    (.tcons th (.tcons tl (.tcons Yh (.tcons Yl (.tcons X (.tcons x2 .tnil))))))

theorem tOB_eval (b : Bool) (th tl Yh Yl X x2 : Binary64) :
    (tOB b).evalP rwPool (.cons x2 (.cons X (.cons Yl (.cons Yh (.cons tl (.cons th .nil)))))) = tP (tO b (th, tl) (Yh, Yl) X x2) := by
  cel_eval [tOB, pMulC_eval, pDivC_eval]

theorem tOC_eval {Γ : List Ty} (b : Bool) (th tl Yh Yl X x2 : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tOC b th tl Yh Yl X x2⟫ = tP (tO b (⟪th⟫, ⟪tl⟫) (⟪Yh⟫, ⟪Yl⟫) ⟪X⟫ ⟪x2⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (tOB_eval b _ _ _ _ _ _)

/-- `tinyF` from `|ν| = 1024` up. -/
def tinyHB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64] .f64 :=
  .let_ "x2" (.mul64 (v# 0) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["n1", "X", "iu"]) (tPreC (v# 2) (v# 1)) <|
  .note (.rem "V = nu sin^2(phi), D = Delta cos(phi) = 1 - h, Y^2 = |(nu - 1)(1 - m/nu)| sin^2(phi).") <|
  .unpack (ts := [.f64, .f64]) (names := ["Vh", "Vl"]) (tVC b (v# 2) (v# 1) (v# 3)) <|
  .let_ "m" (.mul64 (v# 8) (v# 8)) <|
  .let_ "m1" (.add64 (.f64 0x3ff0000000000000) (v# 0)) <|
  .let_ "g" (.mul64 (.sub64 (v# 0) (.div64 (v# 1) (v# 9))) (.mul64 (v# 8) (v# 8))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Yh", "Yl"]) (tYC b (v# 10) (v# 4) (v# 3) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Dh", "Dl"])
    (pF2C (.f64 0x3ff0000000000000) (.neg64 (.mul64 (.mul64 (.f64 0x3fe0000000000000) (v# 3)) (.mul64 (v# 11) (v# 11))))) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"])
    (.ite (.lt64 (.f64 0x0) (v# 14))
      (.unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (tWC (v# 8) (v# 7)) (lgPC b W (v# 3) (v# 2) (v# 5) (v# 4) (v# 1) (v# 0)))
      (atPC b (v# 3) (v# 2) (v# 1) (v# 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (tOC b (v# 1) (v# 0) (v# 5) (v# 4) (v# 12) (v# 14)) <|
  .mul64 (.add64 (v# 1) (v# 0)) (v# 13)

theorem tinyHB_eval (b : Bool) (W : L64Words) (k n x : Binary64) :
    (tinyHB b W).evalP rwPool (.cons x (.cons n (.cons k .nil))) = (let o := tinyO b W k n x; (o.1.1 + o.1.2) * o.2) := by
  simp only [tinyHB, tPreC_eval, tVC_eval, tYC_eval, tWC_eval, tOC_eval, lgPC_eval, atPC_eval, pF2C_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  by_cases h : d64 0 < n <;> simp only [tinyO, h, d64] <;> rfl

/-- **`tinyF`.** -/
def tinyB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64] .f64 :=
  .note (.rem "phi is so small that sin(phi)^2 = phi^2 - phi^4/3: by hand for |nu| < 1024.") <|
  .ite (.lt64 (abE (v# 1)) (.f64 0x4090000000000000))
    (.add64 (v# 0) (.mul64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0))
      (.add64 (.mul64 (v# 1) (.f64 0x3fd5555555555555)) (.mul64 (.mul64 (v# 2) (v# 2)) (.f64 0x3fc5555555555555)))))) (tinyHB b W)

@[inherit_doc tinyB]
def tinyC {Γ : List Ty} (b : Bool) (W : L64Words) (k n x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["k", "n", "x"]) (n3 b "tiny") .cold (tinyB b W) (.tcons k (.tcons n (.tcons x .tnil)))

theorem tinyB_eval (b : Bool) (W : L64Words) (k n x : Binary64) :
    (tinyB b W).evalP rwPool (.cons x (.cons n (.cons k .nil))) = tinyF b W k n x := by
  simp only [tinyB, tinyHB_eval, abE_eval, Exp.evalP, Env.get, decide_eq_true_eq, tinyF]
  rfl

theorem tinyC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (k n x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tinyC b W k n x⟫ = tinyF b W ⟪k⟫ ⟪n⟫ ⟪x⟫ :=
  (call_ev _ _ _ _ _ ρ).trans (tinyB_eval b W _ _ _)

end Mathri.Special.Ellint3.F64
