/-
The ends of the halvings (`hEnd`, `fEnd` of `Mathri.Special.Ellint3.F64.End` and `EndF`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.End
public import Mathri.Special.Ellint3.F64.EndF
public import Mathri.Special.Ellint3.F64.HalvIR
public import Mathri.Special.Ellint3.F64.Ser

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `hEnd` on the parts of the state that it uses. -/
def hEndP (b : Bool) (s2 m N A3 : Pair) (w : Binary64) (p S : Pair) : Pair := hEnd b s2 m N A3 w ⟨⟨p, p, p, p⟩, S⟩

/-- The end of `core3`. -/
def coreE (b : Bool) (sn s2 m N : Pair) (s : HS) (w : Binary64) : Pair × Pair :=
  let A3 := hA s.v
  (pMul b (pMul b N s2) (pMul b sn (hEndP b s2 m N A3 w s.v.p s.S)), fEnd b sn s2 m A3 w)

/-- `qe`. -/
def serXC {Γ : List Ty} (b : Bool) (t m n : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["n", "m", "t"]) (n3 b "series") .hot
    (kIR (Γ := []) (if b then qeOps else qeOpsN) qeC 3) (.tcons n (.tcons m (.tcons t .tnil)))

theorem serXC_eval {Γ : List Ty} (b : Bool) (t m n : Exp Γ .f64) (ρ : Env Γ) : ⟪serXC b t m n⟫ = qe b ⟪t⟫ ⟪m⟫ ⟪n⟫ :=
  kIR_eval (Γ := []) (if b then qeOps else qeOpsN) qeC 3 rwPool (.cons ⟪t⟫ (.cons ⟪m⟫ (.cons ⟪n⟫ .nil)))

/-- `ge`. -/
def serFC {Γ : List Ty} (b : Bool) (t m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["m", "t"]) (n3 b "series_f") .hot
    (kIR (Γ := []) (if b then geOps else geOpsN) geC 2) (.tcons m (.tcons t .tnil))

theorem serFC_eval {Γ : List Ty} (b : Bool) (t m : Exp Γ .f64) (ρ : Env Γ) : ⟪serFC b t m⟫ = ge b ⟪t⟫ ⟪m⟫ :=
  kIR_eval (Γ := []) (if b then geOps else geOpsN) geC 2 rwPool (.cons ⟪t⟫ (.cons ⟪m⟫ .nil))

/-- `endE`. -/
def endEB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "q" (.mul64 (v# 2) (.div64 (.f64 0x400dd072035297c2) (.mul64 (v# 4) (.sqrt64 (v# 4))))) <|
  .tcons (v# 0) (.tcons (.mul64 (v# 0) (pFmIR b (.mul64 (.f64 0xbff8000000000000) (v# 2)) (v# 4) (v# 1))) .tnil)

@[inherit_doc endEB]
def endEC {Γ : List Ty} (b : Bool) (Bh Bl w i f : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["Bh", "Bl", "w", "i", "f"]) (n3 b "end_term") .hot (endEB b) (.tcons Bh (.tcons Bl (.tcons w (.tcons i (.tcons f .tnil)))))

theorem endEB_eval (b : Bool) (Bh Bl w i f : Binary64) :
    (endEB b).evalP rwPool (.cons f (.cons i (.cons w (.cons Bl (.cons Bh .nil))))) = tP (endE b (Bh, Bl) w i f) := by
  cel_eval [endEB]

theorem endEC_eval {Γ : List Ty} (b : Bool) (Bh Bl w i f : Exp Γ .f64) (ρ : Env Γ) :
    ⟪endEC b Bh Bl w i f⟫ = tP (endE b (⟪Bh⟫, ⟪Bl⟫) ⟪w⟫ ⟪i⟫ ⟪f⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (endEB_eval b _ _ _ _ _)

/-- `hEnd`. -/
def hEndB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The sum of the terms and what remains, by the series at the mean B.") <|
  .unpack (ts := [.f64, .f64]) (names := ["bh", "bl"]) (rAddC (v# 6) (v# 5) (.mul64 (v# 3) (.f64 0x4000000000000000)) (.mul64 (v# 2) (.f64 0x4000000000000000))) <|
  .unpack (ts := [.f64, .f64]) (names := ["Bh", "Bl"]) (pF2C (v# 1) (v# 0)) <|
  .let_ "i" (.div64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (endEC b (v# 2) (v# 1) (v# 9) (v# 0) (serXC b (.mul64 (v# 17) (v# 0)) (v# 15) (v# 13))) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (rAddC (.mul64 (v# 8) (.f64 0x4000000000000000)) (.mul64 (v# 7) (.f64 0x4000000000000000)) (v# 1) (v# 0)) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc hEndB]
def hEndC {Γ : List Ty} (b : Bool) (sh sl mh ml Nh Nl Ah Al w ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "mh", "ml", "Nh", "Nl", "Ah", "Al", "w", "ph", "pl", "Sh", "Sl"]) (n3 b "end") .hot (hEndB b) (.tcons sh (.tcons sl (.tcons mh (.tcons ml (.tcons Nh (.tcons Nl (.tcons Ah (.tcons Al (.tcons w (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil)))))))))))))

theorem hEndB_eval (b : Bool) (sh sl mh ml Nh Nl Ah Al w ph pl Sh Sl : Binary64) :
    (hEndB b).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons w (.cons Al (.cons Ah (.cons Nl (.cons Nh (.cons ml (.cons mh (.cons sl (.cons sh .nil))))))))))))) = tP (hEndP b (sh, sl) (mh, ml) (Nh, Nl) (Ah, Al) w (ph, pl) (Sh, Sl)) := by
  cel_eval [hEndB, pF2C_eval, rAddC_eval, serXC_eval, endEC_eval]

theorem hEndC_eval {Γ : List Ty} (b : Bool) (sh sl mh ml Nh Nl Ah Al w ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hEndC b sh sl mh ml Nh Nl Ah Al w ph pl Sh Sl⟫ = tP (hEndP b (⟪sh⟫, ⟪sl⟫) (⟪mh⟫, ⟪ml⟫) (⟪Nh⟫, ⟪Nl⟫) (⟪Ah⟫, ⟪Al⟫) ⟪w⟫ (⟪ph⟫, ⟪pl⟫) (⟪Sh⟫, ⟪Sl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (hEndB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `fEnd`. -/
def fEndB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "F by the series at the mean A/3.") <|
  .let_ "f" (serFC b (.div64 (v# 6) (v# 2)) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pMulC b (v# 3) (v# 2) (.f64 0x3fd5555555555555) (.f64 0x3c75555555555555)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (.mul64 (v# 13) (v# 5)) (.mul64 (v# 12) (v# 5)) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Fh", "Fl"]) (pF2C (v# 1) (v# 0)) <|
  pF2C (v# 1) (pFmIR b (v# 1) (v# 8) (v# 0))

@[inherit_doc fEndB]
def fEndC {Γ : List Ty} (b : Bool) (nh nl sh sl mh ml Ah Al w : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["nh", "nl", "sh", "sl", "mh", "ml", "Ah", "Al", "w"]) (n3 b "end_f") .hot (fEndB b) (.tcons nh (.tcons nl (.tcons sh (.tcons sl (.tcons mh (.tcons ml (.tcons Ah (.tcons Al (.tcons w .tnil)))))))))

theorem fEndB_eval (b : Bool) (nh nl sh sl mh ml Ah Al w : Binary64) :
    (fEndB b).evalP rwPool (.cons w (.cons Al (.cons Ah (.cons ml (.cons mh (.cons sl (.cons sh (.cons nl (.cons nh .nil))))))))) = tP (fEnd b (nh, nl) (sh, sl) (mh, ml) (Ah, Al) w) := by
  cel_eval [fEndB, pF2C_eval, pMulC_eval, pDivC_eval, pSqrtC_eval, serFC_eval]

theorem fEndC_eval {Γ : List Ty} (b : Bool) (nh nl sh sl mh ml Ah Al w : Exp Γ .f64) (ρ : Env Γ) :
    ⟪fEndC b nh nl sh sl mh ml Ah Al w⟫ = tP (fEnd b (⟪nh⟫, ⟪nl⟫) (⟪sh⟫, ⟪sl⟫) (⟪mh⟫, ⟪ml⟫) (⟪Ah⟫, ⟪Al⟫) ⟪w⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (fEndB_eval b _ _ _ _ _ _ _ _ _)

/-- `coreE`. -/
def coreEB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "From sin, its square and the last state: N times the integral of sin^2/(1 - N sin^2), and F.") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (rAddC (v# 10) (v# 9) (v# 8) (v# 7)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (rAddC (v# 1) (v# 0) (v# 8) (v# 7)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ah", "Al"]) (pF2C (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (hEndC b (v# 22) (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 1) (v# 0) (v# 6) (v# 10) (v# 9) (v# 8) (v# 7)) <|
  .unpack (ts := [.f64, .f64]) (names := ["fh", "fl"]) (fEndC b (v# 26) (v# 25) (v# 24) (v# 23) (v# 22) (v# 21) (v# 3) (v# 2) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pMulC b (v# 22) (v# 21) (v# 26) (v# 25)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ih", "il"]) (pMulC b (v# 30) (v# 29) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Xh", "Xl"]) (pMulC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 7) (.tcons (v# 6) .tnil)))

@[inherit_doc coreEB]
def coreEC {Γ : List Ty} (b : Bool) (sh sl qh ql mh ml Nh Nl xh xl yh yl zh zl ph pl Sh Sl w : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "qh", "ql", "mh", "ml", "Nh", "Nl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl", "w"]) (n3 b "core_end") .hot (coreEB b) (.tcons sh (.tcons sl (.tcons qh (.tcons ql (.tcons mh (.tcons ml (.tcons Nh (.tcons Nl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl (.tcons w .tnil)))))))))))))))))))

theorem coreEB_eval (b : Bool) (sh sl qh ql mh ml Nh Nl xh xl yh yl zh zl ph pl Sh Sl w : Binary64) :
    (coreEB b).evalP rwPool (.cons w (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Nl (.cons Nh (.cons ml (.cons mh (.cons ql (.cons qh (.cons sl (.cons sh .nil))))))))))))))))))) = ((coreE b (sh, sl) (qh, ql) (mh, ml) (Nh, Nl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩ w).1.1, (coreE b (sh, sl) (qh, ql) (mh, ml) (Nh, Nl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩ w).1.2, (coreE b (sh, sl) (qh, ql) (mh, ml) (Nh, Nl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩ w).2.1, (coreE b (sh, sl) (qh, ql) (mh, ml) (Nh, Nl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩ w).2.2, ()) := by
  cel_eval [coreEB, pF2C_eval, pMulC_eval, rAddC_eval, hEndC_eval, fEndC_eval]

theorem coreEC_eval {Γ : List Ty} (b : Bool) (sh sl qh ql mh ml Nh Nl xh xl yh yl zh zl ph pl Sh Sl w : Exp Γ .f64) (ρ : Env Γ) :
    ⟪coreEC b sh sl qh ql mh ml Nh Nl xh xl yh yl zh zl ph pl Sh Sl w⟫ = ((coreE b (⟪sh⟫, ⟪sl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Nh⟫, ⟪Nl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩ ⟪w⟫).1.1, (coreE b (⟪sh⟫, ⟪sl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Nh⟫, ⟪Nl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩ ⟪w⟫).1.2, (coreE b (⟪sh⟫, ⟪sl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Nh⟫, ⟪Nl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩ ⟪w⟫).2.1, (coreE b (⟪sh⟫, ⟪sl⟫) (⟪qh⟫, ⟪ql⟫) (⟪mh⟫, ⟪ml⟫) (⟪Nh⟫, ⟪Nl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩ ⟪w⟫).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (coreEB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.Ellint3.F64
