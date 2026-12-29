/-
The halvings (`halfN`, `halfH` of `Mathri.Special.Ellint3.F64.Half`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.Half
public import Mathri.Special.Ellint3.F64.LgIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `hsL`'s term. -/
def trm (b : Bool) (W : L64Words) (p p' id e : Pair) : Pair := if e.1 < d64 0xbfc604189374bc6a then tLog b W p p' id e else tTay b id e

/-- A term times a power of two. -/
def addT (S t : Pair) (c : Binary64) : Pair := rAdd S (pSc t c)

/-- The fifth halving and the weight after it. -/
def hs5 (b : Bool) (W : L64Words) (K : Pair) (s : HS) : HS × Binary64 := (hsL b W K (wt 4) s, wt 5)

/-- `halfH` and the weight after it. -/
def halfX (b : Bool) (W : L64Words) (K : Pair) (v : HV) : HS × Binary64 := (halfH b W K v, wt 10)

/-- The halvings two and three at a time. -/
def hN2 (b : Bool) (K : Pair) (v : HV) : HS := hsT b K (wt 1) (hsF b K v)

@[inherit_doc hN2]
def hN4 (b : Bool) (K : Pair) (s : HS) : HS := hsS b K (wt 3) (hsS b K (wt 2) s)

@[inherit_doc hN2]
def hL3 (b : Bool) (W : L64Words) (K : Pair) (c d e : Binary64) (s : HS) : HS := hsL b W K e (hsL b W K d (hsL b W K c s))

/-- `halfN` and `halfX` by these. -/
def halfI (b : Bool) (W : L64Words) (K s2 : Pair) (v : HV) : HS × Binary64 :=
  if (hN4 b K (hN2 b K v)).v.z.1 < d64 0x404e000000000000 * s2.1 then hs5 b W K (hN4 b K (hN2 b K v)) else (hN4 b K (hN2 b K v), wt 4)

@[inherit_doc halfI]
def halfXI (b : Bool) (W : L64Words) (K : Pair) (v : HV) : HS × Binary64 :=
  (hsL b W K (wt 9) (hL3 b W K (wt 6) (wt 7) (wt 8) (hL3 b W K (wt 3) (wt 4) (wt 5) (hL3 b W K (wt 0) (wt 1) (wt 2) (hs0 v)))), wt 10)

theorem halfN_eq (b : Bool) (W : L64Words) (K s2 : Pair) (v : HV) : halfN b W K s2 v = halfI b W K s2 v := rfl
theorem halfX_eq (b : Bool) (W : L64Words) (K : Pair) (v : HV) : halfX b W K v = halfXI b W K v := rfl

/-- The values of a state. -/
abbrev tS10 (s : HS) : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote :=
  (s.v.x.1, s.v.x.2, s.v.y.1, s.v.y.2, s.v.z.1, s.v.z.2, s.v.p.1, s.v.p.2, s.S.1, s.S.2, ())

/-- The values of a state and a weight. -/
abbrev tS11 (a : HS × Binary64) : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote :=
  (a.1.v.x.1, a.1.v.x.2, a.1.v.y.1, a.1.v.y.2, a.1.v.z.1, a.1.v.z.2, a.1.v.p.1, a.1.v.p.2, a.1.S.1, a.1.S.2, a.2, ())

theorem arm11_ev {c : Prop} [Decidable c] {x y : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote} {p q : HS × Binary64}
    (hx : x = tS11 p) (hy : y = tS11 q) : (if decide c = true then x else y) = tS11 (if c then p else q) := by
  by_cases h : c <;> simp only [h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, hx, hy]

/-- A state as it is, with the weight after four halvings. -/
def stayC {Γ : List Ty} (xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl (.tcons (.f64 0x4030000000000000) .tnil))))))))))

/-- `hRt`. -/
def hRtB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The sum l of the products of the roots a, c, e of x, y, z, and 1/((d + a)(d + c)(d + e)), d the root of p.") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pSqrtC b (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pSqrtC b (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (pSqrtC b (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pSqrtC b (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ih", "il"]) (rAddC (v# 5) (v# 4) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["fh", "fl"]) (rMulC b (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (rMulC b (v# 11) (v# 10) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (rAddC (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["jh", "jl"]) (rAddC (v# 9) (v# 8) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["kh", "kl"]) (rAddC (v# 11) (v# 10) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (rMulC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (rAddC (v# 15) (v# 14) (v# 17) (v# 16)) <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (rMulC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (.f64 0x3ff0000000000000) (.f64 0x0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pF2C (v# 1) (v# 0)) <|
  .tcons (v# 15) (.tcons (v# 14) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc hRtB]
def hRtC {Γ : List Ty} (b : Bool) (xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) (n3 b "roots") .hot (hRtB b) (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))

theorem hRtB_eval (b : Bool) (xh xl yh yl zh zl ph pl : Binary64) :
    (hRtB b).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh .nil)))))))) = ((hRt b (xh, xl) (yh, yl) (zh, zl) (ph, pl)).1.1, (hRt b (xh, xl) (yh, yl) (zh, zl) (ph, pl)).1.2, (hRt b (xh, xl) (yh, yl) (zh, zl) (ph, pl)).2.1, (hRt b (xh, xl) (yh, yl) (zh, zl) (ph, pl)).2.2, ()) := by
  cel_eval [hRtB, pF2C_eval, pDivC_eval, pSqrtC_eval, rAddC_eval, rMulC_eval]

theorem hRtC_eval {Γ : List Ty} (b : Bool) (xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hRtC b xh xl yh yl zh zl ph pl⟫ = ((hRt b (⟪xh⟫, ⟪xl⟫) (⟪yh⟫, ⟪yl⟫) (⟪zh⟫, ⟪zl⟫) (⟪ph⟫, ⟪pl⟫)).1.1, (hRt b (⟪xh⟫, ⟪xl⟫) (⟪yh⟫, ⟪yl⟫) (⟪zh⟫, ⟪zl⟫) (⟪ph⟫, ⟪pl⟫)).1.2, (hRt b (⟪xh⟫, ⟪xl⟫) (⟪yh⟫, ⟪yl⟫) (⟪zh⟫, ⟪zl⟫) (⟪ph⟫, ⟪pl⟫)).2.1, (hRt b (⟪xh⟫, ⟪xl⟫) (⟪yh⟫, ⟪yl⟫) (⟪zh⟫, ⟪zl⟫) (⟪ph⟫, ⟪pl⟫)).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hRtB_eval b _ _ _ _ _ _ _ _)

/-- `hMv`. -/
def hMvB : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (rAddC (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (rAddC (v# 11) (v# 10) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (rAddC (v# 13) (v# 12) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (rAddC (v# 15) (v# 14) (v# 7) (v# 6)) <|
  .tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))

@[inherit_doc hMvB]
def hMvC {Γ : List Ty} (lh ll xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["lh", "ll", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) "ellint_3_move" .hot hMvB (.tcons lh (.tcons ll (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))))

theorem hMvB_eval (lh ll xh xl yh yl zh zl ph pl : Binary64) :
    (hMvB).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons ll (.cons lh .nil)))))))))) = ((hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).x.1, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).x.2, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).y.1, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).y.2, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).z.1, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).z.2, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).p.1, (hMv (lh, ll) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).p.2, ()) := by
  cel_eval [hMvB, rAddC_eval]

theorem hMvC_eval {Γ : List Ty} (lh ll xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hMvC lh ll xh xl yh yl zh zl ph pl⟫ = ((hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).x.1, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).x.2, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).y.1, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).y.2, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).z.1, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).z.2, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).p.1, (hMv (⟪lh⟫, ⟪ll⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).p.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hMvB_eval _ _ _ _ _ _ _ _ _ _)

/-- `addT`. -/
def addTB : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  rAddC (v# 4) (v# 3) (.mul64 (v# 2) (v# 0)) (.mul64 (v# 1) (v# 0))

@[inherit_doc addTB]
def addTC {Γ : List Ty} (Sh Sl th tl c : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["Sh", "Sl", "th", "tl", "c"]) "ellint_3_add_term" .hot addTB (.tcons Sh (.tcons Sl (.tcons th (.tcons tl (.tcons c .tnil)))))

theorem addTB_eval (Sh Sl th tl c : Binary64) :
    (addTB).evalP rwPool (.cons c (.cons tl (.cons th (.cons Sl (.cons Sh .nil))))) = tP (addT (Sh, Sl) (th, tl) c) := by
  cel_eval [addTB, rAddC_eval]

theorem addTC_eval {Γ : List Ty} (Sh Sl th tl c : Exp Γ .f64) (ρ : Env Γ) :
    ⟪addTC Sh Sl th tl c⟫ = tP (addT (⟪Sh⟫, ⟪Sl⟫) (⟪th⟫, ⟪tl⟫) ⟪c⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (addTB_eval _ _ _ _ _)

/-- `hsF`. -/
def hsFB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "x, y, z, p -> l + x, l + y, l + z, l + p, and the term of this halving.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["lh", "ll", "dh", "dl"]) (hRtC b (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l"]) (hMvC (v# 3) (v# 2) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (tEC b (v# 21) (v# 20) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["S1h", "S1l"]) (tTayC b (v# 11) (v# 10) (v# 1) (v# 0)) <|
  .tcons (v# 11) (.tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

@[inherit_doc hsFB]
def hsFC {Γ : List Ty} (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) (n3 b "step_first") .hot (hsFB b) (.tcons Kh (.tcons Kl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))))

theorem hsFB_eval (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl : Binary64) :
    (hsFB b).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Kl (.cons Kh .nil)))))))))) = ((hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.x.1, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.x.2, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.y.1, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.y.2, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.z.1, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.z.2, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.p.1, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.p.2, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).S.1, (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).S.2, ()) := by
  cel_eval [hsFB, tEC_eval, tTayC_eval, hRtC_eval, hMvC_eval]

theorem hsFC_eval {Γ : List Ty} (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hsFC b Kh Kl xh xl yh yl zh zl ph pl⟫ = ((hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.x.1, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.x.2, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.y.1, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.y.2, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.z.1, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.z.2, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.p.1, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.p.2, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).S.1, (hsF b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hsFB_eval b _ _ _ _ _ _ _ _ _ _)

/-- `hsT`. -/
def hsTB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "As ellint_3_step_first, the term times c.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["lh", "ll", "dh", "dl"]) (hRtC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l"]) (hMvC (v# 3) (v# 2) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (tEC b (v# 24) (v# 23) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (tTayC b (v# 11) (v# 10) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["S1h", "S1l"]) (addTC (v# 17) (v# 16) (v# 1) (v# 0) (v# 26)) <|
  .tcons (v# 13) (.tcons (v# 12) (.tcons (v# 11) (.tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

@[inherit_doc hsTB]
def hsTC {Γ : List Ty} (b : Bool) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "c", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl"]) (n3 b "step") .hot (hsTB b) (.tcons Kh (.tcons Kl (.tcons c (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil)))))))))))))

theorem hsTB_eval (b : Bool) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Binary64) :
    (hsTB b).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons c (.cons Kl (.cons Kh .nil))))))))))))) = ((hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.1, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.2, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.1, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.2, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.1, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.2, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.1, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.2, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.1, (hsT b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.2, ()) := by
  cel_eval [hsTB, tEC_eval, tTayC_eval, hRtC_eval, hMvC_eval, addTC_eval]

theorem hsTC_eval {Γ : List Ty} (b : Bool) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hsTC b Kh Kl c xh xl yh yl zh zl ph pl Sh Sl⟫ = ((hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.1, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.2, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.1, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.2, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.1, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.2, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.1, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.2, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.1, (hsT b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hsTB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `hsS`. -/
def hsSB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "As ellint_3_step_first, the term times c.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["lh", "ll", "dh", "dl"]) (hRtC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l"]) (hMvC (v# 3) (v# 2) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (tSerC b (v# 24) (v# 23) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["S1h", "S1l"]) (addTC (v# 15) (v# 14) (v# 1) (v# 0) (v# 24)) <|
  .tcons (v# 11) (.tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

@[inherit_doc hsSB]
def hsSC {Γ : List Ty} (b : Bool) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "c", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl"]) (n3 b "step_low") .hot (hsSB b) (.tcons Kh (.tcons Kl (.tcons c (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil)))))))))))))

theorem hsSB_eval (b : Bool) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Binary64) :
    (hsSB b).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons c (.cons Kl (.cons Kh .nil))))))))))))) = ((hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.1, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.2, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.1, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.2, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.1, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.2, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.1, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.2, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.1, (hsS b (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.2, ()) := by
  cel_eval [hsSB, tSerC_eval, hRtC_eval, hMvC_eval, addTC_eval]

theorem hsSC_eval {Γ : List Ty} (b : Bool) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hsSC b Kh Kl c xh xl yh yl zh zl ph pl Sh Sl⟫ = ((hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.1, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.2, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.1, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.2, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.1, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.2, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.1, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.2, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.1, (hsS b (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hsSB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `trm`. -/
def trmB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.lt64 (v# 1) (.f64 0xbfc604189374bc6a)) (tLogC b W (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) (tTayC b (v# 3) (v# 2) (v# 1) (v# 0))

@[inherit_doc trmB]
def trmC {Γ : List Ty} (b : Bool) (W : L64Words) (ph pl qh ql dh dl eh el : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql", "dh", "dl", "eh", "el"]) (n3 b "term") .hot (trmB b W) (.tcons ph (.tcons pl (.tcons qh (.tcons ql (.tcons dh (.tcons dl (.tcons eh (.tcons el .tnil))))))))

theorem trmB_eval (b : Bool) (W : L64Words) (ph pl qh ql dh dl eh el : Binary64) :
    (trmB b W).evalP rwPool (.cons el (.cons eh (.cons dl (.cons dh (.cons ql (.cons qh (.cons pl (.cons ph .nil)))))))) = tP (trm b W (ph, pl) (qh, ql) (dh, dl) (eh, el)) := by
  simp only [trmB, tLogC_eval, tTayC_eval, tP, Exp.evalP, Env.get]
  exact arm_ev rfl rfl

theorem trmC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (ph pl qh ql dh dl eh el : Exp Γ .f64) (ρ : Env Γ) :
    ⟪trmC b W ph pl qh ql dh dl eh el⟫ = tP (trm b W (⟪ph⟫, ⟪pl⟫) (⟪qh⟫, ⟪ql⟫) (⟪dh⟫, ⟪dl⟫) (⟪eh⟫, ⟪el⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (trmB_eval b W _ _ _ _ _ _ _ _)

/-- `hsL`. -/
def hsLB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "As ellint_3_step, with the logarithm for a term far from 0.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["lh", "ll", "dh", "dl"]) (hRtC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l"]) (hMvC (v# 3) (v# 2) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (tEC b (v# 24) (v# 23) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (trmC b W (v# 17) (v# 16) (v# 3) (v# 2) (v# 11) (v# 10) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["S1h", "S1l"]) (addTC (v# 17) (v# 16) (v# 1) (v# 0) (v# 26)) <|
  .tcons (v# 13) (.tcons (v# 12) (.tcons (v# 11) (.tcons (v# 10) (.tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

@[inherit_doc hsLB]
def hsLC {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "c", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl"]) (n3 b "step_far") .cold (hsLB b W) (.tcons Kh (.tcons Kl (.tcons c (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil)))))))))))))

theorem hsLB_eval (b : Bool) (W : L64Words) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Binary64) :
    (hsLB b W).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons c (.cons Kl (.cons Kh .nil))))))))))))) = ((hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.1, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.2, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.1, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.2, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.1, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.2, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.1, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.2, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.1, (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.2, ()) := by
  cel_eval [hsLB, tEC_eval, hRtC_eval, hMvC_eval, addTC_eval, trmC_eval]

theorem hsLC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl c xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hsLC b W Kh Kl c xh xl yh yl zh zl ph pl Sh Sl⟫ = ((hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.1, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.2, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.1, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.2, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.1, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.2, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.1, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.2, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.1, (hsL b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hsLB_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `hs5`. -/
def hs5B (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l", "S1h", "S1l"]) (hsLC b W (v# 11) (v# 10) (.f64 0x4030000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.f64 0x4040000000000000) .tnil))))))))))

@[inherit_doc hs5B]
def hs5C {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl"]) (n3 b "step_fifth") .hot (hs5B b W) (.tcons Kh (.tcons Kl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil))))))))))))

theorem hs5B_eval (b : Bool) (W : L64Words) (Kh Kl xh xl yh yl zh zl ph pl Sh Sl : Binary64) :
    (hs5B b W).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Kl (.cons Kh .nil)))))))))))) = ((hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.x.1, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.x.2, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.y.1, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.y.2, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.z.1, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.z.2, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.p.1, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.v.p.2, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.S.1, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).1.S.2, (hs5 b W (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).2, ()) := by
  cel_eval [hs5B, hsLC_eval]

theorem hs5C_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hs5C b W Kh Kl xh xl yh yl zh zl ph pl Sh Sl⟫ = ((hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.x.1, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.x.2, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.y.1, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.y.2, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.z.1, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.z.2, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.p.1, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.v.p.2, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.S.1, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).1.S.2, (hs5 b W (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hs5B_eval b W _ _ _ _ _ _ _ _ _ _ _ _)

attribute [local irreducible] hsF hsT hsS hsL

/-- `hN2`. -/
def hN2B (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "The first two halvings.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l", "S1h", "S1l"]) (hsFC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  hsTC b (v# 19) (v# 18) (.f64 0x4000000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc hN2B]
def hN2C {Γ : List Ty} (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) (n3 b "halve_two") .hot (hN2B b) (.tcons Kh (.tcons Kl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))))

theorem hN2B_eval (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl : Binary64) :
    (hN2B b).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Kl (.cons Kh .nil)))))))))) = ((hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.x.1, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.x.2, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.y.1, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.y.2, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.z.1, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.z.2, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.p.1, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).v.p.2, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).S.1, (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).S.2, ()) := by
  unfold hN2B hN2
  refine (note_ev _ _).trans ?_
  refine unpack10_ev (show _ = tS10 (hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩) from hsFC_eval b _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hsF b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩ = s1
  exact hsTC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem hN2C_eval {Γ : List Ty} (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hN2C b Kh Kl xh xl yh yl zh zl ph pl⟫ = ((hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.x.1, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.x.2, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.y.1, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.y.2, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.z.1, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.z.2, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.p.1, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).v.p.2, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).S.1, (hN2 b (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hN2B_eval b _ _ _ _ _ _ _ _ _ _)

/-- `hN4`. -/
def hN4B (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "The third and the fourth.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l", "S1h", "S1l"]) (hsSC b (v# 11) (v# 10) (.f64 0x4010000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  hsSC b (v# 21) (v# 20) (.f64 0x4020000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc hN4B]
def hN4C {Γ : List Ty} (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl"]) (n3 b "halve_low") .hot (hN4B b) (.tcons Kh (.tcons Kl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil))))))))))))

theorem hN4B_eval (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl Sh Sl : Binary64) :
    (hN4B b).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Kl (.cons Kh .nil)))))))))))) = ((hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.1, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.2, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.1, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.2, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.1, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.2, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.1, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.2, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.1, (hN4 b (Kh, Kl) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.2, ()) := by
  unfold hN4B hN4
  refine (note_ev _ _).trans ?_
  refine unpack10_ev (show _ = tS10 (hsS b (Kh, Kl) (wt 2) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩) from hsSC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hsS b (Kh, Kl) (wt 2) ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩ = s1
  exact hsSC_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem hN4C_eval {Γ : List Ty} (b : Bool) (Kh Kl xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hN4C b Kh Kl xh xl yh yl zh zl ph pl Sh Sl⟫ = ((hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.1, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.2, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.1, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.2, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.1, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.2, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.1, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.2, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.1, (hN4 b (⟪Kh⟫, ⟪Kl⟫) ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hN4B_eval b _ _ _ _ _ _ _ _ _ _ _ _)

attribute [local irreducible] hN2 hN4 hs5

/-- `halfN`. -/
def halfNB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "Four halvings, and a fifth where z is below 60 s.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x2h", "x2l", "y2h", "y2l", "z2h", "z2l", "p2h", "p2l", "S2h", "S2l"]) (hN2C b (v# 11) (v# 10) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x4h", "x4l", "y4h", "y4l", "z4h", "z4l", "p4h", "p4l", "S4h", "S4l"]) (hN4C b (v# 21) (v# 20) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .ite (.lt64 (v# 5) (.mul64 (.f64 0x404e000000000000) (v# 29))) (hs5C b W (v# 31) (v# 30) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) (stayC (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))

@[inherit_doc halfNB]
def halfNC {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl sh sl xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "sh", "sl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) (n3 b "halve") .hot (halfNB b W) (.tcons Kh (.tcons Kl (.tcons sh (.tcons sl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))))))

theorem halfNB_eval (b : Bool) (W : L64Words) (Kh Kl sh sl xh xl yh yl zh zl ph pl : Binary64) :
    (halfNB b W).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons sl (.cons sh (.cons Kl (.cons Kh .nil)))))))))))) = ((halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.x.1, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.x.2, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.y.1, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.y.2, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.z.1, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.z.2, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.p.1, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.p.2, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.S.1, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.S.2, (halfN b W (Kh, Kl) (sh, sl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).2, ()) := by
  rw [halfN_eq]
  unfold halfNB halfI
  refine (note_ev _ _).trans ?_
  refine unpack10_ev (show _ = tS10 (hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩) from hN2C_eval b _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hN2 b (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩ = s2
  refine unpack10_ev (show _ = tS10 (hN4 b (Kh, Kl) s2) from hN4C_eval b _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hN4 b (Kh, Kl) s2 = s4
  exact arm11_ev (show _ = tS11 (hs5 b W (Kh, Kl) s4) from hs5C_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _) (show _ = tS11 (s4, wt 4) from rfl)

theorem halfNC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl sh sl xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪halfNC b W Kh Kl sh sl xh xl yh yl zh zl ph pl⟫ = ((halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.x.1, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.x.2, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.y.1, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.y.2, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.z.1, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.z.2, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.p.1, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.p.2, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.S.1, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.S.2, (halfN b W (⟪Kh⟫, ⟪Kl⟫) (⟪sh⟫, ⟪sl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (halfNB_eval b W _ _ _ _ _ _ _ _ _ _ _ _)

/-- `hL3`. -/
def hL3B (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l", "S1h", "S1l"]) (hsLC b W (v# 14) (v# 13) (v# 12) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x2h", "x2l", "y2h", "y2l", "z2h", "z2l", "p2h", "p2l", "S2h", "S2l"]) (hsLC b W (v# 24) (v# 23) (v# 21) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  hsLC b W (v# 34) (v# 33) (v# 30) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc hL3B]
def hL3C {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl c d e xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "c", "d", "e", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl", "Sh", "Sl"]) (n3 b "hard_three") .cold (hL3B b W) (.tcons Kh (.tcons Kl (.tcons c (.tcons d (.tcons e (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl (.tcons Sh (.tcons Sl .tnil)))))))))))))))

theorem hL3B_eval (b : Bool) (W : L64Words) (Kh Kl c d e xh xl yh yl zh zl ph pl Sh Sl : Binary64) :
    (hL3B b W).evalP rwPool (.cons Sl (.cons Sh (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons e (.cons d (.cons c (.cons Kl (.cons Kh .nil))))))))))))))) = ((hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.1, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.x.2, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.1, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.y.2, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.1, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.z.2, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.1, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).v.p.2, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.1, (hL3 b W (Kh, Kl) c d e ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩).S.2, ()) := by
  unfold hL3B hL3
  refine unpack10_ev (show _ = tS10 (hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩) from hsLC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hsL b W (Kh, Kl) c ⟨⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩, (Sh, Sl)⟩ = s1
  refine unpack10_ev (show _ = tS10 (hsL b W (Kh, Kl) d s1) from hsLC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hsL b W (Kh, Kl) d s1 = s2
  exact hsLC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem hL3C_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl c d e xh xl yh yl zh zl ph pl Sh Sl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪hL3C b W Kh Kl c d e xh xl yh yl zh zl ph pl Sh Sl⟫ = ((hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.1, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.x.2, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.1, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.y.2, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.1, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.z.2, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.1, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).v.p.2, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.1, (hL3 b W (⟪Kh⟫, ⟪Kl⟫) ⟪c⟫ ⟪d⟫ ⟪e⟫ ⟨⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩, (⟪Sh⟫, ⟪Sl⟫)⟩).S.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (hL3B_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

attribute [local irreducible] hL3

/-- `halfH`. -/
def halfXB (b : Bool) (W : L64Words) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "Ten halvings, for phi next to pi/2 and k next to 1.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x3h", "x3l", "y3h", "y3l", "z3h", "z3l", "p3h", "p3l", "S3h", "S3l"]) (hL3C b W (v# 9) (v# 8) (.f64 0x3ff0000000000000) (.f64 0x4000000000000000) (.f64 0x4010000000000000) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0) (.f64 0x0) (.f64 0x0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x6h", "x6l", "y6h", "y6l", "z6h", "z6l", "p6h", "p6l", "S6h", "S6l"]) (hL3C b W (v# 19) (v# 18) (.f64 0x4020000000000000) (.f64 0x4030000000000000) (.f64 0x4040000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x9h", "x9l", "y9h", "y9l", "z9h", "z9l", "p9h", "p9l", "S9h", "S9l"]) (hL3C b W (v# 29) (v# 28) (.f64 0x4050000000000000) (.f64 0x4060000000000000) (.f64 0x4070000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["x1h", "x1l", "y1h", "y1l", "z1h", "z1l", "p1h", "p1l", "S1h", "S1l"]) (hsLC b W (v# 39) (v# 38) (.f64 0x4080000000000000) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .tcons (v# 9) (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.f64 0x4090000000000000) .tnil))))))))))

@[inherit_doc halfXB]
def halfXC {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl xh xl yh yl zh zl ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Kh", "Kl", "xh", "xl", "yh", "yl", "zh", "zl", "ph", "pl"]) (n3 b "hard") .cold (halfXB b W) (.tcons Kh (.tcons Kl (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons zh (.tcons zl (.tcons ph (.tcons pl .tnil))))))))))

theorem halfXB_eval (b : Bool) (W : L64Words) (Kh Kl xh xl yh yl zh zl ph pl : Binary64) :
    (halfXB b W).evalP rwPool (.cons pl (.cons ph (.cons zl (.cons zh (.cons yl (.cons yh (.cons xl (.cons xh (.cons Kl (.cons Kh .nil)))))))))) = ((halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.x.1, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.x.2, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.y.1, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.y.2, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.z.1, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.z.2, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.p.1, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.v.p.2, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.S.1, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).1.S.2, (halfX b W (Kh, Kl) ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩).2, ()) := by
  rw [halfX_eq]
  unfold halfXB halfXI
  refine (note_ev _ _).trans ?_
  refine unpack10_ev (show _ = tS10 (hL3 b W (Kh, Kl) (wt 0) (wt 1) (wt 2) (hs0 ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩)) from hL3C_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hL3 b W (Kh, Kl) (wt 0) (wt 1) (wt 2) (hs0 ⟨(xh, xl), (yh, yl), (zh, zl), (ph, pl)⟩) = s3
  refine unpack10_ev (show _ = tS10 (hL3 b W (Kh, Kl) (wt 3) (wt 4) (wt 5) s3) from hL3C_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hL3 b W (Kh, Kl) (wt 3) (wt 4) (wt 5) s3 = s6
  refine unpack10_ev (show _ = tS10 (hL3 b W (Kh, Kl) (wt 6) (wt 7) (wt 8) s6) from hL3C_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  generalize hL3 b W (Kh, Kl) (wt 6) (wt 7) (wt 8) s6 = s9
  refine unpack10_ev (show _ = tS10 (hsL b W (Kh, Kl) (wt 9) s9) from hsLC_eval b W _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  rfl

theorem halfXC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (Kh Kl xh xl yh yl zh zl ph pl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪halfXC b W Kh Kl xh xl yh yl zh zl ph pl⟫ = ((halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.x.1, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.x.2, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.y.1, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.y.2, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.z.1, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.z.2, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.p.1, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.v.p.2, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.S.1, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).1.S.2, (halfX b W (⟪Kh⟫, ⟪Kl⟫) ⟨(⟪xh⟫, ⟪xl⟫), (⟪yh⟫, ⟪yl⟫), (⟪zh⟫, ⟪zl⟫), (⟪ph⟫, ⟪pl⟫)⟩).2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (halfXB_eval b W _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.Ellint3.F64
