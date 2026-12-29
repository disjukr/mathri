/-
The program of the incomplete elliptic integrals in binary64, part 3: the argument, the last step and the sums of `E`, each a body `…B`
with its value `…B_eval` and a call `…C` (`Mathri.Special.F64.EllIR`).
-/
module

public import Mathri.Special.F64.EllIRFast
public import Mathri.Special.F64.EllT
public import Mathri.Special.F64.EllSlow
public import Mathri.Special.F64.EllHalf
public import Mathri.Special.F64.EllThSlow
public import Mathri.Special.F64.EllAccS
public import Mathri.Special.F64.EllScale
public import Mathri.Special.F64.EllArgZ
public import Mathri.Special.F64.EllOne

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.Ci.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- The values of a step of `E` as those of a tuple. -/
abbrev tV (e : EV) : (Ty.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]).denote :=
  (e.g.a.1, e.g.a.2, e.g.b.1, e.g.b.2, e.g.U.1, e.g.U.2, e.g.V.1, e.g.V.2, e.g.C2.1, e.g.C2.2, e.D.1, e.D.2, e.T.1, e.T.2, e.W.1, e.W.2, e.pw, ())

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `alF`. -/
def alC {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (nm b "ell_poly_atan8") .hot (alIR b) (.tcons m .tnil)

theorem alC_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : (alC b m).evalP rwPool ρ = alF b (m.evalP rwPool ρ) :=
  alIR_eval b rwPool _ .nil

/-- `lnPair`. -/
def lnC {Γ : List Ty} (b : Bool) (W : L64Words) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "ell_log") .dontCare (lnPairIR b W) (.tcons x .tnil)

theorem lnC_eval {Γ : List Ty} (b : Bool) (W : L64Words) (x : Exp Γ .f64) (ρ : Env Γ) :
    (lnC b W x).evalP rwPool ρ = ((lnPair b W (x.evalP rwPool ρ)).1, (lnPair b W (x.evalP rwPool ρ)).2, ()) :=
  lnPairIR_eval b W rwPool _ .nil

/-- `tAcc` from the values it takes. -/
def tAccA (b : Bool) (s U V C D T : Pair) (u : Binary64) : Pair := pAd2 T (pScl u (tTerm b s (pSqrt b C) D U (pAd2 U V)))

theorem tAcc_eq (b : Bool) (s : Pair) (e : EV) : tAcc b s e = tAccA b s e.g.U e.g.V e.g.C2 e.D e.T e.pw := rfl

/-! ### Values, a binding at a time

The value of a long body: `unpackN_ev` replaces what a binding binds by its value, which is then a variable on both sides. (By `simp`
or `rfl` alone the kernel compares the whole again and again.) -/

section
variable {Γ : List Ty} {t : Ty} {ρ : Env Γ}

theorem let_ev {s : Ty} (n : String) (e : Exp Γ s) (body : Exp (s :: Γ) t) {v} (h : e.evalP rwPool ρ = v) :
    (Exp.let_ n e body).evalP rwPool ρ = body.evalP rwPool (.cons v ρ) := by subst h; rfl
theorem note_ev (n : Note) (e : Exp Γ t) : (Exp.note n e).evalP rwPool ρ = e.evalP rwPool ρ := rfl
theorem unpack2_ev {e : Exp Γ (.tup [.f64, .f64])} {body : Exp (.f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, ())) (h2 : body.evalP rwPool (.cons v1 (.cons v0 ρ)) = r) :
    (Exp.unpack (ts := [.f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64]) v)) h
theorem unpack4_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, ())) (h2 : body.evalP rwPool (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ)))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64]) v)) h
theorem unpack5_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 v4 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, ())) (h2 : body.evalP rwPool (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64]) v)) h
theorem unpack7_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 v4 v5 v6 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, v5, v6, ())) (h2 : body.evalP rwPool (.cons v6 (.cons v5 (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ))))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) v)) h
theorem unpack10_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, ())) (h2 : body.evalP rwPool (.cons v9 (.cons v8 (.cons v7 (.cons v6 (.cons v5 (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ)))))))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) v)) h
theorem unpack11_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, ())) (h2 : body.evalP rwPool (.cons v10 (.cons v9 (.cons v8 (.cons v7 (.cons v6 (.cons v5 (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ))))))))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) v)) h
theorem unpack13_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, ())) (h2 : body.evalP rwPool (.cons v12 (.cons v11 (.cons v10 (.cons v9 (.cons v8 (.cons v7 (.cons v6 (.cons v5 (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ))))))))))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) v)) h
theorem unpack17_ev {e : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) t} {names : List String} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : Binary64} {r : t.denote}
    (h : e.evalP rwPool ρ = (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, ())) (h2 : body.evalP rwPool (.cons v16 (.cons v15 (.cons v14 (.cons v13 (.cons v12 (.cons v11 (.cons v10 (.cons v9 (.cons v8 (.cons v7 (.cons v6 (.cons v5 (.cons v4 (.cons v3 (.cons v2 (.cons v1 (.cons v0 ρ))))))))))))))))) = r) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) e body names).evalP rwPool ρ = r := by
  subst h2; exact congrArg (fun v => body.evalP rwPool (ρ.pushT (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) v)) h

end

/-- `argF`. -/
def argFB (b : Bool) : Exp [.f64] (.tup [.f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "phi = n*pi + j*r with r in [0, pi/2]: s = sin(r) and c = cos(r) in pairs, and j = 1 or -1.") <|
  .unpack (ts := [.u32, .f64, .f64]) (names := ["n", "rh", "rl"]) (redCall b (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Sh", "Sl"]) (kpCall (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Th", "Tl"]) (kpCall (.iadd (v# 4) (.word 64#32)) (v# 3) (v# 2)) <|
  .let_ "u" (.and (.bits64 (v# 3)) (.word 0x8000000000000000#64)) <|
  .let_ "v" (.and (.bits64 (v# 2)) (.word 0x8000000000000000#64)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pF2C (.ofBits64 (.xor (.bits64 (v# 5)) (v# 1))) (.ofBits64 (.xor (.bits64 (v# 4)) (v# 1)))) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pF2C (.ofBits64 (.xor (.bits64 (v# 5)) (v# 2))) (.ofBits64 (.xor (.bits64 (v# 4)) (v# 2)))) <|
  .tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.ofBits64 (.or (.word 0x3ff0000000000000#64) (.xor (v# 5) (v# 4)))) .tnil))))

@[inherit_doc argFB]
def argFC {Γ : List Ty} (b : Bool) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "ell_arg") .hot (argFB b) (.tcons x .tnil)

theorem argFB_eval (b : Bool) (x : Binary64) :
    (argFB b).evalP rwPool (.cons x .nil) = ((argF b x).1.1, (argF b x).1.2, (argF b x).2.1.1, (argF b x).2.1.2, (argF b x).2.2, ()) := by
  ir_eval [argFB, pF2C_eval, redCall_eval, kpCall_eval]

theorem argFC_eval {Γ : List Ty} (b : Bool) (x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪argFC b x⟫ = ((argF b ⟪x⟫).1.1, (argF b ⟪x⟫).1.2, (argF b ⟪x⟫).2.1.1, (argF b ⟪x⟫).2.1.2, (argF b ⟪x⟫).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (argFB_eval b _)

/-- `argF` and `redZ`. -/
def argZB (b : Bool) : Exp [.f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .note (.rem "As ell_arg, with z = j*r.") <|
  .unpack (ts := [.u32, .f64, .f64]) (names := ["n", "rh", "rl"]) (redCall b (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Sh", "Sl"]) (kpCall (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Th", "Tl"]) (kpCall (.iadd (v# 4) (.word 64#32)) (v# 3) (v# 2)) <|
  .let_ "u" (.and (.bits64 (v# 3)) (.word 0x8000000000000000#64)) <|
  .let_ "v" (.and (.bits64 (v# 2)) (.word 0x8000000000000000#64)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pF2C (.ofBits64 (.xor (.bits64 (v# 5)) (v# 1))) (.ofBits64 (.xor (.bits64 (v# 4)) (v# 1)))) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pF2C (.ofBits64 (.xor (.bits64 (v# 5)) (v# 2))) (.ofBits64 (.xor (.bits64 (v# 4)) (v# 2)))) <|
  .let_ "J" (.sub64 (.ofBits64 (.or (.word 0x4330000000000000#64) (.zext (.and (.isub (.iadd (v# 12) (.word 64#32)) (.trunc (.shr (v# 4) 56))) (.word 255#32))))) (.f64 0x4330000000000040)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (t2sC (.mul64 (v# 0) (.f64 0x3f9921fb54442d00)) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pF2C (v# 1) (.add64 (v# 0) (.add64 (.mul64 (v# 2) (.f64 0x3c98469898cc5170)) (v# 13)))) <|
  .tcons (v# 8) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) (.tcons (.ofBits64 (.or (.word 0x3ff0000000000000#64) (.xor (v# 10) (v# 9)))) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))

@[inherit_doc argZB]
def argZC {Γ : List Ty} (b : Bool) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "ell_arg_far") .hot (argZB b) (.tcons x .tnil)

theorem argZB_eval (b : Bool) (x : Binary64) :
    (argZB b).evalP rwPool (.cons x .nil) = ((argF b x).1.1, (argF b x).1.2, (argF b x).2.1.1, (argF b x).2.1.2, (argF b x).2.2, (redZ b x).1, (redZ b x).2, ()) := by
  ir_eval [argZB, t2sC_eval, pF2C_eval, redCall_eval, kpCall_eval]

theorem argZC_eval {Γ : List Ty} (b : Bool) (x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪argZC b x⟫ = ((argF b ⟪x⟫).1.1, (argF b ⟪x⟫).1.2, (argF b ⟪x⟫).2.1.1, (argF b ⟪x⟫).2.1.2, (argF b ⟪x⟫).2.2, (redZ b ⟪x⟫).1, (redZ b ⟪x⟫).2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (argZB_eval b _)

/-- `scP`. -/
def scPB : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "u" (.ult (.bits64 (v# 0)) (.word 0x4630000000000000#64)) <|
  .tcons (.ite (v# 0) (.f64 0x3ff0000000000000) (.f64 0x1ed0000000000000)) (.tcons (.ite (v# 0) (.f64 0x3ff0000000000000) (.f64 0x6110000000000000)) .tnil)

@[inherit_doc scPB]
def scPC {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) "ell_scale" .hot scPB (.tcons x .tnil)

theorem scPB_eval (x : Binary64) :
    (scPB).evalP rwPool (.cons x .nil) = tP (scP x) := by
  unfold scPB; simp only [Exp.evalP, Env.get, scP, BitVec.lt_def, decide_eq_true_eq]; split_ifs <;> rfl

theorem scPC_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪scPC x⟫ = tP (scP ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (scPB_eval _)

/-- `tHalf`. -/
def tHalfB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pSqrtC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0x0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pDivC b (v# 9) (v# 8) (v# 1) (v# 0)) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc tHalfB]
def tHalfC {Γ : List Ty} (b : Bool) (th tl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["th", "tl"]) (nm b "ell_half_tan") .hot (tHalfB b) (.tcons th (.tcons tl .tnil))

theorem tHalfB_eval (b : Bool) (th tl : Binary64) :
    (tHalfB b).evalP rwPool (.cons tl (.cons th .nil)) = tP (tHalf b (th, tl)) := by
  ir_eval [tHalfB, pF2C_eval, pMulC_eval, pAd2C_eval, pDivC_eval, pSqrtC_eval]

theorem tHalfC_eval {Γ : List Ty} (b : Bool) (th tl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tHalfC b th tl⟫ = tP (tHalf b (⟪th⟫, ⟪tl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (tHalfB_eval b _ _)

/-- `at8`. -/
def at8B (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "z" (.mul64 (v# 1) (v# 1)) <|
  pF2C (.mul64 (.f64 0x4020000000000000) (v# 2)) (pFmIR b (.mul64 (.mul64 (.f64 0x4010000000000000) (v# 2)) (v# 0)) (alC b (v# 0)) (.mul64 (.f64 0x4020000000000000) (v# 1)))

@[inherit_doc at8B]
def at8C {Γ : List Ty} (b : Bool) (th tl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["th", "tl"]) (nm b "ell_8atan") .hot (at8B b) (.tcons th (.tcons tl .tnil))

theorem at8B_eval (b : Bool) (th tl : Binary64) :
    (at8B b).evalP rwPool (.cons tl (.cons th .nil)) = tP (at8 b (th, tl)) := by
  ir_eval [at8B, pF2C_eval, alC_eval]

theorem at8C_eval {Γ : List Ty} (b : Bool) (th tl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪at8C b th tl⟫ = tP (at8 b (⟪th⟫, ⟪tl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (at8B_eval b _ _)

/-- `thP`. -/
def thPB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 5) (v# 4) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 5) (v# 4) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pF2C (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (tHalfC b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (tHalfC b (v# 1) (v# 0)) <|
  at8C b (v# 1) (v# 0)

@[inherit_doc thPB]
def thPC {Γ : List Ty} (b : Bool) (sh sl ah al Uh Ul Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "ah", "al", "Uh", "Ul", "Ch", "Cl"]) (nm b "ell_angle_far") .hot (thPB b) (.tcons sh (.tcons sl (.tcons ah (.tcons al (.tcons Uh (.tcons Ul (.tcons Ch (.tcons Cl .tnil))))))))

theorem thPB_eval (b : Bool) (sh sl ah al Uh Ul Ch Cl : Binary64) :
    (thPB b).evalP rwPool (.cons Cl (.cons Ch (.cons Ul (.cons Uh (.cons al (.cons ah (.cons sl (.cons sh .nil)))))))) = tP (thP b (sh, sl) (ah, al) (Uh, Ul) (Ch, Cl)) := by
  ir_eval [thPB, pF2C_eval, pMulC_eval, pAd2C_eval, pDivC_eval, tHalfC_eval, at8C_eval]

theorem thPC_eval {Γ : List Ty} (b : Bool) (sh sl ah al Uh Ul Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪thPC b sh sl ah al Uh Ul Ch Cl⟫ = tP (thP b (⟪sh⟫, ⟪sl⟫) (⟪ah⟫, ⟪al⟫) (⟪Uh⟫, ⟪Ul⟫) (⟪Ch⟫, ⟪Cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (thPB_eval b _ _ _ _ _ _ _ _)

/-- `sTh`. -/
def sThB : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (t2sC (v# 6) (.neg64 (.mul64 (v# 5) (v# 3)))) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (t2sC (v# 1) (.mul64 (v# 6) (v# 3))) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (.sub64 (v# 2) (.mul64 (v# 9) (v# 6))) (.mul64 (v# 8) (v# 4)))) .tnil)

@[inherit_doc sThB]
def sThC {Γ : List Ty} (x k j zh zl th tl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["x", "k", "j", "zh", "zl", "th", "tl"]) "ell_turns" .hot sThB (.tcons x (.tcons k (.tcons j (.tcons zh (.tcons zl (.tcons th (.tcons tl .tnil)))))))

theorem sThB_eval (x k j zh zl th tl : Binary64) :
    (sThB).evalP rwPool (.cons tl (.cons th (.cons zl (.cons zh (.cons j (.cons k (.cons x .nil))))))) = tP (sTh x k j (zh, zl) (th, tl)) := by
  ir_eval [sThB, t2sC_eval]

theorem sThC_eval {Γ : List Ty} (x k j zh zl th tl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪sThC x k j zh zl th tl⟫ = tP (sTh ⟪x⟫ ⟪k⟫ ⟪j⟫ (⟪zh⟫, ⟪zl⟫) (⟪th⟫, ⟪tl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (sThB_eval _ _ _ _ _ _ _)

/-- `slowL`. -/
def slowLB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (names := ["Ah", "Al", "Bh", "Bl", "Mh", "Ml", "Nh", "Nl", "Dh", "Dl"]) (gStepC b (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Eh", "El"]) (pSqrtC b (v# 1) (v# 0)) <|
  .tcons (v# 11) (.tcons (v# 10) (.tcons (endFC (v# 21) (v# 20) (v# 19) (v# 18)) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))

@[inherit_doc slowLB]
def slowLC {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "zh", "zl", "ah", "al", "bh", "bl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl"]) (nm b "ell_last") .hot (slowLB b) (.tcons sh (.tcons sl (.tcons zh (.tcons zl (.tcons ah (.tcons al (.tcons bh (.tcons bl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl .tnil))))))))))))))

theorem slowLB_eval (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Binary64) :
    (slowLB b).evalP rwPool (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons bl (.cons bh (.cons al (.cons ah (.cons zl (.cons zh (.cons sl (.cons sh .nil)))))))))))))) = tN (slowL b (sh, sl) (zh, zl) ⟨(ah, al), (bh, bl), (Uh, Ul), (Vh, Vl), (Ch, Cl)⟩) := by
  ir_eval [slowLB, pSqrtC_eval, gStepC_eval, endFC_eval]

theorem slowLC_eval {Γ : List Ty} (b : Bool) (sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪slowLC b sh sl zh zl ah al bh bl Uh Ul Vh Vl Ch Cl⟫ = tN (slowL b (⟪sh⟫, ⟪sl⟫) (⟪zh⟫, ⟪zl⟫) ⟨(⟪ah⟫, ⟪al⟫), (⟪bh⟫, ⟪bl⟫), (⟪Uh⟫, ⟪Ul⟫), (⟪Vh⟫, ⟪Vl⟫), (⟪Ch⟫, ⟪Cl⟫)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (slowLB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- `tAccA`. -/
def tAccB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pSqrtC b (v# 6) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["yh", "yl"]) (pAd2C (v# 12) (v# 11) (v# 10) (v# 9)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (tTermC b (v# 16) (v# 15) (v# 3) (v# 2) (v# 8) (v# 7) (v# 14) (v# 13) (v# 1) (v# 0)) <|
  pAd2C (v# 8) (v# 7) (.mul64 (v# 6) (v# 1)) (.mul64 (v# 6) (v# 0))

@[inherit_doc tAccB]
def tAccC {Γ : List Ty} (b : Bool) (sh sl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl u : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "Uh", "Ul", "Vh", "Vl", "Ch", "Cl", "Dh", "Dl", "Th", "Tl", "u"]) (nm b "ell_acc") .hot (tAccB b) (.tcons sh (.tcons sl (.tcons Uh (.tcons Ul (.tcons Vh (.tcons Vl (.tcons Ch (.tcons Cl (.tcons Dh (.tcons Dl (.tcons Th (.tcons Tl (.tcons u .tnil)))))))))))))

theorem tAccB_eval (b : Bool) (sh sl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl u : Binary64) :
    (tAccB b).evalP rwPool (.cons u (.cons Tl (.cons Th (.cons Dl (.cons Dh (.cons Cl (.cons Ch (.cons Vl (.cons Vh (.cons Ul (.cons Uh (.cons sl (.cons sh .nil))))))))))))) = tP (tAccA b (sh, sl) (Uh, Ul) (Vh, Vl) (Ch, Cl) (Dh, Dl) (Th, Tl) u) := by
  ir_eval [tAccB, pAd2C_eval, pSqrtC_eval, tTermC_eval]

theorem tAccC_eval {Γ : List Ty} (b : Bool) (sh sl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl u : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tAccC b sh sl Uh Ul Vh Vl Ch Cl Dh Dl Th Tl u⟫ = tP (tAccA b (⟪sh⟫, ⟪sl⟫) (⟪Uh⟫, ⟪Ul⟫) (⟪Vh⟫, ⟪Vl⟫) (⟪Ch⟫, ⟪Cl⟫) (⟪Dh⟫, ⟪Dl⟫) (⟪Th⟫, ⟪Tl⟫) ⟪u⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (tAccB_eval b _ _ _ _ _ _ _ _ _ _ _ _ _)

end Mathri.Special.F64
