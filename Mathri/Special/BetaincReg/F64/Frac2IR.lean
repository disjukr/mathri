/-
The program of the fraction of the binary64 `betainc_reg` for two parameters of at least 8: its steps in doubles (`f2DLC`) and in pairs (`f2QC`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2O
public import Mathri.Special.BetaincReg.F64.Frac2N
public import Mathri.Special.BetaincReg.F64.KerIR
import Mathri.Special.BetaincReg.F64.IREv
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-! ## The steps in doubles -/

/-- The state of a step as the value of a tuple. -/
abbrev tV (s : F2V) : (Ty.tup [.f64, .f64, .f64]).denote := (s.p, s.q, s.iv, ())

/-- `f2S`, on `[iv, q, p, Y1, L, isf, is, rx, Xe, X, bs, as, e, k]`. -/
def f2SB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "A step of the continued fraction of Didonato and Morris, from k to k - 1: iv = 1/((a + 2k - 1)*e).") <|
  .let_ "n" (.sub64 (v# 13) (dKI 1)) <|
  .let_ "r" (.mul64 (pFmIR b (v# 0) (v# 13) (v# 12)) (v# 1)) <|
  .let_ "A" (.mul64 (.mul64 (v# 0) (.mul64 (pFmIR b (v# 1) (v# 10) (v# 9)) (v# 2))) (.mul64 (v# 15) (.mul64 (.mul64 (.mul64 (pFmIR b (.neg64 (v# 15)) (v# 14) (v# 12))
      (v# 11)) (v# 8)) (v# 7)))) <|
  .let_ "iw" (.div64 (dKI 1) (pFmIR b (.sub64 (.mul64 (dKI 2) (v# 2)) (dKI 1)) (v# 15) (v# 14))) <|
  .let_ "B0" (.add64 (v# 3) (.mul64 (v# 3) (.mul64 (.mul64 (pFmIR b (.neg64 (v# 3)) (v# 16) (v# 14)) (v# 13)) (v# 0)))) <|
  .let_ "B" (.mul64 (.add64 (v# 0) (.mul64 (v# 3) (.add64 (.add64 (v# 9) (dKI 1)) (.mul64 (v# 4) (v# 8))))) (v# 11)) <|
  .tcons (pFmIR b (v# 0) (v# 8) (.mul64 (v# 3) (v# 7))) (.tcons (v# 8) (.tcons (v# 2) .tnil))

@[inherit_doc f2SB]
def f2SC {Γ : List Ty} (b : Bool) (k e as bs X Xe rx is isf L Y1 p q iv : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["k", "e", "as", "bs", "X", "Xe", "rx", "is", "isf", "L", "Y1", "p", "q", "iv"]) (nm b "betainc_frac_step") .hot (f2SB b)
    (.tcons k
        (.tcons e (.tcons as (.tcons bs (.tcons X (.tcons Xe (.tcons rx (.tcons is (.tcons isf (.tcons L (.tcons Y1 (.tcons p (.tcons q (.tcons iv .tnil))))))))))))))

theorem f2SC_eval {Γ : List Ty} (b : Bool) (k e as bs X Xe rx is isf L Y1 p q iv : Exp Γ .f64) (ρ : Env Γ) : (f2SC b k e as bs X Xe rx is isf L Y1 p q iv).evalP rwPool
    ρ =
    tV (f2S b ⟨e.evalP rwPool ρ, as.evalP rwPool ρ, bs.evalP rwPool ρ, X.evalP rwPool ρ, Xe.evalP rwPool ρ, rx.evalP rwPool ρ, is.evalP rwPool ρ, isf.evalP rwPool ρ,
      L.evalP rwPool ρ, Y1.evalP rwPool ρ⟩ (k.evalP rwPool ρ) ⟨p.evalP rwPool ρ, q.evalP rwPool ρ, iv.evalP rwPool ρ⟩) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  unfold f2SB f2S f2A f2B
  ir_ev [Env.pushT, dKI_eval, pFmIR_eval]

theorem ev_un3d {Γ : List Ty} {t : Ty} (ρ : Env Γ) (a : Exp Γ (.tup [.f64, .f64, .f64])) (B : Exp (.f64 :: .f64 :: .f64 :: Γ) t) (nm : List String) :
    (Exp.unpack (ts := [.f64, .f64, .f64]) a B nm).evalP rwPool ρ =
      B.evalP rwPool (.cons (a.evalP rwPool ρ).2.2.1 (.cons (a.evalP rwPool ρ).2.1 (.cons (a.evalP rwPool ρ).1 ρ))) := id rfl

/-- `f2D11` from the double `n`. -/
def f2G (b : Bool) (c : F2C) (n p q : Binary64) : Pair :=
  let s := f2S b c n ⟨p, q, dK 1 / pFm b (dK 2 * n - dK 1) c.e c.as⟩
  let s := f2S b c (n - dK 1) s
  let s := f2S b c (n - dK 2) s
  let s := f2S b c (n - dK 3) s
  let s := f2S b c (n - dK 4) s
  let s := f2S b c (n - dK 5) s
  let s := f2S b c (n - dK 6) s
  let s := f2S b c (n - dK 7) s
  let s := f2S b c (n - dK 8) s
  let s := f2S b c (n - dK 9) s
  let s := f2S b c (n - dK 10) s
  (s.p, s.q)

private theorem subs : ∀ n ∈ [15, 26], dK 2 * dK n - dK 1 = dK (2 * n - 1) ∧ ∀ i ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], dK n - dK i = dK (n - i) := by decide +kernel

private theorem f2G_eq (b : Bool) (c : F2C) {n : ℕ} (hn : n ∈ [15, 26]) (p q : Binary64) : f2G b c (dK n) p q = f2D11 b c n p q := by
  obtain ⟨h, g⟩ := subs n hn
  unfold f2G
  rw [h, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide),
    g 10 (by decide)]
  rfl

/-- `f2G`, on `[q, p, n, Y1, L, isf, is, rx, Xe, X, bs, as, e]`. -/
def f2GB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Eleven steps, from n to n - 11.") <|
  .let_ "iv" (.div64 (dKI 1) (pFmIR b (.sub64 (.mul64 (dKI 2) (v# 2)) (dKI 1)) (v# 12) (v# 11))) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (v# 3) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (v# 2) (v# 1)
      (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 6) (dKI 1)) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8)
      (v# 7) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 9) (dKI 2)) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11)
      (v# 10) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 12) (dKI 3)) (v# 22) (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15)
      (v# 14) (v# 13) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 15) (dKI 4)) (v# 25) (v# 24) (v# 23) (v# 22) (v# 21) (v# 20) (v# 19) (v# 18)
      (v# 17) (v# 16) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 18) (dKI 5)) (v# 28) (v# 27) (v# 26) (v# 25) (v# 24) (v# 23) (v# 22) (v# 21)
      (v# 20) (v# 19) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 21) (dKI 6)) (v# 31) (v# 30) (v# 29) (v# 28) (v# 27) (v# 26) (v# 25) (v# 24)
      (v# 23) (v# 22) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 24) (dKI 7)) (v# 34) (v# 33) (v# 32) (v# 31) (v# 30) (v# 29) (v# 28) (v# 27)
      (v# 26) (v# 25) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 27) (dKI 8)) (v# 37) (v# 36) (v# 35) (v# 34) (v# 33) (v# 32) (v# 31) (v# 30)
      (v# 29) (v# 28) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 30) (dKI 9)) (v# 40) (v# 39) (v# 38) (v# 37) (v# 36) (v# 35) (v# 34) (v# 33)
      (v# 32) (v# 31) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["p", "q", "iv"]) (f2SC b (.sub64 (v# 33) (dKI 10)) (v# 43) (v# 42) (v# 41) (v# 40) (v# 39) (v# 38) (v# 37) (v# 36)
      (v# 35) (v# 34) (v# 2) (v# 1) (v# 0)) <|
  .tcons (v# 2) (.tcons (v# 1) .tnil)

@[inherit_doc f2GB]
def f2GC {Γ : List Ty} (b : Bool) (e as bs X Xe rx is isf L Y1 n p q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["e", "as", "bs", "X", "Xe", "rx", "is", "isf", "L", "Y1", "n", "p", "q"]) (nm b "betainc_frac_steps") .dontCare (f2GB b)
    (.tcons e (.tcons as (.tcons bs (.tcons X (.tcons Xe (.tcons rx (.tcons is (.tcons isf (.tcons L (.tcons Y1 (.tcons n (.tcons p (.tcons q .tnil)))))))))))))

theorem f2GB_eval (b : Bool) (c : F2C) (n p q : Binary64) : (f2GB b).evalP rwPool (.cons q (.cons p (.cons n (.cons c.Y1 (.cons c.L (.cons c.isf (.cons c.is (.cons c.rx
    (.cons c.Xe (.cons c.X (.cons c.bs (.cons c.as (.cons c.e .nil))))))))))))) = tP (f2G b c n p q) := by
  have eC : F2C.mk c.e c.as c.bs c.X c.Xe c.rx c.is c.isf c.L c.Y1 = c := rfl
  have eV : ∀ s : F2V, F2V.mk s.p s.q s.iv = s := fun _ => rfl
  unfold f2GB f2G
  ir_ev [dKI_eval, pFmIR_eval, f2SC_eval, ev_un3d, eC, eV]

theorem f2GC_eval {Γ : List Ty} (b : Bool) (e as bs X Xe rx is isf L Y1 n p q : Exp Γ .f64) (ρ : Env Γ) : (f2GC b e as bs X Xe rx is isf L Y1 n p q).evalP rwPool ρ =
    tP (f2G b ⟨e.evalP rwPool ρ, as.evalP rwPool ρ, bs.evalP rwPool ρ, X.evalP rwPool ρ, Xe.evalP rwPool ρ, rx.evalP rwPool ρ, is.evalP rwPool ρ, isf.evalP rwPool ρ,
      L.evalP rwPool ρ, Y1.evalP rwPool ρ⟩ (n.evalP rwPool ρ) (p.evalP rwPool ρ) (q.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (f2GB_eval b ⟨_, _, _, _, _, _, _, _, _, _⟩ _ _ _)

/-- `f2DL`, on `[Y1, L, isf, is, rx, Xe, X, bs, as, e]`. -/
def f2DLB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The steps 26 to 5 of the fraction, from its 27th term; a and b are scaled by e, the terms by is = 1/max(L, sqrt(ab/(a + b))).") <|
  .let_ "iv" (.div64 (dKI 1) (pFmIR b (dKI 53) (v# 9) (v# 8))) <|
  .let_ "iw" (.div64 (dKI 1) (pFmIR b (dKI 51) (v# 10) (v# 9))) <|
  .let_ "B0" (.add64 (dKI 26) (.mul64 (dKI 26) (.mul64 (.mul64 (pFmIR b (.neg64 (dKI 26)) (v# 11) (v# 9)) (v# 8)) (v# 0)))) <|
  .let_ "p" (.mul64 (.add64 (v# 0) (.mul64 (.mul64 (pFmIR b (dKI 26) (v# 12) (v# 11)) (v# 2)) (.add64 (.add64 (v# 4) (dKI 1)) (.mul64 (dKI 26) (v# 3))))) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (f2GC b (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4) (dKI 26) (v# 0) (dKI 1)) <|
  f2GC b (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7) (v# 6) (dKI 15) (v# 1) (v# 0)

@[inherit_doc f2DLB]
def f2DLC {Γ : List Ty} (b : Bool) (e as bs X Xe rx is isf L Y1 : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["e", "as", "bs", "X", "Xe", "rx", "is", "isf", "L", "Y1"]) (nm b "betainc_frac_low") .hot (f2DLB b)
    (.tcons e (.tcons as (.tcons bs (.tcons X (.tcons Xe (.tcons rx (.tcons is (.tcons isf (.tcons L (.tcons Y1 .tnil))))))))))

theorem f2DLB_eval (b : Bool) (c : F2C) : (f2DLB b).evalP rwPool (.cons c.Y1 (.cons c.L (.cons c.isf (.cons c.is (.cons c.rx
    (.cons c.Xe (.cons c.X (.cons c.bs (.cons c.as (.cons c.e .nil)))))))))) = tP (f2DL b c) := by
  have eC : F2C.mk c.e c.as c.bs c.X c.Xe c.rx c.is c.isf c.L c.Y1 = c := rfl
  have e27 : dK 27 - dK 1 = dK 26 := by decide +kernel
  unfold f2DLB f2DL f2D0 f2B
  simp only [e27, ← f2G_eq b c (show 26 ∈ [15, 26] by decide), ← f2G_eq b c (show 15 ∈ [15, 26] by decide)]
  ir_ev [dKI_eval, pFmIR_eval, f2GC_eval, eC]

theorem f2DLC_eval {Γ : List Ty} (b : Bool) (e as bs X Xe rx is isf L Y1 : Exp Γ .f64) (ρ : Env Γ) : (f2DLC b e as bs X Xe rx is isf L Y1).evalP rwPool ρ =
    tP (f2DL b ⟨e.evalP rwPool ρ, as.evalP rwPool ρ, bs.evalP rwPool ρ, X.evalP rwPool ρ, Xe.evalP rwPool ρ, rx.evalP rwPool ρ, is.evalP rwPool ρ, isf.evalP rwPool ρ,
      L.evalP rwPool ρ, Y1.evalP rwPool ρ⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (f2DLB_eval b ⟨_, _, _, _, _, _, _, _, _, _⟩)

/-! ## The steps in pairs -/

/-- `f2w`, on `[xl, xh, bs, as, e, k]`. -/
def f2wB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(b - k)*x/(a + 2k - 1).") <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (t2sC (v# 2) (.mul64 (.neg64 (v# 5)) (v# 4))) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 1) (v# 0) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (t2sC (v# 7) (.mul64 (.sub64 (.mul64 (dKI 2) (v# 9)) (dKI 1)) (v# 8))) <|
  pDivNC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc f2wB]
def f2wC {Γ : List Ty} (b : Bool) (k e as bs xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "e", "as", "bs", "xh", "xl"]) (nm b "betainc_frac_quot") .hot (f2wB b)
    (.tcons k (.tcons e (.tcons as (.tcons bs (.tcons xh (.tcons xl .tnil))))))

/-- The fields that the steps in pairs read. -/
def f2cc (e as bs is : Binary64) : F2C := ⟨e, as, bs, e, e, e, is, e, e, e⟩

theorem f2wC_eval {Γ : List Ty} (b : Bool) (k e as bs xh xl : Exp Γ .f64) (ρ : Env Γ) (is : Binary64) : (f2wC b k e as bs xh xl).evalP rwPool ρ =
    tP (f2w b (f2cc (e.evalP rwPool ρ) (as.evalP rwPool ρ) (bs.evalP rwPool ρ) is) (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (k.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  unfold f2wB f2w f2cc
  ir_ev [Env.pushT, dKI_eval, t2sC_eval, pMulC_eval, pDivNC_eval]

/-- `f2P`, on `[wl, wh, ql, qh, pl, ph, rl, rh, ll, lh, yl, yh, xl, xh, is, g, bs, as, e, k]`: the numerator and the quotient. -/
def f2PB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]
    (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The same step in pairs: x is scaled by 1/g, w = (b - k)*x/(a + 2k - 1), and the new p is t*p + s*q.") <|
  .let_ "n" (.sub64 (v# 19) (dKI 1)) <|
  .let_ "ne" (.mul64 (v# 0) (v# 19)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (t2sC (v# 19) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (t2sC (v# 21) (.mul64 (.sub64 (.mul64 (dKI 2) (v# 23)) (dKI 1)) (v# 22))) <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pDivNC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulDC b (v# 21) (v# 20) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (v# 17) (v# 16) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulDC b (v# 1) (v# 0) (v# 26)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulDC b (v# 1) (v# 0) (v# 35)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pMulDC b (v# 19) (v# 18) (v# 32)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (f2wC b (v# 21) (v# 40) (v# 39) (v# 38) (v# 35) (v# 34)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (dKI 1) (.f64 0) (v# 35) (v# 34)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulDC b (v# 1) (v# 0) (v# 25)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 37) (v# 36) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 23) (v# 22) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 1) (v# 0) (v# 31) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulDC b (v# 11) (v# 10) (.mul64 (v# 33) (v# 49))) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulDC b (v# 1) (v# 0) (v# 52)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 1) (v# 0) (v# 45) (v# 44)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 21) (v# 20) (v# 45) (v# 44)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 23) (.tcons (v# 22) .tnil)))

@[inherit_doc f2PB]
def f2PC {Γ : List Ty} (b : Bool) (k e as bs g is xh xl yh yl lh ll rh rl ph pl qh ql wh wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["k", "e", "as", "bs", "g", "is", "xh", "xl", "yh", "yl", "lh", "ll", "rh", "rl", "ph", "pl", "qh", "ql", "wh", "wl"])
        (nm b "betainc_frac_step_pair") .dontCare
    (f2PB b) (.tcons k (.tcons e (.tcons as (.tcons bs (.tcons g (.tcons is (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons lh (.tcons ll (.tcons rh (.tcons rl
      (.tcons ph (.tcons pl (.tcons qh (.tcons ql (.tcons wh (.tcons wl .tnil))))))))))))))))))))

theorem f2PB_eval (b : Bool) (k e as bs is : Binary64) (r : F2K)
    (z : F2Z) : (f2PB b).evalP rwPool (.cons z.w.2 (.cons z.w.1 (.cons z.q.2 (.cons z.q.1 (.cons z.p.2 (.cons z.p.1
    (.cons r.rx.2 (.cons r.rx.1 (.cons r.lam.2 (.cons r.lam.1 (.cons r.y.2 (.cons r.y.1 (.cons r.xs.2 (.cons r.xs.1 (.cons is (.cons r.g (.cons bs (.cons as (.cons e
      (.cons k .nil)))))))))))))))))))) = tQ ((f2P b (f2cc e as bs is) r k z).p, (f2P b (f2cc e as bs is) r k z).w) := by
  unfold f2PB f2P f2t f2a
  ir_ev [dKI_eval, t2sC_eval, pMulC_eval, pMulDC_eval, pAd2C_eval, pDivNC_eval, f2wC_eval b _ _ _ _ _ _ _ is]
  rfl

theorem f2PC_eval {Γ : List Ty} (b : Bool) (k e as bs g is xh xl yh yl lh ll rh rl ph pl qh ql wh wl : Exp Γ .f64) (ρ : Env Γ) :
    (f2PC b k e as bs g is xh xl yh yl lh ll rh rl ph pl qh ql wh wl).evalP rwPool ρ =
      (fun z : F2Z => tQ (z.p, z.w)) (f2P b (f2cc (e.evalP rwPool ρ) (as.evalP rwPool ρ) (bs.evalP rwPool ρ) (is.evalP rwPool ρ))
        ⟨(xh.evalP rwPool ρ, xl.evalP rwPool ρ), (yh.evalP rwPool ρ, yl.evalP rwPool ρ), (lh.evalP rwPool ρ, ll.evalP rwPool ρ), (rh.evalP rwPool ρ, rl.evalP rwPool ρ),
          g.evalP rwPool ρ⟩ (k.evalP rwPool ρ)
        ⟨(ph.evalP rwPool ρ, pl.evalP rwPool ρ), (qh.evalP rwPool ρ, ql.evalP rwPool ρ), (wh.evalP rwPool ρ, wl.evalP rwPool ρ)⟩) :=
  (call_ev _ _ _ _ _ ρ).trans (f2PB_eval b _ _ _ _ _ ⟨(_, _), (_, _), (_, _), (_, _), _⟩ ⟨(_, _), (_, _), (_, _)⟩)

/-- `f2Q`, on `[q, p, rl, rh, ll, lh, yl, yh, xl, xh, is, g, bs, as, e]`. -/
def f2QB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The last four steps, in pairs, and the quotient.") <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (f2wC b (dKI 4) (v# 14) (v# 13) (v# 12) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["p4h", "p4l", "wh", "wl"]) (f2PC b (dKI 4) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8)
      (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (.f64 0) (v# 2) (.f64 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["p3h", "p3l", "wh", "wl"]) (f2PC b (dKI 3) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12)
      (v# 11) (v# 10) (v# 9) (v# 8) (v# 3) (v# 2) (v# 7) (.f64 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["p2h", "p2l", "wh", "wl"]) (f2PC b (dKI 2) (v# 24) (v# 23) (v# 22) (v# 21) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16)
      (v# 15) (v# 14) (v# 13) (v# 12) (v# 3) (v# 2) (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["p1h", "p1l", "wh", "wl"]) (f2PC b (dKI 1) (v# 28) (v# 27) (v# 26) (v# 25) (v# 24) (v# 23) (v# 22) (v# 21) (v# 20)
      (v# 19) (v# 18) (v# 17) (v# 16) (v# 3) (v# 2) (v# 7) (v# 6) (v# 1) (v# 0)) <|
  pDivNC b (v# 7) (v# 6) (v# 3) (v# 2)

@[inherit_doc f2QB]
def f2QC {Γ : List Ty} (b : Bool) (e as bs g is xh xl yh yl lh ll rh rl p q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["e", "as", "bs", "g", "is", "xh", "xl", "yh", "yl", "lh", "ll", "rh", "rl", "p", "q"]) (nm b "betainc_frac_high") .hot (f2QB b)
    (.tcons e (.tcons as (.tcons bs (.tcons g (.tcons is (.tcons xh (.tcons xl (.tcons yh (.tcons yl (.tcons lh (.tcons ll (.tcons rh (.tcons rl (.tcons p
      (.tcons q .tnil)))))))))))))))

/-- The steps read only the fields in `f2cc`. -/
theorem f2Q_cc (b : Bool) (c : F2C) (r : F2K) (p q : Binary64) : f2Q b (f2cc c.e c.as c.bs c.is) r p q = f2Q b c r p q := rfl

theorem f2QB_eval (b : Bool) (e as bs is : Binary64) (r : F2K) (p q : Binary64) : (f2QB b).evalP rwPool (.cons q (.cons p (.cons r.rx.2 (.cons r.rx.1 (.cons r.lam.2
    (.cons r.lam.1 (.cons r.y.2 (.cons r.y.1 (.cons r.xs.2 (.cons r.xs.1 (.cons is (.cons r.g (.cons bs (.cons as (.cons e .nil))))))))))))))) =
      tP (f2Q b (f2cc e as bs is) r p q) := by
  have eK : F2K.mk r.xs r.y r.lam r.rx r.g = r := rfl
  have eq : ∀ (c : F2C) (k : Binary64) (z : F2Z), F2Z.mk (f2P b c r k z).p z.p (f2P b c r k z).w = f2P b c r k z := fun _ _ _ => rfl
  have e4 : ∀ (c : F2C) (k : Binary64) (z : F2Z), (f2P b c r k z).q = z.p := fun _ _ _ => rfl
  have e0 : ∀ (c : F2C) (k : Binary64) (P Q W : Pair), F2Z.mk (f2P b c r k ⟨P, Q, W⟩).p P (f2P b c r k ⟨P, Q, W⟩).w = f2P b c r k ⟨P, Q, W⟩ := fun _ _ _ _ _ => rfl
  unfold f2QB f2Q
  ir_ev [dKI_eval, f2PC_eval, f2wC_eval b _ _ _ _ _ _ _ is, pDivNC_eval, eK, eq, e4, e0]

theorem f2QC_eval {Γ : List Ty} (b : Bool) (e as bs g is xh xl yh yl lh ll rh rl p q : Exp Γ .f64) (ρ : Env Γ) :
    (f2QC b e as bs g is xh xl yh yl lh ll rh rl p q).evalP rwPool ρ =
      tP (f2Q b (f2cc (e.evalP rwPool ρ) (as.evalP rwPool ρ) (bs.evalP rwPool ρ) (is.evalP rwPool ρ))
        ⟨(xh.evalP rwPool ρ, xl.evalP rwPool ρ), (yh.evalP rwPool ρ, yl.evalP rwPool ρ), (lh.evalP rwPool ρ, ll.evalP rwPool ρ), (rh.evalP rwPool ρ, rl.evalP rwPool ρ),
          g.evalP rwPool ρ⟩ (p.evalP rwPool ρ) (q.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (f2QB_eval b _ _ _ _ ⟨(_, _), (_, _), (_, _), (_, _), _⟩ _ _)

end Mathri.Special.BetaincReg.F64
