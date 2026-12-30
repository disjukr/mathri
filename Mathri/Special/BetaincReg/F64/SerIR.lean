/-
The programs of the series, of the recurrence in `B` and of the eight terms of the binary64 `betainc_reg`: `seFC`, `dnGC`, `s8FC` and `x8PC`.
-/
module

public import Mathri.Special.BetaincReg.F64.GGIR
public import Mathri.Special.BetaincReg.F64.SerF
public import Mathri.Special.BetaincReg.F64.KerB
public import Mathri.Special.BetaincReg.F64.KerD
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-- Two pairs as the value of a tuple. -/
abbrev tQ (z : Pair × Pair) : (Ty.tup [.f64, .f64, .f64, .f64]).denote := (z.1.1, z.1.2, z.2.1, z.2.2, ())

/-- The double `k`. -/
def dKI {Γ : List Ty} (k : ℕ) : Exp Γ .f64 := .f64 (dKs.getD k 0)

theorem dKI_eval {Γ : List Ty} (k : ℕ) (ρ : Env Γ) : (dKI k).evalP rwPool ρ = dK k := rfl

/-- `j - i`. -/
def subK (j : Binary64) (i : ℕ) : Binary64 := if i = 0 then j else j - dK i

def subKI {Γ : List Ty} (j : Var Γ .f64) (i : ℕ) : Exp Γ .f64 := if i = 0 then .var j else .sub64 (.var j) (dKI i)

theorem subKI_eval {Γ : List Ty} (j : Var Γ .f64) (i : ℕ) (ρ : Env Γ) : (subKI j i).evalP rwPool ρ = subK (ρ.get j) i := by
  unfold subKI subK
  split_ifs <;> rfl

private theorem subK_ok : ∀ j < 60, ∀ i < 13, i ≤ j → subK (dK j) i = dK (j - i) := by decide +kernel

/-! ## The series in doubles -/

/-- The steps of `sdL` at `j - i`, `i` in the list. -/
def sdGo (b : Bool) : {Γ : List Ty} → (j B1 a y p q : Var Γ .f64) → List ℕ → Exp Γ (.tup [.f64, .f64])
  | _, _, _, _, _, p, q, [] => .tcons (.var p) (.tcons (.var q) .tnil)
  | _, j, B1, a, y, p, q, i :: l =>
    .let_ "k" (subKI j i) <|
    .let_ "Q" (.mul64 (.add64 (.var B1.succ) (v# 0)) (.var q.succ)) <|
    .let_ "P" (pFmIR b (.add64 (.var a.succ.succ) (.mul64 (v# 1) (.var y.succ.succ))) (.var p.succ.succ) (v# 0)) <|
    sdGo b j.succ.succ.succ B1.succ.succ.succ a.succ.succ.succ y.succ.succ.succ .zero (.succ .zero) l

theorem sdGo_eval (b : Bool) : ∀ (l : List ℕ) {Γ : List Ty} (j B1 a y p q : Var Γ .f64) (ρ : Env Γ),
    (sdGo b j B1 a y p q l).evalP rwPool ρ = tP (l.foldl (fun s i => sdS b (ρ.get B1) (ρ.get a) (ρ.get y) (subK (ρ.get j) i) s) (ρ.get p, ρ.get q))
  | [], _, _, _, _, _, _, _, _ => rfl
  | i :: l, _, j, B1, a, y, p, q, ρ => by
    rw [sdGo]
    simp only [Exp.evalP, subKI_eval, pFmIR_eval]
    exact sdGo_eval b l _ _ _ _ _ _ _

/-- 13 steps, on `[q, p, y, a, B1, j]`. -/
def sdCB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The terms j, ..., j - 12 of the series, on S = p/q: S <- 1 + r*S, r = (a + k*y)/(B1 + k).") <|
  sdGo b (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

@[inherit_doc sdCB]
def sdCC {Γ : List Ty} (b : Bool) (j B1 a y p q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["j", "B1", "a", "y", "p", "q"]) (nm b "betainc_series_13") .dontCare (sdCB b)
    (.tcons j (.tcons B1 (.tcons a (.tcons y (.tcons p (.tcons q .tnil))))))

private theorem sdL_add (b : Bool) (B1 a y : Binary64) (s : Pair) (n : ℕ) : ∀ m : ℕ,
    sdL b B1 a y s (n + m) = (List.range m).foldl (fun s i => sdS b B1 a y (dK (59 - (n + i))) s) (sdL b B1 a y s n)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, ← sdL_add b B1 a y s n m]; rfl

/-- 13 steps from `j`. -/
def sd13 (b : Bool) (B1 a y j : Binary64) (s : Pair) : Pair :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].foldl (fun s i => sdS b B1 a y (subK j i) s) s

theorem sdCC_eval {Γ : List Ty} (b : Bool) (j B1 a y p q : Exp Γ .f64) (ρ : Env Γ) : (sdCC b j B1 a y p q).evalP rwPool ρ =
    tP (sd13 b (B1.evalP rwPool ρ) (a.evalP rwPool ρ) (y.evalP rwPool ρ) (j.evalP rwPool ρ) (p.evalP rwPool ρ, q.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [sdCB, sdGo_eval, Exp.evalP, Env.pushT, List.reverseAux, Env.get, sd13]

private theorem sd13_eq (b : Bool) (B1 a y : Binary64) (s : Pair) {n : ℕ} (hn : n + 12 < 60) : sd13 b B1 a y (dK (59 - n)) (sdL b B1 a y s n) = sdL b B1 a y s
    (n + 13) := by
  have e : ∀ i < 13, subK (dK (59 - n)) i = dK (59 - (n + i)) := fun i h => by
    rw [subK_ok _ (by omega) i h (by omega), show 59 - n - i = 59 - (n + i) by omega]
  rw [sdL_add, sd13]
  generalize sdL b B1 a y s n = z
  have r : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := rfl
  rw [r]
  simp only [List.foldl, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num), e 6 (by norm_num),
    e 7 (by norm_num), e 8 (by norm_num), e 9 (by norm_num), e 10 (by norm_num), e 11 (by norm_num), e 12 (by norm_num)]

private theorem sdL_52 (b : Bool) (B1 a y : Binary64) (s : Pair) :
    sdL b B1 a y s 52 = sd13 b B1 a y (dK 20) (sd13 b B1 a y (dK 33) (sd13 b B1 a y (dK 46) (sd13 b B1 a y (dK 59) s))) := by
  have h0 := sd13_eq b B1 a y s (n := 0) (by norm_num)
  have h1 := sd13_eq b B1 a y s (n := 13) (by norm_num)
  have h2 := sd13_eq b B1 a y s (n := 26) (by norm_num)
  have h3 := sd13_eq b B1 a y s (n := 39) (by norm_num)
  simp only [Nat.reduceSub, Nat.reduceAdd] at h0 h1 h2 h3
  rw [← h3, ← h2, ← h1, ← h0, sdL]

/-! ## The series in pairs -/

/-- `spS`, on `[ql, qh, pl, ph, yl, yh, sl, sh, B, k]`. -/
def spSB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The same step in pairs, r = (s + k)*y/(B + k + 1), s = A + B.") <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (t2sC (v# 8) (.add64 (v# 9) (dKI 1))) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (t2sC (v# 9) (v# 11)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pMulC b (v# 1) (.add64 (v# 0) (v# 10)) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Qh", "Ql"]) (pMulC b (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 3) (v# 2) (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ph", "Pl"]) (pAd2C (v# 1) (v# 0) (v# 3) (v# 2)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 5) (.tcons (v# 4) .tnil)))

@[inherit_doc spSB]
def spSC {Γ : List Ty} (b : Bool) (k B sh sl yh yl ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["k", "B", "sh", "sl", "yh", "yl", "ph", "pl", "qh", "ql"])
    (nm b "betainc_series_step") .hot (spSB b)
    (.tcons k (.tcons B (.tcons sh (.tcons sl (.tcons yh (.tcons yl (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))))))))

theorem spSC_eval {Γ : List Ty} (b : Bool) (k B sh sl yh yl ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (spSC b k B sh sl yh yl ph pl qh ql).evalP rwPool ρ = tQ (spS b (B.evalP rwPool ρ) (sh.evalP rwPool ρ, sl.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (k.evalP rwPool ρ) (k.evalP rwPool ρ + dK 1) ((ph.evalP rwPool ρ, pl.evalP rwPool ρ), (qh.evalP rwPool ρ, ql.evalP rwPool ρ))) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [spSB, spS, spU, t2sC_eval, pMulC_eval, pAd2C_eval, dKI_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get]

/-- The steps of `spL` at `j - i`, `i` in the list. -/
def spGo (b : Bool) : {Γ : List Ty} → (j B sh sl yh yl ph pl qh ql : Var Γ .f64) → List ℕ → Exp Γ (.tup [.f64, .f64, .f64, .f64])
  | _, _, _, _, _, _, _, ph, pl, qh, ql, [] => .tcons (.var ph) (.tcons (.var pl) (.tcons (.var qh) (.tcons (.var ql) .tnil)))
  | _, j, B, sh, sl, yh, yl, ph, pl, qh, ql, i :: l =>
    .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
      (spSC b (subKI j i) (.var B) (.var sh) (.var sl) (.var yh) (.var yl) (.var ph) (.var pl) (.var qh) (.var ql)) <|
    spGo b j.succ.succ.succ.succ B.succ.succ.succ.succ sh.succ.succ.succ.succ sl.succ.succ.succ.succ yh.succ.succ.succ.succ yl.succ.succ.succ.succ
      (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero l

theorem spGo_eval (b : Bool) : ∀ (l : List ℕ) {Γ : List Ty} (j B sh sl yh yl ph pl qh ql : Var Γ .f64) (ρ : Env Γ),
    (spGo b j B sh sl yh yl ph pl qh ql l).evalP rwPool ρ = tQ (l.foldl (fun s i => spS b (ρ.get B) (ρ.get sh, ρ.get sl) (ρ.get yh, ρ.get yl) (subK (ρ.get j) i)
      (subK (ρ.get j) i + dK 1) s) ((ρ.get ph, ρ.get pl), (ρ.get qh, ρ.get ql)))
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | i :: l, _, j, B, sh, sl, yh, yl, ph, pl, qh, ql, ρ => by
    rw [spGo]
    simp only [Exp.evalP, spSC_eval, subKI_eval]
    exact spGo_eval b l _ _ _ _ _ _ _ _ _ _ _

/-- 4 steps, on `[ql, qh, pl, ph, yl, yh, sl, sh, B, j]`. -/
def spCB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The terms j, ..., j - 3 in pairs.") <|
  spGo b (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ (.succ (.succ .zero)))))
    (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero [0, 1, 2, 3]

@[inherit_doc spCB]
def spCC {Γ : List Ty} (b : Bool) (j B sh sl yh yl ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["j", "B", "sh", "sl", "yh", "yl", "ph", "pl", "qh", "ql"])
    (nm b "betainc_series_4") .dontCare (spCB b)
    (.tcons j (.tcons B (.tcons sh (.tcons sl (.tcons yh (.tcons yl (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))))))))

private theorem addK_ok : ∀ j < 8, dK j + dK 1 = dK (j + 1) := by decide +kernel

/-- 4 steps from `j`. -/
def sp4 (b : Bool) (B : Binary64) (ab y : Pair) (j : Binary64) (s : Pair × Pair) : Pair × Pair :=
  [0, 1, 2, 3].foldl (fun s i => spS b B ab y (subK j i) (subK j i + dK 1) s) s

theorem spCC_eval {Γ : List Ty} (b : Bool) (j B sh sl yh yl ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (spCC b j B sh sl yh yl ph pl qh ql).evalP rwPool ρ = tQ (sp4 b (B.evalP rwPool ρ) (sh.evalP rwPool ρ, sl.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (j.evalP rwPool ρ) ((ph.evalP rwPool ρ, pl.evalP rwPool ρ), (qh.evalP rwPool ρ, ql.evalP rwPool ρ))) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [spCB, spGo_eval, Exp.evalP, Env.pushT, List.reverseAux, Env.get, sp4]

private theorem spL_8 (b : Bool) (B : Binary64) (ab y : Pair) (z : Pair × Pair) : spL b B ab y z 8 = sp4 b B ab y (dK 3) (sp4 b B ab y (dK 7) z) := by
  simp only [sp4, List.foldl]
  rw [subK_ok _ (by norm_num) 0 (by norm_num) (by norm_num), subK_ok _ (by norm_num) 1 (by norm_num) (by norm_num),
    subK_ok _ (by norm_num) 2 (by norm_num) (by norm_num), subK_ok _ (by norm_num) 3 (by norm_num) (by norm_num),
    subK_ok _ (by norm_num) 0 (by norm_num) (by norm_num), subK_ok _ (by norm_num) 1 (by norm_num) (by norm_num),
    subK_ok _ (by norm_num) 2 (by norm_num) (by norm_num), subK_ok _ (by norm_num) 3 (by norm_num) (by norm_num)]
  simp only [Nat.reduceSub]
  rw [addK_ok _ (by norm_num), addK_ok _ (by norm_num), addK_ok _ (by norm_num), addK_ok _ (by norm_num),
    addK_ok _ (by norm_num), addK_ok _ (by norm_num), addK_ok _ (by norm_num), addK_ok _ (by norm_num)]
  simp only [spL, Nat.reduceSub, Nat.reduceAdd]

/-- `seF`, on `[yl, yh, B, al, ah]`. -/
def seFB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The sum of prod (A + B + i)*y/(B + 1 + i), i < k, over k >= 0, for (A + (B - 1)/2)*2y/(1 + x) at most max(B, 1/2): the terms") <|
  .note (.rem "from 60 on as a geometric series with a correction, 52 steps in doubles on p/q, 8 in pairs.") <|
  .let_ "B1" (.add64 (v# 2) (dKI 1)) <|
  .let_ "s" (.add64 (v# 5) (v# 3)) <|
  .let_ "a" (.mul64 (v# 3) (v# 0)) <|
  .let_ "r" (.div64 (.mul64 (v# 4) (.add64 (v# 1) (dKI 60))) (.add64 (v# 2) (dKI 60))) <|
  .let_ "r2" (.div64 (.mul64 (v# 5) (.add64 (v# 2) (dKI 61))) (.add64 (.add64 (v# 6) (dKI 2)) (dKI 60))) <|
  .let_ "d" (.div64 (dKI 1) (.sub64 (dKI 1) (v# 1))) <|
  .let_ "p" (.add64 (v# 0) (.mul64 (.mul64 (.mul64 (.mul64 (.sub64 (v# 1) (v# 2)) (v# 2)) (v# 0)) (v# 0)) (v# 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (sdCC b (dKI 59) (v# 6) (v# 4) (v# 8) (v# 0) (dKI 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (sdCC b (dKI 46) (v# 8) (v# 6) (v# 10) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (sdCC b (dKI 33) (v# 10) (v# 8) (v# 12) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["p", "q"]) (sdCC b (dKI 20) (v# 12) (v# 10) (v# 14) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (t2sC (v# 19) (v# 17)) <|
  .let_ "sl" (.add64 (v# 0) (v# 20)) <|
  .let_ "t" (.div64 (v# 4) (v# 3)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
    (spCC b (dKI 7) (v# 21) (v# 3) (v# 1) (v# 20) (v# 19) (v# 0) (.f64 0) (dKI 1) (.f64 0)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
    (spCC b (dKI 3) (v# 25) (v# 7) (v# 5) (v# 24) (v# 23) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  pDivNC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc seFB]
def seFC {Γ : List Ty} (b : Bool) (ah al B yh yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["ah", "al", "B", "yh", "yl"]) (nm b "betainc_series") .dontCare (seFB b)
    (.tcons ah (.tcons al (.tcons B (.tcons yh (.tcons yl .tnil)))))

theorem seFB_eval (b : Bool) (ap y : Pair) (B : Binary64) :
    (seFB b).evalP rwPool (.cons y.2 (.cons y.1 (.cons B (.cons ap.2 (.cons ap.1 .nil))))) = tP (seF b ap B y) := by
  unfold seF
  simp only [sdL_52, spL_8, seP, seQ, seR, spAB]
  simp only [seFB, dKI_eval, sdCC_eval, spCC_eval, t2sC_eval, pDivNC_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

theorem seFC_eval {Γ : List Ty} (b : Bool) (ah al B yh yl : Exp Γ .f64) (ρ : Env Γ) :
    (seFC b ah al B yh yl).evalP rwPool ρ = tP (seF b (ah.evalP rwPool ρ, al.evalP rwPool ρ) (B.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (seFB_eval b (_, _) (_, _) _)

/-! ## The recurrence in `B` -/

/-- `dnS`, on `[ql, qh, pl, ph, wl, wh, yl, yh, k, B]`. -/
def dnSB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "A step of the recurrence in B on F = p/q: F <- (w + s*F)/(w + s*y), w = y*A, s = B + k.") <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (t2sC (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 7) (v# 6) (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 3) (v# 2) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ph", "Pl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulC b (v# 7) (v# 6) (v# 15) (v# 14)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (pAd2C (v# 15) (v# 14) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Qh", "Ql"]) (pMulC b (v# 1) (v# 0) (v# 13) (v# 12)) <|
  .tcons (v# 7) (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc dnSB]
def dnSC {Γ : List Ty} (b : Bool) (B k yh yl wh wl ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["B", "k", "yh", "yl", "wh", "wl", "ph", "pl", "qh", "ql"])
    (nm b "betainc_up") .dontCare (dnSB b)
    (.tcons B (.tcons k (.tcons yh (.tcons yl (.tcons wh (.tcons wl (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))))))))

theorem dnSC_eval {Γ : List Ty} (b : Bool) (B k yh yl wh wl ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (dnSC b B k yh yl wh wl ph pl qh ql).evalP rwPool ρ = tQ (dnS b (B.evalP rwPool ρ) (k.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (wh.evalP rwPool ρ, wl.evalP rwPool ρ) ((ph.evalP rwPool ρ, pl.evalP rwPool ρ), (qh.evalP rwPool ρ, ql.evalP rwPool ρ))) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [dnSB, dnS, t2sC_eval, pMulC_eval, pAd2C_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get]

/-- `dnG`. -/
def dnGo (b : Bool) : {Γ : List Ty} → (n j : ℕ) → (B β yh yl wh wl ph pl qh ql : Var Γ .f64) → Exp Γ (.tup [.f64, .f64, .f64, .f64])
  | _, 0, _, _, _, _, _, _, _, ph, pl, qh, ql => .tcons (.var ph) (.tcons (.var pl) (.tcons (.var qh) (.tcons (.var ql) .tnil)))
  | _, n + 1, j, B, β, yh, yl, wh, wl, ph, pl, qh, ql =>
    .ite (.lt64 (dKI (j + 1)) (.var B))
      (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
        (dnSC b (.var β) (dKI j) (.var yh) (.var yl) (.var wh) (.var wl) (.var ph) (.var pl) (.var qh) (.var ql)) <|
        dnGo b n (j + 1) B.succ.succ.succ.succ β.succ.succ.succ.succ yh.succ.succ.succ.succ yl.succ.succ.succ.succ wh.succ.succ.succ.succ wl.succ.succ.succ.succ
          (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)
      (.tcons (.var ph) (.tcons (.var pl) (.tcons (.var qh) (.tcons (.var ql) .tnil))))

theorem dnGo_eval (b : Bool) : ∀ (n j : ℕ) {Γ : List Ty} (B β yh yl wh wl ph pl qh ql : Var Γ .f64) (ρ : Env Γ),
    (dnGo b n j B β yh yl wh wl ph pl qh ql).evalP rwPool ρ =
      tQ (dnG b (ρ.get B) (ρ.get β) (ρ.get yh, ρ.get yl) (ρ.get wh, ρ.get wl) n j ((ρ.get ph, ρ.get pl), (ρ.get qh, ρ.get ql)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, j, _, B, β, yh, yl, wh, wl, ph, pl, qh, ql, ρ => by
    rw [dnGo, dnG]
    simp only [Exp.evalP, dKI_eval, dnSC_eval]
    by_cases h : dK (j + 1) < ρ.get B
    · simp only [h, decide_true, ite_true]
      exact dnGo_eval b n (j + 1) _ _ _ _ _ _ _ _ _ _ _
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]

/-! ## The eight terms -/

/-- `s8S`, on `[ql, qh, pl, ph, xl, xh, a, sl, sh, k1, k]`. -/
def s8SB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "A step of the 8 terms that take a to a + 8, on p/q: p <- (a + b + k - 1)*x*p + (a + k)*q, q <- (a + k)*q.") <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (t2sC (v# 6) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (t2sC (v# 10) (v# 11)) <|
  .unpack (ts := [.f64, .f64]) (names := ["rh", "rl"]) (pMulC b (v# 1) (.add64 (v# 0) (v# 11)) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 1) (v# 0) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (pMulC b (v# 7) (v# 6) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ph", "Pl"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Qh", "Ql"]) (pMulC b (v# 13) (v# 12) (v# 11) (v# 10)) <|
  .tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

@[inherit_doc s8SB]
def s8SC {Γ : List Ty} (b : Bool) (k k1 sh sl a xh xl ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["k", "k1", "sh", "sl", "a", "xh", "xl", "ph", "pl", "qh", "ql"]) (nm b "betainc_shift_step") .hot (s8SB b)
    (.tcons k (.tcons k1 (.tcons sh (.tcons sl (.tcons a (.tcons xh (.tcons xl (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil)))))))))))

theorem s8SC_eval {Γ : List Ty} (b : Bool) (k k1 sh sl a xh xl ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) :
    (s8SC b k k1 sh sl a xh xl ph pl qh ql).evalP rwPool ρ = tQ (s8S b (sh.evalP rwPool ρ, sl.evalP rwPool ρ) (a.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
      (k.evalP rwPool ρ) (k1.evalP rwPool ρ) ((ph.evalP rwPool ρ, pl.evalP rwPool ρ), (qh.evalP rwPool ρ, ql.evalP rwPool ρ))) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [s8SB, s8S, shP, t2sC_eval, pMulC_eval, pAd2C_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get]

/-- `s8L` from `j = i`, then `s8P` from `7`: `k ≤ i` steps. -/
def s8Go (b : Bool) : {Γ : List Ty} → (i : ℕ) → (sh sl a xh xl ph pl qh ql : Var Γ .f64) → Exp Γ (.tup [.f64, .f64, .f64, .f64])
  | _, 0, _, _, _, _, _, ph, pl, qh, ql => .tcons (.var ph) (.tcons (.var pl) (.tcons (.var qh) (.tcons (.var ql) .tnil)))
  | _, i + 1, sh, sl, a, xh, xl, ph, pl, qh, ql =>
    .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
      (s8SC b (dKI (i + 1)) (dKI i) (.var sh) (.var sl) (.var a) (.var xh) (.var xl) (.var ph) (.var pl) (.var qh) (.var ql)) <|
    s8Go b i sh.succ.succ.succ.succ sl.succ.succ.succ.succ a.succ.succ.succ.succ xh.succ.succ.succ.succ xl.succ.succ.succ.succ
      (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero

/-- The steps from `i` down to 1. -/
def s8D (b : Bool) (sab : Pair) (a : Binary64) (x : Pair) : ℕ → Pair × Pair → Pair × Pair
  | 0, z => z
  | i + 1, z => s8D b sab a x i (s8S b sab a x (dK (i + 1)) (dK i) z)

theorem s8Go_eval (b : Bool) : ∀ (i : ℕ) {Γ : List Ty} (sh sl a xh xl ph pl qh ql : Var Γ .f64) (ρ : Env Γ),
    (s8Go b i sh sl a xh xl ph pl qh ql).evalP rwPool ρ =
      tQ (s8D b (ρ.get sh, ρ.get sl) (ρ.get a) (ρ.get xh, ρ.get xl) i ((ρ.get ph, ρ.get pl), (ρ.get qh, ρ.get ql)))
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | i + 1, _, sh, sl, a, xh, xl, ph, pl, qh, ql, ρ => by
    rw [s8Go, s8D]
    simp only [Exp.evalP, dKI_eval, s8SC_eval]
    exact s8Go_eval b i _ _ _ _ _ _ _ _ _ _

private theorem s8D_eq (b : Bool) (sab : Pair) (a : Binary64) (x : Pair) (z : Pair × Pair) : s8D b sab a x 7 z = s8L b sab a x z 7 := by
  simp only [s8D, s8L, Nat.reduceSub, Nat.reduceAdd]

/-- The product of `(s + k)`, `k` from `i` down to 1, on a pair. -/
def shGo (b : Bool) : {Γ : List Ty} → (i : ℕ) → (sh sl ph pl : Var Γ .f64) → Exp Γ (.tup [.f64, .f64])
  | _, 0, _, _, ph, pl => .tcons (.var ph) (.tcons (.var pl) .tnil)
  | _, i + 1, sh, sl, ph, pl =>
    .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (t2sC (.var sh) (dKI (i + 1))) <|
    .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (.var ph.succ.succ) (.var pl.succ.succ) (v# 1) (.add64 (v# 0) (.var sl.succ.succ))) <|
    shGo b i sh.succ.succ.succ.succ sl.succ.succ.succ.succ (.succ .zero) .zero

def shD (b : Bool) (sab : Pair) : ℕ → Pair → Pair
  | 0, z => z
  | i + 1, z => shD b sab i (pMul b z (shP sab (dK (i + 1))))

theorem shGo_eval (b : Bool) : ∀ (i : ℕ) {Γ : List Ty} (sh sl ph pl : Var Γ .f64) (ρ : Env Γ),
    (shGo b i sh sl ph pl).evalP rwPool ρ = tP (shD b (ρ.get sh, ρ.get sl) i (ρ.get ph, ρ.get pl))
  | 0, _, _, _, _, _, _ => rfl
  | i + 1, _, sh, sl, ph, pl, ρ => by
    rw [shGo, shD]
    simp only [Exp.evalP, dKI_eval, t2sC_eval, pMulC_eval]
    exact shGo_eval b i _ _ _ _ _

private theorem shD_eq (b : Bool) (sab : Pair) : shD b sab 6 (shP sab (dK 7)) = s8P b sab 6 := by
  simp only [shD, s8P, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero]

/-- `s8F`, on `[xl, xh, B, a, sl, sh]`. -/
def s8FB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "I_x(a, b) = D*(this) + I_x(a + 8, b): the sum of 8 terms over the front factor, s = a + b.") <|
  .let_ "one" (dKI 1) <|
  .let_ "zero" (.f64 0) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["ph", "pl", "qh", "ql"])
    (s8Go b 7 (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero (.succ .zero) .zero) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (t2sC (v# 11) (dKI 7)) <|
  .let_ "ul" (.add64 (v# 0) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"])
    (shGo b 6 (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) (.succ (.succ .zero)) .zero) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (pDivNC b (v# 8) (v# 7) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["hh", "hl"]) (pDivNC b (v# 15) (.f64 0) (v# 18) (v# 17)) <|
  pMulC b (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc s8FB]
def s8FC {Γ : List Ty} (b : Bool) (sh sl a B xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["sh", "sl", "a", "B", "xh", "xl"]) (nm b "betainc_shift") .dontCare (s8FB b)
    (.tcons sh (.tcons sl (.tcons a (.tcons B (.tcons xh (.tcons xl .tnil))))))

theorem s8FB_eval (b : Bool) (sab x : Pair) (a B : Binary64) :
    (s8FB b).evalP rwPool (.cons x.2 (.cons x.1 (.cons B (.cons a (.cons sab.2 (.cons sab.1 .nil)))))) = tP (s8F b sab a B x) := by
  rw [s8F, ← s8D_eq, ← shD_eq, shP]
  simp only [s8FB, dKI_eval, s8Go_eval, shGo_eval, t2sC_eval, pMulC_eval, pDivNC_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

theorem s8FC_eval {Γ : List Ty} (b : Bool) (sh sl a B xh xl : Exp Γ .f64) (ρ : Env Γ) :
    (s8FC b sh sl a B xh xl).evalP rwPool ρ =
      tP (s8F b (sh.evalP rwPool ρ, sl.evalP rwPool ρ) (a.evalP rwPool ρ) (B.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (s8FB_eval b (_, _) (_, _) _ _)

/-- `x8P`, on `[xl, xh]`. -/
def x8PB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x^8, x taken as at least 2^-100.") <|
  .let_ "tiny" (.lt64 (v# 1) (.f64 0x39b0000000000000)) <|
  .let_ "h" (.ite (v# 0) (.f64 0x39b0000000000000) (v# 2)) <|
  .let_ "l" (.ite (v# 1) (.f64 0) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["h2", "l2"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["h4", "l4"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  pMulC b (v# 1) (v# 0) (v# 1) (v# 0)

@[inherit_doc x8PB]
def x8PC {Γ : List Ty} (b : Bool) (xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["xh", "xl"]) (nm b "betainc_pow8") .hot (x8PB b) (.tcons xh (.tcons xl .tnil))

theorem x8PC_eval {Γ : List Ty} (b : Bool) (xh xl : Exp Γ .f64) (ρ : Env Γ) :
    (x8PC b xh xl).evalP rwPool ρ = tP (x8P b (xh.evalP rwPool ρ, xl.evalP rwPool ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  rw [x8P, selP_eq]
  simp only [x8PB, pMulC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

end Mathri.Special.BetaincReg.F64
