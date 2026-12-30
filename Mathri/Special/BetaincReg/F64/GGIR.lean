/-
The programs of the front factor of the binary64 `betainc_reg`: `ggF` as a C function (`ggFC`), its row of the tables chosen by the low bits
of a word (`ggFB_eval`); `nC` (`nCC`), `frE` (`frEC`) and `frD` (`frDC`).
-/
module

public import Mathri.Special.BetaincReg.F64.Exp2IR
public import Mathri.Special.BetaincReg.F64.LnIR
public import Mathri.Special.BetaincReg.F64.Front
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Tab.GG Tab.KC FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-! ## The table -/

/-- The word `k` of a row, `i` and `j` the starts of the row in the two tables. -/
def ggV (i j : BitVec 32) (k : ℕ) : Binary64 :=
  if k < 64 then lnD (ggA.getD ((i + BitVec.ofNat 32 k).toNat % ggA.length) 0) else lnD (ggD.getD ((j + BitVec.ofNat 32 (k - 64)).toNat % ggD.length) 0)

@[inherit_doc ggV]
def ggVIR {Γ : List Ty} (i j : Var Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  if k < 64 then .ofBits64 (.table "betainc_front" ggA (.iadd (.var i) (.word (BitVec.ofNat 32 k))))
  else .ofBits64 (.table "betainc_front_low" ggD (.iadd (.var j) (.word (BitVec.ofNat 32 (k - 64)))))

theorem ggVIR_eval {Γ : List Ty} (i j : Var Γ .u32) (k : ℕ) (ρ : Env Γ) : (ggVIR i j k).evalP rwPool ρ = ggV (ρ.get i) (ρ.get j) k := by
  unfold ggVIR ggV
  split_ifs <;> rfl

private theorem lens : ggA.length = 512 ∧ ggD.length = 128 ∧ ggE.length = 8 ∧ ggN.length = 8 := by decide +kernel

private def ent (c k : ℕ) : BitVec 64 := if k < 64 then ggA.getD (64 * c + k) 0 else ggD.getD (16 * c + (k - 64)) 0

private theorem ggV_ent (w : BitVec 32) {k : ℕ} (hk : k < 80) : ggV (w <<< 6) (w <<< 4) k = lnD (ent (w.toNat % 8) k) := by
  unfold ggV ent
  rw [lens.1, lens.2.1]
  split_ifs with h
  · congr 2
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · congr 2
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega

/-- The row of `s1^k`. -/
def ggIx : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
  [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], [57, 58, 59, 60, 61, 62, 63, 64, 65, 66],
  [67, 68, 69, 70, 71, 72, 73, 74], [75, 76, 77, 78, 79]]

private theorem rows : ∀ c < 8, ggC0 c = ent c 0 ∧ ggR0' c = (ggIx.getD 0 []).map (ent c) ∧
    ggR1' c = [(ggIx.getD 1 []).map (ent c), (ggIx.getD 2 []).map (ent c), (ggIx.getD 3 []).map (ent c), (ggIx.getD 4 []).map (ent c),
      (ggIx.getD 5 []).map (ent c), (ggIx.getD 6 []).map (ent c)] := by decide +kernel

private theorem small : ∀ l ∈ ggIx, ∀ k ∈ l, k < 80 := by decide

theorem hF_map {α β : Type} (b : Bool) (s : Binary64) (f : β → Binary64) (g : α → β) : ∀ l : List α, hF b s f (l.map g) = hF b s (fun a => f (g a)) l
  | [] => rfl
  | [_] => rfl
  | a :: c :: l => by
    have i := hF_map b s f g (c :: l)
    change pFm b (hF b s f ((c :: l).map g)) s _ = pFm b (hF b s _ (c :: l)) s _
    rw [i]

theorem hF_cong {α : Type} (b : Bool) (s : Binary64) {f g : α → Binary64} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → hF b s f l = hF b s g l
  | [], _ => rfl
  | [a], h => h a (by simp)
  | a :: c :: l, h => by
    have i := hF_cong b s (l := c :: l) fun x m => h x (List.mem_cons_of_mem _ m)
    change pFm b (hF b s f (c :: l)) s _ = pFm b (hF b s g (c :: l)) s _
    rw [i, h a (by simp)]

private theorem row_eq (b : Bool) (s : Binary64) (w : BitVec 32) {l : List ℕ} (h : l ∈ ggIx) :
    hF b s (ggV (w <<< 6) (w <<< 4)) l = hF b s lnD (l.map (ent (w.toNat % 8))) := by
  rw [hF_map]
  exact hF_cong b s fun k m => ggV_ent w (small l h k m)

/-! ## `ggF` -/

/-- `ggF`, on `[nl, n, B, C, w]`: the row is `w` modulo 8. -/
def ggFB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "The factor G of x^A*(l*y)^B in x^A*y^B/(B*Beta(A, B)), l = A + (B - 1)/2, for c <= B <= c + 1, c the low 3 bits of w: a") <|
  .note (.rem "polynomial in s0 = 2(B - c) - 1 and s1, n + nl = 1/l^2 scaled, a row for each power of s1. Only the first terms are pairs.") <|
  .let_ "s0" (.sub64 (.mul64 (.f64 0x4000000000000000) (.sub64 (v# 2) (v# 3))) (.f64 0x3ff0000000000000)) <|
  .let_ "scale" (.ofBits64 (.table "betainc_front_scale" ggN (v# 5))) <|
  .let_ "s1" (pFmIR b (v# 2) (v# 0) (.sub64 (.mul64 (v# 3) (v# 0)) (.f64 0x3ff0000000000000))) <|
  .let_ "i" (.shl (v# 7) 6) <|
  .let_ "j" (.shl (v# 8) 4) <|
  .let_ "v0" (hFIR b (v# 4) (ggVIR (.succ .zero) .zero) (ggIx.getD 0 [])) <|
  .let_ "r1" (hFIR b (v# 5) (ggVIR (.succ (.succ .zero)) (.succ .zero)) (ggIx.getD 1 [])) <|
  .let_ "r2" (hFIR b (v# 6) (ggVIR (.succ (.succ (.succ .zero))) (.succ (.succ .zero))) (ggIx.getD 2 [])) <|
  .let_ "r3" (hFIR b (v# 7) (ggVIR (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))) (ggIx.getD 3 [])) <|
  .let_ "r4" (hFIR b (v# 8) (ggVIR (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ (.succ (.succ (.succ .zero))))) (ggIx.getD 4 [])) <|
  .let_ "r5" (hFIR b (v# 9) (ggVIR (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ (.succ (.succ .zero)))))) (ggIx.getD 5 [])) <|
  .let_ "r6" (hFIR b (v# 10) (ggVIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (ggIx.getD 6 [])) <|
  .let_ "v1" (hFIR b (v# 9) id [v# 5, v# 4, v# 3, v# 2, v# 1, v# 0]) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulDC b (v# 7) (.f64 0) (v# 12)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pAd2C (ggVIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) 0) (.ofBits64 (.table "betainc_front_tail" ggE (v# 19))) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulDC b (v# 4) (.f64 0) (v# 14)) <|
  pAd2C (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc ggFB]
def ggFC {Γ : List Ty} (b : Bool) (w : Exp Γ .u32) (C B n nl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u32, .f64, .f64, .f64, .f64]) (params := ["w", "c", "B", "n", "nl"]) (nm b "betainc_front_factor") .dontCare (ggFB b)
    (.tcons w (.tcons C (.tcons B (.tcons n (.tcons nl .tnil)))))

theorem ggFB_eval (b : Bool) (w : BitVec 32) (C B n nl : Binary64) :
    (ggFB b).evalP rwPool (.cons nl (.cons n (.cons B (.cons C (.cons w .nil))))) = tP (ggF b (w.toNat % 8) C B n nl) := by
  obtain ⟨h0, h1, h2⟩ := rows (w.toNat % 8) (Nat.mod_lt _ (by norm_num))
  have e : ∀ s1 : Binary64, hF b s1 (hF b (ggS0 C B) lnD) (ggR1' (w.toNat % 8)) =
      hF b s1 id [hF b (ggS0 C B) (ggV (w <<< 6) (w <<< 4)) (ggIx.getD 1 []), hF b (ggS0 C B) (ggV (w <<< 6) (w <<< 4)) (ggIx.getD 2 []),
        hF b (ggS0 C B) (ggV (w <<< 6) (w <<< 4)) (ggIx.getD 3 []), hF b (ggS0 C B) (ggV (w <<< 6) (w <<< 4)) (ggIx.getD 4 []),
        hF b (ggS0 C B) (ggV (w <<< 6) (w <<< 4)) (ggIx.getD 5 []), hF b (ggS0 C B) (ggV (w <<< 6) (w <<< 4)) (ggIx.getD 6 [])] := fun s1 => by
    rw [h2, row_eq b _ w (by decide), row_eq b _ w (by decide), row_eq b _ w (by decide), row_eq b _ w (by decide), row_eq b _ w (by decide),
      row_eq b _ w (by decide)]
    rfl
  have t1 : ggN.getD (w.toNat % 8) 0 = ggN.getD (w.toNat % ggN.length) 0 := by rw [lens.2.2.2]
  have t2 : ggE.getD (w.toNat % 8) 0 = ggE.getD (w.toNat % ggE.length) 0 := by rw [lens.2.2.1]
  rw [ggF, e, h0, h1, ← row_eq b _ w (by decide), ← ggV_ent w (by norm_num), ggS1, t1, t2]
  ir_eval [ggFB, hFIR_eval, ggVIR_eval, pMulDC_eval, pAd2C_eval]

theorem ggFC_eval {Γ : List Ty} (b : Bool) (w : Exp Γ .u32) (C B n nl : Exp Γ .f64) (ρ : Env Γ) :
    (ggFC b w C B n nl).evalP rwPool ρ =
      tP (ggF b ((w.evalP rwPool ρ : BitVec 32).toNat % 8) (C.evalP rwPool ρ) (B.evalP rwPool ρ) (n.evalP rwPool ρ) (nl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (ggFB_eval b _ _ _ _ _)

/-! ## `1/l²`, the exponent, the factor -/

/-- `nC`, on `[ll, lh]`. -/
def nCB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "1/l^2, l = lh + ll taken as at most 2^300.") <|
  .let_ "low" (.lt64 (v# 1) (.f64 0x52b0000000000000)) <|
  .let_ "h" (.ite (v# 0) (v# 2) (.f64 0x52b0000000000000)) <|
  .let_ "t" (.ite (v# 1) (v# 2) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pMulC b (v# 1) (v# 0) (v# 1) (v# 0)) <|
  pDivNC b (.f64 0x3ff0000000000000) (.f64 0) (v# 1) (v# 0)

@[inherit_doc nCB]
def nCC {Γ : List Ty} (b : Bool) (lh ll : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["lh", "ll"]) (nm b "betainc_inv_square") .hot (nCB b) (.tcons lh (.tcons ll .tnil))

/-- A choice of a pair, part by part. -/
theorem selP_eq (a c : Binary64) (p q : Pair) :
    (if a < c then p else q) = (if decide (a < c) = true then p.1 else q.1, if decide (a < c) = true then p.2 else q.2) := by
  by_cases h : a < c
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]

theorem nCB_eval (b : Bool) (l : Pair) : (nCB b).evalP rwPool (.cons l.2 (.cons l.1 .nil)) = tP (nC b l) := by
  rw [nC, selP_eq, nP]
  simp only [nCB, pMulC_eval, pDivNC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

theorem nCC_eval {Γ : List Ty} (b : Bool) (lh ll : Exp Γ .f64) (ρ : Env Γ) :
    (nCC b lh ll).evalP rwPool ρ = tP (nC b (lh.evalP rwPool ρ, ll.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (nCB_eval b (_, _))

/-- `frE`, on `[sl, sh, xl, xh, B, a, C, w]`. -/
def frEB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "a*log2(x) + B*log2(l*y) - K(c)*(B - c - 1/2): the exponent of the front factor.") <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulDC b (v# 3) (v# 2) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pMulDC b (v# 3) (v# 2) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (pAd2C (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["kh", "kl"]) (pMulDC b (.ofBits64 (.table "betainc_front_log" kcH (v# 13)))
    (.ofBits64 (.table "betainc_front_log_low" kcL (v# 13))) (.neg64 (.sub64 (.sub64 (v# 10) (v# 12)) (.f64 0x3fe0000000000000)))) <|
  pAd2C (v# 3) (v# 2) (v# 1) (v# 0)

@[inherit_doc frEB]
def frEC {Γ : List Ty} (b : Bool) (w : Exp Γ .u32) (C a B xh xl sh sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u32, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["w", "c", "a", "B", "xh", "xl", "sh", "sl"]) (nm b "betainc_front_exponent") .hot
    (frEB b) (.tcons w (.tcons C (.tcons a (.tcons B (.tcons xh (.tcons xl (.tcons sh (.tcons sl .tnil))))))))

theorem frEB_eval (b : Bool) (w : BitVec 32) (C a B : Binary64) (lx lS : Pair) :
    (frEB b).evalP rwPool (.cons lS.2 (.cons lS.1 (.cons lx.2 (.cons lx.1 (.cons B (.cons a (.cons C (.cons w .nil)))))))) = tP (frE b (w.toNat % 8) C a B lx lS) := by
  have t1 : kcH.getD (w.toNat % 8) 0 = kcH.getD (w.toNat % kcH.length) 0 := rfl
  have t2 : kcL.getD (w.toNat % 8) 0 = kcL.getD (w.toNat % kcL.length) 0 := rfl
  rw [frE, t1, t2, frW]
  simp only [frEB, pMulDC_eval, pAd2C_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

theorem frEC_eval {Γ : List Ty} (b : Bool) (w : Exp Γ .u32) (C a B xh xl sh sl : Exp Γ .f64) (ρ : Env Γ) :
    (frEC b w C a B xh xl sh sl).evalP rwPool ρ = tP (frE b ((w.evalP rwPool ρ : BitVec 32).toNat % 8) (C.evalP rwPool ρ) (a.evalP rwPool ρ) (B.evalP rwPool ρ)
      (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (sh.evalP rwPool ρ, sl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (frEB_eval b _ _ _ _ (_, _) (_, _))

/-- A triple as the value of a tuple. -/
abbrev tT (p : Binary64 × Binary64 × BitVec 64) : (Ty.tup [.f64, .f64, .u64]).denote := (p.1, p.2.1, p.2.2, ())

/-- `frD`, on `[el, eh, nl, n, B, C, w]`. -/
def frDB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u32] (.tup [.f64, .f64, .u64]) :=
  .note (.rem "2^(eh + el)*G as (dh + dl)*2^(k - 2048).") <|
  .unpack (ts := [.f64, .f64, .u64]) (names := ["ph", "pl", "k"]) (x2C b (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (ggFC b (v# 9) (v# 8) (v# 7) (v# 6) (v# 5)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pMulC b (v# 4) (v# 3) (v# 1) (v# 0)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 4) .tnil))

@[inherit_doc frDB]
def frDC {Γ : List Ty} (b : Bool) (w : Exp Γ .u32) (C B n nl eh el : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.u32, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["w", "c", "B", "n", "nl", "eh", "el"]) (nm b "betainc_front") .hot
    (frDB b) (.tcons w (.tcons C (.tcons B (.tcons n (.tcons nl (.tcons eh (.tcons el .tnil)))))))

theorem frDB_eval (b : Bool) (w : BitVec 32) (C B n nl : Binary64) (E : Pair) :
    (frDB b).evalP rwPool (.cons E.2 (.cons E.1 (.cons nl (.cons n (.cons B (.cons C (.cons w .nil))))))) = tT (frD b (w.toNat % 8) C B n nl E) := by
  ir_eval [frDB, x2C_eval, ggFC_eval, pMulC_eval]

theorem frDC_eval {Γ : List Ty} (b : Bool) (w : Exp Γ .u32) (C B n nl eh el : Exp Γ .f64) (ρ : Env Γ) :
    (frDC b w C B n nl eh el).evalP rwPool ρ = tT (frD b ((w.evalP rwPool ρ : BitVec 32).toNat % 8) (C.evalP rwPool ρ) (B.evalP rwPool ρ) (n.evalP rwPool ρ)
      (nl.evalP rwPool ρ) (eh.evalP rwPool ρ, el.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (frDB_eval b _ _ _ _ _ (_, _))

end Mathri.Special.BetaincReg.F64
