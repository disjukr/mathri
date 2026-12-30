/-
The program of the table for the start of the recurrence in `B` of the binary64 `betainc_reg` (`mdSt`): the polynomial `mdF` by blocks of 16
coefficients, `mdBC`, and `mdStC`.
-/
module

public import Mathri.Special.BetaincReg.F64.MidNu
public import Mathri.Special.BetaincReg.F64.SerIR
import Mathri.Special.BetaincReg.F64.IREv
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Tab.Mid FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-! ## A block -/

/-- The word `j` of the block that starts at `k`, in the first or the second table. -/
def mdWIR {Γ : List Ty} (t : Bool) (k : Exp Γ .u32) (j : ℕ) : Exp Γ .f64 :=
  .ofBits64 (if t then .table "betainc_middle_high" mid1 (.iadd k (.word (BitVec.ofNat 32 j))) else .table "betainc_middle" mid0 (.iadd k (.word (BitVec.ofNat 32 j))))

/-- The value of `mdWIR`. -/
def mdE0 (t : Bool) (k : BitVec 32) (j : ℕ) : Binary64 :=
  if t then d64 (mid1.getD ((k + BitVec.ofNat 32 j).toNat % mid1.length) 0).toNat else d64 (mid0.getD ((k + BitVec.ofNat 32 j).toNat % mid0.length) 0).toNat

private theorem mdWIR_eval {Γ : List Ty} (t : Bool) (k : Exp Γ .u32) (j : ℕ) (ρ : Env Γ) : (mdWIR t k j).evalP rwPool ρ = mdE0 t (k.evalP rwPool ρ) j := by
  cases t <;> rfl

/-- `u·s0⁴` and the block `i`, on `[s2, s0, u, i]`. -/
def mdBB (b t : Bool) : Exp [.f64, .f64, .f64, .u32] .f64 :=
  .note (.rem "u*s0^4 + the 16 terms of block i: a row of 4 powers of s2 for each power of s0.") <|
  .let_ "k" (.shl (v# 3) 4) <|
  .let_ "u3" (pFmIR b (v# 3) (v# 2) (hFIR b (v# 1) (mdWIR t (v# 0)) [12, 13, 14, 15])) <|
  .let_ "u2" (pFmIR b (v# 0) (v# 3) (hFIR b (v# 2) (mdWIR t (v# 1)) [8, 9, 10, 11])) <|
  .let_ "u1" (pFmIR b (v# 0) (v# 4) (hFIR b (v# 3) (mdWIR t (v# 2)) [4, 5, 6, 7])) <|
  pFmIR b (v# 0) (v# 5) (hFIR b (v# 4) (mdWIR t (v# 3)) [0, 1, 2, 3])

private theorem ev_shl {Γ : List Ty} (a : Exp Γ .u32) (k : ℕ) (ρ : Env Γ) : (Exp.shl a k).evalP rwPool ρ = (a.evalP rwPool ρ) <<< k := id rfl

private theorem mdBB_eval (b t : Bool) (i : BitVec 32) (u s0 s2 : Binary64) : (mdBB b t).evalP rwPool (.cons s2 (.cons s0 (.cons u (.cons i .nil)))) =
    pFm b (pFm b (pFm b (pFm b u s0 (hF b s2 (mdE0 t (i <<< 4)) [12, 13, 14, 15])) s0 (hF b s2 (mdE0 t (i <<< 4)) [8, 9, 10, 11])) s0
      (hF b s2 (mdE0 t (i <<< 4)) [4, 5, 6, 7])) s0 (hF b s2 (mdE0 t (i <<< 4)) [0, 1, 2, 3]) := by
  unfold mdBB
  simp only [ev_let, ev_note, ev_var, get_zero, get_succ, pFmIR_eval, hFIR_eval, mdWIR_eval, ev_shl]

/-- Block `i`, below 128: the first 64 are in the first table. -/
def mdBC {Γ : List Ty} (b : Bool) (i : ℕ) (u s0 s2 : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "u", "s0", "s2"]) (nm b (if i < 64 then "betainc_middle_block" else "betainc_middle_block_high")) .dontCare
    (mdBB b (decide (64 ≤ i))) (.tcons (.word (BitVec.ofNat 32 (i % 64))) (.tcons u (.tcons s0 (.tcons s2 .tnil))))

private theorem lens : mid0.length = 1024 ∧ mid1.length = 1024 := by decide +kernel

private theorem four (l : List (BitVec 64)) {n : ℕ} (h : n + 4 ≤ l.length) : (l.drop n).take 4 = [l.getD n 0, l.getD (n + 1) 0, l.getD (n + 2) 0, l.getD (n + 3) 0] := by
  have g : ∀ {k : ℕ} (hk : k < l.length), l.getD k 0 = l[k] := fun hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [g (by omega), g (by omega), g (by omega), g (by omega), List.drop_eq_getElem_cons (by omega : n < l.length),
    List.drop_eq_getElem_cons (by omega : n + 1 < l.length),
    List.drop_eq_getElem_cons (by omega : n + 1 + 1 < l.length), List.drop_eq_getElem_cons (by omega : n + 1 + 1 + 1 < l.length)]
  rfl

private theorem blk (i : ℕ) (hi : i < 128) : mdBlk i = [0, 4, 8, 12].map fun r => [0, 1, 2, 3].map fun s =>
    if 64 ≤ i then mid1.getD (16 * (i % 64) + (r + s)) 0 else mid0.getD (16 * (i % 64) + (r + s)) 0 := by
  have e : List.range 4 = [0, 1, 2, 3] := rfl
  unfold mdBlk
  rw [e]
  simp only [List.map_cons, List.map_nil]
  by_cases h : i < 64
  · have n : ¬64 ≤ i := by omega
    rw [Nat.mod_eq_of_lt h]
    simp only [h, n, ite_true, ite_false]
    rw [four _ (by rw [lens.1]; omega), four _ (by rw [lens.1]; omega), four _ (by rw [lens.1]; omega), four _ (by rw [lens.1]; omega)]
  · have n : 64 ≤ i := by omega
    rw [show i % 64 = i - 64 by omega]
    simp only [h, n, ite_true, ite_false]
    rw [four _ (by rw [lens.2]; omega), four _ (by rw [lens.2]; omega), four _ (by rw [lens.2]; omega), four _ (by rw [lens.2]; omega)]

private theorem ent {i j : ℕ} (hj : j < 16) : mdE0 (decide (64 ≤ i)) (BitVec.ofNat 32 (i % 64) <<< 4) j =
    d64 (if 64 ≤ i then mid1.getD (16 * (i % 64) + j) 0 else mid0.getD (16 * (i % 64) + j) 0).toNat := by
  have e : (BitVec.ofNat 32 (i % 64) <<< 4 + BitVec.ofNat 32 j).toNat % 1024 = 16 * (i % 64) + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  unfold mdE0
  rw [lens.1, lens.2, e]
  by_cases h : 64 ≤ i
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]

theorem mdBC_eval {Γ : List Ty} (b : Bool) {i : ℕ} (hi : i < 128) (u s0 s2 : Exp Γ .f64) (ρ : Env Γ) : (mdBC b i u s0 s2).evalP rwPool ρ =
    (mdBlk i).foldr (fun a q => pFm b q (s0.evalP rwPool ρ) (hF b (s2.evalP rwPool ρ) (fun w => d64 w.toNat) a)) (u.evalP rwPool ρ) := by
  rw [blk i hi]
  have s : ∀ {l : List ℕ}, (∀ j ∈ l, j < 16) → ∀ x, hF b x (mdE0 (decide (64 ≤ i)) (BitVec.ofNat 32 (i % 64) <<< 4)) l =
      hF b x (fun w : BitVec 64 => d64 w.toNat) (l.map fun j => if 64 ≤ i then mid1.getD (16 * (i % 64) + j) 0 else mid0.getD (16 * (i % 64) + j) 0) := fun h x => by
    rw [hF_map]
    exact hF_cong b x fun j m => ent (h j m)
  refine (call_ev _ _ _ _ _ ρ).trans ((mdBB_eval b _ _ _ _ _).trans ?_)
  rw [ev_word]
  rw [s (by decide), s (by decide), s (by decide), s (by decide)]
  rfl

/-! ## The polynomial -/

/-- The blocks of a power of `s2⁴`. -/
def mdLIR {Γ : List Ty} (b : Bool) (s0 s2 : Exp Γ .f64) (l : List ℕ) : Exp Γ .f64 := l.foldr (fun i u => mdBC b i u s0 s2) (.f64 0)

theorem mdLIR_eval {Γ : List Ty} (b : Bool) (s0 s2 : Exp Γ .f64) (ρ : Env Γ) : ∀ {l : List ℕ}, (∀ i ∈ l, i < 128) →
    (mdLIR b s0 s2 l).evalP rwPool ρ = hF0 b (s0.evalP rwPool ρ) (hF b (s2.evalP rwPool ρ) fun w => d64 w.toNat) (l.flatMap mdBlk)
  | [], _ => rfl
  | i :: l, h => by
    have r := mdLIR_eval b s0 s2 ρ (l := l) fun j m => h j (List.mem_cons_of_mem _ m)
    unfold hF0 at r ⊢
    rw [List.flatMap_cons, List.foldr_append, ← r]
    exact mdBC_eval b (h i List.mem_cons_self) _ _ _ ρ

/-- A power of `s1`, `q = s2⁴`. -/
def mdJIR {Γ : List Ty} (b : Bool) (s0 s2 q : Exp Γ .f64) (k : ℕ) : Exp Γ .f64 := hFIR b q (mdLIR b s0 s2) (midP.getD k [])

private theorem small : ∀ k < 10, ∀ l ∈ midP.getD k [], ∀ i ∈ l, i < 128 := by decide

theorem mdJIR_eval {Γ : List Ty} (b : Bool) (s0 s2 q : Exp Γ .f64) {k : ℕ} (hk : k < 10) (ρ : Env Γ) : (mdJIR b s0 s2 q k).evalP rwPool ρ =
    mdJF b (s0.evalP rwPool ρ) (s2.evalP rwPool ρ) (q.evalP rwPool ρ) ((midP.getD k []).map (List.flatMap mdBlk)) := by
  unfold mdJIR mdJF
  rw [hFIR_eval, hF_map]
  exact hF_cong b _ fun l m => mdLIR_eval b s0 s2 ρ (small k hk l m)

/-- `mdPr`, on `[tl, th, n, B]`. -/
def mdPB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "I_x(A, B)*A*y*Beta(A, B)/(x^A*y^B)/l for 0 < B <= 1, l = A + (B - 1)/2, n = 1/l^2 and t = (1 + x)/(1 + x + 2*l*y): a polynomial in") <|
  .note (.rem "s0 = 2B - 1, s1 and s2, by powers of s1. Only the first terms are pairs.") <|
  .let_ "s0" (.sub64 (.mul64 (.f64 0x4000000000000000) (v# 3)) (.f64 0x3ff0000000000000)) <|
  .let_ "s1" (.sub64 (.mul64 (.f64 0x405c000000000000) (v# 3)) (.f64 0x3ff0000000000000)) <|
  .let_ "s2" (.mul64 (.f64 0x4010000000000000) (.add64 (.sub64 (v# 3) (.f64 0x3fd9400000000000)) (v# 2))) <|
  .let_ "q2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "q4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "c" (hFIR b (v# 2) (fun w : BitVec 64 => .f64 w.toNat) midC) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pMulDC b (v# 0) (.f64 0) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pAd2C (.f64 (midA.getD 0 0).toNat) (.f64 (midA.getD 1 0).toNat) (v# 1) (v# 0)) <|
  .let_ "r0" (mdJIR b (v# 9) (v# 7) (v# 5) 0) <|
  .unpack (ts := [.f64, .f64]) (names := ["bh", "bl"]) (pMulDC b (v# 0) (.f64 0) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pAd2C (v# 4) (v# 3) (v# 1) (v# 0)) <|
  .let_ "r1" (mdJIR b (v# 14) (v# 12) (v# 10) 1) <|
  .let_ "r2" (mdJIR b (v# 15) (v# 13) (v# 11) 2) <|
  .let_ "r3" (mdJIR b (v# 16) (v# 14) (v# 12) 3) <|
  .let_ "r4" (mdJIR b (v# 17) (v# 15) (v# 13) 4) <|
  .let_ "r5" (mdJIR b (v# 18) (v# 16) (v# 14) 5) <|
  .let_ "r6" (mdJIR b (v# 19) (v# 17) (v# 15) 6) <|
  .let_ "r7" (mdJIR b (v# 20) (v# 18) (v# 16) 7) <|
  .let_ "r8" (mdJIR b (v# 21) (v# 19) (v# 17) 8) <|
  .let_ "r9" (mdJIR b (v# 22) (v# 20) (v# 18) 9) <|
  .let_ "v" (hFIR b (v# 22) id [(v# 8), (v# 7), (v# 6), (v# 5), (v# 4), (v# 3), (v# 2), (v# 1), (v# 0)]) <|
  .unpack (ts := [.f64, .f64]) (names := ["wh", "wl"]) (pMulDC b (v# 0) (.f64 0) (v# 23)) <|
  pAd2C (v# 13) (v# 12) (v# 1) (v# 0)

@[inherit_doc mdPB]
def mdPC {Γ : List Ty} (b : Bool) (B n th tl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["B", "n", "th", "tl"]) (nm b "betainc_middle_poly") .dontCare (mdPB b)
    (.tcons B (.tcons n (.tcons th (.tcons tl .tnil))))

private theorem mdV_eq (b : Bool) (s0 s1 s2 : Binary64) : mdV b s0 s1 s2 =
    hF b s1 id ([1, 2, 3, 4, 5, 6, 7, 8, 9].map fun k => mdJF b s0 s2 (mdQ s2) ((midP.getD k []).map (List.flatMap mdBlk))) := by
  rw [hF_map]
  exact hF_map b s1 (mdJF b s0 s2 (mdQ s2)) (fun k => (midP.getD k []).map (List.flatMap mdBlk)) [1, 2, 3, 4, 5, 6, 7, 8, 9]

private theorem mdU_eq (b : Bool) (s0 s2 : Binary64) : mdU b s0 s2 = mdJF b s0 s2 (mdQ s2) ((midP.getD 0 []).map (List.flatMap mdBlk)) := id rfl

private theorem hFI_eval {Γ : List Ty} (b : Bool) (s : Exp Γ .f64) (l : List (Exp Γ .f64)) (ρ : Env Γ) :
    (hFIR b s id l).evalP rwPool ρ = hF b (s.evalP rwPool ρ) id (l.map fun a => a.evalP rwPool ρ) := by
  rw [hFIR_eval, hF_map]; rfl

private theorem hFW_eval {Γ : List Ty} (b : Bool) (s : Exp Γ .f64) (l : List (BitVec 64)) (ρ : Env Γ) :
    (hFIR b s (fun w : BitVec 64 => .f64 w.toNat) l).evalP rwPool ρ = hF b (s.evalP rwPool ρ) (fun w => d64 w.toNat) l := hFIR_eval _ _ _ _ _

theorem mdPB_eval (b : Bool) (B n : Binary64) (t : Pair) : (mdPB b).evalP rwPool (.cons t.2 (.cons t.1 (.cons n (.cons B .nil)))) = tP (mdPr b B n t) := by
  unfold mdPB mdPr mdF
  rw [mdV_eq, mdU_eq]
  unfold mdC mdQ mdS0 mdS1 mdS2
  ir_ev [List.map_cons, List.map_nil, pMulDC_eval, pAd2C_eval, hFI_eval, hFW_eval,
      mdJIR_eval b _ _ _ (by norm_num : 0 < 10), mdJIR_eval b _ _ _ (by norm_num : 1 < 10), mdJIR_eval b _ _ _ (by norm_num : 2 < 10),
    mdJIR_eval b _ _ _ (by norm_num : 3 < 10), mdJIR_eval b _ _ _ (by norm_num : 4 < 10), mdJIR_eval b _ _ _ (by norm_num : 5 < 10),
    mdJIR_eval b _ _ _
        (by norm_num : 6 < 10), mdJIR_eval b _ _ _ (by norm_num : 7 < 10), mdJIR_eval b _ _ _ (by norm_num : 8 < 10), mdJIR_eval b _ _ _ (by norm_num : 9 < 10)]

theorem mdPC_eval {Γ : List Ty} (b : Bool) (B n th tl : Exp Γ .f64) (ρ : Env Γ) : (mdPC b B n th tl).evalP rwPool ρ =
    tP (mdPr b (B.evalP rwPool ρ) (n.evalP rwPool ρ) (th.evalP rwPool ρ, tl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (mdPB_eval b _ _ (_, _))

/-! ## The start -/

/-- `mdSt`, on `[xl, xh, yl, yh, al, ah, ll, lh, B]`. -/
def mdStB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "The start from the table: its value times A, over l.") <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["zh", "zl"]) (pMulC b (v# 9) (v# 8) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (v# 3) (v# 2) (.mul64 (.f64 0x4000000000000000) (v# 1)) (.mul64 (.f64 0x4000000000000000) (v# 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pDivNC b (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["fh", "fl"]) (mdPC b (v# 16) (.div64 (.div64 (.f64 0x3ff0000000000000) (v# 15)) (v# 15)) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 1) (v# 0) (v# 15) (v# 14)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 19) (.tcons (v# 18) .tnil)))

@[inherit_doc mdStB]
def mdStC {Γ : List Ty} (b : Bool) (B lh ll ah al yh yl xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["B", "lh", "ll", "ah", "al", "yh", "yl", "xh", "xl"])
      (nm b "betainc_middle_start") .hot (mdStB b)
    (.tcons B (.tcons lh (.tcons ll (.tcons ah (.tcons al (.tcons yh (.tcons yl (.tcons xh (.tcons xl .tnil)))))))))

theorem mdStB_eval (b : Bool) (B : Binary64) (l a y x : Pair) :
    (mdStB b).evalP rwPool (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 (.cons a.2 (.cons a.1 (.cons l.2 (.cons l.1 (.cons B .nil))))))))) = tQ (mdSt b B l a y x) := by
  unfold mdStB mdSt mdN mdTp mdO pDbl
  ir_ev [pMulC_eval, pAd2C_eval, pDivNC_eval, mdPC_eval]

theorem mdStC_eval {Γ : List Ty} (b : Bool) (B lh ll ah al yh yl xh xl : Exp Γ .f64) (ρ : Env Γ) : (mdStC b B lh ll ah al yh yl xh xl).evalP rwPool ρ =
    tQ (mdSt b (B.evalP rwPool ρ) (lh.evalP rwPool ρ, ll.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (xh.evalP rwPool ρ, xl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (mdStB_eval b _ (_, _) (_, _) (_, _) (_, _))

end Mathri.Special.BetaincReg.F64
