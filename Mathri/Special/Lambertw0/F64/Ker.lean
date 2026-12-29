/-
The kernel of the rows of the binary64 `lambertw0` and `lambertwm1` (docs/lambertw0.md): on the words `h0, c1, …, c12` of
a row and the reduced argument `z`,

    l = z·c1 + z²·(c2 + c3·z + … + c12·z^10)

by Estrin's scheme, with FMA (`f`) or without, and the sum `h0 + l`. `z` may stand for a real `Z` it is only close to:
`wk_close` bounds `l` against the polynomial at `Z` by the check `wkOK` (`Mathri.IR.SL`).
-/
module

public import Mathri.IR.SL.Bound
public import Mathri.Erf.F64.Row.Fn
public import Mathri.Erf.F64.Row.Cell
public import Mathri.Real.ListPoly
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.F64 Mathri.IR Mathri.Erf Mathri.Atan Mathri.Real FloatLib.Floats

/-- The kernel with FMA. -/
def wkOps : List SL.Op := sl% [h0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, z] {
  z2 := z * z;
  a0 := fma(z, c3, c2);
  a1 := fma(z, c5, c4);
  a2 := fma(z, c7, c6);
  a3 := fma(z, c9, c8);
  a4 := fma(z, c11, c10);
  z4 := z2 * z2;
  b0 := fma(z2, a1, a0);
  b1 := fma(z2, a3, a2);
  b2 := fma(z2, c12, a4);
  d := fma(z4, b2, b1);
  q := fma(z4, d, b0);
  t := z2 * q;
  l := fma(z, c1, t); }

/-- The kernel without FMA. -/
def wkOpsN : List SL.Op := sl% [h0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, z] {
  z2 := z * z;
  m0 := z * c3;
  a0 := m0 + c2;
  m1 := z * c5;
  a1 := m1 + c4;
  m2 := z * c7;
  a2 := m2 + c6;
  m3 := z * c9;
  a3 := m3 + c8;
  m4 := z * c11;
  a4 := m4 + c10;
  z4 := z2 * z2;
  n0 := z2 * a1;
  b0 := n0 + a0;
  n1 := z2 * a3;
  b1 := n1 + a2;
  n2 := z2 * c12;
  b2 := n2 + a4;
  p1 := z4 * b2;
  d := p1 + b1;
  p0 := z4 * d;
  q := p0 + b0;
  t := z2 * q;
  s := z * c1;
  l := s + t; }

/-- The inputs, the latest first. -/
def wkIn (cs : List ℕ) (z : Binary64) : List Binary64 := z :: cs.reverse.map SL.word

/-- `l`. -/
def wk (f : Bool) (cs : List ℕ) (z : Binary64) : Binary64 :=
  (SL.run (if f then wkOps else wkOpsN) (wkIn cs z)).getD 0 (SL.word 0)

/-- The polynomial of `l`. -/
def wkPoly (cs : List ℕ) : List ℚ := 0 :: cs.tail.map dq

/-- The bounds of `z` as a value for `Z`: `|Z| ≤ m/2^256`, `|z - Z| ≤ e/2^256`. -/
def wzAV (m e : ℕ) : SL.AV := ⟨m, 0, e, 0, 1074⟩

/-- `|l - l*| ≤ Er/2^256`, for one form. -/
def wkOK1 (ops : List SL.Op) (m e : ℕ) (cs : List ℕ) (Er : ℕ) : Bool :=
  match cs.reverse.mapM SL.cst with
  | none => false
  | some as => match SL.absRun rowCfg ops (wzAV m e :: as) with
    | some (l :: _) => decide (l.p = 0 ∧ l.e ≤ Er)
    | _ => false

/-- The check of both forms. -/
def wkOK (m e : ℕ) (cs : List ℕ) (Er : ℕ) : Bool :=
  decide (cs.length = 13) && cs.all isFinW && wkOK1 wkOps m e cs Er && wkOK1 wkOpsN m e cs Er

/-- The constants' bounds hold. -/
theorem goods_cst {ρ : ℝ} : ∀ {ws : List ℕ} {as : List SL.AV}, ws.mapM SL.cst = some as →
    SL.Goods ρ as (ws.map SL.word) (ws.map wv)
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: ws, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_cst has⟩

private theorem wk_irun (f : Bool) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : ℕ) (z : Binary64) (Z : ℝ) :
    (SL.irun (if f then wkOps else wkOpsN) (wkIn [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] z)
      (Z :: [w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
      Z * wv w1 + Z * Z * (Z * Z * (Z * Z) * (Z * Z * (Z * Z) * (Z * Z * wv w12 + (Z * wv w11 + wv w10)) +
        (Z * Z * (Z * wv w9 + wv w8) + (Z * wv w7 + wv w6))) + (Z * Z * (Z * wv w5 + wv w4) + (Z * wv w3 + wv w2))) := by
  cases f <;> rfl

theorem wzAV_good {m e : ℕ} {z : Binary64} {Z : ℝ} (fz : Fin64 z) (hm : |Z| * 2 ^ 256 ≤ m)
    (he : |val z - Z| * 2 ^ 256 ≤ e) : (wzAV m e).Good 1 z Z := by
  refine ⟨fz, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩ <;> rw [SL.S_eq] <;> simp only [wzAV, pow_zero, mul_one]
  · exact hm
  · rw [Nat.cast_zero]; positivity
  · exact he

/-- **The kernel** against its polynomial at `Z`. -/
theorem wk_close (f : Bool) {m e : ℕ} {cs : List ℕ} {Er : ℕ} (h : wkOK m e cs Er = true) {z : Binary64} {Z : ℝ}
    (fz : Fin64 z) (hm : |Z| * 2 ^ 256 ≤ m) (he : |val z - Z| * 2 ^ 256 ≤ e) :
    Fin64 (wk f cs z) ∧ |val (wk f cs z) - pv (wkPoly cs) Z| ≤ Er / 2 ^ 256 := by
  simp only [wkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hf⟩, h1⟩, h2⟩ := h
  have hk : wkOK1 (if f then wkOps else wkOpsN) m e cs Er = true := by cases f <;> assumption
  unfold wkOK1 at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  split at hk
  swap
  · exact absurd hk Bool.false_ne_true
  rename_i l rest hrs
  obtain ⟨hp, hE⟩ := of_decide_eq_true hk
  have g0 : SL.Goods 1 (wzAV m e :: as) (z :: cs.reverse.map SL.word) (Z :: cs.reverse.map wv) :=
    ⟨wzAV_good fz hm he, goods_cst has⟩
  have g := SL.absRun_last rowCfg_ok g0 hrs
  refine ⟨g.1, ?_⟩
  have k := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at k
  rw [le_div_iff₀ (by positivity)]
  have hE' : (l.e : ℝ) ≤ Er := by exact_mod_cast hE
  refine le_trans (le_of_eq ?_) (k.trans hE')
  congr 2
  match cs, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12], _ =>
    refine congrArg₂ _ rfl ?_
    have hd : ∀ w ∈ [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12], wv w = dq w := fun w hw =>
      wv_dq (List.all_eq_true.1 hf w hw)
    simp only [List.forall_mem_cons] at hd
    obtain ⟨-, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, -⟩ := hd
    refine Eq.trans ?_ (wk_irun f w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 z Z).symm
    rw [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12]
    simp only [wkPoly, List.tail_cons, List.map_cons, List.map_nil, pv_cons, pv_nil, Rat.cast_zero]
    ring

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The words `h0, c1, …, c12` of the row at `r`. -/
def wkW (T : List (BitVec 64)) (r : BitVec 32) : List ℕ :=
  [rwAt T r 1, rwAt T r 2, rwAt T r 3, rwAt T r 4, rwAt T r 5, rwAt T r 6, rwAt T r 7, rwAt T r 8, rwAt T r 9,
    rwAt T r 10, rwAt T r 11, rwAt T r 12, rwAt T r 13]

/-- `h0 + l` on the row at `r`. -/
def wRow (f : Bool) (T : List (BitVec 64)) (r : BitVec 32) (z : Binary64) : Binary64 :=
  SL.word (rwAt T r 1) + wk f (wkW T r) z

/-- The sum of the first input and the last value. -/
def wkSum {Γ : List Ty} (ops : List SL.Op) : Exp (SL.Ctx Γ 14) .f64 :=
  SL.compile (Γ := Γ) ops 14 (.add64 (SL.varIR (SL.after ops 14) (SL.after ops 14 - 1)) (SL.varIR (SL.after ops 14) 0))

/-- `wRow`, on `[z, r, …]`. -/
def wRowIR (f : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "The row at r: c, h0, c1, ..., c12. W = h0 + (c1*z + c2*z^2 + ... + c12*z^12), by Estrin's scheme.") <|
  .let_ "h0" (rwIR T (v# 1) 1) <|
  .let_ "c1" (rwIR T (v# 2) 2) <| .let_ "c2" (rwIR T (v# 3) 3) <| .let_ "c3" (rwIR T (v# 4) 4) <|
  .let_ "c4" (rwIR T (v# 5) 5) <| .let_ "c5" (rwIR T (v# 6) 6) <| .let_ "c6" (rwIR T (v# 7) 7) <|
  .let_ "c7" (rwIR T (v# 8) 8) <| .let_ "c8" (rwIR T (v# 9) 9) <| .let_ "c9" (rwIR T (v# 10) 10) <|
  .let_ "c10" (rwIR T (v# 11) 11) <| .let_ "c11" (rwIR T (v# 12) 12) <| .let_ "c12" (rwIR T (v# 13) 13) <|
  .let_ "z1" (v# 13) <|
  if f then wkSum (Γ := .f64 :: .u32 :: Γ) wkOps else wkSum (Γ := .f64 :: .u32 :: Γ) wkOpsN

private theorem wkSum_eval {Γ : List Ty} (ops : List SL.Op) (ρ : Env (SL.Ctx Γ 14)) :
    (wkSum ops).evalP rwPool ρ = (SL.run ops (SL.vals 14 ρ)).getD (SL.after ops 14 - 1) (SL.word 0) +
      (SL.run ops (SL.vals 14 ρ)).getD 0 (SL.word 0) := by
  unfold wkSum
  rw [SL.compile_eval]
  simp only [Exp.evalP, SL.varIR_run]

theorem wRowIR_eval (f : Bool) (T : List (BitVec 64)) (z : Binary64) (r : BitVec 32) (ρ : Env Γ) :
    (wRowIR f T).evalP rwPool (.cons z (.cons r ρ)) = wRow f T r z := by
  cases f
  · exact wkSum_eval (Γ := .f64 :: .u32 :: Γ) wkOpsN _
  · exact wkSum_eval (Γ := .f64 :: .u32 :: Γ) wkOps _

end

end Mathri.Special.Lambertw0.F64
