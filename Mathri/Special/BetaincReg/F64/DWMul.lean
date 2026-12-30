/-
Products of the pairs of `Mathri.Special.BetaincReg.F64.DW`: `pMul`, and `pMulD` of a pair by a double.
-/
module

public import Mathri.Special.BetaincReg.F64.DW
import Mathri.Special.F64.TwoProdWide
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000

variable {x y z : Binary64} {k j M : ℝ} {p q : Pair} {X Y : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- How the C compiler is told to treat the products, quotients and roots of pairs in this program: `b` is whether there is FMA. Inlined with
FMA; ordinary functions without, where a product of two doubles takes 17 operations: 14 KB less scalar code for about a tenth more time. This
definition is the only place to change. -/
def pairInl (b : Bool) : Inline := if b then .hot else .dontCare

/-- `pMul`, as `Mathri.Special.F64.pMulC` but for `pairInl`: within this namespace this one is meant. -/
def pMulC {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ph", "pl", "qh", "ql"]) (nm b "dw_mul") (pairInl b) (pMulB b)
    (.tcons ph (.tcons pl (.tcons qh (.tcons ql .tnil))))

theorem pMulC_eval {Γ : List Ty} (b : Bool) (ph pl qh ql : Exp Γ .f64) (ρ : Env Γ) : (pMulC b ph pl qh ql).evalP rwPool ρ =
    tP (pMul b (ph.evalP rwPool ρ, pl.evalP rwPool ρ) (qh.evalP rwPool ρ, ql.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (pMulB_eval b _ _ _ _)

/-- A pair times a double. -/
def pMulD (b : Bool) (p : Pair) (z : Binary64) : Pair :=
  let P := p.1 * z
  pF2 P (pFm b p.2 z (mulE b p.1 z P))

/-- `pMulD`. -/
def pMulDB (b : Bool) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "P" (.mul64 (v# 2) (v# 0)) <|
  pF2C (v# 0) (pFmIR b (v# 2) (v# 1) (mulEIR b (v# 3) (v# 1) (v# 0)))

@[inherit_doc pMulDB]
def pMulDC {Γ : List Ty} (b : Bool) (ph pl z : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["ph", "pl", "z"]) (nm b "dw_mul_d") (pairInl b) (pMulDB b) (.tcons ph (.tcons pl (.tcons z .tnil)))

theorem pMulDB_eval (b : Bool) (ph pl z : Binary64) :
    (pMulDB b).evalP rwPool (.cons z (.cons pl (.cons ph .nil))) = tP (pMulD b (ph, pl) z) := by
  ir_eval [pMulDB, pF2C_eval]

theorem pMulDC_eval {Γ : List Ty} (b : Bool) (ph pl z : Exp Γ .f64) (ρ : Env Γ) :
    (pMulDC b ph pl z).evalP rwPool ρ = tP (pMulD b (ph.evalP rwPool ρ, pl.evalP rwPool ρ) (z.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (pMulDB_eval b _ _ _)

/-- `pFm_spec`, for terms of any size. -/
theorem pFm_wide (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ M) (h2 : |val z| ≤ M) (hM : M ≤ 2 ^ 990) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤ 4 / 2 ^ 53 * M + 4 / 2 ^ 1000 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans h1
  have hs := T h1 h2
  have B : (2 : ℝ) ^ 990 * 8 + 2 ≤ 2 ^ 1000 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by norm_num
  cases b
  · change Fin64 (x * y + z) ∧ |val (x * y + z) - _| ≤ _
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (h1.trans (by linarith only [hM, B, M0]))
    have a1 := T e1 hs
    rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at a1
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (a1.trans (by linarith only [h1, hM, B, t1, M0]))
    refine ⟨f2, ?_⟩
    have := T e2 e1
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at this
    linarith only [this, a1, h1, M0, t0]
  · change Fin64 (ExecFloat.Binary.fma x y z) ∧ |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    obtain ⟨f, e1⟩ := op_fma fx fy fz (hs.trans (by linarith only [hM, B, M0]))
    exact ⟨f, by linarith only [e1, hs, M0, t0]⟩

/-- **A product and its error**, which is exact, in the wide range. -/
theorem mulE_wide (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (x0 : 1 / 2 ^ 895 ≤ |val x|) (x1 : |val x| ≤ 2 ^ 895) (y0 : 1 / 2 ^ 895 ≤ |val y|)
    (y1 : |val y| ≤ 2 ^ 895) (z0 : 1 / 2 ^ 895 ≤ |val x * val y|) (z1 : |val x * val y| ≤ 2 ^ 895) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ val (mulE b x y (x * y)) = val x * val y - val (x * y) ∧
      |val (x * y) - val x * val y| ≤ 9 / 8 / 2 ^ 53 * |val x * val y| := by
  have B : (2 : ℝ) ^ 895 * 8 ≤ 2 ^ 1000 := by norm_num
  have B0 : (0 : ℝ) < 2 ^ 895 := by positivity
  obtain ⟨f, v, e⟩ := op_mul fx fy (by linarith only [z1, B, B0])
  have e' : |val (x * y) - val x * val y| ≤ 9 / 8 / 2 ^ 53 * |val x * val y| := by
    linarith only [e, z0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 895)), abs_nonneg (val x * val y)]
  have lo : ∀ {r : ℝ}, 1 / 2 ^ 895 ≤ r → (2 : ℝ) ^ (-900 : ℤ) ≤ r := fun h => le_trans (by norm_num) h
  have hi : ∀ {r : ℝ}, r ≤ 2 ^ 895 → r ≤ (2 : ℝ) ^ (900 : ℤ) := fun h => h.trans (by norm_num)
  refine ⟨f, ?_⟩
  cases b
  · obtain ⟨-, g1, g2⟩ := dkP_wide fx fy (lo x0) (hi x1) (lo y0) (hi y1) (lo z0) (z1.trans (by norm_num))
    exact ⟨g1, g2, e'⟩
  · have hx : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) x0)
    have hy : val y ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) y0)
    obtain ⟨A, a1, a2⟩ := exists_binade hx
    obtain ⟨C, c1, c2⟩ := exists_binade hy
    have hAC : -968 ≤ A + C := by
      have h1 : (2 : ℝ) ^ (-900 : ℤ) < 2 ^ (A + 1 + (C + 1)) := by
        rw [zpow_add₀ (by norm_num)]
        refine (lo z0).trans_lt ?_
        rw [abs_mul]
        exact mul_lt_mul'' a2 c2 (abs_nonneg _) (abs_nonneg _)
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
      omega
    have g := mul_err_onGrid (onGrid_val fx) (onGrid_val fy) a1 c1 hAC
    rw [← v] at g
    have g := onGrid_neg g
    have r : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg f]; ring
    rw [← r] at g
    have h := fma_fin fx fy (neg_fin f) (by
      rw [r, abs_neg]; refine le_trans ?_ big900; linarith only [e', z1, B, B0, abs_nonneg (val x * val y)])
    refine ⟨h, ?_, e'⟩
    show val (ExecFloat.Binary.fma x y (-(x * y))) = _
    rw [fma_exact h g, r]; ring

/-- The end of a product: the head `P` of `x y`, its error `e`, the other terms `m` rounded to `w`. -/
private theorem fin_mul {P w : Binary64} {V m : ℝ} (fP : Fin64 P) (fw : Fin64 w) (hP : |val P - V| ≤ 9 / 8 / 2 ^ 53 * |V|)
    (V1 : |V| ≤ 2 ^ 895) (hm : |m| ≤ 5 / 4 / 2 ^ 49 * |V|) {c : ℝ} (c1 : c ≤ 4) (hw : |val w - (V - val P + m)| ≤ c / 2 ^ 100 * |V|) :
    Fin64 (pF2 P w).1 ∧ Fin64 (pF2 P w).2 ∧ Nm (pF2 P w) ∧ |val (pF2 P w).1 + val (pF2 P w).2 - (V + m)| ≤ c / 2 ^ 100 * |V| := by
  have V0 := abs_nonneg V
  have c' : c / 2 ^ 100 * |V| ≤ 4 / 2 ^ 100 * |V| := by gcongr
  have h1 := T hw (T ((abs_sub_comm _ _).trans_le hP) hm)
  rw [sub_add_cancel] at h1
  have h2 := abs_sub_abs_le_abs_sub (val P) V
  have h3 := abs_sub_abs_le_abs_sub V (val P)
  rw [abs_sub_comm] at h3
  obtain ⟨g1, g2, g3, g4, -⟩ := f2_ord fP fw (by linarith only [h2, hP, V1, V0, (by norm_num : (2 : ℝ) ^ 895 * 2 ≤ 2 ^ 995)])
    (by linarith only [h1, h3, hP, c', V0])
  refine ⟨g1, g2, g4, ?_⟩
  rwa [g3, show val P + val w - (V + m) = val w - (V - val P + m) by ring]

/-- What a product needs of the head of a pair. -/
theorem Dw.wide (hp : Dw k p X) (hk : k ≤ 2 ^ 40) (rX : Rg X) : 1 / 2 ^ 893 ≤ |val p.1| ∧ |val p.1| ≤ 2 ^ 893 := by
  obtain ⟨h1, h2, -⟩ := Dw.head hp hk
  constructor
  · linarith only [h2, rX.lo, abs_nonneg (val p.1), (by norm_num : (1 : ℝ) / 2 ^ 893 * 8 = 1 / 2 ^ 890), (by norm_num : (0 : ℝ) < 1 / 2 ^ 893)]
  · linarith only [h1, rX.hi, abs_nonneg X, (by norm_num : (2 : ℝ) ^ 890 * 8 = 2 ^ 893)]

theorem lo895 {r : ℝ} (h : 1 / 2 ^ 893 ≤ r) : 1 / 2 ^ 895 ≤ r := le_trans (by norm_num) h

theorem hi895 {r : ℝ} (h : r ≤ 2 ^ 893) : r ≤ 2 ^ 895 := h.trans (by norm_num)

/-- The product of the heads against that of the values. -/
theorem heads_mul {x y : ℝ} (hx : |x - X| ≤ 1 / 2 ^ 49 * |X|) (hy : |y - Y| ≤ 1 / 2 ^ 49 * |Y|) : |x * y - X * Y| ≤ 9 / 4 / 2 ^ 49 * |X * Y| := by
  have h := T (T (P hx (le_refl |Y|)) (P (le_refl |X|) hy)) (P hx hy)
  rw [show (x - X) * Y + X * (y - Y) + (x - X) * (y - Y) = x * y - X * Y by ring] at h
  rw [abs_mul]
  have := mul_nonneg (abs_nonneg X) (abs_nonneg Y)
  linarith only [h, this]

theorem prod_range (rXY : Rg (X * Y)) {V : ℝ} (h : |V - X * Y| ≤ 9 / 4 / 2 ^ 49 * |X * Y|) :
    1 / 2 ^ 895 ≤ |V| ∧ |V| ≤ 2 ^ 895 ∧ |V| ≤ (1 + 1 / 2 ^ 47) * |X * Y| := by
  have h1 := abs_sub_abs_le_abs_sub V (X * Y)
  have h2 := abs_sub_abs_le_abs_sub (X * Y) V
  rw [abs_sub_comm] at h2
  have p0 := rXY.pos
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, h2, p0, rXY.lo, (by norm_num : (1 : ℝ) / 2 ^ 895 * 32 = 1 / 2 ^ 890), (by norm_num : (0 : ℝ) < 1 / 2 ^ 895)]
  · linarith only [h, h1, p0, rXY.hi, (by norm_num : (2 : ℝ) ^ 890 * 32 = 2 ^ 895)]
  · linarith only [h, h1, p0]

/-- The errors of the factors in a product. -/
theorem prod_err {x y : ℝ} (hk : k ≤ 2 ^ 40) (hx : |x - X| ≤ k / 2 ^ 100 * |X|) (hy : |y - Y| ≤ j / 2 ^ 100 * |Y|) (hj : j ≤ 2 ^ 40) :
    |x * y - X * Y| ≤ (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| := by
  have h := T (T (P hx (le_refl |Y|)) (P (le_refl |X|) hy)) (P (hx.trans (small_k hk X)) hy)
  rw [show (x - X) * Y + X * (y - Y) + (x - X) * (y - Y) = x * y - X * Y by ring] at h
  refine h.trans ?_
  have p0 := mul_nonneg (abs_nonneg X) (abs_nonneg Y)
  have h1 : j * (|X| * |Y|) ≤ 2 ^ 40 * (|X| * |Y|) := by gcongr
  rw [abs_mul]
  rw [show k / 2 ^ 100 * |X| * |Y| + |X| * (j / 2 ^ 100 * |Y|) + 1 / 2 ^ 60 * |X| * (j / 2 ^ 100 * |Y|) =
    k / 2 ^ 100 * (|X| * |Y|) + j / 2 ^ 100 * (|X| * |Y|) + 1 / 2 ^ 160 * (j * (|X| * |Y|)) by ring,
    show (k + j + 1 / 2 ^ 10) / 2 ^ 100 * (|X| * |Y|) = k / 2 ^ 100 * (|X| * |Y|) + j / 2 ^ 100 * (|X| * |Y|) + 1 / 2 ^ 110 * (|X| * |Y|) by ring]
  linarith only [h1, p0]

/-- **The product.** -/
theorem Dw.mul (b : Bool) (hp : Dw k p X) (hq : Dw j q Y) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40) (rX : Rg X) (rY : Rg Y)
    (rXY : Rg (X * Y)) : Dw (k + j + 2) (pMul b p q) (X * Y) ∧ Nm (pMul b p q) := by
  obtain ⟨x0, x1⟩ := Dw.wide hp hk rX
  obtain ⟨y0, y1⟩ := Dw.wide hq hj rY
  have hV := heads_mul (Dw.head hp hk).2.2 (Dw.head hq hj).2.2
  obtain ⟨z0, z1, z2⟩ := prod_range rXY hV
  obtain ⟨fP, fe, ve, eP⟩ := mulE_wide b hp.fh hq.fh (lo895 x0) (hi895 x1) (lo895 y0) (hi895 y1) z0 z1
  set V := val p.1 * val q.1 with hVd
  have V0 := abs_nonneg V
  have m1 : |val p.1 * val q.2| ≤ 1 / 2 ^ 50 * |V| := (P (le_refl _) hq.sh).trans (le_of_eq (by rw [hVd, abs_mul]; ring))
  have m2 : |val p.2 * val q.1| ≤ 1 / 2 ^ 50 * |V| := (P hp.sh (le_refl _)).trans (le_of_eq (by rw [hVd, abs_mul]; ring))
  have m3 : |val p.2 * val q.2| ≤ 1 / 2 ^ 100 * |V| := (P hp.sh hq.sh).trans (le_of_eq (by rw [hVd, abs_mul]; ring))
  have B : (2 : ℝ) ^ 895 * 8 ≤ 2 ^ 990 := by norm_num
  have B' : (2 : ℝ) ^ 990 ≤ 2 ^ 1000 := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * |V| := by
    have h := T ((abs_sub_comm _ _).trans_le hV) (le_refl |V|)
    rw [sub_add_cancel] at h
    linarith only [h, rXY.tiny, rXY.pos]
  obtain ⟨f1, -, e1⟩ := op_mul hp.fl hq.fh (m2.trans (by linarith only [z1, B, B', V0]))
  have a1 := T e1 (le_refl |val p.2 * val q.1|)
  rw [sub_add_cancel] at a1
  obtain ⟨f2, e2⟩ := pFm_wide b hp.fh hq.fl f1 (M := (1 + 1 / 2 ^ 50) / 2 ^ 50 * |V|) (by linarith only [m1, V0]) (by linarith only [a1, m2, ti, V0])
    (by linarith only [z1, B, V0])
  have a2 := T e2 (T m1 a1)
  rw [sub_add_cancel] at a2
  have e3 := T (le_refl |val (mulE b p.1 q.1 (p.1 * q.1))|) a2
  have ev : |val (mulE b p.1 q.1 (p.1 * q.1))| ≤ 9 / 8 / 2 ^ 53 * |V| := by rw [ve, abs_sub_comm]; exact eP
  obtain ⟨f3, -, -, e4⟩ := add_rel fe f2 (e3.trans (by linarith only [ev, m1, m2, ti, z1, B, B', V0]))
  have m4 : |val p.1 * val q.2 + val p.2 * val q.1| ≤ 5 / 4 / 2 ^ 49 * |V| := (T m1 m2).trans (by linarith only [V0])
  obtain ⟨g1, g2, g3, g4⟩ := fin_mul (m := val p.1 * val q.2 + val p.2 * val q.1) (c := 31 / 32) fP f3 eP z1 m4 (by norm_num) (by
    have h := T (T e4 e2) e1
    rw [ve] at h
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · congr 1; ring
    · rw [ve] at e3 ev; linarith only [e3, ev, m1, m2, ti, V0])
  refine ⟨⟨g1, g2, ?_, ?_⟩, g3⟩
  · exact Nm.sh (p := pMul b p q) g3
  · have h := T (T g4 ((abs_neg _).trans_le m3)) (prod_err hk hp.err hq.err hj)
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · show |val (pMul b p q).1 + val (pMul b p q).2 - _| = _
      congr 1
      show _ = val (pMul b p q).1 + val (pMul b p q).2 - _ + _ + _
      rw [hVd]; ring
    · rw [show (k + j + 2) / 2 ^ 100 * |X * Y| = (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| + (2 - 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| by ring]
      linarith only [z2, V0]

/-- **The product by a double.** -/
theorem Dw.mulD (b : Bool) (hp : Dw k p X) (fz : Fin64 z) (hk : k ≤ 2 ^ 40) (rX : Rg X) (rY : Rg (val z)) (rXY : Rg (X * val z)) :
    Dw (k + 1) (pMulD b p z) (X * val z) ∧ Nm (pMulD b p z) := by
  obtain ⟨x0, x1⟩ := Dw.wide hp hk rX
  have y0 : 1 / 2 ^ 895 ≤ |val z| := le_trans (by norm_num) rY.lo
  have y1 : |val z| ≤ 2 ^ 895 := rY.hi.trans (by norm_num)
  have hV := heads_mul (y := val z) (Dw.head hp hk).2.2 (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨z0, z1, z2⟩ := prod_range rXY hV
  obtain ⟨fP, fe, ve, eP⟩ := mulE_wide b hp.fh fz (lo895 x0) (hi895 x1) y0 y1 z0 z1
  set V := val p.1 * val z with hVd
  have V0 := abs_nonneg V
  have m2 : |val p.2 * val z| ≤ 1 / 2 ^ 50 * |V| := (P hp.sh (le_refl _)).trans (le_of_eq (by rw [hVd, abs_mul]; ring))
  have B : (2 : ℝ) ^ 895 * 8 ≤ 2 ^ 990 := by norm_num
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * |V| := by
    have h := T ((abs_sub_comm _ _).trans_le hV) (le_refl |V|)
    rw [sub_add_cancel] at h
    linarith only [h, rXY.tiny, rXY.pos]
  have ev : |val (mulE b p.1 z (p.1 * z))| ≤ 9 / 8 / 2 ^ 53 * |V| := by rw [ve, abs_sub_comm]; exact eP
  obtain ⟨f2, e2⟩ := pFm_wide b hp.fl fz fe m2 (by linarith only [ev, V0]) (by linarith only [z1, B, V0])
  obtain ⟨g1, g2, g3, g4⟩ := fin_mul (m := val p.2 * val z) (c := 3 / 4) fP f2 eP z1 (m2.trans (by linarith only [V0])) (by norm_num) (by
    rw [ve] at e2
    refine le_trans (le_of_eq ?_) (e2.trans ?_)
    · congr 1; ring
    · linarith only [ti, V0])
  refine ⟨⟨g1, g2, ?_, ?_⟩, g3⟩
  · exact Nm.sh (p := pMulD b p z) g3
  · have h := T g4 (prod_err (j := 0) (y := val z) (Y := val z) hk hp.err (by rw [sub_self, abs_zero]; positivity) (by positivity))
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · show |val (pMulD b p z).1 + val (pMulD b p z).2 - _| = _
      congr 1
      show _ = val (pMulD b p z).1 + val (pMulD b p z).2 - _ + _
      rw [hVd]; ring
    · rw [show (k + 1) / 2 ^ 100 * |X * val z| = (k + 0 + 1 / 2 ^ 10) / 2 ^ 100 * |X * val z| + (1 - 1 / 2 ^ 10) / 2 ^ 100 * |X * val z| by ring]
      linarith only [z2, V0]

end Mathri.Special.BetaincReg.F64
