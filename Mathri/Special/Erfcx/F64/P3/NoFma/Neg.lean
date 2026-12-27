/-
The FMA-free `erfcx_p3` on `x ≤ -7/16`.
-/
module

public import Mathri.Special.Erfcx.F64.P3.NoFma.Err
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.NoFma

open Mathri.IR Mathri.F64 Mathri.Special.Erfcx FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Ndtr (sqDDM sqDDIR sqDDM_spec)
open Mathri.Exp (expE expEIR expEIR_evalM expE_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Erf (e64KerIR e64KerIR_evalM e64KerM)
open Mathri.Erfc (c64CellM c64CellIR c64CellIR_evalM c64Cell_spec xB c64Tiny c64Small PairC
  c64Tiny_spec c64Small_spec wC1H)

set_option exponentiation.threshold 2000

/-- `x ≤ -7/16`: `x² = p + e`, and `E ≈ e^p`. -/
private theorem sq_exp (m : Mode) {a : Binary64} (fa : Fin64 a) (h1 : 7 / 16 ≤ val a)
    (h2 : val a ≤ 26) :
    Fin64 (sqDDM m a).2 ∧ Fin64 (expE T512 m (sqDDM m a).1) ∧
      |val (sqDDM m a).2| ≤ 1 / 2 ^ 42 ∧
      val (sqDDM m a).1 + val (sqDDM m a).2 = val a ^ 2 ∧
      |val (expE T512 m (sqDDM m a).1) - Real.exp (val (sqDDM m a).1)| ≤
        5 / 2 ^ 54 * Real.exp (val (sqDDM m a).1) ∧ 0 ≤ val (sqDDM m a).1 ∧
      val (sqDDM m a).1 ≤ 677 := by
  have ha0 : 0 ≤ val a := le_trans (by norm_num) h1
  obtain ⟨fp, fe, hs, he⟩ := sqDDM_spec m fa (le_trans (by norm_num) h1) (h2.trans (by norm_num))
  have hq : val a ^ 2 ≤ 676 := by
    have := pow_le_pow_left₀ ha0 h2 2; norm_num at this ⊢; linarith only [this]
  have he' : |val (sqDDM m a).2| ≤ 1 / 2 ^ 42 := by
    refine he.trans ?_
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    norm_num at hq e ⊢; linarith only [hq, e]
  have e1 : (1 : ℝ) / 2 ^ 42 ≤ 1 := by norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 (he'.trans e1)
  have hp : |val (sqDDM m a).1| < 690 := by
    have := sq_nonneg (val a)
    exact abs_lt.2 ⟨by linarith only [this, b2, hs], by linarith only [hq, b1, hs]⟩
  obtain ⟨fE, eE, -⟩ := expE_spec tab512OK m fp hp
  have hl : 49 / 256 ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2; norm_num at this ⊢; linarith only [this]
  have e2 : (1 : ℝ) / 2 ^ 42 ≤ 1 / 100 := by norm_num
  obtain ⟨-, b3⟩ := abs_le.1 (he'.trans e2)
  exact ⟨fe, fE, he', hs, eE, by linarith only [hl, b3, hs], by linarith only [hq, b1, hs]⟩

/-- `-95/16 < x ≤ -7/16`. -/
theorem mid_spec (m : Mode) {x a : Binary64} (fx : Fin64 x) (fa : Fin64 a)
    (va : val a = -val x) (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Erf.wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Erf.wBig64) (hx : 7 / 16 ≤ val a)
    (hx2 : val a ≤ 26) :
    Fin64 (midM m x a) ∧ |val (midM m x a) - erfcx (val x)| ≤
      79 / 10 / 2 ^ 53 * erfcx (val x) := by
  have hx' : val x < 7 / 16 := by linarith only [va, hx]
  have hZ := erfc_range hx'
  obtain ⟨f1, f2, pe, pl, -, -⟩ := c64Small_spec m fx h1 h2 hx'
  obtain ⟨fe, fE, he, hs, eE, hp0, hp⟩ := sq_exp m fa hx hx2
  have hxa : val x ^ 2 = val a ^ 2 := by rw [va]; ring
  unfold midM
  dsimp only
  set H := (c64Small m Mathri.Erf.F64.Data.words x).1 with hH
  set L := (c64Small m Mathri.Erf.F64.Data.words x).2 with hL
  set p := (sqDDM m a).1
  set e := (sqDDM m a).2
  set Z := erfc (val x)
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZ.1
  rw [abs_of_pos hZ0] at pe
  have hB : (Mathri.Erf.e64B : ℝ) ≤ 1 / 2 ^ 54 := by unfold Mathri.Erf.e64B; push_cast; norm_num
  have hHL : |val H + val L - Z| ≤ 1 / 2 ^ 54 * Z :=
    pe.trans (mul_le_mul_of_nonneg_right hB hZ0.le)
  have hS : |val H + val L| ≤ 21 / 10 := by
    have := abs_sub_abs_le_abs_sub (val H + val L) Z
    rw [abs_of_pos hZ0] at this
    have e1 : (1 : ℝ) / 2 ^ 54 ≤ 1 / 100 := by norm_num
    have := mul_le_mul_of_nonneg_right e1 hZ0.le
    linarith only [‹|val H + val L| - Z ≤ |val H + val L - Z|›, this, hHL, hZ.2]
  have hLa : |val L| ≤ Z * (34 / 100) := by
    have a1 := abs_add_le (val H + val L) (-val L)
    rw [add_neg_cancel_right, abs_neg] at a1
    have a2 := abs_sub_abs_le_abs_sub (val H + val L) Z
    rw [abs_of_pos hZ0] at a2
    have a3 := abs_sub_abs_le_abs_sub Z (val H + val L)
    rw [abs_of_pos hZ0, abs_sub_comm] at a3
    have a4 := abs_add_le (val H) (val L)
    have e1 : (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 := by norm_num
    have a5 := mul_le_mul_of_nonneg_right e1 hZ0.le
    linarith only [pl, a1, a2, a3, a4, a5, hHL, hZ0]
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  -- `s = fl(H + L)`
  obtain ⟨fs, es⟩ := addM_err m f1 f2 (hS.trans (le_trans (by norm_num) big))
  rw [hu] at es
  change Fin64 (add64M m H L) at fs
  change |val (add64M m H L) - (val H + val L)| ≤ _ at es
  set s := add64M m H L
  have hsa : |val s| ≤ 22 / 10 := by
    have := abs_sub_abs_le_abs_sub (val s) (val H + val L)
    have e1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 50 := by norm_num
    norm_num at es hS e1 hη this ⊢
    linarith only [this, es, hS, e1, hη]
  have hse : |val s * val e| ≤ 1 / 2 ^ 40 := by
    rw [abs_mul]
    refine (mul_le_mul hsa he (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨ft, et⟩ := mulM_err m fs fe (hse.trans (le_trans (by norm_num) big))
  rw [hu] at et
  change Fin64 (mul64M m s e) at ft
  change |val (mul64M m s e) - val s * val e| ≤ _ at et
  set t := mul64M m s e
  -- `t ≈ Z·e`
  have htZ : |val t - Z * val e| ≤ 1 / 2 ^ 80 := by
    have a1 := abs_sub_le (val t) (val s * val e) (Z * val e)
    have a2 : |val s * val e - Z * val e| ≤ 1 / 2 ^ 90 := by
      rw [← sub_mul, abs_mul]
      have a3 := abs_sub_le (val s) (val H + val L) Z
      have a4 : |val s - Z| ≤ 1 / 2 ^ 48 := by
        have e1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := by norm_num
        have a5 := mul_le_mul_of_nonneg_left hZ.2 (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
        norm_num at es hS e1 hη a3 a5 hHL ⊢
        linarith only [a3, a5, hHL, es, hS, e1, hη]
      exact (mul_le_mul a4 he (abs_nonneg _) (by positivity)).trans (by norm_num)
    have a6 : |val t - val s * val e| ≤ 1 / 2 ^ 90 := by
      refine et.trans ?_
      have e1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := by norm_num
      norm_num at hse e1 hη ⊢
      linarith only [hse, e1, hη]
    have e2 : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 ≤ 1 / 2 ^ 80 := by norm_num
    linarith only [a1, a2, a6, e2]
  have hze : |Z * val e| ≤ 1 / 2 ^ 40 := by
    rw [abs_mul, abs_of_pos hZ0]
    exact (mul_le_mul hZ.2 he (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hta : |val t| ≤ 1 / 2 ^ 39 := by
    have := abs_sub_abs_le_abs_sub (val t) (Z * val e)
    have e1 : (1 : ℝ) / 2 ^ 80 + 1 / 2 ^ 40 ≤ 1 / 2 ^ 39 := by norm_num
    linarith only [this, htZ, hze, e1]
  -- `q = fl(L + t)`
  have hLt : |val L + val t| ≤ Z * (35 / 100) := by
    have := abs_add_le (val L) (val t)
    have e1 : (1 : ℝ) / 2 ^ 39 ≤ 1 / 2 * (1 / 100) := by norm_num
    linarith only [this, hLa, hta, e1, hZ.1]
  obtain ⟨fq, eq'⟩ := addM_err m f2 ft (hLt.trans (le_trans (by linarith only [hZ.2]) big))
  rw [hu] at eq'
  change Fin64 (add64M m L t) at fq
  change |val (add64M m L t) - (val L + val t)| ≤ _ at eq'
  set q := add64M m L t
  -- `z = fl(H + q)` against `Z·(1 + e)`
  have hq : |val H + val q - Z * (1 + val e)| ≤ 122 / 100 / 2 ^ 53 * Z := by
    rw [show val H + val q - Z * (1 + val e) = (val H + val L - Z) + (val q - (val L + val t)) +
      (val t - Z * val e) by ring]
    have a1 := abs_add_le ((val H + val L - Z) + (val q - (val L + val t))) (val t - Z * val e)
    have a2 := abs_add_le (val H + val L - Z) (val q - (val L + val t))
    have e1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := by norm_num
    have hZl := hZ.1
    norm_num at a1 a2 hHL eq' hLt htZ e1 hη hZl ⊢
    linarith only [a1, a2, hHL, eq', hLt, htZ, e1, hη, hZl]
  have hZe : |val e| ≤ 1 / 100 := he.trans (by norm_num)
  obtain ⟨c1, c2⟩ := abs_le.1 hZe
  have hZ1 : Z * (99 / 100) ≤ Z * (1 + val e) :=
    mul_le_mul_of_nonneg_left (by linarith only [c1]) hZ0.le
  have hZ3 : Z * (1 + val e) ≤ Z * (101 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith only [c2]) hZ0.le
  have hHq : |val H + val q| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val H + val q) (Z * (1 + val e))
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hZ1)] at this
    have e1 : (122 : ℝ) / 100 / 2 ^ 53 ≤ 1 / 100 := by norm_num
    have := mul_le_mul_of_nonneg_right e1 hZ0.le
    linarith only [‹|val H + val q| - Z * (1 + val e) ≤ _›, this, hq, hZ3, hZ.2]
  obtain ⟨fz, ez⟩ := addM_err m f1 fq (hHq.trans (le_trans (by norm_num) big))
  rw [hu] at ez
  change Fin64 (add64M m H q) at fz
  change |val (add64M m H q) - (val H + val q)| ≤ _ at ez
  set z := add64M m H q
  have hzr : |val z - Z * (1 + val e)| ≤ 325 / 100 / 2 ^ 53 * (Z * (1 + val e)) := by
    have a1 := abs_sub_le (val z) (val H + val q) (Z * (1 + val e))
    have a2 := abs_sub_abs_le_abs_sub (val H + val q) (Z * (1 + val e))
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hZ1)] at a2
    have e1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := by norm_num
    have hZl := hZ.1
    norm_num at a1 a2 ez hq e1 hη hZl hZ1 ⊢
    linarith only [a1, a2, ez, hq, e1, hη, hZl, hZ1]
  -- `Z·e^e`
  have hexp : |Real.exp (val e) - 1 - val e| ≤ 1 / 2 ^ 80 := by
    refine (Real.abs_exp_sub_one_sub_id_le (hZe.trans (by norm_num))).trans ?_
    have h4 := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at h4
    exact h4.trans (by norm_num)
  have hzr2 : |val z - Z * Real.exp (val e)| ≤ 33 / 10 / 2 ^ 53 * (Z * Real.exp (val e)) := by
    have d : |Z * (1 + val e) - Z * Real.exp (val e)| ≤ Z * (1 / 2 ^ 80) := by
      rw [← mul_sub, abs_mul, abs_of_pos hZ0, abs_sub_comm,
        show Real.exp (val e) - (1 + val e) = Real.exp (val e) - 1 - val e by ring]
      exact mul_le_mul_of_nonneg_left hexp hZ0.le
    have a1 := abs_sub_le (val z) (Z * (1 + val e)) (Z * Real.exp (val e))
    obtain ⟨d1, d2⟩ := abs_le.1 d
    have e1 : Z * (1 / 2 ^ 80) ≤ Z * (1 / 2 ^ 70) :=
      mul_le_mul_of_nonneg_left (by norm_num) hZ0.le
    norm_num at a1 hzr d d1 d2 hZ1 e1 ⊢
    linarith only [a1, hzr, d, d1, d2, hZ1, e1, hZ0]
  have hZe1 : 1 / 2 * (99 / 100) ≤ Z * Real.exp (val e) := by
    have := Real.add_one_le_exp (val e)
    exact mul_le_mul hZ.1 (by linarith only [this, c1]) (by norm_num) hZ0.le
  -- the product
  have hVs : erfcx (val x) = Real.exp (val p) * (Z * Real.exp (val e)) := by
    rw [show erfcx (val x) = Real.exp (val x ^ 2) * Z from rfl, hxa, ← hs, Real.exp_add]; ring
  rw [hVs]
  have hZe3 : Z * Real.exp (val e) ≤ 3 := by
    have h1 := Real.abs_exp_sub_one_le (hZe.trans (by norm_num))
    have h2 : Real.exp (val e) ≤ 3 / 2 := by
      linarith only [(abs_le.1 h1).2, hZe]
    exact (mul_le_mul hZ.2 h2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  exact prod m fE fz (Real.one_le_exp hp0) (exp_big hp) (le_trans (by norm_num) hZe1) hZe3
    (by norm_num) (by norm_num) (by norm_num) eE hzr2 (by norm_num)

/-- `t = fl(E + fl(E·g))` against `P·(1 + g)`, for `E` next to `P` and a tiny `g`. -/
theorem bump (m : Mode) {E e : Binary64} (fE : Fin64 E) (fe : Fin64 e) {P : ℝ} (hP1 : 1 ≤ P)
    (hPb : P ≤ 2 ^ (1000 : ℤ)) (eE : |val E - P| ≤ 5 / 2 ^ 54 * P) (he : |val e| ≤ 1 / 2 ^ 41) :
    Fin64 (add64M m E (mul64M m E e)) ∧
      |val (add64M m E (mul64M m E e)) - P * (1 + val e)| ≤ P * (47 / 10 / 2 ^ 53) := by
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hEP : |val E| ≤ P * (101 / 100) := by
    have a1 := abs_sub_abs_le_abs_sub (val E) P
    rw [abs_of_pos hP0] at a1
    have e1 : (5 : ℝ) / 2 ^ 54 ≤ 1 / 100 := by norm_num
    have := mul_le_mul_of_nonneg_right e1 hP0.le
    linarith only [a1, this, eE]
  have h1000 : (2 : ℝ) ^ (1000 : ℤ) * 8 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hEe : |val E * val e| ≤ P * (1 / 2 ^ 40) := by
    rw [abs_mul]
    refine (mul_le_mul hEP he (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
  obtain ⟨fw, ew⟩ := mulM_err m fE fe (by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 40 ≤ 1 by norm_num) hP0.le
    linarith only [hEe, this, hPb, h1000, hP0])
  rw [hu] at ew
  change Fin64 (mul64M m E e) at fw
  change |val (mul64M m E e) - val E * val e| ≤ _ at ew
  set w := mul64M m E e
  have hηP : 2 * η ≤ P * (1 / 2 ^ 900) := by
    refine hη.trans ?_
    have := mul_le_mul_of_nonneg_right hP1 (show (0 : ℝ) ≤ 1 / 2 ^ 900 by positivity)
    rwa [one_mul] at this
  have hw : |val w - P * val e| ≤ P * (1 / 2 ^ 90) := by
    have a1 := abs_sub_le (val w) (val E * val e) (P * val e)
    have a2 : |val E * val e - P * val e| ≤ P * (1 / 2 ^ 92) := by
      rw [← sub_mul, abs_mul]
      refine (mul_le_mul eE he (abs_nonneg _) (by positivity)).trans ?_
      rw [show (5 : ℝ) / 2 ^ 54 * P * (1 / 2 ^ 41) = P * (5 / 2 ^ 54 * (1 / 2 ^ 41)) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
    have a3 : |val w - val E * val e| ≤ P * (1 / 2 ^ 91) := by
      refine ew.trans ?_
      have b1 := mul_le_mul_of_nonneg_left hEe (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have b2 : 1 / 2 ^ 52 * (P * (1 / 2 ^ 40)) + P * (1 / 2 ^ 900) ≤ P * (1 / 2 ^ 91) := by
        rw [show 1 / 2 ^ 52 * (P * (1 / 2 ^ 40)) + P * (1 / 2 ^ 900) =
          P * (1 / 2 ^ 52 * (1 / 2 ^ 40) + 1 / 2 ^ 900) by ring]
        exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
      linarith only [b1, b2, hηP]
    have a4 : P * (1 / 2 ^ 92) + P * (1 / 2 ^ 91) ≤ P * (1 / 2 ^ 90) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
    linarith only [a1, a2, a3, a4]
  -- `t = fl(E + w)` against `P·e^e`
  have hEw : |val E + val w - P * (1 + val e)| ≤ P * (26 / 10 / 2 ^ 53) := by
    rw [show val E + val w - P * (1 + val e) = (val E - P) + (val w - P * val e) by ring]
    have a1 := abs_add_le (val E - P) (val w - P * val e)
    have a2 : 5 / 2 ^ 54 * P + P * (1 / 2 ^ 90) ≤ P * (26 / 10 / 2 ^ 53) := by
      rw [show 5 / 2 ^ 54 * P + P * (1 / 2 ^ 90) = P * (5 / 2 ^ 54 + 1 / 2 ^ 90) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
    linarith only [a1, a2, eE, hw]
  have hee : |val e| ≤ 1 / 100 := he.trans (by norm_num)
  obtain ⟨c1, c2⟩ := abs_le.1 hee
  have hPl : P * (99 / 100) ≤ P * (1 + val e) :=
    mul_le_mul_of_nonneg_left (by linarith only [c1]) hP0.le
  have hPh : P * (1 + val e) ≤ P * (101 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith only [c2]) hP0.le
  have hEwa : |val E + val w| ≤ P * (103 / 100) := by
    have a1 := abs_sub_abs_le_abs_sub (val E + val w) (P * (1 + val e))
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hPl)] at a1
    have a2 := mul_le_mul_of_nonneg_left (show (26 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 100 by norm_num) hP0.le
    linarith only [a1, a2, hEw, hPh, hP0]
  obtain ⟨ft, et⟩ := addM_err m fE fw (by linarith only [hEwa, hPb, h1000, hP0])
  rw [hu] at et
  change Fin64 (add64M m E w) at ft
  change |val (add64M m E w) - (val E + val w)| ≤ _ at et
  set t := add64M m E w
  have htr : |val t - P * (1 + val e)| ≤ P * (47 / 10 / 2 ^ 53) := by
    have a1 := abs_sub_le (val t) (val E + val w) (P * (1 + val e))
    have b1 := mul_le_mul_of_nonneg_left hEwa (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have b2 : 1 / 2 ^ 52 * (P * (103 / 100)) + P * (1 / 2 ^ 900) + P * (26 / 10 / 2 ^ 53) ≤
        P * (47 / 10 / 2 ^ 53) := by
      rw [show 1 / 2 ^ 52 * (P * (103 / 100)) + P * (1 / 2 ^ 900) + P * (26 / 10 / 2 ^ 53) =
        P * (1 / 2 ^ 52 * (103 / 100) + 1 / 2 ^ 900 + 26 / 10 / 2 ^ 53) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hP0.le
    linarith only [a1, b1, b2, et, hηP, hEw]
  exact ⟨ft, htr⟩

/-- `x ≤ -95/16`: `erfc x` is `2` up to `e^(-35)`. -/
theorem big_spec (m : Mode) {x a : Binary64} (fa : Fin64 a) (va : val a = -val x)
    (hx : 95 / 16 ≤ val a) (hx2 : val a ≤ 26) :
    Fin64 (bigM m a) ∧ |val (bigM m a) - erfcx (val x)| ≤ 79 / 10 / 2 ^ 53 * erfcx (val x) := by
  obtain ⟨fe, fE, he, hs, eE, hp0, hp⟩ := sq_exp m fa (le_trans (by norm_num) hx) hx2
  have hxa : val x ^ 2 = val a ^ 2 := by rw [va]; ring
  unfold bigM
  dsimp only
  set p := (sqDDM m a).1
  set e := (sqDDM m a).2
  set E := expE T512 m p
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  set P := Real.exp (val p) with hP
  have hP1 : 1 ≤ P := Real.one_le_exp hp0
  have hP0 : 0 < P := Real.exp_pos _
  have hPb : P ≤ 2 ^ (1000 : ℤ) := exp_big hp
  have h1000 : (2 : ℝ) ^ (1000 : ℤ) * 8 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨ft, htr⟩ := bump m fE fe hP1 hPb eE (he.trans (by norm_num))
  set t := add64M m E (mul64M m E e)
  have hee : |val e| ≤ 1 / 100 := he.trans (by norm_num)
  obtain ⟨c1, c2⟩ := abs_le.1 hee
  have hPl : P * (99 / 100) ≤ P * (1 + val e) :=
    mul_le_mul_of_nonneg_left (by linarith only [c1]) hP0.le
  have hPh : P * (1 + val e) ≤ P * (101 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith only [c2]) hP0.le
  -- doubling is exact
  have hta : |val t| ≤ P * (102 / 100) := by
    have a1 := abs_sub_abs_le_abs_sub (val t) (P * (1 + val e))
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hPl)] at a1
    have a2 := mul_le_mul_of_nonneg_left (show (47 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 100 by norm_num) hP0.le
    linarith only [a1, a2, htr, hPh]
  obtain ⟨fy, vy⟩ := addM_spec m ft ft (by
    have := abs_add_le (val t) (val t)
    linarith only [this, hta, hPb, h1000, hP0])
  change Fin64 (add64M m t t) at fy
  change val (add64M m t t) = _ at vy
  have hg : OnGrid (val t + val t) := by
    obtain ⟨n, k, hv, hn, hk⟩ := onGrid_val ft
    rw [hv, show (n : ℝ) * 2 ^ k + n * 2 ^ k = n * 2 ^ (k + 1) by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring]
    exact onGrid_of_int n _ hn (by omega)
  rw [Formats.BinaryInterchange.Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg) m] at vy
  refine ⟨fy, ?_⟩
  -- `erfc x`
  have hq : 3525 / 100 ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hx 2; norm_num at this ⊢; linarith only [this]
  set c := erfc (val a) with hc
  have hc0 : 0 < c := erfc_pos _
  have hc1 : c ≤ 58 / 100 / 2 ^ 50 := by
    refine (erfc_le_exp_neg_sq (le_trans (by norm_num) hx)).trans ?_
    have e : (1 : ℝ) / 2 ^ 50 = Real.exp (-(((50 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    have h1 : Real.exp (-val a ^ 2) ≤ 1 / 2 ^ 50 * Real.exp (-(59 / 100)) := by
      rw [e, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_two_lt_d9
      push_cast
      linarith only [this, hq]
    have h2 : Real.exp (-(59 / 100)) ≤ 58 / 100 := by
      have h3 := Real.quadratic_le_exp_of_nonneg (x := 59 / 100) (by norm_num)
      rw [Real.exp_neg]
      refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ h3)
      norm_num
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring)))
  have herfc : erfc (val x) = 2 - c := by
    rw [hc, show val x = -val a by linarith only [va]]
    unfold erfc; rw [erf_neg]; ring
  have hex : Real.exp (val e) * P = Real.exp (val x ^ 2) := by
    rw [hP, ← Real.exp_add, hxa, ← hs, add_comm]
  set Q := Real.exp (val x ^ 2) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  have hQP : |P * (1 + val e) - Q| ≤ Q * (1 / 2 ^ 70) := by
    have h1 : |Real.exp (val e) - 1 - val e| ≤ 1 / 2 ^ 80 := by
      refine (Real.abs_exp_sub_one_sub_id_le (hee.trans (by norm_num))).trans ?_
      have h4 := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs] at h4
      exact h4.trans (by norm_num)
    have h2 : 99 / 100 ≤ Real.exp (val e) := by
      have := Real.add_one_le_exp (val e); linarith only [this, c1]
    have h3 : P * (99 / 100) ≤ Q := by
      rw [← hex, mul_comm (Real.exp (val e))]; exact mul_le_mul_of_nonneg_left h2 hP0.le
    rw [← hex, mul_comm (Real.exp (val e)), ← mul_sub, abs_mul, abs_of_pos hP0, abs_sub_comm,
      show Real.exp (val e) - (1 + val e) = Real.exp (val e) - 1 - val e by ring]
    refine (mul_le_mul_of_nonneg_left h1 hP0.le).trans ?_
    have h5 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 80 ≤ 99 / 100 * (1 / 2 ^ 70) by
      norm_num) hP0.le
    have h6 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 / 2 ^ 70 by positivity)
    rw [← mul_assoc] at h5
    exact h5.trans (h6.trans (le_of_eq (by rw [← hex, mul_comm (Real.exp (val e))])))
  have hPQ : P ≤ Q * (102 / 100) := by
    obtain ⟨d1, -⟩ := abs_le.1 hQP
    obtain ⟨-, d2⟩ := abs_le.1 hQP
    have e1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 70 ≤ 1 / 1000 by norm_num) hQ0.le
    linarith only [d2, e1, hPl, hQ0]
  have htQ : |val t - Q| ≤ Q * (49 / 10 / 2 ^ 53) := by
    have a1 := abs_sub_le (val t) (P * (1 + val e)) Q
    have a2 := mul_le_mul_of_nonneg_right hPQ (show (0 : ℝ) ≤ 47 / 10 / 2 ^ 53 by positivity)
    have a3 : Q * (102 / 100) * (47 / 10 / 2 ^ 53) + Q * (1 / 2 ^ 70) ≤ Q * (49 / 10 / 2 ^ 53) := by
      rw [show Q * (102 / 100) * (47 / 10 / 2 ^ 53) + Q * (1 / 2 ^ 70) =
        Q * (102 / 100 * (47 / 10 / 2 ^ 53) + 1 / 2 ^ 70) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hQ0.le
    linarith only [a1, a2, a3, htr, hQP]
  have hV : erfcx (val x) = Q * (2 - c) := by rw [← herfc]; rfl
  rw [hV, vy]
  have hQc : Q * c ≤ Q * (58 / 100 / 2 ^ 50) := mul_le_mul_of_nonneg_left hc1 hQ0.le
  have hQc0 : 0 ≤ Q * c := mul_nonneg hQ0.le hc0.le
  obtain ⟨d1, d2⟩ := abs_le.1 htQ
  rw [show Q * (2 - c) = 2 * Q - Q * c by ring, abs_le]
  norm_num at d1 d2 hQc ⊢
  constructor <;> linarith only [d1, d2, hQc, hQc0, hQ0]


end Mathri.Special.Erfcx.F64.P3.NoFma
