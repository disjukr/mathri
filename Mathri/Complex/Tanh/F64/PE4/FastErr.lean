/-
The error analysis of the fast `mathri_ctanh_pe4`, in any rounding mode: the values

  `D = sinh² x + cos² y`, `re = (sinh 2x / 2) / D`, `im = (sin 2y / 2) / D`,

with `sinh x`, `sinh 2x`, `cos y` and `sin 2y` faithful (within `2^-52`, relatively) and every
operation within `2^-52` of its exact value, up to half the least subnormal. From `|x| = 350` the
imaginary part is `sin y · cos y / sinh² x`, divided twice, or from `|x| = 700` its product with the
least subnormal.
-/
module

public import Mathri.Complex.AnyModeArith
public import Mathri.Complex.Tanh.F64.PE4.Core
import Mathri.Complex.Tanh.Lower
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Complex.Tanh.F64.PE4

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val d64 OnGrid)

set_option exponentiation.threshold 1100

/-- The least subnormal. -/
noncomputable abbrev τ : ℝ := 2 ^ (-1074 : ℤ)

private theorem τ0 : (0 : ℝ) < τ := by unfold τ; positivity

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num

private theorem hη : 2 * F64.η = τ := by
  unfold F64.η τ
  rw [show (-1075 : ℤ) = -1074 + -1 by norm_num, zpow_add₀ (by norm_num), zpow_neg_one]; ring

/-- A multiplication in any mode. -/
theorem mulB (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ (1023 : ℤ)) : Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ ud * |val a * val b| + τ := by
  have := F64.mulM_err m ha hb h
  rwa [hu, hη] at this

private theorem addB (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ (1023 : ℤ)) : Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ ud * |val a + val b| + τ := by
  have := F64.addM_err m ha hb h
  rwa [hu, hη] at this

private theorem divB (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (h : |val a / val b| ≤ 2 ^ (1023 : ℤ)) : Fin64 (ExecFloat.Binary.div a b m) ∧
      |val (ExecFloat.Binary.div a b m) - val a / val b| ≤ ud * |val a / val b| + τ := by
  have := F64.divM_err m ha hb hb0 h
  rwa [hu, hη] at this

/-! ## Halves and doubles -/

/-- `x + x` is exact. -/
theorem dbl (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 2 ^ (1022 : ℤ)) :
    Fin64 (ExecFloat.Binary.add x x m) ∧ val (ExecFloat.Binary.add x x m) = val x + val x := by
  have hb : |val x + val x| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val x) (val x)
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    linarith only [this, h]
  refine F64.addM_exact m hx hx hb ?_
  obtain ⟨M, e, he, hM, hle⟩ := F64.onGrid_val hx
  rw [he, ← two_mul, show (2 : ℝ) * ((M : ℝ) * 2 ^ e) = (M : ℝ) * 2 ^ (e + 1) by
    rw [zpow_add_one₀ (by norm_num)]; ring]
  exact F64.onGrid_of_int M (e + 1) hM (by omega)

/-- The constant `1/2`. -/
def half : Binary64 := ExecFloat.Binary.ofNatBits 0x3fe0000000000000

private theorem half_spec : Fin64 half ∧ val half = 1 / 2 := by
  have := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- Half of a faithful value, when the half is a binary64 number. -/
theorem half_rel (m : Mode) {w : Binary64} {v : ℝ} (hw : Rel w v ud) (hg : OnGrid (val w / 2))
    (hv : |v| ≤ 2 ^ (1020 : ℤ)) : Rel (ExecFloat.Binary.mul w half m) (v / 2) ud := by
  have e : val w * val half = val w / 2 := by rw [half_spec.2]; ring
  have hb : |val w * val half| ≤ 2 ^ (1023 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (val w) v
    have h2 : ud * |v| ≤ 1 * |v| :=
      mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _)
    have h3 : (2 : ℝ) ^ (1020 : ℤ) ≤ 2 ^ (1022 : ℤ) := p_le (by norm_num)
    rw [e, abs_div, abs_two, show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num),
      zpow_one]
    have h4 : (0 : ℝ) ≤ 2 ^ (1022 : ℤ) := by positivity
    have h5 := hw.2
    generalize (2 : ℝ) ^ (1020 : ℤ) = P at hv h3
    generalize (2 : ℝ) ^ (1022 : ℤ) = Q at h3 h4 ⊢
    linarith only [h1, h2, h3, h4, h5, hv]
  obtain ⟨f, r⟩ := F64.mulM_exact m hw.1 half_spec.1 hb (by rw [e]; exact hg)
  refine ⟨f, ?_⟩
  rw [r, e, show val w / 2 - v / 2 = (val w - v) / 2 by ring, abs_div, abs_div v, abs_two,
    mul_div_assoc']
  exact div_le_div_of_nonneg_right hw.2 zero_le_two

/-! ## The denominator and the quotients -/

/-- `sinh² x + cos² y`. -/
theorem den_rel (m : Mode) {A C : Binary64} {σ γ : ℝ} (hA : Rel A σ ud) (hC : Rel C γ ud)
    (hσ : |σ| ≤ 2 ^ (505 : ℤ)) (hγ1 : |γ| ≤ 1) (hγ : (2 : ℝ) ^ (-61 : ℤ) ≤ |γ|) :
    Rel (ExecFloat.Binary.add (ExecFloat.Binary.mul A A m) (ExecFloat.Binary.mul C C m) m)
      (σ ^ 2 + γ ^ 2) (82 / 10 * 2 ^ (-53 : ℤ)) := by
  have hu0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num
  have sq : ∀ {A : Binary64} {σ : ℝ}, Rel A σ ud → |σ| ≤ 2 ^ (505 : ℤ) →
      Fin64 (ExecFloat.Binary.mul A A m) ∧ |val (ExecFloat.Binary.mul A A m) - σ ^ 2| ≤
        601 / 100 * 2 ^ (-53 : ℤ) * σ ^ 2 + τ := by
    intro A σ hA hσ
    have t := mul_rel hu0 hA.2 hA.2
    rw [← pow_two σ, abs_of_nonneg (sq_nonneg σ)] at t
    have hs : σ ^ 2 ≤ 2 ^ (1010 : ℤ) := by
      rw [← sq_abs, pow_two, show (1010 : ℤ) = 505 + 505 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul hσ hσ (abs_nonneg _) (by positivity)
    have hp : |val A * val A| ≤ (1 + (ud + ud + ud * ud)) * σ ^ 2 := by
      have := abs_sub_abs_le_abs_sub (val A * val A) (σ ^ 2)
      rw [abs_of_nonneg (sq_nonneg σ)] at this
      linarith only [this, t]
    have hb : |val A * val A| ≤ 2 ^ (1023 : ℤ) := by
      refine (hp.trans (mul_le_mul (show 1 + (ud + ud + ud * ud) ≤ 2 ^ (1 : ℤ) by
        rw [ud_eq]; norm_num) hs (sq_nonneg _) (by positivity))).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
    obtain ⟨f, e⟩ := mulB m hA.1 hA.1 hb
    refine ⟨f, ?_⟩
    have h1 := abs_add_le (val (ExecFloat.Binary.mul A A m) - val A * val A)
      (val A * val A - σ ^ 2)
    rw [sub_add_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left hp hu0
    have h3 : ud * ((1 + (ud + ud + ud * ud)) * σ ^ 2) + (ud + ud + ud * ud) * σ ^ 2 ≤
        601 / 100 * 2 ^ (-53 : ℤ) * σ ^ 2 := by
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (sq_nonneg _)
    have h4 : ud * |val A * val A| + τ + (ud + ud + ud * ud) * σ ^ 2 ≤
        601 / 100 * 2 ^ (-53 : ℤ) * σ ^ 2 + τ := by
      rw [add_right_comm]
      exact add_le_add ((add_le_add h2 le_rfl).trans h3) le_rfl
    exact h1.trans ((add_le_add e t).trans h4)
  obtain ⟨fp, ep⟩ := sq hA hσ
  have hγ5 : |γ| ≤ 2 ^ (505 : ℤ) := hγ1.trans (by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num))
  obtain ⟨fq, eq⟩ := sq hC hγ5
  set p := ExecFloat.Binary.mul A A m with hp
  set q := ExecFloat.Binary.mul C C m with hq
  have hd : (2 : ℝ) ^ (-122 : ℤ) ≤ σ ^ 2 + γ ^ 2 := by
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg σ))
    rw [← sq_abs, pow_two, show (-122 : ℤ) = -61 + -61 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul hγ hγ (by positivity) (abs_nonneg _)
  have hdhi : σ ^ 2 + γ ^ 2 ≤ 2 ^ (1011 : ℤ) := by
    have h1 : σ ^ 2 ≤ 2 ^ (1010 : ℤ) := by
      rw [← sq_abs, pow_two, show (1010 : ℤ) = 505 + 505 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul hσ hσ (abs_nonneg _) (by positivity)
    have h2 : γ ^ 2 ≤ 2 ^ (1010 : ℤ) := by
      have : γ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hγ1
      exact this.trans (by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num))
    rw [show (1011 : ℤ) = 1 + 1010 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    linarith only [h1, h2]
  set d := σ ^ 2 + γ ^ 2 with hdd
  have hd0 : 0 ≤ d := by positivity
  have hτ : 4 * τ ≤ 1 / 1000 * 2 ^ (-53 : ℤ) * d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    unfold τ; norm_num
  have e1 : |val p + val q - d| ≤ 601 / 100 * 2 ^ (-53 : ℤ) * d + 2 * τ := by
    have h1 := abs_add_le (val p - σ ^ 2) (val q - γ ^ 2)
    rw [show val p - σ ^ 2 + (val q - γ ^ 2) = val p + val q - d by rw [hdd]; ring] at h1
    rw [hdd, mul_add]
    linarith only [h1, ep, eq]
  have e2 : |val p + val q| ≤ (1 + 601 / 100 * 2 ^ (-53 : ℤ)) * d + 2 * τ := by
    have := abs_sub_abs_le_abs_sub (val p + val q) d
    rw [abs_of_nonneg hd0] at this
    linarith only [this, e1]
  have hb : |val p + val q| ≤ 2 ^ (1023 : ℤ) := by
    have h1 : (1 + 601 / 100 * (2 : ℝ) ^ (-53 : ℤ)) * d ≤ 2 * 2 ^ (1011 : ℤ) :=
      mul_le_mul (by norm_num) hdhi hd0 (by norm_num)
    have h2 : 2 * τ ≤ 2 ^ (1011 : ℤ) := by unfold τ; norm_num
    have h3 : (4 : ℝ) * 2 ^ (1011 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    have h4 : (0 : ℝ) ≤ 2 ^ (1011 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (1011 : ℤ) = M at h1 h2 h3 h4
    generalize (2 : ℝ) ^ (1023 : ℤ) = N at h3 ⊢
    exact e2.trans ((add_le_add h1 h2).trans (le_trans (by linarith only [h4]) h3))
  obtain ⟨f, e⟩ := addB m fp fq hb
  refine ⟨f, ?_⟩
  rw [abs_of_nonneg hd0]
  have h1 := abs_add_le (val (ExecFloat.Binary.add p q m) - (val p + val q)) (val p + val q - d)
  rw [sub_add_sub_cancel] at h1
  have h2 := mul_le_mul_of_nonneg_left e2 hu0
  have h3 : ud * ((1 + 601 / 100 * 2 ^ (-53 : ℤ)) * d + 2 * τ) ≤
      201 / 100 * 2 ^ (-53 : ℤ) * d + 1 / 100 * τ := by
    rw [mul_add, ← mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) hd0) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) τ0.le
  have h4 := τ0
  have h5 : 0 ≤ 2 ^ (-53 : ℤ) * d := mul_nonneg (by positivity) hd0
  have h6 := (h2.trans h3)
  have h7 := h1.trans (add_le_add (e.trans (add_le_add h6 le_rfl)) e1)
  refine h7.trans ?_
  generalize (2 : ℝ) ^ (-53 : ℤ) * d = w at *
  generalize τ = t at *
  linarith only [h4, h5, hτ]

/-- A quotient whose value may be subnormal. -/
theorem quo_fast (m : Mode) {N D : Binary64} {n d : ℝ} (hN : Rel N n ud)
    (hD : Rel D d (82 / 10 * 2 ^ (-53 : ℤ))) (hd : d ≠ 0) (hq : |n / d| ≤ 2 ^ (1000 : ℤ)) :
    F64.Close64 (ExecFloat.Binary.div N D m) (n / d) 4 := by
  have hu0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num
  obtain ⟨hD0, he⟩ := div_rel hd (by norm_num) hN.2 hD.2
  have he' : |val N / val D - n / d| ≤ 103 / 10 * 2 ^ (-53 : ℤ) * |n / d| :=
    he.trans (mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _))
  have h1 : |val N / val D| ≤ (1 + 103 / 10 * 2 ^ (-53 : ℤ)) * |n / d| := by
    have := abs_sub_abs_le_abs_sub (val N / val D) (n / d)
    linarith only [this, he']
  have hb : |val N / val D| ≤ 2 ^ (1023 : ℤ) := by
    refine h1.trans ((mul_le_mul (show 1 + 103 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ (1 : ℤ) by
      norm_num) hq (abs_nonneg _) (by positivity)).trans ?_)
    rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
  obtain ⟨f, e⟩ := divB m hN.1 hD.1 hD0 hb
  refine close64_of_rel (k := 125 / 10 * 2 ^ (-53 : ℤ)) (j := 1) f (by positivity) zero_le_one ?_
    (by norm_num)
  have h2 := abs_add_le (val (ExecFloat.Binary.div N D m) - val N / val D) (val N / val D - n / d)
  rw [sub_add_sub_cancel] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hu0
  have h4 : ud * ((1 + 103 / 10 * 2 ^ (-53 : ℤ)) * |n / d|) ≤ 21 / 10 * 2 ^ (-53 : ℤ) * |n / d| := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _)
  have h5 : 0 ≤ 2 ^ (-53 : ℤ) * |n / d| := mul_nonneg (by positivity) (abs_nonneg _)
  unfold τ at e
  generalize (2 : ℝ) ^ (-53 : ℤ) = w at *
  linarith only [h2, e, h3, h4, h5, he']

/-! ## From `|x| = 350` up -/

/-- `sc / sinh x / sinh x`, for `350 ≤ |x| < 700`. -/
theorem mid_fast (m : Mode) {S A : Binary64} {n σ c : ℝ} (hS : Rel S n ud) (hA : Rel A σ ud)
    (hn : |n| ≤ 1) (h1 : (2 : ℝ) ^ (500 : ℤ) ≤ |σ|) (hc : c ^ 2 ≤ 1) :
    F64.Close64 (ExecFloat.Binary.div (ExecFloat.Binary.div S A m) A m) (n / (σ ^ 2 + c ^ 2)) 4 := by
  have hu0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num
  have hσ1 : (1 : ℝ) ≤ |σ| := le_trans (by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)) h1
  have hσ0 : σ ≠ 0 := abs_pos.1 (lt_of_lt_of_le one_pos hσ1)
  obtain ⟨hA0, e1⟩ := div_rel hσ0 (by rw [ud_eq]; norm_num) hS.2 hA.2
  have e1' : |val S / val A - n / σ| ≤ 401 / 100 * 2 ^ (-53 : ℤ) * |n / σ| :=
    e1.trans (mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _))
  have b1 : |n / σ| ≤ 1 := by
    rw [abs_div]; exact div_le_one_of_le₀ (hn.trans hσ1) (abs_nonneg _)
  have b1' : |val S / val A| ≤ (1 + 401 / 100 * 2 ^ (-53 : ℤ)) * |n / σ| := by
    have := abs_sub_abs_le_abs_sub (val S / val A) (n / σ)
    linarith only [this, e1']
  have hb1 : |val S / val A| ≤ 2 ^ (1023 : ℤ) := by
    refine b1'.trans ((mul_le_mul (show 1 + 401 / 100 * (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ (1 : ℤ) by
      norm_num) b1 (abs_nonneg _) (by positivity)).trans ?_)
    rw [mul_one]; exact p_le (by norm_num)
  obtain ⟨f1, r1⟩ := divB m hS.1 hA.1 hA0 hb1
  set q := ExecFloat.Binary.div S A m with hq
  have g1 : |val q - n / σ| ≤ 602 / 100 * 2 ^ (-53 : ℤ) * |n / σ| + τ := by
    have h3 := abs_add_le (val q - val S / val A) (val S / val A - n / σ)
    rw [sub_add_sub_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_left b1' hu0
    have h5 : ud * ((1 + 401 / 100 * 2 ^ (-53 : ℤ)) * |n / σ|) ≤
        201 / 100 * 2 ^ (-53 : ℤ) * |n / σ| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _)
    have h6 : 0 ≤ 2 ^ (-53 : ℤ) * |n / σ| := mul_nonneg (by positivity) (abs_nonneg _)
    generalize (2 : ℝ) ^ (-53 : ℤ) = w at *
    linarith only [h3, r1, h4, h5, h6, e1']
  -- the second quotient
  have hAv : (99 : ℝ) / 100 * |σ| ≤ |val A| := by
    have h3 := abs_sub_abs_le_abs_sub σ (val A)
    rw [abs_sub_comm] at h3
    have h4 := hA.2.trans (mul_le_mul_of_nonneg_right
      (show ud ≤ 1 / 100 by rw [ud_eq]; norm_num) (abs_nonneg _))
    linarith only [h3, h4]
  have hAv0 : 0 < |val A| := lt_of_lt_of_le (by linarith only [hσ1]) hAv
  have t1 : |val q / val A - n / σ / val A| ≤
      602 / 100 * 2 ^ (-53 : ℤ) * |n / σ / val A| + 1 / 100 * τ := by
    rw [← sub_div, abs_div, abs_div (n / σ), div_le_iff₀ hAv0]
    have a1 : 602 / 100 * 2 ^ (-53 : ℤ) * (|n / σ| / |val A|) * |val A| =
        602 / 100 * 2 ^ (-53 : ℤ) * |n / σ| := by field_simp
    have a2 : (1 : ℝ) ≤ 1 / 100 * |val A| := by
      have : (1000 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
      have := this.trans h1
      linarith only [this, hAv]
    have a3 := mul_le_mul_of_nonneg_left a2 τ0.le
    rw [add_mul, a1]
    refine g1.trans (add_le_add le_rfl ?_)
    linarith only [a3]
  obtain ⟨-, t2⟩ := div_rel (a := n / σ) (x := n / σ) (j := 0) hσ0 (by rw [ud_eq]; norm_num)
    (by simp) hA.2
  have t2' : |n / σ / val A - n / σ / σ| ≤ 201 / 100 * 2 ^ (-53 : ℤ) * |n / σ / σ| :=
    t2.trans (mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _))
  have hw : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := by positivity
  have t3 : |n / σ / val A| ≤ 1001 / 1000 * |n / σ / σ| := by
    have h3 := abs_sub_abs_le_abs_sub (n / σ / val A) (n / σ / σ)
    have h4 := mul_le_mul_of_nonneg_right
      (show 201 / 100 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 1000 by norm_num) (abs_nonneg (n / σ / σ))
    linarith only [h3, h4, t2']
  have e2 : |val q / val A - n / σ / σ| ≤ 804 / 100 * 2 ^ (-53 : ℤ) * |n / σ / σ| + 1 / 100 * τ := by
    have t4 := mul_le_mul_of_nonneg_left t3 (show (0 : ℝ) ≤ 602 / 100 * 2 ^ (-53 : ℤ) by positivity)
    have t5 := abs_add_le (val q / val A - n / σ / val A) (n / σ / val A - n / σ / σ)
    rw [sub_add_sub_cancel] at t5
    have t6 := mul_nonneg hw (abs_nonneg (n / σ / σ))
    generalize (2 : ℝ) ^ (-53 : ℤ) = w at *
    linarith only [t1, t2', t4, t5, t6]
  -- the value itself, against `n / σ²`
  have hd : 0 < σ ^ 2 + c ^ 2 := by
    have := mul_self_pos.2 hσ0
    nlinarith only [this, sq_nonneg c]
  set v := n / (σ ^ 2 + c ^ 2) with hv
  have ev : |n / σ / σ - v| ≤ 1 / 100 * 2 ^ (-53 : ℤ) * |v| := by
    have e : n / σ / σ - v = c ^ 2 / σ ^ 2 * v := by rw [hv]; field_simp; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h4 : (2 : ℝ) ^ (60 : ℤ) ≤ σ ^ 2 := by
      rw [← sq_abs, pow_two]
      have : (2 : ℝ) ^ (60 : ℤ) ≤ |σ| := (p_le (by norm_num)).trans h1
      exact this.trans (le_mul_of_one_le_left (abs_nonneg _) hσ1)
    exact hc.trans (le_trans (by norm_num)
      (mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) by positivity)))
  have b2 : |n / σ / σ| ≤ 101 / 100 * |v| := by
    have h3 := abs_sub_abs_le_abs_sub (n / σ / σ) v
    have h4 := mul_le_mul_of_nonneg_right
      (show 1 / 100 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 by norm_num) (abs_nonneg v)
    linarith only [h3, h4, ev]
  have b3 : |n / σ / σ| ≤ 1 := by
    rw [abs_div]; exact div_le_one_of_le₀ (b1.trans hσ1) (abs_nonneg _)
  have b5 : |val q / val A| ≤ 1001 / 1000 * |n / σ / σ| + 1 / 100 * τ := by
    have h3 := abs_sub_abs_le_abs_sub (val q / val A) (n / σ / σ)
    have h4 := mul_le_mul_of_nonneg_right
      (show 804 / 100 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 1000 by norm_num) (abs_nonneg (n / σ / σ))
    linarith only [h3, h4, e2]
  have hb2 : |val q / val A| ≤ 2 ^ (1023 : ℤ) := by
    have h3 : τ ≤ 1 := by
      unfold τ; rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
    have h4 : (3 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (2 : ℤ))
      (p_le (by norm_num))
    refine le_trans ?_ h4
    linarith only [b5, h3, b3]
  obtain ⟨f2, r2⟩ := divB m f1 hA.1 hA0 hb2
  refine close64_of_rel (k := 11 * 2 ^ (-53 : ℤ)) (j := 2) f2 (by positivity) zero_le_two ?_
    (by norm_num)
  have h3 := abs_add_le (val (ExecFloat.Binary.div q A m) - val q / val A)
    (val q / val A - n / σ / σ)
  rw [sub_add_sub_cancel] at h3
  have h4 := abs_add_le (val (ExecFloat.Binary.div q A m) - n / σ / σ) (n / σ / σ - v)
  rw [sub_add_sub_cancel] at h4
  have h5 := mul_le_mul_of_nonneg_left b5 hu0
  have h6 : ud * (1001 / 1000 * |n / σ / σ| + 1 / 100 * τ) ≤
      201 / 100 * 2 ^ (-53 : ℤ) * |n / σ / σ| + 1 / 100 * τ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (by rw [ud_eq]; norm_num) τ0.le)
  have h7 := mul_le_mul_of_nonneg_left b2
    (show (0 : ℝ) ≤ 1006 / 100 * 2 ^ (-53 : ℤ) by positivity)
  have h8 := mul_nonneg hw (abs_nonneg v)
  have h9 := τ0
  change |_| ≤ _ + 2 * τ
  generalize (2 : ℝ) ^ (-53 : ℤ) = w at *
  generalize τ = t at *
  linarith only [r2, h3, h4, h5, h6, h7, h8, h9, ev, e2]

/-- The product with the least subnormal, for `700 ≤ |x|`. -/
theorem far_fast (m : Mode) {S e : Binary64} {n v : ℝ} (hS : Rel S n ud) (hn : |n| ≤ 1)
    (he : Fin64 e ∧ val e = τ) (hv : |v| ≤ τ) :
    F64.Close64 (ExecFloat.Binary.mul S e m) v 4 := by
  have hSv : |val S| ≤ 2 := by
    have h3 := abs_sub_abs_le_abs_sub (val S) n
    have h4 := hS.2.trans (mul_le_mul_of_nonneg_right
      (show ud ≤ 1 by rw [ud_eq]; norm_num) (abs_nonneg _))
    linarith only [h3, h4, hn]
  have hz : |val S * val e| ≤ 2 * τ := by
    rw [abs_mul, he.2, abs_of_pos τ0]
    exact mul_le_mul_of_nonneg_right hSv τ0.le
  have h2τ : 2 * τ ≤ 2 ^ (1023 : ℤ) := by unfold τ; norm_num
  obtain ⟨f, r⟩ := mulB m hS.1 he.1 (hz.trans h2τ)
  refine close64_of_rel (k := 0) (j := 6) f le_rfl (by norm_num) ?_ (by norm_num)
  have h3 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul S e m)) (val S * val e)
  have h4 := abs_sub (val (ExecFloat.Binary.mul S e m)) v
  have h5 := mul_le_mul_of_nonneg_right
    (show ud ≤ 1 by rw [ud_eq]; norm_num) (abs_nonneg (val S * val e))
  rw [zero_mul, zero_add]
  change _ ≤ 6 * τ
  have h6 := τ0
  generalize τ = t at *
  linarith only [r, h3, h4, h5, h6, hz, hv]

end Mathri.Complex.Tanh.F64.PE4
