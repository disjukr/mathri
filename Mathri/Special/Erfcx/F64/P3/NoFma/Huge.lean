/-
The FMA-free `erfcx_p3` on `(-26.628…, -26]`, in every rounding mode.
-/
module

public import Mathri.Special.Erfcx.F64.P3.NoFma.Err
import Mathri.F64.Mode
import Mathri.Special.Erfcx.F64.Range
import Mathri.Special.Ndtr.F64.ExpDD
import Mathri.Special.Erfcx.F64.P3.NoFma.Neg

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

/-- `64·log 2`'s excess: `wC64` on the grid of `p`, and `wDC`. -/
private theorem c64_spec : Fin64 (f64w wC64) ∧ val (f64w wC64) = 390207173010335 * 2 ^ (-43 : ℤ) ∧
    Fin64 (f64w wDC) ∧ |val (f64w wC64) - 64 * Real.log 2 - val (f64w wDC)| ≤ 1 / 2 ^ 95 ∧
    |val (f64w wDC)| ≤ 1 / 2 ^ 47 := by
  obtain ⟨cf, cv⟩ := of_decodes (w := wC64) (q := 390207173010335 / 2 ^ 43) (by decide +kernel)
  obtain ⟨df, dv⟩ := of_decodes (w := wDC) (q := 445360310000127 / 2 ^ 96) (by decide +kernel)
  have c : val (f64w wC64) = 390207173010335 / 2 ^ 43 := by unfold f64w; rw [cv]; norm_num
  have d : val (f64w wDC) = 445360310000127 / 2 ^ 96 := by unfold f64w; rw [dv]; norm_num
  have l := Mathri.Special.Ndtr.ln2_num
  refine ⟨cf, by rw [c, show (-43 : ℤ) = -(43 : ℕ) by norm_num, zpow_neg, zpow_natCast,
    div_eq_mul_inv], df, ?_, by rw [d]; norm_num [abs_le]⟩
  rw [c, d, abs_le]
  obtain ⟨l1, l2⟩ := l
  constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]

/-- `-26.628… < x ≤ -26`: `2·e^(x²)`, with `e^(64·log 2)` outside the exponential. -/
theorem huge_spec (m : Mode) {x a : Binary64} (fa : Fin64 a) (va : val a = -val x)
    (hx : 26 ≤ val a) (hx2 : val a ≤ 7495322764862414 / 2 ^ 48) :
    Fin64 (hugeM m a) ∧ |val (hugeM m a) - erfcx (val x)| ≤ 79 / 10 / 2 ^ 53 * erfcx (val x) := by
  have hxa : val x ^ 2 = val a ^ 2 := by rw [va]; ring
  have ha0 : 0 ≤ val a := le_trans (by norm_num) hx
  obtain ⟨fp, fe, hs, he⟩ := sqDDM_spec m fa (le_trans (by norm_num) hx)
    (hx2.trans (by norm_num))
  unfold hugeM
  dsimp only
  set p := (sqDDM m a).1
  set e := (sqDDM m a).2
  have hq1 : 676 ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hx 2; norm_num at this ⊢; exact this
  have hq2 : val a ^ 2 ≤ 7092 / 10 := by
    have := pow_le_pow_left₀ ha0 hx2 2; refine this.trans (by norm_num)
  have he' : |val e| ≤ 1 / 2 ^ 42 := by
    refine he.trans ?_
    have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    have e2 := mul_le_mul_of_nonneg_left hq2 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    norm_num at e1 e2 ⊢; linarith only [e1, e2]
  have e42 : (1 : ℝ) / 2 ^ 42 ≤ 1 / 100 := by norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 (he'.trans e42)
  have hp1 : 675 ≤ val p := by linarith only [hq1, b2, hs]
  have hp2 : val p ≤ 710 := by linarith only [hq2, b1, hs]
  obtain ⟨cf, cv, df, dc, da⟩ := c64_spec
  have big : (2000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  -- `q = p - c`, exactly
  have cl : 44 ≤ val (f64w wC64) ∧ val (f64w wC64) ≤ 45 := by
    rw [cv]; constructor <;> norm_num
  have hqa : |val p - val (f64w wC64)| < 1024 := by
    rw [abs_lt]; constructor <;> linarith only [cl.1, cl.2, hp1, hp2]
  have hg : OnGrid (val p - val (f64w wC64)) := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fp) 9 (by
      rw [abs_of_pos (by linarith only [hp1])]; norm_num; linarith only [hp1])
    have e : val p - val (f64w wC64) = ((n - 390207173010335 : ℤ) : ℝ) * 2 ^ (-43 : ℤ) := by
      rw [hn, cv, show (9 : ℤ) - 52 = -43 by norm_num]; push_cast; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [e, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at hqa
    have h2 : |((n - 390207173010335 : ℤ) : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := by
      have e3 : (1024 : ℝ) = ((2 ^ 53 : ℤ) : ℝ) * 2 ^ (-43 : ℤ) := by norm_num
      rw [e3] at hqa
      exact lt_of_mul_lt_mul_right hqa (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
    rw [← Int.cast_abs] at h2
    exact Int.cast_lt.1 h2
  obtain ⟨fq, vq⟩ := subM_exact (m := m) fp cf (hqa.le.trans (le_trans (by norm_num) big)) hg
  change Fin64 (sub64M m p (f64w wC64)) at fq
  change val (sub64M m p (f64w wC64)) = _ at vq
  set q := sub64M m p (f64w wC64)
  have hq3 : 630 ≤ val q ∧ val q ≤ 677 := by
    rw [vq]; constructor
    · linarith only [cl.2, hp1]
    · have : val (f64w wC64) = val (f64w wC64) := rfl
      have c44 : 443 / 10 ≤ val (f64w wC64) := by rw [cv]; norm_num
      have hp3 : val p ≤ 7093 / 10 := by linarith only [hq2, b1, hs]
      linarith only [c44, hp3]
  obtain ⟨fE, eE, -⟩ := expE_spec tab512OK m fq (by
    rw [abs_of_nonneg (by linarith only [hq3.1])]; linarith only [hq3.2])
  set E := expE T512 m q
  set P := Real.exp (val q) with hP
  have hP0 : 0 < P := Real.exp_pos _
  have hP1 : 1 ≤ P := Real.one_le_exp (by linarith only [hq3.1])
  have hPb : P ≤ 2 ^ (1000 : ℤ) := exp_big hq3.2
  -- `g = fl(e + δ)`
  have hed : |val e + val (f64w wDC)| ≤ 1 / 2 ^ 41 * (3 / 4) := by
    refine (abs_add_le _ _).trans ((add_le_add he' da).trans (by norm_num))
  have e41 : (1 : ℝ) / 2 ^ 41 * (3 / 4) ≤ 1 := by norm_num
  obtain ⟨fg, eg⟩ := addM_err m fe df (hed.trans (e41.trans (le_trans (by norm_num) big)))
  rw [show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at eg
  change Fin64 (add64M m e (f64w wDC)) at fg
  change |val (add64M m e (f64w wDC)) - (val e + val (f64w wDC))| ≤ _ at eg
  set g := add64M m e (f64w wDC)
  have hge : |val g - (val e + val (f64w wDC))| ≤ 1 / 2 ^ 92 := by
    refine eg.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hed (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have h2 : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
    have h3 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 41 * (3 / 4)) + 1 / 2 ^ 900 ≤ 1 / 2 ^ 92 := by norm_num
    linarith only [h1, h2, h3]
  have hga : |val g| ≤ 1 / 2 ^ 41 := by
    have := abs_sub_abs_le_abs_sub (val g) (val e + val (f64w wDC))
    have h3 : (1 : ℝ) / 2 ^ 92 + 1 / 2 ^ 41 * (3 / 4) ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [this, hge, hed, h3]
  obtain ⟨ft, htr⟩ := bump m fE fg hP1 hPb eE hga
  set t := add64M m E (mul64M m E g)
  -- `e^(x²) = 2^64·Q`
  set d := val (f64w wC64) - 64 * Real.log 2 with hd
  set Q := P * Real.exp (val e + d) with hQ
  have hQ0 : 0 < Q := mul_pos hP0 (Real.exp_pos _)
  have hex : Real.exp (val x ^ 2) = 2 ^ 64 * Q := by
    have h2 : (2 : ℝ) ^ 64 = Real.exp (((64 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hQ, hP, h2, ← Real.exp_add, ← Real.exp_add, hxa, ← hs, vq, hd]
    congr 1; push_cast; ring
  have hed' : |val e + d| ≤ 1 / 2 ^ 41 := by
    have h1 := abs_sub_abs_le_abs_sub d (val (f64w wDC))
    have h2 := abs_add_le (val e) d
    have h3 : (1 : ℝ) / 2 ^ 42 + (1 / 2 ^ 47 + 1 / 2 ^ 95) ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [h1, h2, h3, he', dc, da]
  have hQP : |P * (1 + val g) - Q| ≤ P * (1 / 2 ^ 79) := by
    have h1 : |Real.exp (val e + d) - 1 - (val e + d)| ≤ 1 / 2 ^ 80 := by
      refine (Real.abs_exp_sub_one_sub_id_le (hed'.trans (by norm_num))).trans ?_
      have h4 := pow_le_pow_left₀ (abs_nonneg _) hed' 2
      rw [sq_abs] at h4
      exact h4.trans (by norm_num)
    have h2 : |val g - (val e + d)| ≤ 1 / 2 ^ 90 := by
      have h3 := abs_sub_le (val g) (val e + val (f64w wDC)) (val e + d)
      rw [show val e + val (f64w wDC) - (val e + d) = -(d - val (f64w wDC)) by ring, abs_neg] at h3
      have h4 : (1 : ℝ) / 2 ^ 92 + 1 / 2 ^ 95 ≤ 1 / 2 ^ 90 := by norm_num
      linarith only [h3, h4, hge, dc]
    rw [hQ, ← mul_sub, abs_mul, abs_of_pos hP0]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    have h3 := abs_sub_le (1 + val g) (1 + (val e + d)) (Real.exp (val e + d))
    rw [show 1 + val g - (1 + (val e + d)) = val g - (val e + d) by ring,
      abs_sub_comm (1 + (val e + d)), show Real.exp (val e + d) - (1 + (val e + d)) =
        Real.exp (val e + d) - 1 - (val e + d) by ring] at h3
    have h4 : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 80 ≤ 1 / 2 ^ 79 := by norm_num
    linarith only [h3, h1, h2, h4]
  have hPQ : P ≤ Q * (101 / 100) := by
    have h1 := Real.add_one_le_exp (val e + d)
    have h2 := (abs_le.1 (hed'.trans (show (1 : ℝ) / 2 ^ 41 ≤ 1 / 1000 by norm_num))).1
    have h3 := mul_le_mul_of_nonneg_left (show 999 / 1000 ≤ Real.exp (val e + d) by
      linarith only [h1, h2]) hP0.le
    rw [← hQ] at h3
    linarith only [h3, hP0]
  have htQ : |val t - Q| ≤ Q * (49 / 10 / 2 ^ 53) := by
    have a1 := abs_sub_le (val t) (P * (1 + val g)) Q
    have a2 := mul_le_mul_of_nonneg_right hPQ
      (show (0 : ℝ) ≤ 47 / 10 / 2 ^ 53 + 1 / 2 ^ 79 by positivity)
    have a3 := mul_le_mul_of_nonneg_left
      (show (101 : ℝ) / 100 * (47 / 10 / 2 ^ 53 + 1 / 2 ^ 79) ≤ 49 / 10 / 2 ^ 53 by norm_num) hQ0.le
    rw [mul_add] at a2
    rw [← mul_assoc, mul_add] at a3
    linarith only [a1, a2, a3, htr, hQP]
  -- `erfc x`
  set c := erfc (val a) with hc
  have hc0 : 0 < c := erfc_pos _
  have hc1 : c ≤ 1 / 2 ^ 60 := by
    refine (erfc_le_exp_neg_sq (le_trans (by norm_num) hx)).trans ?_
    have e : (1 : ℝ) / 2 ^ 60 = Real.exp (-(((60 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_lt_d9
    push_cast
    linarith only [this, hq1]
  have hV : erfcx (val x) = 2 ^ 64 * Q * (2 - c) := by
    have herfc : erfc (val x) = 2 - c := by
      rw [hc, show val x = -val a by linarith only [va]]
      unfold erfc; rw [erf_neg]; ring
    rw [← hex, ← herfc]; rfl
  -- the product, exact
  obtain ⟨wf, wv⟩ := of_decodes (w := w265) (q := 2 ^ 65) (by decide +kernel)
  change Fin64 (f64w w265) at wf
  have wv' : val (f64w w265) = 2 ^ 65 := by unfold f64w; rw [wv]; norm_num
  have hu5 : (49 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 2 ^ 50 := by norm_num
  have htb : |val t| ≤ Q * (1 + 1 / 2 ^ 50) := by
    have a1 := abs_sub_abs_le_abs_sub (val t) Q
    rw [abs_of_pos hQ0] at a1
    have a2 := mul_le_mul_of_nonneg_left hu5 hQ0.le
    linarith only [a1, a2, htQ]
  have hlo : -(7495322764862414 / 2 ^ 48) ≤ val x := by linarith only [hx2, va]
  have hunder := erfcx_under64 hlo (by linarith only [hx, va])
  have hpm : |val t * val (f64w w265)| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [wv', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 65)]
    refine le_trans ?_ hunder
    rw [hV]
    have a1 := mul_le_mul_of_nonneg_right htb (show (0 : ℝ) ≤ 2 ^ 65 by positivity)
    refine a1.trans ?_
    have h1 : (1 + 1 / 2 ^ 50 : ℝ) * 2 ≤ (2 - 1 / 2 ^ 60) * (1 + 1 / 2 ^ 47) := by norm_num
    have h2 : (2 - 1 / 2 ^ 60 : ℝ) * (1 + 1 / 2 ^ 47) ≤ (2 - c) * (1 + 1 / 2 ^ 47) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc1]) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2)
      (show (0 : ℝ) ≤ 2 ^ 64 * Q by positivity)
    have e1 : Q * (1 + 1 / 2 ^ 50) * 2 ^ 65 = 2 ^ 64 * Q * ((1 + 1 / 2 ^ 50) * 2) := by
      rw [show (2 : ℝ) ^ 65 = 2 ^ 64 * 2 by rw [pow_succ]]; ring
    have e2 : 2 ^ 64 * Q * (2 - c) + 1 / 2 ^ 47 * (2 ^ 64 * Q * (2 - c)) =
        2 ^ 64 * Q * ((2 - c) * (1 + 1 / 2 ^ 47)) := by ring
    rw [e1, e2]; exact h3
  have hmul : Fin64 (mul64M m t (f64w w265)) ∧
      val (mul64M m t (f64w w265)) = val t * 2 ^ 65 := by
    have h : Fin64 (ExecFloat.Binary.mul t (f64w w265) m) ∧
        val (ExecFloat.Binary.mul t (f64w w265) m) =
          Model.roundAt fmt (val t * val (f64w w265)) m := by
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_mul]
      exact Model.mul_finite_roundAt fmt_ieee ft wf hpm
    have hg2 : OnGrid (val t * val (f64w w265)) := by
      obtain ⟨n, k, hv, hn, hk⟩ := onGrid_val ft
      rw [wv', hv, show (n : ℝ) * 2 ^ k * 2 ^ 65 = n * 2 ^ (k + 65) by
        rw [zpow_add₀ (by norm_num), mul_assoc]; norm_num]
      exact onGrid_of_int n _ hn (by omega)
    refine ⟨h.1, ?_⟩
    change val (ExecFloat.Binary.mul t (f64w w265) m) = _
    rw [h.2, Formats.BinaryInterchange.Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg2) m,
      wv']
  refine ⟨hmul.1, ?_⟩
  rw [hmul.2, hV, show val t * 2 ^ 65 - 2 ^ 64 * Q * (2 - c) =
    2 ^ 64 * (2 * (val t - Q) + Q * c) by rw [show (2 : ℝ) ^ 65 = 2 ^ 64 * 2 by rw [pow_succ]]; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64),
    show 79 / 10 / 2 ^ 53 * (2 ^ 64 * Q * (2 - c)) =
      2 ^ 64 * (79 / 10 / 2 ^ 53 * (Q * (2 - c))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hQc : Q * c ≤ Q * (1 / 2 ^ 60) := mul_le_mul_of_nonneg_left hc1 hQ0.le
  have hQc0 : 0 ≤ Q * c := mul_nonneg hQ0.le hc0.le
  obtain ⟨d1, d2⟩ := abs_le.1 htQ
  rw [show Q * (2 - c) = 2 * Q - Q * c by ring, abs_le]
  norm_num at d1 d2 hQc ⊢
  constructor <;> linarith only [d1, d2, hQc, hQc0, hQ0]

end Mathri.Special.Erfcx.F64.P3.NoFma
