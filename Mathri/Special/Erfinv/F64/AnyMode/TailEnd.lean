/-
The end of the tail, for `Mathri.Special.Erfinv.F64.AnyMode.tailSubM_spec`.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Kern
public import Mathri.Special.Erfinv.F64.AnyMode.Rows
public import Mathri.Log.F64.AnyMode.NoFma.Inst
import Mathri.Log.F64.AnyMode.NoFma.Fns
import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.CR.FastTable
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.Log2.F64.Red
import Mathri.Special.Erfinv.F64.Cert

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange Mathri.Log
open Mathri.Log.F64.AnyMode.NoFma.Inst (P N hP hcE)

set_option exponentiation.threshold 2000


private theorem hu2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

private theorem hη : 2 * η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num,
    show η = 2 ^ (-1075 : ℤ) from rfl, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big1023 : (100000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num

/-! ## The models -/

/-- `σ`'s head from the kernel's `h + l ~ log u`. -/
noncomputable def shM (m : Mode) (h l : Binary64) : Binary64 := -(add64M m h l)

/-- What the head lacks. -/
noncomputable def slM (m : Mode) (h l : Binary64) : Binary64 :=
  -(sub64M m l (sub64M m (add64M m h l) h))

/-- `erfc⁻¹ u` from `h + l ~ log u`. -/
noncomputable def endM (m : Mode) (T : List (BitVec 64)) (h l : Binary64) : Binary64 :=
  tailRm m T (rowI (shM m h l)) (shM m h l) (slM m h l)

/-- The tail on a positive normal `u`. -/
noncomputable def tailDM (m : Mode) (T : List (BitVec 64)) (u : Binary64) : Binary64 :=
  endM m T (lnaH m true P N u) (lnaL m true P N u)

/-- `52·log 2`, its high part. -/
noncomputable def c52M (m : Mode) : Binary64 := mul64M m (d64 lnaW52) (d64 P.wCH)

/-- The tail on a subnormal `u`. -/
noncomputable def tailSubM (m : Mode) (T : List (BitVec 64)) (u : Binary64) : Binary64 :=
  let xp := mul64M m u (d64 Mathri.Log2.w2p52)
  let h := lnaH m true P N xp
  let H := sub64M m h (c52M m)
  endM m T H (add64M m (sub64M m (sub64M m h H) (c52M m))
    (sub64M m (lnaL m true P N xp) (mul64M m (d64 lnaW52) (d64 P.wCL))))

/-! ## From `h + l` -/

/-- The row of `σ`'s head is one of the table's. -/
def Row (m : Mode) (h l : Binary64) : Prop := 3 ≤ rowI (shM m h l) ∧ rowI (shM m h l) < 88

/-- **The end**: `h + l` within `2^-54` of `log u` gives `erfc⁻¹ u` within `3.5·2^-53`. -/
theorem endM_spec (m : Mode) {h l : Binary64} {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2)
    (hvm : 1 / 2 ^ 1074 ≤ v) (fh : Fin64 h) (fl : Fin64 l) (hlh : |val l| ≤ |val h| / 4)
    (hh : 1 / 2 ^ 62 ≤ |val h|)
    (herr : |val h + val l - Real.log v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 61) * |Real.log v|) :
    Fin64 (endM m F64.Data.T h l) ∧ 2 / 5 ≤ erfcInv v ∧
      |val (endM m F64.Data.T h l) - erfcInv v| ≤ 35 / 10 / 2 ^ 53 * erfcInv v ∧
      Row m h l := by
  set σ := -Real.log v with hσ
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hσ0 : 69 / 100 ≤ σ := by
    have := Real.log_le_log hv0 hv1
    rw [one_div, Real.log_inv] at this; linarith only [this, l1, hσ]
  have hσ1 : σ ≤ 750 := by
    have := Real.log_le_log (by positivity) hvm
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith only [this, l2, hσ]
  have hlog : |Real.log v| = σ := by
    rw [hσ, ← abs_neg, abs_of_pos (by linarith only [hσ0, hσ])]
  rw [hlog] at herr
  have herr' : |val h + val l - Real.log v| ≤ 1 / 2 ^ 40 := by
    refine herr.trans ((mul_le_mul_of_nonneg_left hσ1 (by norm_num)).trans (by norm_num))
  have hs1100 : |val h + val l| ≤ 751 := by
    have := abs_sub_abs_le_abs_sub (val h + val l) (Real.log v)
    rw [hlog] at this
    have e : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
    linarith only [this, herr', hσ1, e]
  have big := big1023
  have le1023 : ∀ {y : ℝ}, |y| ≤ 100000 → |y| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans big
  -- `t = fl(h + l)`
  obtain ⟨ft, et⟩ := addM_err m fh fl (le1023 (hs1100.trans (by norm_num)))
  have vt := (addM_spec m fh fl (le1023 (hs1100.trans (by norm_num)))).2
  change Fin64 (add64M m h l) at ft
  change |val (add64M m h l) - (val h + val l)| ≤ _ at et
  change val (add64M m h l) = _ at vt
  set t := add64M m h l with htd
  rw [hu2] at et
  have et' := et.trans (add_le_add (mul_le_mul_of_nonneg_left hs1100 (by positivity)) hη)
  have et1 : |val t - (val h + val l)| ≤ 1 / 2 ^ 40 := et'.trans (by norm_num)
  have htσ : |val t - Real.log v| ≤ 1 / 2 ^ 39 := by
    have := abs_sub_le (val t) (val h + val l) (Real.log v)
    have e : (1 : ℝ) / 2 ^ 40 + 1 / 2 ^ 40 ≤ 1 / 2 ^ 39 := by norm_num
    linarith only [this, et1, herr', e]
  -- `d = t - h`, exact
  have hlh1 : |val l| ≤ |val h| := hlh.trans (by have := abs_nonneg (val h); linarith only [this])
  have gd : OnGrid (val t - val h) := by
    have hsb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| := by
      refine le_trans ?_ hh
      rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have g := f2s_first_onGrid m (onGrid_val fh) (onGrid_val fl) hlh1 hsb
    rw [← vt] at g
    simpa using onGrid_neg g
  have habs : |val h| ≤ 1100 := by
    have a1 := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a1
    have a2 := abs_nonneg (val h)
    linarith only [a1, hlh, hs1100, a2]
  have hth : |val t - val h| ≤ 2000 := by
    have a1 := abs_sub (val t) (val h)
    have a2 := abs_sub_abs_le_abs_sub (val t) (val h + val l)
    have e : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
    linarith only [a1, a2, et1, hs1100, habs, e]
  obtain ⟨fd, vd⟩ := subM_exact m ft fh (le1023 (hth.trans (by norm_num))) gd
  change Fin64 (sub64M m t h) at fd
  change val (sub64M m t h) = _ at vd
  set d := sub64M m t h
  -- `sl'`
  have hld : |val l - val d| ≤ 1 / 2 ^ 40 := by
    rw [vd, show val l - (val t - val h) = -(val t - (val h + val l)) by ring, abs_neg]
    exact et1
  obtain ⟨fe, ee⟩ := subM_err m fl fd (le1023 (hld.trans (by norm_num)))
  change Fin64 (sub64M m l d) at fe
  change |val (sub64M m l d) - (val l - val d)| ≤ _ at ee
  set g := sub64M m l d
  rw [hu2] at ee
  have hld2 : |val l - val d| ≤ 1 / 2 ^ 52 * 751 + 1 / 2 ^ 1000 := by
    rw [vd, show val l - (val t - val h) = -(val t - (val h + val l)) by ring, abs_neg]
    exact et'
  have ee' := ee.trans (add_le_add (mul_le_mul_of_nonneg_left hld2 (by positivity)) hη)
  have fsh : Fin64 (shM m h l) := neg_fin ft
  have fsl : Fin64 (slM m h l) := neg_fin fe
  have vsh : val (shM m h l) = -val t := val_neg ft
  have vsl : val (slM m h l) = -val g := val_neg fe
  have hsh : |val (shM m h l) - σ| ≤ 1 / 2 ^ 39 := by
    rw [vsh, hσ, show -val t - -Real.log v = -(val t - Real.log v) by ring, abs_neg]; exact htσ
  obtain ⟨a, b⟩ := abs_le.1 hsh
  have e39 : (1 : ℝ) / 2 ^ 39 ≤ 1 / 1000 := by norm_num
  have hs0 : 11 / 16 ≤ val (shM m h l) := by linarith only [a, hσ0, e39]
  have hs1 : val (shM m h l) < 1024 := by linarith only [b, hσ1, e39]
  -- `|sl| ≤ sh/2^50`
  have hsl' : |val (slM m h l)| ≤ val (shM m h l) / 2 ^ 50 := by
    rw [vsl, abs_neg]
    have a1 := abs_sub_abs_le_abs_sub (val g) (val l - val d)
    have hhl : |val h + val l| ≤ 2 * val (shM m h l) := by
      have h1 := abs_sub_abs_le_abs_sub (val h + val l) (Real.log v)
      rw [hlog] at h1
      have h2 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1000 := by norm_num
      linarith only [h1, herr', h2, a, e39, hσ0]
    have h3 : |val l - val d| ≤ 1 / 2 ^ 52 * (2 * val (shM m h l)) + 1 / 2 ^ 1000 := by
      rw [vd, show val l - (val t - val h) = -(val t - (val h + val l)) by ring, abs_neg]
      exact et.trans (add_le_add (mul_le_mul_of_nonneg_left hhl (by positivity)) hη)
    have h4 := ee.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) hη)
    have s0 : 11 / 16 ≤ val (shM m h l) := hs0
    set s := val (shM m h l)
    have h5 : |val g| ≤ (1 + 1 / 2 ^ 52) * (1 / 2 ^ 52 * (2 * s) + 1 / 2 ^ 1000) + 1 / 2 ^ 1000 := by
      linarith only [a1, h4, h3]
    refine h5.trans ?_
    have k : (1 : ℝ) / 2 ^ 1000 * 3 ≤ s / 2 ^ 60 := by
      have := div_le_div_of_nonneg_right s0 (show (0 : ℝ) ≤ 2 ^ 60 by positivity)
      exact le_trans (by norm_num) this
    have k2 : (1 + 1 / 2 ^ 52) * (1 / 2 ^ 52 * (2 * s)) + s / 2 ^ 60 ≤ s / 2 ^ 50 := by
      have e1 : (1 + 1 / 2 ^ 52) * (1 / 2 ^ 52 * (2 * s)) + s / 2 ^ 60 =
          s * ((1 + 1 / 2 ^ 52) * (1 / 2 ^ 52 * 2) + 1 / 2 ^ 60) := by ring
      rw [e1, div_eq_mul_one_div s]
      exact mul_le_mul_of_nonneg_left (by norm_num) (le_trans (by norm_num) s0)
    have k3 : (1 + 1 / 2 ^ 52) * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 ≤ (1 : ℝ) / 2 ^ 1000 * 3 := by
      norm_num
    rw [mul_add]; linarith only [k, k2, k3]
  obtain ⟨i0, i1, hi⟩ := rowI_spec fsh hs0 hs1
  obtain ⟨e, he, hA, hm⟩ := rows _ i0 i1
  set i := rowI (shM m h l) with hid
  -- the row's size
  have he' := he
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at he'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, -⟩, -⟩, -⟩, hκi⟩, hCr⟩, hr4⟩, hC5⟩, -⟩, -⟩, -⟩ := he'
  have hD' := hD
  simp only [TCell.okD, Bool.and_eq_true, decide_eq_true_eq] at hD'
  have hκ0 : 0 < e.κ := hD'.1.1.1.1.1.1.1
  have hr0 : 0 < e.r := hD'.1.1.1.1.1.1.2
  have hκ : (0 : ℝ) < e.κ := by exact_mod_cast hκ0
  have hCr' : |(e.C : ℝ) - rC i| + 1 / 2 ^ 40 ≤ e.r - 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).2 hCr; push_cast at this; exact this
  have hr4' : (e.r : ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hr4; push_cast at this; exact this
  have hC5' : (e.C : ℝ) ≤ 5 := by exact_mod_cast hC5
  have hr0' : (0 : ℝ) < e.r := by exact_mod_cast hr0
  have hsh1 : val (shM m h l) / e.κ ≤ e.C + e.r - 1 / 2 ^ 40 := by
    have hi' := hi
    rw [← hκi] at hi'
    have h1 := (abs_le.1 hi').2
    have h2 := (abs_le.1 (show |(e.C : ℝ) - rC i| ≤ e.r - 1 / 8 - 1 / 2 ^ 40 by
      linarith only [hCr'])).1
    linarith only [h1, h2]
  have hC0 : (0 : ℝ) ≤ e.C + e.r := by
    have : 0 ≤ val (shM m h l) / e.κ := div_nonneg (le_trans (by norm_num) hs0) hκ.le
    linarith only [this, hsh1, show (0 : ℝ) ≤ 1 / 2 ^ 40 by positivity]
  -- the error of `sh + sl`
  have hsum : |σ - (val (shM m h l) + val (slM m h l))| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 62) * σ := by
    have e1 : σ - (val (shM m h l) + val (slM m h l)) =
        (val g - (val l - val d)) + (val h + val l - Real.log v) := by
      rw [vsh, vsl, vd, hσ]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h1 : |val g - (val l - val d)| ≤ 1 / 2 ^ 90 := ee'.trans (by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 90 + (1 / 2 ^ 54 - 1 / 2 ^ 61) * σ ≤ (1 / 2 ^ 54 - 1 / 2 ^ 62) * σ := by
      have := mul_le_mul_of_nonneg_left hσ0 (show (0 : ℝ) ≤ 1 / 2 ^ 62 by positivity)
      have k : (1 : ℝ) / 2 ^ 90 ≤ 1 / 2 ^ 62 * (69 / 100) := by norm_num
      have e2 : (1 / 2 ^ 54 - 1 / 2 ^ 61 : ℝ) * σ + 1 / 2 ^ 62 * σ = (1 / 2 ^ 54 - 1 / 2 ^ 62) * σ := by
        ring
      linarith only [this, k, e2]
    linarith only [h1, h2, herr]
  have hδ : |σ - (val (shM m h l) + val (slM m h l))| / rκ i + 2 / 2 ^ 54 ≤
      (((e.C + e.r) / 2 ^ 54 + 2 / 2 ^ 54 : ℚ) : ℝ) := by
    rw [← hκi]; push_cast
    refine add_le_add ?_ le_rfl
    rw [div_le_iff₀ hκ]
    refine hsum.trans ?_
    -- `σ ≤ κ·(C + r)·(1 + 2^-49)`
    have h1 : σ ≤ ((e.C : ℝ) + e.r) * e.κ * (1 + 1 / 2 ^ 60) := by
      have h2 : val (shM m h l) ≤ ((e.C : ℝ) + e.r - 1 / 2 ^ 40) * e.κ := by
        rwa [div_le_iff₀ hκ] at hsh1
      have h3 : σ ≤ val (shM m h l) * (1 + 1 / 2 ^ 50) + (1 / 2 ^ 54) * σ := by
        have h4 := (abs_le.1 hsum).2
        have h5 := (abs_le.1 hsl').2
        have h6 : (0 : ℝ) ≤ 1 / 2 ^ 62 * σ := mul_nonneg (by positivity) (le_trans (by norm_num) hσ0)
        linarith only [h4, h5, h6]
      have h7 : σ ≤ val (shM m h l) * (1 + 1 / 2 ^ 49) := by
        have s0 : (0 : ℝ) ≤ val (shM m h l) := le_trans (by norm_num) hs0
        have k1 : val (shM m h l) * (1 + 1 / 2 ^ 50) ≤
            (1 - 1 / 2 ^ 54) * (val (shM m h l) * (1 + 1 / 2 ^ 49)) := by
          rw [show (1 - 1 / 2 ^ 54 : ℝ) * (val (shM m h l) * (1 + 1 / 2 ^ 49)) =
            val (shM m h l) * ((1 - 1 / 2 ^ 54) * (1 + 1 / 2 ^ 49)) by ring]
          exact mul_le_mul_of_nonneg_left (by norm_num) s0
        have k2 : (1 - 1 / 2 ^ 54) * σ ≤ (1 - 1 / 2 ^ 54) * (val (shM m h l) * (1 + 1 / 2 ^ 49)) := by
          linarith only [h3, k1]
        exact le_of_mul_le_mul_left k2 (by norm_num)
      refine h7.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
      have k : ((e.C : ℝ) + e.r - 1 / 2 ^ 40) * (1 + 1 / 2 ^ 49) ≤ ((e.C : ℝ) + e.r) * (1 + 1 / 2 ^ 60) := by
        have h8 := mul_le_mul_of_nonneg_left (show (e.C : ℝ) + e.r ≤ 6 by linarith only [hC5', hr4'])
          (show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity)
        have h9 : (1 : ℝ) / 2 ^ 49 * 6 ≤ 1 / 2 ^ 40 := by norm_num
        have h10 : (0 : ℝ) ≤ ((e.C : ℝ) + e.r) * (1 / 2 ^ 60) := mul_nonneg hC0 (by positivity)
        have h11 : (0 : ℝ) ≤ 1 / 2 ^ 40 * (1 / 2 ^ 49) := by positivity
        linarith only [h8, h9, h10, h11]
      calc ((e.C : ℝ) + e.r - 1 / 2 ^ 40) * e.κ * (1 + 1 / 2 ^ 49)
          = ((e.C : ℝ) + e.r - 1 / 2 ^ 40) * (1 + 1 / 2 ^ 49) * e.κ := by ring
        _ ≤ ((e.C : ℝ) + e.r) * (1 + 1 / 2 ^ 60) * e.κ := mul_le_mul_of_nonneg_right k hκ.le
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    have k : (1 / 2 ^ 54 - 1 / 2 ^ 62 : ℝ) * (1 + 1 / 2 ^ 60) ≤ 1 / 2 ^ 54 := by norm_num
    have k2 := mul_le_mul_of_nonneg_left k (mul_nonneg hC0 hκ.le)
    calc (1 / 2 ^ 54 - 1 / 2 ^ 62 : ℝ) * (((e.C : ℝ) + e.r) * e.κ * (1 + 1 / 2 ^ 60))
        = ((e.C : ℝ) + e.r) * e.κ * ((1 / 2 ^ 54 - 1 / 2 ^ 62) * (1 + 1 / 2 ^ 60)) := by ring
      _ ≤ ((e.C : ℝ) + e.r) * e.κ * (1 / 2 ^ 54) := k2
      _ = _ := by ring
  have hδ1 : (((e.C + e.r) / 2 ^ 54 + 2 / 2 ^ 54 : ℚ) : ℝ) ≤ 1 / 2 ^ 45 := by
    push_cast
    have h1 := div_le_div_of_nonneg_right (show (e.C : ℝ) + e.r ≤ 6 by linarith only [hC5', hr4'])
      (show (0 : ℝ) ≤ 2 ^ 54 by positivity)
    exact (add_le_add h1 le_rfl).trans (by norm_num)
  have hres := tailRm_spec m he hA hm (by norm_num) (by norm_num) fsh fsl
    (le_trans (by norm_num) hs0) hs1 hsl' hi hδ hδ1
  have hev : Real.exp (-σ) = v := by rw [hσ, neg_neg, Real.exp_log hv0]
  rw [hev] at hres
  obtain ⟨f, y25, err⟩ := hres
  refine ⟨f, y25, ?_, i0, i1⟩
  change |val (tailRm m F64.Data.T i (shM m h l) (slM m h l)) - erfcInv v| ≤ _
  refine err.trans ?_
  have k : (2 + ((14 / 10 : ℚ) : ℝ) * (1 + 1 / 2 ^ 40)) / 2 ^ 53 ≤ 345 / 100 / 2 ^ 53 := by
    push_cast; norm_num
  have y0 : 0 ≤ erfcInv v := le_trans (by norm_num) y25
  have k2 := mul_le_mul_of_nonneg_right k y0
  have k3 : (1 : ℝ) / 2 ^ 900 ≤ 5 / 100 / 2 ^ 53 * erfcInv v := by
    have := mul_le_mul_of_nonneg_left y25 (show (0 : ℝ) ≤ 5 / 100 / 2 ^ 53 by positivity)
    exact le_trans (by norm_num) this
  have e1 : (345 : ℝ) / 100 / 2 ^ 53 * erfcInv v + 5 / 100 / 2 ^ 53 * erfcInv v =
      35 / 10 / 2 ^ 53 * erfcInv v := by ring
  linarith only [k2, k3, e1]

/-! ## The logarithm -/

end Mathri.Special.Erfinv.F64.AnyMode
