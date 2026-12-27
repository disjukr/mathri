/-
The kernel of `Mathri.Special.Expint.F32.P0.Kernel` around the zero of `Ei` (apart, for the compile
time).
-/
module

public import Mathri.Special.Expint.F32.P0.Cert
public import Mathri.Log.Spec
public import Mathri.Special.Expint.F32.P0.KernelReal
public import Mathri.Special.F32.LogAt
import Mathri.Special.ExpintE1.F32.P0.Kernel
import Mathri.Real.ErfcxTay
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv decodes_dq)
open Mathri.Special.Dawson (pvQ pvQ_cast)
open Mathri.Special.Shi (farM far_err)
open Mathri.Special.ExpintE1 (exp_neg_le expintE1R expintE1R_le expintE1R_nonneg)
open Mathri.Special.Expint.F32.P0.Data (S wG wZH wZL R P)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The kernels -/

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 700 := by norm_num [η]

/-- **Around the zero**, `1/4 ≤ a ≤ 1/2`. -/
theorem zero_spec32 (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h1 : 1 / 4 ≤ F32.val a)
    (h2 : F32.val a ≤ 1 / 2) :
    Fin64 (zeroM m (extM m a)) ∧
      |val (zeroM m (extM m a)) - expintR (F32.val a)| ≤ 1 / 2 ^ 26 * |expintR (F32.val a)| ∧
      |expintR (F32.val a)| ≤ 2 ^ 100 := by
  obtain ⟨zf, zv⟩ := extM_spec m ha
  have hp : 0 < F32.val a := by linarith only [h1]
  -- a = n/2^25
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F32.val a = n / 2 ^ 25 := by
    obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
    have h25 : -25 ≤ ee := by
      by_contra hc
      have h3 : (2 : ℝ) ^ ee ≤ 2 ^ (-26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 : (mm : ℝ) < 2 ^ 24 := by
        have := (abs_lt.1 hm).2
        exact_mod_cast this
      have h5 : (0 : ℝ) < 2 ^ ee := by positivity
      have h6 : (mm : ℝ) * 2 ^ ee < 2 ^ 24 * 2 ^ ee := mul_lt_mul_of_pos_right h4 h5
      have h7 : (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
      rw [h7] at h3
      rw [he] at h1
      linarith only [h1, h3, h6]
    refine ⟨mm * 2 ^ (ee + 25).toNat, ?_⟩
    rw [he]
    have e : (2 : ℝ) ^ ee = 2 ^ (ee + 25).toNat / 2 ^ 25 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num)]
      norm_num
    push_cast
    rw [e]; ring
  obtain ⟨z1, z2, z3, z4⟩ := Z_grid
  have z1' : (dq wZH : ℝ) = 399976787 / 2 ^ 30 := by
    have : (dq wZH : ℝ) * 2 ^ 30 = 399976787 := by exact_mod_cast z1
    linarith only [this]
  have z2' := (Rat.cast_le (K := ℝ)).2 z2
  have z3' := (Rat.cast_le (K := ℝ)).2 z3
  have z4' := (Rat.cast_le (K := ℝ)).2 z4
  push_cast at z2' z3' z4'
  have hzq : (zq : ℝ) = dq wZH + dq wZL := by unfold zq; push_cast; rfl
  obtain ⟨Zf, Zv⟩ := of_decodes (decodes_dq Z_ok.1)
  obtain ⟨Lf, Lv⟩ := of_decodes (decodes_dq Z_ok.2.1)
  obtain ⟨cf, cv⟩ := of_decodes (w := wFour) (q := 4) (by decide +kernel)
  obtain ⟨df, dv⟩ := of_decodes (w := w32) (q := 3 / 2) (by decide +kernel)
  change Fin64 (f64w wZH) at Zf
  change val (f64w wZH) = _ at Zv
  change Fin64 (f64w wZL) at Lf
  change val (f64w wZL) = _ at Lv
  change Fin64 (f64w wFour) at cf
  change val (f64w wFour) = _ at cv
  change Fin64 (f64w w32) at df
  change val (f64w w32) = _ at dv
  push_cast at cv dv
  have hr := zero_real h1 h2
  have hge := abs_ei_ge hp
  have hq := zq_mem
  unfold zeroM
  set b := F32.val a
  have hη' : 2 * η ≤ 1 / 2 ^ 100 := hη.trans (by norm_num)
  have nb : (n : ℝ) = b * 2 ^ 25 := by rw [hn]; field_simp
  have n1 : 2 ^ 23 ≤ n := by
    have : ((2 ^ 23 : ℤ) : ℝ) ≤ n := by push_cast; linarith only [nb, h1]
    exact_mod_cast this
  have n2 : n ≤ 2 ^ 24 := by
    have : (n : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by push_cast; linarith only [nb, h2]
    exact_mod_cast this
  -- the distance from the zero
  have hD27 : 1 / 2 ^ 27 ≤ |b - zq| := by
    rcases le_or_gt n 12499274 with h | h
    · have h' : (n : ℝ) ≤ 12499274 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [nb, h', z3'])]
      linarith only [nb, h', z3']
    · have h' : (12499275 : ℝ) ≤ n := by
        have : 12499275 ≤ n := by omega
        exact_mod_cast this
      rw [abs_of_nonneg (by linarith only [nb, h', z4'])]
      linarith only [nb, h', z4']
  have hD1 : |b - zq| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> linarith only [h1, h2, hq.1, hq.2.1]
  -- d = a - zh, exactly
  have e1 : b - dq wZH = ((n * 2 ^ 5 - 399976787 : ℤ) : ℝ) * 2 ^ (-30 : ℤ) := by
    rw [z1', hn]; push_cast
    rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; ring
  have b1 : |b - (dq wZH : ℝ)| ≤ 1 := by
    rw [z1', abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨d1f, d1v⟩ := subM_exact (m := m) zf Zf
    (by rw [zv, Zv, h1023]; exact b1.trans (by norm_num))
    (by rw [zv, Zv, e1]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [zv, Zv] at d1v
  -- D = d - zl
  have e2 : b - dq wZH - dq wZL = b - zq := by rw [hzq]; ring
  obtain ⟨d2f, d2e⟩ := subM_err (m := m) d1f Lf
    (by rw [d1v, Lv, e2, h1023]; exact hD1.trans (by norm_num))
  rw [d1v, Lv, e2, hu] at d2e
  change Fin64 (sub64M m (sub64M m (extM m a) (f64w wZH)) (f64w wZL)) at d2f
  change |val (sub64M m (sub64M m (extM m a) (f64w wZH)) (f64w wZL)) - _| ≤ _
    at d2e
  set D := sub64M m (sub64M m (extM m a) (f64w wZH)) (f64w wZL)
  -- t = 4a - 3/2, exactly
  have e3 : b * 4 = ((n : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
    rw [hn, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]; ring
  obtain ⟨t1f, t1v⟩ := mulM_exact (m := m) zf cf
    (by rw [zv, cv, abs_of_pos (by positivity), h1023]
        exact (by linarith only [h2] : b * 4 ≤ 2).trans (by norm_num))
    (by rw [zv, cv, e3]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [zv, cv] at t1v
  have e4 : b * 4 - 3 / 2 = ((n - 12582912 : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
    rw [hn, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]; push_cast; ring
  have b4 : |b * 4 - 3 / 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨tf, tv⟩ := subM_exact (m := m) t1f df
    (by rw [t1v, dv, h1023]; exact b4.trans (by norm_num))
    (by rw [t1v, dv, e4]
        exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [t1v, dv, mul_comm b 4] at tv
  rw [mul_comm b 4] at b4
  change Fin64 (sub64M m (mul64M m (extM m a) (f64w wFour)) (f64w w32)) at tf
  change val (sub64M m (mul64M m (extM m a) (f64w wFour)) (f64w w32)) = _ at tv
  set t := sub64M m (mul64M m (extM m a) (f64w wFour)) (f64w w32)
  have htR : |4 * b - 3 / 2| ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact b4
  -- H
  obtain ⟨R1, R2, R3, R4⟩ := R_ok
  obtain ⟨Hf, He⟩ := Erf.hornerM_HornerErr m (R := 1 / 2) (by norm_num) (by norm_num) tf
    (by rw [tv]; exact htR) (forall₂_dq R1)
    (fun c hc => of_decide_eq_true (List.all_eq_true.1 R2 c hc)) (by decide)
  rw [hornerR_eq_pv, tv] at He
  have R3' := (Rat.cast_le (K := ℝ)).2 R3
  have R4' := (Rat.cast_le (K := ℝ)).2 R4
  push_cast at R3' R4'
  have hG := (abs_pv_le htR (R.map dq)).trans R4'
  change |_ * pv (R.map dq) _ - _| ≤ _ at hr
  set p := pv (R.map dq) (4 * b - 3 / 2)
  set H := hornerM m t R
  have hH := He.trans R3'
  have hHb : |val H| ≤ 9 := by
    have := abs_sub_abs_le_abs_sub (val H) p
    linarith only [this, hH, hG]
  obtain ⟨E, hE⟩ : ∃ E, E = b - zq := ⟨_, rfl⟩
  rw [← hE] at d2e hD27 hD1 hr hge
  have d2e' : |val D - E| ≤ 1 / 2 ^ 51 * |E| := by linarith only [d2e, hη', hD27]
  have hDb : |val D| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val D) E
    linarith only [this, d2e', hD1]
  have hDH : |val D * val H| ≤ 1 * 9 := by
    rw [abs_mul]; exact mul_le_mul hDb hHb (abs_nonneg _) (by norm_num)
  obtain ⟨yf, ye⟩ := mulM_err (m := m) d2f Hf (hDH.trans (by rw [h1023]; norm_num))
  change Fin64 (mul64M m D H) at yf
  change |val (mul64M m D H) - _| ≤ _ at ye
  set y := mul64M m D H
  rw [hu] at ye
  have k1 : |(val D - E) * val H| ≤ 1 / 2 ^ 51 * |E| * 9 := by
    rw [abs_mul]; exact mul_le_mul d2e' hHb (abs_nonneg _) (by positivity)
  have k2 : |E * (val H - p)| ≤ |E| * (1 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
  have k3 : |E * p| ≤ |E| * 8 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hG (abs_nonneg _)
  have k4 := abs_add_le ((val D - E) * val H) (E * (val H - p))
  rw [show (val D - E) * val H + E * (val H - p) = val D * val H - E * p by ring] at k4
  have k5 := abs_sub_abs_le_abs_sub (val D * val H) (E * p)
  have k6 := abs_sub_le (val y) (val D * val H) (E * p)
  have k7 := abs_sub_le (val y) (E * p) (expintR b)
  have k8 := abs_sub_abs_le_abs_sub (expintR b) (E * p)
  rw [abs_sub_comm (expintR b)] at k8
  refine ⟨yf, ?_, ?_⟩
  · linarith only [ye, k1, k2, k3, k4, k5, k6, k7, hr, hge, hD27, hη']
  · linarith only [k3, k8, hr, hD1]

end Mathri.Special.Expint
