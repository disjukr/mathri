/-
The center of `erfinv` and `erfcinv` in the caller's mode: within `3.7·2^-53` relatively.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Kern
public import Mathri.Special.Erfinv.F64.AnyMode.Rows
public import Mathri.F64.Split
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.Special.Erfinv.F64.Cert
public import Mathri.Special.Erfinv.F64.AnyMode.CenterSum

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp10m1 (hornerM hornerE hornerB hornerR hornerM_err)
open Mathri.Erf (dq isFinW decodes_dq forall₂_dq hornerR_eq_pv)
open Mathri.NoFma (hi hi_spec)

set_option exponentiation.threshold 2000

private theorem hu2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

private theorem hη : 2 * η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num,
    show η = 2 ^ (-1075 : ℤ) from rfl, ← zpow_one_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big1023 : (100000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num

private theorem zh_eq : f64w (F64.Data.Z.getD 0 0 / 2 ^ 27 * 2 ^ 27) =
    hi (f64w (F64.Data.Z.getD 0 0)) 27 := by
  apply Configured.Family.toModel_injective; decide +kernel

/-- **The center** in the mode `m`. -/
theorem cenM_spec (m : Mode) {t : Binary64} (ft : Fin64 t) (h0 : 1 / 2 ^ 60 ≤ |val t|)
    (h1 : |val t| ≤ 1 / 2) :
    Fin64 (cenM m F64.Data.Z t) ∧
      |val (cenM m F64.Data.Z t) - erfInv (val t)| ≤ 37 / 10 / 2 ^ 53 * |erfInv (val t)| := by
  have hok0 := F64.Cert.cen_ok
  have hokm := cen_okm
  set e := F64.Cert.cen
  simp only [cenOK, Bool.and_eq_true, decide_eq_true_eq] at hok0
  obtain ⟨⟨⟨⟨⟨hok, hw⟩, hr⟩, -⟩, hlo⟩, hhi⟩ := hok0
  simp only [cenOKm, decide_eq_true_eq] at hokm
  have hC := CCell.spec hok (t := val t) (by rw [hr]; push_cast; exact h1)
  unfold cenM
  rw [zh_eq]
  set Z := F64.Data.Z
  set S := pshift e.R (1 / 8) with hS
  set tl' := (Z.drop 1).map dq with htl'
  set cs := dq (Z.getD 0 0) :: tl' with hcs
  set w : ℚ := 7 * (e.b + 5 * e.L) with hwd
  have big := big1023
  have one : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hz0, -⟩, hws⟩, hlen⟩, h8⟩ := hw
  obtain ⟨fz0, vz0⟩ := of_decodes (decodes_dq hz0)
  change Fin64 (f64w (Z.getD 0 0)) at fz0
  change val (f64w (Z.getD 0 0)) = dq (Z.getD 0 0) at vz0
  have z1 : 1 / 2 ≤ |val (f64w (Z.getD 0 0))| := by
    rw [vz0]
    have h : (1 : ℚ) / 2 ≤ |dq (Z.getD 0 0)| := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have z2 : |val (f64w (Z.getD 0 0))| ≤ 1 := by
    rw [vz0]
    have h : |dq (Z.getD 0 0)| ≤ 1 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  -- `v = t² - 1/8`
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
  change Fin64 (f64w 0x3fc0000000000000) at f8
  change val (f64w 0x3fc0000000000000) = _ at v8
  push_cast at v8
  have hsq0 : 0 ≤ val t * val t := mul_self_nonneg _
  have htt : |val t * val t| ≤ 1 / 4 := by
    rw [abs_mul]; exact (mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hsq1 : val t * val t ≤ 1 / 4 := (le_abs_self _).trans htt
  obtain ⟨fs, es, -⟩ := pm' m ft ft htt (by norm_num)
  set sq := mul64M m t t
  have h18 : |val sq - val (f64w 0x3fc0000000000000)| ≤ 1 / 8 + 1 / 2 ^ 53 := by
    rw [v8]
    obtain ⟨a, b⟩ := abs_le.1 es
    have c : 1 / 2 ^ 52 * (1 / 4) + 1 / 2 ^ 1000 ≤ (1 : ℝ) / 2 ^ 53 := by norm_num
    rw [abs_le]; constructor <;> linarith only [a, b, c, hsq0, hsq1]
  obtain ⟨fv, ev⟩ := subM_err m fs f8 (h18.trans (le_trans (by norm_num) one))
  change Fin64 (sub64M m sq (f64w 0x3fc0000000000000)) at fv
  change |val (sub64M m sq (f64w 0x3fc0000000000000)) - _| ≤ _ at ev
  set v := sub64M m sq (f64w 0x3fc0000000000000)
  rw [hu2] at ev
  have ev' := ev.trans (add_le_add (mul_le_mul_of_nonneg_left h18 (by positivity)) hη)
  rw [v8] at ev'
  have hdv : |(val t ^ 2 - 1 / 8) - val v| ≤ 8 / 10 / 2 ^ 53 := by
    obtain ⟨a, b⟩ := abs_le.1 es
    obtain ⟨c, d⟩ := abs_le.1 ev'
    have k : 1 / 2 ^ 52 * (1 / 4) + 1 / 2 ^ 1000 +
        (1 / 2 ^ 52 * (1 / 8 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) ≤ (8 : ℝ) / 10 / 2 ^ 53 := by norm_num
    rw [abs_le, pow_two]; constructor <;> linarith only [a, b, c, d, k]
  have hvt : |val t ^ 2 - 1 / 8| ≤ ((1 / 8 : ℚ) : ℝ) := by
    push_cast; rw [abs_le, pow_two]; constructor <;> linarith only [hsq0, hsq1]
  have hvt' : |val t ^ 2 - 1 / 8| ≤ (cR : ℝ) := hvt.trans (by unfold cR; push_cast; norm_num)
  have hvr : |val v| ≤ (cR : ℝ) := by
    push_cast at hvt
    have a := abs_sub_abs_le_abs_sub (val v) (val t ^ 2 - 1 / 8)
    have b := abs_sub_comm (val v) (val t ^ 2 - 1 / 8)
    have c : (8 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 2 ^ 40 := by norm_num
    unfold cR; push_cast; linarith only [a, b, c, hdv, hvt]
  -- the polynomial
  have h8' : ∀ c ∈ tl', |c| ≤ 8 := fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)
  have hne : tl' ≠ [] := by
    intro h; rw [htl', List.map_eq_nil_iff] at h; rw [h] at hlen; exact absurd hlen (by simp)
  have cR0 : (0 : ℚ) ≤ cR := by unfold cR; norm_num
  have cR2 : cR ≤ 1 / 2 := by unfold cR; norm_num
  obtain ⟨fp, ep⟩ := hornerM_err m cR0 cR2 fv hvr (forall₂_dq hws) h8' hne
  change Fin64 (hornerM m v (Z.drop 1)) at fp
  change |val (hornerM m v (Z.drop 1)) - hornerR (val v) tl'| ≤ hornerE cR tl' at ep
  set p := hornerM m v (Z.drop 1)
  have hB := Mathri.Exp10m1.hornerR_le cR0 hvr tl'
  obtain ⟨hB16, hE1⟩ := Mathri.Exp10m1.hornerBE_le cR cR0 cR2 _ h8'
  set Bp : ℚ := hornerB cR tl' + hornerE cR tl' with hBp
  have hpB : |val p| ≤ Bp := by
    have := abs_sub_abs_le_abs_sub (val p) (hornerR (val v) tl')
    rw [hBp]; push_cast; linarith only [this, ep, hB]
  have Bp17 : (Bp : ℝ) ≤ 17 := by
    have : Bp ≤ 17 := by rw [hBp]; linarith only [hB16, hE1]
    exact_mod_cast this
  have hcR : (cR : ℝ) ≤ 1 / 7 := by unfold cR; push_cast; norm_num
  have hcR0 : (0 : ℝ) ≤ cR := by exact_mod_cast cR0
  set R : ℝ := cR * Bp with hR
  have R0 : 0 ≤ R := mul_nonneg hcR0 ((abs_nonneg _).trans hpB)
  have R3 : R ≤ 3 := by
    have := mul_le_mul hcR Bp17 ((abs_nonneg _).trans hpB) (by norm_num)
    rw [hR]; linarith only [this]
  have hvp : |val v * val p| ≤ R := by
    rw [abs_mul]; exact mul_le_mul hvr hpB (abs_nonneg _) hcR0
  obtain ⟨fa0, fr2, hsum2⟩ := cen_sum m ft h0 h1 fz0 z1 z2 fv fp R0 R3 hvp
  have zh : f64w (Z.getD 0 0 / 2 ^ 27 * 2 ^ 27) = hi (f64w (Z.getD 0 0)) 27 := zh_eq
  set a0 := mul64M m (hi t 27) (hi (f64w (Z.getD 0 0)) 27)
  set r2 := add64M m (mul64M m (sub64M m t (hi t 27)) (hi (f64w (Z.getD 0 0)) 27))
    (add64M m (mul64M m t (sub64M m (f64w (Z.getD 0 0)) (hi (f64w (Z.getD 0 0)) 27)))
      (mul64M m t (mul64M m v p)))
  set T := |val t| with hT
  have T0 : 0 ≤ T := abs_nonneg _
  have t2 : T ≤ 1 / 2 := h1
  have T60 : 1 / 2 ^ 60 ≤ T := h0
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ T * (1 / 2 ^ 900) := by
    have := mul_le_mul_of_nonneg_right T60 (show (0 : ℝ) ≤ 1 / 2 ^ 900 by positivity)
    exact le_trans (by norm_num) this
  set f := val t * pv cs (val v) with hf
  have hY : |val a0 + val r2 - f| ≤ T * (cR * hornerE cR tl' + 6 * R / 2 ^ 52 + 1 / 2 ^ 60) := by
    have e7 : |val t * (val v * (val p - hornerR (val v) tl'))| ≤ T * (cR * hornerE cR tl') := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hvr ep (abs_nonneg _) hcR0) T0
    have ef : val t * val (f64w (Z.getD 0 0)) + val t * (val v * val p) - f =
        val t * (val v * (val p - hornerR (val v) tl')) := by
      rw [hf, hcs, pv_cons, ← hornerR_eq_pv, vz0]; ring
    have a1 := abs_sub_le (val a0 + val r2)
      (val t * val (f64w (Z.getD 0 0)) + val t * (val v * val p)) f
    rw [ef] at a1
    have e8 : T * (cR * hornerE cR tl' + 6 * R / 2 ^ 52 + 1 / 2 ^ 60) =
        T * (6 * R / 2 ^ 52 + 1 / 2 ^ 60) + T * (cR * hornerE cR tl') := by ring
    linarith only [a1, hsum2, e7, e8]
  -- against `erf⁻¹ t`
  have hRS : pv e.R (val t ^ 2) = pv S (val t ^ 2 - 1 / 8) := by
    rw [hS, pv_pshift]; congr 1; push_cast; ring
  have g1 : |pv S (val t ^ 2 - 1 / 8) - pv cs (val t ^ 2 - 1 / 8)| ≤
      pabs (padd S (psmul (-1) cs)) (1 / 8) := by
    have := abs_pv_le hvt (padd S (psmul (-1) cs))
    rw [pv_padd, pv_psmul] at this
    rwa [show ((-1 : ℚ) : ℝ) * pv cs (val t ^ 2 - 1 / 8) = -pv cs (val t ^ 2 - 1 / 8) by push_cast; ring,
      ← sub_eq_add_neg] at this
  have g2 := abs_pv_sub_le hvt' hvr cs
  have hpl : (0 : ℝ) ≤ plip cs cR := by exact_mod_cast plip_nonneg cR0 cs
  have g3 : |pv cs (val v) - pv e.R (val t ^ 2)| ≤
      pabs (padd S (psmul (-1) cs)) (1 / 8) + plip cs cR * (8 / 10 / 2 ^ 53) := by
    rw [hRS]
    have a1 := abs_sub_le (pv cs (val v)) (pv cs (val t ^ 2 - 1 / 8)) (pv S (val t ^ 2 - 1 / 8))
    have a2 := abs_sub_comm (pv cs (val v)) (pv cs (val t ^ 2 - 1 / 8))
    have a3 := abs_sub_comm (pv cs (val t ^ 2 - 1 / 8)) (pv S (val t ^ 2 - 1 / 8))
    have b' := mul_le_mul_of_nonneg_left hdv hpl
    linarith only [a1, a2, a3, b', g1, g2]
  have hC' : |val t * pv e.R (val t ^ 2) - erfInv (val t)| ≤ w * T := by
    rw [hwd]; push_cast at hC ⊢; exact hC
  have hsum := (Rat.cast_le (K := ℝ)).2 hokm
  push_cast at hsum
  rw [← hR] at hsum
  have hw0 : (0 : ℝ) ≤ w := by
    have T1 : 0 < T := lt_of_lt_of_le (by positivity) h0
    have := (abs_nonneg _).trans hC'
    exact nonneg_of_mul_nonneg_left this T1
  set y := erfInv (val t) with hy
  have htot : |val a0 + val r2 - y| ≤ T * (12 / 10 / 2 ^ 53) := by
    have a1 := abs_sub_le (val a0 + val r2) f (val t * pv e.R (val t ^ 2))
    have a2 := abs_sub_le (val a0 + val r2) (val t * pv e.R (val t ^ 2)) y
    have a3 : |f - val t * pv e.R (val t ^ 2)| ≤
        T * (pabs (padd S (psmul (-1) cs)) (1 / 8) + plip cs cR * (8 / 10 / 2 ^ 53)) := by
      rw [hf, ← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left g3 T0
    have k := mul_le_mul_of_nonneg_left hsum T0
    simp only [mul_add] at k hY a3 ⊢
    have e1 : T * (6 * R / 2 ^ 52) = T * (6 * R / 2 ^ 52) := rfl
    linarith only [a1, a2, a3, hC', k, hY, mul_comm (w : ℝ) T]
  have hR1 : |pv e.R (val t ^ 2)| ≤ 1 := by
    rw [hRS]; have a' := abs_pv_le hvt S
    exact a'.trans (by have := (Rat.cast_le (K := ℝ)).2 hhi; push_cast at this; exact this)
  have hlo' : 22 / 25 + (w : ℝ) ≤ pv e.R (val t ^ 2) := by
    rw [hRS]; have a' := plow_le hvt S
    exact le_trans (by have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this ⊢; exact this) a'
  have hty : 22 / 25 * T ≤ |y| := by
    have a' := abs_sub_abs_le_abs_sub (val t * pv e.R (val t ^ 2)) y
    rw [abs_mul, abs_of_nonneg (by linarith only [hlo', hw0] : 0 ≤ pv e.R (val t ^ 2)), ← hT] at a'
    have b' := mul_le_mul_of_nonneg_left hlo' T0
    rw [mul_add] at b'
    linarith only [a', b', hC', mul_comm (w : ℝ) T]
  have hy1 : |y| ≤ 1 := erfInv_abs_lt h1
  have hz : |val a0 + val r2| ≤ |y| + T * (12 / 10 / 2 ^ 53) := by
    have := abs_sub_abs_le_abs_sub (val a0 + val r2) y
    linarith only [this, htot]
  have hz100 : |y| + T * (12 / 10 / 2 ^ 53) ≤ 100 := by
    have := mul_le_mul_of_nonneg_right t2 (show (0 : ℝ) ≤ 12 / 10 / 2 ^ 53 by positivity)
    have k : (1 : ℝ) / 2 * (12 / 10 / 2 ^ 53) ≤ 1 := by norm_num
    linarith only [this, k, hy1]
  obtain ⟨fr, er, -⟩ := pa m fa0 fr2 hz hz100
  refine ⟨fr, ?_⟩
  have a1 := abs_sub_le (val (add64M m a0 r2)) (val a0 + val r2) y
  have Ty : T ≤ 25 / 22 * |y| := by linarith only [hty]
  have Y0 := abs_nonneg y
  have k1 := mul_le_mul_of_nonneg_right Ty
    (show (0 : ℝ) ≤ 12 / 10 / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 900 by positivity)
  have e1 : 1 / 2 ^ 52 * (|y| + T * (12 / 10 / 2 ^ 53)) + T * (12 / 10 / 2 ^ 53) =
      1 / 2 ^ 52 * |y| + T * (12 / 10 / 2 ^ 53 * (1 + 1 / 2 ^ 52)) := by ring
  have k2 := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ^ 52 + 25 / 22 * (12 / 10 / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 900) ≤
      37 / 10 / 2 ^ 53 by norm_num) Y0
  rw [mul_add] at k1 k2
  have e2 : 25 / 22 * |y| * (12 / 10 / 2 ^ 53 * (1 + 1 / 2 ^ 52)) + 25 / 22 * |y| * (1 / 2 ^ 900) =
      |y| * (25 / 22 * (12 / 10 / 2 ^ 53 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 900)) := by ring
  have e3 : |y| * (1 / 2 ^ 52) = 1 / 2 ^ 52 * |y| := mul_comm _ _
  have e4 : 37 / 10 / 2 ^ 53 * |y| = |y| * (37 / 10 / 2 ^ 53) := mul_comm _ _
  linarith only [a1, er, htot, e1, k1, k2, e2, e3, e4, tiny]

end Mathri.Special.Erfinv.F64.AnyMode
