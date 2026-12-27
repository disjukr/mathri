/-
The FMA-free `erfcx_p3` from `26` on, in every rounding mode: the expansion in `w = 32/x²` as
`t + t·(w·P(w))`, then `C/x`.
-/
module

public import Mathri.Special.Erfcx.F64.P3.NoFma.Err
import Mathri.Special.Erfcx.F64.Asym
import Mathri.Special.Erfcx.F64.Rel
import Mathri.F64.Mode
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.NoFma

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Erfcx FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)

set_option exponentiation.threshold 2000

private theorem isp_bounds : 1 / 2 ≤ 1 / √Real.pi ∧ 1 / √Real.pi ≤ 1 := by
  have hpi0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi2 : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_le_four]
  refine ⟨one_div_le_one_div_of_le hpi0 hpi2, ?_⟩
  rw [div_le_one hpi0, Real.one_le_sqrt]; linarith only [Real.pi_gt_three]

/-- `t = C/x` in any mode, against `1/(√π·x)`. -/
private theorem t_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h : 26 ≤ val x) :
    Fin64 (div64M m (f64w wISP) x) ∧
      |val (div64M m (f64w wISP) x) - 1 / √Real.pi / val x| ≤
        26 / 10 / 2 ^ 53 * (1 / √Real.pi / val x) + 2 * η := by
  obtain ⟨hI, hI1⟩ := isp_bounds
  obtain ⟨pf, pe⟩ := isp_spec
  set a := val x with ha
  have ha0 : 0 < a := by linarith only [h]
  set I := 1 / √Real.pi with hId
  have pe' : |val (f64w wISP) - I| ≤ 1 / 2 ^ 54 * I := by
    refine pe.trans ?_
    have := mul_le_mul_of_nonneg_left hI (show (0 : ℝ) ≤ 1 / 2 ^ 54 by positivity)
    refine le_trans (le_of_eq ?_) this
    norm_num
  obtain ⟨p1, p2⟩ := abs_le.1 pe'
  have hC0 : 0 < val (f64w wISP) := by norm_num at p1; linarith only [p1, hI]
  have hC1 : val (f64w wISP) ≤ 2 := by norm_num at p2; linarith only [p2, hI1]
  have hCa : 0 < val (f64w wISP) / a := div_pos hC0 ha0
  have hCa1 : val (f64w wISP) / a ≤ 1 := by
    rw [div_le_one ha0]; linarith only [hC1, h]
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨tf, te⟩ := divM_err m pf fx (by rw [← ha]; exact ha0.ne') (by
    rw [← ha, abs_of_pos hCa]; exact hCa1.trans big)
  rw [← ha, abs_of_pos hCa, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at te
  refine ⟨tf, ?_⟩
  change |val (div64M m (f64w wISP) x) - val (f64w wISP) / a| ≤ _ at te
  have hT0 : 0 < I / a := div_pos (by linarith only [hI]) ha0
  have hCT : |val (f64w wISP) / a - I / a| ≤ 1 / 2 ^ 54 * (I / a) := by
    rw [← sub_div, abs_div, abs_of_pos ha0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right pe' ha0.le
  have h3 := abs_sub_le (val (div64M m (f64w wISP) x)) (val (f64w wISP) / a) (I / a)
  have h4 := (abs_le.1 hCT).2
  norm_num at te hCT h4 ⊢
  linarith only [h3, h4, te, hCT, hT0]

/-- `z = w·P(w)`, the correction of `C/x`, against `S = 1 + r·Q(r)`, `r = 32/x²`. -/
private theorem z_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 26 ≤ val x)
    (h2 : val x ≤ 2 ^ 30) :
    ∃ S : ℝ,
      Fin64 (mul64M m (div64M m (f64w w32) (mul64M m x x))
        (hornerM m (div64M m (f64w w32) (mul64M m x x)) asymQ.tail)) ∧
      |val (mul64M m (div64M m (f64w w32) (mul64M m x x))
        (hornerM m (div64M m (f64w w32) (mul64M m x x)) asymQ.tail)) - (S - 1)| ≤ 1 / 2 ^ 57 ∧
      |val (mul64M m (div64M m (f64w w32) (mul64M m x x))
        (hornerM m (div64M m (f64w w32) (mul64M m x x)) asymQ.tail))| ≤ 1 / 900 ∧
      |S - 1| ≤ 1 / 1000 ∧ |S - √Real.pi * val x * erfcx (val x)| ≤ 1 / 2 ^ 56 := by
  set a := val x with ha
  have ha0 : 0 < a := by linarith only [h1]
  have hs1 : 676 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2; norm_num at this ⊢; exact this
  have hs2 : a ^ 2 ≤ 2 ^ 60 := by
    have := pow_le_pow_left₀ ha0.le h2 2; exact this.trans (by norm_num)
  have hsp : 0 < a ^ 2 := by positivity
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have big : (2 : ℝ) ^ 61 ≤ 2 ^ (1023 : ℤ) := by norm_num
  -- `s = x·x` and `w = 32/s`
  obtain ⟨sf, se⟩ := mulM_err m fx fx (by
    rw [← ha, ← pow_two, abs_of_pos hsp]
    exact hs2.trans (le_trans (by norm_num) big))
  rw [← ha, ← pow_two, abs_of_pos hsp, hu] at se
  change Fin64 (mul64M m x x) at sf
  change |val (mul64M m x x) - a ^ 2| ≤ _ at se
  set s := mul64M m x x with hsd
  have se' : |val s - a ^ 2| ≤ 21 / 10 / 2 ^ 53 * a ^ 2 := by
    have e1 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 10 / 2 ^ 53 * 676 := by norm_num
    have e2 := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ 1 / 10 / 2 ^ 53 by positivity)
    norm_num at se e1 e2 hη ⊢
    linarith only [se, hη, e1, e2]
  have hs3 : 675 ≤ val s := by
    obtain ⟨p1, -⟩ := abs_le.1 se'
    have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 - 21 / 10 / 2 ^ 53)
    norm_num at this p1 ⊢; linarith only [this, p1]
  have hs0 : 0 < val s := by linarith only [hs3]
  obtain ⟨cf, cv⟩ := c32_spec
  set r := 32 / a ^ 2 with hr
  have hr1 : r ≤ 48 / 1000 := by
    rw [hr, div_le_iff₀ hsp]; linarith only [hs1]
  have hr0 : 0 < r := by positivity
  have hq : 32 / val s ≤ 48 / 1000 := by
    rw [div_le_iff₀ hs0]; linarith only [hs3]
  have hq0 : 0 < 32 / val s := by positivity
  have h48 : (48 : ℝ) / 1000 ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  obtain ⟨wf, we⟩ := divM_err m cf sf hs0.ne' (by rw [cv, abs_of_pos hq0]; exact hq.trans h48)
  rw [cv, abs_of_pos hq0, hu] at we
  change Fin64 (div64M m (f64w w32) s) at wf
  change |val (div64M m (f64w w32) s) - 32 / val s| ≤ _ at we
  set w := div64M m (f64w w32) s with hwd
  have hd : |32 / val s - r| ≤ 1 / 2 ^ 53 * (11 / 100) := by
    have e : 32 / val s - r = -(val s - a ^ 2) / a ^ 2 * (32 / val s) := by
      rw [hr]; field_simp; ring
    rw [e, abs_mul, abs_div, abs_neg, abs_of_pos hsp, abs_of_pos hq0]
    have h3 : |val s - a ^ 2| / a ^ 2 ≤ 21 / 10 / 2 ^ 53 := by
      rw [div_le_iff₀ hsp]; exact se'
    exact (mul_le_mul h3 hq hq0.le (by positivity)).trans (by norm_num)
  have hwr : |val w - r| ≤ 1 / 2 ^ 54 := by
    have h3 := abs_sub_le (val w) (32 / val s) r
    have h4 := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have e1 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
    norm_num at h3 h4 we hd e1 hη ⊢
    linarith only [h3, h4, we, hd, e1, hη]
  -- `P`, the tail of the expansion
  set T := asymQ.tail.map dq with hT
  have hcons : asymQ.map dq = 1 :: T := by
    rw [hT]; decide +kernel
  have hwR : |val w| ≤ ((1 / 20 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val w) r
    rw [abs_of_pos hr0] at this
    push_cast
    linarith only [this, hwr, hr1, show (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 by norm_num]
  have hrR : |r| ≤ ((1 / 20 : ℚ) : ℝ) := by
    rw [abs_of_pos hr0]; push_cast; linarith only [hr1]
  obtain ⟨Pf, Pe⟩ := Erf.hornerM_HornerErr m (R := 1 / 20) (by norm_num) (by norm_num) wf hwR
    (forall₂_dq (show asymQ.tail.all isFinW = true by decide +kernel)) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Pe
  have hPb := (Rat.cast_le (K := ℝ)).2
    (show hornerE (1 / 20) (asymQ.tail.map dq) ≤ 1 / 2 ^ 55 by decide +kernel)
  have hL := abs_pv_sub_le (R := 1 / 20) hwR hrR T
  have hL0' := abs_pv_sub_le (R := 1 / 20) (a := r) (b := 0) hrR
    (by rw [abs_zero]; push_cast; norm_num) T
  have hLb := (Rat.cast_le (K := ℝ)).2
    (show pvL (1 / 20) (asymQ.tail.map dq) ≤ 1 / 50 by decide +kernel)
  have hL0 : (0 : ℝ) ≤ (pvL (1 / 20) T : ℚ) := by
    exact_mod_cast (show (0 : ℚ) ≤ pvL (1 / 20) (asymQ.tail.map dq) by decide +kernel)
  have e0 : pv T 0 = -(1 / 64) := by
    have : T.headD 0 = -(1 / 64) := by rw [hT]; decide +kernel
    obtain ⟨c, l, hc⟩ : ∃ c l, T = c :: l := ⟨_, _, rfl⟩
    rw [hc] at this ⊢
    simp only [List.headD_cons] at this
    simp [this]
  push_cast at hPb hLb
  rw [e0, sub_zero, abs_of_pos hr0] at hL0'
  set P := hornerM m w asymQ.tail
  have hTr : |pv T r| ≤ 1 / 60 := by
    have a1 := abs_sub_abs_le_abs_sub (pv T r) (-(1 / 64))
    rw [sub_neg_eq_add, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)] at a1
    rw [sub_neg_eq_add] at hL0'
    have a2 := mul_le_mul hr1 hLb hL0 (by norm_num)
    have a3 : (1 : ℝ) / 64 + 48 / 1000 * (1 / 50) ≤ 1 / 60 := by norm_num
    linarith only [a1, a2, a3, hL0']
  have hPT : |val P - pv T r| ≤ 1 / 2 ^ 54 := by
    have t1 := abs_sub_le (val P) (pv T (val w)) (pv T r)
    have t3 := mul_le_mul hwr hLb hL0 (by positivity)
    have t4 : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 54 * (1 / 50) ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [t1, t3, t4, Pe, hPb, hL]
  have hPa : |val P| ≤ 1 / 50 := by
    have := abs_sub_abs_le_abs_sub (val P) (pv T r)
    have e1 : (1 : ℝ) / 2 ^ 54 + 1 / 60 ≤ 1 / 50 := by norm_num
    linarith only [this, hPT, hTr, e1]
  -- `z = w·P`
  have hwa : |val w| ≤ 49 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val w) r
    rw [abs_of_pos hr0] at this
    linarith only [this, hwr, hr1, show (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 by norm_num]
  have hwP : |val w * val P| ≤ 1 / 1000 := by
    rw [abs_mul]
    exact (mul_le_mul hwa hPa (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨zf, ze⟩ := mulM_err m wf Pf (hwP.trans (le_trans (by norm_num) big))
  rw [hu] at ze
  change Fin64 (mul64M m w P) at zf
  change |val (mul64M m w P) - val w * val P| ≤ _ at ze
  set z := mul64M m w P with hzd
  have hzS : |val z - r * pv T r| ≤ 1 / 2 ^ 57 := by
    have a1 := abs_sub_le (val z) (val w * val P) (r * pv T r)
    have a2 : |val w * val P - r * pv T r| ≤ 3 / 2 ^ 59 := by
      rw [show val w * val P - r * pv T r = (val w - r) * val P + r * (val P - pv T r) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hr0]
      have b1 := mul_le_mul hwr hPa (abs_nonneg _) (by positivity)
      have b2 := mul_le_mul hr1 hPT (abs_nonneg _) (by norm_num)
      refine (add_le_add b1 b2).trans (by norm_num)
    have a3 : |val z - val w * val P| ≤ 1 / 2 ^ 61 := by
      have b1 := mul_le_mul_of_nonneg_left hwP (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have e1 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 70 := by norm_num
      norm_num at b1 ze e1 hη ⊢
      linarith only [b1, ze, e1, hη]
    have e2 : (3 : ℝ) / 2 ^ 59 + 1 / 2 ^ 61 ≤ 1 / 2 ^ 57 := by norm_num
    linarith only [a1, a2, a3, e2]
  have hza : |val z| ≤ 1 / 900 := by
    have a1 := abs_sub_abs_le_abs_sub (val z) (r * pv T r)
    have a2 : |r * pv T r| ≤ 48 / 1000 * (1 / 60) := by
      rw [abs_mul, abs_of_pos hr0]; exact mul_le_mul hr1 hTr (abs_nonneg _) (by norm_num)
    have e1 : (1 : ℝ) / 2 ^ 57 + 48 / 1000 * (1 / 60) ≤ 1 / 900 := by norm_num
    linarith only [a1, a2, hzS, e1]
  -- the series
  have hser := asym_series ha0 (by rw [← hr]; linarith only [hr1])
  rw [← hr, hcons, pv] at hser
  push_cast at hser
  set G := √Real.pi * a * erfcx a with hG
  set S := 1 + r * pv T r with hS
  have hSa : |r * pv T r| ≤ 1 / 1000 := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_mul hr1 hTr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨S1, S2⟩ := abs_le.1 hSa
  have hG1 : 99 / 100 ≤ G := by
    have := (abs_le.1 hser).2
    have e1 : (1 : ℝ) / 2 ^ 56 ≤ 1 / 1000 := by norm_num
    linarith only [this, e1, S1, hS]
  have hSa : |r * pv T r| ≤ 1 / 1000 := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_mul hr1 hTr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e1 : (1 : ℝ) + r * pv T r - 1 = r * pv T r := by ring
  refine ⟨1 + r * pv T r, zf, ?_, hza, ?_, hser⟩
  · rw [e1]; exact hzS
  · rw [e1]; exact hSa

/-- **`26 ≤ x ≤ 2^30`.** -/
theorem asym_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h1 : 26 ≤ val x)
    (h2 : val x ≤ 2 ^ 30) :
    Fin64 (asymCorrM m x) ∧
      |val (asymCorrM m x) - erfcx (val x)| ≤ 79 / 10 / 2 ^ 53 * erfcx (val x) := by
  obtain ⟨tf, te⟩ := t_spec m fx h1
  set a := val x with ha
  have ha0 : 0 < a := by linarith only [h1]
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have big : (2 : ℝ) ^ 61 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨S, zf, hzS, hza, hSa, hser⟩ := z_spec m fx h1 h2
  rw [← ha] at hser
  set s := mul64M m x x with hsd
  set w := div64M m (f64w w32) s with hwd
  set P := hornerM m w asymQ.tail
  set z := mul64M m w P with hzd
  set G := √Real.pi * a * erfcx a with hG
  obtain ⟨S1, S2⟩ := abs_le.1 hSa
  have hG1 : 99 / 100 ≤ G := by
    have := (abs_le.1 hser).2
    have e1 : (1 : ℝ) / 2 ^ 56 ≤ 1 / 1000 := by norm_num
    linarith only [this, e1, S1]
  -- `t`, `t·z`, `t + t·z`
  obtain ⟨hI, hI1⟩ := isp_bounds
  set I := 1 / √Real.pi with hId
  set t := div64M m (f64w wISP) x with htd
  set c := I / a with hc
  have hc0 : 0 < c := div_pos (by linarith only [hI]) ha0
  have hclo : 1 / 2 ^ 31 ≤ c := by
    calc (1 : ℝ) / 2 ^ 31 = 1 / 2 / 2 ^ 30 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hI]) hI ha0 h2
  have hc1 : c ≤ 1 := by rw [hc, div_le_one ha0]; linarith only [hI1, h1]
  have hηc : 2 * η ≤ 1 / 2 ^ 100 * c := by
    refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hclo (by positivity)))
    norm_num
  have htc : |val t - c| ≤ 27 / 10 / 2 ^ 53 * c := by
    refine te.trans ?_
    have e1 := mul_le_mul_of_nonneg_right
      (show (26 : ℝ) / 10 / 2 ^ 53 + 1 / 2 ^ 100 ≤ 27 / 10 / 2 ^ 53 by norm_num) hc0.le
    rw [add_mul] at e1
    linarith only [e1, hηc]
  have hta : |val t| ≤ c * (101 / 100) := by
    have a1 := abs_sub_abs_le_abs_sub (val t) c
    rw [abs_of_pos hc0] at a1
    have a2 := mul_le_mul_of_nonneg_right
      (show (27 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 100 by norm_num) hc0.le
    linarith only [a1, a2, htc]
  have htz : |val t * val z| ≤ c * (12 / 10000) := by
    rw [abs_mul]
    refine (mul_le_mul hta hza (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) hc0.le
  obtain ⟨kf, ke⟩ := mulM_err m tf zf (by
    have := mul_le_mul_of_nonneg_right hc1 (show (0 : ℝ) ≤ 12 / 10000 by norm_num)
    exact htz.trans (le_trans this (le_trans (by norm_num) big)))
  rw [hu] at ke
  change Fin64 (mul64M m t z) at kf
  change |val (mul64M m t z) - val t * val z| ≤ _ at ke
  set k := mul64M m t z with hkd
  have hk : |val k - c * ((S - 1))| ≤ c * (1 / 2 ^ 55) := by
    have a1 := abs_sub_le (val k) (val t * val z) (c * ((S - 1)))
    have a2 : |val t * val z - c * ((S - 1))| ≤ c * (1 / 2 ^ 56) := by
      rw [show val t * val z - c * ((S - 1)) = (val t - c) * val z + c * (val z - (S - 1)) by
        ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hc0]
      have b1 := mul_le_mul htc hza (abs_nonneg _) (by positivity)
      have b2 := mul_le_mul_of_nonneg_left hzS hc0.le
      have b3 := mul_le_mul_of_nonneg_left
        (show (27 : ℝ) / 10 / 2 ^ 53 * (1 / 900) + 1 / 2 ^ 57 ≤ 1 / 2 ^ 56 by norm_num) hc0.le
      linarith only [b1, b2, b3]
    have a3 : |val k - val t * val z| ≤ c * (1 / 2 ^ 57) := by
      refine ke.trans ?_
      have b1 := mul_le_mul_of_nonneg_left htz (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
      have b3 := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) / 2 ^ 52 * (12 / 10000) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 57 by norm_num) hc0.le
      linarith only [b1, b3, hηc]
    have a4 := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ^ 57 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 55 by norm_num) hc0.le
    linarith only [a1, a2, a3, a4]
  have htk : |val t + val k - c * S| ≤ c * (30 / 10 / 2 ^ 53) := by
    rw [show val t + val k - c * S = (val t - c) + (val k - c * ((S - 1))) by ring]
    refine (abs_add_le _ _).trans ?_
    have a4 := mul_le_mul_of_nonneg_left
      (show (27 : ℝ) / 10 / 2 ^ 53 + 1 / 2 ^ 55 ≤ 30 / 10 / 2 ^ 53 by norm_num) hc0.le
    linarith only [htc, hk, a4]
  have hcS : c * (999 / 1000) ≤ c * S ∧ c * S ≤ c * (1001 / 1000) :=
    ⟨mul_le_mul_of_nonneg_left (by linarith only [S1]) hc0.le,
      mul_le_mul_of_nonneg_left (by linarith only [S2]) hc0.le⟩
  have htka : |val t + val k| ≤ c * (101 / 100) := by
    have a1 := abs_sub_abs_le_abs_sub (val t + val k) (c * S)
    rw [abs_of_pos (lt_of_lt_of_le (mul_pos hc0 (by norm_num)) hcS.1)] at a1
    have a2 := mul_le_mul_of_nonneg_left
      (show (30 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 1000 by norm_num) hc0.le
    linarith only [a1, a2, htk, hcS.2, hc0]
  obtain ⟨yf, ye⟩ := addM_err m tf kf (by
    have := mul_le_mul_of_nonneg_right hc1 (show (0 : ℝ) ≤ 101 / 100 by norm_num)
    exact htka.trans (le_trans this (le_trans (by norm_num) big)))
  rw [hu] at ye
  change Fin64 (add64M m t k) at yf
  change |val (add64M m t k) - (val t + val k)| ≤ _ at ye
  have e : asymCorrM m x = add64M m t k := by
    rw [hkd, hzd, hwd, hsd, htd]; rfl
  rw [e]
  refine ⟨yf, ?_⟩
  have eV : erfcx a = c * G := by rw [hc, hId, hG]; field_simp
  have hy : |val (add64M m t k) - c * S| ≤ c * (51 / 10 / 2 ^ 53) := by
    have a1 := abs_sub_le (val (add64M m t k)) (val t + val k) (c * S)
    have b1 := mul_le_mul_of_nonneg_left htka (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have b3 := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ^ 52 * (101 / 100) + 1 / 2 ^ 100 + 30 / 10 / 2 ^ 53 ≤ 51 / 10 / 2 ^ 53 by
        norm_num) hc0.le
    linarith only [a1, b1, b3, ye, htk, hηc]
  have hSG : |c * S - c * G| ≤ c * (1 / 2 ^ 56) := by
    rw [← mul_sub, abs_mul, abs_of_pos hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    exact hser
  rw [eV]
  have a1 := abs_sub_le (val (add64M m t k)) (c * S) (c * G)
  have a2 := mul_le_mul_of_nonneg_left
    (show (51 : ℝ) / 10 / 2 ^ 53 + 1 / 2 ^ 56 ≤ 79 / 10 / 2 ^ 53 * (99 / 100) by norm_num) hc0.le
  have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG1 hc0.le)
    (show (0 : ℝ) ≤ 79 / 10 / 2 ^ 53 by positivity)
  linarith only [a1, a2, a3, hy, hSG]

/-- **`2^30 ≤ x`.** -/
theorem far_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h : 2 ^ 30 ≤ val x) :
    Fin64 (div64M m (f64w wISP) x) ∧
      |val (div64M m (f64w wISP) x) - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x)) := by
  obtain ⟨tf, te⟩ := t_spec m fx (le_trans (by norm_num) h)
  refine ⟨tf, ?_⟩
  obtain ⟨hI, hI1⟩ := isp_bounds
  set a := val x with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) h
  set I := 1 / √Real.pi with hId
  set t := val (div64M m (f64w wISP) x)
  have hT0 : 0 < I / a := div_pos (by linarith only [hI]) ha0
  have s1 := sum_erfcxTerm_le ha0 1
  have s2 := le_sum_erfcxTerm ha0 0
  have e1 : ∑ k ∈ Finset.range (2 * 1), erfcxTerm a k = 1 - 1 / 2 / a ^ 2 := by
    simp [Finset.sum_range_succ, erfcxTerm]; ring
  have e2 : ∑ k ∈ Finset.range (2 * 0 + 1), erfcxTerm a k = 1 := by
    simp [erfcxTerm]
  rw [e1] at s1
  rw [e2] at s2
  have ha2 : 1 / 2 / a ^ 2 ≤ 1 / 2 ^ 61 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    calc 1 / 2 / a ^ 2 ≤ 1 / 2 / (2 ^ 30) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      _ ≤ _ := by norm_num
  have e : I / a * (√Real.pi * a * erfcx a) = erfcx a := by rw [hId]; field_simp
  have k1 := mul_le_mul_of_nonneg_left s2 hT0.le
  have k2 := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 61 ≤ √Real.pi * a * erfcx a by
    linarith only [s1, ha2]) hT0.le
  rw [e] at k1 k2
  have hGT : |I / a - erfcx a| ≤ 1 / 2 ^ 61 * (I / a) := by
    rw [abs_le]; norm_num at k2 ⊢; constructor <;> linarith only [k1, k2, hT0]
  have hF := erfcx_pos a
  have u1 := ulp_ge (erfcx a)
  rw [abs_of_pos hF, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have u2 := ulp64_ge_min (erfcx a)
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by
    rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = -1075 + 1 by norm_num,
      zpow_add₀ (by norm_num)]; ring
  rw [← hη] at u2
  have hη0 : 0 ≤ η := by positivity
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  have hTF : I / a ≤ 101 / 100 * erfcx a := by
    norm_num at k2; linarith only [k2, hT0]
  have t1 := abs_sub_le t (I / a) (erfcx a)
  generalize η = y at *
  generalize I / a = c at *
  norm_num at te hGT u1 ⊢
  linarith only [te, hGT, hTF, t1, u1, u2, hη0, hF, hT0]

end Mathri.Special.Erfcx.F64.P3.NoFma
