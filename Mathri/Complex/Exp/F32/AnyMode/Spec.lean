/-
`cexpf_pe0` for the directed modes keeps the promise of round-to-nearest.
-/
module

public import Mathri.Complex.Exp.F32.AnyMode.Fn
public import Mathri.Complex.Exp.Spec
import Mathri.Complex.Sinh.F32.AnyMode.Spec
import Mathri.Complex.Sinh.Rel
import Mathri.Complex.Exp.Special
import Mathri.F32.InTiny
import Mathri.F32.RoundUlp
import Mathri.Complex.NonFinite
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Exp

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF extM)
open Mathri.Complex.Sinh (Zero32 Zero64 sc_ne evM gsin gcos cutF cutF_spec)

private theorem nan_ne {x : Binary32} (hx : NaN32 x) :
    ¬ F32.Fin32 x ∧ x ≠ F32.ninf32 ∧ x ≠ F32.inf32 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F32.not_nan_of_fin h
    unfold NaN32 at hx; rw [hx] at this; exact absurd this (by decide)
  · rintro rfl; revert hx; unfold NaN32; decide
  · rintro rfl; revert hx; unfold NaN32; decide

/-- A nonzero binary32 is at least the least subnormal. -/
private theorem val_lower32 {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
  obtain ⟨m, e, hx, -, he⟩ := F32.onGrid_val hy
  rw [hx] at h ⊢
  have hm : m ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 1 * 2 ^ e := by
        rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) he
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Below the normal range, a value close to `v` is close to any `r` between `0` and `v`. -/
private theorem close32_tiny {a : Binary32} {v r : ℝ} (h : Close32 a v 0)
    (hv : |v| < (2 : ℝ) ^ (-160 : ℤ)) (hr : |r| ≤ |v|) (hs : 0 < v * r) : Close32 a r 0 := by
  have hv0 : v ≠ 0 := by rintro rfl; rw [zero_mul] at hs; exact lt_irrefl 0 hs
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact lt_irrefl 0 hs
  have hv1 : |v| < 2 ^ (-149 : ℤ) := hv.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have huv : F32.ulp v ≤ 2 ^ (-149 : ℤ) := F32.ulp_le_pow (E := -126) hv0
    (hv1.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))) le_rfl
  have hur : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp r := by
    obtain ⟨c, hc, e, -⟩ := F32.ulp_spec r
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) hc
  unfold Close32 at h ⊢
  rw [zpow_zero, one_mul] at h ⊢
  rcases h with ⟨hf, hd⟩ | ⟨-, hbig⟩
  swap
  · have : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have m1 : (2 : ℝ) ≤ max32 := by unfold max32; norm_num
    linarith only [hbig, huv, hv1, this, m1]
  refine .inl ⟨hf, le_trans ?_ hur⟩
  have hd1 := hd.trans huv
  have ha : F32.val a = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val a| := by
    by_cases h0 : F32.val a = 0
    · exact .inl h0
    · exact .inr (val_lower32 hf h0)
  have hlt : |F32.val a| < 2 * 2 ^ (-149 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (F32.val a) v
    linarith only [this, hd1, hv1]
  set μ := (2 : ℝ) ^ (-149 : ℤ)
  have hd2 := abs_le.1 hd1
  rcases lt_or_gt_of_ne hv0 with h | h
  · have hr1 : r < 0 := by
      by_contra c
      exact absurd hs (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h.le (not_lt.1 c)))
    rw [abs_of_neg h] at hr hv1
    rw [abs_of_neg hr1] at hr
    have hneg : F32.val a ≤ 0 := by
      by_contra c
      rcases ha with a0 | a1
      · exact c a0.le
      · rw [abs_of_pos (not_le.1 c)] at a1
        linarith only [a1, hd2.2, h]
    rcases ha with a0 | a1
    · rw [a0, zero_sub, abs_neg, abs_of_neg hr1]; linarith only [hr, hv1]
    · rw [abs_of_nonpos hneg] at a1 hlt
      -- `a` is `-μ`: the only multiple of `μ` in range
      have : F32.val a = -μ := by
        obtain ⟨m, e, hx, -, he⟩ := F32.onGrid_val hf
        have hk : F32.val a = ((m * 2 ^ (e + 149).toNat : ℤ) : ℝ) * μ := by
          have ee : (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 149).toNat * μ := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
            congr 1; omega
          rw [hx, ee]; push_cast; ring
        set k : ℤ := m * 2 ^ (e + 149).toNat
        have μ0 : 0 < μ := by positivity
        rw [hk] at a1 hlt ⊢
        have k1 : (k : ℝ) ≤ -1 := by
          by_contra c
          have : (-1 : ℤ) < k := by exact_mod_cast not_le.1 c
          have k0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
          have := mul_nonneg k0 μ0.le
          linarith only [this, a1, μ0]
        have k2 : (-2 : ℝ) < (k : ℝ) := by
          by_contra c
          have := mul_le_mul_of_nonneg_right (not_lt.1 c) μ0.le
          linarith only [this, hlt]
        have i1 : k ≤ -1 := by exact_mod_cast k1
        have i2 : -2 < k := by exact_mod_cast k2
        have : k = -1 := by omega
        rw [this]; push_cast; ring
      rw [this, abs_le]
      constructor <;> linarith only [hr, hv1, hr1]
  · have hr1 : 0 < r := by
      by_contra c
      exact absurd hs (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h.le (not_lt.1 c)))
    rw [abs_of_pos h] at hr hv1
    rw [abs_of_pos hr1] at hr
    have hpos : 0 ≤ F32.val a := by
      by_contra c
      rcases ha with a0 | a1
      · exact c a0.ge
      · rw [abs_of_neg (not_le.1 c)] at a1
        linarith only [a1, hd2.1, h]
    rcases ha with a0 | a1
    · rw [a0, zero_sub, abs_neg, abs_of_pos hr1]; linarith only [hr, hv1]
    · rw [abs_of_nonneg hpos] at a1 hlt
      have : F32.val a = μ := by
        obtain ⟨m, e, hx, -, he⟩ := F32.onGrid_val hf
        have hk : F32.val a = ((m * 2 ^ (e + 149).toNat : ℤ) : ℝ) * μ := by
          have ee : (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 149).toNat * μ := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
            congr 1; omega
          rw [hx, ee]; push_cast; ring
        set k : ℤ := m * 2 ^ (e + 149).toNat
        have μ0 : 0 < μ := by positivity
        rw [hk] at a1 hlt ⊢
        have k1 : (1 : ℝ) ≤ (k : ℝ) := by
          by_contra c
          have : k < 1 := by exact_mod_cast not_le.1 c
          have k0 : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          have := mul_nonpos_of_nonpos_of_nonneg k0 μ0.le
          linarith only [this, a1, μ0]
        have k2 : (k : ℝ) < 2 := by
          by_contra c
          have := mul_le_mul_of_nonneg_right (not_lt.1 c) μ0.le
          linarith only [this, hlt]
        have i1 : 1 ≤ k := by exact_mod_cast k1
        have i2 : k < 2 := by exact_mod_cast k2
        have : k = 1 := by omega
        rw [this]; push_cast; ring
      rw [this, abs_le]
      constructor <;> linarith only [hr, hv1, hr1]

variable (R : RealsM) {m : Mode} (hm : m.Dir)
include hm

omit hm in
private theorem one_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `exp` at the cut argument. -/
private theorem e_t {x : Binary32} (hx : F32.Fin32 x) :
    Rel (expV m R.exp (cutF (extF x))) (Real.exp (val (cutF (extF x)))) ud := by
  obtain ⟨f, h, -⟩ := cutF_spec (F64.ext_spec hx).1
  unfold expV
  split_ifs with z
  · obtain ⟨o1, o2⟩ := one_spec
    refine ⟨o1, ?_⟩
    rw [z.2, Real.exp_zero, o2, sub_self, abs_zero, ud_eq]
    norm_num
  have h2 := abs_le.1 h
  have lg : (708 : ℝ) < 1024 * Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  refine (R.exp_ok m hm _ f (by linarith only [h2.2, lg])).rel ?_
  rw [abs_of_pos (Real.exp_pos _)]
  have hb : Real.exp (-val (cutF (extF x))) ≤ 2 ^ 289 :=
    exp_le_two_pow 289 (by push_cast; linarith only [h2.1])
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)] at hb
  refine le_trans ?_ hb
  rw [← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One part: `G` is `sin y` or `cos y`, not 0. -/
private theorem part {x : Binary32} {gb : Binary64} {G : ℝ} (hx : F32.Fin32 x)
    (hgb : Rel gb G ud) (hG1 : |G| ≤ 1) (hG : (2 : ℝ) ^ (-150 : ℤ) ≤ |G|) :
    Close32 (near32M m (dirM m) (ExecFloat.Binary.mul (expV m R.exp (cutF (extF x))) gb m))
      (Real.exp (F32.val x) * G) 0 := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨-, f2, f3⟩ := cutF_spec fx
  have he := e_t R hm hx
  rw [vx] at f3
  set t := val (cutF (extF x))
  have t2 := abs_le.1 f2
  have hG0 : G ≠ 0 := by
    rintro rfl; rw [abs_zero] at hG; exact absurd hG (not_le.2 (by positivity))
  have hup : Real.exp t ≤ 2 ^ 289 := exp_le_two_pow 289 (by push_cast; linarith only [t2.2])
  have hlo : (2 : ℝ) ^ (-289 : ℤ) ≤ Real.exp t := by
    have hb : Real.exp (-t) ≤ 2 ^ 289 := exp_le_two_pow 289 (by push_cast; linarith only [t2.1])
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), ← zpow_natCast,
      ← zpow_neg] at hb
    exact hb
  have hvlo : (2 : ℝ) ^ (-439 : ℤ) ≤ |Real.exp t * G| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc (2 : ℝ) ^ (-439 : ℤ) = 2 ^ (-289 : ℤ) * 2 ^ (-150 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul hlo hG (by positivity) (Real.exp_pos _).le
  have hvup : |Real.exp t * G| ≤ 2 ^ (400 : ℤ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp t * |G| ≤ 2 ^ 289 * 1 := mul_le_mul hup hG1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by
          rw [mul_one, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hw := relM_mul m he hgb
    (.inr ⟨(zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hvlo, hvup⟩)
  have h500 : (2 : ℝ) ^ (-500 : ℤ) ≤ |Real.exp t * G| :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hvlo
  have hc := near32_close hm hw (.inr h500)
  rcases f3 with h | ⟨h1, h2, h3⟩
  · rw [← h]; exact hc
  have hsign : 0 < Real.exp t * G * (Real.exp (F32.val x) * G) := by
    have := mul_pos (mul_pos (Real.exp_pos t) (Real.exp_pos (F32.val x))) (mul_self_pos.2 hG0)
    linarith only [this]
  rcases le_or_gt 0 t with ht | ht
  · have e200 : t = 200 := by rwa [abs_of_nonneg ht] at h1
    have hX : 200 ≤ F32.val x := by
      rcases le_or_gt 0 (F32.val x) with c | c
      · rw [abs_of_nonneg c] at h2; exact h2.le
      · rw [e200] at h3
        exact absurd h3 (not_lt.2 (by linarith only [c]))
    have hbig : (2 : ℝ) ^ 288 ≤ Real.exp t := by
      rw [e200]; exact two_pow_le_exp 288 (by norm_num)
    refine near32_big (v := Real.exp t * G) (hw.mono (by norm_num)) ?_ ?_ hsign
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc (2 : ℝ) ^ 130 ≤ 2 ^ 288 * 2 ^ (-150 : ℤ) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul hbig hG (by positivity) (Real.exp_pos _).le
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (e200 ▸ hX)) (abs_nonneg _)
  · have e200 : t = -200 := by
      rw [abs_of_neg ht] at h1; linarith only [h1]
    have hX : F32.val x ≤ -200 := by
      rcases le_or_gt 0 (F32.val x) with c | c
      · rw [e200] at h3
        exact absurd h3 (not_lt.2 (by linarith only [c]))
      · rw [abs_of_neg c] at h2; linarith only [h2]
    have hsmall : Real.exp t ≤ 1 / 2 ^ 200 := by
      rw [e200]
      have := two_pow_le_exp 200 (a := 200) (by norm_num)
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) this
    refine close32_tiny hc ?_ ?_ hsign
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp t * |G| ≤ 1 / 2 ^ 200 * 1 :=
            mul_le_mul hsmall hG1 (abs_nonneg _) (by positivity)
        _ < _ := by norm_num
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (e200 ▸ hX)) (abs_nonneg _)

private theorem s_t {y : Binary32} (hy : F32.Fin32 y) :
    Rel ((gsin R).runM m (extF y)) (Real.sin (F32.val y)) ud := by
  have := rel_gsin (n := "mathri_c_gsin") hm (F64.ext_spec hy).1 R.sin_ok
  rwa [(F64.ext_spec hy).2] at this

private theorem c_t {y : Binary32} (hy : F32.Fin32 y) :
    Rel ((gcos R).runM m (extF y)) (Real.cos (F32.val y)) ud := by
  have := rel_gcos (n := "mathri_c_gcos") hm (F64.ext_spec hy).1 R.cos_ok
  rwa [(F64.ext_spec hy).2] at this

omit hm in
private theorem sin_lo {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.sin (F32.val y)| := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := sin_lower64 f (e := -149) (by norm_num) (by rw [v]; exact val_lower32 hy h)
  rwa [v] at this

omit hm in
private theorem cos_lo {y : Binary32} (hy : F32.Fin32 y) :
    (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.cos (F32.val y)| := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := cos_lower64 f
  rw [v] at this
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans this

omit hm in
private theorem sin_ne {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    Real.sin (F32.val y) ≠ 0 := by
  intro h0
  have := sin_lo hy h
  rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

omit hm in
private theorem cos_ne {y : Binary32} (hy : F32.Fin32 y) : Real.cos (F32.val y) ≠ 0 := by
  intro h0
  have := cos_lo hy
  rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

omit hm in
open Classical in
private theorem main_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (cexpfAlt R).runM m x y = (near32M m (dirM m)
      (ExecFloat.Binary.mul (expV m R.exp (cutF (extF x))) ((gcos R).runM m (extF y)) m),
      if Zero32 y then y else near32M m (dirM m)
        (ExecFloat.Binary.mul (expV m R.exp (cutF (extF x))) ((gsin R).runM m (extF y)) m)) :=
  (Sinh.shellE_finM m x y _ _ _ hx hy).trans (mainA_ev m x y _ _ _ hx hy)

omit hm in
private theorem special_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (cexpfAlt R).runM m x y = evM m x y (F32.PE0.specialE (gsin R) (gcos R)) :=
  Sinh.shellE_notM m x y _ _ _ h

open Classical in
theorem cexpfAlt_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((cexpfAlt R).runM m x y) (Complex.exp (c32 (x, y))) 0 := by
  obtain ⟨p1, p2⟩ := cexp_parts (F32.val x) (F32.val y)
  rw [main_run R hx hy]
  unfold CClose32 c32
  rw [p1, p2]
  refine ⟨part R hm hx (c_t R hm hy) (Real.abs_cos_le_one _) (cos_lo hy), ?_⟩
  dsimp only
  split_ifs with h
  · rw [h.2, Real.sin_zero, mul_zero]
    refine .inl ⟨hy, ?_⟩
    rw [h.2, sub_zero, abs_zero, zpow_zero, one_mul]
    exact ulp32_nonneg _
  · exact part R hm hx (s_t R hm hy) (Real.abs_sin_le_one _)
      (sin_lo hy fun h0 => h ⟨hy, h0⟩)

open Classical in
theorem cexpfAlt_ends : CexpEnds32 ((cexpfAlt R).runM m) := by
  have fin := fun (x y : Binary32) (hy : F32.Fin32 y) =>
    special_fin m x y (gsin R) (gcos R) hy
  have nf := fun (x y : Binary32) (hy : ¬ F32.Fin32 y) =>
    special_nf m x y (gsin R) (gcos R) hy
  have inf : ∀ y, F32.Fin32 y → ∀ x, x = F32.inf32 ∨ x = F32.ninf32 → (cexpfAlt R).runM m x y =
      (if x = F32.ninf32 then zeroOf32 (Real.cos (F32.val y)) else infOf32 (Real.cos (F32.val y)),
        if Zero32 y then y else if x = F32.ninf32 then zeroOf32 (Real.sin (F32.val y))
          else infOf32 (Real.sin (F32.val y))) := fun y hy x hx => by
    have nx : ¬ F32.Fin32 x := by rcases hx with rfl | rfl <;> decide
    exact (special_run R fun h => nx h.1).trans
      ((fin x y hy).1 hx (cos_ne hy) (sin_ne hy) (c_t R hm hy) (s_t R hm hy))
  have nan : ∀ x y, NaN32 x → F32.Fin32 y →
      (cexpfAlt R).runM m x y = (x, if Zero32 y then y else x) := fun x y hx hy =>
    (special_run R fun h => (nan_ne hx).1 h.1).trans ((fin x y hy).2 hx)
  have ynf : ∀ x y, ¬ F32.Fin32 y → (cexpfAlt R).runM m x y =
      if x = F32.ninf32 then (F32.zero32, F32.zero32)
      else (if F32.Fin32 x then y - y else x, y - y) := fun x y hy =>
    (special_run R fun h => hy h.2).trans (nf x y hy)
  have inf' : F32.inf32 ≠ F32.ninf32 := by decide
  refine ⟨fun x y hx h0 hy h1 => ?_, fun x y hy h => ?_, fun y hy => ?_, fun y hy h => ?_,
    fun y hy => ⟨fun x hx => ?_, ?_, ?_, ?_⟩, fun x y hx => ?_⟩
  · rw [main_run R hx hy]
    obtain ⟨fx, vx⟩ := F64.ext_spec hx
    have zy : Zero32 y := ⟨hy, h1⟩
    have t0 : Zero64 (cutF (extF x)) := by
      obtain ⟨f, -, h⟩ := cutF_spec fx
      rw [vx, h0] at h
      refine ⟨f, ?_⟩
      rcases h with h | ⟨-, h, -⟩
      · exact h
      · rw [abs_zero] at h; exact absurd h (by norm_num)
    have e1 : expV m R.exp (cutF (extF x)) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
      unfold expV; exact ite_eq_left t0
    have c1 : (gcos R).runM m (extF y) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
      show (gEven _ _).runM m (extF y) = _
      rw [gEven_runM, ite_eq_left]
      obtain ⟨fy, vy⟩ := F64.ext_spec hy
      by_contra c
      have := (tiny_iff fy).2 c
      rw [vy, h1, abs_zero] at this
      exact absurd this (not_le.2 (by positivity))
    have one : F32.Fin32 (near32M m (dirM m) (ExecFloat.Binary.mul
          (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
          (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m)) ∧
        near32M m (dirM m) (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
          (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m) =
          ExecFloat.Binary.ofNatBits 0x3f800000 := by
      rcases hm with rfl | rfl | rfl <;> decide +kernel
    rw [e1, c1]
    refine ⟨one.1, ?_⟩
    rw [one.2, F32.one32_spec.2]
  · have zy : Zero32 y := ⟨hy, h⟩
    by_cases hx : F32.Fin32 x
    · rw [main_run R hx hy]
      exact ite_eq_left zy
    rcases inf_or_nan32 hx with hx | hx
    · rw [inf y hy x hx]; exact ite_eq_left zy
    · rw [nan x y hx hy]; exact ite_eq_left zy
  · rw [inf y hy _ (.inl rfl), inf y hy _ (.inr rfl)]
    exact ⟨by simp only [inf', ite_false], by simp only [ite_true]⟩
  · have zy : ¬ Zero32 y := fun h' => h h'.2
    rw [inf y hy _ (.inl rfl), inf y hy _ (.inr rfl)]
    exact ⟨by simp only [zy, inf', ite_false], by simp only [zy, ite_false, ite_true]⟩
  · have n1 : x ≠ F32.ninf32 := by rintro rfl; revert hx; decide
    rw [ynf x y hy, ite_eq_right n1, ite_eq_left hx]
    exact ⟨nan_self_sub32 hy, nan_self_sub32 hy⟩
  · rw [ynf _ y hy, ite_eq_right inf', ite_eq_right (show ¬ F32.Fin32 F32.inf32 by decide)]
  · rw [ynf _ y hy, ite_eq_right inf']; exact nan_self_sub32 hy
  · rw [ynf _ y hy]; exact ite_eq_left rfl
  · by_cases hy : F32.Fin32 y
    · rw [nan x y hx hy]
      exact ⟨hx, fun h => by
        have zy : ¬ Zero32 y := fun h' => h ⟨h'.1, h'.2⟩
        show NaN32 (if Zero32 y then y else x)
        rw [ite_eq_right zy]; exact hx⟩
    · have n1 : x ≠ F32.ninf32 := (nan_ne hx).2.1
      rw [ynf x y hy, ite_eq_right n1, ite_eq_right (nan_ne hx).1]
      exact ⟨hx, fun _ => nan_self_sub32 hy⟩

theorem cexpfAlt_sound : CexpSpec32 ((cexpfAlt R).runM m) 0 :=
  ⟨fun _ _ hx hy => cexpfAlt_close R hm hx hy, cexpfAlt_ends R hm⟩

end Mathri.Complex.Exp
