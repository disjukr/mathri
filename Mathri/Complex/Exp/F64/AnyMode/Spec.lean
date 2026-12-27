/-
`cexp_pe3` for the directed modes keeps the promise of round-to-nearest, together with the program of
round-to-nearest, which the C keeps for `709 < |x| ≤ 1500`.
-/
module

public import Mathri.Complex.Exp.Spec
public import Mathri.Complex.Exp.F64.AnyMode.Fn
public import Mathri.Complex.Sinh.F64.AnyMode.Spec
import Mathri.Complex.Exp.Special
import Mathri.Complex.Sinh.F32.Ends
import Mathri.Complex.Sinh.F64.Ends
import Mathri.Complex.NonFinite
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Complex.Exp

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)
open Mathri.Complex.Sinh (Zero64 ovfE infV evD ite_evD shellD_fin shellD_not env64 c709 gsin gcos)
open Classical

private theorem ud0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num
private theorem ud1 : ud < 1 := by rw [ud_eq]; norm_num

/-- `e^x·G` in any mode, for a faithful `e^x`, subnormal or not. -/
theorem closeM_exp (m : Mode) {a b : Binary64} {X G : ℝ} (fa : Fin64 a) (hX : 0 < X)
    (hX1 : X ≤ 15 * 2 ^ (1019 : ℤ)) (ha : |val a - X| ≤ F64.ulp X) (hb : Rel b G ud) (hG : |G| ≤ 1) :
    F64.Close64 (ExecFloat.Binary.mul a b m) (X * G) 3 := by
  have hg1 : |val b| ≤ (1 + ud) * |G| := by
    have := abs_sub_abs_le_abs_sub (val b) G
    linarith only [this, hb.2]
  have hXG : |X * G| = X * |G| := by rw [abs_mul, abs_of_pos hX]
  have split : |val a * val b - X * G| ≤ |val a - X| * ((1 + ud) * |G|) + X * (ud * |G|) := by
    have e : val a * val b - X * G = (val a - X) * val b + X * (val b - G) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
    · rw [abs_mul, abs_of_pos hX]; exact mul_le_mul_of_nonneg_left hb.2 hX.le
  have hu := ud0
  have hG0 := abs_nonneg G
  have hdd : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
  have hu' : 2 * F64.u = ud := by unfold F64.u ud; norm_num
  have he' : 2 * F64.η = 2 ^ (-1074 : ℤ) := by
    unfold F64.η
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have hudv : ud ≤ 1 / 16 := by rw [ud_eq]; norm_num
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) X with hn | hs
  · have hr : |val a - X| ≤ ud * X := by
      have := ulp_le_rel (v := X) (by rwa [abs_of_pos hX])
      rw [abs_of_pos hX] at this
      exact ha.trans this
    have t : |val a * val b - X * G| ≤ (2 * ud + ud * ud) * |X * G| := by
      refine split.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith only [hu]) hG0)) le_rfl) ?_)
      rw [hXG]; ring
    have hk : 2 * ud + ud * ud ≤ 1 / 4 := by rw [ud_eq]; norm_num
    have hle : |val a * val b| ≤ (1 + (2 * ud + ud * ud)) * |X * G| := by
      have := abs_sub_abs_le_abs_sub (val a * val b) (X * G)
      linarith only [this, t]
    have hb' : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
      have h1 : |X * G| ≤ 15 * 2 ^ (1019 : ℤ) := by
        rw [hXG]; exact (mul_le_of_le_one_right hX.le hG).trans hX1
      refine hle.trans ((mul_le_mul (show 1 + (2 * ud + ud * ud) ≤ 17 / 16 by
        rw [ud_eq]; norm_num) h1 (abs_nonneg _) (by norm_num)).trans ?_)
      rw [show (1023 : ℤ) = 4 + 1019 by norm_num, zpow_add₀ (by norm_num)]
      have : (0 : ℝ) ≤ 2 ^ (1019 : ℤ) := by positivity
      generalize (2 : ℝ) ^ (1019 : ℤ) = M at this ⊢
      norm_num
      linarith only [this]
    obtain ⟨f, e⟩ := F64.mulM_err m fa hb.1 hb'
    rw [hu', he'] at e
    refine close64_of_rel f (k := 2 * ud + ud * ud + ud * (1 + (2 * ud + ud * ud))) (j := 1)
      ?_ zero_le_one ?_ ?_
    · rw [ud_eq]; norm_num
    · have h2 := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (X * G)
      have h3 := mul_le_mul_of_nonneg_left hle hu
      have e1 : (2 * ud + ud * ud + ud * (1 + (2 * ud + ud * ud))) * |X * G| =
          (2 * ud + ud * ud) * |X * G| + ud * ((1 + (2 * ud + ud * ud)) * |X * G|) := by ring
      rw [e1, one_mul]
      linarith only [h2, h3, t, e]
    · rw [ud_eq]; norm_num
  · have hr : |val a - X| ≤ 2 ^ (-1074 : ℤ) := by
      refine ha.trans (F64.ulp_le_of_lt hX.ne' (E := -1021) le_rfl ?_)
      rw [abs_of_pos hX]
      exact hs.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
    have hXu : X * ud ≤ 2 ^ (-1074 : ℤ) := by
      refine (mul_le_mul_of_nonneg_right hs.le hu).trans (le_of_eq ?_)
      unfold ud
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have t : |val a * val b - X * G| ≤ 3 * 2 ^ (-1074 : ℤ) := by
      have h1 := mul_le_mul hr (mul_le_mul_of_nonneg_left hG (show 0 ≤ 1 + ud by linarith only [hu]))
        (mul_nonneg (by linarith only [hu]) hG0) hdd
      have h2 : X * (ud * |G|) ≤ 2 ^ (-1074 : ℤ) := by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_right (mul_nonneg hX.le hu) hG).trans hXu
      have h3 := mul_le_mul_of_nonneg_left hudv hdd
      generalize (2 : ℝ) ^ (-1074 : ℤ) = q at h1 h2 h3 hdd ⊢
      generalize ud = u0 at h1 h2 h3 split ⊢
      linarith only [split, h1, h2, h3, hdd]
    have hXG1 : |X * G| ≤ 2 ^ (-1022 : ℤ) := by
      rw [hXG]; exact (mul_le_of_le_one_right hX.le hG).trans hs.le
    have hle : |val a * val b| ≤ 2 ^ (-1022 : ℤ) * 2 := by
      have := abs_sub_abs_le_abs_sub (val a * val b) (X * G)
      have h3 : 3 * (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1022 : ℤ) := by
        refine le_trans (mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num) hdd) ?_
        rw [← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [this, t, h3, hXG1]
    have hb' : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
      refine hle.trans ?_
      rw [← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, e⟩ := F64.mulM_err m fa hb.1 hb'
    rw [hu', he'] at e
    have h4 : ud * |val a * val b| ≤ 2 * 2 ^ (-1074 : ℤ) := by
      refine (mul_le_mul_of_nonneg_left hle hu).trans (le_of_eq ?_)
      unfold ud
      rw [← mul_assoc, ← zpow_add₀ (by norm_num), show (-52 : ℤ) + -1022 = -1074 by norm_num]
      ring
    refine close64_of_rel f (k := 0) (j := 6) le_rfl (by norm_num) ?_ (by norm_num)
    have h2 := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (X * G)
    rw [zero_mul, zero_add]
    generalize (2 : ℝ) ^ (-1074 : ℤ) = q at h2 e h4 t ⊢
    linarith only [h2, e, h4, t]

/-! ## Finite arguments -/

private theorem exp709 {x : ℝ} (h : x ≤ 709) : Real.exp x ≤ 15 * 2 ^ (1019 : ℤ) := by
  have h1 : Real.exp 709 * Real.exp (89 / 1000) ≤ 2 ^ 1023 := by
    rw [← Real.exp_add]; exact exp_le_two_pow 1023 (by norm_num)
  have h2 := Real.add_one_le_exp (89 / 1000 : ℝ)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 709).le
  refine (Real.exp_le_exp.2 h).trans ?_
  have h4 : (2 : ℝ) ^ 1023 = 16 * 2 ^ (1019 : ℤ) := by
    rw [show (1019 : ℤ) = ((1019 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
  have h5 : (0 : ℝ) ≤ 2 ^ (1019 : ℤ) := by positivity
  rw [h4] at h1
  generalize (2 : ℝ) ^ (1019 : ℤ) = M at h1 h5 ⊢
  linarith only [h1, h3, h5]

section

variable (R : RealsM) {m : Mode} (hm : m.Dir) {x y : Binary64}

private theorem c709_spec : Fin64 c709 ∧ val c709 = 709 := by
  have := F64.of_decodes (w := 0x4086280000000000) (q := 709) (by decide +kernel)
  exact ⟨this.1, by rw [c709, this.2]; norm_num⟩

private theorem one_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

include hm

private theorem rel_s (hy : Fin64 y) : Rel ((gsin R).runM m y) (Real.sin (val y)) ud :=
  rel_gsin hm hy R.sin_ok

private theorem rel_c (hy : Fin64 y) : Rel ((gcos R).runM m y) (Real.cos (val y)) ud :=
  rel_gcos hm hy R.cos_ok

/-- The first factor of the small arm. -/
private theorem exp_part (hx : Fin64 x) (h : val x ≤ 709) :
    let a := if Zero64 x then (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)
      else R.exp.runM m x
    Fin64 a ∧ |val a - Real.exp (val x)| ≤ F64.ulp (Real.exp (val x)) := by
  intro a
  by_cases h0 : Zero64 x
  · have e : a = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := ite_eq_left h0
    rw [e, h0.2, Real.exp_zero]
    refine ⟨one_spec.1, ?_⟩
    rw [one_spec.2, sub_self, abs_zero]
    exact ulp64_nonneg _
  · have e : a = R.exp.runM m x := ite_eq_right h0
    rw [e]
    exact R.exp_ok m hm x hx (by linarith only [h, Real.log_two_gt_d9])

omit hm in
private theorem over {G : ℝ} (h : 1500 < val x) (hG : (2 : ℝ) ^ (-1075 : ℤ) ≤ |G|) :
    2 ^ (1024 : ℤ) ≤ |Real.exp (val x) * G| := by
  have h1 : (2 : ℝ) ^ 2100 ≤ Real.exp (val x) := two_pow_le_exp 2100 (le_trans (by norm_num) h.le)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul h1 hG (by positivity) (Real.exp_pos _).le)
  rw [show (2100 : ℕ) = ((2100 : ℤ)).toNat by rfl, ← zpow_natCast, Int.toNat_of_nonneg (by norm_num),
    ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

omit hm in
private theorem cos_over (hy : Fin64 y) : (2 : ℝ) ^ (-1075 : ℤ) ≤ |Real.cos (val y)| :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (cos_lower64 hy)

omit hm in
private theorem sin_over (hy : Fin64 y) (h : val y ≠ 0) :
    (2 : ℝ) ^ (-1075 : ℤ) ≤ |Real.sin (val y)| :=
  sin_lower64 hy (e := -1074) (by norm_num) (val_lower64 hy h)

omit hm in
private theorem ne_of_over {G : ℝ} (h : (2 : ℝ) ^ (-1075 : ℤ) ≤ |G|) : G ≠ 0 := by
  rintro rfl; rw [abs_zero] at h; exact absurd h (not_le.2 (by positivity))

omit hm in
private theorem big_part {a : Binary64} {G : ℝ} (ha : Rel a G ud) (hG : G ≠ 0)
    (h : 2 ^ (1024 : ℤ) ≤ |Real.exp (val x) * G|) :
    F64.Close64 (infV a) (Real.exp (val x) * G) 3 := by
  obtain ⟨-, h2⟩ := Sinh.sc_ne ha ud1 hG
  rw [infV_eq ha.1 (h2.trans ⟨fun c => mul_neg_of_pos_of_neg (Real.exp_pos (val x)) c,
    fun c => neg_of_mul_neg_right c (Real.exp_pos (val x)).le⟩)]
  exact close_over h 3

theorem cexpAlt_close (hx : Fin64 x) (hy : Fin64 y) (h : val x ≤ 709 ∨ 1500 < val x) :
    CClose64 ((cexpAlt R).runM m x y) (Complex.exp (c64 (x, y))) 3 := by
  have e : (cexpAlt R).runM m x y = evD m x y (mainD R.exp (gsin R) (gcos R)) :=
    shellD_fin m x y _ _ (F64.PE3.specialE (gsin R) (gcos R)) hx hy
  obtain ⟨p1, p2⟩ := cexp_parts (val x) (val y)
  unfold CClose64 c64
  rw [p1, p2, e, mainD_ev]
  have zero : val y = 0 → F64.Close64 y (Real.exp (val x) * Real.sin (val y)) 3 := fun h0 => by
    rw [h0, Real.sin_zero, mul_zero]
    refine .inl ⟨hy, ?_⟩
    rw [h0, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (ulp64_nonneg _)
  have cond : c709 < x ↔ 709 < val x := by
    rw [F64.lt_iff c709_spec.1 hx, c709_spec.2]
  rcases h with h | h
  · rw [ite_eq_right (fun c => not_lt.2 h (cond.1 c)), smallD_ev]
    obtain ⟨fa, ha⟩ := exp_part R hm hx h
    refine ⟨closeM_exp m fa (Real.exp_pos _) (exp709 h) ha (rel_c R hm hy)
      (Real.abs_cos_le_one _), ?_⟩
    change F64.Close64 (if Zero64 y then y else _) _ 3
    split_ifs with hz h0
    · exact zero hz.2
    · exact closeM_exp m one_spec.1 (Real.exp_pos _) (exp709 h) (by simpa only [ite_eq_left h0]
        using ha) (rel_s R hm hy) (Real.abs_sin_le_one _)
    · exact closeM_exp m (by simpa only [ite_eq_right h0] using fa) (Real.exp_pos _) (exp709 h)
        (by simpa only [ite_eq_right h0] using ha) (rel_s R hm hy) (Real.abs_sin_le_one _)
  · rw [ite_eq_left (cond.2 (lt_trans (by norm_num) h)), bigD_ev]
    have hc := cos_over hy
    refine ⟨big_part (rel_c R hm hy) (ne_of_over hc) (over h hc), ?_⟩
    change F64.Close64 (if Zero64 y then y else infV ((gsin R).runM m y)) _ 3
    split_ifs with hz
    · exact zero hz.2
    · have hs := sin_over hy fun c => hz ⟨hy, c⟩
      exact big_part (rel_s R hm hy) (ne_of_over hs) (over h hs)

end

/-! ## The special values -/

private theorem zeroV_eq {a : Binary64} {r : ℝ} (ha : Fin64 a) (hs : val a < 0 ↔ r < 0) :
    zeroV a = zeroOf64 r := by
  have h : a < zero64 ↔ r < 0 := by
    rw [F64.lt_iff ha F64.zero64_spec.1, F64.zero64_spec.2, hs]
  unfold zeroV zeroOf64
  by_cases hr : r < 0
  · rw [ite_eq_left (h.2 hr), ite_eq_left hr]; rfl
  · rw [ite_eq_right (fun c => hr (h.1 c)), ite_eq_right hr]; rfl

private theorem nan_ne {x : Binary64} (hx : NaN64 x) : ¬ Fin64 x ∧ x ≠ ninf64 ∧ x ≠ inf64 := by
  refine ⟨F64.nan_not_fin hx, ?_, ?_⟩
  · rintro rfl; revert hx; unfold NaN64; decide
  · rintro rfl; revert hx; unfold NaN64; decide

section

variable (R : RealsM) (m : Mode) {x y : Binary64}

private abbrev special : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  F64.PE3.specialE (gsin R) (gcos R)

private theorem special_run (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (cexpAlt R).runM m x y = evD m x y (special R) :=
  shellD_not m x y _ _ _ h

private theorem run_ninf (hy : Fin64 y) : (cexpAlt R).runM m ninf64 y =
    (zeroV ((gcos R).runM m y), if Zero64 y then y else zeroV ((gsin R).runM m y)) := by
  rw [special_run R m (fun h => absurd h.1 (by decide)), special, F64.PE3.specialE]
  rw [ite_evD m _ y _ _ _ rfl,
    ite_eq_left ((isFin64E_iff (ρ := env64 ninf64 y) (v# 0)).2 hy)]
  show evD m ninf64 y (.ite (isNInf64E (v# 1)) _ _) = _
  rw [ite_evD m _ y _ _ _ rfl,
    ite_eq_left ((isNInf64E_iff (ρ := env64 ninf64 y) (v# 1)).2 rfl)]
  show (zeroV ((gcos R).runM m y), _) = _
  exact congrArg _ (orZero_ev m (env64 ninf64 y) .zero _)

private theorem run_pinf (hy : Fin64 y) : (cexpAlt R).runM m inf64 y =
    (infV ((gcos R).runM m y), if Zero64 y then y else infV ((gsin R).runM m y)) := by
  rw [special_run R m (fun h => absurd h.1 (by decide)), special, F64.PE3.specialE]
  rw [ite_evD m _ y _ _ _ rfl,
    ite_eq_left ((isFin64E_iff (ρ := env64 inf64 y) (v# 0)).2 hy)]
  show evD m inf64 y (.ite (isNInf64E (v# 1)) _ _) = _
  rw [ite_evD m _ y _ _ _ rfl, ite_eq_right (fun h => (show inf64 ≠ ninf64 by decide)
      ((isNInf64E_iff (ρ := env64 inf64 y) (v# 1)).1 h))]
  show evD m inf64 y (.ite (isPInf64E (v# 1)) _ _) = _
  rw [ite_evD m _ y _ _ _ rfl,
    ite_eq_left ((isPInf64E_iff (ρ := env64 inf64 y) (v# 1)).2 rfl)]
  show (infV ((gcos R).runM m y), _) = _
  exact congrArg _ (orZero_ev m (env64 inf64 y) .zero _)

private theorem run_nan (hx : NaN64 x) (hy : Fin64 y) :
    (cexpAlt R).runM m x y = (x, if Zero64 y then y else x) := by
  obtain ⟨n0, n1, n2⟩ := nan_ne hx
  rw [special_run R m (fun h => n0 h.1), special, F64.PE3.specialE]
  rw [ite_evD m x y _ _ _ rfl, ite_eq_left ((isFin64E_iff (ρ := env64 x y) (v# 0)).2 hy)]
  show evD m x y (.ite (isNInf64E (v# 1)) _ _) = _
  rw [ite_evD m x y _ _ _ rfl,
    ite_eq_right (fun h => n1 ((isNInf64E_iff (ρ := env64 x y) (v# 1)).1 h))]
  show evD m x y (.ite (isPInf64E (v# 1)) _ _) = _
  rw [ite_evD m x y _ _ _ rfl,
    ite_eq_right (fun h => n2 ((isPInf64E_iff (ρ := env64 x y) (v# 1)).1 h))]
  show (x, _) = _
  exact congrArg _ (orZero_ev m (env64 x y) .zero _)

private theorem run_ninf' (hy : ¬ Fin64 y) :
    (cexpAlt R).runM m ninf64 y = (zero64, zero64) := by
  rw [special_run R m (fun h => hy h.2), special, F64.PE3.specialE]
  rw [ite_evD m _ y _ _ _ rfl,
    ite_eq_right (fun h => hy ((isFin64E_iff (ρ := env64 ninf64 y) (v# 0)).1 h))]
  show evD m ninf64 y (.ite (isNInf64E (v# 1)) _ _) = _
  rw [ite_evD m _ y _ _ _ rfl,
    ite_eq_left ((isNInf64E_iff (ρ := env64 ninf64 y) (v# 1)).2 rfl)]
  rfl

private theorem run_ynan (hx : x ≠ ninf64) (hy : ¬ Fin64 y) :
    (cexpAlt R).runM m x y = (if Fin64 x then y - y else x, y - y) := by
  rw [special_run R m (fun h => hy h.2), special, F64.PE3.specialE]
  rw [ite_evD m x y _ _ _ rfl,
    ite_eq_right (fun h => hy ((isFin64E_iff (ρ := env64 x y) (v# 0)).1 h))]
  show evD m x y (.ite (isNInf64E (v# 1)) _ _) = _
  rw [ite_evD m x y _ _ _ rfl,
    ite_eq_right (fun h => hx ((isNInf64E_iff (ρ := env64 x y) (v# 1)).1 h))]
  have h := isFin64E_iff (ρ := .cons (t := .f64) (ExecFloat.Binary.sub y y m) (env64 x y)) (v# 2)
  show (if (isFin64E (v# 2)).eval (Γ := [.f64, .f64, .f64])
      (.cons (ExecFloat.Binary.sub y y m) (env64 x y)) = true then ExecFloat.Binary.sub y y m else x,
    ExecFloat.Binary.sub y y m) = _
  rw [sub64_nf m y y hy]
  rw [sub64_nf m y y hy] at h
  exact congrArg (·, y - y) (if_congr h rfl rfl)

end

section

variable (R : RealsM) {m : Mode} (hm : m.Dir)
include hm

/-- The ends of `cexp`, with `g` run where `x` is in the band. -/
theorem cexpAlt_ends {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CexpEnds64 g) :
    CexpEnds64 (fun x y => if (Guard.expBand false).holds x y then g x y
      else (cexpAlt R).runM m x y) := by
  have nb : ∀ x y : Binary64, ¬ Fin64 x → ¬ (Guard.expBand false).holds x y :=
    fun x y hx h => hx (Guard.expBand_fin_x h)
  have domain : ∀ x y : Binary64, Fin64 x → ¬ (Guard.expBand false).holds x y →
      val x ≤ 709 ∨ 1500 < val x := fun x y hx hb => by
    refine (le_or_gt (val x) 709).imp_right fun h => ?_
    have h0 : 0 ≤ val x := (by norm_num : (0 : ℝ) ≤ 709).trans h.le
    have := Guard.expBand_out_x hx hb (by rwa [abs_of_nonneg h0])
    rwa [abs_of_nonneg h0] at this
  have cs : ∀ y, Fin64 y → (val ((gcos R).runM m y) < 0 ↔ Real.cos (val y) < 0) := fun y hy =>
    (Sinh.sc_ne (rel_c R hm hy) ud1 (ne_of_over (cos_over hy))).2
  have cf : ∀ y, Fin64 y → Fin64 ((gcos R).runM m y) := fun y hy => (rel_c R hm hy).1
  have sf : ∀ y, Fin64 y → Fin64 ((gsin R).runM m y) := fun y hy => (rel_s R hm hy).1
  have ss : ∀ y, Fin64 y → val y ≠ 0 →
      (val ((gsin R).runM m y) < 0 ↔ Real.sin (val y) < 0) := fun y hy h =>
    (Sinh.sc_ne (rel_s R hm hy) ud1 (ne_of_over (sin_over hy h))).2
  refine ⟨fun x y hx h0 hy h1 => ?_, fun x y hy h => ?_, fun y hy => ?_, fun y hy h => ?_,
    fun y hy => ⟨fun x hx => ?_, ?_⟩, fun x y hx => ?_⟩
  · have hb : ¬ (Guard.expBand false).holds x y := fun c => by
      have := Guard.expBand_big_x c
      rw [h0, abs_zero] at this
      norm_num at this
    have hle : val x ≤ 709 := by rw [h0]; norm_num
    have e : (cexpAlt R).runM m x y = evD m x y (smallD R.exp (gsin R) (gcos R)) := by
      have e1 : (cexpAlt R).runM m x y = evD m x y (mainD R.exp (gsin R) (gcos R)) :=
        shellD_fin m x y _ _ (F64.PE3.specialE (gsin R) (gcos R)) hx hy
      rw [e1, mainD_ev, ite_eq_right (fun c => not_lt.2 hle (by
        rwa [F64.lt_iff c709_spec.1 hx, c709_spec.2] at c))]
    dsimp only
    rw [ite_eq_right hb, e, smallD_ev]
    have zx : Zero64 x := ⟨hx, h0⟩
    have gc : Fin64 ((gcos R).runM m y) ∧ val ((gcos R).runM m y) = 1 :=
      gEven_zero R.cos "mathri_c_gcos" m hy h1
    have p : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) *
        val ((gcos R).runM m y) = 1 := by rw [one_spec.2, gc.2, one_mul]
    obtain ⟨f, v⟩ := F64.mulM_exact m one_spec.1 gc.1
      (by rw [p, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
      (by rw [p]; exact F64.onGrid_one)
    rw [show (if Zero64 x then (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)
      else R.exp.runM m x) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from ite_eq_left zx]
    exact ⟨f, v.trans p⟩
  · dsimp only
    split_ifs with hb
    · exact hg.2.1 x y hy h
    have z : Zero64 y := ⟨hy, h⟩
    by_cases hx : Fin64 x
    · have e : (cexpAlt R).runM m x y = evD m x y (mainD R.exp (gsin R) (gcos R)) :=
        shellD_fin m x y _ _ (F64.PE3.specialE (gsin R) (gcos R)) hx hy
      rw [e, mainD_ev]
      split_ifs
      · rw [bigD_ev]; exact ite_eq_left z
      · rw [smallD_ev]; exact ite_eq_left z
    · rcases inf_or_nan64 hx with (rfl | rfl) | hx
      · rw [run_pinf R m hy]; exact ite_eq_left z
      · rw [run_ninf R m hy]; exact ite_eq_left z
      · rw [run_nan R m hx hy]; exact ite_eq_left z
  · dsimp only
    rw [ite_eq_right (nb _ y (by decide)), ite_eq_right (nb _ y (by decide)), run_pinf R m hy,
      run_ninf R m hy]
    exact ⟨infV_eq (cf y hy) (cs y hy), zeroV_eq (cf y hy) (cs y hy)⟩
  · have z : ¬ Zero64 y := fun c => h c.2
    dsimp only
    rw [ite_eq_right (nb _ y (by decide)), ite_eq_right (nb _ y (by decide)), run_pinf R m hy,
      run_ninf R m hy]
    exact ⟨(ite_eq_right z).trans (infV_eq (sf y hy) (ss y hy h)),
      (ite_eq_right z).trans (zeroV_eq (sf y hy) (ss y hy h))⟩
  · dsimp only
    split_ifs with hb
    · exact (hg.2.2.2.2.1 y hy).1 x hx
    have e := run_ynan R m (x := x) (fun c => by rw [c] at hx; exact absurd hx (by decide)) hy
    rw [e]
    exact ⟨show NaN64 (ite _ _ _) by rw [ite_eq_left hx]; exact nan_self_sub64 hy,
      nan_self_sub64 hy⟩
  · dsimp only
    rw [ite_eq_right (nb _ y (by decide)), ite_eq_right (nb _ y (by decide)),
      run_ynan R m (x := inf64) (by decide) hy, run_ninf' R m hy]
    exact ⟨(ite_eq_right (show ¬ Fin64 inf64 by decide) : ite (Fin64 inf64) (y - y) inf64 = inf64),
      nan_self_sub64 hy, rfl⟩
  · have n := nan_ne hx
    dsimp only
    rw [ite_eq_right (nb x y n.1)]
    by_cases hy : Fin64 y
    · rw [run_nan R m hx hy]
      exact ⟨hx, fun h => show NaN64 (ite _ _ _) by rw [ite_eq_right (show ¬ Zero64 y from h)]; exact hx⟩
    · rw [run_ynan R m n.2.1 hy, ite_eq_right n.1]
      exact ⟨hx, fun _ => nan_self_sub64 hy⟩

/-- **`cexp_pe3` in a directed mode**: the program run in that mode, and `g`, a program keeping the
promise, where `709 < |x| ≤ 1500`. -/
theorem cexpAlt_sound {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CexpSpec64 g 3) :
    CexpSpec64 (fun x y => if (Guard.expBand false).holds x y then g x y
      else (cexpAlt R).runM m x y) 3 := by
  refine ⟨fun x y hx hy => ?_, cexpAlt_ends R hm hg.2⟩
  dsimp only
  split_ifs with hb
  · exact hg.1 x y hx hy
  refine cexpAlt_close R hm hx hy ((le_or_gt (val x) 709).imp_right fun h => ?_)
  have h0 : 0 ≤ val x := (by norm_num : (0 : ℝ) ≤ 709).trans h.le
  have := Guard.expBand_out_x hx hb (by rwa [abs_of_nonneg h0])
  rwa [abs_of_nonneg h0] at this

end

end Mathri.Complex.Exp
