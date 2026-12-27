/-
`csinh_pe3` and `ccosh_pe3` for the directed modes keep the promises of round-to-nearest, together with
the program of round-to-nearest, which the C keeps for `709 < |x| ≤ 1500`.
-/
module

public import Mathri.Complex.Sinh.Spec
public import Mathri.Complex.Sinh.F64.AnyMode.Fn
public import Mathri.Complex.Guard
import Mathri.Complex.Sinh.F32.Ends
import Mathri.Complex.Sinh.F64.Ends
import Mathri.Complex.Sinh.F64.Last
import Mathri.Complex.NonFinite
import Mathri.F64.Exact
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Complex

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)
open Classical

private theorem ud0 : (0 : ℝ) ≤ ud := by rw [ud_eq]; norm_num

/-- **The last multiplication in any mode**: relative errors of `2^-52` in the factors give 8 ulp of
the product, underflow included. -/
theorem closeM_mul (m : Mode) {a b : Binary64} {x y : ℝ} (ha : Rel a x ud) (hb : Rel b y ud)
    (h : |x * y| ≤ 3 * 2 ^ (1021 : ℤ)) :
    F64.Close64 (ExecFloat.Binary.mul a b m) (x * y) 3 := by
  have t := mul_rel ud0 ha.2 hb.2
  have hk : ud + ud + ud * ud ≤ 1 / 8 := by rw [ud_eq]; norm_num
  have hr := abs_nonneg (x * y)
  have hle : |val a * val b| ≤ (1 + (ud + ud + ud * ud)) * |x * y| := by
    have := abs_sub_abs_le_abs_sub (val a * val b) (x * y)
    linarith only [this, t]
  have hb' : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
    refine hle.trans ?_
    have h1 := mul_le_mul (show 1 + (ud + ud + ud * ud) ≤ 9 / 8 by linarith only [hk]) h hr
      (by norm_num)
    rw [show (1023 : ℤ) = 2 + 1021 by norm_num, zpow_add₀ (by norm_num)]
    refine h1.trans ?_
    have : (0 : ℝ) ≤ 2 ^ (1021 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (1021 : ℤ) = M at this ⊢
    norm_num
    linarith only [this]
  obtain ⟨f, e⟩ := F64.mulM_err m ha.1 hb.1 hb'
  have hu : 2 * F64.u = ud := by unfold F64.u ud; norm_num
  have he : 2 * F64.η = 1 * 2 ^ (-1074 : ℤ) := by
    unfold F64.η
    rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one, one_mul]
  rw [hu, he] at e
  refine close64_of_rel f (k := ud + ud + ud * ud + ud * (1 + (ud + ud + ud * ud))) (j := 1)
    ?_ zero_le_one ?_ ?_
  · rw [ud_eq]; norm_num
  · have h1 := abs_sub_le (val (ExecFloat.Binary.mul a b m)) (val a * val b) (x * y)
    have h2 := mul_le_mul_of_nonneg_left hle ud0
    have e1 : (ud + ud + ud * ud + ud * (1 + (ud + ud + ud * ud))) * |x * y| =
        (ud + ud + ud * ud) * |x * y| + ud * ((1 + (ud + ud + ud * ud)) * |x * y|) := by ring
    rw [e1]
    generalize (1 : ℝ) * 2 ^ (-1074 : ℤ) = q at e ⊢
    linarith only [h1, h2, t, e]
  · rw [ud_eq]; norm_num

/-- A value beyond binary64 is within `2^p` ulp of its infinity. -/
theorem close_over {r : ℝ} (h : 2 ^ (1024 : ℤ) ≤ |r|) (p : ℤ) : F64.Close64 (F64.infOf64 r) r p := by
  refine .inr ⟨rfl, ?_⟩
  have h1 : F64.max64 < 2 ^ (1024 : ℤ) := by
    rw [F64.max64_def, show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact sub_lt_self _ (by positivity)
  have h2 : 0 ≤ (2 : ℝ) ^ p * F64.ulp r := mul_nonneg (by positivity) (ulp64_nonneg r)
  linarith only [h, h1, h2]

theorem infV_eq {a : Binary64} {r : ℝ} (ha : Fin64 a) (hs : val a < 0 ↔ r < 0) :
    Sinh.infV a = F64.infOf64 r := by
  have h : a < zero64 ↔ r < 0 := by
    rw [F64.lt_iff ha F64.zero64_spec.1, F64.zero64_spec.2, hs]
  unfold Sinh.infV F64.infOf64
  by_cases hr : r < 0
  · rw [ite_eq_left (h.2 hr), ite_eq_left hr]; rfl
  · rw [ite_eq_right (fun c => hr (h.1 c)), ite_eq_right hr]; rfl

namespace Sinh

private theorem ud1 : ud < 1 := by rw [ud_eq]; norm_num

section

variable (R : RealsM) {m : Mode} (hm : m.Dir) {x y : Binary64}
include hm

private theorem rel_s (hy : Fin64 y) : Rel ((gsin R).runM m y) (Real.sin (val y)) ud :=
  rel_gsin hm hy R.sin_ok

private theorem rel_c (hy : Fin64 y) : Rel ((gcos R).runM m y) (Real.cos (val y)) ud :=
  rel_gcos hm hy R.cos_ok

omit hm in
private theorem cosh_t (h : |val x| ≤ 709) : Real.cosh (val x) < 2 ^ 1024 := by
  refine ((cosh_le_exp_abs _).trans (exp_le_two_pow 1023 (h.trans (by norm_num)))).trans_lt ?_
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem rel_sh (hx : Fin64 x) (h : |val x| ≤ 709) :
    Rel ((gsinh R).runM m x) (Real.sinh (val x)) ud :=
  rel_gsinh hm hx R.sinh_ok ((abs_sinh_le_cosh _).trans_lt (cosh_t h))

private theorem rel_ch (hx : Fin64 x) (h : |val x| ≤ 709) :
    Rel ((gcosh R).runM m x) (Real.cosh (val x)) ud :=
  rel_gcosh hm hx R.cosh_ok (cosh_t h)

omit hm in
private theorem cosh_le (h : |val x| ≤ 709) : Real.cosh (val x) ≤ 3 * 2 ^ (1021 : ℤ) := by
  have h1 : Real.exp |val x| ≤ 2 ^ 1023 := exp_le_two_pow 1023 (h.trans (by norm_num))
  have h2 : Real.exp (-|val x|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
  have h3 : (1 : ℝ) ≤ 2 ^ (1021 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) ^ 1023 = 4 * 2 ^ (1021 : ℤ) := by
    rw [show (1021 : ℤ) = ((1021 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  rw [← Real.cosh_abs, Real.cosh_eq]
  rw [h4] at h1
  generalize (2 : ℝ) ^ (1021 : ℤ) = M at h1 h3 ⊢
  linarith only [h1, h2, h3]

omit hm in
private theorem prod_le {F G : ℝ} (h : |val x| ≤ 709) (hF : |F| ≤ Real.cosh (val x)) (hG : |G| ≤ 1) :
    |F * G| ≤ 3 * 2 ^ (1021 : ℤ) := by
  rw [abs_mul]
  exact (mul_le_mul hF hG (abs_nonneg _) (Real.cosh_pos _).le).trans
    (by rw [mul_one]; exact cosh_le h)

omit hm in
private theorem cut_iff (hx : Fin64 x) : c709 < signF x x ↔ 709 < |val x| := by
  have h : Fin64 c709 ∧ val c709 = 709 := by
    have := F64.of_decodes (w := 0x4086280000000000) (q := 709) (by decide +kernel)
    exact ⟨this.1, by rw [c709, this.2]; norm_num⟩
  rw [F64.lt_iff h.1 (signF_abs hx).1, h.2, (signF_abs hx).2]

omit hm in
/-- Beyond 1500, `sinh x` and `cosh x` times a nonzero sine or cosine are beyond binary64. -/
private theorem over {F G : ℝ} (h : 1500 < |val x|) (hF : F = Real.sinh (val x) ∨ F = Real.cosh (val x))
    (hG : (2 : ℝ) ^ (-1075 : ℤ) ≤ |G|) : 2 ^ (1024 : ℤ) ≤ |F * G| := by
  have h1 : (2 : ℝ) ^ 2160 ≤ |Real.sinh (val x)| :=
    sinh_ge 2160 (le_trans (by norm_num) h.le)
  have h2 : (2 : ℝ) ^ 2160 ≤ |F| := by
    rcases hF with rfl | rfl
    · exact h1
    · rw [abs_of_pos (Real.cosh_pos _)]; exact h1.trans (abs_sinh_le_cosh _)
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul h2 hG (by positivity) (abs_nonneg _))
  rw [show (2160 : ℕ) = ((2160 : ℤ)).toNat by rfl, ← zpow_natCast, Int.toNat_of_nonneg (by norm_num),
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
/-- A part beyond 1500: the infinity of `a`'s sign, which is that of `F·G`. -/
private theorem big_part {a : Binary64} {F G : ℝ} {k : ℝ} (ha : Rel a k ud)
    (hk : k ≠ 0) (hs : k < 0 ↔ F * G < 0) (h : 2 ^ (1024 : ℤ) ≤ |F * G|) :
    F64.Close64 (infV a) (F * G) 3 := by
  obtain ⟨h1, h2⟩ := sc_ne ha ud1 hk
  rw [infV_eq ha.1 (h2.trans hs)]
  exact close_over h 3

omit hm in
/-- The sine or cosine with the sign of `x`. -/
private theorem rel_flip {a : Binary64} {G : ℝ} (hx : Fin64 x) (ha : Rel a G ud) :
    Rel (signF x a) (if val x < 0 then -G else G) ud := by
  obtain ⟨f, v⟩ := signF_spec hx ha.1
  refine ⟨f, ?_⟩
  rw [v]
  split_ifs
  · rw [show -val a - -G = -(val a - G) by ring, abs_neg, abs_neg]; exact ha.2
  · exact ha.2

omit hm in
/-- `sinh x·G` has the sign of `G` with that of `x`. -/
private theorem sinh_sign (h : val x ≠ 0) (G : ℝ) :
    (if val x < 0 then -G else G) < 0 ↔ Real.sinh (val x) * G < 0 := by
  rcases lt_or_gt_of_ne h with h0 | h0
  · have hs : Real.sinh (val x) < 0 := Real.sinh_neg_iff.2 h0
    rw [ite_eq_left h0]
    constructor
    · intro hG; exact mul_neg_of_neg_of_pos hs (neg_neg_iff_pos.1 hG)
    · intro hG; exact neg_neg_iff_pos.2 (pos_of_mul_neg_right hG hs.le)
  · have hs : 0 < Real.sinh (val x) := Real.sinh_pos_iff.2 h0
    rw [ite_eq_right h0.not_gt]
    exact ⟨fun hG => mul_neg_of_pos_of_neg hs hG, fun hG => neg_of_mul_neg_right hG hs.le⟩

omit hm in
private theorem cosh_sign (G : ℝ) : G < 0 ↔ Real.cosh (val x) * G < 0 :=
  ⟨fun h => mul_neg_of_pos_of_neg (Real.cosh_pos _) h,
    fun h => neg_of_mul_neg_right h (Real.cosh_pos _).le⟩

omit hm in
private theorem flip_ne {G : ℝ} (h : G ≠ 0) : (if val x < 0 then -G else G) ≠ 0 := by
  split_ifs
  · exact neg_ne_zero.2 h
  · exact h

/-! ## Finite arguments -/

theorem csinhAlt_close (hx : Fin64 x) (hy : Fin64 y) (h : |val x| ≤ 709 ∨ 1500 < |val x|) :
    CClose64 ((csinhAlt R).runM m x y) (Complex.sinh (c64 (x, y))) 3 := by
  have e : (csinhAlt R).runM m x y = evD m x y
      (mainD (bigSinhD (gsin R) (gcos R)) (smallD (gsinh R) (gcos R) (gcosh R) (gsin R))) :=
    shellD_fin m x y _ _ (sinhSpecial64 (gsin R) (gcos R)) hx hy
  unfold CClose64 c64
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2, e, mainD_ev]
  rcases h with h | h
  · rw [ite_eq_right (fun c => not_lt.2 h ((cut_iff hx).1 c)), smallD_ev]
    exact ⟨closeM_mul m (rel_sh R hm hx h) (rel_c R hm hy)
        (prod_le h (abs_sinh_le_cosh _) (Real.abs_cos_le_one _)),
      closeM_mul m (rel_ch R hm hx h) (rel_s R hm hy)
        (prod_le h (abs_of_pos (Real.cosh_pos _)).le (Real.abs_sin_le_one _))⟩
  rw [ite_eq_left ((cut_iff hx).2 (lt_trans (by norm_num) h)), bigSinhD_ev]
  have hx0 : val x ≠ 0 := by
    intro c; rw [c, abs_zero] at h; norm_num at h
  have hc := cos_over hy
  refine ⟨big_part (rel_flip hx (rel_c R hm hy)) (flip_ne (ne_of_over hc))
    (sinh_sign hx0 _) (over h (.inl rfl) hc), ?_⟩
  change F64.Close64 (if Zero64 y then y else infV ((gsin R).runM m y)) _ 3
  split_ifs with hz
  · refine .inl ⟨hy, ?_⟩
    rw [hz.2, Real.sin_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (ulp64_nonneg _)
  · have hs := sin_over hy fun c => hz ⟨hy, c⟩
    exact big_part (rel_s R hm hy) (ne_of_over hs) (cosh_sign _) (over h (.inr rfl) hs)

theorem ccoshAlt_close (hx : Fin64 x) (hy : Fin64 y) (h : |val x| ≤ 709 ∨ 1500 < |val x|) :
    CClose64 ((ccoshAlt R).runM m x y) (Complex.cosh (c64 (x, y))) 3 := by
  have e : (ccoshAlt R).runM m x y = evD m x y
      (mainD (bigCoshD (gsin R) (gcos R)) (smallD (gcosh R) (gcos R) (gsinh R) (gsin R))) :=
    shellD_fin m x y _ _ (coshSpecial64 (gsin R) (gcos R)) hx hy
  unfold CClose64 c64
  rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2, e, mainD_ev]
  rcases h with h | h
  · rw [ite_eq_right (fun c => not_lt.2 h ((cut_iff hx).1 c)), smallD_ev]
    exact ⟨closeM_mul m (rel_ch R hm hx h) (rel_c R hm hy)
        (prod_le h (abs_of_pos (Real.cosh_pos _)).le (Real.abs_cos_le_one _)),
      closeM_mul m (rel_sh R hm hx h) (rel_s R hm hy)
        (prod_le h (abs_sinh_le_cosh _) (Real.abs_sin_le_one _))⟩
  rw [ite_eq_left ((cut_iff hx).2 (lt_trans (by norm_num) h)), bigCoshD_ev]
  have hx0 : val x ≠ 0 := by
    intro c; rw [c, abs_zero] at h; norm_num at h
  have hc := cos_over hy
  refine ⟨big_part (rel_c R hm hy) (ne_of_over hc) (cosh_sign _) (over h (.inr rfl) hc), ?_⟩
  change F64.Close64 (if Zero64 y then signF x y else infV (signF x ((gsin R).runM m y))) _ 3
  split_ifs with hz
  · obtain ⟨f, v⟩ := signF_spec hx hy
    refine .inl ⟨f, ?_⟩
    rw [v, hz.2, Real.sin_zero, mul_zero, neg_zero, ite_self, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (ulp64_nonneg _)
  · have hs := sin_over hy fun c => hz ⟨hy, c⟩
    exact big_part (rel_flip hx (rel_s R hm hy)) (flip_ne (ne_of_over hs))
      (sinh_sign hx0 _) (over h (.inl rfl) hs)

end

/-! ## The special values -/

private theorem sq_nf {x : Binary64} (hx : ¬ Fin64 x) : ¬ Fin64 (x * x) := by
  rcases inf_or_nan64 hx with h | h
  · rcases h with rfl | rfl <;> decide
  · exact F64.nan_not_fin (nan_mul (.inl h))

/-- A non-finite number times a finite nonzero one is not finite. -/
private theorem mul_nf {x w : Binary64} (hx : ¬ Fin64 x) (hw : Fin64 w) (h0 : val w ≠ 0) :
    ¬ Fin64 (x * w) := by
  rcases inf_or_nan64 hx with h | h
  · obtain ⟨p, q⟩ := inf_mul hw h0
    have inf : ∀ r : ℝ, ¬ Fin64 (F64.infOf64 r) := fun r => by
      unfold F64.infOf64
      split_ifs <;> decide
    rcases h with rfl | rfl
    · rw [p]; exact inf _
    · rw [q]; exact inf _
  · exact F64.nan_not_fin (nan_mul (.inl h))

private theorem sq_mul_nf {x w : Binary64} (hx : ¬ Fin64 x) (hw : Fin64 w) (h0 : val w ≠ 0) :
    ¬ Fin64 (x * x * w) := mul_nf (sq_nf hx) hw h0

section

variable (m : Mode) (x y : Binary64)

private def env3D : Env [.f64, .f64, .f64] :=
  .cons (t := .f64) (ExecFloat.Binary.sub y y m) (env64 x y)

variable (s c : Fn1D)

theorem sinhSpecial_evD :
    (Zero64 y → evD m x y (sinhSpecial64 s c) = (x, y)) ∧
    (¬ Fin64 x → Fin64 y → val y ≠ 0 → evD m x y (sinhSpecial64 s c) =
      (x * c.runM m y, x * x * s.runM m y)) ∧
    (¬ Fin64 y → evD m x y (sinhSpecial64 s c) =
      (if Zero64 x then x else if Fin64 x then y - y else x, y - y)) := by
  have h := special_evD m x y (sinhSpecial64 s c) _ _ _ rfl
  refine ⟨fun hz => (h.1 hz).trans rfl, fun hx hy h0 => (h.2.1 hy h0).trans ?_,
    fun hy => (h.2.2 hy).trans ?_⟩
  · have udl : ud < 1 := by rw [ud_eq]; norm_num
    show (ExecFloat.Binary.mul x (c.runM m y) m,
      ExecFloat.Binary.mul (ExecFloat.Binary.mul x x m) (s.runM m y) m) = _
    rw [mul64_nf m x _ hx, mul64_nf m x x hx, mul64_nf m _ _ (sq_nf hx)]
  · have h1 := isFin64E_iff (ρ := env3D m x y) (v# 2)
    have h2 := isZero64E_iff (ρ := env3D m x y) (v# 2)
    show (if (isZero64E (v# 2)).eval (env3D m x y) = true then x else
      if (isFin64E (v# 2)).eval (env3D m x y) = true then ExecFloat.Binary.sub y y m else x,
      ExecFloat.Binary.sub y y m) = _
    rw [sub64_nf m y y hy]
    exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

theorem coshSpecial_evD :
    (¬ Fin64 x → Zero64 y → evD m x y (coshSpecial64 s c) =
      (x * x, if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (¬ Fin64 x → Fin64 y → val y ≠ 0 → evD m x y (coshSpecial64 s c) =
      (x * x * c.runM m y, x * s.runM m y)) ∧
    (¬ Fin64 y → evD m x y (coshSpecial64 s c) =
      (if Fin64 x then y - y else x * x, if Zero64 x then x else y - y)) := by
  have h := special_evD m x y (coshSpecial64 s c) _ _ _ rfl
  refine ⟨fun hx hz => (h.1 hz).trans ?_, fun hx hy h0 => (h.2.1 hy h0).trans ?_,
    fun hy => (h.2.2 hy).trans ?_⟩
  · have h1 := isNeg64E_iff (ρ := env64 x y) (v# 1)
    show (ExecFloat.Binary.mul x x m,
      if (isNeg64E (v# 1)).eval (env64 x y) = true then -y else y) = _
    rw [mul64_nf m x x hx]
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  · show (ExecFloat.Binary.mul (ExecFloat.Binary.mul x x m) (c.runM m y) m,
      ExecFloat.Binary.mul x (s.runM m y) m) = _
    rw [mul64_nf m x x hx, mul64_nf m _ _ (sq_nf hx), mul64_nf m x _ hx]
  · have h1 := isFin64E_iff (ρ := env3D m x y) (v# 2)
    have h2 := isZero64E_iff (ρ := env3D m x y) (v# 2)
    show (if (isFin64E (v# 2)).eval (env3D m x y) = true then ExecFloat.Binary.sub y y m else
      ExecFloat.Binary.mul x x m,
      if (isZero64E (v# 2)).eval (env3D m x y) = true then x else
      ExecFloat.Binary.sub y y m) = _
    rw [sub64_nf m y y hy]
    by_cases hx : Fin64 x
    · rw [ite_eq_left hx, ite_eq_left (h1.2 hx)]
      exact congrArg₂ Prod.mk rfl (if_congr h2 rfl rfl)
    · rw [mul64_nf m x x hx]
      exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

end

section

variable (R : RealsM) {m : Mode} (hm : m.Dir)
include hm

omit hm in
/-- An infinity times a sine or cosine. -/
private theorem inf_partD {G : ℝ} {w : Binary64} (h : Rel w G ud) (h0 : G ≠ 0) :
    inf64 * w = F64.infOf64 G ∧ ninf64 * w = F64.infOf64 (-G) := by
  obtain ⟨h1, h2⟩ := sc_ne h ud1 h0
  obtain ⟨e1, e2⟩ := inf_mul h.1 h1
  rw [e1, e2]
  refine ⟨infOf64_congr h2, infOf64_congr ?_⟩
  have h3 : val w < 0 ∨ 0 < val w := lt_or_gt_of_ne h1
  have h4 : G < 0 ∨ 0 < G := lt_or_gt_of_ne h0
  constructor <;> intro hh
  · rcases h4 with h4 | h4
    · linarith only [h2.2 h4, hh]
    · linarith only [h4]
  · rcases h3 with h3 | h3
    · linarith only [h2.1 h3, hh]
    · linarith only [h3]

omit hm in
private theorem sin_ne {y : Binary64} (hy : Fin64 y) (h : val y ≠ 0) : Real.sin (val y) ≠ 0 :=
  ne_of_over (sin_over hy h)

omit hm in
private theorem cos_ne {y : Binary64} (hy : Fin64 y) : Real.cos (val y) ≠ 0 :=
  ne_of_over (cos_over hy)

variable {x y : Binary64}

omit hm in
private theorem sinh_special (h : ¬ (Fin64 x ∧ Fin64 y)) : (csinhAlt R).runM m x y =
    evD m x y (sinhSpecial64 (gsin R) (gcos R)) := shellD_not m x y _ _ _ h

omit hm in
private theorem cosh_special (h : ¬ (Fin64 x ∧ Fin64 y)) : (ccoshAlt R).runM m x y =
    evD m x y (coshSpecial64 (gsin R) (gcos R)) := shellD_not m x y _ _ _ h

omit hm in
private theorem sinh_main (hx : Fin64 x) (hy : Fin64 y) : (csinhAlt R).runM m x y = evD m x y
    (mainD (bigSinhD (gsin R) (gcos R)) (smallD (gsinh R) (gcos R) (gcosh R) (gsin R))) :=
  shellD_fin m x y _ _ (sinhSpecial64 (gsin R) (gcos R)) hx hy

omit hm in
private theorem cosh_main (hx : Fin64 x) (hy : Fin64 y) : (ccoshAlt R).runM m x y = evD m x y
    (mainD (bigCoshD (gsin R) (gcos R)) (smallD (gcosh R) (gcos R) (gsinh R) (gsin R))) :=
  shellD_fin m x y _ _ (coshSpecial64 (gsin R) (gcos R)) hx hy

/-- The special values of `csinh` where `y = ±0`, for finite `x` of which the program takes care. -/
private theorem sinh_zero_y (hx : Fin64 x) (hy : Zero64 y) (h : |val x| ≤ 709 ∨ 1500 < |val x|) :
    ((csinhAlt R).runM m x y).2 = y ∧ (Zero64 x → ((csinhAlt R).runM m x y).1 = x) := by
  have gs : (gsin R).runM m y = y := gOdd_zero _ _ _ hy.1 hy.2
  have gc : Fin64 ((gcos R).runM m y) ∧ val ((gcos R).runM m y) = 1 :=
    gEven_zero R.cos "mathri_c_gcos" m hy.1 hy.2
  rw [sinh_main R hx hy.1, mainD_ev]
  rcases h with h | h
  · rw [ite_eq_right (fun c => not_lt.2 h ((cut_iff hx).1 c)), smallD_ev]
    have hc := rel_ch R hm hx h
    have hp : 0 < val ((gcosh R).runM m x) := pos_of_rel hc ud1 (Real.cosh_pos _)
    refine ⟨?_, fun hx0 => ?_⟩
    · have z := eq_zero64 hy.1 hy.2
      show ExecFloat.Binary.mul _ ((gsin R).runM m y) m = y
      rw [gs, mul64_zero m _ hc.1 z]
      exact (pos_mul_zero hc.1 hp z).1
    · have z := eq_zero64 hx0.1 hx0.2
      have gsx : (gsinh R).runM m x = x := gOdd_zero _ _ _ hx0.1 hx0.2
      show ExecFloat.Binary.mul ((gsinh R).runM m x) ((gcos R).runM m y) m = x
      rw [gsx, zero_mul64 m _ gc.1 z]
      exact (pos_mul_zero gc.1 (by rw [gc.2]; norm_num) z).2
  · rw [ite_eq_left ((cut_iff hx).2 (lt_trans (by norm_num) h)), bigSinhD_ev]
    refine ⟨ite_eq_left hy, fun hx0 => ?_⟩
    rw [hx0.2, abs_zero] at h; norm_num at h

omit hm in
private theorem cosh_zero_y (hx : Fin64 x) (hy : Zero64 y) (hx0 : Zero64 x) :
    Fin64 ((ccoshAlt R).runM m x y).1 ∧ val ((ccoshAlt R).runM m x y).1 = 1 ∧
      ((ccoshAlt R).runM m x y).2 = zprod64 x y := by
  have gsy : (gsin R).runM m y = y := gOdd_zero _ _ _ hy.1 hy.2
  have gsx : (gsinh R).runM m x = x := gOdd_zero _ _ _ hx0.1 hx0.2
  have gc : Fin64 ((gcos R).runM m y) ∧ val ((gcos R).runM m y) = 1 :=
    gEven_zero R.cos "mathri_c_gcos" m hy.1 hy.2
  have gh : Fin64 ((gcosh R).runM m x) ∧ val ((gcosh R).runM m x) = 1 :=
    gEven_zero R.cosh "mathri_c_gcosh" m hx0.1 hx0.2
  have h : |val x| ≤ 709 := by rw [hx0.2, abs_zero]; norm_num
  rw [cosh_main R hx hy.1, mainD_ev, ite_eq_right (fun c => not_lt.2 h ((cut_iff hx).1 c)),
    smallD_ev]
  have h1 : val ((gcosh R).runM m x) * val ((gcos R).runM m y) = 1 := by
    rw [gh.2, gc.2, one_mul]
  obtain ⟨f, v⟩ := F64.mulM_exact m gh.1 gc.1
    (by rw [h1, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
    (by rw [h1]; exact F64.onGrid_one)
  refine ⟨f, v.trans h1, ?_⟩
  show ExecFloat.Binary.mul ((gsinh R).runM m x) ((gsin R).runM m y) m = zprod64 x y
  rw [gsx, gsy, mul64_zero m x hx0.1 (eq_zero64 hy.1 hy.2)]
  rcases eq_zero64 hx0.1 hx0.2 with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide

open Classical in
/-- The ends of `ccosh`, with `g` run where `x` is in the band. -/
theorem ccoshAlt_ends {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CcoshEnds64 g) :
    CcoshEnds64 (fun x y => if (Guard.expBand false).holds x y then g x y
      else (ccoshAlt R).runM m x y) := by
  have hs := fun y (hy : Fin64 y) => rel_s R hm (m := m) hy
  have hc := fun y (hy : Fin64 y) => rel_c R hm (m := m) hy
  have S := fun x y => coshSpecial_evD m x y (gsin R) (gcos R)
  have nb : ∀ x y : Binary64, ¬ Fin64 x → ¬ (Guard.expBand false).holds x y :=
    fun x y hx h => hx (Guard.expBand_fin_x h)
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_⟩
  · dsimp only
    split_ifs with hb
    · exact hg.1 x y hy
    refine ⟨fun hx => cosh_zero_y R hx.1 hy hx, fun hx => ?_, fun hx => ?_⟩
    · rw [cosh_special R (fun h => not_fin_inf64 hx h.1), (S x y).1 (not_fin_inf64 hx) hy]
      rcases hx with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide
    · have hf := F64.nan_not_fin hx
      rw [cosh_special R (fun h => hf h.1), (S x y).1 hf hy]
      refine ⟨nan_mul (.inl hx), ?_⟩
      show Zero64 (ite _ _ _)
      split_ifs
      · rcases eq_zero64 hy.1 hy.2 with rfl | rfl
        · rw [neg_zero64.1]; exact zeros64.2
        · rw [neg_zero64.2]; exact zeros64.1
      · exact hy
  · have ic := inf_partD (hc y hy) (cos_ne hy)
    have is := inf_partD (hs y hy) (sin_ne hy h0)
    dsimp only
    rw [ite_eq_right (nb _ y (by decide)), ite_eq_right (nb _ y (by decide)),
      cosh_special R (fun h => absurd h.1 (by decide)),
      cosh_special R (fun h => absurd h.1 (by decide)), (S _ y).2.1 (by decide) hy h0,
      (S _ y).2.1 (by decide) hy h0]
    constructor
    · rw [inf_sq.1, ic.1, is.1]
    · rw [inf_sq.2, ic.1, is.2]
  · dsimp only
    split_ifs with hb
    · exact hg.2.2.1 x y hy
    rw [cosh_special R (fun h => hy h.2), (S x y).2.2 hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub64 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf64 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin64 (not_fin_inf64 hx))]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    dsimp only
    rw [ite_eq_right (nb x y hf), cosh_special R (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · rw [(S x y).2.1 hf hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_mul (.inl (nan_mul (.inl hx))), nan_mul (.inl hx)⟩
    · rw [(S x y).2.2 hy']
      constructor
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul (.inl hx)
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin64 hf)]; exact nan_self_sub64 hy'

open Classical in
/-- The ends of `csinh`, with `g` run where `x` is in the band. -/
theorem csinhAlt_ends {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CsinhEnds64 g) :
    CsinhEnds64 (fun x y => if (Guard.expBand false).holds x y then g x y
      else (csinhAlt R).runM m x y) := by
  have hs := fun y (hy : Fin64 y) => rel_s R hm (m := m) hy
  have hc := fun y (hy : Fin64 y) => rel_c R hm (m := m) hy
  have S := fun x y => sinhSpecial_evD m x y (gsin R) (gcos R)
  have nb : ∀ x y : Binary64, ¬ Fin64 x → ¬ (Guard.expBand false).holds x y :=
    fun x y hx h => hx (Guard.expBand_fin_x h)
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_⟩
  · dsimp only
    split_ifs with hb
    · exact hg.1 x y hy
    by_cases hx : Fin64 x
    · have d : |val x| ≤ 709 ∨ 1500 < |val x| :=
        (le_or_gt |val x| 709).imp_right (Guard.expBand_out_x hx hb)
      have z := sinh_zero_y R hm hx hy d
      refine ⟨z.1, ?_, fun hn => absurd hx (F64.nan_not_fin hn)⟩
      rintro (h | h)
      · exact z.2 h
      · exact absurd hx (not_fin_inf64 h)
    · rw [sinh_special R (fun h => hx h.1), (S x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have ic := inf_partD (hc y hy) (cos_ne hy)
    have is := inf_partD (hs y hy) (sin_ne hy h0)
    dsimp only
    rw [ite_eq_right (nb _ y (by decide)), ite_eq_right (nb _ y (by decide)),
      sinh_special R (fun h => absurd h.1 (by decide)),
      sinh_special R (fun h => absurd h.1 (by decide)), (S _ y).2.1 (by decide) hy h0,
      (S _ y).2.1 (by decide) hy h0]
    constructor
    · rw [inf_sq.1, ic.1, is.1]
    · rw [inf_sq.2, ic.2, is.1]
  · dsimp only
    split_ifs with hb
    · exact hg.2.2.1 x y hy
    rw [sinh_special R (fun h => hy h.2), (S x y).2.2 hy]
    refine ⟨nan_self_sub64 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin64 (not_fin_inf64 h))).trans
          (ite_eq_right (not_fin_inf64 h))
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    dsimp only
    rw [ite_eq_right (nb x y hf), sinh_special R (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · rw [(S x y).2.1 hf hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_mul (.inl hx), nan_mul (.inl (nan_mul (.inl hx)))⟩
    · rw [(S x y).2.2 hy']
      refine ⟨?_, nan_self_sub64 hy'⟩
      show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin64 hf), ite_eq_right hf]; exact hx

/-! ## The programs of the directed modes -/

open Classical in
/-- **`csinh_pe3` in a directed mode**: the program run in that mode, and `g`, a program keeping the
promise, where `709 < |x| ≤ 1500`. -/
theorem csinhAlt_sound {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CsinhSpec64 g 3) :
    CsinhSpec64 (fun x y => if (Guard.expBand false).holds x y then g x y
      else (csinhAlt R).runM m x y) 3 := by
  refine ⟨fun x y hx hy => ?_, csinhAlt_ends R hm hg.2⟩
  dsimp only
  split_ifs with hb
  · exact hg.1 x y hx hy
  exact csinhAlt_close R hm hx hy
    ((le_or_gt |val x| 709).imp_right (Guard.expBand_out_x hx hb))

open Classical in
theorem ccoshAlt_sound {g : Binary64 → Binary64 → Binary64 × Binary64} (hg : CcoshSpec64 g 3) :
    CcoshSpec64 (fun x y => if (Guard.expBand false).holds x y then g x y
      else (ccoshAlt R).runM m x y) 3 := by
  refine ⟨fun x y hx hy => ?_, ccoshAlt_ends R hm hg.2⟩
  dsimp only
  split_ifs with hb
  · exact hg.1 x y hx hy
  exact ccoshAlt_close R hm hx hy
    ((le_or_gt |val x| 709).imp_right (Guard.expBand_out_x hx hb))

end

end Sinh

end Mathri.Complex
