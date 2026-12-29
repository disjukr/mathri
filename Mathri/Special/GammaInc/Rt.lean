/-
A second count of binary64 errors, for values that may be too small for a relative one: `Rt e k X x` says that `X` is a finite
binary64 within `e·x + η_k` of `x ≥ 0`, `η_k = 2^(200k - 950)`. A product or a quotient adds the `e` of its operands and `2^-44`,
and one to `k`. `rt_rnd` ends such a chain: `X`, or `1 - X`, rounded to binary32.
-/
module

public import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

noncomputable def eta (k : ℕ) : ℝ := 2 ^ (200 * k) / 2 ^ 950

theorem eta_pos (k : ℕ) : 0 < eta k := by unfold eta; positivity
theorem eta_succ (k : ℕ) : eta (k + 1) = 2 ^ 200 * eta k := by unfold eta; rw [mul_add, mul_one, pow_add]; ring
theorem eta_ge (k : ℕ) : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 50 * eta k := by
  have h : (1 : ℝ) ≤ 2 ^ (200 * k) := one_le_pow₀ (by norm_num)
  unfold eta
  rw [← mul_div_assoc, div_mul_eq_mul_div, one_mul, div_div, ← pow_add]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem eta_mono {k l : ℕ} (h : k ≤ l) : eta k ≤ eta l := by
  unfold eta
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
theorem eta_le {k : ℕ} (hk : k ≤ 3) : eta k ≤ 1 / 2 ^ 350 := by
  refine (eta_mono hk).trans ?_
  unfold eta
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]

/-- `X` is within `e·x + η_k` of `x ≥ 0`. -/
def Rt (e : ℝ) (k : ℕ) (X : Binary64) (x : ℝ) : Prop := Fin64 X ∧ 0 ≤ x ∧ |val X - x| ≤ e * x + eta k

theorem Rt.mono {e f : ℝ} {k l : ℕ} {X : Binary64} {x : ℝ} (h : Rt e k X x) (he : e ≤ f) (hk : k ≤ l) : Rt f l X x :=
  ⟨h.1, h.2.1, h.2.2.trans (add_le_add (mul_le_mul_of_nonneg_right he h.2.1) (eta_mono hk))⟩

/-- Another `x` nearby. -/
theorem Rt.near {e d : ℝ} {k : ℕ} {X : Binary64} {x y : ℝ} (h : Rt e k X x) (he : 0 ≤ e) (he1 : e ≤ 1 / 2 ^ 20) (hy : 0 ≤ y)
    (d0 : 0 ≤ d) (hxy : |x - y| ≤ d * y) : Rt (e + d * (1 + 1 / 2 ^ 20)) k X y := by
  refine ⟨h.1, hy, ?_⟩
  have h1 := abs_sub_le (val X) x y
  have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hxy).2 he
  have h3 := mul_le_mul_of_nonneg_right he1 (mul_nonneg d0 hy)
  have := h.2.2
  linarith only [h1, h2, h3, this, hxy]

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 400) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem rnd_rt {e : ℝ} {k : ℕ} {z x : ℝ} (_e0 : 0 ≤ e) (e1 : e ≤ 1) (hx : 0 ≤ x) (hx2 : x ≤ 2 ^ 398) (hk : k ≤ 3)
    (h : |z - x| ≤ e * x + 1 / 4 * eta k) :
    |z| ≤ 2 ^ 400 ∧ |Model.roundAt fmt z - x| ≤ (e + 1 / 2 ^ 52) * x + eta k := by
  have h0 := eta_pos k
  have h1 := eta_le hk
  have h2 := eta_ge k
  have h3 := abs_sub_abs_le_abs_sub z x
  rw [abs_of_nonneg hx] at h3
  have h4 := mul_le_mul_of_nonneg_right e1 hx
  have h5 := rn64 z
  have h6 := abs_sub_le (Model.roundAt fmt z) z x
  have b : (1 : ℝ) / 2 ^ 350 ≤ 1 := by norm_num
  constructor
  · norm_num at *; linarith only [h, h1, h3, h4, hx2, b]
  · norm_num at h h2 h3 h4 h5 h6 ⊢
    linarith only [h, h0, h2, h3, h4, h5, h6, hx]

theorem Rt.mul {e f : ℝ} {k : ℕ} {X Y : Binary64} {x y : ℝ} (hX : Rt e k X x) (hY : Rt f k Y y) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 24)
    (f0 : 0 ≤ f) (f1 : f ≤ 1 / 2 ^ 24) (hx : x ≤ 2 ^ 190) (hy : y ≤ 2 ^ 190) (hk : k ≤ 2) :
    Rt (e + f + 1 / 2 ^ 44) (k + 1) (X * Y) (x * y) := by
  obtain ⟨fX, x0, hX⟩ := hX
  obtain ⟨fY, y0, hY⟩ := hY
  have p0 := mul_nonneg x0 y0
  have n0 := eta_pos k
  have n1 : eta k ≤ 1 := (eta_le (by omega)).trans (by norm_num)
  have hp : x * y ≤ 2 ^ 398 := (mul_le_mul hx hy y0 (by positivity)).trans (by norm_num)
  have h : |val X * val Y - x * y| ≤ (e + f + 1 / 2 ^ 48) * (x * y) + 1 / 4 * eta (k + 1) := by
    have e2 : val X * val Y - x * y = (val X - x) * y + x * (val Y - y) + (val X - x) * (val Y - y) := by ring
    have a1 := mul_le_mul_of_nonneg_right hX y0
    have a2 := mul_le_mul_of_nonneg_left hY x0
    have a3 := mul_le_mul hX hY (abs_nonneg _) (by positivity)
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg x0, abs_of_nonneg y0]
    refine (add_le_add (add_le_add a1 a2) a3).trans ?_
    rw [eta_succ]
    have b1 := mul_le_mul_of_nonneg_right (mul_le_mul e1 f1 f0 (by norm_num)) p0
    have b2 := mul_le_mul_of_nonneg_right hy n0.le
    have b3 := mul_le_mul_of_nonneg_right hx n0.le
    have b4 := mul_le_mul_of_nonneg_right (f1.trans (by norm_num : (1 : ℝ) / 2 ^ 24 ≤ 1)) (mul_nonneg n0.le y0)
    have b5 := mul_le_mul_of_nonneg_right (e1.trans (by norm_num : (1 : ℝ) / 2 ^ 24 ≤ 1)) (mul_nonneg x0 n0.le)
    have b6 := mul_le_mul_of_nonneg_right n1 n0.le
    generalize eta k = n at *
    norm_num at b1 b2 b3 b4 b5 b6 ⊢
    linarith only [b1, b2, b3, b4, b5, b6, n0]
  have c1 : e + f + 1 / 2 ^ 48 ≤ 1 := by norm_num at e1 f1 ⊢; linarith only [e1, f1]
  obtain ⟨r1, r2⟩ := rnd_rt (by positivity) c1 p0 hp (by omega : k + 1 ≤ 3) h
  have fm := mul_fin fX fY (big r1)
  refine ⟨fm, p0, ?_⟩
  rw [mul_val fm]
  refine r2.trans ?_
  have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44 - 1 / 2 ^ 48 - 1 / 2 ^ 52) p0
  linarith only [this]

theorem Rt.div {e f : ℝ} {k : ℕ} {X Y : Binary64} {x y : ℝ} (hX : Rt e k X x) (hY : Rt f k Y y) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 24)
    (f0 : 0 ≤ f) (f1 : f ≤ 1 / 2 ^ 24) (hx : x ≤ 2 ^ 190) (hy : 1 / 2 ≤ y) (hk : k ≤ 2) :
    Rt (e + f + 1 / 2 ^ 44) (k + 1) (X / Y) (x / y) := by
  obtain ⟨fX, x0, hX⟩ := hX
  obtain ⟨fY, y0, hY⟩ := hY
  have y1 : 0 < y := by linarith only [hy]
  have n0 := eta_pos k
  have n1 : eta k ≤ 1 / 2 ^ 350 := eta_le (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = x / y := ⟨_, rfl⟩
  have ex : x = q * y := by rw [hq]; field_simp
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q2 : q ≤ 2 * x := by rw [hq, div_le_iff₀ y1]; linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [x0] : 0 ≤ 2 * x)]
  have hY' : |val Y - y| ≤ 1 / 2 ^ 23 * y := by
    have := mul_le_mul_of_nonneg_right f1 y0
    norm_num at n1 this ⊢; linarith only [hY, n1, this, hy]
  have Yl : (1 - 1 / 2 ^ 23) * y ≤ val Y := by linarith only [(abs_le.1 hY').1]
  have Y0 : 0 < val Y := lt_of_lt_of_le (by positivity) Yl
  have h : |val X / val Y - x / y| ≤ (e + f + 1 / 2 ^ 45) * (x / y) + 1 / 4 * eta (k + 1) := by
    rw [← hq]
    have e2 : val X / val Y - q = ((val X - x) - q * (val Y - y)) / val Y := by rw [ex]; field_simp; ring
    rw [e2, abs_div, abs_of_pos Y0, div_le_iff₀ Y0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg q0]
    refine (add_le_add hX (mul_le_mul_of_nonneg_left hY q0)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Yl (add_nonneg (mul_nonneg (by positivity) q0) (by have := eta_pos (k + 1); positivity)))
    rw [eta_succ]
    have p0 := mul_nonneg q0 y0
    have b1 := mul_le_mul_of_nonneg_right (add_le_add e1 f1) p0
    have b2 := mul_le_mul_of_nonneg_right (q2.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) n0.le
    have b3 := mul_le_mul_of_nonneg_left hy n0.le
    rw [ex]
    generalize eta k = n at *
    norm_num at b1 b2 b3 ⊢
    linarith only [b1, b2, b3, n0, p0]
  have c1 : e + f + 1 / 2 ^ 45 ≤ 1 := by norm_num at e1 f1 ⊢; linarith only [e1, f1]
  have hp : x / y ≤ 2 ^ 398 := by rw [← hq]; norm_num at q2 hx ⊢; linarith only [q2, hx]
  have p0 : 0 ≤ x / y := by rw [← hq]; exact q0
  obtain ⟨r1, r2⟩ := rnd_rt (by positivity) c1 p0 hp (by omega : k + 1 ≤ 3) h
  have fm := div_fin fX fY Y0.ne' (big r1)
  refine ⟨fm, p0, ?_⟩
  rw [div_val fY fm]
  refine r2.trans ?_
  have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44 - 1 / 2 ^ 45 - 1 / 2 ^ 52) p0
  linarith only [this]

/-- The absolute part leaves a value that is not tiny. -/
theorem Rt.low {e : ℝ} {k : ℕ} {X : Binary64} {x : ℝ} (h : Rt e k X x) (hk : k ≤ 3) (hx : 1 / 2 ^ 300 ≤ x) : Rt (e + 1 / 2 ^ 48) 0 X x := by
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have h1 := eta_le hk
  have h2 : (1 : ℝ) / 2 ^ 350 ≤ 1 / 2 ^ 48 * (1 / 2 ^ 300) := by
    rw [div_mul_div_comm, one_mul, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
  linarith only [h1, h2, h3, eta_pos 0]

/-- A binary64 within `2^-26` of a `v`, `0 ≤ v ≤ 1`, up to `2^-152`, rounded to binary32 is within an ulp of `v`. -/
theorem rnd26 {y : Binary64} {v : ℝ} (fy : Fin64 y) (v0 : 0 ≤ v) (v1 : v ≤ 1) (h : |val y - v| ≤ 1 / 2 ^ 26 * v + 1 / 2 ^ 152) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  have hy : |val y| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val y) v
    rw [abs_of_nonneg v0] at this
    norm_num at h ⊢; linarith only [this, h, v1]
  obtain ⟨f, e⟩ := rnd_spec fy hy
  refine ⟨f, ?_⟩
  rw [e, zpow_zero, one_mul]
  refine F32.faithful ?_
  have h1 := F32.ulp_ge v
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [abs_of_nonneg v0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  norm_num at h h1 h2 ⊢
  linarith only [h, h1, h2, v0]

/-- The end of a chain: `X` rounded to binary32. -/
theorem rt_rnd {e : ℝ} {k : ℕ} {X : Binary64} {x : ℝ} (h : Rt e k X x) (he : e ≤ 1 / 2 ^ 26) (hk : k ≤ 3) (x1 : x ≤ 1) :
    F32.Fin32 (rndF X) ∧ |F32.val (rndF X) - x| ≤ 2 ^ (0 : ℤ) * F32.ulp x := by
  refine rnd26 h.1 h.2.1 x1 (h.2.2.trans (add_le_add (mul_le_mul_of_nonneg_right he h.2.1) ((eta_le hk).trans ?_)))
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- And `1 - X`, where `e·x` is less than `2^-26·(1 - x)`. -/
theorem rt_rnd_sub {e : ℝ} {k : ℕ} {O X : Binary64} {x : ℝ} (hO : Fin64 O ∧ val O = 1) (h : Rt e k X x) (hk : k ≤ 3) (x1 : x ≤ 1)
    (he : e * x ≤ (1 / 2 ^ 26 - 1 / 2 ^ 45) * (1 - x)) :
    F32.Fin32 (rndF (O - X)) ∧ |F32.val (rndF (O - X)) - (1 - x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (1 - x) := by
  obtain ⟨fX, x0, hX⟩ := h
  have n1 := eta_le hk
  have hz : |1 - val X - (1 - x)| ≤ (1 / 2 ^ 26 - 1 / 2 ^ 45) * (1 - x) + 1 / 2 ^ 350 := by
    rw [show 1 - val X - (1 - x) = -(val X - x) by ring, abs_neg]
    linarith only [hX, he, n1]
  have t := abs_sub_abs_le_abs_sub (1 - val X) (1 - x)
  rw [abs_of_nonneg (by linarith only [x1] : 0 ≤ 1 - x)] at t
  have fs := sub_fin hO.1 fX (by rw [hO.2]; refine big (le_trans ?_ (by norm_num : (2 : ℝ) ≤ 2 ^ 400)); norm_num at hz t ⊢; linarith only [hz, t, x0, x1])
  have r := rn64 (1 - val X)
  have e1 : val (O - X) = Model.roundAt fmt (1 - val X) := by rw [sub_val fs, hO.2]
  refine rnd26 fs (by linarith only [x1]) (by linarith only [x0]) ?_
  rw [e1]
  have s := abs_sub_le (Model.roundAt fmt (1 - val X)) (1 - val X) (1 - x)
  norm_num at r s hz t ⊢
  linarith only [r, s, hz, t, x1]

end Mathri.Special.GammaInc
