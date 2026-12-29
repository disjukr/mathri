/-
Relative errors in units of `2^-53` (`Rl`) and how binary64 products, quotients and square roots add them, for magnitudes from `2^-990` to
`2^1000`: `x² - n²` and its cube are far outside the range of `Mathri.F64.mul_ok`.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `v` is within `k·2^-53` of `V`, relatively. -/
def Rl (v V k : ℝ) : Prop := |v - V| ≤ k / 2 ^ 53 * |V|

theorem Rl.refl (v : ℝ) : Rl v v 0 := by simp [Rl]

theorem Rl.mono {v V k k' : ℝ} (h : Rl v V k) (hk : k ≤ k') : Rl v V k' :=
  h.trans (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg V))

theorem Rl.pos {v V k : ℝ} (h : Rl v V k) (hV : 0 < V) (hk : k ≤ 1024) : V * (1 - 1 / 2 ^ 43) ≤ v ∧ v ≤ V * (1 + 1 / 2 ^ 43) := by
  have h' := h.mono hk
  rw [Rl, abs_of_pos hV, abs_le] at h'
  norm_num at h' ⊢
  constructor <;> linarith only [h'.1, h'.2]

theorem Rl.size {v V k : ℝ} (h : Rl v V k) (hk : k ≤ 1024) : |V| / 2 ≤ |v| ∧ |v| ≤ 2 * |V| := by
  have h' := h.mono hk
  rw [Rl] at h'
  have a := abs_sub_abs_le_abs_sub v V
  have b := abs_sub_abs_le_abs_sub V v
  rw [abs_sub_comm V v] at b
  have p := abs_nonneg V
  norm_num at h' ⊢
  constructor <;> linarith only [h', a, b, p]

theorem Rl.trans {v W V a b : ℝ} (h1 : Rl v W a) (h2 : Rl W V b) (a0 : 0 ≤ a) (a1 : a ≤ 1024) (b1 : b ≤ 1024) :
    Rl v V (a + b + 1 / 1000) := by
  have hW := (h2.size b1).2
  have t := abs_sub_le v W V
  rw [Rl] at h1 h2 ⊢
  have p := abs_nonneg V
  have h2' : |W| ≤ (1 + b / 2 ^ 53) * |V| := by
    have := abs_sub_abs_le_abs_sub W V
    linarith only [this, h2]
  have h1' := h1.trans (mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ a / 2 ^ 53))
  have q : a * b ≤ 1024 * 1024 := by
    rcases le_total 0 b with b0 | b0
    · exact mul_le_mul a1 b1 b0 (by norm_num)
    · exact (mul_nonpos_of_nonneg_of_nonpos a0 b0).trans (by norm_num)
  have q' := mul_le_mul_of_nonneg_right q p
  calc _ ≤ a / 2 ^ 53 * ((1 + b / 2 ^ 53) * |V|) + b / 2 ^ 53 * |V| := t.trans (add_le_add h1' h2)
    _ = (a + b) / 2 ^ 53 * |V| + a * b * |V| / 2 ^ 106 := by ring
    _ ≤ (a + b) / 2 ^ 53 * |V| + 1 / 1000 / 2 ^ 53 * |V| := by norm_num at q' ⊢; linarith only [q', p]
    _ = _ := by ring

theorem Rl.mul {a A b B k l : ℝ} (ha : Rl a A k) (hb : Rl b B l) (k0 : 0 ≤ k) (k1 : k ≤ 1024) (l1 : l ≤ 1024) :
    Rl (a * b) (A * B) (k + l + 1 / 1000) := by
  refine Rl.trans (W := A * b) ?_ ?_ k0 k1 l1
  · rw [Rl, ← sub_mul, abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  · rw [Rl, ← mul_sub, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (le_of_eq (by ring))

theorem Rl.inv {b B l : ℝ} (hb : Rl b B l) (l0 : 0 ≤ l) (l1 : l ≤ 1000) (hB : B ≠ 0) : Rl b⁻¹ B⁻¹ (l + 1 / 1000) := by
  have B0 := abs_pos.2 hB
  have h1 : (1 - l / 2 ^ 53) * |B| ≤ |b| := by
    have := abs_sub_abs_le_abs_sub B b
    rw [Rl, abs_sub_comm] at hb; linarith only [this, hb]
  have hc : 0 < 1 - l / 2 ^ 53 := by rw [sub_pos, div_lt_one (by norm_num)]; exact l1.trans_lt (by norm_num)
  have b0 : 0 < |b| := (mul_pos hc B0).trans_le h1
  have hb0 : b ≠ 0 := abs_pos.1 b0
  rw [Rl] at hb ⊢
  rw [show b⁻¹ - B⁻¹ = -(b - B) * (b⁻¹ * B⁻¹) by field_simp; ring, abs_mul, abs_neg, abs_mul, abs_inv, abs_inv]
  have k1 : l / 2 ^ 53 ≤ (l + 1 / 1000) / 2 ^ 53 * (1 - l / 2 ^ 53) := by
    have p : l * l ≤ 1000 * 1000 := mul_le_mul l1 l1 l0 (by norm_num)
    have e : (l + 1 / 1000) / 2 ^ 53 * (1 - l / 2 ^ 53) = l / 2 ^ 53 + (1 / 1000 / 2 ^ 53 - l * l / 2 ^ 106 - l / 1000 / 2 ^ 106) := by ring
    rw [e]; norm_num at p ⊢; linarith only [p, l1]
  calc |b - B| * (|b|⁻¹ * |B|⁻¹) ≤ l / 2 ^ 53 * |B| * (|b|⁻¹ * |B|⁻¹) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = l / 2 ^ 53 * |b|⁻¹ := by field_simp
    _ ≤ (l + 1 / 1000) / 2 ^ 53 * |B|⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ b0 B0]
      calc l / 2 ^ 53 * |B| ≤ (l + 1 / 1000) / 2 ^ 53 * (1 - l / 2 ^ 53) * |B| := mul_le_mul_of_nonneg_right k1 B0.le
        _ = (l + 1 / 1000) / 2 ^ 53 * ((1 - l / 2 ^ 53) * |B|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem Rl.sqrt {a A k : ℝ} (h : Rl a A k) (k1 : k ≤ 1000) (hA : 0 < A) : Rl (√a) (√A) (k / 2 + 1 / 1000) := by
  have hc := h.pos hA (k1.trans (by norm_num))
  have a0 : 0 < a := (mul_pos hA (by norm_num)).trans_le hc.1
  have s0 := Real.sqrt_pos.2 hA
  have r0 := Real.sqrt_pos.2 a0
  have e1 := Real.sq_sqrt hA.le
  have e2 := Real.sq_sqrt a0.le
  have lo : (1 - 1 / 2 ^ 43) * √A ≤ √a := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, e1]; norm_num at hc ⊢; linarith only [hc.1, hA]
  rw [Rl] at h ⊢
  rw [abs_of_pos s0]
  rw [abs_of_pos hA, ← e1, ← e2, show √a ^ 2 - √A ^ 2 = (√a - √A) * (√a + √A) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < √a + √A), e1] at h
  have m := mul_le_mul_of_nonneg_left (add_le_add_left lo (√A)) (abs_nonneg (√a - √A))
  have m2 : |√a - √A| * ((1 - 1 / 2 ^ 43) * √A + √A) ≤ k / 2 ^ 53 * (√A * √A) := by
    rw [Real.mul_self_sqrt hA.le]; exact m.trans h
  have m3 : |√a - √A| * (2 - 1 / 2 ^ 43) ≤ k / 2 ^ 53 * √A := by
    refine le_of_mul_le_mul_right ?_ s0
    calc _ = |√a - √A| * ((1 - 1 / 2 ^ 43) * √A + √A) := by ring
      _ ≤ _ := m2.trans (le_of_eq (by ring))
  have b1 : |√a - √A| ≤ k / 2 ^ 53 * √A := by
    refine le_trans ?_ m3
    exact le_mul_of_one_le_right (abs_nonneg _) (by norm_num)
  have k2 := mul_le_mul_of_nonneg_right k1 s0.le
  have b2 : |√a - √A| ≤ 1000 / 2 ^ 53 * √A := b1.trans (mul_le_mul_of_nonneg_right (by gcongr) s0.le)
  norm_num at m3 b2 ⊢; linarith only [m3, b2, s0]

/-! ## Binary64 -/

/-- The magnitudes on which the rounding error is relative. -/
def Mid (V : ℝ) : Prop := V = 0 ∨ 1 / 2 ^ 990 ≤ |V| ∧ |V| ≤ 2 ^ 1000

theorem rl_rn {z : ℝ} (h : z = 0 ∨ 1 / 2 ^ 1000 ≤ |z|) : Rl (Model.roundAt fmt z) z (1001 / 1000) := by
  rcases h with rfl | h
  · have : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩
    simp [Rl, this]
  · refine (roundAt_err z).trans ?_
    rw [u_eq, show η = 1 / 2 ^ 1075 by rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
    have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 75 * |z| := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
      rw [div_mul_div_comm, one_mul, ← pow_add]
    norm_num at this ⊢; linarith only [this]

private theorem mid_fin {v V k : ℝ} (h : Rl v V k) (hk : k ≤ 1024) (hm : Mid V) : |v| ≤ 2 ^ (1023 : ℤ) ∧ (v = 0 ∨ 1 / 2 ^ 1000 ≤ |v|) := by
  obtain ⟨s1, s2⟩ := h.size hk
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
  rcases hm with rfl | ⟨h1, h2⟩
  · rw [abs_zero, mul_zero] at s2
    have := abs_nonpos_iff.1 s2
    subst this; simp
  · refine ⟨s2.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_), .inr (le_trans ?_ s1)⟩
    · rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    · refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2))
      rw [div_div, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

variable {a b : Binary64} {A B k l : ℝ}

theorem rl_mul (fa : Fin64 a) (fb : Fin64 b) (ha : Rl (val a) A k) (hb : Rl (val b) B l) (k0 : 0 ≤ k) (k1 : k ≤ 500)
    (l1 : l ≤ 500) (hm : Mid (A * B)) : Fin64 (a * b) ∧ Rl (val (a * b)) (A * B) (k + l + 101 / 100) := by
  have h := ha.mul hb k0 (k1.trans (by norm_num)) (l1.trans (by norm_num))
  obtain ⟨h1, h2⟩ := mid_fin h (by linarith only [k1, l1]) hm
  have f := mul_fin fa fb h1
  exact ⟨f, by rw [mul_val f]; exact ((rl_rn h2).trans h (by norm_num) (by norm_num) (by linarith only [k1, l1])).mono (by linarith only [])⟩

theorem rl_div (fa : Fin64 a) (fb : Fin64 b) (ha : Rl (val a) A k) (hb : Rl (val b) B l) (k0 : 0 ≤ k) (l0 : 0 ≤ l) (k1 : k ≤ 500)
    (l1 : l ≤ 500) (hB : B ≠ 0) (hm : Mid (A / B)) : Fin64 (a / b) ∧ Rl (val (a / b)) (A / B) (k + l + 101 / 100) := by
  have h := ha.mul (hb.inv l0 (l1.trans (by norm_num)) hB) k0 (k1.trans (by norm_num)) (by linarith only [l1])
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h
  obtain ⟨h1, h2⟩ := mid_fin h (by linarith only [k1, l1]) hm
  have hb0 : val b ≠ 0 := by
    have := (hb.size (l1.trans (by norm_num))).1
    exact abs_pos.1 ((half_pos (abs_pos.2 hB)).trans_le this)
  have f := div_fin fa fb hb0 h1
  exact ⟨f, by rw [div_val fb f]; exact ((rl_rn h2).trans h (by norm_num) (by norm_num) (by linarith only [k1, l1])).mono (by linarith only [])⟩

theorem rl_sqrt (fa : Fin64 a) (ha : Rl (val a) A k) (k1 : k ≤ 500) (hA : 0 < A) (hm : Mid (√A)) :
    Fin64 (ExecFloat.Binary.sqrt a) ∧ Rl (val (ExecFloat.Binary.sqrt a)) (√A) (k / 2 + 101 / 100) := by
  have a0 : 0 ≤ val a := (mul_nonneg hA.le (by norm_num)).trans (ha.pos hA (k1.trans (by norm_num))).1
  have h := ha.sqrt (k1.trans (by norm_num)) hA
  obtain ⟨h1, h2⟩ := mid_fin h (by linarith only [k1]) hm
  exact ⟨sqrt_fin fa a0, by
    rw [sqrt_val fa a0]; exact ((rl_rn h2).trans h (by norm_num) (by norm_num) (by linarith only [k1])).mono (by linarith only [])⟩

/-- A sum of two nonnegative terms. -/
theorem rl_add (fa : Fin64 a) (fb : Fin64 b) (ha : Rl (val a) A k) (hb : Rl (val b) B k) (k1 : k ≤ 500) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : Mid (A + B)) : Fin64 (a + b) ∧ Rl (val (a + b)) (A + B) (k + 101 / 100) := by
  have h : Rl (val a + val b) (A + B) k := by
    rw [Rl] at ha hb ⊢
    rw [abs_of_nonneg hA] at ha
    rw [abs_of_nonneg hB] at hb
    rw [abs_of_nonneg (add_nonneg hA hB), show val a + val b - (A + B) = val a - A + (val b - B) by ring, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  obtain ⟨h1, h2⟩ := mid_fin h (k1.trans (by norm_num)) hm
  have f := add_fin fa fb h1
  exact ⟨f, by rw [add_val f]; exact ((rl_rn h2).trans h (by norm_num) (by norm_num) (k1.trans (by norm_num))).mono (by linarith only [])⟩

end Mathri.Special.BesselN.F32
