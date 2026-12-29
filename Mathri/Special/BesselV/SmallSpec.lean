/-
**`K_v` for `x ≤ 2`, `v ≤ 4`**: the rows `sH k`, `sG k` with their certificates (`kSmall`), started at `x = 2` from `mQ` (`mQ_two`).
-/
module

public import Mathri.Special.BesselV.SmallRow
public import Mathri.Special.BesselV.SmallData
import Mathri.Special.BesselV.Cert.M
import Mathri.Special.BesselV.Cert.S0
import Mathri.Special.BesselV.Cert.S1
import Mathri.Special.BesselV.Cert.S2
import Mathri.Special.BesselV.Cert.S3
import Mathri.Special.BesselV.Cert.S4
import Mathri.Special.BesselV.Cert.S5
import Mathri.Special.BesselV.Cert.S6
import Mathri.Special.BesselV.Cert.S7
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

private theorem full_spec {X Y : ℚ} {C : List (ℤ × ℤ × List (ℤ × ℤ))} {n m : ℕ} {M : List (List ℤ)} (hC : fullOK X Y C = true)
    (h : colsOK n m C M = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ X) (b0 : 0 ≤ b) (b1 : b ≤ Y) : 0 ≤ ev2 a b M := by
  simp only [fullOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := hC
  obtain ⟨⟨l, A, L⟩, hc, ⟨r, B⟩, hq, ⟨u0, u1⟩, v0, v1⟩ := cover_spec (lb := fun _ _ => 0) k1 k2 k4 (by rw [Rat.cast_zero]; exact a0)
    (a1.trans (by exact_mod_cast k3)) (b := b) fun c hc _ _ _ => by
      have k := List.all_eq_true.1 k5 c hc
      simp only [decide_eq_true_eq] at k
      exact ⟨by rw [Rat.cast_zero]; exact b0, b1.trans (by exact_mod_cast k)⟩
  exact colsOK_spec h hc hq u0 u1 v0 v1

private theorem mQ_zero (w : ℝ) : ev2 0 w mQ = 3 ^ 42 := by
  simp only [mQ, ev2, ev1, zero_mul, add_zero, Int.cast_zero, mul_zero]; norm_num

private theorem mQ_low {z w : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 4) : 9 / 10 * 3 ^ 42 ≤ ev2 z w mQ := by
  obtain ⟨n, m, C, h1, h2⟩ := Cert.M.low
  have := full_spec (b := w / 4) h1 h2 z0 (by push_cast; exact z1) (by linarith only [w0]) (by push_cast; linarith only [w1])
  rw [cut2_ev, ad2_ev, sc42_ev, mul_div_cancel₀ w four_ne_zero] at this
  simp only [ev2, ev1] at this
  push_cast at this
  linarith only [this]

/-- **`K_v` from `x = 2` on, `v ≤ 1`.** -/
theorem kMid {v x : ℝ} (hv : 0 ≤ v) (h1 : v ≤ 1) (hx : 2 ≤ x) : |mT mQ v x / 3 ^ 42 - kV v x| ≤ 1 / 10 ^ 10 / (6 * x) * kV v x := by
  have w0 : 0 ≤ 4 * v ^ 2 := by positivity
  have w1 : 4 * v ^ 2 ≤ 4 := by linarith only [pow_le_one₀ hv h1 (n := 2)]
  refine mid_err hv (by positivity) (by norm_num) (mQ_zero _) (fun z z0 z1 => ?_) (fun z z0 z1 => mQ_low z0 z1 w0 w1) hx
  obtain ⟨n, m, C, h1, h2⟩ := Cert.M.res
  have := absOK_spec (b := v ^ 2) h1 h2 (by norm_num) z0 (by push_cast; exact z1) (sq_nonneg v) (by push_cast; linarith only [w1])
  rw [sc42_ev] at this
  push_cast at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num)]
  linarith only [this, abs_nonneg (ev2 z (4 * v ^ 2) (mL mQ))]

private theorem mQ_two (v : ℝ) (hv : 0 ≤ v) (h1 : v ≤ 1) : |ev1 (4 * v ^ 2) (atA1 mQ) - 3 ^ 42 * kap v| ≤ 3 ^ 42 / 10 ^ 11 * kap v := by
  have h := kMid hv h1 le_rfl
  have g0 := gK_pos (two_pos (α := ℝ))
  have k0 := kap_pos v
  rw [mT, div_self two_ne_zero, show kV v 2 = gK 2 * kap v by rw [kap]; field_simp, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos g0,
    mul_left_comm, mul_le_mul_iff_right₀ g0] at h
  rw [atA1_ev, show ev2 1 (4 * v ^ 2) mQ - 3 ^ 42 * kap v = 3 ^ 42 * (ev2 1 (4 * v ^ 2) mQ / 3 ^ 42 - kap v) by field_simp, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 3 ^ 42), div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
  rw [mul_comm, ← mul_one_div (kap v)]
  exact mul_le_mul_of_nonneg_left (by norm_num) k0.le

theorem kap_ge (v : ℝ) : 89 / 100 ≤ kap v := by
  have g0 := gK_pos (two_pos (α := ℝ))
  have h1 : kap 0 ≤ kap v := div_le_div_of_nonneg_right (kV_mono (by rw [abs_zero]; exact abs_nonneg v) two_pos) g0.le
  have h2 := (abs_le.1 (mQ_two 0 le_rfl zero_le_one)).2
  have h3 := mQ_low (z := 1) (w := 4 * 0 ^ 2) zero_le_one le_rfl (by norm_num) (by norm_num)
  rw [atA1_ev] at h2
  have h4 : 3 ^ 42 * (9 / 10) ≤ 3 ^ 42 * (kap 0 * (1 + 1 / 10 ^ 11)) := by linarith only [h2, h3]
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  norm_num at h5
  linarith only [h1, h5]

private theorem rows (k : ℕ) (hk : k < 8) : RowOK k (sH k) (sG k) (atA1 mQ) := by
  interval_cases k
  · exact ⟨Cert.S0.a, Cert.S0.b, Cert.S0.val, Cert.S0.slope, fun _ => Cert.S0.div⟩
  · exact ⟨Cert.S1.a, Cert.S1.b, Cert.S1.val, Cert.S1.slope, fun h => absurd h (by norm_num)⟩
  · exact ⟨Cert.S2.a, Cert.S2.b, Cert.S2.val, Cert.S2.slope, fun h => absurd h (by norm_num)⟩
  · exact ⟨Cert.S3.a, Cert.S3.b, Cert.S3.val, Cert.S3.slope, fun h => absurd h (by norm_num)⟩
  · exact ⟨Cert.S4.a, Cert.S4.b, Cert.S4.val, Cert.S4.slope, fun h => absurd h (by norm_num)⟩
  · exact ⟨Cert.S5.a, Cert.S5.b, Cert.S5.val, Cert.S5.slope, fun h => absurd h (by norm_num)⟩
  · exact ⟨Cert.S6.a, Cert.S6.b, Cert.S6.val, Cert.S6.slope, fun h => absurd h (by norm_num)⟩
  · exact ⟨Cert.S7.a, Cert.S7.b, Cert.S7.val, Cert.S7.slope, fun h => absurd h (by norm_num)⟩

/-- **The error of the approximation**, `v = (k + a)/2`. -/
theorem kSmall {k : ℕ} {a x : ℝ} (hk : k < 8) (a0 : 0 ≤ a) (a1 : a ≤ 1) (hx : 0 < x) (h2 : x ≤ 2) :
    |rK k (sH k) (sG k) a x - kV ((k + a) / 2) x| ≤ 36 / 10 ^ 10 * kV ((k + a) / 2) x :=
  row_err (rows k hk) hk mQ_two (kap_ge _) a0 a1 hx h2

end Mathri.Special.BesselV
