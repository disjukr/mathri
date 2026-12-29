/-
**`K_v` far from 0**: for `v ≥ 0` and `x ≥ 2` or `v ≥ 4`, `√(π/(2R))·e^(-E)·T(3s, h)` with `T = kQ0/3^32` is within
`(h+s)/(2·10^8 - 1)` of `K_v(x)`, relative (`kFar`), so within `6.7·10^-9` (`kFar_num`). The boxes `kC00`, `kC01` cover the domain
(`kcov`): there `h ≥ s/(4(1-s))`, as `v ≥ 0`, and for `s ≥ 2/11`, where `v < 4`, `h² ≤ (1-3s)/(1+s)`, as `x ≥ 2`.
-/
module

public import Mathri.Special.BesselV.FarKErr
public import Mathri.Special.BesselV.FarData
import Mathri.Special.BesselV.Cover
import Mathri.Special.BesselV.Cert.K0P
import Mathri.Special.BesselV.Cert.K0M
import Mathri.Special.BesselV.Cert.K1P
import Mathri.Special.BesselV.Cert.K1M
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

variable {v x : ℝ}

/-- A lower end of `h` in the column `[l, l+1]/A` of `3s`. -/
private def klb (l A : ℤ) : ℚ := l / (4 * (3 * A - l))

private def kup (l A : ℤ) (e : ℚ) : Bool :=
  decide (0 ≤ l ∧ l < A ∧ 0 < A ∧ (1 ≤ e ∨ 6 * A ≤ 11 * l ∧ 0 ≤ e ∧ 3 * A - 3 * l ≤ e ^ 2 * (3 * A + l)))

private theorem kup_ok : ((kC00 ++ kC01).all fun c => kup c.1 c.2.1 (fin (klb c.1 c.2.1) c.2.2)) = true := by decide +kernel

private theorem kchn_ok : ((kC00 ++ kC01).all fun c => chn (klb c.1 c.2.1) c.2.2 && !c.2.2.isEmpty) = true := by decide +kernel

private theorem kcol_ok : chn 0 (colI (kC00 ++ kC01)) = true ∧ 1 ≤ fin 0 (colI (kC00 ++ kC01)) := by decide +kernel

theorem aS_le (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) : aS v x ≤ 1 / 3 := by
  have hR : 2 ≤ aR v x := h.elim (fun h => h.trans (x_le_aR v x)) fun h => by linarith only [b_lt_aR v hx, h]
  rw [aS]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hR])

private theorem kcov (hv : 0 ≤ v) (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) : ∃ c ∈ kC00 ++ kC01, ∃ q ∈ c.2.2,
    ((c.1 : ℝ) ≤ c.2.1 * (3 * aS v x) ∧ c.2.1 * (3 * aS v x) ≤ c.1 + 1) ∧ (q.1 : ℝ) ≤ q.2 * aH v x ∧ q.2 * aH v x ≤ q.1 + 1 := by
  have s0 := aS_pos v hx
  have s1 := aS_le hx h
  have sR := aS_mul v hx
  have R0 := aR_pos v hx
  refine cover_spec (lb := klb) kcol_ok.1 (by decide) kchn_ok (by rw [Rat.cast_zero]; linarith only [s0])
    (le_trans (by linarith only [s1]) (by exact_mod_cast kcol_ok.2 : (1 : ℝ) ≤ _)) fun c hc A0 c0 _ => ?_
  have k := List.all_eq_true.1 kup_ok c hc
  generalize fin (klb c.1 c.2.1) c.2.2 = e at *
  obtain ⟨l, A, L⟩ := c
  simp only [kup, decide_eq_true_eq] at k c0 A0 ⊢
  obtain ⟨l0, lA, -, k⟩ := k
  have A0' : (0 : ℝ) < A := by exact_mod_cast A0
  have l0' : (0 : ℝ) ≤ l := by exact_mod_cast l0
  have lA' : (l : ℝ) < A := by exact_mod_cast lA
  have h0 := aH_pos hv hx
  constructor
  · -- `s ≤ 4h(1-s)`
    have a1 : 1 / 4 ≤ aH v x * aR v x := by
      have a2 : aH v x * (aR v x + x) = v + 1 / 2 := by rw [aH, div_mul_cancel₀ _ (add_pos R0 hx).ne']
      have a3 := mul_le_mul_of_nonneg_left (x_le_aR v x) h0.le
      linarith only [a2, a3, hv]
    have a4 := mul_le_mul_of_nonneg_left a1 s0.le
    rw [mul_left_comm, sR] at a4
    rw [klb]; push_cast
    rw [div_le_iff₀ (by linarith only [lA', A0', l0'])]
    have a5 := mul_le_mul_of_nonneg_left c0 (by linarith only [h0] : 0 ≤ 1 + 4 * aH v x)
    have a6 := mul_le_mul_of_nonneg_left a4 A0'.le
    linarith only [a5, a6]
  · rcases k with k | ⟨k1, k2, k3⟩
    · exact (aH_lt v hx).le.trans (by exact_mod_cast k)
    · have k1' : (6 * A : ℝ) ≤ 11 * l := by exact_mod_cast k1
      have k2' : (0 : ℝ) ≤ e := by exact_mod_cast k2
      have k3' : (3 * A - 3 * l : ℝ) ≤ e ^ 2 * (3 * A + l) := by exact_mod_cast k3
      have hs2 : 2 / 11 ≤ aS v x := by
        rw [← mul_le_mul_iff_right₀ (by linarith only [A0'] : (0 : ℝ) < 3 * A)]; linarith only [k1', c0]
      have x2 : 2 ≤ x := by
        rcases h with h | h
        · exact h
        · exfalso
          have := mul_lt_mul_of_pos_left (b_lt_aR v hx) s0
          have := mul_le_mul_of_nonneg_left h s0.le
          linarith
      -- `c·(1-s) ≥ 2s`
      have b1 : 2 * aS v x ≤ aC v x * (1 - aS v x) := by
        rw [← sR, mul_left_comm, ← x_eq v hx]; linarith only [mul_le_mul_of_nonneg_left x2 s0.le]
      have b2 : aC v x * (1 + aH v x ^ 2) = 1 - aH v x ^ 2 := by rw [aC_eq v hx]; field_simp
      have b3 : aH v x ^ 2 * (1 + aS v x) ≤ 1 - 3 * aS v x := by
        have := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ 1 + aH v x ^ 2)
        have e1 : aC v x * (1 - aS v x) * (1 + aH v x ^ 2) = (1 - aS v x) * (1 - aH v x ^ 2) := by rw [← b2]; ring
        rw [e1] at this
        linarith only [this]
      refine le_of_sq_le_sq ?_ k2'
      have d1 := mul_le_mul_of_nonneg_left b3 (by linarith only [A0'] : (0 : ℝ) ≤ 3 * A)
      have d2 := mul_le_mul_of_nonneg_left c0 (by linarith only [sq_nonneg (aH v x)] : 0 ≤ 3 + aH v x ^ 2)
      rw [← mul_le_mul_iff_left₀ (by linarith only [A0', l0'] : (0 : ℝ) < 3 * A + l)]
      linarith only [d1, d2, k3']

/-- The residual polynomial is small on the domain. -/
theorem kres_ok (hv : 0 ≤ v) (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) :
    |200000001 * ev2 (3 * aS v x) (aH v x) (kL kQ0)| ≤ ev2 (3 * aS v x) (aH v x) (kW kQ0) := by
  obtain ⟨⟨l, A, L⟩, hc, ⟨r, B⟩, hq, ⟨a0, a1⟩, b0, b1⟩ := kcov hv hx h
  have p := colsOK_spec (colsOK_append Cert.K0P.p00 Cert.K1P.p01) hc hq a0 a1 b0 b1
  have m := colsOK_spec (colsOK_append Cert.K0M.m00 Cert.K1M.m01) hc hq a0 a1 b0 b1
  rw [pad2_ev, ad2_ev] at p m
  push_cast at p m
  exact abs_le.2 ⟨by linarith only [p], by linarith only [m]⟩

theorem kQ0_zero : ev2 0 0 kQ0 = 3 ^ 32 := by
  simp only [kQ0, ev2, ev1, zero_mul, add_zero]; norm_num

/-- **The error of the approximation.** -/
theorem kFar (hv : 0 ≤ v) (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) :
    |kT kQ0 v x / 3 ^ 32 - kV v x| ≤ (aH v x + aS v x) / (2 * 10 ^ 8 - 1) * kV v x := by
  have h1 := aH_lt v hx
  have s1 := aS_lt v hx
  have hy : ∀ y, x ≤ y → 0 < y ∧ (2 ≤ y ∨ 4 ≤ v) := fun y hy => ⟨hx.trans_le hy, h.imp (fun h => h.trans hy) id⟩
  have k := kT_err (M := kQ0) (N := 200000001) (x₀ := x) hv hx h (fun y a => (aS_le (hy y a).1 (hy y a).2).trans (by norm_num))
    (by rw [kQ0_zero]; positivity) (by linarith only [h1, s1]) (fun y a => kres_ok hv (hy y a).1 (hy y a).2) le_rfl
  rw [kQ0_zero] at k
  refine k.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (add_pos (aH_pos hv hx) (aS_pos v hx)).le (by norm_num) ?_) (kV_pos v hx).le)
  linarith only [h1, s1]

theorem kFar_num (hv : 0 ≤ v) (hx : 0 < x) (h : 2 ≤ x ∨ 4 ≤ v) : |kT kQ0 v x / 3 ^ 32 - kV v x| ≤ 67 / 10 ^ 10 * kV v x := by
  refine (kFar hv hx h).trans (mul_le_mul_of_nonneg_right ?_ (kV_pos v hx).le)
  rw [div_le_iff₀ (by norm_num)]
  have := aH_lt v hx
  have := aS_le hx h
  norm_num
  linarith

end Mathri.Special.BesselV
