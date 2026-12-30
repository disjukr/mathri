/-
A pair times a power of 2 (`pSc`): exact upwards (`Da.up`), within `2^-1000` downwards (`Da.down`).
-/
module

public import Mathri.Special.BetaincReg.F64.DW
public import Mathri.Special.F64.WpMore
import Mathri.Special.F64.RootScale
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.RootFaithful

set_option exponentiation.threshold 2000

variable {c : Binary64} {p : Pair} {X E : ℝ}

private theorem hi1000 {z : ℝ} (h : |z| ≤ 2 ^ 1000) : |z| ≤ 2 ^ (1000 : ℤ) := by exact_mod_cast h

/-- **Upwards.** -/
theorem Da.up {m : ℕ} (h : Da E p X) (fc : Fin64 c) (vc : val c = 2 ^ m) (hb : |val p.1| * 2 ^ m ≤ 2 ^ 1000) :
    Da (E * 2 ^ m) (pSc p c) (X * 2 ^ m) ∧ (Nm p → Nm (pSc p c)) := by
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have vc' : val c = 2 ^ (m : ℤ) := by rw [vc, zpow_natCast]
  have b1 : |val p.1 * 2 ^ (m : ℤ)| ≤ 2 ^ 1000 := by rw [zpow_natCast, abs_mul, abs_of_pos P0]; exact hb
  have b2 : |val p.2 * 2 ^ (m : ℤ)| ≤ 2 ^ 1000 := by
    rw [zpow_natCast, abs_mul, abs_of_pos P0]
    refine le_trans (mul_le_mul_of_nonneg_right (h.sh.trans (div_le_self (abs_nonneg _) (by norm_num))) P0.le) hb
  obtain ⟨f1, v1⟩ := scale_exact h.fh fc vc' (onGrid_scale_up (onGrid_val h.fh) (by positivity)) (hi1000 b1)
  obtain ⟨f2, v2⟩ := scale_exact h.fl fc vc' (onGrid_scale_up (onGrid_val h.fl) (by positivity)) (hi1000 b2)
  rw [zpow_natCast] at v1 v2
  refine ⟨⟨f1, f2, ?_, ?_⟩, fun n => ?_⟩
  · show |val (p.2 * c)| ≤ |val (p.1 * c)| / _
    rw [v1, v2, abs_mul, abs_mul, abs_of_pos P0, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h.sh P0.le
  · show |val (p.1 * c) + val (p.2 * c) - _| ≤ _
    rw [v1, v2, show val p.1 * 2 ^ m + val p.2 * 2 ^ m - X * 2 ^ m = (val p.1 + val p.2 - X) * 2 ^ m by ring, abs_mul, abs_of_pos P0]
    exact mul_le_mul_of_nonneg_right h.err P0.le
  · show |val (p.2 * c)| ≤ |val (p.1 * c)| / _
    rw [v1, v2, abs_mul, abs_mul, abs_of_pos P0, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right n P0.le

/-- One double, downwards. -/
theorem down1 {m : ℕ} {z : Binary64} (fz : Fin64 z) (fc : Fin64 c) (vc : val c = 1 / 2 ^ m) (hz : |val z| ≤ 2 ^ 1000) :
    Fin64 (z * c) ∧ |val (z * c) - val z / 2 ^ m| ≤ 1 / 2 ^ 1074 ∧ (1 / 2 ^ 1022 ≤ |val z / 2 ^ m| → val (z * c) = val z / 2 ^ m) ∧
      (|val z / 2 ^ m| ≤ 1 / 2 ^ 1076 → val (z * c) = 0) ∧
      (|val z / 2 ^ m| ≤ 1 / 2 ^ 1075 → |val (z * c)| ≤ 5 / 2 ^ 1076) := by
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have P1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have e : val z * val c = val z / 2 ^ m := by rw [vc]; ring
  have a : |val z / 2 ^ m| ≤ 2 ^ 1000 := by rw [abs_div, abs_of_pos P0]; exact (div_le_self (abs_nonneg _) P1).trans hz
  obtain ⟨f, v, -⟩ := op_mul fz fc (by rw [e]; exact a)
  rw [e] at v
  have ex : 1 / 2 ^ 1022 ≤ |val z / 2 ^ m| → val (z * c) = val z / 2 ^ m := fun h => by
    have z1 : val z / 2 ^ m = val z * 2 ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast]; rfl
    rw [v]
    refine roundAt_of_onGrid ?_
    rw [z1]
    refine onGrid_scale_down (k := (m : ℤ) - 1022) (onGrid_val fz) ?_ (by omega)
    rw [abs_div, abs_of_pos P0, le_div_iff₀ P0] at h
    refine le_trans (le_of_eq ?_) h
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    rw [show (1022 : ℤ) = ((1022 : ℕ) : ℤ) by norm_num, zpow_natCast]; ring
  have er := roundAt_err (val z / 2 ^ m)
  rw [← v] at er
  have hu : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  have hη : η = 1 / 2 ^ 1075 := by unfold η; norm_num
  rw [hu, hη] at er
  have small : |val z / 2 ^ m| ≤ 1 / 2 ^ 1022 → |val (z * c) - val z / 2 ^ m| ≤ 1 / 2 ^ 1074 := fun h => by
    refine er.trans ?_
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have q : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1022) + 1 / 2 ^ 1075 = 1 / 2 ^ 1074 := by norm_num
    linarith only [this, q]
  have tot : ∀ t : ℝ, |val z / 2 ^ m| ≤ t → |val (z * c)| ≤ 1 / 2 ^ 53 * t + 1 / 2 ^ 1075 + t := fun t h => by
    have k := abs_add_le (val (z * c) - val z / 2 ^ m) (val z / 2 ^ m)
    rw [sub_add_cancel] at k
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [k, er, h, this]
  refine ⟨f, ?_, ex, fun h => ?_, fun h => (tot _ h).trans (by norm_num)⟩
  · rcases le_total (1 / 2 ^ 1022) |val z / 2 ^ m| with h | h
    · rw [ex h, sub_self, abs_zero]; positivity
    · exact small h
  · by_contra h0
    have g := abs_ge_of_grid (onGrid_val f) h0
    rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div] at g
    have q : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1076) + 1 / 2 ^ 1075 + 1 / 2 ^ 1076 < 1 / 2 ^ 1074 := by norm_num
    linarith only [g, tot _ h, q]

/-- **Downwards.** -/
theorem Da.down {m : ℕ} (h : Da E p X) (n : Nm p) (fc : Fin64 c) (vc : val c = 1 / 2 ^ m) (hb : |val p.1| ≤ 2 ^ 1000) :
    Da (E / 2 ^ m + 1 / 2 ^ 1000) (pSc p c) (X / 2 ^ m) ∧ (1 / 2 ^ 900 ≤ |val p.1| / 2 ^ m → Nm (pSc p c)) := by
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have n' : |val p.2| ≤ |val p.1| / 2 ^ 53 := n
  obtain ⟨f1, e1, x1, -, -⟩ := down1 h.fh fc vc hb
  obtain ⟨f2, e2, x2, z2, y2⟩ := down1 h.fl fc vc (n'.trans ((div_le_self (abs_nonneg _) (by norm_num)).trans hb))
  have nn : |val p.2 / 2 ^ m| ≤ |val p.1 / 2 ^ m| / 2 ^ 53 := by
    rw [abs_div, abs_div, abs_of_pos P0, div_right_comm]; exact div_le_div_of_nonneg_right n' P0.le
  have hd : |val p.1| / 2 ^ m = |val p.1 / 2 ^ m| := by rw [abs_div, abs_of_pos P0]
  have eX : val p.1 / 2 ^ m + val p.2 / 2 ^ m - X / 2 ^ m = (val p.1 + val p.2 - X) / 2 ^ m := by ring
  have err := div_le_div_of_nonneg_right h.err P0.le
  rw [hd]
  show Da _ (p.1 * c, p.2 * c) _ ∧ (_ → |val (p.2 * c)| ≤ |val (p.1 * c)| / 2 ^ 53)
  have ee : |(val p.1 + val p.2 - X) / 2 ^ m| ≤ E / 2 ^ m := by rw [abs_div, abs_of_pos P0]; exact err
  rw [← eX] at ee
  generalize val p.1 / 2 ^ m = a at *
  generalize val p.2 / 2 ^ m = d at *
  refine ⟨⟨f1, f2, ?_, ?_⟩, fun c1 => ?_⟩
  · show |val (p.2 * c)| ≤ |val (p.1 * c)| / 2 ^ 50
    rcases le_total (1 / 2 ^ 1022) |a| with q | q
    · rw [x1 q]
      have t := abs_add_le (val (p.2 * c) - d) d
      rw [sub_add_cancel] at t
      have k : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 52 * (1 / 2 ^ 1022) := by norm_num
      have k2 := mul_le_mul_of_nonneg_left q (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [t, e2, nn, k, k2, abs_nonneg a]
    · have dd : |d| ≤ 1 / 2 ^ 1075 := nn.trans ((div_le_div_of_nonneg_right q (by positivity)).trans (by norm_num))
      rcases le_total (1 / 2 ^ 1023) |a| with r | r
      · have t := abs_sub_abs_le_abs_sub a (val (p.1 * c))
        rw [abs_sub_comm] at t
        have k : (5 : ℝ) / 2 ^ 1076 ≤ (1 / 2 ^ 1023 - 1 / 2 ^ 1074) / 2 ^ 50 := by norm_num
        refine (y2 dd).trans (k.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
        linarith only [t, e1, r]
      · rw [z2 (nn.trans ((div_le_div_of_nonneg_right r (by positivity)).trans (by norm_num))), abs_zero]; positivity
  · show |val (p.1 * c) + val (p.2 * c) - X / 2 ^ m| ≤ _
    have t := (abs_add_le _ _).trans (add_le_add ee ((abs_add_le _ _).trans (add_le_add e1 e2)))
    rw [show a + d - X / 2 ^ m + (val (p.1 * c) - a + (val (p.2 * c) - d)) = val (p.1 * c) + val (p.2 * c) - X / 2 ^ m by ring] at t
    have k : (1 : ℝ) / 2 ^ 1074 + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 1000 := by norm_num
    linarith only [t, k]
  · have k0 : (1 : ℝ) / 2 ^ 1022 ≤ 1 / 2 ^ 900 := by norm_num
    rw [x1 (k0.trans c1)]
    rcases le_total (1 / 2 ^ 1022) |d| with q | q
    · rw [x2 q]; exact nn
    · have t := abs_add_le (val (p.2 * c) - d) d
      rw [sub_add_cancel] at t
      have k : (1 : ℝ) / 2 ^ 1074 + 1 / 2 ^ 1022 ≤ 1 / 2 ^ 900 / 2 ^ 53 := by norm_num
      have k2 := div_le_div_of_nonneg_right c1 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      linarith only [t, e2, q, k, k2]

end Mathri.Special.BetaincReg.F64
