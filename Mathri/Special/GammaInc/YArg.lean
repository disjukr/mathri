/-
The arguments of Temme's polynomial: `y = k - 2a/(x + a) = (x - a)/(x + a) - (1 - k)`, `k = 7/8` or `1`, and `s = σ/a + τ`.
-/
module

public import Mathri.Special.GammaInc.Quot
public import Mathri.Special.GammaInc.Centre
public import Mathri.IR.SL
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.EFT
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Grid
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

def yArg (a x k : Binary64) : Binary64 := k - (a + a) / (x + a)
def sArg (b : Bool) (σ τ ia : Binary64) : Binary64 := if b then ExecFloat.Binary.fma σ ia τ else σ * ia + τ

/-- Half a unit below `2^E`. -/
private theorem half_unit {z : ℝ} (E : ℤ) (hE : -1021 ≤ E) (h : |z| < 2 ^ E) : |Model.roundAt fmt z - z| ≤ 2 ^ (E - 53) / 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num)), sub_self, abs_zero]; positivity
  · have h2 : Model.halfUlpAt fmt z = ulp z / 2 := rfl
    have := Model.abs_roundAt_sub_le fmt z
    rw [h2] at this
    exact this.trans (div_le_div_of_nonneg_right (ulp_le_of_lt hz hE h) zero_le_two)

/-- A binary64 number times a power of two, exact where the result is normal. -/
private theorem scale_exact {R : ℝ} (g : OnGrid R) (k : ℤ) (h : 1 / 2 ^ 1022 ≤ |R * 2 ^ k|) : OnGrid (R * 2 ^ k) := by
  obtain ⟨m, e, rfl, hm, he⟩ := g
  have p : (2 : ℝ) ^ e * 2 ^ k = 2 ^ (e + k) := (zpow_add₀ (by norm_num) e k).symm
  refine ⟨m, e + k, by rw [mul_assoc, p], hm, ?_⟩
  by_contra hc
  have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have z : (2 : ℝ) ^ (e + k) ≤ 1 / 2 ^ 1075 := by
    refine (zpow_le_zpow_right₀ one_le_two (by omega : e + k ≤ -1075)).trans (le_of_eq ?_)
    rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [mul_assoc, p, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))] at h
  have := mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (e + k))
  have := mul_le_mul_of_nonneg_left z (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have n : (2 : ℝ) ^ 53 * (1 / 2 ^ 1075) = 1 / 2 ^ 1022 := by norm_num
  linarith only [this, ‹|(m : ℝ)| * 2 ^ (e + k) < _›, h, n]

/-- `y` before its last rounding: `V = 2a/(x + a)` in units of `2^-53`, and the last step. `E` and `F` bound `V` and `y`. -/
private theorem y_core {a x k : Binary64} (fa : Fin64 a) (fx : Fin64 x) (fk : Fin64 k) (k1 : 7 / 8 ≤ val k) (k2 : val k ≤ 1) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (x1 : val a / 4 ≤ val x) (x2 : val x ≤ 4 * val a) (gk : ∃ j : ℤ, val k * 2 ^ 54 = j) {E F : ℤ} (_hE : -1 ≤ E) (hF : -1 ≤ F) {V : ℝ} (hV : V = 2 * val a / (val x + val a))
    (E1 : ∀ v : ℝ, |v - V| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * V → (val a ≤ val x → v ≤ 1) → |Model.roundAt fmt v - v| ≤ 2 ^ (E - 53) / 2) (F1 : ∀ v : ℝ, |v - V| ≤ 1 / 2 ^ 50 → |val k - v| < 2 ^ F) :
    Fin64 (yArg a x k) ∧ |val (yArg a x k) - (cw (val x / val a) - (1 - val k))| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * V + 2 ^ (E - 53) / 2 + 2 ^ (F - 53) / 2 ∧
      ∃ k' : ℤ, val (yArg a x k) * 2 ^ 200 = k' := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  have D0 : 0 < val x + val a := by positivity
  have V1 : V ≤ 8 / 5 := by rw [hV, div_le_iff₀ D0]; linarith only [x1]
  have V2 : 2 / 5 ≤ V := by rw [hV, le_div_iff₀ D0]; linarith only [x2, a1]
  have W : cw (val x / val a) = 1 - V := by rw [hV]; unfold cw; field_simp; ring
  have big : ∀ {z : ℝ}, z ≤ 8 * val a → z ≤ 2 ^ 1000 := fun h => h.trans ((mul_le_mul_of_nonneg_left a2 (by norm_num)).trans (by norm_num))
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * val a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900))
  obtain ⟨f1, v1, -⟩ := op_add fa fa (big (by rw [abs_of_pos (by positivity)]; linarith only [a0]))
  have g1 : OnGrid (val a + val a) := by
    have := scale_exact (onGrid_val fa) 1 (by rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) (show (1 : ℝ) ≤ val a * 2 ^ (1 : ℤ) by norm_num; linarith only [a1]))
    rw [show val a + val a = val a * 2 ^ (1 : ℤ) by norm_num; ring]; exact this
  rw [roundAt_of_onGrid g1] at v1
  obtain ⟨f2, v2, e2⟩ := op_add fx fa (big (by rw [abs_of_pos D0]; linarith only [x2, a0]))
  rw [abs_of_pos D0] at e2
  have up : val a ≤ val x → 2 * val a ≤ val (x + a) := fun h => by
    have := Model.roundAt_mono fmt (show val a + val a ≤ val x + val a by linarith only [h])
    rw [roundAt_of_onGrid g1, ← v2] at this; linarith only [this]
  unfold yArg
  generalize a + a = p at *
  generalize x + a = q at *
  have q1 := abs_le.1 e2
  have q0 : 0 < val q := by linarith only [q1.1, t, x0, a0]
  -- the quotient
  have r0 : |val p / val q - V| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * V := by
    have e : val p / val q - V = -(V * ((val q - (val x + val a)) / val q)) := by rw [v1, hV]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by linarith only [V2]), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [V2])
    rw [abs_div, abs_of_pos q0, div_le_iff₀ q0]
    have k := mul_le_mul_of_nonneg_left (show (1 - 1 / 2 ^ 52) * (val x + val a) ≤ val q by linarith only [q1.1, t, x0, a0]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100)
    have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 900 ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * (1 - 1 / 2 ^ 52)) D0.le
    linarith only [e2, k, n, t, x0]
  have r1 : |val p / val q| ≤ 2 := by
    have := abs_le_of_sub r0; rw [abs_of_pos (by linarith only [V2] : 0 < V)] at this
    have n : (1 / 2 ^ 53 + 1 / 2 ^ 100) * V ≤ 1 / 100 * V := mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [V2])
    linarith only [this, n, V1]
  have f3 := div_fin f1 f2 q0.ne' (r1.trans (le_trans (by norm_num) big900))
  have v3 := div_val f2 f3
  have e3 := E1 _ r0 (fun h => by rw [div_le_one q0, v1]; linarith only [up h])
  have e3' := rerr (val p / val q)
  rw [← v3] at e3 e3'
  generalize p / q = v at *
  have w0 : |val v - V| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_le (val v) (val p / val q) V
    have n : (1 / 2 ^ 53 + 1 / 2 ^ 100) * V ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * (8 / 5) := mul_le_mul_of_nonneg_left V1 (by positivity)
    have m : (1 / 2 ^ 53 + 1 / 2 ^ 100) * (8 / 5) + (1 / 2 ^ 53 * 2 + 1 / 2 ^ 1000) ≤ (1 : ℝ) / 2 ^ 50 := by norm_num
    linarith only [this, e3', r0, r1, n, m]
  have w1 := abs_le.1 w0
  have n50 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 100 := by norm_num
  obtain ⟨f4, v4, -⟩ := op_sub fk f3 (le_trans (b := 4) (abs_le.2 ⟨by linarith only [w1.2, V1, n50, k1], by linarith only [w1.1, V2, n50, k2]⟩) (by norm_num))
  have e4 := half_unit F (by omega) (F1 _ w0)
  rw [← v4] at e4
  refine ⟨f4, ?_, ?_⟩
  · rw [W]
    have a := abs_add_le (val (k - v) - (val k - val v)) (-(val v - val p / val q))
    have b := abs_add_le (val (k - v) - (val k - val v) + -(val v - val p / val q)) (-(val p / val q - V))
    rw [show val (k - v) - (val k - val v) + -(val v - val p / val q) + -(val p / val q - V) = val (k - v) - (1 - V - (1 - val k)) by ring] at b
    rw [abs_neg] at a b
    linarith only [a, b, e3, e4, r0]
  · -- `v ≥ 1/4` is a multiple of `2^-54`
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val f3) (-2) (by
      rw [abs_of_pos (by linarith only [w1.1, V2, n50])]; norm_num; linarith only [w1.1, V2, n50])
    obtain ⟨j, hj⟩ := gk
    have e : val k - val v = ((j - m : ℤ) : ℝ) * (1 / 2 ^ 54) := by
      have h54 : (2 : ℝ) ^ ((-2 : ℤ) - 52) = 1 / 2 ^ 54 := by norm_num
      rw [h54] at hm
      have : val k = j * (1 / 2 ^ 54) := by rw [← hj]; field_simp
      rw [this, hm]; push_cast; ring
    by_cases h : j - m = 0
    · exact ⟨0, by rw [v4, e, h, Int.cast_zero, zero_mul, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]; simp⟩
    · have o : (1 : ℝ) ≤ |((j - m : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      have k1 : 1 / 2 ^ 54 ≤ |val k - val v| := by
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 54)]; exact le_mul_of_one_le_left (by positivity) o
      have k3 := rerr (val k - val v)
      rw [← v4] at k3
      have k2 := abs_sub_abs_le_abs_sub (val k - val v) (val (k - v))
      rw [abs_sub_comm (val k - val v) (val (k - v))] at k2
      have n : 1 / 2 ^ 53 * |val k - val v| ≤ 1 / 4 * |val k - val v| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      have n2 : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 1000 ≤ 3 / 4 * (1 / 2 ^ 54) := by norm_num
      obtain ⟨i, hi⟩ := exists_int_of_le (onGrid_val f4) (-55) (by rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by norm_num]; linarith only [k1, k2, k3, n, n2])
      exact ⟨i * 2 ^ 93, by rw [hi, show (2 : ℝ) ^ ((-55 : ℤ) - 52) = 1 / 2 ^ 107 by norm_num]; push_cast; ring⟩

/-- The constant `k`: `7/8` or 1, and what the last rounding of `y` costs, in eighths of `2^-53`, for `x ≥ a`. -/
def YK (k : Binary64) (f : ℕ) : Prop := Fin64 k ∧ (val k = 7 / 8 ∧ f = 2 ∨ val k = 1 ∧ f = 4)

private theorem yk {k : Binary64} {f : ℕ} (h : YK k f) : 7 / 8 ≤ val k ∧ val k ≤ 1 ∧ ∃ j : ℤ, val k * 2 ^ 54 = j := by
  rcases h.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact ⟨le_rfl, by norm_num, 7 * 2 ^ 51, by norm_num⟩
  · exact ⟨by norm_num, le_rfl, 2 ^ 54, by norm_num⟩

private theorem near_lt {v V c : ℝ} (h : |v - V| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * V) (V0 : 0 ≤ V) (V2 : V ≤ 2) (hc : V + 1 / 100000 < c) : |v| < c := by
  have := abs_le_of_sub h
  rw [abs_of_nonneg V0] at this
  have n := mul_le_mul_of_nonneg_left V2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100)
  have m : ((1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 100) * 2 ≤ 1 / 100000 := by norm_num
  linarith only [this, n, m, hc]

/-- **`y` for `x ≤ a`.** -/
theorem yArg_left {a x k : Binary64} {f : ℕ} (fa : Fin64 a) (fx : Fin64 x) (hk : YK k f) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (x1 : val a / 4 ≤ val x) (x2 : val x ≤ val a) :
    Fin64 (yArg a x k) ∧ |val (yArg a x k) - (cw (val x / val a) - (1 - val k))| ≤ ((25 : ℕ) : ℝ) / 8 / 2 ^ 53 ∧ ∃ j : ℤ, val (yArg a x k) * 2 ^ 200 = j := by
  have D0 : 0 < val x + val a := by linarith only [a1, x1]
  obtain ⟨k1, k2, gk⟩ := yk hk
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * val a / (val x + val a) := ⟨_, rfl⟩
  have V1 : V ≤ 8 / 5 := by rw [hV, div_le_iff₀ D0]; linarith only [x1]
  have V2 : 1 ≤ V := by rw [hV, le_div_iff₀ D0]; linarith only [x2, a1]
  obtain ⟨h1, h2, h3⟩ := y_core (E := 1) (F := 0) fa fx hk.1 k1 k2 a1 a2 x1 (by linarith only [x2, a1]) gk (by norm_num) (by norm_num) hV
    (fun v hv _ => half_unit 1 (by norm_num) ((near_lt hv (by linarith only [V2]) (by linarith only [V1]) (c := 2) (by linarith only [V1])).trans_le (by norm_num)))
    (fun v hv => by
      have n : (1 : ℝ) / 2 ^ 50 ≤ 1 / 100 := by norm_num
      have := abs_le.1 hv
      rw [zpow_zero, abs_lt]; constructor <;> linarith only [this.1, this.2, n, V1, V2, k1, k2])
  refine ⟨h1, h2.trans ?_, h3⟩
  have := mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100)
  refine (add_le_add_left (add_le_add_left this _) _).trans (by norm_num)

/-- **`y` for `a ≤ x ≤ 3.01a`.** -/
theorem yArg_mid {a x k : Binary64} {f : ℕ} (fa : Fin64 a) (fx : Fin64 x) (hk : YK k f) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (x1 : val a ≤ val x) (x2 : val x ≤ 301 / 100 * val a) :
    Fin64 (yArg a x k) ∧ |val (yArg a x k) - (cw (val x / val a) - (1 - val k))| ≤ ((13 + f : ℕ) : ℝ) / 8 / 2 ^ 53 ∧ ∃ j : ℤ, val (yArg a x k) * 2 ^ 200 = j := by
  have D0 : 0 < val x + val a := by linarith only [a1, x1]
  obtain ⟨k1, k2, gk⟩ := yk hk
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * val a / (val x + val a) := ⟨_, rfl⟩
  have V1 : V ≤ 1 := by rw [hV, div_le_iff₀ D0]; linarith only [x1]
  have V2 : 49 / 100 ≤ V := by rw [hV, le_div_iff₀ D0]; linarith only [x2, a1]
  have n : (1 : ℝ) / 2 ^ 50 ≤ 1 / 100000 := by norm_num
  have m := mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100)
  have hE : ∀ v : ℝ, |v - V| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * V → (val a ≤ val x → v ≤ 1) → |Model.roundAt fmt v - v| ≤ 2 ^ ((0 : ℤ) - 53) / 2 := fun v hv h => by
    rcases (h x1).eq_or_lt with rfl | h
    · rw [roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num)), sub_self, abs_zero]; positivity
    · refine half_unit 0 (by norm_num) ?_
      have := (abs_le.1 hv).1
      have k : (1 / 2 ^ 53 + 1 / 2 ^ 100) * V ≤ 1 / 100 * V := mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [V2])
      rw [zpow_zero, abs_lt]; exact ⟨by linarith only [this, k, V2], h⟩
  rcases hk.2 with ⟨k7, rfl⟩ | ⟨k7, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := y_core (E := 0) (F := -1) fa fx hk.1 k1 k2 a1 a2 (by linarith only [x1, a1]) (by linarith only [x2, a1]) gk (by norm_num) (by norm_num) hV hE
      (fun v hv => by
        have := abs_le.1 hv
        rw [k7, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_lt]; constructor <;> linarith only [this.1, this.2, n, V1, V2])
    exact ⟨h1, h2.trans ((add_le_add_left (add_le_add_left m _) _).trans (by norm_num)), h3⟩
  · obtain ⟨h1, h2, h3⟩ := y_core (E := 0) (F := 0) fa fx hk.1 k1 k2 a1 a2 (by linarith only [x1, a1]) (by linarith only [x2, a1]) gk (by norm_num) (by norm_num) hV hE
      (fun v hv => by
        have := abs_le.1 hv
        rw [k7, zpow_zero, abs_lt]; constructor <;> linarith only [this.1, this.2, n, V1, V2])
    exact ⟨h1, h2.trans ((add_le_add_left (add_le_add_left m _) _).trans (by norm_num)), h3⟩

/-- **`y` for `x ≥ 3.01a`.** -/
theorem yArg_far {a x k : Binary64} {f : ℕ} (fa : Fin64 a) (fx : Fin64 x) (hk : YK k f) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (x1 : 301 / 100 * val a ≤ val x) (x2 : val x ≤ 4 * val a) :
    Fin64 (yArg a x k) ∧ |val (yArg a x k) - (cw (val x / val a) - (1 - val k))| ≤ ((6 + f : ℕ) : ℝ) / 8 / 2 ^ 53 ∧ ∃ j : ℤ, val (yArg a x k) * 2 ^ 200 = j := by
  have D0 : 0 < val x + val a := by linarith only [a1, x1]
  obtain ⟨k1, k2, gk⟩ := yk hk
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * val a / (val x + val a) := ⟨_, rfl⟩
  have V1 : V ≤ 200 / 401 := by rw [hV, div_le_iff₀ D0]; linarith only [x1]
  have V2 : 2 / 5 ≤ V := by rw [hV, le_div_iff₀ D0]; linarith only [x2, a1]
  have n : (1 : ℝ) / 2 ^ 50 ≤ 1 / 100000 := by norm_num
  have m := mul_le_mul_of_nonneg_left V1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 100)
  have hE : ∀ v : ℝ, |v - V| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 100) * V → (val a ≤ val x → v ≤ 1) → |Model.roundAt fmt v - v| ≤ 2 ^ ((-1 : ℤ) - 53) / 2 := fun v hv _ =>
    half_unit (-1) (by norm_num) ((near_lt hv (by linarith only [V2]) (by linarith only [V1]) (c := 1 / 2) (by linarith only [V1])).trans_le (by norm_num))
  rcases hk.2 with ⟨k7, rfl⟩ | ⟨k7, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := y_core (E := -1) (F := -1) fa fx hk.1 k1 k2 a1 a2 (by linarith only [x1, a1]) (by linarith only [x2, a1]) gk (by norm_num) (by norm_num) hV hE
      (fun v hv => by
        have := abs_le.1 hv
        rw [k7, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_lt]; constructor <;> linarith only [this.1, this.2, n, V1, V2])
    exact ⟨h1, h2.trans ((add_le_add_left (add_le_add_left m _) _).trans (by norm_num)), h3⟩
  · obtain ⟨h1, h2, h3⟩ := y_core (E := -1) (F := 0) fa fx hk.1 k1 k2 a1 a2 (by linarith only [x1, a1]) (by linarith only [x2, a1]) gk (by norm_num) (by norm_num) hV hE
      (fun v hv => by
        have := abs_le.1 hv
        rw [k7, zpow_zero, abs_lt]; constructor <;> linarith only [this.1, this.2, n, V1, V2])
    exact ⟨h1, h2.trans ((add_le_add_left (add_le_add_left m _) _).trans (by norm_num)), h3⟩

/-- **`s`.** -/
theorem sArg_near (b : Bool) {a ia σ τ : Binary64} (fi : Fin64 ia) (fσ : Fin64 σ) (fτ : Fin64 τ) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400)
    (hs : |val σ / val a| ≤ 4) (hs' : |val σ / val a + val τ| ≤ 1) :
    Fin64 (sArg b σ τ ia) ∧ |val (sArg b σ τ ia) - (val σ / val a + val τ)| ≤ 10 / 2 ^ 53 := by
  have a0 : 0 < val a := by linarith only [a1]
  have e0 : |val σ * val ia - val σ / val a| ≤ 4 * (1 / 2 ^ 53 + 1 / 2 ^ 400) := by
    rw [show val σ * val ia - val σ / val a = val σ / val a * (val ia * val a - 1) by field_simp, abs_mul]
    exact mul_le_mul hs hi (abs_nonneg _) (by norm_num)
  have b0 : |val σ * val ia| ≤ 5 := by
    have := abs_le_of_sub e0; have n : (4 : ℝ) * (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 1 := by norm_num
    linarith only [this, hs, n]
  have b1 : |val σ * val ia + val τ| ≤ 101 / 100 := by
    have := abs_add_le (val σ * val ia - val σ / val a) (val σ / val a + val τ)
    rw [show val σ * val ia - val σ / val a + (val σ / val a + val τ) = val σ * val ia + val τ by ring] at this
    have n : (4 : ℝ) * (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 1 / 100 := by norm_num
    linarith only [this, e0, hs', n]
  unfold sArg
  cases b
  · obtain ⟨f1, -, e1⟩ := op_mul fσ fi (b0.trans (by norm_num))
    simp only [Bool.false_eq_true, ite_false]
    generalize σ * ia = p at *
    have b2 : |val p + val τ| ≤ 102 / 100 := by
      have := abs_add_le (val p - val σ * val ia) (val σ * val ia + val τ)
      rw [show val p - val σ * val ia + (val σ * val ia + val τ) = val p + val τ by ring] at this
      have n : (1 : ℝ) / 2 ^ 53 * 5 + 1 / 2 ^ 1000 ≤ 1 / 100 := by norm_num
      linarith only [this, e1, b0, b1, n]
    obtain ⟨f2, -, e2⟩ := op_add f1 fτ (b2.trans (by norm_num))
    refine ⟨f2, ?_⟩
    have k := abs_add_le (val (p + τ) - (val p + val τ)) (val p - val σ * val ia)
    have k2 := abs_add_le (val (p + τ) - (val p + val τ) + (val p - val σ * val ia)) (val σ * val ia - val σ / val a)
    rw [show val (p + τ) - (val p + val τ) + (val p - val σ * val ia) + (val σ * val ia - val σ / val a) = val (p + τ) - (val σ / val a + val τ) by ring] at k2
    have n : (1 : ℝ) / 2 ^ 53 * (102 / 100) + 1 / 2 ^ 1000 + (1 / 2 ^ 53 * (41 / 10) + 1 / 2 ^ 1000) + 4 * (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 10 / 2 ^ 53 := by norm_num
    have b3 : |val σ * val ia| ≤ 41 / 10 := by
      have := abs_le_of_sub e0; have n : (4 : ℝ) * (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 1 / 10 := by norm_num
      linarith only [this, hs, n]
    linarith only [k, k2, e1, e2, e0, b2, b3, n]
  · have f := fma_fin fσ fi fτ (b1.trans (le_trans (by norm_num) big900))
    simp only [ite_true]
    refine ⟨f, ?_⟩
    have e := rerr (val σ * val ia + val τ)
    rw [← fma_val f] at e
    have k := abs_add_le (val (ExecFloat.Binary.fma σ ia τ) - (val σ * val ia + val τ)) (val σ * val ia - val σ / val a)
    rw [show val (ExecFloat.Binary.fma σ ia τ) - (val σ * val ia + val τ) + (val σ * val ia - val σ / val a) =
      val (ExecFloat.Binary.fma σ ia τ) - (val σ / val a + val τ) by ring] at k
    have n : (1 : ℝ) / 2 ^ 53 * (101 / 100) + 1 / 2 ^ 1000 + 4 * (1 / 2 ^ 53 + 1 / 2 ^ 400) ≤ 10 / 2 ^ 53 := by norm_num
    linarith only [k, e, e0, b1, n]

/-- **`s` is a multiple of `2^-200`.** -/
theorem sArg_grid (b : Bool) {a ia σ τ : Binary64} (fi : Fin64 ia) (fσ : Fin64 σ) (fτ : Fin64 τ) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400)
    (hs : |val σ / val a| ≤ 4) (hs' : |val σ / val a + val τ| ≤ 1) (hσ : 1 ≤ |val σ|) (hσ' : |val σ| ≤ 64) (hτ : 1 ≤ |val τ|) :
    ∃ k : ℤ, val (sArg b σ τ ia) * 2 ^ 200 = k := by
  obtain ⟨f, e⟩ := sArg_near b fi fσ fτ a1 hi hs hs'
  have a0 : 0 < val a := by linarith only [a1]
  rcases le_or_gt (1 / 1024) |val (sArg b σ τ ia)| with h | h
  · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val f) (-10) (by rw [show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num]; exact h)
    exact ⟨m * 2 ^ 138, by rw [hm, show (2 : ℝ) ^ ((-10 : ℤ) - 52) = 1 / 2 ^ 62 by norm_num]; push_cast; ring⟩
  -- `σ/a` is near `-τ`
  have n10 : (10 : ℝ) / 2 ^ 53 ≤ 1 / 1000 := by norm_num
  have q1 : 9 / 10 ≤ |val σ / val a| := by
    have t := abs_sub_abs_le_abs_sub (val τ) (-(val σ / val a))
    rw [sub_neg_eq_add, abs_neg, add_comm (val τ)] at t
    have := abs_sub_abs_le_abs_sub (val σ / val a + val τ) (val (sArg b σ τ ia))
    rw [abs_sub_comm] at this
    linarith only [t, this, e, h, n10, hτ]
  have p0 : |val σ * val ia - val σ / val a| ≤ 1 / 1000 := by
    rw [show val σ * val ia - val σ / val a = val σ / val a * (val ia * val a - 1) by field_simp, abs_mul]
    exact (mul_le_mul hs hi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have p1 : 8 / 10 ≤ |val σ * val ia| := by
    have := abs_sub_abs_le_abs_sub (val σ / val a) (val σ * val ia); rw [abs_sub_comm] at this; linarith only [this, p0, q1]
  have p2 : |val σ * val ia| ≤ 5 := by have := abs_le_of_sub p0; linarith only [this, hs]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fτ) 0 (by rw [zpow_zero]; exact hτ)
  have i1 : 1 / 128 ≤ |val ia| := by
    rw [abs_mul] at p1
    have := mul_le_mul_of_nonneg_right hσ' (abs_nonneg (val ia)); linarith only [this, p1]
  -- the sum before its rounding is a multiple of `2^-111`
  have key : ∀ {T : ℝ} {m : ℤ}, T = m * (1 / 2 ^ 111) → val (sArg b σ τ ia) = Model.roundAt fmt (T + val τ) → ∃ k : ℤ, val (sArg b σ τ ia) * 2 ^ 200 = k := by
    intro T m hT hv
    have hS : T + val τ = ((m + n * 2 ^ 59 : ℤ) : ℝ) * (1 / 2 ^ 111) := by
      rw [hT, hn, show (2 : ℝ) ^ ((0 : ℤ) - 52) = 2 ^ 59 * (1 / 2 ^ 111) by norm_num]; push_cast; ring
    by_cases hz : m + n * 2 ^ 59 = 0
    · refine ⟨0, ?_⟩
      rw [hv, hS, hz, Int.cast_zero, zero_mul, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]; simp
    have o : (1 : ℝ) ≤ |((m + n * 2 ^ 59 : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    have S1 : 1 / 2 ^ 111 ≤ |T + val τ| := by rw [hS, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 111)]; exact le_mul_of_one_le_left (by positivity) o
    have k := rerr (T + val τ)
    rw [← hv] at k
    have t := abs_sub_abs_le_abs_sub (T + val τ) (val (sArg b σ τ ia))
    rw [abs_sub_comm] at t
    have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 8) (abs_nonneg (T + val τ))
    have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 8 * (1 / 2 ^ 111) := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 112 = 1 / 2 * (1 / 2 ^ 111) := by norm_num
    obtain ⟨j, hj⟩ := exists_int_of_le (onGrid_val f) (-112) (by rw [show (2 : ℝ) ^ (-112 : ℤ) = 1 / 2 ^ 112 by norm_num]; linarith only [t, k, k2, n1, n2, S1])
    exact ⟨j * 2 ^ 36, by rw [hj, show (2 : ℝ) ^ ((-112 : ℤ) - 52) = 1 / 2 ^ 164 by norm_num]; push_cast; ring⟩
  cases b
  · obtain ⟨f1, -, e1⟩ := op_mul fσ fi (p2.trans (by norm_num))
    have pr : 7 / 10 ≤ |val (σ * ia)| ∧ |val (σ * ia)| ≤ 6 := by
      have t := abs_sub_abs_le_abs_sub (val σ * val ia) (val (σ * ia)); rw [abs_sub_comm] at t
      have u := abs_le_of_sub e1
      have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
      have k2 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 100) (abs_nonneg (val σ * val ia))
      constructor <;> linarith only [t, u, e1, n1, k2, p1, p2]
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val f1) (-1) (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [pr.1])
    obtain ⟨-, v, -⟩ := op_add f1 fτ (by
      have := abs_add_le (val (σ * ia)) (val τ)
      have t := abs_sub_abs_le_abs_sub (val τ) (-(val σ / val a))
      rw [sub_neg_eq_add, abs_neg, add_comm (val τ)] at t
      exact (show |val (σ * ia) + val τ| ≤ 20 by linarith only [this, pr.2, t, hs, hs']).trans (by norm_num))
    exact key (m := m * 2 ^ 58) (by rw [hm, show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 2 ^ 58 * (1 / 2 ^ 111) by norm_num]; push_cast; ring) v
  · obtain ⟨m1, h1⟩ := exists_int_of_le (onGrid_val fσ) 0 (by rw [zpow_zero]; exact hσ)
    obtain ⟨m2, h2⟩ := exists_int_of_le (onGrid_val fi) (-7) (by rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]; exact i1)
    exact key (T := val σ * val ia) (m := m1 * m2) (by
      rw [h1, h2, show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num, show (2 : ℝ) ^ ((-7 : ℤ) - 52) = 1 / 2 ^ 59 by norm_num]; push_cast; ring) (fma_val f)

end Mathri.Special.GammaInc
