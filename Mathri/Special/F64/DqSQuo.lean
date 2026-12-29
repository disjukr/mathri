/-
The arithmetic of the quotient of `Mathri.Special.F64.DqS`, in the reals.
-/
module

public import Mathri.Special.F64.DqSMul
public import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {k E B : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

/-- The arithmetic of the signed quotient, relative to `Z = B/Y`. -/
theorem sdiv_real {x x2 y y2 X Y B E l Q s L : ℝ} (B0 : 0 < B) (Y0 : 0 < Y) (y0 : 0 < y) (hXB : |X| ≤ B)
    (hx2 : |x2| ≤ 5 / 4 / 2 ^ 53 * B) (hy2 : |y2| ≤ 9 / 8 / 2 ^ 53 * Y) (hx : |x + x2 - X| ≤ E) (hy : |y + y2 - Y| ≤ l * Y)
    (E0 : 0 ≤ E) (l0 : 0 ≤ l) (hE : E ≤ 1 / 2 ^ 52 * B) (hl : l ≤ 1 / 2 ^ 60)
    (hQ : |Q - x / y| ≤ 10 / 4 / 2 ^ 53 * (B / Y)) (hs : |s - (x - Q * y + (-Q * y2 + x2))| ≤ 40 / 2 ^ 102 * B)
    (hL : |L - s / y| ≤ 5 / 2 / 2 ^ 53 * |s / y| + 1 / 2 ^ 110 * (B / Y)) :
    |Q| ≤ (1 + 1 / 2 ^ 40) * (B / Y) ∧ |L| ≤ 6 / 2 ^ 53 * (B / Y) ∧
      |Q + L - X / Y| ≤ E / Y * (1 + 1 / 2 ^ 50) + (l + 80 / 2 ^ 100) * (B / Y) := by
  have Z0 : 0 < B / Y := div_pos B0 Y0
  have hy2' := abs_le.1 hy2
  have hx2' := abs_le.1 hx2
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  have hX' := abs_le.1 hXB
  have lY : l * Y ≤ 1 / 2 ^ 60 * Y := mul_le_mul_of_nonneg_right hl Y0.le
  have Yy : Y ≤ (1 + 1 / 2 ^ 49) * y := by linarith only [hy'.1, hy2'.2, lY, Y0, y0]
  have V : ∀ {t c : ℝ}, |t| ≤ c * B → 0 ≤ c → |t / y| ≤ (1 + 1 / 2 ^ 49) * c * (B / Y) := by
    intro t c ht c0
    rw [abs_div, abs_of_pos y0, div_le_iff₀ y0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ Y0]
    have := mul_le_mul ht Yy Y0.le (by positivity)
    linarith only [this]
  have hxy : |x / y| ≤ (1 + 1 / 2 ^ 45) * (B / Y) := by
    refine (V (c := 1 + 1 / 2 ^ 48) ?_ (by norm_num)).trans (by linarith only [Z0])
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, hx2'.1, hx2'.2, hX'.1, hX'.2, hE, B0]
  have hg := V hx2 (by norm_num)
  have hw : |y2 / y| ≤ 5 / 4 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos y0, div_le_iff₀ y0]; linarith only [hy2, Yy, y0]
  have aQ := abs_le.1 hQ
  have axy := abs_le.1 hxy
  have q1 : |Q| ≤ (1 + 1 / 2 ^ 40) * (B / Y) := by rw [abs_le]; constructor <;> linarith only [aQ.1, aQ.2, axy.1, axy.2, Z0]
  have hQw : |Q * (y2 / y)| ≤ 3 / 2 / 2 ^ 53 * (B / Y) := by
    rw [abs_mul]
    refine (mul_le_mul q1 hw (abs_nonneg _) (by positivity)).trans ?_
    linarith only [Z0]
  have hsy : |s / y - (x / y - Q + (x2 / y - Q * (y2 / y)))| ≤ 41 / 2 ^ 102 * (B / Y) := by
    have e : s / y - (x / y - Q + (x2 / y - Q * (y2 / y))) = (s - (x - Q * y + (-Q * y2 + x2))) / y := by field_simp; ring
    rw [e]
    exact (V hs (by norm_num)).trans (by linarith only [Z0])
  have g1 := abs_le.1 hg
  have g2 := abs_le.1 hQw
  have g3 := abs_le.1 hsy
  have hS : |s / y| ≤ 11 / 2 / 2 ^ 53 * (B / Y) := by
    rw [abs_le]; constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, aQ.1, aQ.2, Z0]
  have g4 := abs_le.1 hL
  have g5 := abs_le.1 hS
  refine ⟨q1, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [g4.1, g4.2, g5.1, g5.2, hS, Z0]
  · have D0 : 0 < y + y2 := by linarith only [hy'.1, lY, Y0]
    have hD : Y ≤ (1 + 1 / 2 ^ 59) * (y + y2) := by linarith only [hy'.1, lY, Y0]
    have eN : |(x + x2) / (y + y2) - X / Y| ≤ E / Y * (1 + 1 / 2 ^ 50) + (l + 1 / 2 ^ 100) * (B / Y) := by
      have e : (x + x2) / (y + y2) - X / Y = ((x + x2 - X) - X / Y * (y + y2 - Y)) / (y + y2) := by field_simp; ring
      rw [e, abs_div, abs_of_pos D0, div_le_iff₀ D0]
      have h1 : |X / Y * (y + y2 - Y)| ≤ l * B := by
        rw [abs_mul, abs_div, abs_of_pos Y0]
        refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
        rw [show |X| / Y * (l * Y) = l * |X| by field_simp]
        exact mul_le_mul_of_nonneg_left hXB l0
      refine (abs_sub _ _).trans ((add_le_add hx h1).trans ?_)
      have h2 := mul_le_mul_of_nonneg_left hD (show 0 ≤ E / Y by positivity)
      have h3 := mul_le_mul_of_nonneg_left hD (show 0 ≤ l * (B / Y) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hD (show 0 ≤ B / Y by positivity)
      rw [div_mul_cancel₀ _ Y0.ne'] at h2 h4
      rw [show l * (B / Y) * Y = l * B by field_simp] at h3
      have p1 : 0 ≤ E / Y * (y + y2) := by positivity
      have p2 : 0 ≤ B / Y * (y + y2) := by positivity
      have p3 : l * (B / Y) * (y + y2) ≤ 1 / 2 ^ 60 * (B / Y * (y + y2)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hl p2
      linarith only [h2, h3, p1, p2, p3]
    have eD : (x + x2) / (y + y2) = x / y + x2 / y - y2 / y * ((x + x2) / (y + y2)) := by field_simp; ring
    have EY : E / Y ≤ 1 / 2 ^ 52 * (B / Y) := by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hE Y0.le
    have lZ : l * (B / Y) ≤ 1 / 2 ^ 60 * (B / Y) := mul_le_mul_of_nonneg_right hl Z0.le
    have hd : |(x + x2) / (y + y2) - Q| ≤ 1 / 2 ^ 47 * (B / Y) := by
      have hX2 : |x / y - X / Y| ≤ 5 / 2 ^ 50 * (B / Y) := by
        have a := abs_le.1 eN
        have hNw : |y2 / y * ((x + x2) / (y + y2))| ≤ 5 / 4 / 2 ^ 50 * (B / Y) := by
          have hXY : |X / Y| ≤ B / Y := by rw [abs_div, abs_of_pos Y0]; exact div_le_div_of_nonneg_right hXB Y0.le
          have b := abs_le.1 hXY
          rw [abs_mul]
          refine (mul_le_mul hw (show |(x + x2) / (y + y2)| ≤ (1 + 1 / 2 ^ 40) * (B / Y) by
            rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, EY, lZ, Z0]) (abs_nonneg _) (by positivity)).trans ?_
          linarith only [Z0]
        have b := abs_le.1 hNw
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, EY, lZ, eD, g1.1, g1.2, Z0]
      have a := abs_le.1 eN
      have b := abs_le.1 hX2
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, EY, lZ, aQ.1, aQ.2, Z0]
    have hc : |y2 / y * ((x + x2) / (y + y2) - Q)| ≤ 10 / 2 ^ 100 * (B / Y) := by
      rw [abs_mul]
      refine (mul_le_mul hw hd (abs_nonneg _) (by positivity)).trans ?_
      linarith only [Z0]
    have a1 := abs_le.1 eN
    have a2 := abs_le.1 hc
    rw [mul_sub] at a2
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, eD, g3.1, g3.2, g4.1, g4.2, hS, Z0]

end Mathri.Special.F64
