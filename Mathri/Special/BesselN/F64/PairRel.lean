/-
Pairs with a relative error: `Rb p X ε δ` says that the sum of `p` is within `ε·|X| + δ` of `X`, its second word at most `|X|/2^52 + δ`. A product that is
brought to a pair again keeps the form (`Rb.mul`), so the products of the program about the turning point go one after the other.
-/
module

public import Mathri.Special.BesselN.F64.PairErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.Special.F64 (pmul)

set_option exponentiation.threshold 2000

/-- The error of the place in the cell `i` of `Z`, in units of `2^-53`: the cells next to 0 have one rounding more. -/
def zW (i : ℕ) : ℕ := if i = 3 ∨ i = 4 then 3 else 2

/-- A pair for `X`, its error `ε·|X| + δ`. -/
def Rb (p : Binary64 × Binary64) (X ε δ : ℝ) : Prop := Pb p X (|X| * (1 + 1 / 2 ^ 20) + δ) (|X| / 2 ^ 52 + δ) (|X| * ε + δ)

variable {p q : Binary64 × Binary64} {X Y ε ε' δ δ' : ℝ}

theorem Rb.err (h : Rb p X ε δ) : |val p.1 + val p.2 - X| ≤ |X| * ε + δ := h.e

theorem Rb.mono (h : Rb p X ε δ) (h1 : ε ≤ ε') (h2 : δ ≤ δ') : Rb p X ε' δ' :=
  Pb.mono h (by linarith only [h2]) (by linarith only [h2]) (by have := mul_le_mul_of_nonneg_left h1 (abs_nonneg X); linarith only [this, h2])

private theorem prod_real {x y M M' : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (x1 : x ≤ M) (y1 : y ≤ M') (m1 : 1 ≤ M) (e0 : 0 ≤ ε) (e0' : 0 ≤ ε') (e1 : ε ≤ 1 / 2 ^ 24)
    (e1' : ε' ≤ 1 / 2 ^ 24) (d0 : 1 / 2 ^ 280 ≤ δ) (d0' : 1 / 2 ^ 280 ≤ δ') (d1 : δ ≤ 1 / 2 ^ 70) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 2 * (M * δ' + M' * δ) ∧
      (x * (1 + 1 / 2 ^ 20) + δ) * (y * (1 + 1 / 2 ^ 20) + δ') ≤ x * y * (1 + 1 / 2 ^ 18) + 2 * u ∧
      (x * (1 + 1 / 2 ^ 20) + δ) * (y / 2 ^ 52 + δ') + (x / 2 ^ 52 + δ) * (y * (1 + 1 / 2 ^ 20) + δ') ≤ x * y * (2 + 1 / 2 ^ 18) / 2 ^ 52 + 4 * u ∧
      (x * ε + δ) * (y * (1 + 1 / 2 ^ 20) + δ' + (y / 2 ^ 52 + δ')) + (x * (1 + 1 / 2 ^ 20) + δ + (x / 2 ^ 52 + δ) + (x * ε + δ)) * (y * ε' + δ') ≤
        x * y * ((ε + ε') * (1 + 1 / 2 ^ 19)) + 16 * u ∧
      (x / 2 ^ 52 + δ) * (y / 2 ^ 52 + δ') ≤ x * y / 2 ^ 104 + 2 * u := by
  have p0 : (0 : ℝ) < 1 / 2 ^ 280 := by positivity
  have D0 : 0 ≤ δ := p0.le.trans d0
  have D0' : 0 ≤ δ' := p0.le.trans d0'
  have xy := mul_nonneg x0 y0
  have a1 := mul_nonneg x0 D0'
  have a2 := mul_nonneg y0 D0
  have a3 := mul_nonneg D0 D0'
  have b1 := mul_nonneg a1 e0
  have b2 := mul_nonneg a2 e0'
  have c1 := mul_le_mul_of_nonneg_left e1 a1
  have c2 := mul_le_mul_of_nonneg_left e1' a2
  have b3 := mul_nonneg xy e0
  have b4 := mul_nonneg xy e0'
  have c4 := mul_le_mul_of_nonneg_left e1 b4
  refine ⟨x * δ' + y * δ + δ * δ', by linarith only [a1, a2, a3], ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right x1 D0'
    have h2 := mul_le_mul_of_nonneg_right y1 D0
    have h3 := mul_le_mul_of_nonneg_right d1 D0'
    have h4 := mul_le_mul_of_nonneg_right m1 D0'
    have h5 := mul_nonneg (y0.trans y1) D0
    linarith only [h1, h2, h3, h4, h5, D0, D0']
  · linarith only [xy, a1, a2, a3]
  · linarith only [xy, a1, a2, a3]
  · linarith only [xy, a1, a2, a3, b1, b2, b3, b4, c1, c2, c4]
  · linarith only [xy, a1, a2, a3]

/-- A product, brought to a pair again. -/
theorem Rb.mul (b : Bool) {M M' : ℝ} (hp : Rb p X ε δ) (hq : Rb q Y ε' δ') (x1 : |X| ≤ M) (y1 : |Y| ≤ M') (m1 : 1 ≤ M) (m2 : M ≤ 2 ^ 62) (m1' : 1 ≤ M') (m2' : M' ≤ 2 ^ 62) (e0 : 0 ≤ ε) (e0' : 0 ≤ ε') (e1 : ε ≤ 1 / 2 ^ 24)
    (e1' : ε' ≤ 1 / 2 ^ 24) (d0 : 1 / 2 ^ 280 ≤ δ) (d0' : 1 / 2 ^ 280 ≤ δ') (d1 : δ ≤ 1 / 2 ^ 70) (d1' : δ' ≤ 1 / 2 ^ 70) :
    Rb (nrmD (pmul b p q)) (X * Y) ((ε + ε') * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 98) (2 ^ 7 * (M * δ' + M' * δ)) := by
  obtain ⟨u, u0, u1, k1, k2, k3, k4⟩ := prod_real (abs_nonneg X) (abs_nonneg Y) x1 y1 m1 e0 e0' e1 e1' d0 d0' d1
  have xy := mul_nonneg (abs_nonneg X) (abs_nonneg Y)
  have x1 := x1.trans m2
  have y1 := y1.trans m2'
  have dp : 0 ≤ δ := le_trans (by positivity) d0
  have dp' : 0 ≤ δ' := le_trans (by positivity) d0'
  have w1 := mul_le_mul_of_nonneg_right m1 dp'
  have w2 := mul_le_mul_of_nonneg_right m1' dp
  have w3 := mul_le_mul_of_nonneg_right m2 dp'
  have w4 := mul_le_mul_of_nonneg_right m2' dp
  obtain ⟨D, hD⟩ : ∃ D, D = M * δ' + M' * δ := ⟨_, rfl⟩
  rw [← hD] at u1 ⊢
  have D0 : δ + δ' ≤ D := by linarith only [w1, w2, hD]
  have D1 : D ≤ 1 / 2 ^ 7 := by linarith only [w3, w4, hD, d1, d1']
  have H1 : |X| * (1 + 1 / 2 ^ 20) + δ ≤ 2 ^ 64 := by linarith only [x1, d1]
  have H2 : |Y| * (1 + 1 / 2 ^ 20) + δ' ≤ 2 ^ 64 := by linarith only [y1, d1']
  have m := Pb.mdd b hp hq H1 (by linarith only [x1, d1]) H2 (by linarith only [y1, d1'])
  have XY : |X| * |Y| ≤ 2 ^ 124 := (mul_le_mul x1 y1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have E := add_nonneg e0 e0'
  have b1 := mul_nonneg xy E
  have b2 := mul_le_mul_of_nonneg_left (add_le_add e1 e1') xy
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 991 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 290 ∧ (1 : ℝ) / 2 ^ 290 = 1 / 2 ^ 280 / 1024 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨t1, t2, t3, t4⟩ := t1
  have big : (2 : ℝ) ^ 130 ≤ 2 ^ 900 := by norm_num
  -- the pair before it is brought to form, in `|X|·|Y|` and `D`
  have m' := m.mono (H' := |X| * |Y| * (1 + 1 / 2 ^ 17) + 8 * D) (L' := |X| * |Y| * (3 + 1 / 2 ^ 10) / 2 ^ 53 * (5 / 3) + 16 * D)
    (e' := |X| * |Y| * ((ε + ε') * (1 + 1 / 2 ^ 19) + 1 / 2 ^ 101) + 64 * D) (by linarith only [k1, xy, u0, u1, t1, t4, d0, d0', D0])
    (by linarith only [k1, k2, xy, u0, u1, t4, d0, d0', D0]) (by linarith only [k1, k2, k3, k4, xy, u0, u1, t4, d0, d0', D0])
  have n := m'.nrm (S := |X| * |Y| * (1 + ((ε + ε') * (1 + 1 / 2 ^ 19) + 1 / 2 ^ 101)) + 64 * D) (by linarith only [XY, D1, big])
    (by linarith only [XY, D1, big]) (by rw [abs_mul]; linarith only)
  rw [Rb, abs_mul]
  exact n.mono (by linarith only [xy, b1, b2, d0, d0', D0, t1, t4]) (by linarith only [xy, b1, b2, d0, d0', D0, t1, t3, t4])
    (by linarith only [xy, b1, b2, d0, d0', D0, t1, t2, t4])

/-- The heads alone. -/
theorem Rb.hd (h : Rb p X ε δ) : |val p.1 - X| ≤ |X| * (ε + 1 / 2 ^ 52) + 2 * δ := by
  have a := abs_sub (val p.1 + val p.2 - X) (val p.2)
  rw [show val p.1 + val p.2 - X - val p.2 = val p.1 - X by ring] at a
  linarith only [a, h.e, h.l]

end Mathri.Special.BesselN.F64
