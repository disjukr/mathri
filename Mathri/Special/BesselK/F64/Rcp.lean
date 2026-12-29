/-
`1/x` and `2/x²` as pairs (`Mathri.Special.BesselK.F64.rcp`, `sq2`), within `2^-104` and `2^-90` of them for
`2^-449 ≤ x ≤ 2^10`.
-/
module

public import Mathri.Special.BesselK.F64.NearOps
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne)

set_option exponentiation.threshold 2000

/-- Twice a grid point. -/
theorem onGrid_two {v : ℝ} (hv : OnGrid v) : OnGrid (v + v) := by
  obtain ⟨a, e, h, h', he⟩ := hv
  exact ⟨a, e + 1, by rw [h, zpow_add₀ (by norm_num)]; ring, h', by omega⟩

/-- `q + q` is exact. -/
theorem add_self {q : Binary64} (f : Fin64 q) (h : |val q| ≤ 2 ^ 900) : Fin64 (q + q) ∧ val (q + q) = val q + val q := by
  have b : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨g, v, -⟩ := op_add f f ((abs_add_le _ _).trans (by linarith only [h, b]))
  exact ⟨g, by rw [v, roundAt_of_onGrid (onGrid_two (onGrid_val f))]⟩

private theorem c450 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 449 ∧ (2 : ℝ) ^ 450 ≤ 2 ^ (500 : ℤ) ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 ∧
    (1 : ℝ) / 2 ^ 500 ≤ 1 := by
  refine ⟨?_, ?_, one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num), ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) by rw [zpow_neg, one_div]; norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

/-- **`1/x`**, `X` its value. -/
theorem rcp_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 449 ≤ val x) (h1 : val x ≤ 2 ^ 10) {X : ℝ} (hX : X = 1 / val x) :
    Fin64 (rcp b x).1 ∧ Fin64 (rcp b x).2 ∧ val (rcp b x).1 = Model.roundAt fmt X ∧ |val (rcp b x).1 - X| ≤ X / 2 ^ 53 * (1 + 1 / 2 ^ 40) ∧
      |val (rcp b x).2| ≤ X / 2 ^ 52 ∧ |val (rcp b x).1 + val (rcp b x).2 - X| ≤ X / 2 ^ 94 := by
  obtain ⟨c1, c2, c3, c4⟩ := c450
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have X0 : 0 < X := by rw [hX]; positivity
  have X1 : X ≤ 2 ^ 449 := by
    rw [hX, div_le_iff₀ x0]; rw [div_le_iff₀ (by positivity)] at h0; linarith only [h0]
  have X2 : 1 / 2 ^ 10 ≤ X := by rw [hX]; exact one_div_le_one_div_of_le x0 h1
  have b9 : (2 : ℝ) ^ 449 * 4 ≤ 2 ^ 900 := by norm_num
  have b10 : (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hq : |val (d64 wOne) / val x| ≤ 2 ^ (1023 : ℤ) := by
    rw [one_ok.2, ← hX, abs_of_pos X0]
    exact X1.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fq := div_fin one_ok.1 fx x0.ne' hq
  have vq : val (d64 wOne / x) = Model.roundAt fmt X := by rw [div_val fx fq, one_ok.2, hX]
  have e := rerr X
  rw [← vq, abs_of_pos X0] at e
  have xX : val x * X = 1 := by rw [hX, mul_one_div_cancel x0.ne']
  have e2 : |val (d64 wOne / x) - X| ≤ X / 2 ^ 53 * (1 + 1 / 2 ^ 40) := by
    norm_num at e c3 X2 ⊢; linarith only [e, c3, X2]
  set q := d64 wOne / x with hqd
  have q1 := abs_le.1 e2
  have qa : |val q| ≤ X * (1 + 1 / 2 ^ 52) := by rw [abs_le]; norm_num at q1 ⊢; constructor <;> linarith only [q1.1, q1.2, X0]
  have qb : X * (1 - 1 / 2 ^ 52) ≤ |val q| := le_trans (by norm_num at q1 ⊢; linarith only [q1.1, X0]) (le_abs_self _)
  have res : |1 - val x * val q| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 40) := by
    rw [show 1 - val x * val q = -(val x * (val q - X)) by rw [mul_sub, xX]; ring, abs_neg, abs_mul, abs_of_pos x0]
    have := mul_le_mul_of_nonneg_left e2 x0.le
    rwa [show val x * (X / 2 ^ 53 * (1 + 1 / 2 ^ 40)) = val x * X / 2 ^ 53 * (1 + 1 / 2 ^ 40) by ring, xX] at this
  obtain ⟨fr, er⟩ := rsE_spec b fx fq one_ok.1 (by rw [abs_of_pos x0]; exact c1.trans h0)
    (by rw [abs_of_pos x0]; exact h1.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (c1.trans (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right X2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 52))) qb))
    (qa.trans (le_trans (by norm_num at X1 ⊢; linarith only [X1, X0]) c2)) (by rw [one_ok.2]; exact c4)
    (by rw [one_ok.2]; exact one_le_pow₀ (by norm_num)) (by rw [one_ok.2]; exact res.trans (by norm_num))
  rw [one_ok.2] at er
  set d := rsE b x q (d64 wOne)
  have da := abs_le_of_sub er
  have d1 : |val d| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 30) := by norm_num at da res ⊢; linarith only [da, res]
  have p1 : |val d * val q| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 30) * (X * (1 + 1 / 2 ^ 52)) := by
    rw [abs_mul]; exact mul_le_mul d1 qa (abs_nonneg _) (by positivity)
  obtain ⟨fm, -, em⟩ := op_mul fr fq (p1.trans (by norm_num at X1 b9 b10 ⊢; linarith only [X1, b9, b10, X0]))
  refine ⟨fq, fm, vq, e2, ?_, ?_⟩
  · show |val (d * q)| ≤ _
    have := abs_le_of_sub em
    norm_num [-abs_mul] at this p1 c3 X2 ⊢; linarith only [this, p1, c3, X2]
  · show |val q + val (d * q) - X| ≤ _
    have k1 : |(val d - (1 - val x * val q)) * val q| ≤ 1 / 2 ^ 96 * (X * (1 + 1 / 2 ^ 52)) := by
      rw [abs_mul]; exact mul_le_mul er qa (abs_nonneg _) (by positivity)
    have k2 : |(1 - val x * val q) * (val q - X)| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 40) * (X / 2 ^ 53 * (1 + 1 / 2 ^ 40)) := by
      rw [abs_mul]; exact mul_le_mul res e2 (abs_nonneg _) (by positivity)
    rw [show val q + val (d * q) - X = (val (d * q) - val d * val q) + (val d - (1 - val x * val q)) * val q + (1 - val x * val q) * (val q - X)
      by linear_combination -val q * xX]
    have a1 := abs_add_le ((val (d * q) - val d * val q) + (val d - (1 - val x * val q)) * val q) ((1 - val x * val q) * (val q - X))
    have a2 := abs_add_le (val (d * q) - val d * val q) ((val d - (1 - val x * val q)) * val q)
    norm_num [-abs_mul] at a1 a2 k1 k2 em p1 c3 X2 ⊢
    linarith only [a1, a2, k1, k2, em, p1, c3, X2]

/-- **`2/x²`**, `X = 1/x`. -/
theorem sq2_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 449 ≤ val x) (h1 : val x ≤ 2 ^ 10) {T : ℝ} (hT : T = 2 / val x ^ 2) :
    Fin64 (sq2 b x).1 ∧ Fin64 (sq2 b x).2 ∧ |val (sq2 b x).1 - T| ≤ T / 2 ^ 49 ∧ |val (sq2 b x).2| ≤ T / 2 ^ 48 ∧
      |val (sq2 b x).1 + val (sq2 b x).2 - T| ≤ T / 2 ^ 90 := by
  obtain ⟨c1, c2, c3, c4⟩ := c450
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / val x := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have X1 : X ≤ 2 ^ 449 := by
    rw [hX, div_le_iff₀ x0]; rw [div_le_iff₀ (by positivity)] at h0; linarith only [h0]
  have X2 : 1 / 2 ^ 10 ≤ X := by rw [hX]; exact one_div_le_one_div_of_le x0 h1
  have T0 : T = 2 * (X * X) := by rw [hT, hX]; field_simp
  have XX0 : 1 / 2 ^ 20 ≤ X * X := le_trans (by norm_num) (mul_le_mul X2 X2 (by positivity) X0.le)
  have XX1 : X * X ≤ 2 ^ 898 := (mul_le_mul X1 X1 X0.le (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  have b9 : (2 : ℝ) ^ 898 * 4 = 2 ^ 900 := by norm_num
  have b4 : (2 : ℝ) ^ 449 * 8 ≤ 2 ^ 900 := by norm_num
  obtain ⟨fq, fr, -, e1, e2, e3⟩ := rcp_spec b fx h0 h1 hX
  unfold sq2
  set q := (rcp b x).1
  set r := (rcp b x).2
  have q1 := abs_le.1 e1
  have qa : |val q| ≤ X * (1 + 1 / 2 ^ 52) := by rw [abs_le]; norm_num at q1 ⊢; constructor <;> linarith only [q1.1, q1.2, X0]
  have qb : X * (1 - 1 / 2 ^ 52) ≤ |val q| := le_trans (by norm_num at q1 ⊢; linarith only [q1.1, X0]) (le_abs_self _)
  have q4 : |val q| ≤ 2 ^ 449 * 2 := by norm_num at qa X1 ⊢; linarith only [qa, X1, X0]
  obtain ⟨f2, v2⟩ := add_self fq (q4.trans (by linarith only [b4, (by positivity : (0 : ℝ) < 2 ^ 449)]))
  have a2 : |val (q + q)| = 2 * |val q| := by rw [v2, ← two_mul, abs_mul, abs_two]
  obtain ⟨f4, v4⟩ := add_self f2 (by rw [a2]; linarith only [q4, b4, (by positivity : (0 : ℝ) < 2 ^ 449)])
  have hb : X * X * (1 - 1 / 2 ^ 50) ≤ val q * val q ∧ val q * val q ≤ X * X * (1 + 1 / 2 ^ 50) := by
    rw [← abs_mul_abs_self (val q)]
    constructor
    · refine le_trans ?_ (mul_le_mul qb qb (mul_nonneg X0.le (by norm_num)) (abs_nonneg _))
      norm_num; linarith only [XX0, (by positivity : (0 : ℝ) < 1 / 2 ^ 20)]
    · refine (mul_le_mul qa qa (abs_nonneg _) (by positivity)).trans ?_
      norm_num; linarith only [XX0, (by positivity : (0 : ℝ) < 1 / 2 ^ 20)]
  have bq : |val (q + q) * val q| = 2 * (val q * val q) := by rw [abs_mul, a2, mul_assoc, abs_mul_abs_self]
  have x500 : |val q| ≤ 2 ^ (500 : ℤ) ∧ 2 * |val q| ≤ 2 ^ (500 : ℤ) := by
    have : (2 : ℝ) ^ 450 = 2 ^ 449 * 2 := pow_succ _ _
    have h3 : (2 : ℝ) ^ 451 = 2 ^ 449 * 4 := by rw [show 451 = 449 + 2 from rfl, pow_add]; norm_num
    have h4 : (2 : ℝ) ^ 451 ≤ 2 ^ (500 : ℤ) := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    constructor <;> linarith only [q4, h3, h4, (by positivity : (0 : ℝ) < 2 ^ 449)]
  have lq : (2 : ℝ) ^ (-484 : ℤ) ≤ |val q| := by
    refine le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right X2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 52))) qb
  obtain ⟨fp, fe, ep, ee⟩ := mulE_wide b f2 fq (by rw [a2]; linarith only [lq, abs_nonneg (val q)]) (by rw [a2]; exact x500.2) lq x500.1 (by
    rw [bq, show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 by norm_cast]; linarith only [hb.2, XX1, b9, XX0, (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1)])
  rw [bq] at ep ee
  rw [v2] at ep ee
  have c5 : (1 : ℝ) / 2 ^ 999 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have c6 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X * X := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = val q * val q := ⟨_, rfl⟩
  rw [T0, ← hY]
  rw [← hY] at XX0 XX1 hb
  rw [← hS] at hb ep ee
  rw [show (val q + val q) * val q = 2 * S by rw [hS]; ring] at ep ee
  have m1 : |val (q + q + (q + q)) * val r| ≤ Y / 2 ^ 49 := by
    rw [abs_mul, v4, ← two_mul, abs_mul, abs_two, a2]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qa (by norm_num)) (by norm_num)) e2 (abs_nonneg _)
      (by positivity)).trans ?_
    rw [show 2 * (2 * (X * (1 + 1 / 2 ^ 52))) * (X / 2 ^ 52) = Y * ((1 + 1 / 2 ^ 52) / 2 ^ 50) by rw [hY]; ring]
    norm_num; linarith only [XX0]
  have ee' := abs_le_of_sub ee
  have ep' : |2 * S - val ((q + q) * q)| ≤ 2 * S / 2 ^ 53 + 1 / 2 ^ 1000 := by rw [abs_sub_comm]; exact ep
  have hE : |val (mulE b (q + q) q ((q + q) * q))| ≤ Y / 2 ^ 51 := by
    norm_num at ee' ep' hb c3 c5 XX0 ⊢; linarith only [ee', ep', hb.2, c3, c5, XX0]
  obtain ⟨fu, eu⟩ := ma_wide b f4 fr fe (m1.trans (by norm_num at b9 XX1 ⊢; linarith only [b9, XX1, XX0]))
    (hE.trans (by norm_num at b9 XX1 ⊢; linarith only [b9, XX1, XX0]))
  have s1 := abs_add_le (val (q + q + (q + q)) * val r) (val (mulE b (q + q) q ((q + q) * q)))
  have su := abs_le_of_sub eu
  -- the square of `q + r`
  have hsq : |2 * S + val (q + q + (q + q)) * val r - 2 * Y| ≤ Y / 2 ^ 91 := by
    rw [v4, v2, show 2 * S + (val q + val q + (val q + val q)) * val r - 2 * Y =
      2 * ((val q + val r - X) * (val q + val r - X)) + 4 * (X * (val q + val r - X)) - 2 * (val r * val r) by rw [hS, hY]; ring]
    have w1 : |(val q + val r - X) * (val q + val r - X)| ≤ X / 2 ^ 94 * (X / 2 ^ 94) := by
      rw [abs_mul]; exact mul_le_mul e3 e3 (abs_nonneg _) (by positivity)
    have w2 : |X * (val q + val r - X)| ≤ X * (X / 2 ^ 94) := by
      rw [abs_mul, abs_of_pos X0]; exact mul_le_mul_of_nonneg_left e3 X0.le
    have w3 : |val r * val r| ≤ X / 2 ^ 52 * (X / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul e2 e2 (abs_nonneg _) (by positivity)
    rw [show X / 2 ^ 94 * (X / 2 ^ 94) = Y / 2 ^ 188 by rw [hY]; ring] at w1
    rw [show X * (X / 2 ^ 94) = Y / 2 ^ 94 by rw [hY]; ring] at w2
    rw [show X / 2 ^ 52 * (X / 2 ^ 52) = Y / 2 ^ 104 by rw [hY]; ring] at w3
    have w1 := abs_le.1 w1; have w2 := abs_le.1 w2; have w3 := abs_le.1 w3
    rw [abs_le]; norm_num at w1 w2 w3 ⊢
    constructor <;> linarith only [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2, XX0]
  refine ⟨fp, fu, ?_, ?_, ?_⟩
  · have t1 := abs_le.1 ep
    rw [abs_le]; norm_num at t1 hb c3 XX0 ⊢; constructor <;> linarith only [t1.1, t1.2, hb.1, hb.2, c3, XX0]
  · refine su.trans ?_
    norm_num [-abs_mul] at s1 m1 hE c6 XX0 ⊢; linarith only [s1, m1, hE, c6, XX0]
  · have t1 := abs_le.1 ee; have t2 := abs_le.1 eu; have t3 := abs_le.1 hsq
    have t4 := abs_nonneg (val (q + q + (q + q)) * val r)
    rw [abs_le]
    norm_num [-abs_mul] at t1 t2 t3 s1 m1 hE c5 c6 XX0 hb ⊢
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, s1, m1, hE, c5, c6, XX0, hb.2]

end Mathri.Special.BesselK.F64
