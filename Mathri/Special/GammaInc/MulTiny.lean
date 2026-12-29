/-
The rounding error of a product of which one factor may be as small as it likes: `mulE`, within an absolute error (`mulE_abs`).
-/
module

public import Mathri.Special.GammaInc.ExpA
public import Mathri.Special.GammaInc.Quot
import Mathri.F64.DekkerS
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The high half of a tiny number is tiny. -/
theorem dkH_tiny {a : Binary64} (fa : Fin64 a) (ha : |val a| < (2 : ℝ) ^ (-484 : ℤ)) : Fin64 (dkH a) ∧ |val (dkH a)| ≤ 1 / 2 ^ 480 := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  set m := w % 2 ^ 63 with hm
  have hm1 : m < 539 * 2 ^ 52 := by
    by_contra h
    have hv := val_word fa (by omega)
    rw [← hwdef, ← hm] at hv
    have habs : |val a| = wordAbs m := by rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
    have b := (wordAbs_bounds m).1.trans_lt (habs ▸ ha)
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 b
    omega
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  set s : ℕ := if w < 2 ^ 63 then 0 else 2 ^ 63 with hs
  have hws : w = s + m := by rw [hs, hm]; split_ifs <;> omega
  have hW : (dkW a).toNat = s + m' := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl, ← hwdef, hws, hm', hs]
    split_ifs <;> omega
  have hm2 : m' ≤ 539 * 2 ^ 52 := by omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = s + m' := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _ (by rw [show fmt.bitWidth = 64 by decide, hs]; split_ifs <;> omega)
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht, hs]; split_ifs <;> omega
  have hr : (s + m') % 2 ^ 63 = m' := by rw [hs]; split_ifs <;> omega
  refine ⟨fh, ?_⟩
  rcases lt_or_ge m' (2 ^ 52) with h | h
  · exact (abs_val_lt_of_word (by rw [ht, hr]; exact h)).le.trans (by norm_num)
  · have vh := val_word fh (by rw [ht, hr]; exact h)
    rw [ht, hr] at vh
    have habs : |val (dkH a)| = wordAbs m' := by rw [vh, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
    rw [habs]
    refine (wordAbs_bounds m').2.le.trans ((zpow_le_zpow_right₀ one_le_two (show ((m' / 2 ^ 52 : ℕ) : ℤ) - 1022 ≤ -483 by omega)).trans (by norm_num))

private theorem mB {x y : Binary64} {α β m U : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ α) (hy : |val y| ≤ β) (h : α * β ≤ m * U) (hU : 1 / 2 ^ 1000 ≤ U)
    (hU' : U ≤ 1) (hm : m ≤ 1000) : Fin64 (x * y) ∧ |val (x * y)| ≤ (2 * m + 1) * U := by
  have k : |val x * val y| ≤ m * U := by rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans h
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  obtain ⟨f, -, e⟩ := op_mul fx fy (k.trans ((mul_le_mul hm hU' U0.le (by norm_num)).trans (by norm_num)))
  have := abs_le_of_sub e
  exact ⟨f, by linarith only [this, k, hU, abs_nonneg (val x * val y)]⟩

private theorem aB {x y : Binary64} {m n U : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ m * U) (hy : |val y| ≤ n * U) (hU : 1 / 2 ^ 1000 ≤ U)
    (hU' : U ≤ 1) (h : m + n ≤ 1000) :
    (Fin64 (x + y) ∧ |val (x + y)| ≤ (2 * (m + n) + 1) * U) ∧ Fin64 (x - y) ∧ |val (x - y)| ≤ (2 * (m + n) + 1) * U := by
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have b : (m + n) * U ≤ 2 ^ 1000 := (mul_le_mul h hU' U0.le (by norm_num)).trans (by norm_num)
  have k : |val x + val y| ≤ (m + n) * U := (abs_add_le _ _).trans (by linarith only [hx, hy])
  have k' : |val x - val y| ≤ (m + n) * U := (abs_sub _ _).trans (by linarith only [hx, hy])
  obtain ⟨f, -, e⟩ := op_add fx fy (k.trans b)
  obtain ⟨f', -, e'⟩ := op_sub fx fy (k'.trans b)
  have r := abs_le_of_sub e
  have r' := abs_le_of_sub e'
  exact ⟨⟨f, by linarith only [r, k, hU, abs_nonneg (val x + val y)]⟩, f', by linarith only [r', k', hU, abs_nonneg (val x - val y)]⟩

/-- The high half of a number that is not tiny. -/
private theorem dkH_le {x : Binary64} (fx : Fin64 x) (x0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val x|) (x1 : |val x| ≤ 1) : Fin64 (dkH x) ∧ |val (dkH x)| ≤ 2 * |val x| := by
  obtain ⟨M, K, E, va, g1, g2, hM, -, hK, -, -, -⟩ := dkH_halves fx x0 (x1.trans (by norm_num))
  have p : (0 : ℝ) < 2 ^ E := by positivity
  have e : val (dkH x) - val x = -((M - 2 ^ 27 * K : ℤ) : ℝ) * 2 ^ E := by
    rw [g2, va, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_cast]; push_cast; ring
  have d : |((M - 2 ^ 27 * K : ℤ) : ℝ)| ≤ 2 ^ 26 := by rw [← Int.cast_abs]; exact_mod_cast hK
  have m0 : (2 : ℝ) ^ 26 ≤ |(M : ℝ)| := by
    have : (2 : ℤ) ^ 26 ≤ |M| := by omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have k : |val (dkH x) - val x| ≤ |val x| := by
    rw [e, abs_mul, abs_neg, abs_of_pos p]
    refine (mul_le_mul_of_nonneg_right (d.trans m0) p.le).trans (le_of_eq ?_)
    rw [va, abs_mul, abs_of_pos p]
  have := abs_le_of_sub k
  exact ⟨g1, by linarith only [this]⟩

/-- Without FMA the error of a tiny product is tiny. -/
private theorem dkP_tiny {x y : Binary64} {c β : ℝ} (fx : Fin64 x) (fy : Fin64 y) (hx : Fin64 (dkH x) ∧ |val (dkH x)| ≤ 1 * c) (hy : Fin64 (dkH y) ∧ |val (dkH y)| ≤ 2 * β)
    (x1 : |val x| ≤ 1 * c) (y1 : |val y| ≤ 1 * β) (c1 : c ≤ 1) (β1 : β ≤ 1) (hU : 1 / 2 ^ 1000 ≤ c * β) (c0 : 0 < c) (β0 : 0 < β) :
    Fin64 (mulE false x y (x * y)) ∧ |val (mulE false x y (x * y))| ≤ 2 ^ 9 * (c * β) := by
  obtain ⟨g1, g3⟩ := hx
  obtain ⟨h1, h2⟩ := hy
  have U0 : 0 < c * β := mul_pos c0 β0
  have U1 : c * β ≤ 1 := (mul_le_mul c1 β1 β0.le zero_le_one).trans_eq (one_mul 1)
  have uc : 1 / 2 ^ 1000 ≤ c := hU.trans (mul_le_of_le_one_right c0.le β1)
  have uβ : 1 / 2 ^ 1000 ≤ β := hU.trans (mul_le_of_le_one_left β0.le c1)
  obtain ⟨a1, a2⟩ := mB (m := 1) fx fy x1 y1 (by linarith only []) hU U1 (by norm_num)
  obtain ⟨b1, b2⟩ := mB (m := 2) g1 h1 g3 h2 (by linarith only []) hU U1 (by norm_num)
  obtain ⟨-, d1, d2⟩ := aB fy h1 y1 h2 uβ β1 (by norm_num)
  obtain ⟨-, e1, e2⟩ := aB fx g1 x1 g3 uc c1 (by norm_num)
  obtain ⟨-, f1, f2⟩ := aB b1 a1 b2 a2 hU U1 (by norm_num)
  obtain ⟨i1, i2⟩ := mB (m := 7) g1 d1 g3 d2 (by linarith only []) hU U1 (by norm_num)
  obtain ⟨j1, j2⟩ := mB (m := 10) e1 h1 e2 h2 (by linarith only []) hU U1 (by norm_num)
  obtain ⟨⟨k1, k2⟩, -⟩ := aB i1 j1 i2 j2 hU U1 (by norm_num)
  obtain ⟨⟨l1, l2⟩, -⟩ := aB f1 k1 f2 k2 hU U1 (by norm_num)
  obtain ⟨m1, m2⟩ := mB (m := 35) e1 d1 e2 d2 (by linarith only []) hU U1 (by norm_num)
  obtain ⟨⟨n1, n2⟩, -⟩ := aB l1 m1 l2 m2 hU U1 (by norm_num)
  exact ⟨n1, n2.trans (mul_le_mul_of_nonneg_right (by norm_num) U0.le)⟩

/-- **The error of a product**, `2^-484 ≤ |y| ≤ 1` and `|x| ≤ 1`, 0 and tiny ones included. -/
theorem mulE_abs (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (x1 : |val x| ≤ 1) (y0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (y1 : |val y| ≤ 1) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 53 * |val x * val y - val (x * y)| + 1 / 2 ^ 460 * |val y| := by
  have yp : 0 < |val y| := lt_of_lt_of_le (by positivity) y0
  have y2 : (1 : ℝ) / 2 ^ 485 ≤ |val y| := le_trans (by norm_num) y0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * |val y| := le_trans (by norm_num) (mul_le_mul_of_nonneg_left y2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 500))
  have n5 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 470) yp.le
  have n4 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 470 + 1 / 2 ^ 471 + 1 / 2 ^ 470 ≤ 1 / 2 ^ 460) yp.le
  rcases le_or_gt ((2 : ℝ) ^ (-484 : ℤ)) |val x| with h | h
  · obtain ⟨g1, g2, g3, g4⟩ := mulE_big b fx fy h (x1.trans (by norm_num)) y0 (y1.trans (by norm_num))
    exact ⟨g1, g2, g3, by linarith only [g4, t, n5, n4, yp]⟩
  · have x2 : |val x| ≤ 1 / 2 ^ 480 := h.le.trans (by norm_num)
    have k : |val x * val y| ≤ 1 / 2 ^ 480 * |val y| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right x2 yp.le
    obtain ⟨g1, -, g3⟩ := op_mul fx fy (k.trans ((mul_le_mul_of_nonneg_left y1 (by positivity)).trans (by norm_num)))
    have r : |val x * val y - val (x * y)| ≤ 1 / 2 ^ 471 * |val y| := by
      rw [abs_sub_comm]
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 480) + 1 / 2 ^ 500 ≤ 1 / 2 ^ 471) yp.le
      linarith only [g3, k, n, t]
    refine ⟨g1, ?_⟩
    cases b
    · obtain ⟨g2, g4⟩ := dkP_tiny (c := 1 / 2 ^ 480) (β := |val y|) fx fy (by rw [one_mul]; exact dkH_tiny fx h) (dkH_le fy y0 y1) (by rw [one_mul]; exact x2)
        (one_mul _).ge (by norm_num) y1 (le_trans (by norm_num) (mul_le_mul_of_nonneg_left y2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 480))) (by positivity) yp
      refine ⟨g2, g3, (abs_sub _ _).trans ?_⟩
      have n := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ 9 * (1 / 2 ^ 480) ≤ 1 / 2 ^ 470) yp.le
      linarith only [g4, r, n, n4, yp, abs_nonneg (val x * val y - val (x * y))]
    · have e : val x * val y + val (-(x * y)) = val x * val y - val (x * y) := by rw [val_neg g1]; ring
      obtain ⟨g2, g4⟩ := fma_wide fx fy (neg_fin g1) (by rw [e]; exact r.trans ((mul_le_mul_of_nonneg_left y1 (by positivity)).trans (by norm_num)))
      rw [e] at g4
      exact ⟨g2, g3, g4.trans (by linarith only [t, n5, n4, yp])⟩

end Mathri.Special.GammaInc
