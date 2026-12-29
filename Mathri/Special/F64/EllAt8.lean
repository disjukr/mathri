/-
`8·arctan` of a pair (`at8_near`), for `Mathri.Special.F64.EllHalf`.
-/
module

public import Mathri.Special.F64.EllHalfT
public import Mathri.Special.F64.EllPoly
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.F64.EllFast
public import Mathri.Special.F64.EllStep
public import Mathri.Special.Real.EllGaussRatio
import Mathri.Special.F64.Plain
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real _root_.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {K t X : ℝ} {p q : Pair} {n : ℕ}

/-- `arctan` from the high part. -/
theorem arctan_low {H T : ℝ} (H0 : 0 < H) (H1 : H ≤ 21 / 100) (T1 : T ≤ 21 / 100) (h : |T - H| ≤ 1 / 2 ^ 50 * H) : |arctan T - arctan H - (T - H)| ≤ 45 / 1000 * |T - H| := by
  have a := abs_le.1 h
  have T0 : 0 < T := by linarith only [a.1, H0]
  have P : 0 < T * H := mul_pos T0 H0
  have P1 : T * H ≤ 441 / 10000 := (mul_le_mul T1 H1 H0.le (by norm_num)).trans (by norm_num)
  rw [arctan_sub_eq (by linarith only [P])]
  have D : 0 < 1 + T * H := by linarith only [P]
  have y : (T - H) / (1 + T * H) - (T - H) = -((T - H) * (T * H / (1 + T * H))) := by field_simp; ring
  have q0 : 0 ≤ T * H / (1 + T * H) := by positivity
  have q1 : T * H / (1 + T * H) ≤ 441 / 10000 := (div_le_self P.le (by linarith only [P])).trans P1
  have x0 := abs_nonneg (T - H)
  have e1 : |(T - H) / (1 + T * H) - (T - H)| ≤ 441 / 10000 * |T - H| := by
    rw [y, abs_neg, abs_mul, abs_of_nonneg q0]; have := mul_le_mul_of_nonneg_left q1 x0; linarith only [this]
  have e2 : |(T - H) / (1 + T * H)| ≤ |T - H| := by rw [abs_div, abs_of_pos D]; exact div_le_self x0 (by linarith only [P])
  have small : |T - H| ≤ 1 / 2 ^ 50 := h.trans (by linarith only [H1])
  have e3 := arctan_sub_le (t := (T - H) / (1 + T * H)) (e2.trans_lt (lt_of_le_of_lt small (by norm_num)))
  have e4 : |(T - H) / (1 + T * H)| ^ 3 ≤ 1 / 2 ^ 50 * |T - H| := by
    have c2 := pow_le_pow_left₀ (abs_nonneg _) (e2.trans small) 2
    have := mul_le_mul c2 e2 (abs_nonneg _) (by positivity)
    rw [show |(T - H) / (1 + T * H)| ^ 3 = |(T - H) / (1 + T * H)| ^ 2 * |(T - H) / (1 + T * H)| by ring]
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) x0)
  have := abs_add_le (arctan ((T - H) / (1 + T * H)) - (T - H) / (1 + T * H)) ((T - H) / (1 + T * H) - (T - H))
  rw [sub_add_sub_cancel] at this
  linarith only [this, e1, e3, e4, x0]

/-- `2^j·x` is exact. -/
private theorem mul_two_pow {c x : Binary64} {j : ℕ} (hj : j ≤ 3) (fc : Fin64 c) (vc : val c = 2 ^ j) (fx : Fin64 x) (hx : |val x| ≤ 4) :
    Fin64 (c * x) ∧ val (c * x) = 2 ^ j * val x := by
  have j3 : (2 : ℝ) ^ j ≤ 8 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
  have g : OnGrid (2 ^ j * val x) := by
    have : ∀ i : ℕ, OnGrid (2 ^ i * val x) := fun i => by
      induction i with
      | zero => rw [pow_zero, one_mul]; exact onGrid_val fx
      | succ i ih => rw [pow_succ', mul_assoc]; exact onGrid_two_mul ih
    exact this j
  obtain ⟨f, v, -⟩ := op_mul fc fx (by
    rw [vc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
    exact (mul_le_mul j3 hx (abs_nonneg _) (by norm_num)).trans (by norm_num))
  exact ⟨f, by rw [v, vc, roundAt_of_onGrid g]⟩

/-- **`8·arctan`.** -/
theorem at8_near (b : Bool) {T : ℝ} (h : Prn K n p T) (hK : K ≤ 2 ^ 36) (hn : n ≤ 100) (T1 : T ≤ 199 / 1000) :
    Fin64 (at8 b p).1 ∧ Fin64 (at8 b p).2 ∧ |val (at8 b p).1 + val (at8 b p).2 - 8 * arctan T| ≤ 23 / 100 / 2 ^ 53 * (8 * arctan T) ∧
      |val (at8 b p).2| ≤ 1 / 2 ^ 50 * (8 * arctan T) ∧ 0 < arctan T := by
  have Tp := h.pos
  have lo : (1 : ℝ) / 2 ^ 100 ≤ T := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) h.lo
  have hd := abs_le.1 (h.headT (hK.trans (by norm_num)))
  have hl := abs_le.1 h.nm
  have he := abs_le.1 (h.err.trans (mul_le_mul_of_nonneg_right (show K / 2 ^ 100 ≤ 1 / 2 ^ 64 by rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]) Tp.le))
  have o8 := of_decodes (show decodes 0x4020000000000000 8 = true by decide +kernel)
  have o4 := of_decodes (show decodes 0x4010000000000000 4 = true by decide +kernel)
  have v8 : val (d64 0x4020000000000000) = 2 ^ 3 := by have := o8.2; push_cast at this; rw [show d64 0x4020000000000000 = _ from rfl, this]; norm_num
  have v4 : val (d64 0x4010000000000000) = 2 ^ 2 := by have := o4.2; push_cast at this; rw [show d64 0x4010000000000000 = _ from rfl, this]; norm_num
  obtain ⟨H, hH⟩ : ∃ H, H = val p.1 := ⟨_, rfl⟩
  obtain ⟨l, hL⟩ : ∃ l, l = val p.2 := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; linarith only [hd.1, Tp]
  have H1 : H ≤ 2001 / 10000 := by rw [hH]; linarith only [hd.2, T1]
  have HT : T ≤ (1 + 1 / 2 ^ 50) * H := by rw [hH]; linarith only [hd.1, Tp]
  have HT' : H ≤ (1 + 1 / 2 ^ 50) * T := by rw [hH]; linarith only [hd.2, Tp]
  have l1 : |l| ≤ 113 / 100 / 2 ^ 53 * H := by rw [hL]; exact h.nm.trans (by linarith only [HT, H0])
  have Hl : 1 / 2 ^ 101 ≤ H := by linarith only [HT, lo, H0, (by norm_num : (1 : ℝ) / 2 ^ 101 = 1 / 2 ^ 100 / 2)]
  have tH : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * H := by linarith only [Hl, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 101))]
  have aH : |val p.1| = H := by rw [← hH]; exact abs_of_pos H0
  have H2 : H ^ 2 ≤ 401 / 10000 := (pow_le_pow_left₀ H0.le H1 2).trans (by norm_num)
  have H20 : 0 < H ^ 2 := by positivity
  obtain ⟨a1, a2⟩ := mul_two_pow (j := 3) (by norm_num) o8.1 v8 h.fh (by rw [aH]; linarith only [H1])
  obtain ⟨b1, b2⟩ := mul_two_pow (j := 2) (by norm_num) o4.1 v4 h.fh (by rw [aH]; linarith only [H1])
  obtain ⟨c1', c2⟩ := mul_two_pow (j := 3) (by norm_num) o8.1 v8 h.fl (by rw [← hL]; linarith only [l1, H1])
  rw [← hH] at a2 b2
  rw [← hL] at c2
  obtain ⟨fz, -, ez⟩ := op_mul h.fh h.fh (by rw [← hH, ← sq, abs_of_pos H20]; linarith only [H2, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)])
  rw [← hH, ← sq, abs_of_pos H20] at ez
  have ez : |val (p.1 * p.1) - H ^ 2| ≤ 1 / 2 ^ 53 * H ^ 2 + 1 / 2 ^ 800 * H := ez.trans (by linarith only [tH])
  have t800 : (1 : ℝ) / 2 ^ 800 * H ≤ 1 / 2 ^ 800 := by linarith only [H1, (by positivity : (0 : ℝ) < 1 / 2 ^ 800)]
  obtain ⟨fP, bP, eP⟩ := al_near b fz (h := H) (by rw [abs_of_pos H0]; rw [hH]; linarith only [hd.2, T1]) (ez.trans (by
    linarith only [H2, t800, (by norm_num : (1 : ℝ) / 2 ^ 53 * (401 / 10000) + 1 / 2 ^ 800 ≤ 1 / 2 ^ 56)]))
  rw [abs_of_pos H0] at eP
  have c0 : 0 < H * H ^ 2 := by positivity
  have c1 : H * H ^ 2 ≤ 401 / 10000 * H := by have := mul_le_mul_of_nonneg_left H2 H0.le; linarith only [this]
  -- `4H·z`
  obtain ⟨fc, ec⟩ := mulN b1 fz (X := 4 * H) (ex := 0) (A := 4 * H) (by rw [b2, sub_eq_zero.2 (by norm_num), abs_zero]) ez
    (le_of_eq (abs_of_pos (by linarith only [H0]))) (le_of_eq (abs_of_pos H20)) (by
      have := mul_le_mul (show 4 * H + 0 ≤ 1 by linarith only [H1]) (show H ^ 2 + (1 / 2 ^ 53 * H ^ 2 + 1 / 2 ^ 800 * H) ≤ 1 by
        linarith only [H2, t800, (by norm_num : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2)]) (by positivity) (by norm_num)
      linarith only [this, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)])
  have hh : H * (1 / 2 ^ 800 * H) ≤ 1 / 2 ^ 800 * H := by have := mul_le_mul_of_nonneg_left (show H ≤ 1 by linarith only [H1]) (show 0 ≤ 1 / 2 ^ 800 * H by positivity); linarith only [this]
  have ec' : |val (d64 0x4010000000000000 * p.1 * (p.1 * p.1)) - 4 * (H * H ^ 2)| ≤ 804 / 100 / 2 ^ 53 * (H * H ^ 2) + 1 / 2 ^ 700 * H := by
    rw [show 4 * (H * H ^ 2) = 4 * H * H ^ 2 by ring]
    linarith only [ec, c0, hh, tH, H0]
  have E : at8 b p = pF2 (d64 0x4020000000000000 * p.1) (pFm b (d64 0x4010000000000000 * p.1 * (p.1 * p.1)) (alF b (p.1 * p.1)) (d64 0x4020000000000000 * p.2)) := rfl
  generalize d64 0x4010000000000000 * p.1 * (p.1 * p.1) = q at *
  generalize alF b (p.1 * p.1) = P at *
  have qa := near_abs ec' (le_of_eq (abs_of_pos (show 0 < 4 * (H * H ^ 2) by linarith only [c0])))
  have qP : |val q * val P| ≤ 1125 / 10000 * H := by
    rw [abs_mul]
    refine (mul_le_mul (show |val q| ≤ 16045 / 100000 * H by linarith only [qa, c1, H0]) bP (abs_nonneg _) (by positivity)).trans ?_
    linarith only [H0]
  have l8 : |2 ^ 3 * l| ≤ 9 / 2 ^ 53 * H * (1005 / 1000) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 3)]; linarith only [l1, H0]
  obtain ⟨fo, eo⟩ := pFm_spec b fc fP c1' (M := 1125 / 10000 * H) qP (by rw [c2]; linarith only [l8, H0]) (by linarith only [H1, (by norm_num : (1 : ℝ) ≤ 2 ^ 100)])
  rw [c2] at eo
  obtain ⟨O, hO⟩ : ∃ O, O = val (pFm b q P (d64 0x4020000000000000 * p.2)) := ⟨_, rfl⟩
  rw [← hO] at eo
  obtain ⟨y, hy⟩ : ∃ y, y = val P := ⟨_, rfl⟩
  rw [← hy] at eo eP bP qP
  -- the sum
  have e1 : |(val q - 4 * (H * H ^ 2)) * y| ≤ 7 / 10 * (804 / 100 / 2 ^ 53 * (H * H ^ 2) + 1 / 2 ^ 700 * H) := by
    rw [abs_mul]; have := mul_le_mul ec' bP (abs_nonneg _) (by positivity); linarith only [this]
  have A := arctan_low (T := T) H0 (by linarith only [H1]) (by linarith only [T1]) (by
    rw [hH, abs_le]; rw [hH] at HT HT'; constructor <;> linarith only [hd.1, hd.2, HT, HT', Tp, hH ▸ H0])
  have x1 : |T - H| ≤ 114 / 100 / 2 ^ 53 * H := by
    have := abs_le.1 l1; rw [← hH, ← hL] at he
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, he.1, he.2, HT, H0]
  have A' := abs_le.1 (A.trans (show _ ≤ 52 / 1000 / 2 ^ 53 * H by linarith only [x1, H0]))
  have e1' := abs_le.1 e1
  have eP' := abs_le.1 eP
  have eo' := abs_le.1 eo
  rw [← hH, ← hL] at he
  have t7 : (1 : ℝ) / 2 ^ 700 * H ≤ 1 / 2 ^ 100 * H := mul_le_mul_of_nonneg_right (by norm_num) H0.le
  have t8 : (4 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * H := by linarith only [tH, H0]
  have S : |8 * H + O - 8 * arctan T| ≤ 176 / 100 / 2 ^ 53 * H := by
    rw [abs_le]
    constructor <;> linarith only [e1'.1, e1'.2, eP'.1, eP'.2, eo'.1, eo'.2, A'.1, A'.2, he.1, he.2, HT, c1, c0, t7, t8, H0]
  have aT : H * (96 / 100) ≤ arctan T := by
    have := div_one_add_sq_le_arctan Tp.le
    refine le_trans ?_ this
    rw [le_div_iff₀ (by positivity)]
    have T2 : T ^ 2 ≤ 397 / 10000 := (pow_le_pow_left₀ Tp.le T1 2).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left T2 H0.le
    linarith only [this, HT', H0, Tp]
  have Ob : |O| ≤ 114 / 1000 * H := by
    have a := abs_le.1 qP; have b := abs_le.1 l8
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, eo'.1, eo'.2, t8, H0]
  obtain ⟨g1, g2, g3, g4, -⟩ := f2_any a1 fo (by rw [a2, abs_of_pos (by positivity)]; linarith only [H1]) (by rw [← hO]; linarith only [Ob, H1])
  have g4 := g4 (by rw [a2, ← hO, abs_of_pos (show 0 < 2 ^ 3 * H by positivity)]; linarith only [Ob, H0])
  rw [a2, ← hO] at g3 g4
  rw [← E] at g1 g2 g3 g4
  have Os := abs_le.1 Ob
  have s1 : |2 ^ 3 * H + O| ≤ 9 * H := by rw [abs_le]; constructor <;> linarith only [Os.1, Os.2, H0]
  refine ⟨g1, g2, ?_, ?_, by linarith only [aT, H0]⟩
  · rw [g4]; norm_num at S aT ⊢; linarith only [S, aT, H0]
  · rw [show val (at8 b p).2 = 2 ^ 3 * H + O - val (at8 b p).1 by linarith only [g4], abs_sub_comm]
    have k := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have k2 := mul_le_mul_of_nonneg_left aT (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    linarith only [g3, k, k2, tH, H0]

end Mathri.Special.F64
