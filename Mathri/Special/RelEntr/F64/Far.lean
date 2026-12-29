/-
`rel_entr` away from `x = y` (`far_rel`): `x·(H + L)` with the error of `x·H` (`prod_core`), less the
remainder of `x/y` (`far_core`).
-/
module

public import Mathri.Special.RelEntr.F64.Near
import Mathri.Special.RelEntr.F64.Arith
import Mathri.Special.RelEntr.F64.LnAll
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.RelEntr.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem z484 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by rw [zpow_neg, one_div]; norm_cast
private theorem z500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast

/-- **`x·(H + L)`** as `P = RN(x·H)` and the rest `s`. -/
theorem prod_core (b : Bool) {x H L : Binary64} (fx : Fin64 x) (fH : Fin64 H) (fL : Fin64 L)
    (hX1 : 1 / 2 ^ 480 ≤ val x) (hX2 : val x ≤ 2 ^ 480) (hH1 : 1 / 50 ≤ |val H|) (hH2 : |val H| ≤ 2 ^ 12)
    (hL : |val L| ≤ 1 / 10 * |val H|) :
    Fin64 (x * H) ∧ Fin64 (res b x H (x * H) + x * L) ∧
      |val (x * H) - val x * val H| ≤ 101 / 100 / 2 ^ 53 * (val x * |val H|) ∧
      |val (x * H) + val (res b x H (x * H) + x * L) - val x * (val H + val L)| ≤
        val x * (201 / 100 / 2 ^ 53 * |val L| + 1 / 2 ^ 100 * |val H|) ∧
      |val (res b x H (x * H) + x * L)| ≤ val x * (101 / 100 * |val L| + 1 / 2 ^ 51 * |val H|) := by
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have aX : |val x| = val x := abs_of_pos hX
  have xH0 : 0 ≤ val x * |val H| := mul_nonneg hX.le (abs_nonneg _)
  have xL0 : 0 ≤ val x * |val L| := mul_nonneg hX.le (abs_nonneg _)
  have xL1 : val x * |val L| ≤ 1 / 10 * (val x * |val H|) := by
    have := mul_le_mul_of_nonneg_left hL hX.le; linarith only [this]
  have hT : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * (val x * |val H|) := by
    have := mul_le_mul hX1 hH1 (by norm_num) hX.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity)); norm_num
  have hB : val x * |val H| ≤ 2 ^ 492 :=
    (mul_le_mul hX2 hH2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have n1 : (2 : ℝ) ^ 492 * 100 ≤ 2 ^ 1000 := by norm_num
  have aP : |val x * val H| = val x * |val H| := by rw [abs_mul, aX]
  have aQ : |val x * val L| = val x * |val L| := by rw [abs_mul, aX]
  have p0 : (0 : ℝ) < 2 ^ 492 := by positivity
  obtain ⟨f1, -, e1⟩ := op_mul fx fH (by rw [aP]; linarith only [hB, n1, p0])
  rw [aP] at e1
  obtain ⟨f2, e2⟩ := res_spec b fx fH f1 (by rw [z484, aX]; exact le_trans (by norm_num) hX1)
    (by rw [z500, aX]; exact hX2.trans (by norm_num)) (by rw [z484]; exact le_trans (by norm_num) hH1)
    (by rw [z500]; exact hH2.trans (by norm_num))
    (by rw [abs_sub_comm, aP]; refine e1.trans ?_; linarith only [hT, xH0])
  obtain ⟨f3, -, e3⟩ := op_mul fx fL (by rw [aQ]; linarith only [hB, n1, p0, xL1])
  rw [aQ] at e3
  rw [abs_sub_comm] at e1
  set E := val x * val H - val (x * H)
  set e := res b x H (x * H)
  have a2 := abs_sub_abs_le_abs_sub (val e) E
  have a3 := abs_sub_abs_le_abs_sub (val (x * L)) (val x * val L)
  rw [aQ] at a3
  have a4 := abs_add_le (val e) (val (x * L))
  have s1 : |val e + val (x * L)| ≤ 1001 / 1000 * (val x * |val L|) + 1 / 2 ^ 52 * (val x * |val H|) := by
    linarith only [a2, a3, a4, e1, e2, e3, hT, xH0, xL0]
  obtain ⟨f4, -, e4⟩ := op_add f2 f3 (by linarith only [s1, xL1, hB, n1, p0, xH0])
  have a5 := abs_sub_abs_le_abs_sub (val (e + x * L)) (val e + val (x * L))
  refine ⟨f1, f4, ?_, ?_, ?_⟩
  · rw [abs_sub_comm]; linarith only [e1, hT, xH0]
  · rw [show val (x * H) + val (e + x * L) - val x * (val H + val L) =
      (val (e + x * L) - (val e + val (x * L))) + (val e - E) + (val (x * L) - val x * val L) + 0 by
        simp only [E]; ring]
    have t := abs_add4 (val (e + x * L) - (val e + val (x * L))) (val e - E) (val (x * L) - val x * val L) 0
    rw [abs_zero] at t
    linarith only [t, e1, e2, e3, e4, s1, hT, xH0, xL0]
  · linarith only [a5, e4, s1, hT, xH0, xL0]

/-- `log(X/Y)` off the diagonal. -/
private theorem log_low {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (h : X ≤ 32 * |X - Y|) :
    1 / 33 ≤ |Real.log (X / Y)| := by
  rw [log_w hX, abs_neg]
  obtain ⟨w, hw⟩ : ∃ w, w = (X - Y) / X := ⟨_, rfl⟩
  have hY' : 1 - w = Y / X := by rw [hw]; field_simp; ring
  have h1 : 0 < 1 - w := hY' ▸ div_pos hY hX
  rw [← hw]
  have ha : 1 / 32 ≤ |w| := by
    rw [hw, abs_div, abs_of_pos hX, le_div_iff₀ hX]; linarith only [h]
  rcases le_total 0 w with hs | hs
  · rw [abs_of_nonneg hs] at ha
    have := Real.log_le_sub_one_of_pos h1
    rw [abs_of_nonpos (by linarith only [this, hs])]; linarith only [this, ha]
  · rw [abs_of_nonpos hs] at ha
    have := Real.one_sub_inv_le_log_of_pos h1
    have h2 : (1 - w)⁻¹ ≤ 32 / 33 := by
      rw [show (32 : ℝ) / 33 = (33 / 32)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith only [ha])
    refine le_trans ?_ (le_abs_self _)
    linarith only [this, h2]

/-- `log` of a rounded quotient, by its remainder. -/
theorem log_quot {X Y Q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hQ : |Q - X / Y| ≤ 101 / 100 / 2 ^ 53 * (X / Y)) :
    0 < Q ∧ |Q * Y - X| ≤ 101 / 100 / 2 ^ 53 * X ∧
      |X * Real.log Q - (Q * Y - X) - X * Real.log (X / Y)| ≤ 1 / 2 ^ 104 * X := by
  have hXY : 0 < X / Y := div_pos hX hY
  have h0 : 0 < Q := by have := (abs_le.1 hQ).1; linarith only [this, hXY]
  have e1 : Q * Y - X = (Q - X / Y) * Y := by field_simp
  have h1 : |Q * Y - X| ≤ 101 / 100 / 2 ^ 53 * X := by
    rw [e1, abs_mul, abs_of_pos hY]
    refine (mul_le_mul_of_nonneg_right hQ hY.le).trans (le_of_eq ?_); field_simp
  refine ⟨h0, h1, ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (Q * Y - X) / X := ⟨_, rfl⟩
  have r1 : |ρ| ≤ 101 / 100 / 2 ^ 53 := by
    rw [hρ, abs_div, abs_of_pos hX, div_le_iff₀ hX]; exact h1
  have e2 : Q * Y - X = X * ρ := by rw [hρ]; field_simp
  have e3 : Real.log Q = Real.log (X / Y) + Real.log (1 + ρ) := by
    rw [← Real.log_mul hXY.ne' (by have := (abs_le.1 r1).1; have : (0 : ℝ) < 1 + ρ := by linarith only [this]
                                   exact this.ne')]
    congr 1; rw [hρ]; field_simp; ring
  rw [e2, e3, show X * (Real.log (X / Y) + Real.log (1 + ρ)) - X * ρ - X * Real.log (X / Y) =
    X * (Real.log (1 + ρ) - ρ) by ring, abs_mul, abs_of_pos hX, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hX.le
  have p : (0 : ℝ) < 1 + ρ := by have := (abs_le.1 r1).1; linarith only [this]
  have u1 := Real.log_le_sub_one_of_pos p
  have u2 := Real.one_sub_inv_le_log_of_pos p
  have r2 : ρ * ρ ≤ 11 / 10 / 2 ^ 106 := by
    have := mul_le_mul r1 r1 (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at this; refine this.trans ?_; norm_num
  have u3 : ρ - 2 * (ρ * ρ) ≤ 1 - (1 + ρ)⁻¹ := by
    rw [show 1 - (1 + ρ)⁻¹ = ρ / (1 + ρ) by field_simp; ring, le_div_iff₀ p]
    have : 0 ≤ ρ * ρ * (1 + 2 * ρ) := mul_nonneg (mul_self_nonneg _) (by
      have := (abs_le.1 r1).1; linarith only [this])
    linarith only [this]
  rw [abs_le]; constructor <;> linarith only [u1, u2, u3, r2, mul_self_nonneg ρ]

/-- `P` and `t` of `farK`. -/
theorem far_core (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hX1 : 1 / 2 ^ 480 ≤ val x) (hX2 : val x ≤ 2 ^ 480) (hY1 : 1 / 2 ^ 480 ≤ val y) (hY2 : val y ≤ 2 ^ 480)
    (hr1 : 1 / 2 ^ 480 ≤ val x / val y) (hr2 : val x / val y ≤ 2 ^ 480) (hd : val x ≤ 32 * |val x - val y|) :
    let l := lnPair b W (x / y)
    let G := val x * |Real.log (val x / val y)|
    Fin64 (x * l.1) ∧ Fin64 (farT b x y (x / y) l.1 l.2) ∧ 1 / 2 ^ 486 ≤ G ∧ G ≤ 2 ^ 490 ∧
      |val (x * l.1)| ≤ 11 / 10 * G ∧ |val (farT b x y (x / y) l.1 l.2)| ≤ 2 / 5 / 2 ^ 10 * G ∧
      |val (x * l.1) + val (farT b x y (x / y) l.1 l.2) - val x * Real.log (val x / val y)| ≤
        4 / 5 / 2 ^ 61 * G := by
  intro l G
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have hY : 0 < val y := lt_of_lt_of_le (by positivity) hY1
  have hR : 0 < val x / val y := div_pos hX hY
  have low := log_low hX hY hd
  have eq0 := rerr (val x / val y)
  rw [abs_of_pos hR] at eq0
  have fq : Fin64 (x / y) := div_fin fx fy hY.ne' (by
    rw [abs_of_pos hR]; exact hr2.trans (le_trans (by norm_num) big900))
  rw [← div_val fy fq] at eq0
  have eq1 : |val (x / y) - val x / val y| ≤ 101 / 100 / 2 ^ 53 * (val x / val y) := by
    refine eq0.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * (val x / val y) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left hr1 (by positivity))
    linarith only [this, hR]
  obtain ⟨hq, hrem, hlogq⟩ := log_quot hX hY eq1
  have e22 : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_cast
  have hq1 : 1 / 2 ^ 481 ≤ val (x / y) := by
    have := (abs_le.1 eq1).1; have n : (1 : ℝ) / 2 ^ 480 = 2 * (1 / 2 ^ 481) := by norm_num
    linarith only [this, hr1, n, hR]
  have hq2 : val (x / y) ≤ 2 ^ 481 := by
    have := (abs_le.1 eq1).2; have n : (2 : ℝ) ^ 481 = 2 * 2 ^ 480 := by norm_num
    linarith only [this, hr2, n, hR]
  obtain ⟨fH, fL, el, hL⟩ := lnPair_all b hI fq (by rw [e22]; exact le_trans (by norm_num) hq1)
  have fh : Fin64 l.1 := fH
  have fl : Fin64 l.2 := fL
  change |val l.1 + val l.2 - Real.log (val (x / y))| ≤ _ at el
  change |val l.2| ≤ _ at hL
  -- the sizes of the logarithms
  have lb : |Real.log (val x / val y)| ≤ 480 := by
    have g : ∀ z : ℝ, 1 / 2 ^ 480 ≤ z → z ≤ 2 ^ 480 → |Real.log z| ≤ 480 := by
      intro z h1 h2
      have z0 : 0 < z := lt_of_lt_of_le (by positivity) h1
      have l1 := Real.log_le_log z0 h2
      have l2 := Real.log_le_log (by positivity) h1
      rw [one_div, Real.log_inv, Real.log_pow] at l2
      rw [Real.log_pow] at l1
      have := Mathri.Real.log2_lt
      push_cast at l1 l2
      rw [abs_le]; constructor <;> linarith only [l1, l2, this]
    exact g _ hr1 hr2
  set ℓ := Real.log (val x / val y)
  set Λ := Real.log (val (x / y))
  set X := val x
  have hΛ : |Λ - ℓ| ≤ 11 / 10 / 2 ^ 53 := by
    have h1 : |X * (Λ - ℓ)| ≤ 11 / 10 / 2 ^ 53 * X := by
      have t := abs_add_le (X * Λ - (val (x / y) * val y - X) - X * ℓ) (val (x / y) * val y - X)
      rw [show X * Λ - (val (x / y) * val y - X) - X * ℓ + (val (x / y) * val y - X) = X * (Λ - ℓ) by ring] at t
      linarith only [t, hrem, hlogq, hX]
    rw [abs_mul, abs_of_pos hX, mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hX
  have aΛ : |Λ| ≤ (1 + 1 / 2 ^ 40) * |ℓ| := by
    have := abs_sub_abs_le_abs_sub Λ ℓ; linarith only [this, hΛ, low]
  have aΛ2 : (1 - 1 / 2 ^ 40) * |ℓ| ≤ |Λ| := by
    have := abs_sub_abs_le_abs_sub ℓ Λ; rw [abs_sub_comm] at this; linarith only [this, hΛ, low]
  have aH1 : |val l.1| ≤ 1001 / 1000 * |ℓ| := by
    have t := abs_sub_abs_le_abs_sub (val l.1) (Λ - val l.2)
    have t2 := abs_sub Λ (val l.2)
    rw [show val l.1 - (Λ - val l.2) = val l.1 + val l.2 - Λ by ring] at t
    linarith only [t, t2, el, hL, aΛ, low]
  have aH2 : 999 / 1000 * |ℓ| ≤ |val l.1| := by
    have t := abs_sub_abs_le_abs_sub Λ (val l.1 + val l.2)
    have t2 := abs_add_le (val l.1) (val l.2)
    rw [abs_sub_comm] at t
    linarith only [t, t2, el, hL, aΛ, aΛ2, low]
  obtain ⟨fP, fs, eP, es, bs⟩ := prod_core b fx fh fl hX1 hX2 (by linarith only [aH2, low])
    (by linarith only [aH1, lb]) (by linarith only [aH2, hL, aΛ, low])
  have G0 : 0 ≤ G := mul_nonneg hX.le (abs_nonneg _)
  have GX : 1 / 33 * X ≤ G := by
    have := mul_le_mul_of_nonneg_left low hX.le; simp only [G]; linarith only [this]
  have XH : X * |val l.1| ≤ 1001 / 1000 * G := by
    have := mul_le_mul_of_nonneg_left aH1 hX.le; simp only [G]; linarith only [this]
  have XΛ : X * |Λ| ≤ (1 + 1 / 2 ^ 40) * G := by
    have := mul_le_mul_of_nonneg_left aΛ hX.le; simp only [G]; linarith only [this]
  have XL : X * |val l.2| ≤ 3 / 2 ^ 13 * ((1 + 1 / 2 ^ 40) * G) := by
    have := mul_le_mul_of_nonneg_left hL hX.le; linarith only [this, XΛ]
  have G1 : 1 / 2 ^ 486 ≤ G := le_trans (by norm_num) ((mul_le_mul_of_nonneg_left hX1 (by norm_num)).trans GX)
  have G2 : G ≤ 2 ^ 490 := (mul_le_mul hX2 lb (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hT : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 500 * G :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left G1 (by positivity))
  -- the remainder
  have aq : |val (x / y)| = val (x / y) := abs_of_pos hq
  have ay : |val y| = val y := abs_of_pos hY
  have qy : 9 / 10 * X ≤ |val (x / y) * val y| := by
    have := abs_sub_abs_le_abs_sub X (val (x / y) * val y)
    rw [abs_sub_comm, abs_of_pos hX] at this; linarith only [this, hrem, hX]
  obtain ⟨fr, er⟩ := res_spec b fq fy fx (by rw [z484, aq]; exact le_trans (by norm_num) hq1)
    (by rw [z500, aq]; exact hq2.trans (by norm_num)) (by rw [z484, ay]; exact le_trans (by norm_num) hY1)
    (by rw [z500, ay]; exact hY2.trans (by norm_num)) (by refine hrem.trans ?_; linarith only [qy, hX])
  set R := val (x / y) * val y - X
  set r := res b (x / y) y x
  set s := res b x l.1 (x * l.1) + x * l.2
  have ar : |val r| ≤ 11 / 10 / 2 ^ 53 * (33 * G) := by
    have := abs_sub_abs_le_abs_sub (val r) R; linarith only [this, er, hrem, GX, hT, G0]
  have as : |val s| ≤ 38 / 100 / 2 ^ 10 * G := by linarith only [bs, XL, XH, G0]
  have a5 := abs_sub (val s) (val r)
  have n1 : (2 : ℝ) ^ 490 * 100 ≤ 2 ^ 1000 := by norm_num
  have p0 : (0 : ℝ) < 2 ^ 490 := by positivity
  obtain ⟨ft, -, et⟩ := op_sub fs fr (by linarith only [a5, ar, as, G0, G2, n1, p0])
  have ht : farT b x y (x / y) l.1 l.2 = s - r := rfl
  rw [ht]
  refine ⟨fP, ft, G1, G2, ?_, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (x * l.1)) (X * val l.1)
    rw [abs_mul X, abs_of_pos hX] at this; linarith only [this, eP, XH, G0]
  · have := abs_sub_abs_le_abs_sub (val (s - r)) (val s - val r)
    linarith only [this, a5, ar, as, et, hT, G0]
  · have e4 : |X * (val l.1 + val l.2) - X * Λ| ≤ 118 / 2 ^ 69 * (X * |Λ|) := by
      rw [← mul_sub, abs_mul, abs_of_pos hX]
      have := mul_le_mul_of_nonneg_left el hX.le; linarith only [this]
    rw [show val (x * l.1) + val (s - r) - X * ℓ =
      (val (s - r) - (val s - val r)) + (val (x * l.1) + val s - X * (val l.1 + val l.2)) +
        (X * (val l.1 + val l.2) - X * Λ) + ((X * Λ - R - X * ℓ) - (val r - R)) by ring]
    have t := abs_add4 (val (s - r) - (val s - val r)) (val (x * l.1) + val s - X * (val l.1 + val l.2))
        (X * (val l.1 + val l.2) - X * Λ) ((X * Λ - R - X * ℓ) - (val r - R))
    have t2 := abs_sub (X * Λ - R - X * ℓ) (val r - R)
    linarith only [t, t2, et, es, e4, hlogq, er, hrem, a5, ar, as, XL, XH, XΛ, GX, hT, G0]

/-- **`rel_entr` away from `x = y`.** -/
theorem far_rel (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (hX1 : 1 / 2 ^ 480 ≤ val x) (hX2 : val x ≤ 2 ^ 480) (hY1 : 1 / 2 ^ 480 ≤ val y) (hY2 : val y ≤ 2 ^ 480)
    (hr1 : 1 / 2 ^ 480 ≤ val x / val y) (hr2 : val x / val y ≤ 2 ^ 480) (hd : val x ≤ 32 * |val x - val y|) :
    Good (farK false b W x y) (F false (val x) (val y)) ∧ 1 / 2 ^ 486 ≤ |F false (val x) (val y)| := by
  obtain ⟨fP, ft, G1, G2, bP, bt, e⟩ := far_core b hI fx fy hX1 hX2 hY1 hY2 hr1 hr2 hd
  have hX : 0 < val x := lt_of_lt_of_le (by positivity) hX1
  have eF : |F false (val x) (val y)| = val x * |Real.log (val x / val y)| := by
    rw [F_false, abs_mul, abs_of_pos hX]
  have n1 : (2 : ℝ) ^ 490 * 100 ≤ 2 ^ 1000 := by norm_num
  have p0 : (0 : ℝ) < 2 ^ 490 := by positivity
  obtain ⟨f, v, -⟩ := op_add fP ft (by
    have := abs_add_le (val (x * (lnPair b W (x / y)).1)) (val (farT b x y (x / y) (lnPair b W (x / y)).1 (lnPair b W (x / y)).2))
    linarith only [this, bP, bt, G2, n1, p0])
  refine ⟨⟨f, _, v, ?_⟩, by rw [eF]; exact G1⟩
  rw [eF, F_false]
  refine e.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) G1))

end Mathri.Special.RelEntr.F64
