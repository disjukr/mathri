/-
The binary64 `beta` and `lbeta` for `a < 16` (docs/beta64.md): `log(Γ(a)Γ(1 + b)/Γ(a + b))` for `b < 1 ≤ a`, `log B(a, b)` for
`1 ≤ b`, and `log(Γ(1 + a)Γ(1 + b)/Γ(1 + a + b))` for `a < 1`, by three rows (`smV`, `smV_ap`).
-/
module

public import Mathri.Special.Beta.F64.Small
import Mathri.F64.Split
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Ops
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Digamma (psi)

set_option exponentiation.threshold 2000

/-- `log Γ` to the second order. -/
theorem lG_two {x e : ℝ} (hx : 1 ≤ x) (he : |e| ≤ 1 / 64) : |lG (x + e) - lG x - e * psi x| ≤ 4 * |e| * |e| := by
  have he' := abs_le.1 he
  have h0 : 0 < min x (x + e) := lt_min (by linarith only [hx]) (by linarith only [hx, he'.1])
  have hd : ∀ y ∈ Set.uIcc x (x + e), HasDerivWithinAt (fun y => lG y - y * psi x) (psi y - 1 * psi x) (Set.uIcc x (x + e)) y := fun y hy =>
    ((hasDerivAt_lG (lt_of_lt_of_le h0 hy.1)).sub ((hasDerivAt_id y).mul_const (psi x))).hasDerivWithinAt
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4 * |e|) hd (fun y hy => by
      rw [Real.norm_eq_abs, one_mul]
      have hyx : |y - x| ≤ |e| := by
        have := Set.abs_sub_left_of_mem_uIcc hy
        rwa [add_sub_cancel_left] at this
      have := psi_near (t := x) (h := y - x) (by linarith only [hx]) (by linarith only [hyx, he])
      rw [add_sub_cancel] at this
      linarith only [this, hyx])
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at m
  refine le_of_eq_of_le ?_ m
  congr 1; ring

/-- A sum of two values below `2^K` rounds below `2^(K+1)`. -/
private theorem rn_two {x y : ℝ} (gx : OnGrid x) (gy : OnGrid y) {K : ℤ} (hK : K = 0 ∨ K = 4) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    Model.roundAt fmt (x + y) < 2 ^ (K + 1) := by
  have one : ∀ {z : ℝ}, OnGrid z → z < 2 ^ K → z ≤ 2 ^ K - 2 ^ (K - 53) := fun {z} gz hz => by
    have e1 : (2 : ℝ) ^ (K - 1) = 2 ^ K / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
    have e2 : (2 : ℝ) ^ (K - 53) = 2 ^ K / 2 ^ 53 := by rw [zpow_sub₀ (by norm_num)]; norm_num
    have p := two_zpow_pos K
    rcases lt_or_ge z (2 ^ (K - 1)) with h | h
    · rw [e2]; rw [e1] at h; linarith only [h, p]
    · obtain ⟨n, hn⟩ := exists_int_of_le gz (K - 1) (h.trans (le_abs_self _))
      rw [show K - 1 - 52 = K - 53 by ring] at hn
      have p2 := two_zpow_pos (K - 53)
      have e3 : (2 : ℝ) ^ K = 2 ^ 53 * 2 ^ (K - 53) := by rw [e2]; field_simp
      rw [hn, e3] at hz
      have hn2 : (n : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
        have := lt_of_mul_lt_mul_right hz p2.le
        norm_num at this ⊢; exact this
      have hn3 : n ≤ 2 ^ 53 - 1 := by have := Int.cast_lt.1 hn2; omega
      have hn4 : (n : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast hn3
      rw [hn, e3]
      have := mul_le_mul_of_nonneg_right hn4 p2.le
      linarith only [this]
  have hs : x + y ≤ 2 ^ (K + 1) - 2 ^ (K - 52) := by
    have e1 : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
    have e2 : (2 : ℝ) ^ (K - 52) = 2 * 2 ^ (K - 53) := by rw [show K - 52 = K - 53 + 1 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    linarith only [one gx hx, one gy hy, e1, e2]
  have g : OnGrid ((2 : ℝ) ^ (K + 1) - 2 ^ (K - 52)) := by
    have := onGrid_of_int (2 ^ 53 - 1) (K - 52) (by norm_num) (by rcases hK with rfl | rfl <;> norm_num)
    have e : (((2 ^ 53 - 1 : ℤ)) : ℝ) * 2 ^ (K - 52) = 2 ^ (K + 1) - 2 ^ (K - 52) := by
      rw [show (((2 ^ 53 - 1 : ℤ)) : ℝ) = 2 ^ 53 - 1 by norm_num, sub_mul, one_mul, show K + 1 = 53 + (K - 52) by ring,
        zpow_add₀ (by norm_num) 53]
      norm_num
    rwa [e] at this
  exact lt_of_le_of_lt (rn_le g hs) (by linarith only [two_zpow_pos (K - 52)])

/-- A row as a pair. -/
def rowP (b : Bool) (T : List (BitVec 64)) (o : Bool) (x : Binary64) : Binary64 × Binary64 := normP (g1F b T o x)

theorem rowP_ap (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {o : Bool} {x : Binary64} (fx : Fin64 x)
    (ho : if o then 1 / 2 ^ 70 ≤ val x ∧ val x < 2 else 1 ≤ val x ∧ val x < 32) :
    Ap (rowP b T o x) (lG (argR o (val x))) (if val x < 16 then 4 / 5 / 2 ^ 57 else 27 / 25 / 2 ^ 57) 140 := by
  obtain ⟨g1, g2, e, l, -, -, r1, r2⟩ := g1F_spec b hT fx ho
  have v := lG_mid r1 (by linarith only [r2])
  have e2 : |val (g1F b T o x).1 + val (g1F b T o x).2 - lG (argR o (val x))| ≤ 1 / 2 ^ 50 := e.trans (by split_ifs <;> norm_num)
  refine normP_ap g1 g2 e ?_ (by norm_num) (by norm_num)
  have a := abs_le.1 v; have a2 := abs_le.1 e2; have a3 := abs_le.1 l
  have : |val (g1F b T o x).1| ≤ 137 := by rw [abs_le]; constructor <;> linarith only [a.1, a.2, a2.1, a2.2, a3.1, a3.2]
  linarith only [this, l]

/-- The sum of three rows, `a ≥ b`. -/
def smV (b : Bool) (T : List (BitVec 64)) (x y : Binary64) : Binary64 × Binary64 :=
  let o := decide (x < d64 w1P)
  let s := t2s x y
  addLo (addP (addP (rowP b T o x) (rowP b T (decide (y < d64 w1P)) y)) (negP (rowP b T o s.1))) (-(s.2 * g1D b T o s.1))

/-- **The sum of three rows**. -/
theorem smV_ap (b : Bool) {T : List (BitVec 64)} (hT : RowsOK T) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h0 : 1 / 2 ^ 70 ≤ val y) (hxy : val y ≤ val x) (hx : val x < 16) :
    Ap (smV b T x y) (lG (argR (decide (val x < 1)) (val x)) + lG (argR (decide (val y < 1)) (val y)) -
      lG (argR (decide (val x < 1)) (val x + val y))) (3 / 2 ^ 57) 450 := by
  obtain ⟨f1, v1⟩ := one_P
  have ox : ∀ {z : Binary64}, Fin64 z → decide (z < d64 w1P) = decide (val z < 1) := fun fz => by
    rw [decide_eq_decide, lt_iff fz f1, v1]
  have y0 : 0 < val y := lt_of_lt_of_le (by positivity) h0
  have big : (100 : ℝ) ≤ 2 ^ 900 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 10 ≤ 900 by norm_num))
  obtain ⟨g1, g2, w1, w2⟩ := t2s_spec fx fy (by rw [abs_of_pos (by linarith only [y0, hxy])]; linarith only [hx, big])
    (by rw [abs_of_pos y0]; linarith only [hx, big, hxy])
  unfold smV
  rw [ox fx, ox fy]
  dsimp only
  generalize t2s x y = s at *
  have rs := rn_err (val x + val y)
  rw [← w1, abs_of_pos (by linarith only [y0, hxy] : 0 < val x + val y)] at rs
  have he : |val s.2| ≤ (val x + val y) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show val s.2 = -(val s.1 - (val x + val y)) by linarith only [w2], abs_neg]; exact rs
  have t : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 80 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have he2 : |val s.2| ≤ 33 / 2 ^ 53 := by linarith only [he, t, hx, hxy]
  -- the place of the third row
  have hs : if decide (val x < 1) = true then 1 / 2 ^ 70 ≤ val s.1 ∧ val s.1 < 2 else 1 ≤ val s.1 ∧ val s.1 < 32 := by
    have gx := onGrid_val fx; have gy := onGrid_val fy
    have hge : val x ≤ val s.1 := by rw [w1]; exact rn_ge gx (by linarith only [y0])
    by_cases h : val x < 1
    · rw [ite_eq_left (by simpa using h)]
      refine ⟨h0.trans (hxy.trans hge), ?_⟩
      have := rn_two gx gy (.inl rfl) (by rw [zpow_zero]; exact h) (by rw [zpow_zero]; linarith only [h, hxy])
      rw [← w1] at this; norm_num at this; exact this
    · rw [ite_eq_right (by simpa using h)]
      refine ⟨(not_lt.1 h).trans hge, ?_⟩
      have := rn_two gx gy (.inr rfl) (by norm_num; exact hx) (by norm_num; linarith only [hx, hxy])
      rw [← w1] at this; norm_num at this; exact this
  have hX : if decide (val x < 1) = true then 1 / 2 ^ 70 ≤ val x ∧ val x < 2 else 1 ≤ val x ∧ val x < 32 := by
    by_cases h : val x < 1
    · rw [ite_eq_left (by simpa using h)]; exact ⟨h0.trans hxy, by linarith only [h]⟩
    · rw [ite_eq_right (by simpa using h)]; exact ⟨not_lt.1 h, by linarith only [hx]⟩
  have hY : if decide (val y < 1) = true then 1 / 2 ^ 70 ≤ val y ∧ val y < 2 else 1 ≤ val y ∧ val y < 32 := by
    by_cases h : val y < 1
    · rw [ite_eq_left (by simpa using h)]; exact ⟨h0, by linarith only [h]⟩
    · rw [ite_eq_right (by simpa using h)]; exact ⟨not_lt.1 h, by linarith only [hx, hxy]⟩
  have pX := rowP_ap b hT fx hX
  have pY := rowP_ap b hT fy hY
  have pS := rowP_ap b hT g1 hs
  rw [ite_eq_left hx] at pX
  rw [ite_eq_left (by linarith only [hx, hxy] : val y < 16)] at pY
  obtain ⟨-, -, -, -, fD, eD, r1, r2⟩ := g1F_spec b hT g1 hs
  -- the slope
  have hR : argR (decide (val x < 1)) (val x + val y) = argR (decide (val x < 1)) (val s.1) + val s.2 := by
    unfold argR; split_ifs <;> linarith only [w2]
  have hRs : val s.1 ≤ argR (decide (val x < 1)) (val s.1) := by unfold argR; split_ifs <;> linarith only
  rw [hR]
  generalize argR (decide (val x < 1)) (val s.1) = R at *
  generalize g1D b T (decide (val x < 1)) s.1 = D at *
  have R0 : 0 < R := by linarith only [r1]
  have hψ := psi_mid (t := R) (by linarith only [r1]) (by linarith only [r2])
  have i1 : 1 / (59 * R) ≤ 1 / 59 := one_div_le_one_div_of_le (by norm_num) (by linarith only [r1])
  have hD : |val D| ≤ 5 := by
    have := abs_le_of_sub eD
    linarith only [this, i1, hψ]
  have hpD : |val s.2 * val D| ≤ 33 / 2 ^ 53 * 5 := by rw [abs_mul]; exact mul_le_mul he2 hD (abs_nonneg _) (by positivity)
  obtain ⟨fP, vP⟩ := mul_ok g2 fD (hpD.trans (by norm_num))
  have rP := rn_err (val s.2 * val D)
  rw [← vP] at rP
  have hP2 := abs_le_of_sub rP
  have a1 := addP_ap pX pY (by norm_num) (by norm_num)
  have a2 := addP_ap a1 (negP_ap pS) (by norm_num) (by norm_num)
  have a3 := addLo_ap (d := -(s.2 * D)) (a2.mono le_rfl (show _ ≤ (440 : ℝ) by norm_num)) (neg_fin fP)
    (by rw [val_neg fP, abs_neg]; linarith only [hP2, hpD, t]) (by norm_num) (by norm_num)
  rw [val_neg fP] at a3
  have two := lG_two r1 (e := val s.2) (he2.trans (by norm_num))
  have q1 : |val s.2 * (val D - psi R)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 80) / 59 * (33 / 32) := by
    rw [abs_mul]
    have h1 : |val s.2| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 80) * (R * (33 / 32)) := by
      have : val x + val y ≤ R * (1 + 1 / 2 ^ 20) := by linarith only [w2, hRs, (abs_le.1 he2).2, r1]
      linarith only [he, t, this, r1]
    refine (mul_le_mul h1 eD (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have q2 : 4 * |val s.2| * |val s.2| ≤ 1 / 2 ^ 80 := by
    have := mul_le_mul he2 he2 (abs_nonneg _) (by positivity)
    linarith only [this, show 4 * (33 / 2 ^ 53 * (33 / 2 ^ 53)) ≤ (1 : ℝ) / 2 ^ 80 by norm_num]
  have near : |(lG (argR (decide (val x < 1)) (val x)) + lG (argR (decide (val y < 1)) (val y)) + -lG R + -val (s.2 * D)) -
      (lG (argR (decide (val x < 1)) (val x)) + lG (argR (decide (val y < 1)) (val y)) - lG (R + val s.2))| ≤ 3 / 10 / 2 ^ 57 := by
    rw [show (lG (argR (decide (val x < 1)) (val x)) + lG (argR (decide (val y < 1)) (val y)) + -lG R + -val (s.2 * D)) -
      (lG (argR (decide (val x < 1)) (val x)) + lG (argR (decide (val y < 1)) (val y)) - lG (R + val s.2)) =
      (lG (R + val s.2) - lG R - val s.2 * psi R) - (val (s.2 * D) - val s.2 * val D) - val s.2 * (val D - psi R) by ring]
    have j1 := abs_sub (lG (R + val s.2) - lG R - val s.2 * psi R - (val (s.2 * D) - val s.2 * val D)) (val s.2 * (val D - psi R))
    have j2 := abs_sub (lG (R + val s.2) - lG R - val s.2 * psi R) (val (s.2 * D) - val s.2 * val D)
    linarith only [j1, j2, two, q2, rP, hpD, t, q1]
  refine (a3.of_near near).mono ?_ (by norm_num)
  split_ifs <;> norm_num

end Mathri.Special.Beta.F64
