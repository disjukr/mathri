/-
The logarithm of the pole (`lgP`): `atanh` of the quotient of two pairs, by its series up to 0.4146, else `log((D + Y)²/W)/2`.
-/
module

public import Mathri.Special.Ellint3.F64.Log
public import Mathri.Special.CompEllint3.F64.Pair
public import Mathri.Special.Ellint3.F64.Term
import Mathri.Special.F64.NearU
import Mathri.Special.CompEllint3.F64.Init
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Special.CompEllint3.F64

set_option exponentiation.threshold 2000

/-- `log((D + Y)²/W)/2`, for `W` near `|D² - Y²|`. -/
def lgP (b : Bool) (W : L64Words) (d y w : Pair) : Pair :=
  let c := decide (d.1 < y.1)
  let q := pNrm (pDiv b (cSel c d y) (cSel c y d))
  let s := pAd2 d y
  if q.1 < d64 0x3fda88ce703afb7f then tTay b q (pNeg (pMul b q q)) else pHalf (lnp b W (pNrm (pDiv b (pMul b s s) w)))

section
variable {k l X : ℝ} {n : ℕ} {p : Pair}

/-- Half of a pair. -/
private theorem wp_hlf (h : Wp k l n p X) (X0 : X ≠ 0) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 9) (hn : n ≤ 60) :
    Wp (k + 2 ^ 5) (l + 1 / 2 ^ 10) (n + 1) (pHalf p) (X / 2) := by
  obtain ⟨-, x1, x2⟩ := h.nz X0
  obtain ⟨s1, s2⟩ := h.head_size (hk.trans (by norm_num)) (hl.trans (by norm_num))
  obtain ⟨fh, vh⟩ := dq_half_ok
  have w := wp_two hn
  have X1 : 1 / 2 ^ 60 ≤ |X| := w.1.trans x1
  have X2 : |X| ≤ 2 ^ 60 := x2.trans w.2
  have A0 : 0 < |X| := abs_pos.2 X0
  obtain ⟨f1, v1⟩ := half_exact h.fh (by
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]
    linarith only [s2, X1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 * (1 / 2 ^ 60)), A0]) (by linarith only [s1, X2, A0, (by norm_num : (2 : ℝ) * 2 ^ 60 ≤ 2 ^ 64)])
  have ln := h.ln.trans (mul_le_mul_of_nonneg_right (wp_cap (hl.trans (by norm_num))) A0.le)
  have e0 : val p.2 * (1 / 2) = val p.2 / 2 := by ring
  have b2 : |val p.2 / 2| = |val p.2| / 2 := by rw [abs_div, abs_two]
  obtain ⟨f2, -, e2⟩ := op_mul h.fl fh (by
    rw [vh, e0, b2]; linarith only [ln, X2, A0, (by norm_num : (2 : ℝ) ^ 60 ≤ 2 ^ 1000)])
  rw [vh, e0, b2] at e2
  have aX : |X / 2| = |X| / 2 := by rw [abs_div, abs_two]
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * |X| := by
    linarith only [X1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (1 / 2 ^ 60))]
  refine ⟨f1, f2, .inr ?_, ?_, ?_, ?_⟩
  · rw [aX, pow_succ, show (1 : ℝ) / (2 ^ n * 2) = 1 / 2 ^ n / 2 by field_simp]; linarith only [x1]
  · rw [aX, pow_succ]; linarith only [x2, A0, abs_nonneg X]
  · change |val (p.2 * _)| ≤ _
    have := abs_sub_abs_le_abs_sub (val (p.2 * d64 0x3fe0000000000000)) (val p.2 / 2)
    rw [b2] at this
    have r : (l + 1 / 2 ^ 10) / 2 ^ 53 * |X / 2| = l / 2 ^ 53 * |X| / 2 + 1 / 2 ^ 64 * |X| := by rw [aX]; ring
    rw [r]; linarith only [this, e2, h.ln, ln, t, A0]
  · change |val (p.1 * _) + val (p.2 * _) - _| ≤ _
    rw [v1, show val p.1 / 2 + val (p.2 * d64 0x3fe0000000000000) - X / 2 =
      (val p.1 + val p.2 - X) / 2 + (val (p.2 * d64 0x3fe0000000000000) - val p.2 / 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have r : (k + 2 ^ 5) / 2 ^ 100 * |X / 2| = k / 2 ^ 100 * |X| / 2 + 1 / 2 ^ 96 * |X| := by rw [aX]; ring
    rw [r]; linarith only [h.err, e2, ln, t, A0]

end

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {kd ky kw κ D Y w' : ℝ} {n nw : ℕ} {d y w : Pair}

/-- The logarithm. -/
private theorem lg_log (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hd : Wp κ (9 / 8) n d D) (hy : Wp κ (9 / 8) n y Y) (hw : Wp kw (9 / 8) nw w w')
    (D0 : 0 < D) (Y0 : 0 < Y) (w0 : 0 < w') (hn : n ≤ 230) (hnw : nw ≤ 460) (k0 : 0 ≤ κ) (hk : κ ≤ 2 ^ 43) (kw0 : 0 ≤ kw) (hkw : kw ≤ 2 ^ 44)
    (hL : 1 / 2 ≤ Real.log ((D + Y) * (D + Y) / w')) (hM : (D + Y) * (D + Y) / w' ≤ 2 ^ 400) :
    Fin64 (pHalf (lnp b W (pNrm (pDiv b (pMul b (pAd2 d y) (pAd2 d y)) w)))).1 ∧ Fin64 (pHalf (lnp b W (pNrm (pDiv b (pMul b (pAd2 d y) (pAd2 d y)) w)))).2 ∧
      Wp (2 * (2 * κ + kw + 2 ^ 18) + 2 ^ 40 + 2 ^ 5) (5 / 4) 11 (pHalf (lnp b W (pNrm (pDiv b (pMul b (pAd2 d y) (pAd2 d y)) w)))) (Real.log ((D + Y) * (D + Y) / w') / 2) ∧
      |val (pHalf (lnp b W (pNrm (pDiv b (pMul b (pAd2 d y) (pAd2 d y)) w)))).1 + val (pHalf (lnp b W (pNrm (pDiv b (pMul b (pAd2 d y) (pAd2 d y)) w)))).2 -
        Real.log ((D + Y) * (D + Y) / w') / 2| ≤ (κ + kw / 2 + 2 ^ 18 + 2 ^ 41 * (Real.log ((D + Y) * (D + Y) / w') / 2)) / 2 ^ 100 := by
  have S0 : 0 < D + Y := add_pos D0 Y0
  have SS := mul_pos S0 S0
  have Q0 : 0 < (D + Y) * (D + Y) / w' := div_pos SS w0
  norm_num at hk hkw
  have hs := hd.ad2 hy (mul_pos D0 Y0).le (by norm_num; linarith only [hk]) (by norm_num) (by norm_num) (by omega)
  have h2 := hs.mul b hs (by norm_num; linarith only [hk]) (by norm_num; linarith only [hk]) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (fun h => (h.elim S0.ne' S0.ne').elim)
  have L1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.2 (by norm_num)
  have Q1 : 1 ≤ (D + Y) * (D + Y) / w' := L1.le.trans ((Real.le_log_iff_exp_le Q0).1 hL)
  have hq := (h2.divc (c := 400) b hw (by norm_num; linarith only [hk]) (by norm_num; linarith only [hkw]) (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) SS.ne' w0.ne'
    (by rw [← div_eq_mul_inv, abs_of_pos Q0]; exact le_trans (by norm_num) Q1) (by rw [← div_eq_mul_inv, abs_of_pos Q0]; exact hM)).nrm
    (by norm_num; linarith only [hk, hkw]) (by norm_num) (by norm_num)
  set Q := (D + Y) * (D + Y) / w' with hQ
  have hl := lnp_ok b hI hq Q0 (by positivity) (by norm_num; linarith only [hk, hkw]) (by norm_num) (by norm_num) (le_trans (by norm_num) hL) le_rfl
  have l0 : 0 < Real.log Q := by linarith only [hL]
  have i0 := one_div_pos.2 l0
  have i1 : 1 / Real.log Q ≤ 2 := by rw [div_le_iff₀ l0]; linarith only [hL]
  have K := mul_le_mul_of_nonneg_left i1 (show 0 ≤ κ + 2 ^ 7 + (κ + 2 ^ 7) + 2 ^ 15 + kw + 2 ^ 17 + 2 ^ 16 by positivity)
  have hh := wp_hlf hl l0.ne' (by norm_num at K ⊢; linarith only [K, hk, hkw]) (by norm_num) (by norm_num)
  refine ⟨hh.fh, hh.fl, hh.mono (by norm_num at K ⊢; linarith only [K]) (by norm_num) (by norm_num), hh.err.trans ?_⟩
  rw [abs_of_pos (half_pos l0), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have e : (κ + 2 ^ 7 + (κ + 2 ^ 7) + 2 ^ 15 + kw + 2 ^ 17 + 2 ^ 16) * (1 / Real.log Q) * (Real.log Q / 2) = (κ + 2 ^ 7 + (κ + 2 ^ 7) + 2 ^ 15 + kw + 2 ^ 17 + 2 ^ 16) / 2 := by
    field_simp
  rw [add_mul, add_mul, e]
  linarith only [l0]

/-- **The logarithm of the pole.** -/
theorem lgP_ok (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hd : Wp kd (9 / 8) n d D) (hy : Wp ky (9 / 8) n y Y) (hw : Wp kw (9 / 8) nw w w')
    (D0 : 0 < D) (Y0 : 0 < Y) (w0 : 0 < w') (hn : n ≤ 195) (hnw : nw ≤ 460) (kd0 : 0 ≤ kd) (hkd : kd ≤ 2 ^ 43) (ky0 : 0 ≤ ky) (hky : ky ≤ 2 ^ 43) (hks : kd + ky ≤ 2 ^ 43) (kw0 : 0 ≤ kw) (hkw : kw ≤ 2 ^ 44)
    (hL : 4145 / 10000 * max D Y ≤ min D Y → 1 / 2 ≤ Real.log ((D + Y) * (D + Y) / w') ∧ (D + Y) * (D + Y) / w' ≤ 2 ^ 400) :
    (∃ q, q = min D Y / max D Y ∧ q ≤ 4147 / 10000 ∧ Wp ((kd + ky) * (1 + 3 / 4 * (q * q)) + 7 / 2 * 2 ^ 47 * (q * q) ^ 2 + 2 ^ 33) 5 (2 * n + 1) (lgP b W d y w) (q * rcI (-(q * q)))) ∨
      (4145 / 10000 * max D Y ≤ min D Y ∧ Wp (2 * (2 * max kd ky + kw + 2 ^ 18) + 2 ^ 40 + 2 ^ 5) (5 / 4) 11 (lgP b W d y w) (Real.log ((D + Y) * (D + Y) / w') / 2) ∧
        |val (lgP b W d y w).1 + val (lgP b W d y w).2 - Real.log ((D + Y) * (D + Y) / w') / 2| ≤
          (max kd ky + kw / 2 + 2 ^ 18 + 2 ^ 41 * (Real.log ((D + Y) * (D + Y) / w') / 2)) / 2 ^ 100) := by
  obtain ⟨f5, v5⟩ : Fin64 (d64 0x3fda88ce703afb7f) ∧ val (d64 0x3fda88ce703afb7f) = 7468769622031231 / 2 ^ 54 := by
    have := of_decodes (w := 0x3fda88ce703afb7f) (q := 7468769622031231 / 2 ^ 54) (by decide +kernel); push_cast at this; exact this
  norm_num at hkd hky hks
  have a1 := abs_le.1 (hd.head' (by norm_num; linarith only [hkd]) (by norm_num))
  have a2 := abs_le.1 (hy.head' (by norm_num; linarith only [hky]) (by norm_num))
  rw [abs_of_pos D0] at a1
  rw [abs_of_pos Y0] at a2
  have M : 0 < max D Y := lt_max_of_lt_left D0
  -- the quotient
  obtain ⟨r, r0, hq, rl⟩ : ∃ r, 0 < r ∧ Wp (kd + ky + 2 ^ 17) (9 / 8) (2 * n) (pNrm (pDiv b (cSel (decide (d.1 < y.1)) d y) (cSel (decide (d.1 < y.1)) y d))) r ∧
      ((r = min D Y / max D Y) ∨ (99 / 100 ≤ r ∧ 99 / 100 * max D Y ≤ min D Y)) := by
    by_cases c : d.1 < y.1
    · rw [decide_eq_true c]
      rw [lt_iff hd.fh hy.fh] at c
      refine ⟨D / Y, div_pos D0 Y0, ((hd.div b hy (by norm_num; linarith only [hkd]) (by norm_num; linarith only [hky]) (by norm_num) (by norm_num) (by omega) D0.ne' Y0.ne').nrm
        (by norm_num; linarith only [hkd, hky]) (by norm_num) (by omega)).mono le_rfl le_rfl (by omega), ?_⟩
      rcases le_total D Y with h | h
      · left; rw [min_eq_left h, max_eq_right h]
      · right; rw [min_eq_right h, max_eq_left h, le_div_iff₀ Y0]
        constructor <;> linarith only [c, a1.1, a2.2, h, D0, Y0]
    · rw [decide_eq_false c]
      rw [lt_iff hd.fh hy.fh, not_lt] at c
      refine ⟨Y / D, div_pos Y0 D0, ((hy.div b hd (by norm_num; linarith only [hky]) (by norm_num; linarith only [hkd]) (by norm_num) (by norm_num) (by omega) Y0.ne' D0.ne').nrm
        (by norm_num; linarith only [hkd, hky]) (by norm_num) (by omega)).mono (by linarith only []) le_rfl (by omega), ?_⟩
      rcases le_total Y D with h | h
      · left; rw [min_eq_right h, max_eq_left h]
      · right; rw [min_eq_left h, max_eq_right h, le_div_iff₀ D0]
        constructor <;> linarith only [c, a2.1, a1.2, h, D0, Y0]
  unfold lgP
  extract_lets c q s
  have hq : Wp (kd + ky + 2 ^ 17) (9 / 8) (2 * n) q r := hq
  have q1 := abs_le.1 (hq.head' (by norm_num; linarith only [hkd, hky]) (by norm_num))
  rw [abs_of_pos r0] at q1
  split
  · rename_i h
    rw [lt_iff hq.fh f5, v5] at h
    have r1 : r ≤ 4147 / 10000 := by norm_num at h; linarith only [h, q1.1]
    left
    refine ⟨r, rl.resolve_right fun g => by linarith only [g.1, r1], r1, ?_⟩
    have hs := (hq.mul b hq (by norm_num; linarith only [hkd, hky]) (by norm_num; linarith only [hkd, hky]) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
      (fun h => (h.elim r0.ne' r0.ne').elim)).neg
    have rr : r * r ≤ 172 / 1000 := (mul_le_mul r1 r1 r0.le (by norm_num)).trans (by norm_num)
    have ar : |-(r * r)| = r * r := by rw [abs_neg, abs_of_pos (mul_pos r0 r0)]
    have kt : KT (kd + ky + 2 ^ 17 + (kd + ky + 2 ^ 17) + 2 ^ 15) (9 / 8) 158 _ (-(r * r)) := KT.of_wp hs (by norm_num; linarith only [hkd, hky]) (by norm_num)
      (by rw [ar]; exact rr.trans (by norm_num))
    have t := tTay_ok b (by omega) hq r0 (by norm_num; linarith only [hkd, hky]) kt (by positivity) (by norm_num; linarith only [hks]) (by rw [ar]; exact rr.trans (by norm_num))
    rw [ar] at t
    refine t.mono ?_ le_rfl le_rfl
    have e0 := mul_pos r0 r0
    have := mul_nonneg (add_nonneg kd0 ky0) e0.le
    norm_num at rr ⊢
    linarith only [this, rr, e0]
  · rename_i h
    rw [lt_iff hq.fh f5, v5, not_lt] at h
    right
    have g : 4145 / 10000 * max D Y ≤ min D Y := by
      rcases rl with g | g
      · have : 4145 / 10000 ≤ min D Y / max D Y := by rw [← g]; norm_num at h; linarith only [h, q1.2]
        rwa [le_div_iff₀ M] at this
      · linarith only [g.2, M]
    obtain ⟨l1, l2⟩ := hL g
    obtain ⟨-, -, t1, t2⟩ := lg_log b hI (hd.mono (le_max_left kd ky) le_rfl le_rfl) (hy.mono (le_max_right kd ky) le_rfl le_rfl) hw D0 Y0 w0 (by omega) hnw
      (kd0.trans (le_max_left _ _)) (max_le (by norm_num; exact hkd) (by norm_num; exact hky)) kw0 hkw l1 l2
    exact ⟨g, t1, t2⟩

end Mathri.Special.Ellint3.F64
