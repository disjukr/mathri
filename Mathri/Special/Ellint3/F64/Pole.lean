/-
The pole's term `T = Λ/√K` for `1 < ν` (`telL_ok`): the pair is within `e u/√K` of it, `e` bounded by `G`; the pair is a small multiple of
`L/√K` also at the pole itself.
-/
module

public import Mathri.Special.Ellint3.F64.PoleW
public import Mathri.Special.Ellint3.F64.PoleLam
import Mathri.Special.Ellint3.F64.Term
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {ν m σ v : ℝ} {n1 P2 s2 c2 V2 sn cn : Pair}

/-- `Λ`. -/
noncomputable abbrev lamP (ν m σ : ℝ) : ℝ :=
  Real.log ((gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) / |gD' m σ ^ 2 - gY' ν m σ ^ 2|) / 2

/-- The argument of the logarithm is in range, the pole included. -/
theorem lg_range (h : Geo ν m σ) (hx : 1 / 2 ^ 124 ≤ 1 - σ) (hv : abs (v - |1 - ν * σ|) ≤ (879 / 10000 * (1 - σ) + 401 / 10000 * |1 - ν * σ|) / 2 ^ 53)
    (hl : 78 / 10000 * (1 - σ) / 2 ^ 53 ≤ v) (hq : 4145 / 10000 * max (gD' m σ) (gY' ν m σ) ≤ min (gD' m σ) (gY' ν m σ)) :
    1 / 2 ≤ Real.log ((gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) / (v * (1 - m / ν * σ))) ∧
      (gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) / (v * (1 - m / ν * σ)) ≤ 2 ^ 400 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, q1, -, q⟩ := h.pos
  have y0 : 0 < 1 - m / ν * σ := f.trans_le (d.trans e)
  have y1 : 1 - m / ν * σ ≤ 1 := by linarith only [mul_pos a h.s0]
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hl
  have W0 := abs_nonneg (1 - ν * σ)
  have hY : 4145 / 10000 * gD' m σ ≤ gY' ν m σ := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (hq.trans (min_le_right _ _))
  have hD : 4145 / 10000 * gY' ν m σ ≤ gD' m σ := (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (hq.trans (min_le_left _ _))
  have P : 23 / 10 * (|1 - ν * σ| * (1 - m / ν * σ)) ≤ (gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) := by
    by_cases w : 1 - ν * σ = 0
    · rw [w, abs_zero]; nlinarith only [D0, Y0]
    · have := (h.arm w hq).2.2.2
      have w0 := abs_pos.2 w
      rwa [le_div_iff₀ (by rw [q, abs_mul, abs_of_pos y0]; exact mul_pos w0 y0), q, abs_mul, abs_of_pos y0] at this
  have yC := h.yC
  have D1 : gD' m σ ≤ 1 := (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (by linarith only [h.s0]))).trans (Real.sqrt_le_one.2 g)
  have cw : (1 - σ) * |1 - ν * σ| ≤ |1 - ν * σ| * (1 - m / ν * σ) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (d.trans e) W0
  generalize hS : (gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) = S at *
  have S2 : gD' m σ ^ 2 ≤ S := by rw [← hS]; nlinarith only [D0, Y0]
  have S1 : S ≤ 12 := by
    have y : gY' ν m σ ≤ 2413 / 1000 := by linarith only [hD, D1]
    rw [← hS]; exact (mul_le_mul (add_le_add D1 y) (add_le_add D1 y) (add_pos D0 Y0).le (by norm_num)).trans (by norm_num)
  have S0 : 0 < S := by rw [← hS]; exact mul_pos (add_pos D0 Y0) (add_pos D0 Y0)
  have z0 := mul_pos v0 y0
  have up : v * (1 - m / ν * σ) ≤ S / (229 / 100) := by
    have := mul_le_mul_of_nonneg_right (abs_le.1 hv).2 y0.le
    linarith only [this, P, S2, S0, yC, cw]
  have r : 229 / 100 ≤ S / (v * (1 - m / ν * σ)) := by rw [le_div_iff₀ z0]; linarith only [up]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith only [r]))
    have := inv_anti₀ (by norm_num) r
    linarith only [this, (by norm_num : (229 / 100 : ℝ)⁻¹ ≤ 1 / 2)]
  · rw [div_le_iff₀ z0]
    have a1 : 1 / 2 ^ 185 ≤ v := by linarith only [hl, hx, (by norm_num : (1 : ℝ) / 2 ^ 185 ≤ 78 / 10000 * (1 / 2 ^ 124) / 2 ^ 53)]
    have a2 := mul_le_mul a1 (hx.trans (d.trans e)) (by positivity) v0.le
    norm_num at a2 ⊢
    linarith only [a2, S1]

/-- `|L - Λ|`. -/
theorem lg_diff (h : Geo ν m σ) (hw : 1 - ν * σ ≠ 0) (v0 : 0 < v) :
    |Real.log ((gD' m σ + gY' ν m σ) * (gD' m σ + gY' ν m σ) / (v * (1 - m / ν * σ))) / 2 - lamP ν m σ| = abs (Real.log v - Real.log |1 - ν * σ|) / 2 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, q1, -, q⟩ := h.pos
  have y0 : 0 < 1 - m / ν * σ := f.trans_le (d.trans e)
  have S := mul_pos (add_pos D0 Y0) (add_pos D0 Y0)
  have w0 := abs_pos.2 hw
  unfold lamP
  rw [q, abs_mul, abs_of_pos y0, Real.log_div S.ne' (mul_pos v0 y0).ne', Real.log_div S.ne' (mul_pos w0 y0).ne', Real.log_mul v0.ne' y0.ne', Real.log_mul w0.ne' y0.ne',
    ← sub_div, abs_div, abs_two, abs_sub_comm (Real.log v)]
  congr 2; ring

/-- The quotient by `√K`, around the pair's own value. -/
private theorem fin_div (b : Bool) {k l X K : ℝ} {n : ℕ} {p g : Pair} (hp : Wp k l n p X) (hk : k ≤ 2 ^ 47) (l0 : 0 ≤ l) (hl : l ≤ 5) (x0 : 1 / 2 ^ 252 ≤ X) (x1 : X ≤ 2 ^ 11)
    (hg : Wp (2 ^ 20) 3 127 g K) (K0 : 0 < K) :
    0 < pvl p ∧ pvl p ≤ 2 ^ 12 ∧ Wp (2 ^ 21) (9 / 8) 380 (pNrm (pDiv b p g)) (pvl p / K) ∧ |pvl p - X| ≤ k / 2 ^ 100 * X := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) x0
  have w := (hp.size (n' := 252) (.inr (by rw [abs_of_pos X0]; exact x0)) (by rw [abs_of_pos X0]; exact x1.trans (by norm_num)))
  have a := abs_le.1 (w.near hk)
  have e := w.err
  rw [abs_of_pos X0] at a e
  have p0 : 0 < pvl p := by linarith only [a.1, X0]
  refine ⟨p0, by linarith only [a.2, x1, X0], ?_, e⟩
  exact (((w.self hk l0 (hl.trans (by norm_num))).div b hg (by norm_num) (by norm_num) (by norm_num at hl ⊢; linarith only [hl]) (by norm_num) (by norm_num) p0.ne' K0.ne').nrm
    (by norm_num) (by norm_num at hl ⊢; linarith only [hl]) (by norm_num)).mono (by norm_num) le_rfl le_rfl

/-- **The pole's term.** -/
theorem telL_ok (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (h : Geo ν m σ) (hx : 1 / 2 ^ 124 ≤ 1 - σ) (hn : Wp 0 2 252 n1 (1 - ν))
    (hP : Wp (2 ^ 20) 7 201 P2 (1 - m / ν)) (hK : 1 / 2 ^ 106 ≤ (ν - 1) * (1 - m / ν)) (hK1 : (ν - 1) * (1 - m / ν) ≤ 2 ^ 254)
    (hs2 : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 s2 σ) (hc2 : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 c2 (1 - σ)) (hV : Wp (2 * εa + 2 ^ 20 + 2 ^ 17) (9 / 8) 130 V2 (1 - m * σ))
    (hs : Wp εa (5 / 4) 62 sn √σ) (hc : Wp εa (5 / 4) 62 cn √(1 - σ)) :
    ∃ L, 0 < L ∧ L ≤ 2 ^ 12 ∧ Wp (2 ^ 21) (9 / 8) 380 (telL b W n1 P2 s2 c2 V2 sn cn) (L / √((ν - 1) * (1 - m / ν))) ∧
      (1 - ν * σ ≠ 0 → ∃ e, 0 ≤ e ∧ |L - lamP ν m σ| ≤ e / 2 ^ 53 ∧ e + 19 / 100 * lamP ν m σ ≤ 48 / 100 * gc ν m σ ∧
        e + 437 / 1000 * lamP ν m σ ≤ 71 / 100 * gc ν m σ ∧ min (gD' m σ) (gY' ν m σ) / max (gD' m σ) (gY' ν m σ) ≤ lamP ν m σ) := by
  obtain ⟨a, b', c, d, e, f, g⟩ := h.base
  obtain ⟨D0, Y0, V0, q1, q2, q⟩ := h.pos
  have y0 : 0 < 1 - m / ν * σ := f.trans_le (d.trans e)
  have N2 : -1 ≤ m / ν := by linarith only [a]
  have hg := qG_ok b (a := pNeg n1) (A := ν - 1) (by have := hn.neg; rwa [neg_sub] at this) hP (sub_pos.2 h.v1) c (le_trans (by norm_num) hK) hK1
  obtain ⟨hD, -, D1⟩ := qD_ok b hV hc (f.trans_le d) g f h.s0.le
  have hY := qY_ok b hg.1 hg.2 hs h.s0
  obtain ⟨v, hv, hd, hl⟩ := wP_ok b h hx hn hs2 hc2
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) hl
  have hp := onem_ok b hs2 hc2 h.s0 hx hP (by norm_num) (by norm_num) (by norm_num) (by linarith only [c]) N2
  have hw := hv.mul b hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun q => (q.elim v0.ne' y0.ne').elim)
  have R := lgP_ok b hI hD (hY.mono le_rfl le_rfl (by norm_num : 189 ≤ 192)) hw D0 Y0 (mul_pos v0 y0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (lg_range h hx hd hl)
  unfold telL
  extract_lets g' v'
  have M0 : 0 < max (gD' m σ) (gY' ν m σ) := lt_max_of_lt_left D0
  rcases R with ⟨r, hr, r1, w⟩ | ⟨ar, w, ew⟩
  · have r0 : 0 < r := by rw [hr]; exact div_pos (lt_min D0 Y0) M0
    have lt : min (gD' m σ) (gY' ν m σ) < max (gD' m σ) (gY' ν m σ) := by
      have : r < 1 := by linarith only [r1]
      rwa [hr, div_lt_one M0] at this
    have hP0 : gD' m σ ^ 2 - gY' ν m σ ^ 2 ≠ 0 := fun z => by
      have : gD' m σ = gY' ν m σ := (sq_eq_sq₀ D0.le Y0.le).1 (by linarith only [z])
      rw [this, min_self, max_self] at lt; exact lt_irrefl _ lt
    have wne : 1 - ν * σ ≠ 0 := fun z => hP0 (by rw [q, z, zero_mul])
    have E := lam_rc D0 Y0 lt
    have G := lam_ge D0 Y0 lt
    have H : lamP ν m σ ≤ gc ν m σ := (lam_le D0 Y0 hP0).trans (h.H_le wne)
    rw [← hr] at E G
    have G : r ≤ lamP ν m σ := G
    rw [← E] at w
    have rr : r * r ≤ 172 / 1000 := (mul_le_mul r1 r1 r0.le (by norm_num)).trans (by norm_num)
    have r2 := mul_pos r0 r0
    have r4 : (r * r) ^ 2 ≤ 172 / 1000 * (172 / 1000) := by rw [sq]; exact mul_le_mul rr rr r2.le (by norm_num)
    have w := w.mono (k' := 1721 / 10000 * 2 ^ 47) (by norm_num at rr r4 ⊢; linarith only [rr, r4]) le_rfl le_rfl
    have rl : 1 / 2 ^ 252 ≤ r := by
      have C0 := Real.sqrt_pos.2 f
      have d1 : 1 / 2 ^ 124 ≤ gD' m σ := by
        have := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt d) C0.le
        rw [Real.mul_self_sqrt f.le] at this
        exact hx.trans this
      have k1 : 1 / 2 ^ 53 ≤ √((ν - 1) * (1 - m / ν)) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hK)
      have k2 := hg.1.hi
      rw [abs_of_pos hg.2] at k2
      have k3 := (hs.nz (Real.sqrt_pos.2 h.s0).ne').2.1
      rw [abs_of_pos (Real.sqrt_pos.2 h.s0)] at k3
      have y1 : 1 / 2 ^ 124 ≤ gY' ν m σ := le_trans (by norm_num) (mul_le_mul k1 k3 (by positivity) hg.2.le)
      have y2 : gY' ν m σ ≤ 2 ^ 127 := (mul_le_of_le_one_right hg.2.le (Real.sqrt_le_one.2 h.s1.le)).trans k2
      rw [hr, le_div_iff₀ M0]
      have := mul_le_mul_of_nonneg_left (max_le (D1.trans (by norm_num)) y2) (show (0 : ℝ) ≤ 1 / 2 ^ 252 by positivity)
      exact this.trans (le_trans (by norm_num) (le_min d1 y1))
    obtain ⟨z1, z2, z3, z4⟩ := fin_div b w (by norm_num) (by norm_num) le_rfl (rl.trans G) (by
      rw [E]
      have t := (rcI_size (e := -(r * r)) (by rw [abs_neg, abs_of_pos r2]; linarith only [rr])).2
      have := mul_le_mul_of_nonneg_left t r0.le
      norm_num; linarith only [this, r1]) hg.1 hg.2
    refine ⟨_, z1, z2, z3, fun _ => ⟨1721 / 10000 * lamP ν m σ, ?_, ?_, ?_, ?_, ?_⟩⟩
    · linarith only [G, r0]
    · refine z4.trans (le_of_eq (by ring))
    · linarith only [H, G, r0]
    · linarith only [H, G, r0]
    · rw [← hr]; exact G
  · obtain ⟨l1, l2⟩ := lg_range h hx hd hl ar
    obtain ⟨z1, z2, z3, z4⟩ := fin_div b w (by norm_num) (by norm_num) (by norm_num) (by
      linarith only [l1, (by norm_num : (1 : ℝ) / 2 ^ 252 ≤ 1 / 4)]) (by
      have := w.hi
      exact (le_abs_self _).trans this) hg.1 hg.2
    refine ⟨_, z1, z2, z3, fun wne => ?_⟩
    obtain ⟨x1, x2, x3, x4⟩ := h.arm wne ar
    have hP0 : gD' m σ ^ 2 - gY' ν m σ ^ 2 ≠ 0 := by rw [q]; exact mul_ne_zero wne y0.ne'
    have H := h.H_le wne
    have w0 := abs_pos.2 wne
    have Dl := lg_diff h wne v0
    obtain ⟨-, N⟩ := log_near f w0 hd hl
    obtain ⟨e, e0, e1, e2, e3⟩ := cmb (v := pvl _) (x := (1 - σ) / |1 - ν * σ|) (g := gc ν m σ) (Λ := lamP ν m σ) (t := abs (Real.log v - Real.log |1 - ν * σ|) / 2 * 2 ^ 53) (x2.trans H)
      ((lam_mid D0 Y0 hP0 x4).trans (mul_le_mul_of_nonneg_left H (by norm_num))) x1 (Dl.le.trans (by rw [mul_div_cancel_right₀ _ (by positivity)])) (by
        rcases N with N | ⟨N1, N⟩
        · left; linarith only [N]
        · right
          obtain ⟨u1, u2⟩ := x3 N1
          refine ⟨u2, by linarith only [N], ?_, u1.trans H⟩
          have := lam_big D0 Y0 hP0 u1 ar
          unfold gR' at H
          exact this.trans (mul_le_mul_of_nonneg_left H (by norm_num))) (by
        rw [max_eq_left (by norm_num)]; norm_num) ew
    refine ⟨e, e0, e1, e2, e3, ?_⟩
    refine lam_ge D0 Y0 (lt_of_le_of_ne min_le_max fun z => hP0 ?_)
    rcases le_total (gD' m σ) (gY' ν m σ) with k | k
    · rw [min_eq_left k, max_eq_right k] at z; rw [z, sub_self]
    · rw [min_eq_right k, max_eq_left k] at z; rw [z, sub_self]

end Mathri.Special.Ellint3.F64
