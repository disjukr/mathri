/-
**The first quadrant** of the binary64 `ellint_3`: `quadP` keeps `QOk` (`quadP_ok`), is finite at a pole too (`quadP_fin`), and is closer
for `ν ≤ -2^200`, where only `T` counts (`quadP_big`).
-/
module

public import Mathri.Special.Ellint3.F64.Quad
import Mathri.Special.Ellint3.F64.QuadPole
import Mathri.Special.Ellint3.F64.QuadBig
import Mathri.Special.Real.EllRed
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Special.Ellint3.F32 (In0)
open Mathri.Special.CompEllint3.F64 (cSel)

set_option exponentiation.threshold 2000

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {r m ν : ℝ} {k n : Binary64} {sn cn : Pair}

private theorem eq_F (b : Bool) (hf : (parm b k n).far = false) : quadP b W k n sn cn = rAdd (core3 b W sn cn (parm b k n).N (parm b k n).P2 (parm b k n).q (parm b k n).m (parm b k n).D).2 (core3 b W sn cn (parm b k n).N (parm b k n).P2 (parm b k n).q (parm b k n).m (parm b k n).D).1 := by
  unfold quadP; simp only [hf, cSel_f]

private theorem eq_A (b : Bool) (hf : (parm b k n).far = true) (hp : (parm b k n).pole = false) :
    quadP b W k n sn cn = rAdd (telA b (parm b k n).n1 (parm b k n).P2 (pAd2 (pMul b cn cn) (pMul b (parm b k n).q (pMul b sn sn))) sn cn) (pNeg (core3 b W sn cn (parm b k n).N (parm b k n).P2 (parm b k n).q (parm b k n).m (parm b k n).D).1) := by
  unfold quadP; simp only [hf, hp, cSel_f, cSel_t]

private theorem eq_L (b : Bool) (hf : (parm b k n).far = true) (hp : (parm b k n).pole = true) :
    quadP b W k n sn cn = rAdd (telL b W (parm b k n).n1 (parm b k n).P2 (pMul b sn sn) (pMul b cn cn) (pAd2 (pMul b cn cn) (pMul b (parm b k n).q (pMul b sn sn))) sn cn) (pNeg (core3 b W sn cn (parm b k n).N (parm b k n).P2 (parm b k n).q (parm b k n).m (parm b k n).D).1) := by
  unfold quadP; simp only [hf, hp, cSel_t]

/-- What the three cases give: near; `T` and `X` for `ν < 1`; the pole's `T` and `X`. -/
private theorem parts (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1)
    (n0 : 1 / 2 ^ 80 ≤ |val n|) (n1 : |val n| ≤ 2 ^ 251) (h : SCOK sn cn r) (hs : 1 / 2 ^ 62 ≤ Real.sin r) (hc : 1 / 2 ^ 62 ≤ Real.cos r)
    (hz : 1 / 2 ^ 60 ≤ Real.cos r ∨ (val k < 1 ∧ val n ≠ 1)) :
    In0 (me k) r ∧ νe n ≠ 0 ∧ ∃ p q : Pair,
      (quadP b W k n sn cn = rAdd p q ∧ νe n < 1 ∧ -1 ≤ νe n ∧ νe n ^ 2 ≤ me k ∧ Wp (773 / 10000 * 2 ^ 47) (9 / 8) 91 p (incF (me k) r) ∧
        ∀ S, SCl (νe n) (me k) (Real.sin r ^ 2) S → Wp ((S + 601 / 10000) * 2 ^ 47) (9 / 8) 700 q (incX (νe n) (me k) r)) ∨
      quadP b W k n sn cn = rAdd p (pNeg q) ∧ me k / νe n < 1 ∧ me k ≤ νe n ^ 2 ∧
        (∀ S, SCl (me k / νe n) (me k) (Real.sin r ^ 2) S → Wp ((S + 601 / 10000) * 2 ^ 47) (9 / 8) 700 q (incX (me k / νe n) (me k) r)) ∧
        (νe n < 1 ∧ Wp (637 / 10000 * 2 ^ 47) (9 / 8) 317 p (incP (νe n) (me k) r + incX (me k / νe n) (me k) r) ∧
            incP (νe n) (me k) r + incX (me k / νe n) (me k) r =
              Real.arctan (√((1 - νe n) * (1 - me k / νe n)) * √(Real.sin r ^ 2) / (√(1 - me k * Real.sin r ^ 2) * √(1 - Real.sin r ^ 2))) / √((1 - νe n) * (1 - me k / νe n)) ∨
          Geo (νe n) (me k) (Real.sin r ^ 2) ∧ ∃ L, 0 < L ∧ Wp (2 ^ 21) (9 / 8) 380 p (L / √((νe n - 1) * (1 - me k / νe n))) ∧
            (1 - νe n * Real.sin r ^ 2 ≠ 0 → ∃ e, 0 ≤ e ∧ |L - lamP (νe n) (me k) (Real.sin r ^ 2)| ≤ e / 2 ^ 53 ∧
              e + 19 / 100 * lamP (νe n) (me k) (Real.sin r ^ 2) ≤ 48 / 100 * gc (νe n) (me k) (Real.sin r ^ 2) ∧
              e + 437 / 1000 * lamP (νe n) (me k) (Real.sin r ^ 2) ≤ 71 / 100 * gc (νe n) (me k) (Real.sin r ^ 2) ∧
              min (gD' (me k) (Real.sin r ^ 2)) (gY' (νe n) (me k) (Real.sin r ^ 2)) / max (gD' (me k) (Real.sin r ^ 2)) (gY' (νe n) (me k) (Real.sin r ^ 2)) ≤
                lamP (νe n) (me k) (Real.sin r ^ 2))) := by
  have R := prl fk fn k0 k1 n0 n1
  obtain ⟨es, ec, ws, wc, s0, s1, hx, ar⟩ := sc_wp h hs hc
  obtain ⟨hp, w1, N, P, hN⟩ := parm_ok b fk fn R
  have hs2 := sq_ok b ws s0
  have hc2 := sq_ok b wc (sub_pos.2 s1)
  have m0 : 0 < me k := lt_of_lt_of_le (by positivity) R.m_lo
  have m1 := P.m1
  have hV := onem_ok b hs2 hc2 s0 hx P.wq le_rfl (by norm_num) (by norm_num) m1 (by linarith only [m0])
  have V0 : 0 < 1 - me k * Real.sin r ^ 2 := by linarith only [mul_le_mul_of_nonneg_right m1.le s0.le, s1]
  have i0 : In0 (me k) r := ⟨⟨m0.le, m1.le, h.r0.le, h.r1, V0⟩, h.sin0, h.c0⟩
  have nn : νe n ≠ 0 := fun z => by have := R.v_lo; rw [z, abs_zero] at this; exact absurd this (by norm_num)
  have hZ : 1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 120 ≤ 1 - Real.sin r ^ 2 := by
    rcases hN with ⟨-, a, rfl⟩ | ⟨-, a, rfl⟩
    · exact .inl (R.far_sq a).2.1
    · rcases hz with z | z
      · right; rw [← Real.cos_sq']; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) z 2)
      · exact .inl ((R.near a.1 a.2).2.2.2.2.2 z.2)
  have core := fun S hS => core3_ok (S := S) P (by norm_num) (by norm_num) hI b ws wc s0 hx hZ hS
  rw [ar] at core
  refine ⟨i0, nn, ?_⟩
  have eF := eq_F (W := W) (k := k) (n := n) (sn := sn) (cn := cn) b
  have eA := eq_A (W := W) (k := k) (n := n) (sn := sn) (cn := cn) b
  have eL := eq_L (W := W) (k := k) (n := n) (sn := sn) (cn := cn) b
  generalize quadP b W k n sn cn = Q at *
  generalize parm b k n = p at *
  rcases hN with ⟨hf, a, rfl⟩ | ⟨hf, a, rfl⟩
  · -- far
    have B0 : 0 < 1 - me k / νe n := sub_pos.2 P.hN
    have B1 := (R.far_sq a).2.1
    have B2 : 1 - me k / νe n ≤ 2 := by linarith only [P.N1]
    have A2 := w1.hi
    have g := R.v1
    have q : (νe n < 1 ∧ 1 / 2 ^ 200 ≤ 1 - νe n ∧ ¬1 < val n) ∨ (1 < νe n ∧ 1 / 2 ^ 52 ≤ νe n - 1 ∧ 1 < val n) := by
      rcases g with ⟨g, e⟩ | ⟨g | g, e⟩
      · left; rw [e, g]; norm_num
      · left; rw [e]; norm_num at g ⊢; exact ⟨by linarith only [g], by linarith only [g], by linarith only [g]⟩
      · right; rw [e]; norm_num at g ⊢; exact ⟨by linarith only [g], by linarith only [g], by linarith only [g]⟩
    rcases q with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
    · have ep : p.pole = false := hp.trans (decide_eq_false q3)
      refine ⟨_, _, .inr ⟨eA hf ep, P.hN, (R.far_sq a).1, fun S hS => (core S hS).1, .inl ?_⟩⟩
      have A0 : 0 < 1 - νe n := sub_pos.2 q1
      rw [abs_of_pos A0] at A2
      have K0 : 1 / 2 ^ 254 ≤ (1 - νe n) * (1 - me k / νe n) := le_trans (by norm_num) (mul_le_mul q2 B1 (by positivity) A0.le)
      have K1 : (1 - νe n) * (1 - me k / νe n) ≤ 2 ^ 254 := (mul_le_mul A2 B2 B0.le (by positivity)).trans (by norm_num)
      have et := T_atan i0 nn q1 P.hN es ec
      refine ⟨q1, ?_, et.symm⟩
      rw [← et]
      exact telA_ok b w1 P.wP A0 B0 K0 K1 hV V0 (by linarith only [mul_pos m0 s0]) ws wc s0 (sub_pos.2 s1)
    · have ep : p.pole = true := hp.trans (decide_eq_true q3)
      refine ⟨_, _, .inr ⟨eL hf ep, P.hN, (R.far_sq a).1, fun S hS => (core S hS).1, .inr ?_⟩⟩
      have G : Geo (νe n) (me k) (Real.sin r ^ 2) := ⟨m0, m1, q1, s0, s1⟩
      have A0 : 0 < νe n - 1 := sub_pos.2 q1
      rw [abs_sub_comm, abs_of_pos A0] at A2
      have K0 : 1 / 2 ^ 106 ≤ (νe n - 1) * (1 - me k / νe n) := le_trans (by norm_num) (mul_le_mul q2 B1 (by positivity) A0.le)
      have K1 : (νe n - 1) * (1 - me k / νe n) ≤ 2 ^ 254 := (mul_le_mul A2 B2 B0.le (by positivity)).trans (by norm_num)
      obtain ⟨L, L0, -, w, hL⟩ := telL_ok b hI G hx w1 P.wP K0 K1 hs2 hc2 hV ws wc
      exact ⟨G, L, L0, w, hL⟩
  · -- near
    obtain ⟨a1, a2, a3, a4, -⟩ := R.near a.1 a.2
    have hS : ∃ S, SCl (νe n) (me k) (Real.sin r ^ 2) S := by
      rcases le_total (νe n) 0 with c | c
      · exact ⟨_, .inl ⟨.inl c, rfl⟩⟩
      · rcases le_total (νe n) (me k) with d | d
        · exact ⟨_, .inr (.inl ⟨⟨c, d⟩, rfl⟩)⟩
        · exact ⟨_, .inl ⟨.inr d, rfl⟩⟩
    exact ⟨_, _, .inl ⟨eF hf, a2, a3, a4, (core _ hS.choose_spec).2, fun S hS => (core S hS).1⟩⟩

/-- A class for `N = m/ν`, `1 < ν`. -/
private theorem scl_pole {σ : ℝ} (g : Geo ν m σ) : SCl (m / ν) m σ (3759 / 10000) :=
  .inr (.inl ⟨⟨g.base.1.le, g.base.2.1.le⟩, rfl⟩)

private theorem T_ne (h : In0 m r) {K : ℝ} (K0 : 0 < K) : Real.arctan (√K * √(Real.sin r ^ 2) / (√(1 - m * Real.sin r ^ 2) * √(1 - Real.sin r ^ 2))) / √K ≠ 0 := by
  have := h.S0
  have := Real.sqrt_pos.2 h.d
  have : 0 < √(1 - Real.sin r ^ 2) := Real.sqrt_pos.2 (by rw [← Real.cos_sq']; exact pow_pos h.C0 2)
  exact (div_pos (Real.arctan_pos.2 (by positivity)) (by positivity)).ne'

theorem F_ne (h : In0 m r) : incF m r ≠ 0 := by
  exact (h.S0.trans_le ((Real.sin_le h.p0).trans (le_incF h.toAng))).ne'

/-- **The quadrant**, off the pole. -/
theorem quadP_ok (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1)
    (n0 : 1 / 2 ^ 80 ≤ |val n|) (n1 : |val n| ≤ 2 ^ 251) (h : SCOK sn cn r) (hs : 1 / 2 ^ 62 ≤ Real.sin r) (hc : 1 / 2 ^ 62 ≤ Real.cos r)
    (hz : 1 / 2 ^ 60 ≤ Real.cos r ∨ (val k < 1 ∧ val n ≠ 1)) (hw : 1 - νe n * Real.sin r ^ 2 ≠ 0) : QOk (νe n) (me k) r (quadP b W k n sn cn) := by
  obtain ⟨i0, nn, p, q, ⟨e, a1, a2, a3, wF, wX⟩ | ⟨e, a1, a2, wX, ⟨a3, wT, eT⟩ | ⟨g, L, L0, wT, hL⟩⟩⟩ := parts b hI fk fn k0 k1 n0 n1 h hs hc hz
  · obtain ⟨f1, f2, b1, b2, c1, c2⟩ := quad_near i0 a1 a2 a3 wF wX (F_ne i0)
    rw [e]; exact ⟨f1, f2, b1, b2, fun _ => ⟨c1, c2⟩, fun z => absurd z a1.not_gt⟩
  · obtain ⟨f1, f2, b1, b2, c1, c2⟩ := quad_far i0 nn a3 a1 a2 wT wX (eT ▸ T_ne i0 (mul_pos (sub_pos.2 a3) (sub_pos.2 a1)))
    rw [e]; exact ⟨f1, f2, b1, b2, fun _ => ⟨c1, c2⟩, fun z => absurd z a3.not_gt⟩
  · have w := (wX _ (scl_pole g)).mono (by norm_num : _ ≤ (4360 / 10000 * 2 ^ 47 : ℝ)) le_rfl le_rfl
    have k0 := Real.sqrt_pos.2 (mul_pos (sub_pos.2 g.v1) (sub_pos.2 a1))
    obtain ⟨f1, f2, b1, b2, -⟩ := pole_fin wT (div_pos L0 k0).ne' w
    obtain ⟨es, ec, -⟩ := sc_wp h hs hc
    rw [e]; exact ⟨f1, f2, b1, b2, fun z => absurd z g.v1.not_gt, fun _ => quad_pole i0 g hw es ec L0 wT w (hL hw)⟩

/-- **The quadrant**, at the pole too. -/
theorem quadP_fin (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1)
    (n0 : 1 / 2 ^ 80 ≤ |val n|) (n1 : |val n| ≤ 2 ^ 251) (h : SCOK sn cn r) (hs : 1 / 2 ^ 62 ≤ Real.sin r) (hc : 1 / 2 ^ 62 ≤ Real.cos r)
    (hz : 1 / 2 ^ 60 ≤ Real.cos r ∨ (val k < 1 ∧ val n ≠ 1)) :
    Fin64 (quadP b W k n sn cn).1 ∧ Fin64 (quadP b W k n sn cn).2 ∧ |val (quadP b W k n sn cn).1| ≤ 2 ^ 800 ∧ |val (quadP b W k n sn cn).2| ≤ 2 ^ 800 := by
  obtain ⟨i0, nn, p, q, ⟨e, a1, a2, a3, wF, wX⟩ | ⟨e, a1, a2, wX, ⟨a3, wT, eT⟩ | ⟨g, L, L0, wT, hL⟩⟩⟩ := parts b hI fk fn k0 k1 n0 n1 h hs hc hz
  · obtain ⟨f1, f2, b1, b2, -⟩ := quad_near i0 a1 a2 a3 wF wX (F_ne i0)
    rw [e]; exact ⟨f1, f2, b1, b2⟩
  · obtain ⟨f1, f2, b1, b2, -⟩ := quad_far i0 nn a3 a1 a2 wT wX (eT ▸ T_ne i0 (mul_pos (sub_pos.2 a3) (sub_pos.2 a1)))
    rw [e]; exact ⟨f1, f2, b1, b2⟩
  · have w := (wX _ (scl_pole g)).mono (by norm_num : _ ≤ (4360 / 10000 * 2 ^ 47 : ℝ)) le_rfl le_rfl
    obtain ⟨f1, f2, b1, b2, -⟩ := pole_fin wT (div_pos L0 (Real.sqrt_pos.2 (mul_pos (sub_pos.2 g.v1) (sub_pos.2 a1)))).ne' w
    rw [e]; exact ⟨f1, f2, b1, b2⟩

/-- **The quadrant** for `ν ≤ -2^200`. -/
theorem quadP_big (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1)
    (n0 : val n ≤ -2 ^ 200) (n1 : |val n| ≤ 2 ^ 251) (h : SCOK sn cn r) (hs : 1 / 2 ^ 62 ≤ Real.sin r) (hc : 1 / 2 ^ 62 ≤ Real.cos r)
    (hz : 1 / 2 ^ 60 ≤ Real.cos r ∨ (val k < 1 ∧ val n ≠ 1)) :
    |val (quadP b W k n sn cn).1 + val (quadP b W k n sn cn).2 - incP (νe n) (me k) r| ≤ 1 / 10 / 2 ^ 53 * incP (νe n) (me k) r := by
  have e : νe n = val n := by unfold νe; rw [ite_eq_right]; intro z; rw [z] at n0; norm_num at n0
  have a0 : 1 / 2 ^ 80 ≤ |val n| := by rw [abs_of_neg (n0.trans_lt (by norm_num))]; exact le_trans (by norm_num) (show (2 : ℝ) ^ 200 ≤ _ by linarith only [n0])
  rw [← e] at n0
  obtain ⟨i0, nn, p, q, ⟨-, -, a2, -⟩ | ⟨e, a1, a2, wX, ⟨a3, wT, eT⟩ | ⟨g, -⟩⟩⟩ := parts b hI fk fn k0 k1 a0 n1 h hs hc hz
  · exfalso; norm_num at n0; linarith only [n0, a2]
  · rw [e]
    obtain ⟨es, ec, -⟩ := sc_wp h hs hc
    exact quad_big i0 n0 hc es ec wT (wX _ (.inl ⟨.inl (div_nonpos_of_nonneg_of_nonpos i0.m0 (n0.trans (by norm_num))), rfl⟩)) (eT ▸ T_ne i0 (mul_pos (sub_pos.2 a3) (sub_pos.2 a1)))
  · exfalso; norm_num at n0; linarith only [n0, g.v1]

end Mathri.Special.Ellint3.F64
