/-
`nearX` (`Mathri.Special.BesselN.F64.OscFn`): `z(r - 2ntq)` as a pair, in proportion to `z·r` (`OIn.near`).
-/
module

public import Mathri.Special.BesselN.F64.OscGeo
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

variable {n x : Binary64} {r : ℝ}

/-- What the last renormalization of the phase gives: it is exact. -/
theorem nrm_last {p : Binary64 × Binary64} (f1 : Fin64 p.1) (f2 : Fin64 p.2) (hl : |val p.2| ≤ |val p.1|) (hH : |val p.1| ≤ 2 ^ 1010) (s0 : 1 / 2 ^ 20 ≤ val p.1 + val p.2) :
    Fin64 (nrmD p).1 ∧ Fin64 (nrmD p).2 ∧ val (nrmD p).1 + val (nrmD p).2 = val p.1 + val p.2 ∧ 1 / 2 ^ 26 ≤ val (nrmD p).1 ∧
      |val (nrmD p).2| ≤ val (nrmD p).1 / 2 ^ 52 ∧ |val (nrmD p).2| ≤ (val p.1 + val p.2) / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have s1 : 0 < val p.1 + val p.2 := lt_of_lt_of_le (by positivity) s0
  have k := (Pb.nrmW (p := p) (X := val p.1 + val p.2) (e := 0) ⟨f1, f2, le_rfl, le_rfl, by rw [sub_self, abs_zero]⟩ hl hH (by rw [add_zero, abs_of_pos s1])).1
  have e : val (nrmD p).1 + val (nrmD p).2 = val p.1 + val p.2 := sub_eq_zero.1 (abs_nonpos_iff.1 k.e)
  have l := k.l
  have a := abs_le.1 l
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 20) := by norm_num
  exact ⟨k.fh, k.fl, e, by linarith only [e, a.2, s0, T, (by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 ^ 20 / 2)], by linarith only [e, a.2, l, s0, T], l⟩

/-- `±2n`. -/
theorem OIn.dbl (h : OIn n x r) : Fin64 (word 0xc000000000000000 * n) ∧ val (word 0xc000000000000000 * n) = -(2 * val n) := by
  have k := of_decodes (w := 0xc000000000000000) (q := -2) (by decide +kernel)
  have v : val (word 0xc000000000000000) = -2 := by have := k.2; push_cast at this; exact this
  obtain ⟨f, e, -⟩ := op_mul k.1 h.fn (by
    rw [v, abs_mul, abs_of_pos (by linarith only [h.n2] : 0 < val n)]; norm_num; linarith only [h.n31, (by norm_num : (2 : ℝ) ^ 32 ≤ 2 ^ 1000)])
  refine ⟨f, ?_⟩
  rw [e, v, show -2 * val n = -(2 * val n) by ring, roundAt_of_onGrid (onGrid_neg (onGrid_two_mul (onGrid_val h.fn)))]

/-- The geometry for `x ≤ 2n`: `t²` in terms of `r` and `n`. -/
theorem OIn.near_geo (h : OIn n x r) (c : ¬OFar n x) (g : 41 * val n ^ 2 ≤ r ^ 3) :
    2 * val n * tOs n x r = r * (1 - tOs n x r ^ 2) ∧ 4 ≤ tOs n x r ^ 2 * r ∧ r ≤ 2 ^ 32 ∧ r ≤ 173206 / 100000 * val n := by
  have r0 := h.r0
  have n0 : 0 < val n := by linarith only [h.n2]
  have x0 := h.x0
  have e : tOs n x r = r / (val x + val n) := by rw [tOs, ite_eq_right c]
  rw [h.far_iff, not_lt] at c
  have rx := h.rx
  have q : r ^ 2 = (val x - val n) * (val x + val n) := h.prod.symm
  refine ⟨?_, ?_, by linarith only [rx, c, h.n31], ?_⟩
  · rw [e, div_pow, q]; field_simp; ring
  · rw [e, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (val x + val n) ^ 2 ≤ (3 * val n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [c]) 2
    linarith only [this, g, sq_nonneg (val n)]
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have := pow_le_pow_left₀ x0.le c 2
    rw [h.hr]; linarith only [this, sq_nonneg (val n)]

/-- **The phase for `x ≤ 2n`.** -/
theorem OIn.near (h : OIn n x r) (b : Bool) (c : ¬OFar n x) (g : 41 * val n ^ 2 ≤ r ^ 3) {T Z Q : Binary64 × Binary64} {t z q : ℝ} (ht : t = tOs n x r) (hz : z = t ^ 2)
    (hT : Pb T t (t * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 140) (t / 2 ^ 51 + 1 / 2 ^ 140) (t / 2 ^ 94 + 1 / 2 ^ 140))
    (hZ : Pb Z z (z * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (z / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (z / 2 ^ 90 + 1 / 2 ^ 135))
    (hQ : Pb Q q (45 / 100) (1 / 2 ^ 53) (1 / 2 ^ 91)) (q0 : -1 / 3 ≤ q) (q1 : q ≤ -1 / 5) (z1 : z ≤ 33335 / 100000) :
    Fin64 (oNx b n T Z Q (oR b n x)).1 ∧ Fin64 (oNx b n T Z Q (oR b n x)).2 ∧ 1 / 2 ^ 26 ≤ val (oNx b n T Z Q (oR b n x)).1 ∧ |val (oNx b n T Z Q (oR b n x)).2| ≤ 40 ∧
      |val (oNx b n T Z Q (oR b n x)).2| ≤ val (oNx b n T Z Q (oR b n x)).1 / 2 ^ 52 ∧
      |val (oNx b n T Z Q (oR b n x)).1 + val (oNx b n T Z Q (oR b n x)).2 - z * (r - 2 * val n * t * q)| ≤ z * r / 2 ^ 86 := by
  obtain ⟨g1, g2, g3, -⟩ := h.near_geo c g
  have t0 : 0 < t := ht ▸ h.t0
  have t1 : t ≤ 57736 / 100000 := ht ▸ h.t1.1
  rw [← ht, ← hz] at g1 g2
  have r22 := h.r22
  have r0 := h.r0
  have n2 := h.n2
  have n31 := h.n31
  have z0 : 0 < z := hz ▸ by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = t * val n := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ mul_nonneg t0.le (by linarith only [n2])
  have M1 : 2 * M ≤ r := by
    have := mul_pos r0 z0
    rw [hM]; linarith only [g1, this]
  have hR : Pb (oR b n x) r (r * (1 + 1 / 2 ^ 47)) (r * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r / 2 ^ 96) := by
    obtain ⟨s, hs⟩ := h.scale
    obtain rfl : s = 1 := by
      refine (hs.c.resolve_right fun k => absurd k.2 (not_lt.2 ?_)).1
      rw [h.far_iff, not_lt] at c
      exact c.trans (le_trans (by linarith only [n31]) (by norm_num : (2 : ℝ) ^ 32 ≤ 2 ^ 500))
    have := h.r_ok hs b
    rwa [mul_one] at this
  obtain ⟨fd, vd⟩ := h.dbl
  have k := (hT.mdd b hQ (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1]) (by norm_num) (by norm_num)).mono (H' := t / 2 + 1 / 2 ^ 130) (L' := t / 2 ^ 50 + 1 / 2 ^ 130)
    (e' := t / 2 ^ 90 + 1 / 2 ^ 130) (by norm_num; linarith only [t0]) (by norm_num; linarith only [t0, t1]) (by norm_num; linarith only [t0, t1])
  have k := k.mds b fd (B := 2 * val n) (by rw [vd, abs_neg, abs_of_pos (by linarith only [n2])]) (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1])
    (by norm_num; linarith only [n31])
  rw [vd] at k
  have k := k.mono (H' := r * (51 / 100)) (L' := r / 2 ^ 49) (e' := r / 2 ^ 89) (by
      rw [show (t / 2 + 1 / 2 ^ 130) * (2 * val n) = M + 1 / 2 ^ 129 * val n by rw [hM]; ring]
      norm_num at n31 ⊢; linarith only [M1, n31, r22]) (by
      rw [show (t / 2 + 1 / 2 ^ 130) * (2 * val n) = M + 1 / 2 ^ 129 * val n by rw [hM]; ring,
        show (t / 2 ^ 50 + 1 / 2 ^ 130) * (2 * val n) = M / 2 ^ 49 + 1 / 2 ^ 129 * val n by rw [hM]; ring]
      norm_num at n31 ⊢; linarith only [M0, M1, n31, r22]) (by
      rw [show (t / 2 + 1 / 2 ^ 130) * (2 * val n) = M + 1 / 2 ^ 129 * val n by rw [hM]; ring,
        show (t / 2 ^ 50 + 1 / 2 ^ 130) * (2 * val n) = M / 2 ^ 49 + 1 / 2 ^ 129 * val n by rw [hM]; ring,
        show (t / 2 ^ 90 + 1 / 2 ^ 130) * (2 * val n) = M / 2 ^ 89 + 1 / 2 ^ 129 * val n by rw [hM]; ring]
      norm_num at n31 ⊢; linarith only [M0, M1, n31, r22])
  have a := hR.addP k (S := r * (152 / 100)) (by norm_num at g3 ⊢; linarith only [g3]) (by norm_num at g3 ⊢; linarith only [g3]) (by norm_num at g3 ⊢; linarith only [g3])
    (by norm_num at g3 ⊢; linarith only [g3]) ((abs_add_le _ _).trans ((add_le_add hR.h k.h).trans (by norm_num; linarith only [r0]))) (by norm_num at g3 ⊢; linarith only [g3])
  have a := a.mono (H' := r * (153 / 100)) (L' := r / 2 ^ 48) (e' := r / 2 ^ 88) (by norm_num; linarith only [r22]) (by norm_num; linarith only [r22]) (by norm_num; linarith only [r22])
  obtain ⟨D, hD⟩ : ∃ D, D = r + t * q * -(2 * val n) := ⟨_, rfl⟩
  have eD : D = r - 2 * (M * q) := by rw [hD, hM]; ring
  have D0 : r ≤ D := by
    have := mul_nonneg M0 (show 0 ≤ -q by linarith only [q1])
    rw [eD]; linarith only [this]
  have D1 : D ≤ r * (134 / 100) := by
    have := mul_le_mul_of_nonneg_left q0 M0
    rw [eD]; linarith only [this, M1, r0]
  rw [← hD] at a
  have d := (a.nrm2 (S := r * (135 / 100)) (by norm_num at g3 ⊢; linarith only [g3]) (by norm_num at g3 ⊢; linarith only [g3]) (by
    rw [abs_of_pos (r0.trans_le D0)]; linarith only [D1, r0])).mono (H' := r * (136 / 100)) (L' := r / 2 ^ 52) (e' := r / 2 ^ 87)
    (by norm_num; linarith only [r22]) (by norm_num; linarith only [r22]) (by norm_num; linarith only [r22])
  obtain ⟨w, hw⟩ : ∃ w, w = z * r := ⟨_, rfl⟩
  rw [← hw] at g2
  have w1 : w ≤ r * (33335 / 100000) := by rw [hw, mul_comm]; exact mul_le_mul_of_nonneg_left z1 r0.le
  have Zh : (z * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) * (r * (136 / 100)) = w * (136 / 100 * (1 + 1 / 2 ^ 30)) + r * (136 / 100 / 2 ^ 135) := by rw [hw]; ring
  have Zl : (z / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) * (r * (136 / 100)) = w * (136 / 100 / 2 ^ 53 * (1 + 1 / 2 ^ 30)) + r * (136 / 100 / 2 ^ 135) := by rw [hw]; ring
  have Zr : (z * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) * (r / 2 ^ 52) = w * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 30)) + r * (1 / 2 ^ 187) := by rw [hw]; ring
  have p := (hZ.mdd b d (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1]) (by norm_num at g3 ⊢; linarith only [g3]) (by norm_num at g3 ⊢; linarith only [g3]))
  have p := p.mono (H' := w * (137 / 100)) (L' := w / 2 ^ 50) (e' := w / 2 ^ 86)
    (by rw [Zh]; norm_num at g3 ⊢; linarith only [g3, g2]) (by rw [Zh, Zl, Zr]; norm_num at g3 ⊢; linarith only [g3, g2]) (by
      rw [Zh, Zl, Zr, show (z / 2 ^ 90 + 1 / 2 ^ 135) * (r * (136 / 100) + r / 2 ^ 52) = w * (1 / 2 ^ 90 * (136 / 100 + 1 / 2 ^ 52)) + r * (1 / 2 ^ 135 * (136 / 100 + 1 / 2 ^ 52)) by rw [hw]; ring,
        show (z * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135 + (z / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) + (z / 2 ^ 90 + 1 / 2 ^ 135)) * (r / 2 ^ 87) =
          w * (1 / 2 ^ 87 * (1 + 1 / 2 ^ 30 + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 90)) + r * (3 / 2 ^ 222) by rw [hw]; ring,
        show (z / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) * (r / 2 ^ 52) = w * (1 / 2 ^ 105 * (1 + 1 / 2 ^ 30)) + r * (1 / 2 ^ 187) by rw [hw]; ring]
      norm_num at g3 ⊢; linarith only [g3, g2])
  have V0 : w ≤ z * D := by rw [hw]; exact mul_le_mul_of_nonneg_left D0 z0.le
  have V1 : z * D ≤ w * (134 / 100) := by rw [hw, mul_assoc]; exact mul_le_mul_of_nonneg_left D1 z0.le
  have pe := abs_le.1 p.e
  have pl := abs_le.1 p.l
  have ph := abs_le.1 p.h
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := nrm_last p.fh p.fl (p.l.trans ((show _ ≤ val (pmul b Z (nrmD (padd (oR b n x) (mdsD b (pmul b T Q) (word 0xc000000000000000 * n))))).1 by
    linarith only [pe.1, pl.2, V0, g2]).trans (le_abs_self _))) (p.h.trans (by norm_num at g3 ⊢; linarith only [w1, g3])) (by linarith only [pe.1, V0, g2])
  refine ⟨o1, o2, o4, o6.trans ?_, o5, ?_⟩
  · norm_num at g3 ⊢; linarith only [pe.2, V1, w1, g3]
  · rw [show z * (r - 2 * val n * t * q) = z * D by rw [hD]; ring, ← hw]
    change |val (nrmD _).1 + val (nrmD _).2 - _| ≤ _
    rw [o3]; exact p.e

end Mathri.Special.BesselN.F64
