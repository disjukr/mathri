/-
`farX` (`Mathri.Special.BesselN.F64.OscFn`): `x + nt(1 + 2zq)` as a pair, for every `x` up to the largest double (`OIn.far`).
-/
module

public import Mathri.Special.BesselN.F64.OscNear
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.Special.BesselN.F64.OscWide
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

private theorem two_mul_ok {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 1) : Fin64 (word 0x4000000000000000 * y) ∧ val (word 0x4000000000000000 * y) = 2 * val y := by
  obtain ⟨f2, v2⟩ := word_two'
  obtain ⟨f, e, -⟩ := op_mul f2 fy (by rw [v2, abs_mul, abs_two]; norm_num; linarith only [hy, (by norm_num : (2 : ℝ) ≤ 2 ^ 1000)])
  exact ⟨f, by rw [e, v2, roundAt_of_onGrid (onGrid_two_mul (onGrid_val fy))]⟩

/-- `1 + 2zq`. -/
private theorem c1_ok (b : Bool) {Z Q : Binary64 × Binary64} {z q : ℝ} (z0 : 0 < z) (z1 : z ≤ 7181 / 100000)
    (hZ : Pb Z z (z * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (z / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (z / 2 ^ 90 + 1 / 2 ^ 135))
    (hQ : Pb Q q (45 / 100) (1 / 2 ^ 53) (1 / 2 ^ 91)) (q0 : -1 / 3 ≤ q) (q1 : q ≤ -1 / 5) :
    Pb (oC₁ b Z Q) (1 + 2 * (z * q)) (102 / 100) (1 / 2 ^ 52) (1 / 2 ^ 90) ∧ 95 / 100 ≤ 1 + 2 * (z * q) ∧ 1 + 2 * (z * q) ≤ 1 := by
  have p := (hZ.mdd b hQ (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1]) (by norm_num) (by norm_num)).mono (H' := 4 / 100) (L' := 1 / 2 ^ 55) (e' := 1 / 2 ^ 93)
    (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1]) (by norm_num; linarith only [z1])
  obtain ⟨g1, v1⟩ := two_mul_ok p.fh (p.h.trans (by norm_num))
  obtain ⟨g2, v2⟩ := two_mul_ok p.fl (p.l.trans (by norm_num))
  obtain ⟨f1, w1⟩ := word_one'
  have ph := abs_le.1 p.h; have pl := abs_le.1 p.l; have pe := abs_le.1 p.e
  have t := two_err f1 g1 (S := 108 / 100) (by rw [w1]; norm_num) (by rw [v1, abs_mul, abs_two]; have := p.h; norm_num; linarith only [this, (by norm_num : (1 : ℝ) ≤ 2 ^ 900)])
    (by rw [w1, v1, abs_le]; constructor <;> linarith only [ph.1, ph.2])
  have tl := abs_le.1 t.l
  have te := t.e
  rw [w1, v1] at te
  have te := sub_eq_zero.1 (abs_nonpos_iff.1 te)
  have m : |val (t2s (word 0x3ff0000000000000) (word 0x4000000000000000 * (pmul b Z Q).1)).2 + val (word 0x4000000000000000 * (pmul b Z Q).2)| ≤ 1 / 2 ^ 52 := by
    rw [v2, abs_le]; norm_num at tl pl ⊢; constructor <;> linarith only [tl.1, tl.2, pl.1, pl.2]
  obtain ⟨g3, -, e3⟩ := op_add t.fl g2 (m.trans (by norm_num))
  have e3 := e3.trans (add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) le_rfl)
  have x1 : -1 / 3 * (7181 / 100000) ≤ z * q := by
    have := mul_le_mul_of_nonneg_left q0 z0.le; linarith only [this, z1]
  have x2 : z * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos z0.le (by linarith only [q1])
  have k : Pb ((t2s (word 0x3ff0000000000000) (word 0x4000000000000000 * (pmul b Z Q).1)).1,
      (t2s (word 0x3ff0000000000000) (word 0x4000000000000000 * (pmul b Z Q).1)).2 + word 0x4000000000000000 * (pmul b Z Q).2) (1 + 2 * (z * q)) (109 / 100) (1 / 2 ^ 51) (1 / 2 ^ 91) := by
    refine ⟨t.fh, g3, t.h.trans (by norm_num), ?_, ?_⟩
    · have a := abs_le.1 e3; have c := abs_le.1 m
      rw [abs_le]; norm_num at a c ⊢; constructor <;> linarith only [a.1, a.2, c.1, c.2]
    · have a := abs_le.1 e3
      rw [v2] at a
      rw [abs_le]; norm_num at a pe ⊢; constructor <;> linarith only [a.1, a.2, pe.1, pe.2, te]
  refine ⟨(k.nrm2 (S := 101 / 100) (by norm_num) (by norm_num) (by rw [abs_of_pos (by linarith only [x1])]; norm_num; linarith only [x2])).mono (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · linarith only [x1]
  · linarith only [x2]

/-- The geometry for `x > 2n`: `nt = x - r`. -/
theorem OIn.far_geo (h : OIn n x r) (c : OFar n x) :
    val n * tOs n x r = val x - r ∧ 866 / 1000 * val x ≤ r ∧ val n * tOs n x r * (1866 / 1000 * val x) ≤ 2 ^ 62 := by
  have r0 := h.r0
  have n0 : 0 < val n := by linarith only [h.n2]
  have x0 := h.x0
  have e : tOs n x r = val n / (val x + r) := by rw [tOs, ite_eq_left c]
  rw [h.far_iff] at c
  have q : r ^ 2 = (val x - val n) * (val x + val n) := h.prod.symm
  have a : 866 / 1000 * val x ≤ r := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) r0.le (by
    have := pow_le_pow_left₀ (by positivity) c.le 2
    rw [h.hr]; linarith only [this, sq_nonneg (val x)])
  have k : val n * tOs n x r = val x - r := by
    rw [e]; field_simp; linarith only [q]
  refine ⟨k, a, ?_⟩
  have rx := h.rx
  have : (val x - r) * (1866 / 1000 * val x) ≤ (val x - r) * (val x + r) := mul_le_mul_of_nonneg_left (by linarith only [a]) (by linarith only [rx])
  have s := pow_le_pow_left₀ n0.le h.n31 2
  rw [k]; norm_num at s ⊢; linarith only [this, s, h.hr]

/-- **The phase for `x > 2n`.** -/
theorem OIn.far (h : OIn n x r) (b : Bool) (c : OFar n x) {T Z Q : Binary64 × Binary64} {t z q : ℝ} (ht : t = tOs n x r) (hz : z = t ^ 2)
    (hT : Pb T t (t * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 140) (t / 2 ^ 51 + 1 / 2 ^ 140) (t / 2 ^ 94 + 1 / 2 ^ 140))
    (hZ : Pb Z z (z * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (z / 2 ^ 53 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 135) (z / 2 ^ 90 + 1 / 2 ^ 135))
    (hQ : Pb Q q (45 / 100) (1 / 2 ^ 53) (1 / 2 ^ 91)) (q0 : -1 / 3 ≤ q) (q1 : q ≤ -1 / 5) :
    Fin64 (oFx b n x T Z Q).1 ∧ Fin64 (oFx b n x T Z Q).2 ∧ 1 / 2 ^ 26 ≤ val (oFx b n x T Z Q).1 ∧ |val (oFx b n x T Z Q).2| ≤ 40 ∧
      |val (oFx b n x T Z Q).2| ≤ val (oFx b n x T Z Q).1 / 2 ^ 52 ∧
      ∃ K : ℝ, |val (oFx b n x T Z Q).1 + val (oFx b n x T Z Q).2 - (val x + val n * t * (1 + 2 * (z * q)))| ≤ K / 2 ^ 53 + val n * t / 2 ^ 85 + 1 / 2 ^ 80 ∧ K ≤ 40 ∧ K ≤ val x / 2 ^ 50 := by
  obtain ⟨g1, g2, g3⟩ := h.far_geo c
  have t0 : 0 < t := ht ▸ h.t0
  have t1 : t ≤ 26796 / 100000 := ht ▸ h.t1.2 c
  rw [← ht] at g1 g3
  have n2 := h.n2
  have n31 := h.n31
  have r22 := h.r22
  have rx := h.rx
  have x0 := h.x0
  have z0 : 0 < z := hz ▸ by positivity
  have z1 : z ≤ 7181 / 100000 := by rw [hz]; exact (pow_le_pow_left₀ t0.le t1 2).trans (by norm_num)
  obtain ⟨C1, c0, c1⟩ := c1_ok b z0 z1 hZ hQ q0 q1
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + 2 * (z * q) := ⟨_, rfl⟩
  rw [← hC] at C1 c0 c1 ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = val n * t := ⟨_, rfl⟩
  rw [← hM] at g1 g3 ⊢
  have M0 : 0 < M := hM ▸ mul_pos (by linarith only [n2]) t0
  have M1 : M ≤ 2 ^ 30 := by
    have := mul_le_mul n31 t1 t0.le (by positivity); rw [← hM] at this; norm_num at this ⊢; linarith only [this]
  have M2 : M ≤ 134 / 1000 * val x := by linarith only [g1, g2]
  have k := (hT.mdd b C1 (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1]) (by norm_num) (by norm_num)).mono (H' := t * (103 / 100) + 1 / 2 ^ 130) (L' := t / 2 ^ 50 + 1 / 2 ^ 130)
    (e' := t / 2 ^ 88 + 1 / 2 ^ 130) (by norm_num; linarith only [t0]) (by norm_num; linarith only [t0, t1]) (by norm_num; linarith only [t0, t1])
  have k := k.mds b h.fn (B := val n) (by rw [abs_of_pos (by linarith only [n2])]) (by norm_num; linarith only [t1]) (by norm_num; linarith only [t1])
    (by norm_num; linarith only [n31])
  have E1 : (t * (103 / 100) + 1 / 2 ^ 130) * val n = M * (103 / 100) + 1 / 2 ^ 130 * val n := by rw [hM]; ring
  have E2 : (t / 2 ^ 50 + 1 / 2 ^ 130) * val n = M / 2 ^ 50 + 1 / 2 ^ 130 * val n := by rw [hM]; ring
  have E3 : (t / 2 ^ 88 + 1 / 2 ^ 130) * val n = M / 2 ^ 88 + 1 / 2 ^ 130 * val n := by rw [hM]; ring
  have k := k.mono (H' := M * (104 / 100) + 1 / 2 ^ 90) (L' := M / 2 ^ 49 + 1 / 2 ^ 90) (e' := M / 2 ^ 87 + 1 / 2 ^ 90)
    (by rw [E1]; norm_num at n31 ⊢; linarith only [M0, n31]) (by rw [E1, E2]; norm_num at n31 ⊢; linarith only [M0, n31]) (by rw [E1, E2, E3]; norm_num at n31 ⊢; linarith only [M0, n31])
  have V0 : t * C * val n = M * C := by rw [hM]; ring
  rw [V0] at k
  have V1 : M * (95 / 100) ≤ M * C := mul_le_mul_of_nonneg_left c0 M0.le
  have V2 : M * C ≤ M := by have := mul_le_mul_of_nonneg_left c1 M0.le; linarith only [this]
  have a := (k.nrm2 (S := M * (101 / 100) + 1 / 2 ^ 89) (by norm_num at M1 ⊢; linarith only [M1]) (by norm_num at M1 ⊢; linarith only [M1]) (by
    rw [abs_of_nonneg (by linarith only [V1, M0])]; norm_num; linarith only [V2, M0])).mono (H' := M * (102 / 100) + 1 / 2 ^ 88) (L' := M / 2 ^ 52 + 1 / 2 ^ 88) (e' := M / 2 ^ 86 + 1 / 2 ^ 89)
    (by norm_num; linarith only [M0]) (by norm_num; linarith only [M0]) (by norm_num; linarith only [M0])
  change Pb (oC₂ b n T Z Q) _ _ _ _ at a
  have ah := abs_le.1 a.h; have al := abs_le.1 a.l; have ae := abs_le.1 a.e
  have x22 : 22 ≤ val x := by linarith only [r22, rx]
  rcases le_or_gt (val x) (11 / 10 * 2 ^ 58) with d | d
  · have s1 : |val x + val (oC₂ b n T Z Q).1| ≤ val x + (M * (102 / 100) + 1 / 2 ^ 88) := (abs_add_le _ _).trans (add_le_add (abs_of_pos x0).le a.h)
    have w := two_err h.fx a.fh (by rw [abs_of_pos x0]; norm_num at d ⊢; linarith only [d]) (a.h.trans (by norm_num at M1 ⊢; linarith only [M1])) s1
    have M3 : val x + M * (102 / 100) ≤ 36 * 2 ^ 53 := by
      rcases le_or_gt (val x) (2 ^ 57) with y | y
      · norm_num at y ⊢; linarith only [y, M2]
      · norm_num at d ⊢; linarith only [d, M1]
    have wl := abs_le.1 w.l
    have we := sub_eq_zero.1 (abs_nonpos_iff.1 w.e)
    have m := (abs_add_le (val (t2s x (oC₂ b n T Z Q).1).2) (val (oC₂ b n T Z Q).2)).trans (add_le_add w.l a.l)
    obtain ⟨g3, -, e3⟩ := op_add w.fl a.fl (m.trans (by norm_num at M3 M1 ⊢; linarith only [M3, M1]))
    have e3 := e3.trans (add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) le_rfl)
    have y3 := abs_le.1 e3; have y4 := abs_le.1 m
    have B1 : |val (t2s x (oC₂ b n T Z Q).1).2 + val (oC₂ b n T Z Q).2| ≤ val x / 2 ^ 51 := m.trans (by norm_num; linarith only [M2, x22])
    have y5 := abs_le.1 B1
    have B2 : |val ((t2s x (oC₂ b n T Z Q).1).2 + (oC₂ b n T Z Q).2)| ≤ val x / 2 ^ 50 := by
      rw [abs_le]; norm_num at y3 y5 ⊢; constructor <;> linarith only [y3.1, y3.2, y5.1, y5.2, M2, x22]
    have B3 : val x / 2 ≤ val (t2s x (oC₂ b n T Z Q).1).1 := by norm_num at wl ah ⊢; linarith only [we, wl.2, ah.1, M2, x22]
    have y6 := abs_le.1 B2
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := nrm_last (p := ((t2s x (oC₂ b n T Z Q).1).1, (t2s x (oC₂ b n T Z Q).1).2 + (oC₂ b n T Z Q).2)) w.fh g3
      (B2.trans (le_trans (by linarith only [B3, x0]) (le_abs_self _))) (w.h.trans (by norm_num at d M1 ⊢; linarith only [d, M1])) (by linarith only [B3, y6.1, x22])
    have o7 : |val (oFx b n x T Z Q).1 + val (oFx b n x T Z Q).2 - (val x + M * C)| ≤
        1 / 2 ^ 53 * ((val x + (M * (102 / 100) + 1 / 2 ^ 88)) / 2 ^ 53 + 1 / 2 ^ 1000 + (M / 2 ^ 52 + 1 / 2 ^ 88)) + 1 / 2 ^ 1000 + (M / 2 ^ 86 + 1 / 2 ^ 89) := by
      change |val (nrmD _).1 + val (nrmD _).2 - _| ≤ _
      rw [o3, abs_le]; constructor <;> linarith only [y3.1, y3.2, ae.1, ae.2, we]
    refine ⟨o1, o2, o4, o6.trans ?_, o5, (val x + M * (102 / 100)) / 2 ^ 53, o7.trans ?_, ?_, ?_⟩
    · have := abs_le.1 w.h
      norm_num at this y6 M3 d ⊢; linarith only [this.2, y6.2, M3, d]
    · norm_num; linarith only [M0]
    · norm_num at M3 ⊢; linarith only [M3]
    · norm_num; linarith only [M2, x0]
  · have M4 : M ≤ val x * (4435 / 10000) / 2 ^ 54 := by
      refine le_of_mul_le_mul_right (g3.trans ?_) (show 0 < 1866 / 1000 * val x by positivity)
      have := mul_le_mul d.le d.le (by positivity) x0.le
      norm_num at this ⊢; linarith only [this]
    have M5 : M ≤ 8 := by
      refine le_of_mul_le_mul_right (g3.trans ?_) (show 0 < 1866 / 1000 * val x by positivity)
      norm_num at d ⊢; linarith only [d]
    have X0 : 1 / 2 ^ 900 ≤ |val x| := by rw [abs_of_pos x0]; exact le_trans (by norm_num) x22
    obtain ⟨w1, w2, w3, w4⟩ := t2s_far h.fx a.fh X0 (by rw [abs_of_pos x0]; exact a.h.trans (by norm_num at M4 d ⊢; linarith only [M4, d]))
    have w5 : |val (t2s x (oC₂ b n T Z Q).1).2| ≤ M * (102 / 100) + 1 / 2 ^ 88 := by rw [w4]; exact a.h
    have m := (abs_add_le (val (t2s x (oC₂ b n T Z Q).1).2) (val (oC₂ b n T Z Q).2)).trans (add_le_add w5 a.l)
    obtain ⟨g3, -, e3⟩ := op_add w3 a.fl (m.trans (by norm_num; linarith only [M5, (by norm_num : (100 : ℝ) ≤ 2 ^ 1000)]))
    have e3 := e3.trans (add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) le_rfl)
    have y3 := abs_le.1 e3; have y4 := abs_le.1 m
    have B1 : |val ((t2s x (oC₂ b n T Z Q).1).2 + (oC₂ b n T Z Q).2)| ≤ M * (103 / 100) + 1 / 2 ^ 86 := by
      rw [abs_le]; norm_num at y3 y4 ⊢; constructor <;> linarith only [y3.1, y3.2, y4.1, y4.2, M0]
    have B2 : |val ((t2s x (oC₂ b n T Z Q).1).2 + (oC₂ b n T Z Q).2)| ≤ val x / 2 ^ 55 := B1.trans (by norm_num at M4 d ⊢; linarith only [M4, d])
    obtain ⟨o1, o2, o3, o4⟩ := fastD_far w1 g3 (by rwa [w2]) (by rwa [w2, abs_of_pos x0])
    rw [w2] at o2
    change val (oFx b n x T Z Q).1 = _ at o2
    change val (oFx b n x T Z Q).2 = _ at o4
    refine ⟨o1, o3, by rw [o2]; exact le_trans (by norm_num) x22, by rw [o4]; exact B1.trans (by norm_num; linarith only [M5]), by rw [o2, o4]; exact B2.trans (by norm_num; linarith only [x0]),
      M * (103 / 100), ?_, by linarith only [M5], ?_⟩
    · rw [o2, o4, abs_le]; rw [w4] at y3; norm_num at y3 ae ⊢; constructor <;> linarith only [y3.1, y3.2, ae.1, ae.2, M0]
    · norm_num at M4 ⊢; linarith only [M4, x0]

end Mathri.Special.BesselN.F64
