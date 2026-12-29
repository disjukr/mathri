/-
`T/sin φ` of `ellint_3f` for `ν > 1` (`tauB_lg`): the logarithm, on both sides of the pole. Its error is relative but for a term
`cos φ/(|w|Δ)`, `w = 1 - ν sin²φ`, which is a part of the condition in `φ`. `tauB_fin`: next to the pole it is finite, `w = 0` included.
-/
module

public import Mathri.Special.Ellint3.F32.TauAt
import Mathri.F64.Abs
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

theorem mx_val {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) : Fin64 (mx x y) ∧ val (mx x y) = max (val x) (val y) := by
  unfold mx; split_ifs with h <;> rw [lt_iff hx hy] at h
  · exact ⟨hy, (max_eq_right h.le).symm⟩
  · exact ⟨hx, (max_eq_left (not_lt.1 h)).symm⟩

theorem gam_ap : Ap 0 52 (d64 0x3cb0000000000000) (1 / 2 ^ 52) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3cb0000000000000) (q := 1 / 2 ^ 52) (by decide +kernel)
  exact Ap.exact f (by rw [show val (d64 0x3cb0000000000000) = val (ExecFloat.Binary.ofNatBits 0x3cb0000000000000) from rfl, e]; push_cast; ring)
    (by positivity) (.inr le_rfl) (by norm_num)

theorem half_ap : Ap 0 1 (d64 0x3fe0000000000000) (1 / 2) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact Ap.exact f (by rw [show val (d64 0x3fe0000000000000) = val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) from rfl, e]; push_cast; ring)
    (by positivity) (.inr (by norm_num)) (by norm_num)

variable {ν m σ C Δ : ℝ} {c D s2 n1 oN p : Binary64}

/-- The computed `w`, and what the clamp makes of it. -/
theorem w_spec (h : TIn ν m σ C Δ c D s2 n1 oN p) (hν : 1 < ν) :
    ∃ R γ, R = max |val (c * c - n1 * s2)| γ ∧ Ap 0 293 (mx (ExecFloat.Binary.abs (c * c - n1 * s2)) (d64 0x3cb0000000000000 * (c * c))) R ∧
      |val (c * c - n1 * s2) - (1 - ν * σ)| ≤ 2060 / 2 ^ 52 * (C ^ 2 + (ν - 1) * σ) ∧
      99 / 100 / 2 ^ 52 * C ^ 2 ≤ γ ∧ γ ≤ 101 / 100 / 2 ^ 52 * C ^ 2 := by
  have cc := h.hc.mul h.hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← sq] at cc
  have ns := h.h1.mul h.hs.rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g := gam_ap.mul cc le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e0 : 0 < (ν - 1) * σ := mul_pos (by linarith only [hν]) h.s0
  have ns := ns.ap e0.le
  have C1 : C ^ 2 ≤ 1 := by rw [h.hC]; linarith only [h.s0]
  have Cl : 1 / 2 ^ 64 ≤ C := h.hc.lo.resolve_left h.C0.ne'
  have al : 1 / 2 ^ 128 ≤ C ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) Cl 2)
  have ec := cc.err
  have en := ns.err
  have eh := ns.hi
  set a := C ^ 2
  set e := (ν - 1) * σ
  have bx : |val (c * c) - val (n1 * s2)| ≤ 2 * (a + e) := by
    refine (abs_sub _ _).trans ?_
    have := cc.abs_le (by norm_num); have := ns.abs_le (by norm_num)
    linarith only [cc.abs_le (by norm_num), ns.abs_le (by norm_num)]
  have f := sub_fin cc.fin ns.fin (bx.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    refine le_trans (by norm_num at eh ⊢; linarith only [C1, eh] : 2 * (a + e) ≤ 2 ^ 300) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have v := sub_val f
  have r := rn_err (val (c * c) - val (n1 * s2))
  rw [← v] at r
  have bx' : |val (c * c) - val (n1 * s2)| ≤ 101 / 100 * (a + e) := by
    have t : |val (c * c) - val (n1 * s2)| ≤ |val (c * c) - a| + |a - e| + |val (n1 * s2) - e| := by
      rw [show val (c * c) - val (n1 * s2) = (val (c * c) - a) + (a - e) - (val (n1 * s2) - e) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have t2 : |a - e| ≤ a + e := by rw [abs_le]; constructor <;> linarith only [al, e0, show (0 : ℝ) < 1 / 2 ^ 120 by positivity]
    norm_num at ec en al ⊢; linarith only [t, t2, ec, en, e0, al]
  have hw : |val (c * c - n1 * s2) - (1 - ν * σ)| ≤ 2060 / 2 ^ 52 * (a + e) := by
    have t : |val (c * c - n1 * s2) - (1 - ν * σ)| ≤ |val (c * c - n1 * s2) - (val (c * c) - val (n1 * s2))| + (|val (c * c) - a| + |val (n1 * s2) - e|) := by
      have hh : 1 - ν * σ = a - e := by simp only [a, e]; rw [h.hC]; ring
      rw [hh, show val (c * c - n1 * s2) - (a - e) = (val (c * c - n1 * s2) - (val (c * c) - val (n1 * s2))) + ((val (c * c) - a) - (val (n1 * s2) - e)) by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    have k : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 * a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left al (by positivity))
    norm_num at r ec en bx' k t al ⊢; linarith only [t, r, ec, en, bx', k, e0, al]
  obtain ⟨fm, vm⟩ := mx_val (abs_fin f) g.fin
  rw [val_abs f] at vm
  have eg := abs_le.1 g.err
  have gl : 99 / 100 / 2 ^ 52 * a ≤ val (d64 0x3cb0000000000000 * (c * c)) := by norm_num at eg al ⊢; linarith only [eg.1, al]
  have gu : val (d64 0x3cb0000000000000 * (c * c)) ≤ 101 / 100 / 2 ^ 52 * a := by norm_num at eg al ⊢; linarith only [eg.2, al]
  refine ⟨_, _, rfl, ?_, hw, gl, gu⟩
  rw [← vm]
  have lo : 1 / 2 ^ 293 ≤ val (mx (ExecFloat.Binary.abs (c * c - n1 * s2)) (d64 0x3cb0000000000000 * (c * c))) := by
    rw [vm]; refine le_trans ?_ (gl.trans (le_max_right _ _))
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left al (by positivity))
  refine Ap.exact fm rfl (le_trans (by positivity) lo) (.inr lo) ?_
  rw [vm]
  refine max_le ?_ (gu.trans (by norm_num; linarith only [C1]))
  have := abs_sub_abs_le_abs_sub (val (c * c - n1 * s2)) (val (c * c) - val (n1 * s2))
  norm_num at this r bx eh ⊢; linarith only [this, r, bx, C1, eh]

/-- The quantities of the logarithm. -/
theorem lg_real (h : TIn ν m σ C Δ c D s2 n1 oN p) (hν : 1 < ν) :
    0 < bR ν m σ ∧ bR ν m σ ^ 2 = (ν - 1) * σ * (1 - m / ν) ∧ 0 < 1 - m / ν * σ ∧ 1 - m / ν * σ ≤ 1 ∧
      1 - m / ν ≤ 1 - m / ν * σ ∧ Δ ^ 2 ≤ 1 - m / ν * σ ∧ σ ≤ 1 ∧ 0 < (ν - 1) * σ := by
  have ν0 : 0 < ν := by linarith only [hν]
  have s1 : σ ≤ 1 := by linarith only [h.hC, sq_nonneg C]
  have q0 : 0 ≤ m / ν := div_nonneg h.m0 ν0.le
  have n3 := h.hN3
  have p0 : 0 < 1 - m / ν := lt_of_lt_of_le (by positivity) n3
  have e0 : 0 < (ν - 1) * σ := mul_pos (by linarith only [hν]) h.s0
  have a1 := mul_le_mul_of_nonneg_left s1 q0
  have a2 := mul_nonneg q0 h.s0.le
  have a3 := mul_le_mul_of_nonneg_right (div_le_self h.m0 hν.le) h.s0.le
  have P0 : 0 < (ν - 1) * (1 - m / ν) := mul_pos (by linarith only [hν]) p0
  refine ⟨Real.sqrt_pos.2 (mul_pos (abs_pos.2 P0.ne') h.s0), ?_, by linarith only [a1, p0], by linarith only [a2], by linarith only [a1], by rw [h.hΔ]; linarith only [a3], s1, e0⟩
  unfold bR
  rw [Real.sq_sqrt (mul_nonneg (abs_nonneg _) h.s0.le), abs_of_pos P0]; ring

/-- The argument of the logarithm stays in range. -/
private theorem U_bnd {a e w R γ P B E δ : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (e0 : 0 < e) (hw : w = a - e) (hR0 : 0 < R) (hR : abs (R - |w|) ≤ δ) (hδ : δ ≤ 1 / 100 * (a + e))
    (hγ : 99 / 100 / 2 ^ 52 * a ≤ γ) (γR : γ ≤ R) (P0 : 0 < P) (P1 : P ≤ 1) (B0 : 1 / 2 ^ 105 ≤ B) (B1 : B ≤ 2 ^ 66) (E0 : 1 / 2 ^ 74 ≤ E)
    (hB : B ^ 2 ≤ e * P) (hE : E ^ 2 ≤ a * P) (heB : e ≤ 2 ^ 30 * B ^ 2) :
    1 / 2 ^ 190 ≤ 2 * min E B * (max E B + min E B) / (R * P) ∧ 2 * min E B * (max E B + min E B) / (R * P) ≤ 2 ^ 57 := by
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) B0
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  have RP := mul_pos hR0 P0
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have wh : |w| ≤ a + e := by rw [hw, abs_le]; constructor <;> linarith only [a0, e0]
  have pr : min E B * max E B = E * B := min_mul_max E B
  have m0 : 0 < min E B := lt_min Ep Bp
  have mm : min E B ≤ max E B := min_le_max
  constructor
  · rw [le_div_iff₀ RP]
    have k1 : R * P ≤ 2 * (a + e) := by
      have := mul_le_mul_of_nonneg_left P1 hR0.le
      linarith only [this, r2, hδ, wh, a0, e0]
    have k2 : 2 * (E * B) ≤ 2 * min E B * (max E B + min E B) := by nlinarith only [pr, sq_nonneg (min E B)]
    have k3 : (a + e) * (1 / 2 ^ 190) ≤ E * B := by
      have t : a + e ≤ 1 + 2 ^ 30 * B ^ 2 := by linarith only [a1, heB]
      have t2 : (1 + 2 ^ 30 * B ^ 2) * (1 / 2 ^ 190) ≤ 1 / 2 ^ 74 * B := by
        have u := mul_le_mul_of_nonneg_left B1 (by positivity : 0 ≤ 1 / 2 ^ 160 * B)
        have v : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 76 * (1 / 2 ^ 105) := by norm_num
        have v := v.trans (mul_le_mul_of_nonneg_left B0 (by positivity))
        norm_num at u v ⊢; nlinarith only [u, v, Bp]
      exact (mul_le_mul_of_nonneg_right t (by positivity)).trans (t2.trans (mul_le_mul_of_nonneg_right E0 Bp.le))
    have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 190)
    linarith only [this, k2, k3]
  · rw [div_le_iff₀ RP]
    have h1 : max E B ^ 2 ≤ (a + e) * P := by
      rcases max_cases E B with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q]
      · linarith only [hE, mul_pos e0 P0]
      · linarith only [hB, mul_pos a0 P0]
    have h2 : 2 * min E B * (max E B + min E B) ≤ 4 * max E B ^ 2 := by nlinarith only [mm, m0]
    have h3 : a + e ≤ 2 ^ 55 * R := by
      rcases le_or_gt e (4 * a) with c | c
      · have := hγ.trans γR
        norm_num at this ⊢; linarith only [this, c, a0]
      · have : e - a ≤ |w| := by rw [hw, abs_sub_comm]; exact le_abs_self _
        norm_num; linarith only [this, r1, hδ, c, hR0]
    have := mul_le_mul_of_nonneg_right h3 P0.le
    rw [show (2 : ℝ) ^ 57 = 4 * 2 ^ 55 by norm_num]; linarith only [this, h1, h2]

/-- Near the pole `b` is as large as `D`. -/
private theorem B_near {a e w P1 B Δ C : ℝ} (hC : a = C ^ 2) (C0 : 0 < C) (Δ0 : 0 < Δ) (e0 : 0 < e) (hw : w = a - e) (aΔ : a ≤ Δ ^ 2) (h1 : Δ ^ 2 ≤ 1)
    (hP : P1 * (1 - w) = Δ ^ 2 - w) (hB : B ^ 2 = e * P1) (B0 : 0 < B) (h : |w| < (a + e) / 16) :
    87 / 100 * (Δ * C) ≤ B ∧ a + e ≤ 214 / 100 * a := by
  obtain ⟨h2, h3⟩ := abs_lt.1 h
  have a0 : 0 < a := by rw [hC]; positivity
  have e1 : 88 / 100 * a ≤ e := by linarith only [hw, h3, a0]
  have e2 : e ≤ 114 / 100 * a := by linarith only [hw, h2, a0]
  refine ⟨?_, by linarith only [e2, a0]⟩
  have w1 : w ≤ 134 / 1000 * Δ ^ 2 := by linarith only [h3, e2, aΔ, a0]
  have w2 : -(134 / 1000) ≤ w := by linarith only [h2, e2, aΔ, h1, a0]
  have q0 : 0 < 1 - w := by linarith only [w1, h1]
  have p1 : 866 / 1000 * Δ ^ 2 ≤ P1 := by
    refine le_of_mul_le_mul_right ?_ q0
    rw [hP]
    rcases le_total 0 w with c | c
    · nlinarith only [w1, mul_nonneg c (sq_nonneg Δ)]
    · nlinarith only [w2, c, h1, mul_nonneg (neg_nonneg.2 c) (sub_nonneg.2 h1)]
  refine (sq_le_sq₀ (by positivity) B0.le).1 ?_
  rw [hB, mul_pow, mul_pow, ← hC]
  have := mul_le_mul e1 p1 (by positivity) e0.le
  nlinarith only [this, mul_nonneg (sq_nonneg Δ) a0.le]

private theorem is_pos {x : Binary64} {X : ℝ} {n : ℕ} (h : Rp 1 n x X) (h0 : 0 < X) : d64 0 < x := by
  obtain ⟨f, e⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [lt_iff f h.fin, show val (d64 0) = val (ExecFloat.Binary.ofNatBits 0) from rfl, e]
  have := (abs_le.1 h.err).1
  rw [abs_of_pos h0] at this
  push_cast; norm_num at this ⊢; linarith only [this, h0]

/-- What `tauB` computes for `ν > 1`: with a clamped `|w|`, whatever `w` is. -/
theorem tauB_R (h : TIn ν m σ C Δ c D s2 n1 oN p) (hν : 1 < ν) :
    ∃ R γ, R = max |val (c * c - n1 * s2)| γ ∧ 0 < γ ∧ |val (c * c - n1 * s2) - (1 - ν * σ)| ≤ 2060 / 2 ^ 52 * (C ^ 2 + (ν - 1) * σ) ∧
      99 / 100 / 2 ^ 52 * C ^ 2 ≤ γ ∧ γ ≤ 101 / 100 / 2 ^ 52 * C ^ 2 ∧
      Ap 20060 420 (tauB c D s2 n1 oN p) (Real.log (1 + 2 * min (Δ * C) (bR ν m σ) * (max (Δ * C) (bR ν m σ) + min (Δ * C) (bR ν m σ)) /
        (R * (1 - m / ν * σ))) / (2 * bR ν m σ)) := by
  obtain ⟨R, γ, hR, aR, hw, γ1, γ2⟩ := w_spec h hν
  obtain ⟨B0, hB, P0, P1, P2, P3, s1, e0⟩ := lg_real h hν
  obtain ⟨E1, Bh, Bl⟩ := h.bnd
  have Bl := Bl hν.ne'
  have a0 : 0 < C ^ 2 := by have := h.C0; positivity
  have γ0 : 0 < γ := lt_of_lt_of_le (by positivity) γ1
  have R0 : 0 < R := by rw [hR]; exact lt_max_of_lt_right γ0
  refine ⟨R, γ, hR, γ0, hw, γ1, γ2, ?_⟩
  have hb := (b_ap h hν.ne')
  have hE := (E_ap h)
  have hb' := hb.mono (by norm_num : (1040 : ℝ) ≤ 5124) (le_refl 210)
  have hE' := hE.mono (le_refl (5124 : ℝ)) (by norm_num : 128 ≤ 210)
  obtain ⟨lo, -⟩ := mn_ap (by norm_num) (by norm_num) hE' hb'
  obtain ⟨hi, -⟩ := mx_ap (by norm_num) hE' hb'
  have n1' := two_ap.mul lo le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have num := n1'.mul (hi.add lo (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have den := aR.mul h.hp le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q := num.div den (mul_pos R0 P0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hab := clamp_near hw (γ := γ) (γ2.trans (by norm_num; linarith only [a0, e0]))
  rw [← hR] at hab
  obtain ⟨u1, u2⟩ := U_bnd (w := 1 - ν * σ) (B := bR ν m σ) (E := Δ * C) a0 (by rw [h.hC]; linarith only [h.s0]) e0 (by rw [h.hC]; ring) R0 hab
    (by norm_num; linarith only [a0, e0]) γ1 (by rw [hR]; exact le_max_right _ _) P0 P1 Bl Bh h.low
    (by rw [hB]; exact mul_le_mul_of_nonneg_left P2 e0.le) (by rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_left P3 a0.le)
    (by rw [hB]; have := mul_le_mul_of_nonneg_left h.hN3 e0.le; norm_num at this ⊢; linarith only [this])
  have l := lg_ap' (q.range u1 (u2.trans (by norm_num))) (lt_of_lt_of_le (by positivity) u1) (by norm_num) (by norm_num) le_rfl (u2.trans (by norm_num))
  have f := (half_ap.mul l le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).div hb B0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold tauB
  simp only [ite_eq_left (is_pos h.h1 (by linarith only [hν]))]
  unfold argL
  refine (f.mono (by norm_num) (by norm_num) : Ap 20060 420 _ _) |> fun g => ?_
  rw [show ∀ x : ℝ, Real.log x / (2 * bR ν m σ) = 1 / 2 * Real.log x / bR ν m σ from fun x => by field_simp]
  exact g

/-- **`T/sin φ` for `ν > 1`.** -/
theorem tauB_lg (h : TIn ν m σ C Δ c D s2 n1 oN p) (hν : 1 < ν) (w0 : 1 - ν * σ ≠ 0) :
    |val (tauB c D s2 n1 oN p) - tL (bR ν m σ) (Δ * C)| ≤ 57000 / 2 ^ 52 * (tL (bR ν m σ) (Δ * C) + C / (|1 - ν * σ| * Δ)) := by
  obtain ⟨R, γ, hR, γ0, hw, γ1, γ2, T⟩ := tauB_R h hν
  obtain ⟨B0, hB, P0, P1, P2, P3, s1, e0⟩ := lg_real h hν
  have C0 := h.C0
  have Δ0 := h.Δ0
  have a0 : 0 < C ^ 2 := by positivity
  have E0 : 0 < Δ * C := by positivity
  have W0 := abs_pos.2 w0
  have hab := clamp_near hw (γ := γ) (γ2.trans (by norm_num; linarith only [a0, e0]))
  have γδ : γ ≤ 2060 / 2 ^ 52 * (C ^ 2 + (ν - 1) * σ) := γ2.trans (by norm_num; linarith only [a0, e0])
  have ew : 1 - ν * σ = C ^ 2 - (ν - 1) * σ := by rw [h.hC]; ring
  have R0 : 0 < R := by rw [hR]; exact lt_max_of_lt_right γ0
  have D2 : |(Δ * C) ^ 2 - bR ν m σ ^ 2| = |1 - ν * σ| * (1 - m / ν * σ) := by
    rw [hB, show (Δ * C) ^ 2 - (ν - 1) * σ * (1 - m / ν) = (1 - ν * σ) * (1 - m / ν * σ) by
      rw [← sq_diff (by linarith only [hν] : ν ≠ 0) h.hC h.hΔ]; ring, abs_mul, abs_of_pos P0]
  unfold tL
  rw [D2, min_comm (bR ν m σ), max_comm (bR ν m σ)]
  have G0 : 0 < 2 * min (Δ * C) (bR ν m σ) * (max (Δ * C) (bR ν m σ) + min (Δ * C) (bR ν m σ)) / (1 - m / ν * σ) := by
    have := lt_min E0 B0
    have := lt_max_of_lt_left (c := bR ν m σ) E0
    positivity
  set G := 2 * min (Δ * C) (bR ν m σ) * (max (Δ * C) (bR ν m σ) + min (Δ * C) (bR ν m σ)) / (1 - m / ν * σ) with hG
  have eG : ∀ x : ℝ, 2 * min (Δ * C) (bR ν m σ) * (max (Δ * C) (bR ν m σ) + min (Δ * C) (bR ν m σ)) / (x * (1 - m / ν * σ)) = G / x := fun x => by
    rw [hG, div_div, mul_comm x]
  rw [eG] at T ⊢
  set B := bR ν m σ
  set w := 1 - ν * σ
  have L0 : 0 < Real.log (1 + G / |w|) := Real.log_pos (by have := div_pos G0 W0; linarith only [this])
  have τ0 : 0 < Real.log (1 + G / |w|) / (2 * B) := by positivity
  have k0 : 0 < C / (|w| * Δ) := by positivity
  have te := T.err
  have key : |Real.log (1 + G / R) / (2 * B) - Real.log (1 + G / |w|) / (2 * B)| ≤
      33700 / 2 ^ 52 * (Real.log (1 + G / |w|) / (2 * B)) + 55800 / 2 ^ 52 * (C / (|w| * Δ)) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * B)]
    rcases le_or_gt ((C ^ 2 + (ν - 1) * σ) / 16) |w| with c | c
    · have d : abs (R - |w|) ≤ 32960 / 2 ^ 52 * |w| := by rw [hR]; refine hab.trans ?_; norm_num; linarith only [c]
      have Rl : 999 / 1000 * |w| ≤ R := by have := (abs_le.1 d).1; norm_num at this; linarith only [this, W0]
      have g : abs (G / R - G / |w|) ≤ 33000 / 2 ^ 52 * (G / |w|) := by
        rw [show G / R - G / |w| = (|w| - R) / R * (G / |w|) by field_simp, abs_mul, abs_of_pos (div_pos G0 W0), abs_div, abs_of_pos R0, abs_sub_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ R0]; refine d.trans ?_; norm_num; linarith only [Rl, W0]
      have := log_near (div_pos G0 W0) (by positivity) (by norm_num) g
      rw [div_le_iff₀ (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
      refine this.trans ?_
      have : 0 ≤ 55800 / 2 ^ 52 * (C / (|w| * Δ)) * (2 * B) := by positivity
      norm_num at this ⊢; linarith only [this, L0]
    · have ν0 : ν ≠ 0 := by linarith only [hν]
      obtain ⟨b1, b2⟩ := B_near (a := C ^ 2) (e := (ν - 1) * σ) (w := w) (P1 := 1 - m / ν) (B := B) rfl C0 Δ0 e0 ew
        (by rw [h.hC, h.hΔ]; linarith only [mul_le_mul_of_nonneg_right h.m1 h.s0.le]) (by rw [h.hΔ]; linarith only [mul_nonneg h.m0 h.s0.le])
        (by simp only [w]; rw [h.hΔ]; field_simp; ring) hB B0 c
      have l := log_clamp G0.le w0 hw γ0 γδ (fun q => by
        have : (ν - 1) * σ ≤ 2 * C ^ 2 := by linarith only [b2, a0]
        norm_num at γ1 ⊢; linarith only [γ1, this, a0])
      rw [← hR] at l
      rw [div_le_iff₀ (by positivity)]
      refine l.trans ?_
      have t : 22 * (2060 / 2 ^ 52 * (C ^ 2 + (ν - 1) * σ) / |w|) ≤ 55800 / 2 ^ 52 * (C / (|w| * Δ)) * (2 * B) := by
        rw [show 22 * (2060 / 2 ^ 52 * (C ^ 2 + (ν - 1) * σ) / |w|) = 45320 / 2 ^ 52 * (C ^ 2 + (ν - 1) * σ) / |w| by ring,
          show 55800 / 2 ^ 52 * (C / (|w| * Δ)) * (2 * B) = 111600 / 2 ^ 52 * (C / Δ * B) / |w| by field_simp; norm_num]
        refine div_le_div_of_nonneg_right ?_ W0.le
        have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ C / Δ)
        rw [show C / Δ * (87 / 100 * (Δ * C)) = 87 / 100 * C ^ 2 by field_simp] at this
        norm_num; linarith only [this, b2, a0]
      have : 0 ≤ 33700 / 2 ^ 52 * (Real.log (1 + G / |w|) / (2 * B)) * (2 * B) := by positivity
      linarith only [t, this]
  have b := abs_sub_le (val (tauB c D s2 n1 oN p)) (Real.log (1 + G / R) / (2 * B)) (Real.log (1 + G / |w|) / (2 * B))
  have kk := (abs_le.1 key).2
  norm_num at te b key kk ⊢
  linarith only [te, b, key, kk, τ0, k0]

end Mathri.Special.Ellint3.F32
