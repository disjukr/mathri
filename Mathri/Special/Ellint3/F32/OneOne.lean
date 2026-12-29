/-
`ν = 1` and `|k| = 1`: `Π(1, φ) = (sin φ/cos²φ + artanh(sin φ))/2` for `|φ| < π/2` (`one_real`), and its program (`onD`, `on_err`).
-/
module

public import Mathri.Special.Ellint3.F32.Main
import Mathri.Special.Ellint3.F32.TauLg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats _root_.Real

/-- `s·(1/c² + log(1 + 2|s|(1 + |s|)/c²)/(2|s|))/2`. -/
def onD (s c : Binary64) : Binary64 :=
  let a := if s < d64 0 then -s else s
  let q := one / (c * c)
  s * (d64 0x3fe0000000000000 * (q + d64 0x3fe0000000000000 * lg (d64 0x4000000000000000 * a * (one + a) * q) / a))

theorem one_real {φ : ℝ} (h : In0 1 φ) :
    incP 1 1 φ = sin φ * (1 / 2 * (1 / cos φ ^ 2 + 1 / 2 * log (1 + 2 * sin φ * (1 + sin φ) * (1 / cos φ ^ 2)) / sin φ)) := by
  have s1 : sin φ < 1 := by have := pow_pos h.C0 2; nlinarith only [h.hC, h.S0, this]
  have hb : 1 * sin φ ^ 2 < 1 := by have := pow_pos h.C0 2; linarith only [this, h.hC]
  obtain ⟨e, i, -⟩ := incP_int h.toAng hb
  have k := integral_eq (φ := φ) h i
  have C0 := h.C0
  have S0 := h.S0
  rw [e, k]
  have u : 1 + 2 * sin φ * (1 + sin φ) * (1 / cos φ ^ 2) = (1 + sin φ) / (1 - sin φ) := by
    have : 1 - sin φ ≠ 0 := by linarith only [s1]
    rw [h.hC, show 1 - sin φ ^ 2 = (1 - sin φ) * (1 + sin φ) by ring]
    have : 1 + sin φ ≠ 0 := by linarith only [S0]
    field_simp; ring
  rw [u, log_div (by linarith only [S0]) (by linarith only [s1])]
  field_simp
where
  integral_eq {φ : ℝ} (h : In0 1 φ) (i : IntervalIntegrable (piI 1 1) MeasureTheory.volume 0 φ) :
      ∫ θ in (0 : ℝ)..φ, piI 1 1 θ = 1 / 2 * (sin φ / cos φ ^ 2 + 1 / 2 * (log (1 + sin φ) - log (1 - sin φ))) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := φ)
      (f := fun θ => 1 / 2 * (sin θ / cos θ ^ 2 + 1 / 2 * (log (1 + sin θ) - log (1 - sin θ)))) (f' := piI 1 1) (fun θ ht => by
        rw [Set.uIcc_of_le h.p0] at ht
        have c : 0 < cos θ := h.C0.trans_le (cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith only [h.p1, pi_pos]) ht.2)
        have cs := sin_sq_add_cos_sq θ
        have c2 := pow_pos c 2
        have a : 0 < 1 + sin θ := by nlinarith only [cs, c2, neg_one_le_sin θ]
        have b : 0 < 1 - sin θ := by nlinarith only [cs, c2, sin_le_one θ]
        have d1 := (hasDerivAt_sin θ).div ((hasDerivAt_cos θ).pow 2) c2.ne'
        have d2 := ((hasDerivAt_sin θ).const_add 1).log a.ne'
        have d3 := ((hasDerivAt_sin θ).const_sub 1).log b.ne'
        refine ((d1.add ((d2.sub d3).const_mul (1 / 2))).const_mul (1 / 2)).congr_deriv ?_
        unfold piI
        rw [one_mul, show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith only [cs], Real.sqrt_sq c.le]
        have q : cos θ / (1 + sin θ) - -cos θ / (1 - sin θ) = 2 / cos θ := by
          rw [neg_div, sub_neg_eq_add, div_add_div _ _ a.ne' b.ne', div_eq_div_iff (by positivity) c.ne']
          linear_combination (2 : ℝ) * cs
        rw [q]
        have s2 : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith only [cs]
        simp only [Pi.pow_apply]
        push_cast
        field_simp
        ring_nf
        rw [s2]; ring) i
    rw [this]; simp

/-- **`ν = 1`, `|k| = 1`.** -/
theorem on_err {s c : Binary64} {X : ℝ} (h : SC s c X) (hr : |X| ≤ π / 2) (hc : 1 / 2 ^ 24 ≤ |cos X|) :
    Fin64 (onD s c) ∧ |val (onD s c) - incP 1 1 X| ≤ 145 / 10 ^ 10 * |incP 1 1 X| + 1 / 2 ^ 190 := by
  have r0 := abs_nonneg X
  have es : sin |X| ^ 2 = sin X ^ 2 := by rcases abs_choice X with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  have as : sin |X| = |sin X| := by
    rw [← abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi r0 (by linarith only [hr, pi_pos]))]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 es
  have ec : cos |X| = |cos X| := by
    rw [cos_abs, abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [(abs_le.1 hr).1]) (abs_le.1 hr).2)]
  have C0 : 0 < |cos X| := lt_of_lt_of_le (by positivity) hc
  have S0 : 0 < |sin X| := lt_of_lt_of_le (by positivity) h.ls
  have cs := sin_sq_add_cos_sq X
  have i0 : In0 1 |X| := ⟨⟨zero_le_one, le_rfl, r0, hr, by rw [es, one_mul]; have := pow_pos C0 2; rw [sq_abs] at this; linarith only [this, cs]⟩, by rw [as]; exact S0, by rw [ec]; exact C0⟩
  have hw : 1 - 1 * sin X ^ 2 ≠ 0 := by have := i0.d; rw [es] at this; exact this.ne'
  obtain ⟨o, -⟩ := odd_at i0 hw (one_real i0)
  rw [as, ec] at o
  -- the parts
  obtain ⟨p, n⟩ := abs_ap h.fs h.es h.ls (abs_sin_le_one X)
  obtain ⟨f0, e0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have e0' : val (d64 0) = 0 := by exact_mod_cast e0
  have a : Ap 1024 64 (if s < d64 0 then -s else s) |sin X| := by
    rcases lt_or_gt_of_ne (abs_pos.1 S0) with t | t
    · rw [ite_eq_left ((lt_iff h.fs f0).2 (by rw [e0']; exact (n t).2)), abs_of_neg t]; exact (n t).1
    · rw [ite_eq_right (fun u => absurd ((lt_iff h.fs f0).1 u) (by rw [e0']; exact (p t).2.not_gt)), abs_of_pos t]; exact (p t).1
  have o1 : Ap 0 0 F32.one 1 := Ap.exact one_v.1 one_v.2 zero_le_one (.inr (by norm_num)) (by norm_num)
  have cc := sq_ap h.fc h.ec h.lc (abs_cos_le_one X)
  rw [← sq_abs] at cc
  have cl : 1 / 2 ^ 50 ≤ |cos X| ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hc 2)
  have cu : |cos X| ^ 2 ≤ 1 := pow_le_one₀ C0.le (abs_cos_le_one X)
  have cc := cc.range (l := 50) cl (cu.trans (by norm_num))
  have q := (o1.div cc (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num : (0 : ℝ) + 2050 + 2 ≤ 2060) (by norm_num : 0 + 50 ≤ 50)
  have a1 := ((o1.mono (by norm_num : (0 : ℝ) ≤ 1024) (by norm_num : 0 ≤ 64)).add a (by norm_num) (by norm_num)).range (l := 1)
    (by linarith only [S0]) (by linarith only [abs_sin_le_one X])
  have u := ((two_ap.mul a le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul q
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have L0 : 0 < 2 * |sin X| * (1 + |sin X|) * (1 / |cos X| ^ 2) := by positivity
  have l := lg_ap u L0 (by norm_num) (by norm_num) (by norm_num)
  have w := ((half_ap.mul l le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)).div a S0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono
    (by norm_num : _ ≤ (6000 : ℝ)) (by norm_num : _ ≤ 190)
  have t := half_ap.mul ((q.mono (by norm_num : (2060 : ℝ) ≤ 6000) (by norm_num : 50 ≤ 190)).add w (by norm_num) (by norm_num)) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P0 := t.nn
  have hi := t.hi
  have err := t.err
  have b := t.abs_le (by norm_num)
  have g := smV_spec h.fs h.es (abs_sin_le_one X) t.fin (b.trans (by
    refine (mul_le_mul_of_nonneg_left hi zero_le_two).trans ?_
    rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by norm_num))) (mul_le_mul_of_nonneg_left err S0.le)
  rw [← o] at g
  refine ⟨g.1, g.2.2.trans ?_⟩
  have ao := congrArg abs o
  rw [abs_mul, abs_of_nonneg P0] at ao
  have c200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 190 := by norm_num
  have m1 := mul_nonneg S0.le P0
  rw [mul_left_comm |sin X|]
  generalize |sin X| * (1 / 2 * (1 / |cos X| ^ 2 + 1 / 2 * log (1 + 2 * |sin X| * (1 + |sin X|) * (1 / |cos X| ^ 2)) / |sin X|)) = W at *
  have := abs_nonneg (incP 1 1 X)
  norm_num at c200 ⊢
  linarith only [c200, this, ao]

end Mathri.Special.Ellint3.F32
