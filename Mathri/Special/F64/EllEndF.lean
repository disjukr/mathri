/-
`f = (α - β)/2` and `W` of the last step (`endF_near`, `endW_near`), for `Mathri.Special.F64.EllEnd`.
-/
module

public import Mathri.Special.F64.EllEndE
public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.Real.EllGaussSz
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {s α β U V d f e C K : ℝ}

theorem endF_near (t : GTiny s α β U V d f e) {pα pβ : Pair} (α0 : 1 / 2 ^ 28 ≤ α) (α1 : α ≤ 1) (hK : K ≤ 2 ^ 35)
    (hα : Pr K 28 pα α) (hβ : Pr K 28 pβ β) :
    Fin64 (endF pα pβ) ∧ |val (endF pα pβ) - f| ≤ 12 / 100 / 2 ^ 53 * α := by
  obtain ⟨fh, vh⟩ := dq_half_ok
  have αp : 0 < α := lt_of_lt_of_le (by positivity) α0
  have βp := hβ.pos
  have βα : β ≤ α := by linarith only [t.hf, t.f0]
  have h50 : K ≤ 2 ^ 50 := hK.trans (by norm_num)
  have h1 := abs_le.1 (hα.head h50)
  have h2 := abs_le.1 (hβ.head h50)
  have l1 := abs_le.1 hα.ln
  have l2 := abs_le.1 hβ.ln
  have g1 := abs_le.1 hα.err
  have g2 := abs_le.1 hβ.err
  have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have tα := tiny_700 (α0.trans' (by norm_num))
  have fd := t.f1
  have hK2 : K / 2 ^ 100 ≤ 1 / 2 ^ 65 := by rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]
  have kα : K / 2 ^ 100 * α ≤ 1 / 2 ^ 65 * α := mul_le_mul_of_nonneg_right hK2 αp.le
  have kβ : K / 2 ^ 100 * β ≤ 1 / 2 ^ 65 * α := mul_le_mul hK2 βα βp.le (by positivity)
  have b1 : |val pα.1 - val pβ.1| ≤ 731 / 10000 * α := by
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, βα, fd, t.hf, αp]
  obtain ⟨f1, -, e1⟩ := op_sub hα.fh hβ.fh (by linarith only [b1, α1, big])
  have b2 : |val pα.2 - val pβ.2| ≤ 1 / 2 ^ 47 * α := by
    rw [abs_le]; constructor <;> linarith only [l1.1, l1.2, l2.1, l2.2, βα, αp]
  obtain ⟨f2, -, e2⟩ := op_sub hα.fl hβ.fl (by linarith only [b2, α1, big])
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have b1' := abs_le.1 b1
  have b2' := abs_le.1 b2
  have b3 : |val (pα.1 - pβ.1) + val (pα.2 - pβ.2)| ≤ 732 / 10000 * α := by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, b1'.1, b1'.2, b2'.1, b2'.2, b1, b2, tα, αp]
  obtain ⟨f3, -, e3⟩ := op_add f1 f2 (by linarith only [b3, α1, big])
  have a3 := abs_le.1 e3
  have n3 : |val (pα.1 - pβ.1 + (pα.2 - pβ.2)) - (α - β)| ≤ 148 / 1000 / 2 ^ 53 * α := by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1, b2, b3, g1.1, g1.2, g2.1, g2.2, kα, kβ, tα, αp]
  obtain ⟨f4, e4⟩ := mulN (X := 1 / 2) (ex := 0) (A := 1 / 2) (B := 73 / 1000 * α) fh f3 (by rw [vh]; norm_num) n3 (by norm_num)
    (by rw [abs_of_nonneg (by linarith only [βα])]; linarith only [fd, t.hf]) (by linarith only [α1, αp, big])
  refine ⟨f4, ?_⟩
  rw [show 1 / 2 * (α - β) = f by rw [t.hf]; ring] at e4
  change |val (d64 0x3fe0000000000000 * _) - f| ≤ _
  linarith only [e4, tα, αp]

/-- `w = f·s + e`. -/
theorem endW_near (b : Bool) (t : GTiny s α β U V d f e) {ps : Pair} {hf he : Binary64} (α0 : 1 / 2 ^ 28 ≤ α) (α1 : α ≤ 1) (hK : K ≤ 2 ^ 40)
    (hs : Prn K 62 ps s) (s1 : s ≤ 1 + 1 / 2 ^ 40) (ff : Fin64 hf) (hF : |val hf - f| ≤ 12 / 100 / 2 ^ 53 * α)
    (fe : Fin64 he) (hE : |val he - e| ≤ 54 / 100 / 2 ^ 53 * (α * s ^ 2)) :
    Fin64 (endW b hf ps he) ∧ |val (endW b hf ps he) - (f * s + e)| ≤ 86 / 100 / 2 ^ 53 * (α * s) ∧
      0 ≤ f * s + e ∧ f * s + e ≤ 732 / 10000 * (α * s) := by
  have αp : 0 < α := lt_of_lt_of_le (by positivity) α0
  have s0 := hs.pos
  have k0 : 0 < α * s := mul_pos αp s0
  have ss : α * s ^ 2 ≤ (1 + 1 / 2 ^ 40) * (α * s) := by
    have := mul_le_mul_of_nonneg_left s1 k0.le; linarith only [this]
  have e1 := t.e1
  have k1 : α * s ≤ 2 := by
    have := mul_le_mul α1 s1 s0.le (by norm_num); linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)]
  have fs := mul_le_mul_of_nonneg_right t.f1 s0.le
  obtain ⟨f1, r⟩ := fmN b ff hs.fh fe hF (hs.headT hK) hE (A := 365 / 10000 * α) (by rw [abs_of_nonneg t.f0]; exact t.f1) (le_of_eq (abs_of_pos s0)) (M := 3661 / 100000 * (α * s))
    (by linarith only [k0]) (by rw [abs_of_nonneg t.e0]; linarith only [e1, ss, k0]) (by linarith only [k1, (by norm_num : (64 : ℝ) ≤ 2 ^ 100)])
  have t3 := tiny_700 (x := α * s) (le_trans (by norm_num) (mul_le_mul α0 hs.lo (by positivity) αp.le))
  refine ⟨f1, by change |val (pFm b hf ps.1 he) - _| ≤ _; linarith only [r, ss, t3, k0], ?_, ?_⟩
  · have := mul_nonneg t.f0 s0.le; linarith only [this, t.e0]
  · have := mul_le_mul_of_nonneg_right t.f1 s0.le; linarith only [this, e1, ss, k0]

end Mathri.Special.F64
