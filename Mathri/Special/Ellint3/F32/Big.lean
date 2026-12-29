/-
The value before the last rounding for `|φ| > π/2` (`bg_err`).
-/
module

public import Mathri.Special.Ellint3.F32.Main
public import Mathri.Special.CompEllint3.F32.Fn
import Mathri.Special.Ellint3.F32.Size
import Mathri.Special.CompEllint3.F32.Proof
import Mathri.Special.Real.EllPRed
import Mathri.F32.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

variable {ν m : ℝ}

/-- **`|X| > π/2`**, `|k| < 1`, `ν ≠ 1`. -/
theorem bg_err {k n : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (k1 : |F32.val k| < 1) (n1 : F32.val n ≠ 1) {X s c m1 : Binary64} (fX : Fin64 X)
    (h : SC s c (val X)) (hm : MM (extF k * extF k) m1 (F32.val k ^ 2)) (b : Bool) (hX : π / 2 < |val X|) (hX2 : |val X| ≤ 2 ^ 128) :
    Fin64 (bgD b X s c (extF k * extF k) m1 (extF n)) ∧ (1 - F32.val n * sin (val X) ^ 2 ≠ 0 →
      Filter.Tendsto (cutP (F32.val n) (F32.val k ^ 2) (val X)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP (F32.val n) (F32.val k ^ 2) (val X))) ∧
      (F32.val n ≤ 1 → 1 / 2 ^ 130 ≤ |incP (F32.val n) (F32.val k ^ 2) (val X)|) ∧
      (F32.val n ≤ 1 → |val (bgD b X s c (extF k * extF k) m1 (extF n)) - incP (F32.val n) (F32.val k ^ 2) (val X)| ≤
        145 / 10 ^ 10 * |incP (F32.val n) (F32.val k ^ 2) (val X)| + 1 / 2 ^ 190) ∧
      (1 < F32.val n → |val (bgD b X s c (extF k * extF k) m1 (extF n)) - incP (F32.val n) (F32.val k ^ 2) (val X)| ≤
        3 / 10 ^ 9 * (|incP (F32.val n) (F32.val k ^ 2) (val X)| + gR (F32.val n) (F32.val k ^ 2) (val X)) + 1 / 2 ^ 190)) := by
  have hp := PI.of hk hn k1.le fun t => n1 t.1
  have low := (mm_of hk k1.le).2 k1
  obtain ⟨fK, eK⟩ := CompEllint3.F32.mainD_spec hk hn k1 n1
  generalize F32.val k ^ 2 = m at *
  generalize F32.val n = ν at *
  have m1' : m < 1 := by linarith only [low, show (0 : ℝ) < 1 / 2 ^ 24 by positivity]
  have m0 := hm.m0
  have bK : |incP ν m (π / 2)| ≤ 2 ^ 60 := by
    refine comp_le m0 low ?_
    rcases lt_or_gt_of_ne n1 with t | t
    · exact .inl ⟨t, hp.νa t⟩
    · exact .inr ⟨t, (hp.far (by nlinarith only [t, m1'])).2.1⟩
  have red : ∀ r : ℝ, |r| ≤ π / 2 → sin r ^ 2 = sin (val X) ^ 2 → cos r ^ 2 = cos (val X) ^ 2 → RIn ν m |r| (if c < d64 0 then -c else c) (c * c + m1 * (s * s)) (s * s) (extF k * extF k) m1 (extF n) :=
    fun r a1 a2 a3 => rin_of h hm hp a1 a2 a3 (.inl low) fun t => absurd t n1
  obtain ⟨j, r, hr, hr2, neg, pos⟩ := red_real (val X)
  obtain ⟨j0, z4, z5⟩ := bg_trig hr hr2 neg pos (fun h0 => by have := h.lc; rw [h0, abs_zero] at this; norm_num at this) hX
  have R := red r hr2 z4 z5
  obtain ⟨f, bA⟩ := redV_fin R b
  have go : ∀ {V e : ℝ}, |sin (val X)| * |val (redA b s c (extF k * extF k) m1 (extF n)) - V| ≤ e → _ := fun {V e} t =>
    bgV_spec hr hr2 neg pos fX h hX hX2 fK eK bK f bA t
  refine ⟨(go (V := 0) le_rfl).1, fun hw => ?_⟩
  obtain ⟨V, e, o1, o2, k', ap, a1, a2, -⟩ := red_all R b (by rw [z4]; exact hw)
  have as : |sin (val X)| = |sin r| := ((sq_eq_sq_iff_abs_eq_abs _ _).1 z4).symm
  have g := (go (V := V) (e := e) (by rw [as]; exact k')).2
  have eG : gR ν m r = gR ν m (val X) := by unfold gR dl; rw [z4, as]
  rw [← o1] at g
  -- the reduction
  have top : Filter.Tendsto (cutP ν m (π / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m (π / 2))) := by
    rcases lt_or_gt_of_ne n1 with t | t
    · exact (incP_int (ang_top m0 m1') (by rw [sin_pi_div_two]; linarith only [t])).2.2
    · exact (comp_gt m0 m1' t).2
  have W := incP_shift m1' top o2 j
  have lm := cutP_shift m1' top o2 j
  rw [← W, ← hr] at lm
  rw [← hr] at W
  rw [← W] at g
  have P0 := abs_nonneg (incP ν m r)
  have J1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs j0
  have Q1 : |incP ν m (π / 2)| ≤ |(j : ℝ)| * |incP ν m (π / 2)| := le_mul_of_one_le_left (abs_nonneg _) J1
  have low2 : 2 * (|(j : ℝ)| * |incP ν m (π / 2)|) - |incP ν m r| ≤ |incP ν m (val X)| := by
    have := abs_sub_abs_le_abs_sub (2 * j * incP ν m (π / 2)) (-incP ν m r)
    rw [abs_neg, sub_neg_eq_add, ← W, abs_mul, abs_mul, abs_two] at this
    linarith only [this]
  generalize |(j : ℝ)| * |incP ν m (π / 2)| = Q at *
  refine ⟨lm, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have t' := lt_of_le_of_ne t n1
    have hb : ν * sin |r| ^ 2 < 1 := by
      rcases le_total 0 ν with u | u
      · linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one |r|) u, t']
      · linarith only [mul_nonneg (neg_nonneg.2 u) (sq_nonneg (sin |r|))]
    have c := comp_ge m0 m1' t' R.an.toAng
    rw [← abs_of_nonneg (incP_nn R.an.toAng hb), ap] at c
    have c := c.trans (le_abs_self _)
    have l := incP_ge R.an.toAng hb (abs_nonneg ν) (neg_le_abs ν)
    have s : sin |r| = |sin r| := by
      rw [← abs_of_pos R.an.S0]
      refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
      rcases abs_choice r with t | t <;> rw [t]; rw [sin_neg, neg_sq]
    have b := base_low (s := sin |r|) hp.νh (by rw [s, ← as]; exact le_trans (by norm_num) h.ls) (sin_le_one _)
    have l := (b.trans l).trans (le_abs_self _)
    rw [ap] at l
    linarith only [l, c, Q1, low2]
  · have t' := lt_of_le_of_ne t n1
    have e1 := a1 t
    have hb : ν * sin |r| ^ 2 < 1 := by
      rcases le_total 0 ν with u | u
      · linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one |r|) u, t']
      · linarith only [mul_nonneg (neg_nonneg.2 u) (sq_nonneg (sin |r|))]
    have c := comp_ge m0 m1' t' R.an.toAng
    rw [← abs_of_nonneg (incP_nn R.an.toAng hb), ap] at c
    have c := c.trans (le_abs_self _)
    refine g.trans ?_
    norm_num
    linarith only [e1, c, Q1, low2, P0]
  · have e1 := a2 t
    rw [eG] at e1
    have hw' : 1 - ν * sin |r| ^ 2 ≠ 0 := by
      have : sin |r| ^ 2 = sin (val X) ^ 2 := by rw [← z4]; rcases abs_choice r with t | t <;> rw [t]; rw [sin_neg, neg_sq]
      rw [this]; exact hw
    obtain ⟨x0, -, x2, G0⟩ := facts R.an hp t hw'
    rw [ap, gR_abs, eG] at x2
    rw [gR_abs, eG] at G0
    have hN : m / ν < 1 := (div_lt_one (by linarith only [t])).2 (m1'.trans t)
    have x3 := (incX_mono (div_nonneg m0 (by linarith only [t])) hN (ang_top m0 m1') R.an.p0 hr2).2
    have c := (comp_gt m0 m1' t).1
    have c : incX (m / ν) m (π / 2) = |incP ν m (π / 2)| := by
      rw [c, abs_neg, abs_of_nonneg (x0.trans x3)]
    rw [c] at x3
    refine g.trans ?_
    norm_num
    linarith only [e1, x0, x2, x3, G0, Q1, low2, abs_nonneg (incP ν m (val X))]

end Mathri.Special.Ellint3.F32
