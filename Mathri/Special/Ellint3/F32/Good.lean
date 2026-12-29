/-
What a value before the last rounding is worth (`Good`), and what it gives in binary32 (`Good.cond`, `Good.pure`): `G ≤ |φ·∂Π/∂φ|`
(`gR_deriv`). `mainF_good`, `tn_good`, `on_good`: every program has it.
-/
module

public import Mathri.Special.Ellint3.F32.RedIR
public import Mathri.Special.Ellint3.F32.OneOne
public import Mathri.Special.Ellint3.F32.Tiny
public import Mathri.Special.F32.RndCond
import Mathri.Special.Ellint3.F32.Big
import Mathri.Special.Real.EllPRed
import Mathri.Special.Real.EllPCond
import Mathri.Special.Ellint1.F32.Fn
import Mathri.F32.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats _root_.Real

variable {ν m X : ℝ} {y : Binary64}

/-- Where an ulp is enough. -/
def Near (ν X : ℝ) : Prop := ν ≤ 1 ∨ (|X| ≤ π / 2 ∧ cos X ^ 2 ≤ 2 ^ 9 * (1 - ν * sin X ^ 2))

structure Good (ν m X : ℝ) (y : Binary64) : Prop where
  fin : Fin64 y
  lim : Filter.Tendsto (cutP ν m X) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m X))
  err : |val y - incP ν m X| ≤ 148 / 10 ^ 10 * |incP ν m X| + 4 / 10 ^ 9 * gR ν m X
  near : Near ν X → |val y - incP ν m X| ≤ 148 / 10 ^ 10 * |incP ν m X|

theorem gR_nn (ν m X : ℝ) : 0 ≤ gR ν m X := div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- `G` is at most `|φ·∂Π/∂φ|`. -/
theorem gR_deriv {d : ℝ} (dp : 0 < d) (hd : ∀ θ ∈ Set.uIcc 0 X, d ≤ 1 - m * sin θ ^ 2)
    (hL : Filter.Tendsto (cutP ν m X) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m X))) (hw : 1 - ν * sin X ^ 2 ≠ 0) :
    gR ν m X ≤ |X * deriv (incP ν m) X| := by
  rw [(incP_deriv dp hd hL hw).deriv, abs_mul]
  unfold gR piI dl
  rw [abs_inv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (1 - m * sin X ^ 2)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right abs_sin_le_abs (inv_nonneg.2 (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))

theorem Good.cond (h : Good ν m X y) {D : ℝ} (hD : gR ν m X ≤ D) : F32.CondClose (rndF y) (incP ν m X) D 0 := by
  refine rnd_cond h.fin ((gR_nn ν m X).trans hD) (h.err.trans ?_)
  have := gR_nn ν m X
  have := abs_nonneg (incP ν m X)
  norm_num
  linarith only [hD, this, ‹0 ≤ gR ν m X›]

theorem Good.pure (h : Good ν m X y) (hn : Near ν X) : F32.CondClose (rndF y) (incP ν m X) 0 0 := by
  refine rnd_cond h.fin le_rfl ((h.near hn).trans ?_)
  have := abs_nonneg (incP ν m X)
  norm_num
  linarith only [this]

/-- From an error with a small absolute part. -/
theorem Good.mk' (hν : |ν| ≤ 2 ^ 128) (fy : Fin64 y) (hw : 1 - ν * sin X ^ 2 ≠ 0) (hm : 0 ≤ m) (hd : 0 < 1 - m * sin X ^ 2) (s0 : 1 / 2 ^ 79 ≤ |sin X|)
    (hL : Filter.Tendsto (cutP ν m X) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m X))) (hl : Near ν X → 1 / 2 ^ 130 ≤ |incP ν m X|)
    (e1 : ν ≤ 1 → |val y - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190)
    (e2 : 1 < ν → |val y - incP ν m X| ≤ 3 / 10 ^ 9 * (|incP ν m X| + gR ν m X) + 1 / 2 ^ 190)
    (e3 : 1 < ν → |X| ≤ π / 2 ∧ cos X ^ 2 ≤ 2 ^ 9 * (1 - ν * sin X ^ 2) → |val y - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190) :
    Good ν m X y := by
  have g := gR_low hν hm hd hw s0
  have P0 := abs_nonneg (incP ν m X)
  have k : |val y - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190 → Near ν X → |val y - incP ν m X| ≤ 148 / 10 ^ 10 * |incP ν m X| := fun a n => by
    have := hl n
    refine a.trans ?_
    norm_num at this ⊢; linarith only [this]
  refine ⟨fy, hL, ?_, fun n => ?_⟩
  · rcases le_or_gt ν 1 with t | t
    · refine (e1 t).trans ?_
      norm_num at g ⊢; linarith only [g, P0]
    · refine (e2 t).trans ?_
      norm_num at g ⊢; linarith only [g, P0]
  · rcases le_or_gt ν 1 with t | t
    · exact k (e1 t) n
    · exact k (e3 t (n.resolve_left (not_le.2 t))) n

/-- At an amplitude below `π/2`: `Π` is a limit, and no tiny one. -/
theorem small_lim (i : In0 m |X|) (hν : |ν| ≤ 2 ^ 128) (hw : 1 - ν * sin X ^ 2 ≠ 0) (s0 : 1 / 2 ^ 79 ≤ |sin X|) :
    Filter.Tendsto (cutP ν m X) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m X)) ∧ (Near ν X → 1 / 2 ^ 130 ≤ |incP ν m X|) ∧ 0 < 1 - m * sin X ^ 2 := by
  have es : sin |X| ^ 2 = sin X ^ 2 := by rcases abs_choice X with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  have as : |sin X| = sin |X| := by rw [← abs_of_pos i.S0]; exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 es).symm
  have V : incP ν m |X| = sin |X| * (incP ν m |X| / sin |X|) := by have := i.S0; field_simp
  obtain ⟨o, l⟩ := odd_at i hw V
  refine ⟨l, fun n => ?_, by have := i.d; rwa [es] at this⟩
  have hb : ν * sin |X| ^ 2 < 1 := by
    have c := pow_pos i.C0 2
    have := i.hC
    rcases n with n | ⟨-, n⟩
    · linarith only [mul_le_mul_of_nonneg_right n (sq_nonneg (sin |X|)), c, this]
    · rw [← es, ← cos_abs] at n; linarith only [n, c]
  have ap : |incP ν m X| = abs (incP ν m |X|) := by
    rw [o, abs_mul, as, ← abs_of_pos i.S0, ← abs_mul, abs_of_pos i.S0, ← V]
  rw [ap]
  exact ((base_low hν (by rw [← as]; exact s0) (sin_le_one _)).trans (incP_ge i.toAng hb (abs_nonneg ν) (neg_le_abs ν))).trans (le_abs_self _)

/-- Three amplitudes for which the error theorems have the same shape. -/
private theorem of_small (i : In0 m |X|) (hν : |ν| ≤ 2 ^ 128) (s0 : 1 / 2 ^ 79 ≤ |sin X|) (fy : Fin64 y) (hw : 1 - ν * sin X ^ 2 ≠ 0)
    (e : (ν ≤ 1 → |val y - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190) ∧
      (1 < ν → |val y - incP ν m X| ≤ 3 / 10 ^ 9 * (|incP ν m X| + gR ν m X) + 1 / 2 ^ 190) ∧
      (1 < ν → cos X ^ 2 ≤ 2 ^ 9 * (1 - ν * sin X ^ 2) → |val y - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190)) : Good ν m X y := by
  obtain ⟨l, b, d⟩ := small_lim i hν hw s0
  exact Good.mk' hν fy hw i.m0 d s0 l b e.1 e.2.1 fun t n => e.2.2 t n.2

/-- **The main program.** -/
theorem mainF_good (b : Bool) {k n x : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (hx : F32.Fin32 x) (k1 : |F32.val k| ≤ 1)
    (hne : ¬(F32.val n = 1 ∧ |F32.val k| = 1)) (hr : ax x < 0x3fc90fdb#32 ∨ (|F32.val k| < 1 ∧ F32.val n ≠ 1)) {s c : Binary64} (h : SC s c (F32.val x)) :
    ∃ y, mainF b x s c (sqK k) (extF n) = rndF y ∧ Fin64 y ∧
      (1 - F32.val n * sin (F32.val x) ^ 2 ≠ 0 → Good (F32.val n) (F32.val k ^ 2) (F32.val x) y) := by
  obtain ⟨hm, low⟩ := mm_of hk k1
  have hp := PI.of hk hn k1 hne
  unfold mainF
  by_cases c0 : ax x < 0x3fc90fdb#32
  · rw [ite_eq_left c0]
    have hX := (ax_pi hx).1 c0
    have hc := cos_low hX
    have hr : |F32.val x| ≤ π / 2 := by linarith only [hX]
    have hc' := hc.trans (le_abs_self _)
    obtain ⟨f, e⟩ := sm_err (b := b) h hm hp hr hc'
    refine ⟨_, rfl, f, fun hw => of_small ?_ hp.νh (le_trans (by norm_num) h.ls) f hw (e hw)⟩
    exact (rin_of h hm hp hr rfl rfl (.inr hc') fun _ => hc').an
  · rw [ite_eq_right c0]
    obtain ⟨k1', n1⟩ := hr.resolve_left c0
    have hX := (ax_pi hx).2 c0
    obtain ⟨fX, eX⟩ := ext_spec hx
    have b128 : |val (extF x)| ≤ 2 ^ 128 := by
      rw [eX]; have := (F32.abs_val_lt x hx).le; rwa [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
    have hX' := hX
    rw [← eX] at h hX
    obtain ⟨f, e⟩ := bg_err hk hn k1' n1 fX h hm b hX b128
    refine ⟨_, rfl, f, fun hw => ?_⟩
    rw [← eX] at hw ⊢
    obtain ⟨l, lo, e1, e2⟩ := e hw
    have m1 : F32.val k ^ 2 < 1 := by linarith only [low k1', show (0 : ℝ) < 1 / 2 ^ 24 by positivity]
    have d : 0 < 1 - F32.val k ^ 2 * sin (val (extF x)) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left (sin_sq_le_one (val (extF x))) hm.m0, m1]
    refine Good.mk' hp.νh f hw hm.m0 d (le_trans (by norm_num) h.ls) l (fun q => lo ?_) e1 e2 fun _ q => absurd q.1 (not_le.2 hX)
    exact q.resolve_right fun q => absurd q.1 (not_le.2 hX)

/-- **The tiny amplitudes.** -/
theorem tn_good {k n x : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (hx : F32.Fin32 x) (k1 : |F32.val k| ≤ 1)
    (h0 : 1 / 2 ^ 78 ≤ |F32.val x|) (h : |F32.val x| ≤ 1 / 2 ^ 26) (hν : 2 ^ 25 ≤ |F32.val n|) :
    Fin64 (tnD (extF n) (sqK k) (extF x)) ∧
      (1 - F32.val n * sin (F32.val x) ^ 2 ≠ 0 → Good (F32.val n) (F32.val k ^ 2) (F32.val x) (tnD (extF n) (sqK k) (extF x))) := by
  have hp := PI.of hk hn k1 fun t => by rw [t.1, abs_one] at hν; norm_num at hν
  obtain ⟨fX, eX⟩ := ext_spec hx
  rw [← eX] at h h0 ⊢
  obtain ⟨f, e⟩ := tn_err hp fX h0 h hν
  refine ⟨f, fun hw => ?_⟩
  obtain ⟨i, s⟩ := tiny_in0 hp.m0 hp.m1 h0 h
  exact of_small i hp.νh s f hw (e hw)

/-- **`ν = 1`, `|k| = 1`.** -/
theorem on_good {s c : Binary64} (h : SC s c X) (hr : |X| ≤ π / 2) (hc : 1 / 2 ^ 24 ≤ |cos X|) : Good 1 1 X (onD s c) := by
  obtain ⟨f, e⟩ := on_err h hr hc
  have hw : 1 - 1 * sin X ^ 2 ≠ 0 := by
    have := pow_pos (lt_of_lt_of_le (by positivity) hc : 0 < |cos X|) 2
    rw [sq_abs] at this
    have c := sin_sq_add_cos_sq X
    exact (show 0 < 1 - 1 * sin X ^ 2 by linarith only [this, c]).ne'
  have es : sin |X| ^ 2 = sin X ^ 2 := by rcases abs_choice X with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  have r0 := abs_nonneg X
  have i : In0 1 |X| := by
    refine ⟨⟨zero_le_one, le_rfl, r0, hr, ?_⟩, ?_, ?_⟩
    · rw [es]; refine lt_of_le_of_ne ?_ hw.symm; linarith only [sin_sq_le_one X]
    · refine lt_of_le_of_ne (sin_nonneg_of_nonneg_of_le_pi r0 (by linarith only [hr, pi_pos])) fun t => ?_
      rw [← t] at es; have := h.sin2; rw [← es] at this; norm_num at this
    · rw [cos_abs]
      refine lt_of_le_of_ne (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [(abs_le.1 hr).1]) (abs_le.1 hr).2) fun t => ?_
      rw [← t, abs_zero] at hc; norm_num at hc
  exact of_small i (by norm_num) (le_trans (by norm_num) h.ls) f hw ⟨fun _ => e, fun t => absurd t (lt_irrefl _), fun t => absurd t (lt_irrefl _)⟩

end Mathri.Special.Ellint3.F32
