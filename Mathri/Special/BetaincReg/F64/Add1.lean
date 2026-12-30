/-
The sum of a double and a pair (`Da.add1`), with one addition less than the sum of two pairs.
-/
module

public import Mathri.Special.BetaincReg.F64.DW
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The sum of a double and a pair. -/
def pAd1 (c : Binary64) (p : Pair) : Pair := let s := t2s c p.1; pF2 s.1 (s.2 + p.2)

variable {c : Binary64} {p : Pair} {X E : ℝ}

/-- **The sum of a double and a pair**, neither large. Its tail is small against the terms. -/
theorem Da.add1 (fc : Fin64 c) (hp : Da E p X) (hc : |val c| ≤ 2 ^ 20) (hX : |X| ≤ 2 ^ 20) (hE : E ≤ 1 / 2 ^ 60) :
    Da (E + 1 / 2 ^ 99 * (|val c| + |X| + E)) (pAd1 c p) (val c + X) ∧ |val (pAd1 c p).2| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 20) * (|val c + X| + 1 / 2 ^ 20) := by
  have E0 := hp.E0
  have x1 : |val p.1| ≤ (1 + 1 / 2 ^ 49) * (|X| + E) := by
    have h1 : |val p.1| ≤ E + |X| + |val p.1| / 2 ^ 50 := by
      have := T (T hp.err (le_refl |X|)) ((abs_neg _).trans_le hp.sh)
      rwa [show val p.1 + val p.2 - X + X + -val p.2 = val p.1 by ring] at this
    linarith only [h1, abs_nonneg (val p.1), abs_nonneg X, E0]
  have c0 := abs_nonneg (val c)
  have X0 := abs_nonneg X
  have B : (2 : ℝ) ^ 22 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B2 : (2 : ℝ) ^ 24 ≤ 2 ^ 995 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B3 : (2 : ℝ) ^ 24 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g, n⟩ := Dw.two fc hp.fh (hc.trans (le_trans (by norm_num) B)) ((show _ ≤ (2 : ℝ) ^ 22 by norm_num at x1 hX hE ⊢; linarith only [x1, hX, hE]).trans B)
  have ge := g.err
  rw [zero_div, zero_mul] at ge
  have ge := abs_nonpos_iff.1 ge
  have n' : |val (t2s c p.1).2| ≤ |val (t2s c p.1).1| / 2 ^ 53 := n
  have f1 := g.fh
  have f2 := g.fl
  unfold pAd1
  dsimp only
  generalize (t2s c p.1).1 = u at *
  generalize (t2s c p.1).2 = v at *
  have u1 : |val u| ≤ (1 + 1 / 2 ^ 48) * (|val c| + |X| + E) := by
    have := T (T (le_refl |val c|) x1) ((abs_neg _).trans_le n')
    rw [show val c + val p.1 + -val v = val u by linarith only [ge]] at this
    linarith only [this, c0, X0, E0, abs_nonneg (val u)]
  have uu := abs_nonneg (val u)
  have pp := abs_nonneg (val p.1)
  have m1 := T n' hp.sh
  obtain ⟨f3, -, -, r3⟩ := add_rel f2 hp.fl ((show _ ≤ (2 : ℝ) ^ 24 by norm_num at m1 u1 x1 hc hX hE ⊢; linarith only [m1, u1, x1, hc, hX, hE]).trans B3)
  have m2 : |val (v + p.2)| ≤ (1 + 1 / 2 ^ 48) * (|val u| / 2 ^ 53 + |val p.1| / 2 ^ 50) := by
    have := T r3 (le_refl |val v + val p.2|); rw [sub_add_cancel] at this
    linarith only [this, m1, uu, pp]
  obtain ⟨g1, g2, g3, g4⟩ := f2_any f1 f3 ((show _ ≤ (2 : ℝ) ^ 24 by norm_num at u1 hc hX hE ⊢; linarith only [u1, hc, hX, hE]).trans B2)
    ((show _ ≤ (2 : ℝ) ^ 24 by norm_num at m2 u1 x1 hc hX hE ⊢; linarith only [m2, u1, x1, hc, hX, hE]).trans B2)
  have err : |val (pF2 u (v + p.2)).1 + val (pF2 u (v + p.2)).2 - (val c + X)| ≤ E + 1 / 2 ^ 99 * (|val c| + |X| + E) := by
    have h := T (T g4 r3) hp.err
    rw [show val (pF2 u (v + p.2)).1 + val (pF2 u (v + p.2)).2 - (val u + val (v + p.2)) + (val (v + p.2) - (val v + val p.2)) + (val p.1 + val p.2 - X) =
      val (pF2 u (v + p.2)).1 + val (pF2 u (v + p.2)).2 - (val c + X) by linarith only [ge]] at h
    refine h.trans ?_
    linarith only [m2, m1, u1, x1, c0, X0, E0, uu, pp]
  have sh : |val (pF2 u (v + p.2)).2| ≤ |val (pF2 u (v + p.2)).1| / 2 ^ 50 := by linarith only [g3, abs_nonneg (val (pF2 u (v + p.2)).1)]
  refine ⟨⟨g1, g2, sh, err⟩, ?_⟩
  have hd : |val (pF2 u (v + p.2)).1| ≤ (1 + 1 / 2 ^ 49) * (|val c + X| + 1 / 2 ^ 50) := by
    have := T (T err (le_refl |val c + X|)) ((abs_neg _).trans_le sh)
    rw [show val (pF2 u (v + p.2)).1 + val (pF2 u (v + p.2)).2 - (val c + X) + (val c + X) + -val (pF2 u (v + p.2)).2 = val (pF2 u (v + p.2)).1 by ring] at this
    have h0 := abs_nonneg (val (pF2 u (v + p.2)).1)
    have h1 := abs_nonneg (val c + X)
    norm_num at this hc hX hE ⊢; linarith only [this, hc, hX, hE, h0, h1]
  rcases le_or_gt |val c + X| (1 / 2 ^ 24) with h | h
  · refine g3.trans ?_
    have h1 := abs_nonneg (val c + X)
    norm_num at hd h ⊢; linarith only [hd, h, h1]
  · have low : |val c + X| ≤ |val u| + |val v| + (E + |val p.1| / 2 ^ 50) := by
      have := T (T (le_refl |val u|) (le_refl |val v|)) (T ((abs_neg _).trans_le hp.err) hp.sh)
      rwa [show val u + val v + (-(val p.1 + val p.2 - X) + val p.2) = val c + X by linarith only [ge]] at this
    have ord : |val (v + p.2)| ≤ |val u| := by
      norm_num at low h n' m2 hE x1 hX ⊢; linarith only [low, h, n', m2, hE, x1, hX, uu]
    have := (f2_ord f1 f3 ((show _ ≤ (2 : ℝ) ^ 24 by norm_num at u1 hc hX hE ⊢; linarith only [u1, hc, hX, hE]).trans B2) ord).2.2.2.1
    refine this.trans ?_
    have h1 := abs_nonneg (val c + X)
    norm_num at hd ⊢; linarith only [hd, h1]

end Mathri.Special.BetaincReg.F64
