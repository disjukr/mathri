/-
Pairs of doubles of any sign and of nearly any size, for the binary64 `betainc_reg`: `Da E p X` says of a pair `p = (h, l)` that `|l| ≤ |h|/2^50` and
`|h + l - X| ≤ E`, `Dw k p X` that the error is `k/2^100` relative, and `Nm p` that `|l| ≤ |h|/2^53`. The operations are those of
`Mathri.Special.F64.EllIR`, with and without FMA (`b`), and three new ones: `pMulD` (`…F64.DWMul`), `pDivN` and `pSqrtN` (`…F64.DWDiv`).
In units of `2^-100` they add

    product 2, product by a double 1, quotient 6, root 2 (and half that of its argument), sum 1 of |X| + |Y|, exact 2Sum and Fast2Sum 0,

and all of them give pairs that the others take. Ranges: `Rg X`, `2^-890 ≤ |X| ≤ 2^890`, for the arguments and the results of a product, a quotient or
a root; a sum has only the upper bound.
-/
module

public import Mathri.Special.F64.EllIR
public import Mathri.Special.F64.DqSSub
import Mathri.Special.F64.TwoProdWide
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.Rootn.F64.CR.AccMidErr
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {a b : Binary64}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The rounding error of a sum is relative, however small the sum is. -/
theorem sum_rel (ga : OnGrid (val a)) (gb : OnGrid (val b)) :
    |Model.roundAt fmt (val a + val b) - (val a + val b)| ≤ |Model.roundAt fmt (val a + val b)| / 2 ^ 53 := by
  rcases lt_or_ge |val a + val b| (2 ^ (-1021 : ℤ)) with h | h
  · rw [roundAt_of_onGrid (onGrid_add_small ga gb h), sub_self, abs_zero]; positivity
  · exact Mathri.Rootn.rn_rel h

/-- A sum, with a relative error. -/
theorem add_rel (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b) ∧ |val (a + b) - (val a + val b)| ≤ |val (a + b)| / 2 ^ 53 ∧
      |val (a + b) - (val a + val b)| ≤ 9 / 8 / 2 ^ 53 * |val a + val b| := by
  obtain ⟨f, v, -⟩ := op_add fa fb h
  have r := sum_rel (onGrid_val fa) (onGrid_val fb)
  rw [← v] at r
  refine ⟨f, v, r, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b)
  linarith only [this, r, abs_nonneg (val a + val b)]

theorem sub_rel (fa : Fin64 a) (fb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 1000) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ 9 / 8 / 2 ^ 53 * |val a - val b| := by
  have n := val_neg fb
  have e : val a + val (-b) = val a - val b := by rw [n]; ring
  obtain ⟨f, v, -⟩ := op_sub fa fb h
  obtain ⟨-, v', -, r⟩ := add_rel fa (neg_fin fb) (by rw [e]; exact h)
  rw [v', e] at r
  exact ⟨f, by rw [v]; exact r⟩

/-- **Fast2Sum in the right order** is exact. -/
theorem f2_ord (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 995) (h : |val b| ≤ |val a|) :
    Fin64 (pF2 a b).1 ∧ Fin64 (pF2 a b).2 ∧ val (pF2 a b).1 + val (pF2 a b).2 = val a + val b ∧ |val (pF2 a b).2| ≤ |val (pF2 a b).1| / 2 ^ 53 ∧
      |val (pF2 a b).1 - (val a + val b)| ≤ 9 / 8 / 2 ^ 53 * |val a + val b| := by
  have B : (2 : ℝ) ^ 995 * 32 = 2 ^ 1000 := by norm_num
  have a0 := abs_nonneg (val a)
  have s2 := abs_add_le (val a) (val b)
  obtain ⟨fs, vs, r1, r2⟩ := add_rel fa fb (by linarith only [B, ha, h, s2, a0])
  have g0 : OnGrid (val (a + b) - val a) := by
    have := onGrid_neg (ddl_first_exact (onGrid_val fa) (onGrid_val fb) h)
    rwa [neg_sub, ← vs] at this
  have e0 : |val (a + b) - val a| ≤ 2 ^ 1000 := by
    rw [show val (a + b) - val a = (val (a + b) - (val a + val b)) + val b by ring]
    exact (T r2 h).trans (by linarith only [B, ha, h, s2, a0])
  obtain ⟨fd, vd, -⟩ := op_sub fs fa e0
  rw [roundAt_of_onGrid g0] at vd
  have e1 : val b - val (a + b - a) = -(val (a + b) - (val a + val b)) := by rw [vd]; ring
  have g1 : OnGrid (val b - val (a + b - a)) := by
    rw [vd, show val b - (val (a + b) - val a) = val a + val b - val (a + b) by ring, vs]
    exact add_err_onGrid (onGrid_val fa) (onGrid_val fb)
  obtain ⟨fl, vl, -⟩ := op_sub fb fd (by rw [e1, abs_neg]; linarith only [r2, B, ha, h, s2, a0])
  rw [roundAt_of_onGrid g1, e1] at vl
  refine ⟨fs, fl, ?_, ?_, r2⟩
  · show val (a + b) + val (b - (a + b - a)) = _
    rw [vl]; ring
  · show |val (b - (a + b - a))| ≤ |val (a + b)| / _
    rw [vl, abs_neg]; exact r1

/-- **Fast2Sum in any order**: the parts are in proportion, and the error is relative to the second argument. -/
theorem f2_any (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 995) (hb : |val b| ≤ 2 ^ 995) :
    Fin64 (pF2 a b).1 ∧ Fin64 (pF2 a b).2 ∧ |val (pF2 a b).2| ≤ |val (pF2 a b).1| / 2 ^ 51 ∧
      |val (pF2 a b).1 + val (pF2 a b).2 - (val a + val b)| ≤ 2 / 2 ^ 53 * |val b| := by
  have b0 := abs_nonneg (val b)
  rcases le_total |val b| |val a| with h | h
  · obtain ⟨h1, h2, h3, h4, -⟩ := f2_ord fa fb ha h
    exact ⟨h1, h2, by linarith only [h4, abs_nonneg (val (pF2 a b).1)], by rw [h3, sub_self, abs_zero]; positivity⟩
  have B : (2 : ℝ) ^ 995 * 32 = 2 ^ 1000 := by norm_num
  have s2 := abs_add_le (val a) (val b)
  obtain ⟨fs, vs, r1, r2⟩ := add_rel fa fb (by linarith only [B, ha, hb, s2, b0])
  have e0 : |val (a + b) - val a| ≤ 9 / 8 / 2 ^ 53 * |val a + val b| + |val b| := by
    rw [show val (a + b) - val a = (val (a + b) - (val a + val b)) + val b by ring]
    exact T r2 le_rfl
  obtain ⟨fd, rd⟩ := sub_rel fs fa (by linarith only [e0, B, ha, hb, s2, b0, h])
  have e1 : |val b - val (a + b - a)| ≤ |val (a + b)| / 2 ^ 53 + 9 / 8 / 2 ^ 53 * |val (a + b) - val a| := by
    rw [show val b - val (a + b - a) = -(val (a + b) - (val a + val b)) + -(val (a + b - a) - (val (a + b) - val a)) by ring]
    exact T (by rwa [abs_neg]) (by rwa [abs_neg])
  have e2 : |val (a + b)| ≤ (1 + 9 / 8 / 2 ^ 53) * |val a + val b| := by
    have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b); linarith only [this, r2]
  obtain ⟨fl, rl⟩ := sub_rel fb fd (by linarith only [e0, e1, e2, B, ha, hb, s2, b0, h])
  refine ⟨fs, fl, ?_, ?_⟩
  · show |val (b - (a + b - a))| ≤ |val (a + b)| / _
    rcases le_or_gt |val a + val b| (|val b| / 2) with c | c
    · -- the arguments nearly cancel: the sum is exact
      have g : Model.roundAt fmt (val a + val b) = val a + val b := by
        have c' := abs_le.1 c
        rcases le_total 0 (val b) with s | s
        · rw [abs_of_nonneg s] at c'
          have := sterbenz (onGrid_val fb) (onGrid_neg (onGrid_val fa)) (by linarith only [c'.2, s]) (by linarith only [c'.1, s])
          rwa [show val b - -val a = val a + val b by ring] at this
        · rw [abs_of_nonpos s] at c'
          have := sterbenz (onGrid_val fa) (onGrid_neg (onGrid_val fb)) (by linarith only [c'.2, s]) (by linarith only [c'.1, s])
          rwa [show val a - -val b = val a + val b by ring] at this
      have e : val (a + b) = val a + val b := vs.trans g
      obtain ⟨-, vd, -⟩ := op_sub fs fa (by linarith only [e0, B, ha, hb, s2, b0, h])
      rw [e, add_sub_cancel_left, roundAt_of_onGrid (onGrid_val fb)] at vd
      rw [vd, sub_self, sub_zero, abs_zero, mul_zero] at rl
      rw [abs_nonpos_iff.1 rl, abs_zero]; positivity
    · have := abs_sub_abs_le_abs_sub (val (b - (a + b - a))) (val b - val (a + b - a))
      have e3 : |val a + val b| ≤ (1 + 1 / 2 ^ 50) * |val (a + b)| := by
        have := abs_sub_abs_le_abs_sub (val a + val b) (val (a + b)); rw [abs_sub_comm] at this
        linarith only [this, r2, abs_nonneg (val a + val b)]
      linarith only [this, rl, e1, e0, c, e3, b0]
  · show |val (a + b) + val (b - (a + b - a)) - _| ≤ _
    rw [show val (a + b) + val (b - (a + b - a)) - (val a + val b) =
      (val (b - (a + b - a)) - (val b - val (a + b - a))) + -(val (a + b - a) - (val (a + b) - val a)) by ring]
    refine (T rl ((abs_neg _).trans_le rd)).trans ?_
    linarith only [e0, e1, e2, s2, h, b0]

/-- A pair that stands for `X` within `E`. -/
structure Da (E : ℝ) (p : Pair) (X : ℝ) : Prop where
  fh : Fin64 p.1
  fl : Fin64 p.2
  sh : |val p.2| ≤ |val p.1| / 2 ^ 50
  err : |val p.1 + val p.2 - X| ≤ E

/-- A pair that stands for `X` within `k/2^100` relative. -/
abbrev Dw (k : ℝ) (p : Pair) (X : ℝ) : Prop := Da (k / 2 ^ 100 * |X|) p X

/-- The low part is below half a unit of the high one. -/
def Nm (p : Pair) : Prop := |val p.2| ≤ |val p.1| / 2 ^ 53

/-- The range of the arguments and the results of products, quotients and roots. -/
structure Rg (X : ℝ) : Prop where
  lo : 1 / 2 ^ 890 ≤ |X|
  hi : |X| ≤ 2 ^ 890

variable {E F k j m : ℝ} {p q : Pair} {X Y : ℝ}

theorem Rg.tiny (h : Rg X) : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 110 * |X| := by
  linarith only [h.lo, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 110 * (1 / 2 ^ 890))]

theorem Rg.pos (h : Rg X) : 0 < |X| := lt_of_lt_of_le (by positivity) h.lo

theorem Rg.ne (h : Rg X) : X ≠ 0 := abs_pos.1 h.pos

theorem Da.E0 (h : Da E p X) : 0 ≤ E := (abs_nonneg _).trans h.err

theorem Da.mono (h : Da E p X) (hE : E ≤ F) : Da F p X := ⟨h.fh, h.fl, h.sh, h.err.trans hE⟩

theorem Dw.mono (h : Dw k p X) (hk : k ≤ j) : Dw j p X := Da.mono h (by gcongr)

/-- Another real for the same pair. -/
theorem Da.to (h : Da E p X) (hY : |X - Y| ≤ F) : Da (E + F) p Y :=
  ⟨h.fh, h.fl, h.sh, by rw [show val p.1 + val p.2 - Y = (val p.1 + val p.2 - X) + (X - Y) by ring]; exact T h.err hY⟩

theorem Da.neg (h : Da E p X) : Da E (pNeg p) (-X) := by
  have v1 : val (-p.1) = -val p.1 := val_neg h.fh
  have v2 : val (-p.2) = -val p.2 := val_neg h.fl
  refine ⟨neg_fin h.fh, neg_fin h.fl, ?_, ?_⟩
  · show |val (-p.2)| ≤ |val (-p.1)| / _
    rw [v1, v2, abs_neg, abs_neg]; exact h.sh
  · show |val (-p.1) + val (-p.2) - -X| ≤ E
    rw [v1, v2, show -val p.1 + -val p.2 - -X = -(val p.1 + val p.2 - X) by ring, abs_neg]; exact h.err

theorem Dw.neg (h : Dw k p X) : Dw k (pNeg p) (-X) := by have := Da.neg h; rwa [← abs_neg X] at this

theorem Nm.sh (n : Nm p) : |val p.2| ≤ |val p.1| / 2 ^ 50 := by
  have n' : |val p.2| ≤ |val p.1| / 2 ^ 53 := n
  linarith only [n', abs_nonneg (val p.1)]

theorem Nm.neg (h : Da E p X) (n : Nm p) : Nm (pNeg p) := by
  show |val (-p.2)| ≤ |val (-p.1)| / _
  rw [val_neg h.fh, val_neg h.fl, abs_neg, abs_neg]; exact n

/-- A double as a pair. -/
theorem Dw.single {z : Binary64} (fa : Fin64 a) (fz : Fin64 z) (hz : val z = 0) : Dw 0 (a, z) (val a) ∧ Nm (a, z) := by
  refine ⟨⟨fa, fz, ?_, ?_⟩, ?_⟩
  · show |val z| ≤ _
    rw [hz, abs_zero]; positivity
  · show |val a + val z - val a| ≤ _
    rw [hz, add_zero, sub_self, abs_zero]; positivity
  · show |val z| ≤ _
    rw [hz, abs_zero]; positivity

/-- 2Sum of two doubles is an exact pair. -/
theorem Dw.two (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 900) (hb : |val b| ≤ 2 ^ 900) :
    Dw 0 (t2s a b) (val a + val b) ∧ Nm (t2s a b) := by
  obtain ⟨f1, f2, v, s⟩ := t2s_spec fa fb ha hb
  have r := sum_rel (onGrid_val fa) (onGrid_val fb)
  rw [← v] at r
  have n : Nm (t2s a b) := by
    show |val (t2s a b).2| ≤ _
    rwa [show val (t2s a b).2 = -(val (t2s a b).1 - (val a + val b)) by linarith only [s], abs_neg]
  refine ⟨⟨f1, f2, ?_, by rw [s, sub_self, abs_zero]; positivity⟩, n⟩
  have n' : |val (t2s a b).2| ≤ _ := n
  linarith only [n', abs_nonneg (val (t2s a b).1)]

/-- Fast2Sum of two doubles, the larger one first, is an exact pair. -/
theorem Dw.fast (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 995) (h : |val b| ≤ |val a|) :
    Dw 0 (pF2 a b) (val a + val b) ∧ Nm (pF2 a b) := by
  obtain ⟨f1, f2, e, n, -⟩ := f2_ord fa fb ha h
  exact ⟨⟨f1, f2, by linarith only [n, abs_nonneg (val (pF2 a b).1)], by rw [e, sub_self, abs_zero]; positivity⟩, n⟩

/-- The high part against the value. -/
theorem Da.head (h : Da E p X) (hE : E ≤ 1 / 2 ^ 52 * |X|) :
    |val p.1| ≤ (1 + 1 / 2 ^ 49) * |X| ∧ |X| ≤ (1 + 1 / 2 ^ 49) * |val p.1| ∧ |val p.1 - X| ≤ 1 / 2 ^ 49 * |X| := by
  have h1 : |val p.1 - X| ≤ 1 / 2 ^ 52 * |X| + |val p.1| / 2 ^ 50 := by
    rw [show val p.1 - X = (val p.1 + val p.2 - X) + -val p.2 by ring]
    exact T (h.err.trans hE) (by rw [abs_neg]; exact h.sh)
  have h2 := abs_sub_abs_le_abs_sub (val p.1) X
  have h3 := abs_sub_abs_le_abs_sub X (val p.1)
  rw [abs_sub_comm] at h3
  have X0 := abs_nonneg X
  have x0 := abs_nonneg (val p.1)
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2, h3, X0, x0]

theorem small_k (hk : k ≤ 2 ^ 40) (X : ℝ) : k / 2 ^ 100 * |X| ≤ 1 / 2 ^ 60 * |X| := by
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; exact hk

theorem Dw.head (h : Dw k p X) (hk : k ≤ 2 ^ 40) :
    |val p.1| ≤ (1 + 1 / 2 ^ 49) * |X| ∧ |X| ≤ (1 + 1 / 2 ^ 49) * |val p.1| ∧ |val p.1 - X| ≤ 1 / 2 ^ 49 * |X| :=
  Da.head h ((small_k hk X).trans (by linarith only [abs_nonneg X]))

/-- **The sum**, of any signs. Where the terms do not cancel to `2^-40` of their size the result is normalized. -/
theorem Da.add (hp : Da E p X) (hq : Da F q Y) (hX : |X| + E ≤ 2 ^ 899) (hY : |Y| + F ≤ 2 ^ 899) :
    Da (E + F + 1 / 2 ^ 100 * (|X| + E + (|Y| + F))) (pAd2 p q) (X + Y) ∧
      (E + F ≤ 1 / 2 * |X + Y| → |X| + E + (|Y| + F) ≤ 2 ^ 40 * |X + Y| → Nm (pAd2 p q)) := by
  have hd : ∀ {G : ℝ} {r : Pair} {Z : ℝ}, Da G r Z → |val r.1| ≤ (1 + 1 / 2 ^ 49) * (|Z| + G) := fun {G r Z} h => by
    have h1 : |val r.1| ≤ G + |Z| + |val r.1| / 2 ^ 50 := by
      have := T (T h.err (le_refl |Z|)) ((abs_neg _).trans_le h.sh)
      rwa [show val r.1 + val r.2 - Z + Z + -val r.2 = val r.1 by ring] at this
    linarith only [h1, abs_nonneg (val r.1), abs_nonneg Z, h.E0]
  have x1 := hd hp
  have y1 := hd hq
  obtain ⟨A, hA⟩ : ∃ A, A = |X| + E := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = |Y| + F := ⟨_, rfl⟩
  rw [← hA] at x1 hX ⊢
  rw [← hC] at y1 hY ⊢
  have A0 : 0 ≤ A := by rw [hA]; linarith only [abs_nonneg X, hp.E0]
  have C0 : 0 ≤ C := by rw [hC]; linarith only [abs_nonneg Y, hq.E0]
  have x2 := hp.sh
  have y2 := hq.sh
  have B1 : (2 : ℝ) ^ 899 * 2 = 2 ^ 900 := by norm_num
  have B2 : (2 : ℝ) ^ 900 * 32 ≤ 2 ^ 995 := by norm_num
  have B3 : (2 : ℝ) ^ 900 * 32 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f1, f2, v, s⟩ := t2s_spec hp.fh hq.fh (by linarith only [x1, hX, A0, B1]) (by linarith only [y1, hY, C0, B1])
  have r := sum_rel (onGrid_val hp.fh) (onGrid_val hq.fh)
  rw [← v] at r
  rw [show val (t2s p.1 q.1).1 - (val p.1 + val q.1) = -val (t2s p.1 q.1).2 by linarith only [s], abs_neg] at r
  have s1 : |val (t2s p.1 q.1).1| ≤ (1 + 1 / 2 ^ 48) * (A + C) := by
    have h1 := T (T x1 y1) ((abs_neg _).trans_le r)
    rw [show val p.1 + val q.1 + -val (t2s p.1 q.1).2 = val (t2s p.1 q.1).1 by linarith only [s]] at h1
    linarith only [h1, abs_nonneg (val (t2s p.1 q.1).1), A0, C0]
  have m1 := T x2 y2
  obtain ⟨f3, -, -, r3⟩ := add_rel hp.fl hq.fl (by linarith only [m1, x1, y1, hX, hY, B1, B3, A0, C0])
  have m2 : |val (p.2 + q.2)| ≤ (1 + 1 / 2 ^ 48) / 2 ^ 50 * (A + C) := by
    have h1 := T r3 (le_refl |val p.2 + val q.2|)
    rw [sub_add_cancel] at h1
    linarith only [h1, m1, x1, y1, A0, C0]
  have m3 := T r m2
  obtain ⟨f4, -, -, r4⟩ := add_rel f2 f3 (by linarith only [m3, s1, hX, hY, B1, B3, A0, C0])
  have m4 : |val ((t2s p.1 q.1).2 + (p.2 + q.2))| ≤ 5 / 4 / 2 ^ 50 * (A + C) := by
    have h1 := T r4 (le_refl |val (t2s p.1 q.1).2 + val (p.2 + q.2)|)
    rw [sub_add_cancel] at h1
    linarith only [h1, m3, s1, A0, C0]
  have s3 : |val (t2s p.1 q.1).1| ≤ 2 ^ 995 := by linarith only [s1, hX, hY, B1, B2, A0, C0]
  obtain ⟨g1, g2, g3, g4⟩ := f2_any f1 f4 s3 (by linarith only [m4, hX, hY, B1, B2, A0, C0])
  refine ⟨⟨g1, g2, ?_, ?_⟩, fun hE hS => ?_⟩
  · change |val (pF2 _ _).2| ≤ |val (pF2 _ _).1| / _
    linarith only [g3, abs_nonneg (val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).1)]
  · change |val (pF2 _ _).1 + val (pF2 _ _).2 - (X + Y)| ≤ _
    have h1 := T (T (T g4 r4) r3) (T hp.err hq.err)
    rw [show val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).1 + val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).2 -
      (val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2))) + (val ((t2s p.1 q.1).2 + (p.2 + q.2)) - (val (t2s p.1 q.1).2 + val (p.2 + q.2))) +
      (val (p.2 + q.2) - (val p.2 + val q.2)) + (val p.1 + val p.2 - X + (val q.1 + val q.2 - Y)) =
      val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).1 + val (pF2 (t2s p.1 q.1).1 ((t2s p.1 q.1).2 + (p.2 + q.2))).2 - (X + Y) by
        linarith only [s]] at h1
    refine h1.trans ?_
    linarith only [m4, m3, m1, s1, x1, y1, A0, C0]
  · have h1 := T (T (le_refl |val (t2s p.1 q.1).1|) r) (T m1 (T ((abs_neg _).trans_le hp.err) ((abs_neg _).trans_le hq.err)))
    rw [show val (t2s p.1 q.1).1 + val (t2s p.1 q.1).2 + (val p.2 + val q.2 + (-(val p.1 + val p.2 - X) + -(val q.1 + val q.2 - Y))) = X + Y by
      linarith only [s]] at h1
    exact (f2_ord f1 f4 s3 (by linarith only [h1, m4, s1, x1, y1, hE, hS, A0, C0])).2.2.2.1

/-- **The sum of values of one sign.** -/
theorem Dw.add (hp : Dw k p X) (hq : Dw j q Y) (h : 0 ≤ X * Y) (hk : k ≤ m) (hj : j ≤ m) (hm : m ≤ 2 ^ 40) (hX : |X| ≤ 2 ^ 890) (hY : |Y| ≤ 2 ^ 890) :
    Dw (m + 2) (pAd2 p q) (X + Y) ∧ Nm (pAd2 p q) := by
  have e : |X + Y| = |X| + |Y| := by
    rcases mul_nonneg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (add_nonpos h1 h2)]; ring
  have B : (2 : ℝ) ^ 890 * 512 = 2 ^ 899 := by norm_num
  have X0 := abs_nonneg X
  have Y0 := abs_nonneg Y
  have h1 := small_k (hk.trans hm) X
  have h2 := small_k (hj.trans hm) Y
  obtain ⟨g, n⟩ := Da.add hp hq (by linarith only [h1, hX, X0, B]) (by linarith only [h2, hY, Y0, B])
  refine ⟨Da.mono g ?_, n (by rw [e]; linarith only [h1, h2, X0, Y0]) (by rw [e]; linarith only [h1, h2, X0, Y0])⟩
  have h3 : k / 2 ^ 100 * |X| ≤ m / 2 ^ 100 * |X| := by gcongr
  have h4 : j / 2 ^ 100 * |Y| ≤ m / 2 ^ 100 * |Y| := by gcongr
  rw [e, show (m + 2) / 2 ^ 100 * (|X| + |Y|) = m / 2 ^ 100 * |X| + m / 2 ^ 100 * |Y| + 2 / 2 ^ 100 * (|X| + |Y|) by ring]
  linarith only [h1, h2, h3, h4, X0, Y0]

end Mathri.Special.BetaincReg.F64
