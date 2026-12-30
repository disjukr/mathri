/-
Errors of the pairs of doubles of the kernels, with explicit bounds, with and without FMA. `Pb p X H L e` says of a pair `p = (h, l)` that
stands for the real `X`: `|h| ≤ H`, `|l| ≤ L` and `|h + l - X| ≤ e`. There is a lemma for every word of the builder on doubles
(`Mathri.Special.BesselN.F64.Run`). The bounds are absolute and no condition says that a value is not small: what underflow can cost is
`1/2^290`, and a normalization of a pair whose words are in the wrong order costs `L/2^50`.
-/
module

public import Mathri.Special.BesselN.F64.Run
public import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.TwoProd
import Mathri.Special.F64.TwoProdWide
import Mathri.F64.Dd.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The pair `p` stands for `X`: bounds of its words and of its error. -/
structure Pb (p : Binary64 × Binary64) (X H L e : ℝ) : Prop where
  fh : Fin64 p.1
  fl : Fin64 p.2
  h : |val p.1| ≤ H
  l : |val p.2| ≤ L
  e : |val p.1 + val p.2 - X| ≤ e

variable {p q : Binary64 × Binary64} {x y : Binary64} {X Y H L e H' L' e' A B S : ℝ} {b : Bool}

theorem Pb.mono (hp : Pb p X H L e) (h1 : H ≤ H') (h2 : L ≤ L') (h3 : e ≤ e') : Pb p X H' L' e' :=
  ⟨hp.fh, hp.fl, hp.h.trans h1, hp.l.trans h2, hp.e.trans h3⟩

/-- The same pair for a real near `X`. -/
theorem Pb.near (hp : Pb p X H L e) {d : ℝ} (h : |X - Y| ≤ d) : Pb p Y H L (e + d) :=
  ⟨hp.fh, hp.fl, hp.h, hp.l, (abs_sub_le _ X _).trans (add_le_add hp.e h)⟩

/-- A bound of the head from one of `X`. -/
theorem Pb.head (hp : Pb p X H L e) (h : |X| ≤ A) : Pb p X (A + L + e) L e := by
  refine ⟨hp.fh, hp.fl, ?_, hp.l, hp.e⟩
  have a := abs_le.1 hp.e; have c := abs_le.1 hp.l; have d := abs_le.1 h
  rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, d.1, d.2]

theorem Pb.sum_le (hp : Pb p X H L e) (h : |X| ≤ A) : |val p.1 + val p.2| ≤ A + e := by
  have := abs_add_le (val p.1 + val p.2 - X) X
  rw [sub_add_cancel] at this
  linarith only [this, h, hp.e]

/-- A double as a pair. -/
theorem Pb.single {z : Binary64} (fx : Fin64 x) (fz : Fin64 z) (hz : val z = 0) (hx : |val x| ≤ A) : Pb (x, z) (val x) A 0 0 :=
  ⟨fx, fz, hx, by rw [hz, abs_zero], by rw [hz, add_zero, sub_self, abs_zero]⟩

theorem two_err (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 900) (hy : |val y| ≤ 2 ^ 900) (hS : |val x + val y| ≤ S) :
    Pb (t2s x y) (val x + val y) (S + S / 2 ^ 53 + 1 / 2 ^ 1000) (S / 2 ^ 53 + 1 / 2 ^ 1000) 0 := by
  obtain ⟨f1, f2, v, s⟩ := t2s_spec fx fy hx hy
  have r := rerr (val x + val y)
  rw [← v] at r
  have t := abs_add_le (val (t2s x y).1 - (val x + val y)) (val x + val y)
  rw [sub_add_cancel] at t
  have l : val (t2s x y).2 = -(val (t2s x y).1 - (val x + val y)) := by linarith only [s]
  refine ⟨f1, f2, ?_, ?_, by rw [s, sub_self, abs_zero]⟩
  · linarith only [t, r, hS]
  · rw [l, abs_neg]; linarith only [r, hS]

/-- Fast2Sum, whichever is the larger. -/
theorem fast_err (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 900) (hL : |val y| ≤ L) (hL' : L ≤ 2 ^ 900) (hS : |val x + val y| ≤ S) :
    Pb (fastD x y) (val x + val y) (S + S / 2 ^ 53 + 1 / 2 ^ 1000) (S / 2 ^ 53 + L / 2 ^ 50 + 1 / 2 ^ 990) (L / 2 ^ 50 + 1 / 2 ^ 991) := by
  have big : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have h2 := abs_add_le (val x) (val y)
  obtain ⟨fs, vs, es⟩ := op_add fx fy (by linarith only [h2, hx, hL, hL', big])
  have t := abs_add_le (val (x + y) - (val x + val y)) (val x + val y)
  rw [sub_add_cancel] at t
  have L0 := (abs_nonneg _).trans hL
  have hS1 : |val (x + y)| ≤ S + S / 2 ^ 53 + 1 / 2 ^ 1000 := by linarith only [t, es, hS]
  -- the difference of the sum and the first
  have T0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have hS2 : |val (x + y)| ≤ 4 * 2 ^ 900 + 1 := by linarith only [t, es, h2, hx, hL, hL', T0]
  have d := abs_sub (val (x + y)) (val x)
  obtain ⟨fz, vz, ez⟩ := op_sub fs fx (by linarith only [d, hS2, hx, big, T0])
  rcases le_total |val y| |val x| with c | c
  · -- the usual order
    have g0 : OnGrid (val (x + y) - val x) := by
      have := onGrid_neg (ddl_first_exact (onGrid_val fx) (onGrid_val fy) c)
      rwa [neg_sub, ← vs] at this
    rw [roundAt_of_onGrid g0] at vz
    have g1 : OnGrid (val y - val (x + y - x)) := by
      rw [vz, show val y - (val (x + y) - val x) = val x + val y - val (x + y) by ring, vs]
      exact add_err_onGrid (onGrid_val fx) (onGrid_val fy)
    have e1 : val y - val (x + y - x) = -(val (x + y) - (val x + val y)) := by rw [vz]; ring
    obtain ⟨fw, vw, -⟩ := op_sub fy fz (by rw [e1, abs_neg]; linarith only [es, h2, hx, hL, hL', big, one, T0])
    rw [roundAt_of_onGrid g1, e1] at vw
    refine ⟨fs, fw, hS1, ?_, ?_⟩
    · show |val (y - (x + y - x))| ≤ _
      rw [vw, abs_neg]
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 := by norm_num
      linarith only [es, hS, L0, this]
    · show |val (x + y) + val (y - (x + y - x)) - _| ≤ _
      rw [vw, add_neg_eq_iff_eq_add.2 (show val (x + y) = val x + val y + (val (x + y) - (val x + val y)) by ring), sub_self, abs_zero]
      positivity
  · -- both are at most `L`
    have x1 := c.trans hL
    have p3 : (1 : ℝ) / 2 ^ 1000 * 16 ≤ 1 / 2 ^ 991 := by norm_num
    have p3' : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 991 ≤ 1 / 2 ^ 990 := by norm_num
    have m1 : |val (x + y) - val x| ≤ 31 / 10 * L + 1 / 2 ^ 1000 := by linarith only [d, t, es, h2, x1, hL, L0]
    have m2 : |val y - val (x + y - x)| ≤ 42 / 10 * L + 1 / 2 ^ 998 := by
      have k := abs_sub (val y) (val (x + y - x))
      have k2 := abs_add_le (val (x + y - x) - (val (x + y) - val x)) (val (x + y) - val x)
      rw [sub_add_cancel] at k2
      have : (1 : ℝ) / 2 ^ 1000 * 4 = 1 / 2 ^ 998 := by norm_num
      have : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
      linarith only [k, k2, ez, m1, hL, L0, this, ‹(1 : ℝ) / 2 ^ 1000 * 4 = 1 / 2 ^ 998›]
    obtain ⟨fw, vw, ew⟩ := op_sub fy fz (by
      have : (1 : ℝ) / 2 ^ 998 ≤ 1 := by norm_num
      linarith only [m2, hL', big, this, one])
    have E : |val (x + y) + val (y - (x + y - x)) - (val x + val y)| ≤ L / 2 ^ 50 + 1 / 2 ^ 991 := by
      have k := abs_add_le (val (y - (x + y - x)) - (val y - val (x + y - x))) (-(val (x + y - x) - (val (x + y) - val x)))
      rw [abs_neg, show val (y - (x + y - x)) - (val y - val (x + y - x)) + -(val (x + y - x) - (val (x + y) - val x)) =
        val (x + y) + val (y - (x + y - x)) - (val x + val y) by ring] at k
      have : (1 : ℝ) / 2 ^ 998 = 1 / 2 ^ 1000 * 4 := by norm_num
      linarith only [k, ew, ez, m1, m2, L0, p3, this]
    refine ⟨fs, fw, hS1, ?_, E⟩
    show |val (y - (x + y - x))| ≤ _
    have k := abs_add_le (val (x + y) + val (y - (x + y - x)) - (val x + val y)) (-(val (x + y) - (val x + val y)))
    rw [abs_neg, show val (x + y) + val (y - (x + y - x)) - (val x + val y) + -(val (x + y) - (val x + val y)) = val (y - (x + y - x)) by ring] at k
    linarith only [k, E, es, hS, p3']

theorem Pb.nrm (hp : Pb p X H L e) (hH : H ≤ 2 ^ 900) (hL : L ≤ 2 ^ 900) (hX : |X| + e ≤ S) :
    Pb (nrmD p) X (S + S / 2 ^ 53 + 1 / 2 ^ 1000) (S / 2 ^ 53 + L / 2 ^ 50 + 1 / 2 ^ 990) (e + (L / 2 ^ 50 + 1 / 2 ^ 991)) := by
  have f := fast_err hp.fh hp.fl (hp.h.trans hH) hp.l hL ((hp.sum_le le_rfl).trans hX)
  rw [add_comm e]
  exact f.near hp.e

/-- `fast_err` with the constants that matter for a second word far above the last place of the first. -/
theorem fast_err2 (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 900) (hL : |val y| ≤ L) (hL' : L ≤ 2 ^ 900) (hS : |val x + val y| ≤ S) :
    Pb (fastD x y) (val x + val y) (S + S / 2 ^ 53 + 1 / 2 ^ 1000) (S / 2 ^ 53 * (1 + 1 / 2 ^ 50) + L / 2 ^ 52 + 1 / 2 ^ 990)
      (L / 2 ^ 53 * (1 + 1 / 2 ^ 50) + S / 2 ^ 104 + 1 / 2 ^ 990) := by
  have big : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have u1 : (1 : ℝ) / 2 ^ 1000 * 16 ≤ 1 / 2 ^ 990 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 ∧ (0 : ℝ) < 1 / 2 ^ 1000 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨u1, u2, u3⟩ := u1
  have L0 := (abs_nonneg _).trans hL
  have S0 := (abs_nonneg _).trans hS
  have T : ∀ {a c A C : ℝ}, |a| ≤ A → |c| ≤ C → |a + c| ≤ A + C := fun h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
  have ng : ∀ {a M : ℝ}, |a| ≤ M → |-a| ≤ M := fun h => by rwa [abs_neg]
  obtain ⟨fs, -, es⟩ := op_add fx fy ((T hx hL).trans (by linarith only [hL', big]))
  have es : |val (x + y) - (val x + val y)| ≤ S / 2 ^ 53 + 1 / 2 ^ 1000 := es.trans (by linarith only [hS])
  have t := T es hS
  rw [sub_add_cancel] at t
  have a1 : |val (x + y) - val x| ≤ L + (S / 2 ^ 53 + 1 / 2 ^ 1000) := by
    have := T hL es
    rwa [show val y + (val (x + y) - (val x + val y)) = val (x + y) - val x by ring] at this
  have a1' : |val (x + y) - val x| ≤ 2 ^ 1000 := by
    have h := T hx hL
    have := T (T (F64.op_add fx fy (h.trans (by linarith only [hL', big]))).2.2 h) (ng hx)
    rw [sub_add_cancel] at this
    exact this.trans (by linarith only [h, hL', big, one, u2])
  obtain ⟨fd, -, ed⟩ := op_sub fs fx a1'
  have a2 : |val y - val (x + y - x)| ≤ (S / 2 ^ 53 + 1 / 2 ^ 1000) + (1 / 2 ^ 53 * |val (x + y) - val x| + 1 / 2 ^ 1000) := by
    have := T (ng es) (ng ed)
    rwa [show -(val (x + y) - (val x + val y)) + -(val (x + y - x) - (val (x + y) - val x)) = val y - val (x + y - x) by ring] at this
  have a2' : |val y - val (x + y - x)| ≤ 2 ^ 1000 := by
    have h := T hx hL
    have k := (F64.op_add fx fy (h.trans (by linarith only [hL', big]))).2.2
    have h1 := T (T k h) (ng hx)
    rw [sub_add_cancel] at h1
    have := T hL (ng (T ed h1))
    rw [show val y + -(val (x + y - x) - (val (x + y) - val x) + (val (x + y) + -val x)) = val y - val (x + y - x) by ring] at this
    have h2 : |val (x + y) - val x| ≤ _ := h1
    exact this.trans (by linarith only [h, h2, hL', big, one, u2])
  obtain ⟨fo, -, eo⟩ := op_sub fy fd a2'
  refine ⟨fs, fo, t.trans (by linarith only), ?_, ?_⟩
  · have := T eo a2
    rw [sub_add_cancel] at this
    exact this.trans (by linarith only [a1, a2, L0, S0, u1, u3])
  · have := T eo (ng ed)
    rw [show val (y - (x + y - x)) - (val y - val (x + y - x)) + -(val (x + y - x) - (val (x + y) - val x)) = val (x + y) + val (y - (x + y - x)) - (val x + val y) by ring] at this
    exact this.trans (by linarith only [a1, a2, L0, S0, u1, u3])

theorem Pb.nrm2 (hp : Pb p X H L e) (hH : H ≤ 2 ^ 900) (hL : L ≤ 2 ^ 900) (hX : |X| + e ≤ S) :
    Pb (nrmD p) X (S + S / 2 ^ 53 + 1 / 2 ^ 1000) (S / 2 ^ 53 * (1 + 1 / 2 ^ 50) + L / 2 ^ 52 + 1 / 2 ^ 990)
      (L / 2 ^ 53 * (1 + 1 / 2 ^ 50) + S / 2 ^ 104 + 1 / 2 ^ 990 + e) :=
  (fast_err2 hp.fh hp.fl (hp.h.trans hH) hp.l hL ((hp.sum_le le_rfl).trans hX)).near hp.e

/-! ## Products -/

/-- What a product of doubles needs for its error to be computed: no factor above `2^64`, or none that is tiny. -/
def Fit (x y : Binary64) : Prop :=
  (|val x| ≤ 2 ^ 64 ∧ |val y| ≤ 2 ^ 64) ∨ (1 / 2 ^ 400 ≤ |val x| ∧ 1 / 2 ^ 400 ≤ |val y| ∧ |val x| ≤ 2 ^ 900 ∧ |val y| ≤ 2 ^ 900)

/-- The error of a product, but for `2^-300`. -/
theorem mulE_err (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (hF : Fit x y) (hp : |val x * val y| ≤ 2 ^ 1000) :
    Fin64 (mulE b x y (x * y)) ∧ |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300 := by
  have m : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have N : ∀ {n : ℕ}, (1 : ℝ) / 2 ^ n = 2 ^ (-(n : ℤ)) := fun {n} => by rw [zpow_neg, zpow_natCast, one_div]
  suffices h : |val x| ≤ 2 ^ 64 ∧ |val y| ≤ 2 ^ 64 ∧ |val x * val y| ≤ 2 ^ 11 ∨
      (1 / 2 ^ 400 ≤ |val x| ∧ 1 / 2 ^ 400 ≤ |val y| ∧ |val x| ≤ 2 ^ 900 ∧ |val y| ≤ 2 ^ 900) by
    rcases h with ⟨hx, hy, h⟩ | ⟨lx, ly, hx, hy⟩
    · exact mulE_err300 b fx fy hx hy h
    have hxy : (1 : ℝ) / 2 ^ 800 ≤ |val x * val y| := by
      rw [abs_mul]; refine le_trans (le_of_eq ?_) (mul_le_mul lx ly (by positivity) (abs_nonneg _)); norm_num
    rw [N] at lx ly hxy
    cases b
    · obtain ⟨-, f, e⟩ := dkP_wide fx fy ((m (by norm_num)).trans lx) (by exact_mod_cast hx) ((m (by norm_num)).trans ly) (by exact_mod_cast hy)
        ((m (by norm_num)).trans hxy) (by exact_mod_cast hp)
      refine ⟨f, ?_⟩
      show |val (dkP x y (x * y)) - _| ≤ _
      rw [e, sub_self, abs_zero]; positivity
    · obtain ⟨fp, vp, ep⟩ := op_mul fx fy hp
      have g := mul_err_onGrid (onGrid_val fx) (onGrid_val fy) lx ly (by norm_num)
      rw [← vp] at g
      have g := onGrid_neg g
      have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
      rw [← e1] at g
      have f : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin fp) (by
        rw [e1, abs_neg]
        refine le_trans ?_ (show (2 : ℝ) ^ 1001 ≤ 2 ^ (1023 : ℤ) by rw [← zpow_natCast]; exact m (by norm_num))
        linarith only [ep, hp, show (1 : ℝ) / 2 ^ 1000 ≤ 1 by norm_num, show (1 : ℝ) ≤ 2 ^ 1000 by norm_num, show (2 : ℝ) ^ 1001 = 2 * 2 ^ 1000 by norm_num])
      refine ⟨f, ?_⟩
      show |val (ExecFloat.Binary.fma x y (-(x * y))) - _| ≤ _
      rw [fma_exact f g, e1, neg_sub, sub_self, abs_zero]; positivity
  rcases hF with ⟨hx, hy⟩ | h
  · rcases le_or_gt |val x * val y| (2 ^ 11) with h | h
    · exact .inl ⟨hx, hy, h⟩
    have low : ∀ {a c : ℝ}, |c| ≤ 2 ^ 64 → 2 ^ 11 < |a * c| → (1 : ℝ) / 2 ^ 400 ≤ |a| := fun {a c} hc h => by
      rw [abs_mul] at h
      have h2 := lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hc (abs_nonneg a))
      have h3 : (1 : ℝ) / 2 ^ 400 * 2 ^ 64 ≤ 2 ^ 11 := by norm_num
      exact (lt_of_mul_lt_mul_right (h3.trans_lt h2) (by positivity)).le
    have b : (2 : ℝ) ^ 64 ≤ 2 ^ 900 := by norm_num
    exact .inr ⟨low hy h, low hx (by rwa [mul_comm]), hx.trans b, hy.trans b⟩
  · exact .inr h

theorem mul_le' {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The exact product of two doubles as a pair. -/
theorem prd_err' (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ A) (hy : |val y| ≤ B) (hF : Fit x y) (hp : |val x * val y| ≤ 2 ^ 1000) :
    Pb (prdD b x y) (val x * val y) (A * B + A * B / 2 ^ 53 + 1 / 2 ^ 1000) (A * B / 2 ^ 53 + 1 / 2 ^ 299) (1 / 2 ^ 300) := by
  have h := mul_le' hx hy
  obtain ⟨fp, -, ep⟩ := op_mul fx fy hp
  obtain ⟨fe, ee⟩ := mulE_err b fx fy hF hp
  have t := abs_add_le (val (x * y) - val x * val y) (val x * val y)
  rw [sub_add_cancel] at t
  have t2 := abs_add_le (val (mulE b x y (x * y)) - (val x * val y - val (x * y))) (-(val (x * y) - val x * val y))
  rw [abs_neg, show val (mulE b x y (x * y)) - (val x * val y - val (x * y)) + -(val (x * y) - val x * val y) = val (mulE b x y (x * y)) by ring] at t2
  refine ⟨fp, fe, ?_, ?_, ?_⟩
  · show |val (x * y)| ≤ _
    linarith only [t, ep, h]
  · show |val (mulE b x y (x * y))| ≤ _
    have : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 300 ≤ 1 / 2 ^ 299 := by norm_num
    linarith only [t2, ee, ep, h, this]
  · refine le_trans (le_of_eq ?_) ee
    congr 1; show val (x * y) + val (mulE b x y (x * y)) - _ = _; ring

private theorem small_fit (hx : |val x| ≤ A) (hy : |val y| ≤ B) (hA : A ≤ 2 ^ 64) (hB : B ≤ 2 ^ 64) : Fit x y ∧ |val x * val y| ≤ 2 ^ 1000 :=
  ⟨.inl ⟨hx.trans hA, hy.trans hB⟩, (mul_le' (hx.trans hA) (hy.trans hB)).trans (by norm_num)⟩

theorem prd_err (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ A) (hy : |val y| ≤ B) (hA : A ≤ 2 ^ 64) (hB : B ≤ 2 ^ 64) :
    Pb (prdD b x y) (val x * val y) (A * B + A * B / 2 ^ 53 + 1 / 2 ^ 1000) (A * B / 2 ^ 53 + 1 / 2 ^ 299) (1 / 2 ^ 300) :=
  prd_err' b fx fy hx hy (small_fit hx hy hA hB).1 (small_fit hx hy hA hB).2

/-- One operation that is not exact, from bounds of its result. -/
private theorem err1 {r z M : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z| ≤ M) :
    |r - z| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 ∧ |r| ≤ M + M / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have t := abs_add_le (r - z) z
  rw [sub_add_cancel] at t
  constructor <;> linarith only [h, hz, t]

theorem tri3 {a c d A C D : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) (h3 : |d| ≤ D) : |a + c + d| ≤ A + C + D :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

theorem tri2 {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- A pair by a double. -/
theorem Pb.mds' (b : Bool) (hp : Pb p X H L e) (fy : Fin64 y) (hy : |val y| ≤ B) (hF : Fit p.1 y) (hP : |val p.1 * val y| ≤ 2 ^ 1000)
    (b2 : H * B ≤ 2 ^ 1001) (b1 : L * B ≤ 2 ^ 990) :
    Pb (mdsD b p y) (X * val y) (H * B + H * B / 2 ^ 53 + 1 / 2 ^ 1000) ((H * B / 2 ^ 53 + L * B) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 290)
      (e * B + (H * B / 2 ^ 53 + 3 * (L * B)) / 2 ^ 53 + 1 / 2 ^ 290) := by
  have w := prd_err' b hp.fh fy hp.h hy hF hP
  have B0 := (abs_nonneg _).trans hy
  have L0 := (abs_nonneg _).trans hp.l
  have H0 := (abs_nonneg _).trans hp.h
  have m1 := mul_le' hp.l hy
  obtain ⟨f1, -, e1⟩ := op_mul hp.fl fy (m1.trans (b1.trans (by norm_num)))
  obtain ⟨e1, n1⟩ := err1 e1 m1
  have LB := mul_nonneg L0 B0
  have HB := mul_nonneg H0 B0
  have q0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 := by norm_num
  have q1 : (1 : ℝ) / 2 ^ 299 ≤ 1 := by norm_num
  have m2 := tri2 w.l n1
  obtain ⟨f2, -, e2⟩ := op_add w.fl f1 (m2.trans (by
    have : (2 : ℝ) ^ 990 * 8 + 8 + 2 ^ 1001 / 2 ^ 53 ≤ 2 ^ 1000 := by norm_num
    linarith only [b1, b2, LB, HB, this, q0, q1]))
  obtain ⟨e2, n2⟩ := err1 e2 m2
  have q2 : (1 : ℝ) / 2 ^ 300 + 8 * (1 / 2 ^ 299) ≤ 1 / 2 ^ 290 := by norm_num
  have q3 : (0 : ℝ) < 1 / 2 ^ 299 := by positivity
  refine ⟨w.fh, f2, w.h, n2.trans ?_, ?_⟩
  · linarith only [LB, HB, q0, q2, q3, show (0 : ℝ) < 1 / 2 ^ 300 by positivity]
  · have t := tri3 (tri3 e2 e1 w.e) (mul_le' hp.e hy) (abs_zero.le : |(0 : ℝ)| ≤ 0)
    refine le_trans (le_of_eq ?_) (t.trans ?_)
    · congr 1; show val (p.1 * y) + val (mulE b p.1 y (p.1 * y) + p.2 * y) - _ = _; simp only [prdD]; ring
    · linarith only [LB, HB, q0, q2, q3]

theorem Pb.mds (b : Bool) (hp : Pb p X H L e) (fy : Fin64 y) (hy : |val y| ≤ B) (hH : H ≤ 2 ^ 64) (hL : L ≤ 2 ^ 64) (hB : B ≤ 2 ^ 64) :
    Pb (mdsD b p y) (X * val y) (H * B + H * B / 2 ^ 53 + 1 / 2 ^ 1000) ((H * B / 2 ^ 53 + L * B) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 290)
      (e * B + (H * B / 2 ^ 53 + 3 * (L * B)) / 2 ^ 53 + 1 / 2 ^ 290) :=
  have B0 := (abs_nonneg _).trans hy
  hp.mds' b fy hy (small_fit hp.h hy hH hB).1 (small_fit hp.h hy hH hB).2 ((mul_le_mul hH hB B0 (by positivity)).trans (by norm_num))
    ((mul_le_mul hL hB B0 (by positivity)).trans (by norm_num))

/-- The product of two pairs; the constant matters for a pair with a second word far above the last place of the first. -/
theorem Pb.mdd2 (b : Bool) (hp : Pb p X H L e) (hq : Pb q Y H' L' e') (hF : Fit p.1 q.1) (hP : |val p.1 * val q.1| ≤ 2 ^ 1000)
    (b3 : H * H' ≤ 2 ^ 1001) (b1 : H * L' ≤ 2 ^ 990) (b2 : L * H' ≤ 2 ^ 990) :
    Pb (pmul b p q) (X * Y) (H * H' + H * H' / 2 ^ 53 + 1 / 2 ^ 1000) ((H * H' / 2 ^ 53 + (H * L' + L * H')) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 290)
      (e * (H' + L') + (H + L + e) * e' + L * L' + (H * H' / 2 ^ 53 + (3 + 1 / 2 ^ 40) * (H * L' + L * H')) / 2 ^ 53 + 1 / 2 ^ 290) := by
  have w := prd_err' b hp.fh hq.fh hp.h hq.h hF hP
  have L0 := (abs_nonneg _).trans hp.l
  have H0 := (abs_nonneg _).trans hp.h
  have L0' := (abs_nonneg _).trans hq.l
  have H0' := (abs_nonneg _).trans hq.h
  have m1 := mul_le' hp.h hq.l
  have m2 := mul_le' hp.l hq.h
  have big : (2 : ℝ) ^ 990 * 20 + 20 + 2 ^ 1001 / 2 ^ 53 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f1, -, e1⟩ := op_mul hp.fh hq.fl (m1.trans (b1.trans (by norm_num)))
  obtain ⟨f2, -, e2⟩ := op_mul hp.fl hq.fh (m2.trans (b2.trans (by norm_num)))
  obtain ⟨e1, n1⟩ := err1 e1 m1
  obtain ⟨e2, n2⟩ := err1 e2 m2
  have P1 := mul_nonneg H0 L0'
  have P2 := mul_nonneg L0 H0'
  have P3 := mul_nonneg H0 H0'
  have q0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 := by norm_num
  have q1 : (1 : ℝ) / 2 ^ 299 ≤ 1 := by norm_num
  have m3 := tri2 n1 n2
  obtain ⟨f3, -, e3⟩ := op_add f1 f2 (m3.trans (by linarith only [b1, b2, P1, P2, big, q0, q1]))
  obtain ⟨e3, n3⟩ := err1 e3 m3
  have m4 := tri2 w.l n3
  obtain ⟨f4, -, e4⟩ := op_add w.fl f3 (m4.trans (by linarith only [b1, b2, b3, P1, P2, P3, big, q0, q1]))
  obtain ⟨e4, n4⟩ := err1 e4 m4
  have q2 : (1 : ℝ) / 2 ^ 300 + 20 * (1 / 2 ^ 299) ≤ 1 / 2 ^ 290 := by norm_num
  have q3 : (0 : ℝ) < 1 / 2 ^ 299 := by positivity
  have q4 : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  have q5 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  refine ⟨w.fh, f4, w.h, n4.trans ?_, ?_⟩
  · linarith only [P1, P2, P3, q0, q2, q3, q4, q5]
  · have s1 : |val q.1 + val q.2| ≤ H' + L' := tri2 hq.h hq.l
    have s2 : |X| ≤ H + L + e := by
      have := tri3 hp.h hp.l (by rw [abs_neg]; exact hp.e : |-(val p.1 + val p.2 - X)| ≤ e)
      rwa [show val p.1 + val p.2 + -(val p.1 + val p.2 - X) = X by ring] at this
    have t := tri3 (tri3 (tri3 e4 e3 e2) e1 w.e) (tri2 (mul_le' hp.e s1) (mul_le' s2 hq.e)) (by rw [abs_neg]; exact mul_le' hp.l hq.l : |-(val p.2 * val q.2)| ≤ L * L')
    refine le_trans (le_of_eq ?_) (t.trans ?_)
    · congr 1
      show val (p.1 * q.1) + val (mulE b p.1 q.1 (p.1 * q.1) + (p.1 * q.2 + p.2 * q.1)) - _ = _
      simp only [prdD]; ring
    · linarith only [P1, P2, P3, q0, q2, q3, q4, q5]

/-- The product of two pairs. -/
theorem Pb.mdd' (b : Bool) (hp : Pb p X H L e) (hq : Pb q Y H' L' e') (hF : Fit p.1 q.1) (hP : |val p.1 * val q.1| ≤ 2 ^ 1000)
    (b3 : H * H' ≤ 2 ^ 1001) (b1 : H * L' ≤ 2 ^ 990) (b2 : L * H' ≤ 2 ^ 990) :
    Pb (pmul b p q) (X * Y) (H * H' + H * H' / 2 ^ 53 + 1 / 2 ^ 1000) ((H * H' / 2 ^ 53 + (H * L' + L * H')) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 290)
      (e * (H' + L') + (H + L + e) * e' + L * L' + (H * H' / 2 ^ 53 + 4 * (H * L' + L * H')) / 2 ^ 53 + 1 / 2 ^ 290) :=
  (hp.mdd2 b hq hF hP b3 b1 b2).mono le_rfl le_rfl (by
    have P1 := mul_nonneg ((abs_nonneg _).trans hp.h) ((abs_nonneg _).trans hq.l)
    have P2 := mul_nonneg ((abs_nonneg _).trans hp.l) ((abs_nonneg _).trans hq.h)
    linarith only [P1, P2])

theorem Pb.mdd (b : Bool) (hp : Pb p X H L e) (hq : Pb q Y H' L' e') (hH : H ≤ 2 ^ 64) (hL : L ≤ 2 ^ 64) (hH' : H' ≤ 2 ^ 64) (hL' : L' ≤ 2 ^ 64) :
    Pb (pmul b p q) (X * Y) (H * H' + H * H' / 2 ^ 53 + 1 / 2 ^ 1000) ((H * H' / 2 ^ 53 + (H * L' + L * H')) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 290)
      (e * (H' + L') + (H + L + e) * e' + L * L' + (H * H' / 2 ^ 53 + 4 * (H * L' + L * H')) / 2 ^ 53 + 1 / 2 ^ 290) :=
  have L0' := (abs_nonneg _).trans hq.l
  have H0' := (abs_nonneg _).trans hq.h
  hp.mdd' b hq (small_fit hp.h hq.h hH hH').1 (small_fit hp.h hq.h hH hH').2 ((mul_le_mul hH hH' H0' (by positivity)).trans (by norm_num))
    ((mul_le_mul hH hL' L0' (by positivity)).trans (by norm_num)) ((mul_le_mul hL hH' H0' (by positivity)).trans (by norm_num))

/-- The sum of two pairs; `S` bounds the sum of the heads. -/
theorem Pb.addP (hp : Pb p X H L e) (hq : Pb q Y H' L' e') (hH : H ≤ 2 ^ 900) (hH' : H' ≤ 2 ^ 900) (hL : L ≤ 2 ^ 900) (hL' : L' ≤ 2 ^ 900)
    (hS : |val p.1 + val q.1| ≤ S) (hS' : S ≤ 2 ^ 900) :
    Pb (padd p q) (X + Y) (S + S / 2 ^ 53 + 1 / 2 ^ 1000) ((S / 2 ^ 53 + (L + L')) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 990)
      (e + e' + (S / 2 ^ 53 + 3 * (L + L')) / 2 ^ 53 + 1 / 2 ^ 990) := by
  have w := two_err hp.fh hq.fh (hp.h.trans hH) (hq.h.trans hH') hS
  have big : (2 : ℝ) ^ 900 * 20 + 20 ≤ 2 ^ 1000 := by norm_num
  have q1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have q2 : 20 * ((1 : ℝ) / 2 ^ 1000) ≤ 1 / 2 ^ 990 := by norm_num
  have q5 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have L0 := (abs_nonneg _).trans hp.l
  have L0' := (abs_nonneg _).trans hq.l
  have S0 := (abs_nonneg _).trans hS
  have m1 := tri2 hp.l hq.l
  obtain ⟨f1, -, e1⟩ := op_add hp.fl hq.fl (m1.trans (by linarith only [hL, hL', L0, L0', big, q1]))
  obtain ⟨e1, n1⟩ := err1 e1 m1
  have m2 := tri2 w.l n1
  obtain ⟨f2, -, e2⟩ := op_add w.fl f1 (m2.trans (by linarith only [hL, hL', hS', S0, L0, L0', big, q1]))
  obtain ⟨e2, n2⟩ := err1 e2 m2
  refine ⟨w.fh, f2, w.h, n2.trans ?_, ?_⟩
  · linarith only [L0, L0', S0, q2, q5]
  · have t := tri3 (tri3 e2 e1 w.e) hp.e hq.e
    refine le_trans (le_of_eq ?_) (t.trans ?_)
    · congr 1; show val (t2s p.1 q.1).1 + val ((t2s p.1 q.1).2 + (p.2 + q.2)) - _ = _; ring
    · linarith only [L0, L0', S0, q2, q5]

end Mathri.Special.BesselN.F64
