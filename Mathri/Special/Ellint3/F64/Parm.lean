/-
The parameters of the binary64 `ellint_3` in pairs (`parm`): `1 - ν`, `1 - k²`, `N = k²/ν` or `ν`, `1 - N`, `N - k²` (`parm_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.Core
public import Mathri.Special.Ellint3.F64.QOk
public import Mathri.Special.Ellint3.F64.Diff
public import Mathri.Special.Ellint3.F64.ParmReal
public import Mathri.Special.CompEllint3.F64.Pair
public import Mathri.Special.F64.EllAccS
public import Mathri.Special.F64.EllInit
import Mathri.Special.CompEllint3.F64.Init
import Mathri.Special.CompEllint3.F64.Num
import Mathri.Special.F64.EllMain
import Mathri.Special.F64.WpMore
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

structure Prm where
  far : Bool
  pole : Bool
  n1 : Pair
  P2 : Pair
  N : Pair
  D : Pair
  q : Pair
  m : Pair

def parm (b : Bool) (k n : Binary64) : Prm :=
  let far := !(decide (-k < n) && !decide (k < n))
  let pole := decide (d64 0x3ff0000000000000 < n)
  let m := pSqD b k
  let q := cSel (decide (k < d64 0x3ff0000000000000)) (pOneSub b k) (d64 0x3360000000000000, d64 0)
  let n1 := cSel (decide (n < d64 0x3ff0000000000000) || pole) (t2s (d64 0x3ff0000000000000) (-n)) (d64 0x3370000000000000, d64 0)
  let nm := pDf n m
  let N := cSel far (pDiv b m (n, d64 0)) (n, d64 0)
  ⟨far, pole, n1, cSel far (pDiv b nm (n, d64 0)) n1, N, cSel far (pMul b N n1) nm, q, m⟩

theorem cSel_t (p q : Pair) : cSel true p q = p := rfl
theorem cSel_f (p q : Pair) : cSel false p q = q := rfl

variable {k n : Binary64}

/-- `k²`, exactly. -/
theorem sq_pair (b : Bool) (fk : Fin64 k) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1) :
    Fin64 (pSqD b k).1 ∧ Fin64 (pSqD b k).2 ∧ val (pSqD b k).1 + val (pSqD b k).2 = val k ^ 2 ∧ 0 < val (pSqD b k).1 ∧ val (pSqD b k).1 ≤ 1 ∧
      |val (pSqD b k).2| ≤ 1 / 2 ^ 53 * val (pSqD b k).1 := by
  have p : 0 < val k := lt_of_lt_of_le (by positivity) k0
  rcases k1.lt_or_eq with h | h
  · obtain ⟨f1, f2, e, l, E, -, h1, -, h2⟩ := msq_ok b fk (le_trans (by norm_num) k0) h
    refine ⟨f1, f2, e, lt_of_lt_of_le (by positivity) h1, l.trans h.le, h2.trans ?_⟩
    rw [zpow_sub₀ (by norm_num), show ((2 : ℝ) ^ (53 : ℤ)) = 2 ^ 53 by norm_num]
    linarith only [h1]
  · have z1 : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have z2 : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have z3 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    obtain ⟨f1, f2, e⟩ := mulE_exact b fk fk (by rw [h, abs_one]; exact z1) (by rw [h, abs_one]; exact z3) (by rw [h, abs_one]; exact z1) (by rw [h, abs_one]; exact z2)
    have v : val (k * k) = 1 := by
      rw [mul_val f1, h, mul_one]
      refine roundAt_of_onGrid ?_
      simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
    rw [v, h] at e
    refine ⟨f1, f2, ?_, by change 0 < val (k * k); rw [v]; norm_num, v.le, ?_⟩
    · change val (k * k) + val (mulE b k k (k * k)) = _; rw [e, v, h]; norm_num
    · change |val (mulE b k k (k * k))| ≤ 1 / 2 ^ 53 * val (k * k); rw [e, v]; norm_num

/-- `ν - k²` is 0 or not small. -/
theorem nm_lo (fk : Fin64 k) (fn : Fin64 n) (k0 : 1 / 2 ^ 40 ≤ val k) (n0 : 1 / 2 ^ 80 ≤ |val n|) : val n - val k ^ 2 = 0 ∨ 1 / 2 ^ 184 ≤ |val n - val k ^ 2| := by
  obtain ⟨z, hz⟩ := exists_int_of_le (onGrid_val fk) (-40) (by rw [zpow_neg, ← one_div]; exact_mod_cast k0.trans (le_abs_self _))
  obtain ⟨w, hw⟩ := exists_int_of_le (onGrid_val fn) (-80) (by rw [zpow_neg, ← one_div]; exact_mod_cast n0)
  have e : val n - val k ^ 2 = ((w * 2 ^ 52 - z ^ 2 : ℤ) : ℝ) * (1 / 2 ^ 184) := by
    rw [hz, hw]; push_cast; norm_num; ring
  rw [e]
  by_cases h : w * 2 ^ 52 - z ^ 2 = 0
  · left; rw [h]; simp
  · right
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 184 by positivity)]
    have : (1 : ℝ) ≤ |((w * 2 ^ 52 - z ^ 2 : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    exact le_mul_of_one_le_left (by positivity) this

/-- The numbers of the doubles. -/
theorem prl (fk : Fin64 k) (fn : Fin64 n) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1) (n0 : 1 / 2 ^ 80 ≤ |val n|) (n1 : |val n| ≤ 2 ^ 251) :
    PRl (val k) (val n) (me k) (νe n) := by
  have p : 0 < val k := lt_of_lt_of_le (by positivity) k0
  refine ⟨k0, n0, n1, ?_, ?_, fun h => lt_one_le fn h⟩
  · unfold me
    rcases k1.lt_or_eq with h | h
    · right; rw [ite_eq_right h.ne]
      have := lt_one_le fk (by rw [abs_of_pos p]; exact h)
      rw [abs_of_pos p] at this; exact ⟨this, rfl⟩
    · left; rw [ite_eq_left h]; exact ⟨h, rfl⟩
  · unfold νe
    rcases lt_trichotomy (val n) 1 with h | h | h
    · right; rw [ite_eq_right h.ne]
      refine ⟨.inl ?_, rfl⟩
      by_cases g : |val n| < 1
      · exact (le_abs_self _).trans (lt_one_le fn g)
      · have := (not_lt.1 g)
        rcases abs_cases (val n) with ⟨a, -⟩ | ⟨a, -⟩
        · linarith only [a, this, h]
        · linarith only [a, this, (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1)]
    · left; rw [ite_eq_left h]; exact ⟨h, rfl⟩
    · right; rw [ite_eq_right h.ne']
      refine ⟨.inr ?_, rfl⟩
      obtain ⟨z, hz⟩ := exists_int_of_le (onGrid_val fn) 0 (by rw [zpow_zero]; exact h.le.trans (le_abs_self _))
      rw [show (0 : ℤ) - 52 = -52 by norm_num, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num] at hz
      have a : ((2 ^ 52 : ℤ) : ℝ) < z := by rw [hz] at h; push_cast; norm_num at h ⊢; linarith only [h]
      have a : (2 ^ 52 : ℤ) + 1 ≤ z := by exact_mod_cast a
      have a : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ z := by exact_mod_cast a
      rw [hz]; push_cast at a; norm_num at a ⊢; linarith only [a]

section
variable {m ν' : ℝ}

private theorem wm_ok (b : Bool) (fk : Fin64 k) (R : PRl (val k) (val n) m ν') : Wp 2 (9 / 8) 82 (pSqD b k) m := by
  obtain ⟨f1, f2, e, p, l1, l2⟩ := sq_pair b fk R.k0 R.k_hi
  have a := abs_le.1 l2
  have K0 : 0 < val k ^ 2 := by rw [← e]; linarith only [a.1, p]
  have K1 : 1 / 2 ^ 80 ≤ val k ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) R.k0 2)
  have K2 : val k ^ 2 ≤ 1 := pow_le_one₀ (le_trans (by positivity) R.k0) R.k_hi
  have aK := abs_of_pos K0
  have w : Wp 0 (17 / 16) 81 (pSqD b k) (val k ^ 2) := ⟨f1, f2, .inr (by rw [aK]; exact le_trans (by norm_num) K1), by rw [aK]; exact K2.trans (by norm_num),
    by rw [aK, ← e]; linarith only [a.1, l2, p], by rw [e]; simp⟩
  refine (w.tr (X := m) (j := 1) ?_ (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num) (by norm_num)
  rcases R.k1 with ⟨h, g⟩ | ⟨-, g⟩
  · rw [h, g, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · rw [g, sub_self, abs_zero]; positivity

private theorem wq_ok (b : Bool) (fk : Fin64 k) (R : PRl (val k) (val n) m ν') :
    Wp 2 (9 / 8) 202 (cSel (decide (k < d64 0x3ff0000000000000)) (pOneSub b k) (d64 0x3360000000000000, d64 0)) (1 - m) := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  rcases R.k1 with ⟨h, g⟩ | ⟨h, g⟩
  · rw [decide_eq_false (by rw [lt_iff fk fo, vo, h]; exact lt_irrefl _), cSel_f]
    have t := of_decodes (w := 0x3360000000000000) (q := 1 / 2 ^ 201) (by decide +kernel)
    have v : val (d64 0x3360000000000000) = 1 - m := by rw [t.2, g]; push_cast; ring
    have := wp_dbl (n := 202) t.1 (by rw [v, g, sub_sub_cancel, abs_of_pos (by positivity)]; norm_num) (by rw [v, g, sub_sub_cancel, abs_of_pos (by positivity)]; norm_num)
    rw [v] at this
    exact this.mono (by norm_num) (by norm_num) le_rfl
  · have k1 : val k < 1 := h.trans_lt (by norm_num)
    rw [decide_eq_true (by rw [lt_iff fk fo, vo]; exact k1), cSel_t, g]
    exact ((oneSub_pr b fk (le_trans (by positivity) R.k0) k1).wp (by norm_num)).mono le_rfl le_rfl (by norm_num)

private theorem w1_ok (fn : Fin64 n) (R : PRl (val k) (val n) m ν') :
    Wp 0 2 252 (cSel (decide (n < d64 0x3ff0000000000000) || decide (d64 0x3ff0000000000000 < n)) (t2s (d64 0x3ff0000000000000) (-n)) (d64 0x3370000000000000, d64 0)) (1 - ν') := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  rcases R.v1 with ⟨h, g⟩ | ⟨h, g⟩
  · rw [decide_eq_false (by rw [lt_iff fn fo, vo, h]; exact lt_irrefl _), decide_eq_false (by rw [lt_iff fo fn, vo, h]; exact lt_irrefl _), Bool.or_self, cSel_f]
    have t := of_decodes (w := 0x3370000000000000) (q := 1 / 2 ^ 200) (by decide +kernel)
    have v : val (d64 0x3370000000000000) = 1 - ν' := by rw [t.2, g]; push_cast; ring
    have := wp_dbl (n := 252) t.1 (by rw [v, g, sub_sub_cancel, abs_of_pos (by positivity)]; norm_num) (by rw [v, g, sub_sub_cancel, abs_of_pos (by positivity)]; norm_num)
    rw [v] at this
    exact this.mono le_rfl (by norm_num) le_rfl
  · have c : (decide (n < d64 0x3ff0000000000000) || decide (d64 0x3ff0000000000000 < n)) = true := by
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, lt_iff fn fo, lt_iff fo fn, vo]
      exact h.imp (fun h => h.trans_lt (by norm_num)) fun h => lt_of_lt_of_le (by norm_num) h
    rw [c, cSel_t, g]
    have lo : 1 / 2 ^ 53 ≤ |1 - val n| := by
      rcases h with h | h
      · exact le_trans (by linarith only [h]) (le_abs_self _)
      · refine le_trans ?_ (neg_le_abs _); norm_num at h ⊢; linarith only [h]
    have hi : |1 - val n| ≤ 2 ^ 252 := by
      have := abs_sub 1 (val n)
      rw [abs_one] at this
      linarith only [this, R.n1, (by norm_num : (2 : ℝ) ^ 251 + 1 ≤ 2 ^ 252)]
    obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fo (neg_fin fn) (by rw [vo, abs_one]; norm_num) (by rw [val_neg fn, abs_neg]; exact R.n1.trans (by norm_num))
    rw [vo, val_neg fn, ← sub_eq_add_neg] at v1 v2
    have r := rerr (1 - val n)
    rw [← v1] at r
    refine ⟨f1, f2, .inr (le_trans (by norm_num) lo), hi, ?_, by rw [v2]; simp⟩
    rw [show val (t2s (d64 0x3ff0000000000000) (-n)).2 = -(val (t2s (d64 0x3ff0000000000000) (-n)).1 - (1 - val n)) by linarith only [v2], abs_neg]
    linarith only [r, lo, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 53))]

private theorem wn_ok (fn : Fin64 n) (R : PRl (val k) (val n) m ν') : Wp 2 (1 / 8) 253 (n, d64 0) ν' := by
  have w := wp_dbl (n := 252) fn (le_trans (by norm_num) R.n0) (R.n1.trans (by norm_num))
  refine (w.tr (X := ν') (j := 1) ?_ (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)).mono (by norm_num) (by norm_num) le_rfl
  rcases R.v1 with ⟨h, g⟩ | ⟨-, g⟩
  · rw [h, g, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · rw [g, sub_self, abs_zero]; positivity

private theorem wV_ok (b : Bool) (fk : Fin64 k) (fn : Fin64 n) (R : PRl (val k) (val n) m ν') :
    (val k = 1 ∧ val n = 1 → Z64 (pDf n (pSqD b k)).1 ∧ Z64 (pDf n (pSqD b k)).2) ∧
      (¬(val k = 1 ∧ val n = 1) → Wp 18 (17 / 8) 253 (pDf n (pSqD b k)) (ν' - m) ∧ (ν' - m = 0 ∨ 1 / 2 ^ 185 ≤ |ν' - m|)) := by
  obtain ⟨f1, f2, e, p, l1, l2⟩ := sq_pair b fk R.k0 R.k_hi
  have lo := nm_lo fk fn R.k0 R.n0
  have K0 := sq_nonneg (val k)
  have K2 : val k ^ 2 ≤ 1 := pow_le_one₀ (le_trans (by positivity) R.k0) R.k_hi
  have hi : |val n - val k ^ 2| ≤ 2 ^ 252 := by
    have := abs_sub (val n) (val k ^ 2)
    rw [abs_of_nonneg K0] at this
    linarith only [this, R.n1, K2, (by norm_num : (2 : ℝ) ^ 251 + 1 ≤ 2 ^ 252)]
  have w := pDf_ok fn f1 f2 (R.n1.trans (by norm_num)) p l1 l2 (V := val n - val k ^ 2) (by rw [e]) (n := 252) (by norm_num)
    (lo.imp_right fun h => le_trans (by norm_num) h) hi
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · rw [h1, h2, one_pow, sub_self] at w
    exact ⟨⟨w.fh, w.zero.1⟩, ⟨w.fl, w.zero.2⟩⟩
  have d : |val n - val k ^ 2 - (ν' - m)| ≤ 1 / 2 ^ 100 * |ν' - m| ∧ (ν' - m = 0 ∨ 1 / 2 ^ 185 ≤ |ν' - m|) := by
    rcases R.k1 with ⟨h1, g1⟩ | ⟨h1, g1⟩ <;> rcases R.v1 with ⟨h2, g2⟩ | ⟨h2, g2⟩
    · exact absurd ⟨h1, h2⟩ h
    · have a : 1 / 2 ^ 54 ≤ |ν' - m| := by
        rw [g1, g2]
        rcases h2 with h | h
        · refine le_trans ?_ (neg_le_abs _); norm_num at h ⊢; linarith only [h]
        · refine le_trans ?_ (le_abs_self _); norm_num at h ⊢; linarith only [h]
      refine ⟨?_, .inr (le_trans (by norm_num) a)⟩
      rw [show val n - val k ^ 2 - (ν' - m) = -(1 / 2 ^ 201) by rw [g1, g2, h1]; ring, abs_neg, abs_of_pos (by positivity)]
      norm_num at a ⊢; linarith only [a]
    · have q := pow_le_pow_left₀ (le_trans (by positivity) R.k0) h1 2
      have a : 1 / 2 ^ 54 ≤ |ν' - m| := by
        rw [g1, g2]
        refine le_trans ?_ (le_abs_self _); norm_num at q ⊢; linarith only [q]
      refine ⟨?_, .inr (le_trans (by norm_num) a)⟩
      rw [show val n - val k ^ 2 - (ν' - m) = 1 / 2 ^ 200 by rw [g1, g2, h2]; ring, abs_of_pos (by positivity)]
      norm_num at a ⊢; linarith only [a]
    · rw [g1, g2, sub_self, abs_zero]
      exact ⟨by positivity, lo.imp_right fun h => le_trans (by norm_num) h⟩
  exact ⟨(w.tr (j := 1) d.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) (by norm_num) le_rfl, d.2⟩

theorem parm_ok (b : Bool) (fk : Fin64 k) (fn : Fin64 n) (R : PRl (val k) (val n) m ν') :
    (parm b k n).pole = decide (1 < val n) ∧ Wp 0 2 252 (parm b k n).n1 (1 - ν') ∧
      ∃ N, POk (2 ^ 20) N m (parm b k n).N (parm b k n).P2 (parm b k n).q (parm b k n).m (parm b k n).D ∧
        ((parm b k n).far = true ∧ (val n ≤ -val k ∨ val k < val n) ∧ N = m / ν' ∨ (parm b k n).far = false ∧ (-val k < val n ∧ val n ≤ val k) ∧ N = ν') := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  have wm := wm_ok b fk R
  have wq := wq_ok b fk R
  have w1 := w1_ok fn R
  have wn := wn_ok fn R
  obtain ⟨z, wV⟩ := wV_ok b fk fn R
  have m0 := R.m_lo
  have m1 := R.m_hi
  have mp : 0 < m := lt_of_lt_of_le (by positivity) m0
  have m1' : m < 1 := m1.trans_lt (by norm_num)
  refine ⟨by unfold parm; rw [decide_eq_decide, lt_iff fo fn, vo], w1, ?_⟩
  have hf : (parm b k n).far = !(decide (-val k < val n) && !decide (val k < val n)) := by
    show (!(decide (-k < n) && !decide (k < n))) = _
    simp only [lt_iff (neg_fin fk) fn, lt_iff fk fn, val_neg fk]
  by_cases hc : -val k < val n ∧ val n ≤ val k
  · have ff : (parm b k n).far = false := by rw [hf]; simp [hc.1, hc.2]
    have e : (!(decide (-k < n) && !decide (k < n))) = false := ff
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := R.near hc.1 hc.2
    refine ⟨ν', ⟨a1, a2, a3, a4, m1', ?_, ?_, wq.mono (by norm_num) (by norm_num) le_rfl, wm.mono (by norm_num) le_rfl le_rfl, ?_⟩, .inr ⟨ff, hc, rfl⟩⟩
    · simp only [parm, e, cSel_f]; exact wn.mono (by norm_num) (by norm_num) (by norm_num)
    · simp only [parm, e, cSel_f]
      refine (w1.mono (k' := 2 ^ 20) (l' := 7) (by norm_num) (by norm_num) le_rfl).size (.inr ?_) ?_
      · rw [abs_of_pos (by linarith only [a2])]
        rcases R.v1 with ⟨-, g⟩ | ⟨g, h⟩
        · rw [g]; norm_num
        · refine le_trans (by norm_num) (a6 ?_)
          rcases g with g | g
          · exact (g.trans_lt (by norm_num)).ne
          · exact (lt_of_lt_of_le (by norm_num) g).ne'
      · rw [abs_of_pos (by linarith only [a2])]; exact (show 1 - ν' ≤ 2 by linarith only [a3]).trans (by norm_num)
    · simp only [parm, e, cSel_f]
      by_cases h1 : val n = 1
      · have k1 : val k = 1 := le_antisymm R.k_hi (by rw [← h1]; exact hc.2)
        right
        refine ⟨(z ⟨k1, h1⟩).1, (z ⟨k1, h1⟩).2, ?_⟩
        rcases R.v1 with ⟨-, g⟩ | ⟨g, -⟩
        · rcases R.k1 with ⟨-, g'⟩ | ⟨g', -⟩
          · rw [g, g']; norm_num
          · exfalso; rw [k1] at g'; norm_num at g'
        · exfalso; rw [h1] at g; norm_num at g
      · obtain ⟨w, l⟩ := wV fun h => h1 h.2
        have q := a6 h1
        refine .inl ⟨w.mono (by norm_num) (by norm_num) (by norm_num), l.imp (fun h => sub_eq_zero.1 h) fun h => ?_, q⟩
        rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 - ν' by linarith only [a2])]
        have := mul_le_mul (mul_le_mul R.v_lo q (by positivity) (abs_nonneg _)) h (by positivity) (by have := abs_nonneg ν'; have : 0 < 1 - ν' := by linarith only [a2]
                                                                                                      positivity)
        exact le_trans (by norm_num) this
  · have hc' : val n ≤ -val k ∨ val k < val n := by
      rw [not_and_or, not_lt, not_le] at hc; exact hc
    have ff : (parm b k n).far = true := by
      rw [hf]
      rcases hc' with h | h
      · simp [not_lt.2 h]
      · simp [h]
    have e : (!(decide (-k < n) && !decide (k < n))) = true := ff
    obtain ⟨n0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := R.far hc'
    have h1 : ¬(val k = 1 ∧ val n = 1) := fun h => by
      rcases hc' with g | g <;> rw [h.1, h.2] at g <;> norm_num at g
    obtain ⟨w, -⟩ := wV h1
    have eP : (ν' - m) / ν' = 1 - m / ν' := by rw [sub_div, div_self n0]
    have g0 : 0 < 1 - m / ν' := by linarith only [a2]
    have s1 : |1 - m / ν'| ≤ 2 := by rw [abs_of_pos g0]; linarith only [a3]
    have wN := wm.divc (c := 331) b wn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) mp.ne' n0
      (by rw [← div_eq_mul_inv]; exact a5) (by rw [← div_eq_mul_inv]; exact a6.trans (by norm_num))
    have wP := w.divc (c := 201) b wn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h => by rw [h, zero_div] at eP; linarith only [eP, g0]) n0
      (by rw [← div_eq_mul_inv, eP, abs_of_pos g0]; exact le_trans (by norm_num) a7) (by rw [← div_eq_mul_inv, eP]; exact s1.trans (by norm_num))
    rw [eP] at wP
    refine ⟨m / ν', ⟨a1, a2, a3, a4, m1', ?_, ?_, wq.mono (by norm_num) (by norm_num) le_rfl, wm.mono (by norm_num) le_rfl le_rfl, .inl ⟨?_, .inr a8, a7⟩⟩, .inl ⟨ff, hc', rfl⟩⟩
    · simp only [parm, e, cSel_t]; exact wN.mono (by norm_num) (by norm_num) (by norm_num)
    · simp only [parm, e, cSel_t]; exact wP.mono (by norm_num) (by norm_num) le_rfl
    · simp only [parm, e, cSel_t]
      have y0 : 1 - ν' ≠ 0 := fun h => by
        rw [a9, h, mul_zero, mul_zero, abs_zero] at a8; exact absurd a8 (by norm_num)
      have t := wN.mul b w1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => (h.elim a1 y0).elim)
      rw [← a9] at t
      refine (t.mono (by norm_num) (by norm_num) le_rfl).size (.inr ?_) ?_
      · rw [abs_mul, abs_mul] at a8
        have u := mul_le_mul_of_nonneg_right (mul_le_mul a6 s1 (abs_nonneg _) zero_le_one) (abs_nonneg (m / ν' - m))
        norm_num at a8 u ⊢; linarith only [a8, u]
      · have := abs_sub (m / ν') m
        rw [abs_of_pos mp] at this
        exact (show |m / ν' - m| ≤ 2 by linarith only [this, a6, m1']).trans (by norm_num)
end

end Mathri.Special.Ellint3.F64
