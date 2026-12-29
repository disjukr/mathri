/-
Pairs that may be tiny: `KT k l t p X` is `Wp`, or `|X| ≤ 2^-t` and the pair is as small. For `K = N(1 - N)(N - m)σ³` of the
halvings of `Mathri.Special.Ellint3.F64.Halv`, which is 0 at `N = m` and of which only `e = K/d²` matters, against 1
(`KT.rmul`, `KT.near`).
-/
module

public import Mathri.Special.F64.WpMul
import Mathri.F64.DekkerS
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A pair near `X`, or a tiny one for a tiny `X`. -/
def KT (k l : ℝ) (t : ℕ) (p : Pair) (X : ℝ) : Prop :=
  Wp k l t p X ∨ (Fin64 p.1 ∧ Fin64 p.2 ∧ |X| ≤ 1 / 2 ^ t ∧ |val p.1| ≤ 2 / 2 ^ t ∧ |val p.2| ≤ 2 / 2 ^ t)

variable {k j l i : ℝ} {t n : ℕ} {p q : Pair} {X Y : ℝ}

/-- A pair of a wide range. -/
theorem KT.of_wp (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hX : |X| ≤ 2 ^ t) : KT k l t p X := by
  by_cases c : |X| ≤ 1 / 2 ^ t
  · obtain ⟨a, -⟩ := h.head_size hk hl
    have b := h.ln.trans (mul_le_mul_of_nonneg_right (wp_cap hl) (abs_nonneg X))
    have := abs_nonneg X
    have e : (2 : ℝ) / 2 ^ t = 2 * (1 / 2 ^ t) := by ring
    exact .inr ⟨h.fh, h.fl, c, by rw [e]; linarith only [a, c, this], by rw [e]; linarith only [b, c, this]⟩
  · exact .inl (h.size (.inr (not_le.1 c).le) hX)

theorem KT.fin (h : KT k l t p X) : Fin64 p.1 ∧ Fin64 p.2 := h.elim (fun h => ⟨h.fh, h.fl⟩) fun h => ⟨h.1, h.2.1⟩

theorem KT.mono (h : KT k l t p X) (hk : k ≤ j) (hl : l ≤ i) : KT j i t p X := h.imp_left fun h => h.mono hk hl le_rfl

/-- What the pair is worth, absolutely. -/
theorem KT.near (h : KT k l t p X) (k0 : 0 ≤ k) (l0 : 0 ≤ l) :
    |val p.1 + val p.2 - X| ≤ k / 2 ^ 100 * |X| + 5 / 2 ^ t ∧ |val p.2| ≤ l / 2 ^ 53 * |X| + 2 / 2 ^ t ∧
      |val p.1 - X| ≤ (l / 2 ^ 53 + k / 2 ^ 100) * |X| + 3 / 2 ^ t := by
  rcases h with h | ⟨-, -, a, b, c⟩
  · have T : (0 : ℝ) ≤ 1 / 2 ^ t := by positivity
    refine ⟨h.err.trans ?_, h.ln.trans ?_, h.head_err.trans ?_⟩ <;> linarith only [T, (by ring : (5 : ℝ) / 2 ^ t = 5 * (1 / 2 ^ t)),
      (by ring : (2 : ℝ) / 2 ^ t = 2 * (1 / 2 ^ t)), (by ring : (3 : ℝ) / 2 ^ t = 3 * (1 / 2 ^ t))]
  · have p1 : 0 ≤ k / 2 ^ 100 * |X| := by positivity
    have p2 : 0 ≤ l / 2 ^ 53 * |X| := by positivity
    have r : (5 : ℝ) / 2 ^ t = 5 * (1 / 2 ^ t) := by ring
    have r2 : (3 : ℝ) / 2 ^ t = 3 * (1 / 2 ^ t) := by ring
    have r3 : (2 : ℝ) / 2 ^ t = 2 * (1 / 2 ^ t) := by ring
    rw [r3] at b c
    have a1 := abs_sub (val p.1 + val p.2) X
    have a2 := abs_add_le (val p.1) (val p.2)
    have a3 := abs_sub (val p.1) X
    refine ⟨?_, ?_, ?_⟩
    · rw [r]; linarith only [a1, a2, a, b, c, p1]
    · rw [r3]; linarith only [c, p2]
    · rw [r2, add_mul]; linarith only [a3, a, b, p1, p2]

/-- A product of a tiny number. -/
private theorem tiny_mul (b : Bool) (f1 : Fin64 p.1) (f2 : Fin64 p.2) (g1 : Fin64 q.1) (g2 : Fin64 q.2) {a R M : ℝ} (ha : a ≤ 1)
    (hR : R ≤ 2 ^ 62) (hM : M = a * R)
    (h1 : |val p.1| ≤ a) (h2 : |val p.2| ≤ a) (h3 : |val q.1| ≤ 2 * R) (h4 : |val q.2| ≤ R) (T : 1 / 2 ^ 290 ≤ M) (hM1 : M ≤ 1) :
    Fin64 (rMul b p q).1 ∧ Fin64 (rMul b p q).2 ∧ |val (rMul b p q).1| ≤ 4 * M ∧ |val (rMul b p q).2| ≤ 4 * M := by
  have M0 : 0 ≤ M := le_trans (by positivity) T
  have m1 : |val p.1 * val q.1| ≤ 2 * M := (wp_bmul h1 h3).trans (by rw [hM]; linarith only)
  have m2 : |val p.1 * val q.2| ≤ M := (wp_bmul h1 h4).trans hM.ge
  have m3 : |val p.2 * val q.1| ≤ 2 * M := (wp_bmul h2 h3).trans (by rw [hM]; linarith only)
  have B : (100 : ℝ) ≤ 2 ^ 100 := by norm_num
  have B1 : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have e1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 99 * M := by linarith only [T, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 99 * (1 / 2 ^ 290))]
  have e300 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 10 * M := by linarith only [T, (by norm_num : (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 10 * (1 / 2 ^ 290))]
  obtain ⟨u1, u2, u3, u4⟩ := mulE_near b f1 g1 (h1.trans (ha.trans (by norm_num))) (h3.trans (by linarith only [hR, (by norm_num : (2 : ℝ) * 2 ^ 62 ≤ 2 ^ 64)])) (m1.trans (by linarith only [hM1, B, (by norm_num : (100 : ℝ) ≤ 2 ^ 64)]))
  obtain ⟨w1, -, w3⟩ := op_mul f2 g1 (m3.trans (by linarith only [hM1, B1]))
  have w4 : |val (p.2 * q.1)| ≤ 3 * M := by
    have := abs_add_le (val (p.2 * q.1) - val p.2 * val q.1) (val p.2 * val q.1)
    rw [sub_add_cancel] at this
    linarith only [this, w3, m3, e1000, M0]
  have W : ∃ v, Fin64 v ∧ v = pFm b p.1 q.2 (p.2 * q.1) ∧ |val v| ≤ 31 / 10 * M := by
    obtain ⟨x1, x2⟩ := pFm_spec b f1 g2 w1 (M := 3 * M) (m2.trans (by linarith only [M0])) w4 (by linarith only [hM1, B])
    refine ⟨_, x1, rfl, ?_⟩
    have := abs_add_le (val (pFm b p.1 q.2 (p.2 * q.1)) - (val p.1 * val q.2 + val (p.2 * q.1))) (val p.1 * val q.2 + val (p.2 * q.1))
    have t2 := abs_add_le (val p.1 * val q.2) (val (p.2 * q.1))
    have t3 := abs_add_le (val (p.2 * q.1) - val p.2 * val q.1) (val p.2 * val q.1)
    rw [sub_add_cancel] at this t3
    linarith only [this, t2, t3, x2, m2, m3, w3, e1000, M0]
  obtain ⟨v, x1, rfl, x2⟩ := W
  have P : |val (p.1 * q.1)| ≤ 21 / 10 * M := by
    have := abs_add_le (val (p.1 * q.1) - val p.1 * val q.1) (val p.1 * val q.1)
    rw [sub_add_cancel] at this
    linarith only [this, u3, m1, e1000, M0]
  have E : |val (mulE b p.1 q.1 (p.1 * q.1))| ≤ 1 / 100 * M := by
    have := abs_add_le (val (mulE b p.1 q.1 (p.1 * q.1)) - (val p.1 * val q.1 - val (p.1 * q.1))) (val p.1 * val q.1 - val (p.1 * q.1))
    rw [sub_add_cancel, abs_sub_comm (val p.1 * val q.1) (val (p.1 * q.1))] at this
    linarith only [this, u3, u4, m1, e1000, e300, M0]
  have s := abs_add_le (val (mulE b p.1 q.1 (p.1 * q.1))) (val (pFm b p.1 q.2 (p.2 * q.1)))
  obtain ⟨y1, -, y3⟩ := op_add u2 x1 (s.trans (by linarith only [E, x2, hM1, B1]))
  refine ⟨u1, y1, by change |val (p.1 * q.1)| ≤ _; linarith only [P, M0], ?_⟩
  change |val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1))| ≤ _
  have := abs_add_le (val (mulE b p.1 q.1 (p.1 * q.1) + pFm b p.1 q.2 (p.2 * q.1)) - (val (mulE b p.1 q.1 (p.1 * q.1)) + val (pFm b p.1 q.2 (p.2 * q.1))))
    (val (mulE b p.1 q.1 (p.1 * q.1)) + val (pFm b p.1 q.2 (p.2 * q.1)))
  rw [sub_add_cancel] at this
  linarith only [this, y3, s, E, x2, e1000, M0]

/-- **A product by a pair of a size between `2^-r` and `2^r`.** -/
theorem KT.rmul (b : Bool) {r : ℕ} (hp : KT k l t p X) (hq : Wp j i r q Y) (Y0 : Y ≠ 0) (hk : k ≤ 2 ^ 45) (hj : j ≤ 2 ^ 45) (hl : l ≤ 2 ^ 8) (hi : i ≤ 2 ^ 8)
    {t' : ℕ} (ht : t = t' + r + 4) (hr : r ≤ 62) (h1 : t' ≤ 286) (hXY : |X * Y| ≤ 2 ^ t') : KT (k + j + 2 ^ 15) (l + i + 2) t' (rMul b p q) (X * Y) := by
  have K : k + j + 2 ^ 15 ≤ 2 ^ 47 := by norm_num at hk hj ⊢; linarith only [hk, hj]
  have L : l + i + 2 ≤ 2 ^ 10 := by norm_num at hl hi ⊢; linarith only [hl, hi]
  have small : |X| ≤ 1 / 2 ^ t → Fin64 p.1 → Fin64 p.2 → |val p.1| ≤ 2 / 2 ^ t → |val p.2| ≤ 2 / 2 ^ t →
      KT (k + j + 2 ^ 15) (l + i + 2) t' (rMul b p q) (X * Y) := fun a f1 f2 c d => by
    have R1 : (0 : ℝ) < 2 ^ r := by positivity
    have T : (1 : ℝ) / 2 ^ t * 2 ^ r = 1 / 16 * (1 / 2 ^ t') := by rw [ht, pow_add, pow_add]; field_simp; norm_num
    have T1 : (1 : ℝ) / 2 ^ 286 ≤ 1 / 2 ^ t' := (wp_two h1).1
    have T2 : (0 : ℝ) ≤ 1 / 2 ^ t' := by positivity
    have T3 : (1 : ℝ) / 2 ^ t' ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    obtain ⟨s1, -⟩ := hq.head_size (hj.trans (by norm_num)) (hi.trans (by norm_num))
    have s2 := hq.ln.trans (mul_le_mul_of_nonneg_right (wp_cap (hi.trans (by norm_num))) (abs_nonneg Y))
    have hY := hq.hi
    have a1 : (2 : ℝ) / 2 ^ t ≤ 1 := by
      rw [div_le_one (by positivity), ht]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := tiny_mul b f1 f2 hq.fh hq.fl (M := 2 * (1 / 16 * (1 / 2 ^ t'))) a1 (pow_le_pow_right₀ (by norm_num) hr) (by rw [← T]; ring) c d
      (by linarith only [s1, hY, R1]) (s2.trans (by linarith only [hY, R1]))
      (by linarith only [T1, (by norm_num : (1 : ℝ) / 2 ^ 290 = 1 / 16 * (1 / 2 ^ 286)), T2]) (by linarith only [T3])
    have m := wp_bmul a hY
    refine .inr ⟨g1, g2, m.trans ?_, g3.trans ?_, g4.trans ?_⟩
    · rw [T]; linarith only [T2]
    · rw [show (2 : ℝ) / 2 ^ t' = 2 * (1 / 2 ^ t') by ring]; linarith only [T2]
    · rw [show (2 : ℝ) / 2 ^ t' = 2 * (1 / 2 ^ t') by ring]; linarith only [T2]
  rcases hp with h | ⟨f1, f2, a, c, d⟩
  · by_cases X0 : X = 0
    · subst X0
      obtain ⟨z1, z2⟩ := h.zero
      have : (0 : ℝ) ≤ 2 / 2 ^ t := by positivity
      exact small (by rw [abs_zero]; positivity) h.fh h.fl (by rw [z1, abs_zero]; exact this) (by rw [z2, abs_zero]; exact this)
    · exact KT.of_wp (h.rmul b hq (hk.trans (by norm_num)) (hj.trans (by norm_num)) (hl.trans (by norm_num)) (hi.trans (by norm_num)) (by omega) (by omega) (by omega)
        fun z => (z.elim X0 Y0).elim) K L hXY
  · exact small a f1 f2 c d

/-- **Normalisation.** -/
theorem KT.nrm (h : KT k l (t + 3) p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (ht : t ≤ 700) (hX : |X| ≤ 2 ^ t) : KT k (9 / 8) t (pNrm p) X := by
  rcases h with h | ⟨f1, f2, a, c, d⟩
  · exact KT.of_wp (h.nrm hk hl (by omega)) hk (by norm_num) hX
  · have T : (1 : ℝ) / 2 ^ (t + 3) = 1 / 8 * (1 / 2 ^ t) := by rw [pow_add]; ring
    have T0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 * (1 / 2 ^ t) := by
      have := (wp_two (show t ≤ 990 by omega)).1
      linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 * (1 / 2 ^ 990))]
    have T1 : (1 : ℝ) / 2 ^ t ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have T2 : (0 : ℝ) ≤ 1 / 2 ^ t := by positivity
    have e : (2 : ℝ) / 2 ^ (t + 3) = 1 / 4 * (1 / 2 ^ t) := by rw [pow_add]; ring
    have B : (3 : ℝ) ≤ 2 ^ 1000 := by norm_num
    rw [e] at c d
    have s1 := abs_add_le (val p.1) (val p.2)
    obtain ⟨g1, -, e1⟩ := op_add f1 f2 (s1.trans (by linarith only [c, d, T1, B]))
    have r1 : |val (p.1 + p.2)| ≤ 51 / 100 * (1 / 2 ^ t) + 1 / 100 * (1 / 2 ^ t) := by
      have := abs_add_le (val (p.1 + p.2) - (val p.1 + val p.2)) (val p.1 + val p.2)
      rw [sub_add_cancel] at this
      linarith only [this, e1, s1, c, d, T0, T2]
    have s2 := abs_sub (val (p.1 + p.2)) (val p.1)
    obtain ⟨g2, -, e2⟩ := op_sub g1 f1 (s2.trans (by linarith only [r1, c, T1, B]))
    have r2 : |val (p.1 + p.2 - p.1)| ≤ 79 / 100 * (1 / 2 ^ t) := by
      have := abs_add_le (val (p.1 + p.2 - p.1) - (val (p.1 + p.2) - val p.1)) (val (p.1 + p.2) - val p.1)
      rw [sub_add_cancel] at this
      linarith only [this, e2, s2, r1, c, T0, T2]
    have s3 := abs_sub (val p.2) (val (p.1 + p.2 - p.1))
    obtain ⟨g3, -, e3⟩ := op_sub f2 g2 (s3.trans (by linarith only [r2, d, T1, B]))
    have r3 : |val (p.2 - (p.1 + p.2 - p.1))| ≤ 2 * (1 / 2 ^ t) := by
      have := abs_add_le (val (p.2 - (p.1 + p.2 - p.1)) - (val p.2 - val (p.1 + p.2 - p.1))) (val p.2 - val (p.1 + p.2 - p.1))
      rw [sub_add_cancel] at this
      linarith only [this, e3, s3, r2, d, T0, T2]
    exact .inr ⟨g1, g3, a.trans (by rw [T]; linarith only [T2]), by change |val (p.1 + p.2)| ≤ _; linarith only [r1, T2, (by ring : (2 : ℝ) / 2 ^ t = 2 * (1 / 2 ^ t))],
      by change |val (p.2 - (p.1 + p.2 - p.1))| ≤ _; linarith only [r3, (by ring : (2 : ℝ) / 2 ^ t = 2 * (1 / 2 ^ t))]⟩

/-! ## Exact zeros -/

/-- `0`, exactly. -/
def Z64 (x : Binary64) : Prop := Fin64 x ∧ val x = 0

private theorem mz {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x * val y = 0) : Z64 (x * y) := by
  obtain ⟨f, v, -⟩ := op_mul fx fy (by rw [h, abs_zero]; positivity)
  exact ⟨f, by rw [v, h]; exact roundAt_of_onGrid onGrid_zero⟩

theorem Z64.add {x y : Binary64} (h : Z64 x) (h' : Z64 y) : Z64 (x + y) := by
  obtain ⟨f, v, -⟩ := op_add h.1 h'.1 (by rw [h.2, h'.2, add_zero, abs_zero]; positivity)
  exact ⟨f, by rw [v, h.2, h'.2, add_zero]; exact roundAt_of_onGrid onGrid_zero⟩

theorem Z64.sub {x y : Binary64} (h : Z64 x) (h' : Z64 y) : Z64 (x - y) := by
  obtain ⟨f, v, -⟩ := op_sub h.1 h'.1 (by rw [h.2, h'.2, sub_zero, abs_zero]; positivity)
  exact ⟨f, by rw [v, h.2, h'.2, sub_zero]; exact roundAt_of_onGrid onGrid_zero⟩

theorem Z64.mul {x y : Binary64} (h : Z64 x) (fy : Fin64 y) : Z64 (x * y) := mz h.1 fy (by rw [h.2, zero_mul])

theorem Z64.mul' {x y : Binary64} (h : Z64 y) (fx : Fin64 x) : Z64 (x * y) := mz fx h.1 (by rw [h.2, mul_zero])

private theorem mulE_z (b : Bool) {a s : Binary64} (hs : Z64 s) (fa : Fin64 a) (a1 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (a2 : |val a| ≤ 2 ^ 498) :
    Z64 (mulE b s a (s * a)) := by
  have p := hs.mul fa
  cases b
  · obtain ⟨M, K, E, va, h1, h2, -, hM, hK, hK2, -, hE⟩ := dkH_halves fa a1 (a2.trans (by norm_num))
    obtain ⟨z1, z2⟩ := dkH_of_zero hs.1 hs.2
    have z : Z64 (dkH s) := ⟨z1, z2⟩
    have b1 : |val (dkH a)| ≤ 2 ^ 600 := by
      have k : |(K : ℝ)| ≤ 2 ^ 26 := by rw [← Int.cast_abs]; exact_mod_cast hK2
      have e : (2 : ℝ) ^ (E + 27) ≤ 2 ^ (475 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      rw [h2, abs_mul, abs_of_pos (two_zpow_pos (E + 27))]
      exact (mul_le_mul k e (two_zpow_pos _).le (by positivity)).trans (by norm_num)
    obtain ⟨l1, -, -⟩ := op_sub fa h1 ((abs_sub _ _).trans (by
      have n : (2 : ℝ) ^ 498 + 2 ^ 600 ≤ 2 ^ 1000 := by norm_num
      linarith only [a2, b1, n]))
    have t := hs.sub z
    exact (((z.mul h1).sub p).add ((z.mul l1).add (t.mul h1))).add (t.mul l1)
  · have vn : val (-(s * a)) = -val (s * a) := val_neg p.1
    have z : val s * val a + val (-(s * a)) = 0 := by rw [vn, hs.2, p.2]; ring
    have f := fma_fin hs.1 fa (neg_fin p.1) (by rw [z, abs_zero]; exact le_trans (by positivity) big900)
    exact ⟨f, by
      change val (ExecFloat.Binary.fma s a (-(s * a))) = 0
      rw [fma_val f, z]; exact roundAt_of_onGrid onGrid_zero⟩

private theorem pFm_z (b : Bool) {x y z : Binary64} (h : Z64 x) (fy : Fin64 y) (hz : Z64 z) : Z64 (pFm b x y z) := by
  cases b
  · exact (h.mul fy).add hz
  · have e : val x * val y + val z = 0 := by rw [h.2, hz.2]; ring
    have f := fma_fin h.1 fy hz.1 (by rw [e, abs_zero]; exact le_trans (by positivity) big900)
    exact ⟨f, by
      change val (ExecFloat.Binary.fma x y z) = 0
      rw [fma_val f, e]; exact roundAt_of_onGrid onGrid_zero⟩

/-- **`0` times a pair of any size.** -/
theorem rMul_z (b : Bool) (h1 : Z64 p.1) (h2 : Z64 p.2) (hq : Wp j i n q Y) (Y0 : Y ≠ 0) (hj : j ≤ 2 ^ 47) (hi : i ≤ 2 ^ 10) (hn : n ≤ 470) :
    Z64 (rMul b p q).1 ∧ Z64 (rMul b p q).2 := by
  obtain ⟨-, a, c⟩ := hq.nz Y0
  obtain ⟨s1, s2⟩ := hq.head_size hj hi
  have w := wp_two hn
  have A := abs_pos.2 Y0
  have a' := w.1.trans a
  have c' := c.trans w.2
  exact ⟨h1.mul hq.fh, (mulE_z b h1 hq.fh (le_trans (by norm_num : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 4 * (1 / 2 ^ 470)) (by linarith only [s2, a', A]))
    (by linarith only [s1, c', A, (by norm_num : (2 : ℝ) * 2 ^ 470 ≤ 2 ^ 498)])).add (pFm_z b h1 hq.fl (h2.mul hq.fh))⟩

theorem pNrm_z (h1 : Z64 p.1) (h2 : Z64 p.2) : Z64 (pNrm p).1 ∧ Z64 (pNrm p).2 :=
  ⟨h1.add h2, h2.sub ((h1.add h2).sub h1)⟩

/-- A zero pair for a tiny number. -/
theorem KT.of_z (h1 : Z64 p.1) (h2 : Z64 p.2) (h : |X| ≤ 1 / 2 ^ t) : KT k l t p X :=
  .inr ⟨h1.1, h2.1, h, by rw [h1.2, abs_zero]; positivity, by rw [h2.2, abs_zero]; positivity⟩

end Mathri.Special.Ellint3.F64
