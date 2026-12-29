/-
Pairs of doubles `(h, l)` for reals of either sign and of any size, not normalised: `Wp k l n p X` says that the pair `p` is
within `k·2^-100` relatively of `X`, which is `0` or between `2^-n` and `2^n` in absolute value, with a low part of at most
`l·2^-53·|X|`. `Mathri.Special.F64.Pr` is the same for positive reals between `2^-n` and `2^5`.

- `rMul`, `rAdd`: the product and the sum without the Fast2Sum at their end (`Wp.rmul`, `Wp.radd` in
  `Mathri.Special.F64.WpMul`). In a chain of them the low
  part grows by 2 ulp an operation, which costs nothing as long as only the pair counts, and not its high part.
- `pMul`, `pAd2`, `pDiv`, `pSqrt` of `Mathri.Special.F64.Dq` and `DqDiv` (`Wp.mul`, `Wp.ad2`, `Wp.div`, `Wp.sqrt` there and in
  `Mathri.Special.F64.WpDiv`), and `pF2` alone (`Wp.nrm`).

Each needs `l ≤ 2^10` and `k ≤ 2^40`, and adds at most `2^17` to `k`.
-/
module

public import Mathri.Special.F64.DqS
import Mathri.F64.Sqrt
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A product, not normalised. -/
def rMul (b : Bool) (p q : Pair) : Pair :=
  let P := p.1 * q.1
  (P, mulE b p.1 q.1 P + pFm b p.1 q.2 (p.2 * q.1))

/-- A sum, not normalised. -/
def rAdd (p q : Pair) : Pair :=
  let s := t2s p.1 q.1
  (s.1, s.2 + (p.2 + q.2))

/-- The Fast2Sum of a pair. -/
def pNrm (p : Pair) : Pair := pF2 p.1 p.2

theorem pMul_eq (b : Bool) (p q : Pair) : pMul b p q = pNrm (rMul b p q) := rfl
theorem pAd2_eq (p q : Pair) : pAd2 p q = pNrm (rAdd p q) := rfl

/-- What a pair satisfies. -/
structure Wp (k l : ℝ) (n : ℕ) (p : Pair) (X : ℝ) : Prop where
  fh : Fin64 p.1
  fl : Fin64 p.2
  lo : X = 0 ∨ 1 / 2 ^ n ≤ |X|
  hi : |X| ≤ 2 ^ n
  ln : |val p.2| ≤ l / 2 ^ 53 * |X|
  err : |val p.1 + val p.2 - X| ≤ k / 2 ^ 100 * |X|

variable {k j l i : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

theorem Wp.mono (h : Wp k l n p X) {k' l' : ℝ} {n' : ℕ} (hk : k ≤ k') (hl : l ≤ l') (hn : n ≤ n') : Wp k' l' n' p X := by
  have t : (2 : ℝ) ^ n ≤ 2 ^ n' := pow_le_pow_right₀ (by norm_num) hn
  exact ⟨h.fh, h.fl, h.lo.imp_right fun q => le_trans (one_div_le_one_div_of_le (by positivity) t) q, h.hi.trans t,
    h.ln.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity)) (abs_nonneg X)),
    h.err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity)) (abs_nonneg X))⟩

/-- A pair with other bounds of its size. -/
theorem Wp.size (h : Wp k l n p X) {n' : ℕ} (h0 : X = 0 ∨ 1 / 2 ^ n' ≤ |X|) (h1 : |X| ≤ 2 ^ n') : Wp k l n' p X :=
  ⟨h.fh, h.fl, h0, h1, h.ln, h.err⟩

theorem Pr.wp (h : Pr k n p X) (hn : 5 ≤ n) : Wp k 32 n p X := by
  have e := abs_of_pos h.pos
  exact ⟨h.fh, h.fl, .inr (by rw [e]; exact h.lo), by
    rw [e]; exact h.hi.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)), by
    rw [e]; exact h.ln.trans (by have := h.pos; linarith only [this]), by rw [e]; exact h.err⟩

theorem Prn.wp (h : Prn k n p X) (hn : 5 ≤ n) : Wp k (9 / 8) n p X := by
  have e := abs_of_pos h.pos
  have w := h.toPr.wp hn
  exact ⟨w.fh, w.fl, w.lo, w.hi, by rw [e]; exact h.nm, w.err⟩

/-- For a positive real up to 32, the pair of `Mathri.Special.F64.Pr`. -/
theorem Wp.pr (h : Wp k l n p X) (X0 : 0 < X) (hX : X ≤ 32) (hl : l ≤ 32) : Pr k n p X := by
  have e := abs_of_pos X0
  have h1 := h.lo
  have h2 := h.ln
  have h3 := h.err
  rw [e] at h1 h2 h3
  exact ⟨h.fh, h.fl, h1.resolve_left X0.ne', hX, h2.trans (by
    have := mul_le_mul_of_nonneg_right hl X0.le
    linarith only [this]), h3⟩

theorem Wp.neg (h : Wp k l n p X) : Wp k l n (pNeg p) (-X) := by
  refine ⟨neg_fin h.fh, neg_fin h.fl, by rw [abs_neg, neg_eq_zero]; exact h.lo, by rw [abs_neg]; exact h.hi, ?_, ?_⟩
  · rw [show (pNeg p).2 = -p.2 from rfl, val_neg h.fl, abs_neg, abs_neg]; exact h.ln
  · rw [show (pNeg p).2 = -p.2 from rfl, show (pNeg p).1 = -p.1 from rfl, val_neg h.fl, val_neg h.fh, abs_neg,
      show -val p.1 + -val p.2 - -X = -(val p.1 + val p.2 - X) by ring, abs_neg]
    exact h.err

/-! ## Relative errors -/

theorem wp_bmul {x y a c : ℝ} (h1 : |x| ≤ a) (h2 : |y| ≤ c) : |x * y| ≤ a * c := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem wp_rel_one {v V e : ℝ} (V0 : V ≠ 0) (h : |v - V| ≤ e * |V|) : ∃ d, |d| ≤ e ∧ v = V * (1 + d) := by
  refine ⟨(v - V) / V, ?_, by field_simp; ring⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 V0)]; exact h

theorem wp_rel_zero {v V e : ℝ} (V0 : V ≠ 0) (h : |v| ≤ e * |V|) : ∃ d, |d| ≤ e ∧ v = V * d := by
  refine ⟨v / V, ?_, by field_simp⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 V0)]; exact h

/-- One rounding, relative to `Z`. -/
theorem wp_rnd {v t Z τ : ℝ} (hZ : 1 / 2 ^ 800 ≤ |Z|) (ht : t = Z * τ) (h : |v - t| ≤ 1 / 2 ^ 53 * |t| + 1 / 2 ^ 1000) :
    ∃ d, |d| ≤ 1 / 2 ^ 53 * |τ| + 1 / 2 ^ 200 ∧ v = Z * (τ + d) := by
  have Z0 : 0 < |Z| := lt_of_lt_of_le (by positivity) hZ
  refine ⟨(v - t) / Z, ?_, by rw [ht]; field_simp [abs_pos.1 Z0]; ring⟩
  rw [abs_div, div_le_iff₀ Z0]
  rw [ht, abs_mul] at h
  rw [ht]
  linarith only [h, hZ, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 200 * (1 / 2 ^ 800))]

/-- The parts of a pair that is not 0. -/
theorem Wp.parts (h : Wp k l n p X) (X0 : X ≠ 0) : ∃ x x2, |x2| ≤ l / 2 ^ 53 ∧ |x + x2| ≤ k / 2 ^ 100 ∧
    val p.1 = X * (1 + x) ∧ val p.2 = X * x2 := by
  obtain ⟨x2, h2, e2⟩ := wp_rel_zero X0 h.ln
  obtain ⟨x, h1, e1⟩ := wp_rel_one X0 h.err
  refine ⟨x - x2, x2, h2, by rw [sub_add_cancel]; exact h1, ?_, e2⟩
  rw [e2] at e1; linarith only [e1]

theorem Wp.zero (h : Wp k l n p 0) : val p.1 = 0 ∧ val p.2 = 0 := by
  have h2 := h.ln
  have h1 := h.err
  rw [abs_zero, mul_zero, abs_nonpos_iff] at h1 h2
  exact ⟨by linarith only [h1, h2], h2⟩

/-- The pair 0. -/
theorem wp_zero (f1 : Fin64 p.1) (f2 : Fin64 p.2) (h1 : val p.1 = 0) (h2 : val p.2 = 0) : Wp k l n p 0 :=
  ⟨f1, f2, .inl rfl, by rw [abs_zero]; positivity, by rw [h2, abs_zero, mul_zero], by rw [h1, h2]; simp⟩

/-- **The high part.** -/
theorem Wp.head (h : Wp k l n p X) (hk : k ≤ 2 ^ 40) : |val p.1 - X| ≤ (l + 1 / 2 ^ 7) / 2 ^ 53 * |X| := by
  have e : k / 2 ^ 100 * |X| ≤ 1 / 2 ^ 7 / 2 ^ 53 * |X| := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) (abs_nonneg X)
  have := abs_sub (val p.1 + val p.2 - X) (val p.2)
  rw [show val p.1 + val p.2 - X - val p.2 = val p.1 - X by ring] at this
  have h1 := h.err
  have h2 := h.ln
  have r : (l + 1 / 2 ^ 7) / 2 ^ 53 * |X| = l / 2 ^ 53 * |X| + 1 / 2 ^ 7 / 2 ^ 53 * |X| := by ring
  rw [r]; linarith only [this, h1, h2, e]

/-- The high part, with the error of the pair as it is. -/
theorem Wp.head_err (h : Wp k l n p X) : |val p.1 - X| ≤ (l / 2 ^ 53 + k / 2 ^ 100) * |X| := by
  have := abs_sub (val p.1 + val p.2 - X) (val p.2)
  rw [show val p.1 + val p.2 - X - val p.2 = val p.1 - X by ring] at this
  linarith only [this, h.err, h.ln]

theorem Wp.head' (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) : |val p.1 - X| ≤ 1 / 2 ^ 42 * |X| :=
  h.head_err.trans (mul_le_mul_of_nonneg_right (by
    norm_num at hk hl ⊢; linarith only [hk, hl]) (abs_nonneg X))

/-- The size of the high part. -/
theorem Wp.head_size (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) :
    |val p.1| ≤ (1 + 1 / 2 ^ 42) * |X| ∧ (1 - 1 / 2 ^ 42) * |X| ≤ |val p.1| := by
  have a := h.head' hk hl
  have b := abs_sub_abs_le_abs_sub (val p.1) X
  have c := abs_sub_abs_le_abs_sub X (val p.1)
  rw [abs_sub_comm X] at c
  constructor <;> linarith only [a, b, c]

/-- The sign of the high part. -/
theorem Wp.head_pos (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (X0 : 0 < X) : 0 < val p.1 := by
  have a := abs_le.1 (h.head' hk hl)
  rw [abs_of_pos X0] at a
  linarith only [a.1, X0]

/-! ## Fast2Sum -/

/-- Fast2Sum of a wide range. -/
theorem wp_f2s {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (ha : |val a| ≤ 2 ^ 900) (h : |val c| ≤ |val a|) :
    Fin64 (pF2 a c).1 ∧ Fin64 (pF2 a c).2 ∧ val (pF2 a c).1 + val (pF2 a c).2 = val a + val c ∧
      |val (pF2 a c).2| ≤ 1 / 2 ^ 53 * |val a + val c| + 1 / 2 ^ 1000 := by
  have B : (2 : ℝ) ^ 900 * 64 ≤ 2 ^ 1000 := by norm_num
  have hs : |val a + val c| ≤ 2 * 2 ^ 900 := (abs_add_le _ _).trans (by linarith only [ha, h])
  obtain ⟨f1, v1, e1⟩ := op_add fa fc (hs.trans (by linarith only [B, (by positivity : (0 : ℝ) < 2 ^ 900)]))
  obtain ⟨-, g2, v2, w2⟩ := t2s_spec fa fc ha (h.trans ha)
  have t : val (t2s a c).2 = val a + val c - val (a + c) := by rw [v1, ← v2]; linarith only [w2]
  have gr : OnGrid (val (a + c) - val a) := by
    have := onGrid_neg (ddl_first_exact (onGrid_val fa) (onGrid_val fc) h)
    rwa [← v1, neg_sub] at this
  have d1 : |val (a + c) - val a| ≤ 4 * 2 ^ 900 := by
    have := abs_sub (val (a + c) - (val a + val c)) (-val c)
    rw [show val (a + c) - (val a + val c) - -val c = val (a + c) - val a by ring, abs_neg] at this
    linarith only [this, e1, hs, ha, h, B, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ 900)]
  obtain ⟨f2, v3, -⟩ := op_sub f1 fa (d1.trans (by linarith only [B, (by positivity : (0 : ℝ) < 2 ^ 900)]))
  rw [roundAt_of_onGrid gr] at v3
  have t' : val c - val (a + c - a) = val (t2s a c).2 := by rw [v3, t]; ring
  have t3 : |val (t2s a c).2| ≤ 1 / 2 ^ 53 * |val a + val c| + 1 / 2 ^ 1000 := by rw [t, abs_sub_comm]; exact e1
  obtain ⟨f3, v4, -⟩ := op_sub fc f2 (by
    rw [t']; linarith only [t3, hs, B, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ 900), (by positivity : (0 : ℝ) < 2 ^ 900)])
  rw [t', roundAt_of_onGrid (onGrid_val g2)] at v4
  refine ⟨f1, f3, ?_, ?_⟩
  · change val (a + c) + val (c - (a + c - a)) = _
    rw [v4, t]; ring
  · change |val (c - (a + c - a))| ≤ _
    rw [v4]; exact t3

/-- **Normalisation.** -/
theorem Wp.nrm (h : Wp k l n p X) (hk : k ≤ 2 ^ 47) (hl : l ≤ 2 ^ 10) (hn : n ≤ 800 := by first | omega | norm_num) :
    Wp k (9 / 8) n (pNrm p) X := by
  obtain ⟨s1, s2⟩ := h.head_size hk hl
  have A := abs_nonneg X
  have l1 : |val p.2| ≤ 1 / 2 ^ 43 * |X| := h.ln.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hl ⊢; linarith only [hl]) A)
  have big : |X| ≤ 2 ^ 800 := h.hi.trans (pow_le_pow_right₀ (by norm_num) hn)
  obtain ⟨f1, f2, e, t⟩ := wp_f2s h.fh h.fl (s1.trans (by linarith only [big, A, (by norm_num : (2 : ℝ) * 2 ^ 800 ≤ 2 ^ 900)]))
    (by linarith only [l1, s2, A])
  refine ⟨f1, f2, h.lo, h.hi, ?_, by change |val (pF2 p.1 p.2).1 + val (pF2 p.1 p.2).2 - X| ≤ _; rw [e]; exact h.err⟩
  rcases h.lo with z | z
  · subst z
    obtain ⟨z1, z2⟩ := h.zero
    obtain ⟨-, g2, v2, w2⟩ := t2s_spec h.fh h.fl (by rw [z1, abs_zero]; positivity) (by rw [z2, abs_zero]; positivity)
    obtain ⟨g1, v1, -⟩ := op_add h.fh h.fl (by rw [z1, z2, add_zero, abs_zero]; positivity)
    have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
    have : val (pF2 p.1 p.2).1 = 0 := by change val (p.1 + p.2) = 0; rw [v1, z1, z2, add_zero, r0]
    rw [this, z1, z2] at e
    change |val (pF2 p.1 p.2).2| ≤ _
    rw [show val (pF2 p.1 p.2).2 = 0 by linarith only [e], abs_zero, mul_zero]
  · have z' : (1 : ℝ) / 2 ^ 800 ≤ |X| := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) z
    have := abs_add_le (val p.1) (val p.2)
    change |val (pF2 p.1 p.2).2| ≤ _
    linarith only [t, this, s1, l1, z', A, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 800))]

/-! ## The product -/

/-- `x·y + z` relative to `Z`. -/
theorem wp_pFm (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) {Z a c : ℝ} (hZ : 1 / 2 ^ 800 ≤ |Z|)
    (hZ2 : |Z| ≤ 2 ^ 900) (h1 : val x * val y = Z * a) (h2 : val z = Z * c) (ha : |a| ≤ 4) (hc : |c| ≤ 4) :
    Fin64 (pFm b x y z) ∧ ∃ d, |d| ≤ 1 / 2 ^ 51 * (|a| + |c|) + 1 / 2 ^ 198 ∧ val (pFm b x y z) = Z * (a + c + d) := by
  have Zn := abs_nonneg Z
  have B : (2 : ℝ) ^ 900 * 64 ≤ 2 ^ 1000 := by norm_num
  have a0 := abs_nonneg a
  have c0 := abs_nonneg c
  have sz : ∀ {t : ℝ}, |t| ≤ 64 → |Z * t| ≤ 2 ^ 1000 := fun {t} ht => by
    rw [abs_mul]; exact (mul_le_mul hZ2 ht (abs_nonneg _) (by positivity)).trans B
  cases b
  · have e : pFm false x y z = x * y + z := rfl
    rw [e]
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (by rw [h1]; exact sz (by linarith only [ha]))
    obtain ⟨d1, hd1, w1⟩ := wp_rnd hZ h1 e1
    have s1 : |a + d1 + c| ≤ |a| + |d1| + |c| := abs_add_three _ _ _
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (by
      rw [w1, h2, ← mul_add]; exact sz (by linarith only [s1, hd1, ha, hc, a0]))
    obtain ⟨d2, hd2, w2⟩ := wp_rnd hZ (show val (x * y) + val z = Z * (a + d1 + c) by rw [w1, h2]; ring) e2
    refine ⟨f2, d1 + d2, ?_, by rw [w2]; ring⟩
    have := abs_add_le d1 d2
    linarith only [this, hd1, hd2, s1, a0, c0]
  · have e : pFm true x y z = ExecFloat.Binary.fma x y z := rfl
    rw [e]
    have s1 : |a + c| ≤ |a| + |c| := abs_add_le _ _
    have e0 : val x * val y + val z = Z * (a + c) := by rw [h1, h2]; ring
    obtain ⟨f1, e1⟩ := op_fma fx fy fz (by rw [e0]; exact sz (by linarith only [s1, ha, hc]))
    obtain ⟨d1, hd1, w1⟩ := wp_rnd hZ e0 e1
    exact ⟨f1, d1, by linarith only [hd1, s1, a0, c0], w1⟩

/-- The error of a product, of a wide range or with a factor 0. -/
theorem wp_mulE (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx0 : 1 / 2 ^ 480 ≤ |val x|)
    (hx1 : |val x| ≤ 2 ^ 500) (hy0 : 1 / 2 ^ 480 ≤ |val y|) (hy1 : |val y| ≤ 2 ^ 500) (hxy : |val x * val y| ≤ 2 ^ 900) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 105 * |val x * val y| + 1 / 2 ^ 999 := by
  have B : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have z0 := abs_nonneg (val x * val y)
  obtain ⟨f1, -, e1⟩ := op_mul fx fy (hxy.trans (by linarith only [B, (by positivity : (0 : ℝ) < 2 ^ 900)]))
  cases b
  · have t1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 480 := by norm_num
    have t2 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_cast
    have t3 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_cast
    obtain ⟨-, f, v⟩ := dkP_spec fx fy (t1.trans hx0) (by rw [t2]; exact hx1) (t1.trans hy0) (by rw [t2]; exact hy1)
      (by rw [t3]; exact hxy.trans (by linarith only [B, (by positivity : (0 : ℝ) < 2 ^ 900)]))
    refine ⟨f1, f, e1, ?_⟩
    simp only [mulE, Bool.false_eq_true, ite_false]
    rw [v, sub_self, abs_zero]; positivity
  · have r : val x * val y + val (-(x * y)) = val x * val y - val (x * y) := by rw [val_neg f1]; ring
    have r1 : |val x * val y - val (x * y)| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 := by rw [abs_sub_comm]; exact e1
    obtain ⟨f2, e2⟩ := op_fma fx fy (neg_fin f1) (by
      rw [r]; linarith only [r1, hxy, B, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1), (by norm_num : (1 : ℝ) ≤ 2 ^ 900)])
    rw [r] at e2
    refine ⟨f1, f2, e1, ?_⟩
    simp only [mulE, ite_true]
    linarith only [e2, r1, z0, (by norm_num : (1 : ℝ) / 2 ^ 1000 * 2 = 1 / 2 ^ 999)]

/-- The size of a product. -/
theorem wp_size_mul (hp : X ≠ 0 ∧ 1 / 2 ^ n ≤ |X| ∧ |X| ≤ 2 ^ n) (hq : Y ≠ 0 ∧ 1 / 2 ^ m ≤ |Y| ∧ |Y| ≤ 2 ^ m) :
    1 / 2 ^ (n + m) ≤ |X * Y| ∧ |X * Y| ≤ 2 ^ (n + m) := by
  rw [abs_mul, pow_add]
  constructor
  · rw [show (1 : ℝ) / (2 ^ n * 2 ^ m) = 1 / 2 ^ n * (1 / 2 ^ m) by field_simp]
    exact mul_le_mul hp.2.1 hq.2.1 (by positivity) (abs_nonneg _)
  · exact mul_le_mul hp.2.2 hq.2.2 (abs_nonneg _) (by positivity)

theorem Wp.nz (h : Wp k l n p X) (X0 : X ≠ 0) : X ≠ 0 ∧ 1 / 2 ^ n ≤ |X| ∧ |X| ≤ 2 ^ n := ⟨X0, h.lo.resolve_left X0, h.hi⟩

theorem wp_two {n N : ℕ} (h : n ≤ N) : (1 : ℝ) / 2 ^ N ≤ 1 / 2 ^ n ∧ (2 : ℝ) ^ n ≤ 2 ^ N :=
  ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h), pow_le_pow_right₀ (by norm_num) h⟩

theorem wp_cap {l : ℝ} (hl : l ≤ 2 ^ 10) : l / 2 ^ 53 ≤ 1 / 2 ^ 43 := by
  rw [div_le_iff₀ (by positivity)]; norm_num at hl ⊢; linarith only [hl]

theorem wp_capk {k : ℝ} (hk : k ≤ 2 ^ 47) : k / 2 ^ 100 ≤ 1 / 2 ^ 53 := by
  rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]

/-- The high part, relatively. -/
theorem wp_hd {x x2 a κ : ℝ} (h2 : |x2| ≤ a) (h1 : |x + x2| ≤ κ) (ha : a ≤ 1 / 2 ^ 43) (hκ : κ ≤ 1 / 2 ^ 53) : |x| ≤ 1 / 2 ^ 42 := by
  have := abs_sub (x + x2) x2
  rw [add_sub_cancel_right] at this
  linarith only [this, h1, h2, ha, hκ]

end Mathri.Special.F64
