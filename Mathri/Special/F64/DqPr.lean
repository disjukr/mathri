/-
The pairs of `Mathri.Special.F64.Dq`: their operations and what a pair satisfies (`Pr`, `Prn`).
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.F64.Dd.F2s
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A pair. -/
abbrev Pair := Binary64 × Binary64

/-- `x·y + z`. -/
def pFm (b : Bool) (x y z : Binary64) : Binary64 := if b then ExecFloat.Binary.fma x y z else x * y + z

/-- Fast2Sum. -/
def pF2 (a c : Binary64) : Pair := (a + c, c - (a + c - a))

/-- A product. -/
def pMul (b : Bool) (p q : Pair) : Pair :=
  let P := p.1 * q.1
  pF2 P (mulE b p.1 q.1 P + pFm b p.1 q.2 (p.2 * q.1))

/-- A sum, the larger term first. -/
def pAdn (p q : Pair) : Pair :=
  let s := pF2 p.1 q.1
  pF2 s.1 (s.2 + (p.2 + q.2))

/-- A sum. -/
def pAd2 (p q : Pair) : Pair :=
  let s := t2s p.1 q.1
  pF2 s.1 (s.2 + (p.2 + q.2))

/-- What a pair of a positive real satisfies. -/
structure Pr (k : ℝ) (n : ℕ) (p : Pair) (X : ℝ) : Prop where
  fh : Fin64 p.1
  fl : Fin64 p.2
  lo : 1 / 2 ^ n ≤ X
  hi : X ≤ 32
  ln : |val p.2| ≤ 1 / 2 ^ 48 * X
  err : |val p.1 + val p.2 - X| ≤ k / 2 ^ 100 * X

/-- A pair after a Fast2Sum. -/
structure Prn (k : ℝ) (n : ℕ) (p : Pair) (X : ℝ) : Prop extends Pr k n p X where
  nm : |val p.2| ≤ 9 / 8 / 2 ^ 53 * X

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

theorem Pr.pos (h : Pr k n p X) : 0 < X := lt_of_lt_of_le (by positivity) h.lo

theorem Pr.mono (h : Pr k n p X) {k' : ℝ} {n' : ℕ} (hk : k ≤ k') (hn : n ≤ n') : Pr k' n' p X :=
  ⟨h.fh, h.fl, le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) h.lo, h.hi, h.ln,
    h.err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity)) h.pos.le)⟩

theorem Prn.nm' (h : Prn k n p X) : |val p.2| ≤ 1 / 2 ^ 50 * X := h.nm.trans (by linarith only [h.pos])

/-- The high part of a normalised pair. -/
theorem Prn.headT (h : Prn k n p X) (hk : k ≤ 2 ^ 40) : |val p.1 - X| ≤ 5 / 4 / 2 ^ 53 * X := by
  have X0 := h.pos
  have a := h.nm
  have e : k / 2 ^ 100 * X ≤ 1 / 2 ^ 60 * X := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) X0.le
  have b := h.err.trans e
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2, X0]

/-- The high part. -/
theorem Pr.head (h : Pr k n p X) (hk : k ≤ 2 ^ 50) : |val p.1 - X| ≤ 5 / 4 / 2 ^ 48 * X := by
  have X0 := h.pos
  have a := h.ln
  have e : k / 2 ^ 100 * X ≤ 1 / 2 ^ 50 * X := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) X0.le
  have b := h.err.trans e
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2, X0]

theorem Pr.head_bounds (h : Pr k n p X) (hk : k ≤ 2 ^ 50) : 0 < val p.1 ∧ val p.1 ≤ (1 + 1 / 2 ^ 47) * X ∧ (1 - 1 / 2 ^ 47) * X ≤ val p.1 := by
  have X0 := h.pos
  have a := abs_le.1 (h.head hk)
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [a.1, a.2, X0]

/-! ## Single operations with an underflow term of `2^-1000` -/

theorem op_fma {a c d : Binary64} (fa : Fin64 a) (fc : Fin64 c) (fd : Fin64 d) (h : |val a * val c + val d| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma a c d) ∧
      |val (ExecFloat.Binary.fma a c d) - (val a * val c + val d)| ≤ 1 / 2 ^ 53 * |val a * val c + val d| + 1 / 2 ^ 1000 := by
  have f := fma_fin fa fc fd (h.trans big900)
  exact ⟨f, by rw [fma_val f]; exact rerr _⟩

/-- `x·y + z` for bounded terms: a bound `M` of the two terms. -/
theorem pFm_spec (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) {M : ℝ}
    (h1 : |val x * val y| ≤ M) (h2 : |val z| ≤ M) (hM : M ≤ 2 ^ 100) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤ 4 / 2 ^ 53 * M + 4 / 2 ^ 1000 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans h1
  have hs := (abs_add_le (val x * val y) (val z)).trans (add_le_add h1 h2)
  have B : (2 : ℝ) ^ 100 * 8 ≤ 2 ^ 1000 := by norm_num
  cases b
  · have e : pFm false x y z = x * y + z := rfl
    rw [e]
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (h1.trans (by linarith only [hM, B, M0]))
    have a1 : |val (x * y) + val z| ≤ 3 * M + 1 / 2 ^ 1000 := by
      have := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
      rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at this
      linarith only [this, e1, hs, h1, M0]
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (a1.trans (by linarith only [hM, B, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1)]))
    refine ⟨f2, ?_⟩
    have := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at this
    linarith only [this, e1, e2, a1, h1, M0, (by norm_num : (0 : ℝ) < 1 / 2 ^ 1000)]
  · have e : pFm true x y z = ExecFloat.Binary.fma x y z := rfl
    rw [e]
    obtain ⟨f, e1⟩ := op_fma fx fy fz (hs.trans (by linarith only [hM, B, M0]))
    exact ⟨f, by linarith only [e1, hs, M0, (by norm_num : (0 : ℝ) < 1 / 2 ^ 1000)]⟩

/-- The error of a product, at any size. -/
theorem mulE_near (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 64) (hy : |val y| ≤ 2 ^ 64)
    (hxy : |val x * val y| ≤ 2 ^ 11) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 105 * |val x * val y| + 1 / 2 ^ 300 := by
  have B : (2 : ℝ) ^ 11 * 8 ≤ 2 ^ 1000 := by norm_num
  have z0 := abs_nonneg (val x * val y)
  obtain ⟨f1, -, e1⟩ := op_mul fx fy (hxy.trans (by linarith only [B]))
  cases b
  · obtain ⟨-, f2, e2⟩ := dkP_near fx fy (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hxy)
    exact ⟨f1, f2, e1, by simp only [mulE, Bool.false_eq_true, ite_false]; linarith only [e2, z0]⟩
  · have r : val x * val y + val (-(x * y)) = val x * val y - val (x * y) := by rw [val_neg f1]; ring
    have r1 : |val x * val y - val (x * y)| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 := by rw [abs_sub_comm]; exact e1
    obtain ⟨f2, e2⟩ := op_fma fx fy (neg_fin f1) (by
      rw [r]; linarith only [r1, hxy, B, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1)])
    rw [r] at e2
    refine ⟨f1, f2, e1, ?_⟩
    simp only [mulE, ite_true]
    linarith only [e2, r1, z0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700), (by norm_num : (4 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 300)]

/-- **The last step of an operation**: Fast2Sum of a high part near `X` and a small low part. -/
theorem pr_f2 {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (lo : 1 / 2 ^ n ≤ X) (hi : X ≤ 32)
    (h1 : |val a - X| ≤ 1 / 2 ^ 40 * X) (h2 : |val c| ≤ 1 / 2 ^ 40 * X) (h : |val a + val c - X| ≤ k / 2 ^ 100 * X) (hk : k ≤ 2 ^ 50)
    (hn : n ≤ 900 := by first | omega | norm_num) : Prn k n (pF2 a c) X := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  have a1 := abs_le.1 h1
  have pa : 0 < val a := by linarith only [a1.1, X0]
  obtain ⟨f1, f2, v, e, -⟩ := ddl_f2s fa fc (by rw [abs_of_pos pa]; norm_num; linarith only [a1.2, hi, X0])
    (.inl (by rw [abs_of_pos pa]; linarith only [a1.1, h2, X0]))
  suffices q : |val (pF2 a c).2| ≤ 9 / 8 / 2 ^ 53 * X from
    ⟨⟨f1, f2, lo, hi, by linarith only [q, X0], by rw [show val (pF2 a c).1 + val (pF2 a c).2 = val a + val c from e]; exact h⟩, q⟩
  change |val (c - (a + c - a))| ≤ _
  have g : k / 2 ^ 100 * X ≤ 1 / 2 ^ 50 * X := mul_le_mul_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) X0.le
  have h' := abs_le.1 (h.trans g)
  have r := rerr (val a + val c)
  rw [← v] at r
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * X := by
    have : (1 : ℝ) / 2 ^ 900 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) lo
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900))]
  have w : |val a + val c| ≤ 17 / 16 * X := by rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, X0]
  rw [show val (c - (a + c - a)) = -(val (a + c) - (val a + val c)) by linarith only [e], abs_neg]
  linarith only [r, t, w, X0]

end Mathri.Special.F64
