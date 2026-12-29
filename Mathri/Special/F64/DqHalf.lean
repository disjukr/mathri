/-
Half of a pair of `Mathri.Special.F64.Dq`, and the residual of `pDiv` and `pSqrt`.
-/
module

public import Mathri.Special.F64.Dq
import Mathri.F64.Sqrt
import Mathri.Special.F64.NearU
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Half. -/
def pHalf (p : Pair) : Pair := (p.1 * d64 0x3fe0000000000000, p.2 * d64 0x3fe0000000000000)

/-- `z - x·y`, for `x·y` near `z`. -/
def pRes (b : Bool) (x y z : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (-x) y z else (z - x * y) - mulE b x y (x * y)

/-- A quotient. -/
def pDiv (b : Bool) (p q : Pair) : Pair :=
  let i := d64 0x3ff0000000000000 / q.1
  let Q := p.1 * i
  (Q, (pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2) * i)

/-- A square root. -/
def pSqrt (b : Bool) (p : Pair) : Pair :=
  let r := ExecFloat.Binary.sqrt p.1
  (r, (pRes b r r p.1 + p.2) * (d64 0x3fe0000000000000 / r))

variable {k j : ℝ} {n m : ℕ} {p q : Pair} {X Y : ℝ}

theorem dq_half_ok : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem dq_one_ok : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); push_cast at this; exact this

theorem op_quo {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (h0 : val c ≠ 0) (h : |val a / val c| ≤ 2 ^ 1000) :
    Fin64 (a / c) ∧ |val (a / c) - val a / val c| ≤ 1 / 2 ^ 53 * |val a / val c| + 1 / 2 ^ 1000 := by
  have f := div_fin fa fc h0 (h.trans big900)
  exact ⟨f, by rw [div_val fc f]; exact rerr _⟩

theorem pr_tiny (h : Pr k n p X) (hn : n ≤ 190) : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 105 * X ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * X := by
  have : (1 : ℝ) / 2 ^ 190 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) h.lo
  constructor
  · linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 105 * (1 / 2 ^ 190))]
  · linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 190))]

/-- **The half.** -/
theorem Pr.half (h : Pr k n p X) (hk : k ≤ 2 ^ 40) (hn : n ≤ 190) : Pr (k + 1) (n + 1) (pHalf p) (X / 2) := by
  have X0 := h.pos
  obtain ⟨x0, x1, x2⟩ := h.head_bounds (hk.trans (by norm_num))
  obtain ⟨-, tiny⟩ := pr_tiny h hn
  obtain ⟨fh, vh⟩ := dq_half_ok
  have hx : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p.1| := by
    rw [abs_of_pos x0, show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]; linarith only [tiny, x2, X0]
  obtain ⟨f1, v1⟩ := half_exact h.fh hx (by rw [abs_of_pos x0]; linarith only [x1, h.hi, X0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])
  have ln := abs_le.1 h.ln
  have e0 : val p.2 * (1 / 2) = val p.2 / 2 := by ring
  have b2 : |val p.2 / 2| ≤ 1 / 2 ^ 49 * X := by rw [abs_le]; constructor <;> linarith only [ln.1, ln.2]
  obtain ⟨f2, -, e2⟩ := op_mul h.fl fh (by rw [vh, e0]; linarith only [b2, h.hi, X0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)])
  rw [vh, e0] at e2
  have a2 := abs_le.1 e2
  have c2 := abs_le.1 b2
  have er := abs_le.1 h.err
  refine ⟨f1, f2, ?_, by linarith only [h.hi, X0], ?_, ?_⟩
  · rw [pow_succ, show (1 : ℝ) / (2 ^ n * 2) = 1 / 2 ^ n / 2 by field_simp]; linarith only [h.lo]
  · change |val (p.2 * _)| ≤ _
    have g : |val p.2 / 2| ≤ 1 / 2 ^ 48 * (X / 2) := by rw [abs_le]; constructor <;> linarith only [ln.1, ln.2]
    -- a product by 1/2 rounds to a grid point within the bound: the error is that of a subnormal or none
    by_cases hz : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p.2|
    · rw [(half_exact h.fl hz (by linarith only [h.ln, h.hi, X0, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])).2]; exact g
    · have hz := not_le.1 hz
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num] at hz
      have := abs_sub_abs_le_abs_sub (val (p.2 * d64 0x3fe0000000000000)) (val p.2 / 2)
      have w : |val p.2 / 2| ≤ 1 / 2 ^ 1000 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hz, abs_nonneg (val p.2)]
      linarith only [this, e2, w, tiny, X0]
  · change |val (p.1 * _) + val (p.2 * _) - _| ≤ _
    rw [v1, show (k + 1) / 2 ^ 100 * (X / 2) = k / 2 ^ 100 * X / 2 + 1 / 2 ^ 101 * X by ring, abs_le]
    constructor <;> linarith only [a2.1, a2.2, b2, er.1, er.2, tiny, X0]

/-- The half of a low part. -/
theorem half_low {l : Binary64} (fl : Fin64 l) {B : ℝ} (h : |val l| ≤ B) (hB : 1 / 2 ^ 900 ≤ B) (B1 : B ≤ 64) :
    Fin64 (l * d64 0x3fe0000000000000) ∧ |val (l * d64 0x3fe0000000000000)| ≤ B / 2 ∧
      |val (l * d64 0x3fe0000000000000) - val l / 2| ≤ 2 / 2 ^ 1000 := by
  obtain ⟨fh, vh⟩ := dq_half_ok
  have e0 : val l * (1 / 2) = val l / 2 := by ring
  have g : |val l / 2| ≤ B / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h]
  obtain ⟨f2, -, e2⟩ := op_mul fl fh (by rw [vh, e0]; linarith only [g, B1, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)])
  rw [vh, e0] at e2
  by_cases hz : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val l|
  · have v := (half_exact fl hz (by linarith only [h, B1, (by norm_num : (64 : ℝ) ≤ 2 ^ 64)])).2
    exact ⟨f2, by rw [v]; exact g, by rw [v, sub_self, abs_zero]; positivity⟩
  · have hz := not_le.1 hz
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num] at hz
    have := abs_sub_abs_le_abs_sub (val (l * d64 0x3fe0000000000000)) (val l / 2)
    have w : |val l / 2| ≤ 1 / 2 ^ 1000 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hz]
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900) := by norm_num
    exact ⟨f2, by linarith only [this, e2, w, t, hB], by linarith only [e2, w]⟩

theorem Prn.half (h : Prn k n p X) (hk : k ≤ 2 ^ 40) (hn : n ≤ 190) : Prn (k + 1) (n + 1) (pHalf p) (X / 2) := by
  have X0 := h.pos
  have l : (1 : ℝ) / 2 ^ 190 ≤ X := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)) h.lo
  refine ⟨h.toPr.half hk hn, (half_low h.fl h.nm ?_ (by linarith only [h.hi, X0])).2.1.trans (by linarith only [])⟩
  linarith only [l, (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 9 / 8 / 2 ^ 53 * (1 / 2 ^ 190))]

/-- The residual of a quotient or a root. -/
theorem dq_res_ok (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (hx : |val x| ≤ 2 ^ 64) (hy : |val y| ≤ 2 ^ 64)
    {M : ℝ} (z0 : 0 < val z) (z1 : val z ≤ M) (hM : M ≤ 64) (h : |val z - val x * val y| ≤ 3 / 2 ^ 53 * M) (hm : 1 / 2 ^ 190 ≤ M) :
    Fin64 (pRes b x y z) ∧ |val (pRes b x y z) - (val z - val x * val y)| ≤ 1 / 2 ^ 102 * M := by
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hm
  have tiny : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 107 * M := by
    linarith only [hm, (by norm_num : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 107 * (1 / 2 ^ 190))]
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 := by norm_num
  have a := abs_le.1 h
  have hxy : |val x * val y| ≤ 9 / 8 * M := by rw [abs_le]; constructor <;> linarith only [a.1, a.2, z0, z1, M0]
  have big : (2 : ℝ) ^ 1000 = 2 ^ 11 * 2 ^ 989 := by norm_num
  have big' : (2 : ℝ) ^ 11 * 1 ≤ 2 ^ 11 * 2 ^ 989 := by norm_num
  cases b
  · obtain ⟨f1, f2, e1, e2⟩ := mulE_near false fx fy hx hy (by linarith only [hxy, hM, (by norm_num : (72 : ℝ) ≤ 2 ^ 11)])
    have a1 := abs_le.1 e1
    have a2 := abs_le.1 e2
    have d1 : |val z - val (x * y)| ≤ 5 / 2 ^ 53 * M := by
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, a1.1, a1.2, hxy, tiny, t2, M0]
    obtain ⟨f3, -, e3⟩ := op_sub fz f1 (d1.trans (by rw [big]; linarith only [hM, M0, big']))
    have a3 := abs_le.1 e3
    have d := abs_le.1 d1
    have d2 : |val (z - x * y) - val (mulE false x y (x * y))| ≤ 8 / 2 ^ 53 * M := by
      rw [abs_le]
      constructor <;> linarith only [d.1, d.2, d1, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hxy, tiny, t2, M0]
    obtain ⟨f4, -, e4⟩ := op_sub f3 f2 (d2.trans (by rw [big]; linarith only [hM, M0, big']))
    have a4 := abs_le.1 e4
    refine ⟨f4, ?_⟩
    change |val (z - x * y - mulE false x y (x * y)) - _| ≤ _
    rw [abs_le]
    constructor <;> linarith only [d1, d2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hxy, tiny, t2, M0]
  · have r : val (-x) * val y + val z = val z - val x * val y := by rw [val_neg fx]; ring
    obtain ⟨f, e⟩ := op_fma (neg_fin fx) fy fz (by rw [r]; exact h.trans (by rw [big]; linarith only [hM, M0, big']))
    rw [r] at e
    exact ⟨f, by change |val (ExecFloat.Binary.fma (-x) y z) - _| ≤ _; linarith only [e, h, tiny, t2, M0]⟩

end Mathri.Special.F64
