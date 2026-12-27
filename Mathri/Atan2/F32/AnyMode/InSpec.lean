/-
The result of the ends of `Mathri.Atan2.Any.InFn` in any rounding mode: NaN, or finite nonzero
`y` and `x` and an enclosure of the angle.
-/
module

public import Mathri.Atan2.F32.AnyMode.InFn
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan2.F32.AnyMode.Ziv
import Mathri.F32.EndsX
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf nan32 Ends32 endsW cwIR cwM EnclX)
open Mathri.Real (atan2R)
open Mathri.Atan (wOne)

set_option exponentiation.threshold 2000

/-! ## The result -/

/-- The value of `atan2`, over `pi` when `pi`. -/
noncomputable def angR (pi : Bool) (y x : Binary32) : ℝ :=
  match pi with
  | false => atan2R (F32.val y) (F32.val x)
  | true => atan2R (F32.val y) (F32.val x) / Real.pi

/-- The angle is far from `0`. -/
private theorem ang_ge (nf pi : Bool) (m : Mode) {y x : Binary32} (hy : F32.Fin32 y)
    (hx : F32.Fin32 x) (hy0 : F32.val y ≠ 0) (hx0 : F32.val x ≠ 0) :
    1 / 2 ^ 310 ≤ val (angM nf m pi (wordOf x) (wordOf x &&& 0x7fffffff#32)
      (wordOf y &&& 0x7fffffff#32)) := by
  obtain ⟨fa, fb, ga, a0, b1, hab, -⟩ := mags m hy hx hy0 hx0
  obtain ⟨-, -, -, -, -, -, -, t3⟩ := tM_spec nf m fa fb ga a0 b1 hab
    (decide ((wordOf x).toNat < (0x80000000#32).toNat))
    (decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat))
  have T : 1 / 2 ^ 300 ≤ val (angM nf m false (wordOf x) (wordOf x &&& 0x7fffffff#32)
      (wordOf y &&& 0x7fffffff#32)) := t3
  have le : (1 : ℝ) / 2 ^ 310 ≤ 1 / 2 ^ 300 / 8 := by
    rw [div_div, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have T0 : (0 : ℝ) < 1 / 2 ^ 300 := by positivity
  generalize (1 : ℝ) / 2 ^ 300 = c at T le T0
  generalize (1 : ℝ) / 2 ^ 310 = d at le ⊢
  cases pi
  · linarith only [T, le, T0]
  obtain ⟨A, hA, -, -, h, e0, -, -, e3, -⟩ := ang_spec nf false m hy hx hy0 hx0
  obtain ⟨B, hB, -, -, h', e0', -, -, e3', -⟩ := ang_spec nf true m hy hx hy0 hx0
  dsimp only at hA hB
  have s := (sgn_spec y).1
  have s0 : val (sgnM (wordOf y)) ≠ 0 := by
    rcases s.2 with a | a <;> rw [a] <;> norm_num
  have AB : B = A / Real.pi := by
    rw [hA, mul_div_assoc] at hB
    exact (mul_left_cancel₀ s0 hB).symm
  generalize val (angM nf m false (wordOf x) (wordOf x &&& 0x7fffffff#32)
    (wordOf y &&& 0x7fffffff#32)) = t at T h e3
  generalize val (errM m (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32)) = e
    at h h' e3 e3' e0 e0'
  generalize val (angM nf m true (wordOf x) (wordOf x &&& 0x7fffffff#32)
    (wordOf y &&& 0x7fffffff#32)) = u at h' e3' ⊢
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have a1 := (abs_le.1 h).2
  have a2 := (abs_le.1 h').1
  have t0 : 0 ≤ t := by linarith only [T, T0]
  have u0 : 0 ≤ u := by
    norm_num at e3' e0'
    linarith only [e3', e0']
  have Ab : t * (9 / 10) ≤ A := by
    norm_num at a1 e3
    linarith only [a1, e3, t0]
  have Bb : B ≤ u * (11 / 10) := by
    norm_num at a2 e3'
    linarith only [a2, e3', u0]
  have : A ≤ 4 * B := by
    rw [AB, mul_div_assoc', le_div_iff₀ (by positivity)]
    have A0 : 0 ≤ A := le_trans (mul_nonneg t0 (by norm_num)) Ab
    nlinarith only [A0, p4]
  linarith only [this, Ab, Bb, T, le, t0, u0]

/-- Next to `1/2` or `1`, the cell of `rep` holds the value. -/
private theorem near_rep (m : Mode) {t e r : Binary64} (ft : Fin64 t) (fr : Fin64 r) {X : ℝ}
    (h : |val t - X| ≤ val t / 2 ^ 47 + val e / 2) (_e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 46)
    (t0 : 0 ≤ val t) (t4 : val t ≤ 4) (sd : Side (val r) X)
    (near : mul64M m (sub64M m t r) (sub64M m t r) < f64w wT60) (s : Bool) {xpos inv : Bool}
    (hr : r = repM xpos inv) :
    EnclX (cwM (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r)) s).1
      (cwM (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r)) s).2.1 (if s then -X else X) := by
  have r1 : 1 / 4 ≤ val r ∧ val r ≤ 1 := by
    rcases sd with ⟨c, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> norm_num
  have d := near_abs m fr ft r1 t0 t4 near
  have tX : |val t - X| ≤ 4 / 2 ^ 47 + 1 / 2 ^ 46 / 2 := by
    refine h.trans (add_le_add (div_le_div_of_nonneg_right t4 (by positivity)) ?_)
    linarith only [e1]
  have p30 : (1 : ℝ) / 2 ^ 29 + 1 / 2 ^ 48 + (4 / 2 ^ 47 + 1 / 2 ^ 46 / 2) < 1 / 2 ^ 28 := by
    norm_num
  have rX : |val r - X| < 1 / 2 ^ 28 := by
    have := abs_sub_le (val r) (val t) X
    rw [abs_sub_comm (val r) (val t)] at this
    linarith only [this, d, tX, p30]
  have rX' := abs_lt.1 rX
  have cell : ∀ (W : ℕ) (r : ℕ), W + 1 < 0x7f800000 →
      (∀ b : Bool, cwM (BitVec.ofNat 64 r) (BitVec.ofNat 64 r) b =
        (ExecFloat.Binary.ofNatBits (if b then W + 1 + 2 ^ 31 else W),
          ExecFloat.Binary.ofNatBits (if b then W + 2 ^ 31 else W + 1), ())) →
      F32.wordVal W < X → X < F32.wordVal (W + 1) →
      EnclX (cwM (BitVec.ofNat 64 r) (BitVec.ofNat 64 r) s).1
        (cwM (BitVec.ofNat 64 r) (BitVec.ofNat 64 r) s).2.1 (if s then -X else X) := by
    intro W r W1 c a b
    rw [c s]
    exact F32.enclX_words W1 a b s
  have words : ∀ w : ℕ, w < 2 ^ 64 → BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (f64w w)) =
      BitVec.ofNat 64 w := by
    intro w hw
    unfold f64w
    rw [toNatBits_ofNatBits64 _ hw]
  have v0 : F32.wordVal 0x3effffff = 1 / 2 - 1 / 2 ^ 25 := by
    unfold F32.wordVal F32.wordAbs32; norm_num
  have v1 : F32.wordVal 0x3f000000 = 1 / 2 := by unfold F32.wordVal F32.wordAbs32; norm_num
  have v2 : F32.wordVal 0x3f000001 = 1 / 2 + 1 / 2 ^ 24 := by
    unfold F32.wordVal F32.wordAbs32; norm_num
  have v3 : F32.wordVal 0x3f7fffff = 1 - 1 / 2 ^ 24 := by
    unfold F32.wordVal F32.wordAbs32; norm_num
  have v4 : F32.wordVal 0x3f800000 = 1 := by unfold F32.wordVal F32.wordAbs32; norm_num
  have a9 : (1 : ℝ) / 2 ^ 29 + 1 / 2 ^ 31 < 1 / 2 ^ 25 := by norm_num
  have a8 : (1 : ℝ) / 2 ^ 29 + 1 / 2 ^ 31 < 1 / 2 ^ 24 := by norm_num
  have p31 : (0 : ℝ) < 1 / 2 ^ 31 := by positivity
  have rv : ∀ (w : ℕ) (q : ℚ), decodes w q = true → r = f64w w → val r = q := by
    intro w q hd e
    rw [e]; exact (of_decodes hd).2
  cases inv
  · have e : r = f64w wOm := hr
    have vr : val r = 1 - 1 / 2 ^ 31 := by
      rw [rv wOm (1 - 1 / 2 ^ 31) (by decide +kernel) e]; norm_num
    have X1 : X < 1 := by
      rcases sd with c | c | c
      · rw [vr] at c; linarith only [c.1, p31, a9]
      · rw [vr] at c; linarith only [c.1, p31, a9]
      · exact c.2
    rw [e, words _ (by decide)]
    refine cell 0x3f7fffff _ (by norm_num) (by decide +kernel) ?_ ?_
    · rw [v3]; linarith only [rX'.2, vr, a8]
    · rw [v4]; exact X1
  cases xpos
  · have e : r = f64w wHp := hr
    have vr : val r = 1 / 2 + 1 / 2 ^ 31 := by
      rw [rv wHp (1 / 2 + 1 / 2 ^ 31) (by decide +kernel) e]; norm_num
    have X1 : 1 / 2 < X := by
      rcases sd with c | c | c
      · rw [vr] at c; linarith only [c.1, p31]
      · exact c.2
      · rw [vr] at c; linarith only [c.1, p31, a9]
    rw [e, words _ (by decide)]
    refine cell 0x3f000000 _ (by norm_num) (by decide +kernel) ?_ ?_
    · rw [v1]; exact X1
    · rw [v2]; linarith only [rX'.1, vr, a8]
  · have e : r = f64w wHm := hr
    have vr : val r = 1 / 2 - 1 / 2 ^ 31 := by
      rw [rv wHm (1 / 2 - 1 / 2 ^ 31) (by decide +kernel) e]; norm_num
    have X1 : X < 1 / 2 := by
      rcases sd with c | c | c
      · exact c.2
      · rw [vr] at c; linarith only [c.1, p31]
      · rw [vr] at c; linarith only [c.1, p31, a9]
    rw [e, words _ (by decide)]
    refine cell 0x3effffff _ (by norm_num) (by decide +kernel) ?_ ?_
    · rw [v0]; linarith only [rX'.2, vr, a9]
    · rw [v1]; exact X1

/-- **The program** gives a NaN lower end, or on finite nonzero arguments strict ends of
`atan2(y, x)` (over `pi` when `pi`). -/
theorem in_spec (nf pi : Bool) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN (inM nf m pi y x).1 = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        EnclX (inM nf m pi y x).1 (inM nf m pi y x).2.1 (angR pi y x) := by
  unfold inM
  dsimp only
  by_cases d : domW (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32)
  swap
  · rw [ite_eq_right d]; exact .inl (by unfold endsW; decide +kernel)
  rw [ite_eq_left d]
  obtain ⟨fx, x0⟩ := (dom_iff x).1 d.1
  obtain ⟨fy, y0⟩ := (dom_iff y).1 d.2
  by_cases c : pi = true ∧ wordOf x &&& 0x7fffffff#32 = wordOf y &&& 0x7fffffff#32
  · rw [ite_eq_left c]
    obtain ⟨hp, he⟩ := c
    subst hp
    right
    refine ⟨fy, fx, y0, x0, ?_⟩
    obtain ⟨f, v⟩ := diag_spec .nearest fy fx y0 x0 he
    have dg : endsW (diagW (wordOf x) (wordOf y)) (diagW (wordOf x) (wordOf y)) =
        (diagM .nearest (wordOf x) (wordOf y), diagM .nearest (wordOf x) (wordOf y), ()) := by
      have sy : wordOf y &&& 0x80000000#32 =
          if (wordOf y).toNat < (0x80000000#32).toNat then 0#32 else 0x80000000#32 := by
        generalize wordOf y = w
        have e : (0x80000000#32) = BitVec.twoPow 32 31 := by decide
        have b : w.getLsbD 31 = decide (2 ^ 31 ≤ w.toNat) := by
          rw [show w.getLsbD 31 = w.msb from (BitVec.msb_eq_getLsbD_last w).symm,
            BitVec.msb_eq_decide]
        rw [show (0x80000000#32).toNat = 2 ^ 31 by decide, e, BitVec.and_twoPow, b]
        by_cases c : w.toNat < 2 ^ 31
        · rw [ite_eq_left c, decide_eq_false (Nat.not_le.2 c)]; rfl
        · rw [ite_eq_right c, decide_eq_true (Nat.not_lt.1 c)]; rfl
      unfold diagW diagM sgnM endsW
      rw [sy]
      by_cases a : (wordOf x).toNat < (0x80000000#32).toNat <;>
        by_cases b : (wordOf y).toNat < (0x80000000#32).toNat <;>
        simp only [a, b, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
        decide +kernel
    rw [dg]
    change EnclX (diagM .nearest (wordOf x) (wordOf y)) (diagM .nearest (wordOf x) (wordOf y))
      (atan2R (F32.val y) (F32.val x) / Real.pi)
    rw [show atan2R (F32.val y) (F32.val x) / Real.pi =
      F32.val (diagM .nearest (wordOf x) (wordOf y)) from v.symm]
    exact F32.enclX_self f
  rw [ite_eq_right c]
  obtain ⟨A, hA, ft, fe, h, e0, e1, e2, -, t4, side, -⟩ := ang_spec nf pi m fy fx y0 x0
  have tl := ang_ge nf pi m fy fx y0 x0
  have s := (sgn_spec y).1
  have hA' : angR pi y x = val (sgnM (wordOf y)) * A := by cases pi <;> exact hA
  unfold cellM
  -- the sign
  have sg : (if decide (sgnM (wordOf y) < f64w 0) = true then -A else A) =
      val (sgnM (wordOf y)) * A := by
    have z : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
      obtain ⟨f, v⟩ := dec (w := 0) (q := 0) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    have i := lt_iff s.1 z.1
    rw [z.2] at i
    rcases s.2 with a | a
    · rw [a, one_mul, ite_eq_right]
      rw [decide_eq_true_iff, i, a]; norm_num
    · rw [a, neg_one_mul, ite_eq_left]
      rw [decide_eq_true_iff, i, a]; norm_num
  -- the bracket
  obtain ⟨fl, fh, L0, Lle, Hge, H16⟩ := bracket_spec m ft fe h e0 e1 e2 t4 tl
  generalize hT : angM nf m pi (wordOf x) (wordOf x &&& 0x7fffffff#32)
    (wordOf y &&& 0x7fffffff#32) = t at *
  generalize errM m (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) = e at *
  have l0 : (1 : ℝ) / 2 ^ 1000 ≤ val (sub64M m t (dM m t e)) := by
    refine le_trans ?_ L0
    refine le_trans ?_ (div_le_div_of_nonneg_right tl (by norm_num))
    rw [div_div, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold bndM
  by_cases n : pi = true ∧ mul64M m (sub64M m t (repM
      (decide ((wordOf x).toNat < (0x80000000#32).toNat))
      (decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat))))
      (sub64M m t (repM (decide ((wordOf x).toNat < (0x80000000#32).toNat))
      (decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat))))
      < f64w wT60
  swap
  · rw [ite_eq_right n, ite_eq_right n]
    have q := F32.cwM_spec fl fh l0 Lle Hge (H16.trans (by norm_num)) (decide (sgnM (wordOf y) < f64w 0))
    dsimp only at q
    rw [sg, ← hA'] at q
    exact q.imp_right fun q => ⟨fy, fx, y0, x0, q⟩
  rw [ite_eq_left n, ite_eq_left n]
  obtain ⟨hp, n⟩ := n
  obtain ⟨-, sd⟩ := side hp
  have fr : Fin64 (repM (decide ((wordOf x).toNat < (0x80000000#32).toNat))
      (decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat))) :=
    (side hp).1
  have en := near_rep m ft fr h e0 e1 (le_trans (by positivity) tl) t4 sd n (decide (sgnM (wordOf y) < f64w 0))
    (xpos := decide ((wordOf x).toNat < (0x80000000#32).toNat))
    (inv := decide ((wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat)) rfl
  rw [sg, ← hA'] at en
  exact .inr ⟨fy, fx, y0, x0, en⟩

end Mathri.Atan2.Any
