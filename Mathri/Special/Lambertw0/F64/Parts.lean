/-
The rows of the binary64 `lambertw0` and `lambertwm1` against the branches: `lnRow_spec` for a logarithm, `xRow_spec` for
`x` itself, `pRow_spec` for `p = √(2(ex + 1))`.
-/
module

public import Mathri.Special.Lambertw0.F64.Fn
import Mathri.Special.Digamma.F64.Cells
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Abs
import Mathri.Asinh.F64.Kernel

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Erf Mathri.Atan Mathri.Special.F64 Mathri.Special.Digamma.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The rows -/

private theorem rowU {T : List (BitVec 64)} {j k : ℕ} {C : RowCert} (h : rwOK T j k C = true) :
    rowOK (wAt T j 0) (wkW T (BitVec.ofNat 32 j <<< 4)) C = true ∧ C.k = k := by
  simp only [rwOK, Bool.and_eq_true] at h
  exact ⟨h.1, Nat.eq_of_beq_eq_true h.2⟩

private theorem center {wc : ℕ} {ws : List ℕ} {C : RowCert} (h : rowOK wc ws C = true) :
    Fin64 (f64w wc) ∧ val (f64w wc) = dq wc := by
  simp only [rowOK, Bool.and_eq_true] at h
  exact of_decodes (decodes_dq h.1.1.1.1.1.1.1.2)

set_option maxRecDepth 100000 in
private theorem ends_fin : ∀ n < 0x200, isFinW ((0x1f00 + n) * 2 ^ 49) = true := by decide +kernel

/-- **The row by the leading bits.** -/
theorem topR_spec {y : Binary64} (fy : Fin64 y) (h0 : 0 < val y) {u : BitVec 64} (hu : u.toNat = ExecFloat.Binary.toNatBits y)
    {k m : ℕ} (hk : 0x1f00 ≤ k) (hm : k + m < 0x2100) (lo : (topQ k : ℝ) ≤ val y) (hi : val y < topQ (k + m)) :
    ∃ j < m, (∀ i ≤ k, topR u (BitVec.ofNat 32 (k - i)) = BitVec.ofNat 32 (i + j) <<< 4) ∧
      (topQ (k + j) : ℝ) ≤ val y ∧ val y ≤ topQ (k + j + 1) := by
  have h64 := toNatBits_lt64 y
  have fin : ∀ n, 0x1f00 ≤ n → n < 0x2100 → wordAbs (n * 2 ^ 49) = topQ n := fun n a b => by
    have := ends_fin (n - 0x1f00) (by omega)
    rw [show 0x1f00 + (n - 0x1f00) = n by omega] at this
    exact wordAbs_dq this (by omega) (by omega)
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign y fy).2.1 (not_lt.1 h); linarith only [this, h0]
  have hmo : ExecFloat.Binary.toNatBits y % 2 ^ 63 = ExecFloat.Binary.toNatBits y := Nat.mod_eq_of_lt hs
  have cmp := fun c (hc : 2 ^ 52 ≤ c) => word_cmp fy (c := c) hc
  have ge := fun c (hc : 2 ^ 52 ≤ c) => word_ge fy (c := c) hc
  rw [hmo, abs_of_pos h0] at cmp ge
  have a1 : k * 2 ^ 49 ≤ ExecFloat.Binary.toNatBits y := by
    by_contra h
    have := (cmp (k * 2 ^ 49) (by omega)).1 (not_le.1 h)
    rw [fin k hk (by omega)] at this; linarith only [this, lo]
  have a2 : ExecFloat.Binary.toNatBits y < (k + m) * 2 ^ 49 := by
    by_contra h
    have := ge ((k + m) * 2 ^ 49) (by omega) h
    rw [fin (k + m) (by omega) (by omega)] at this; linarith only [this, hi]
  obtain ⟨j, hj⟩ : ∃ j, ExecFloat.Binary.toNatBits y / 2 ^ 49 = k + j := ⟨ExecFloat.Binary.toNatBits y / 2 ^ 49 - k, by omega⟩
  refine ⟨j, by omega, fun i hi' => ?_, ?_, ?_⟩
  · unfold topR
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow, hj,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [← fin (k + j) (by omega) (by omega)]
    exact ge _ (by omega) (by omega)
  · rw [← fin (k + j + 1) (by omega) (by omega)]
    have hlt : ExecFloat.Binary.toNatBits y < (k + j + 1) * 2 ^ 49 :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).1 (by rw [hj]; exact Nat.lt_succ_self _)
    exact ((cmp ((k + j + 1) * 2 ^ 49) (by omega)).1 hlt).le

/-- **The row of a logarithm.** -/
theorem lnRow_spec (b : Bool) {T : List (BitVec 64)} {j k : ℕ} {C : RowCert} {lo hi : ℚ} (h : rwOK T j k C = true)
    (hg : gapOK lo hi (dq (wAt T j 0)) C = true) {lh ll : Binary64} {L v w : ℝ} (f1 : Fin64 lh) (f2 : Fin64 ll)
    (e1 : |val lh + val ll - L| ≤ |L| / 2 ^ 61) (e2 : |val ll| ≤ |L| / 2 ^ 11) (hv : |v - val lh| ≤ 1 / 2 ^ 42)
    (v1 : (lo : ℝ) ≤ v) (v2 : v ≤ hi) (hL : |L| ≤ 2 ^ 20) (hw : Eqn k L w) (hw1 : w ≤ 2 ^ 63) :
    Fin64 (lnRow b T (BitVec.ofNat 32 j <<< 4) lh ll) ∧
      |val (lnRow b T (BitVec.ofNat 32 j <<< 4) lh ll) - C.σ * w| ≤ ulp (C.σ * w) := by
  obtain ⟨hr, rfl⟩ := rowU h
  obtain ⟨fc, vc⟩ := center hr
  obtain ⟨g1, g2, g3⟩ := gap_spec hg f1 f2 fc vc e1 e2 hv v1 v2 hL
  exact rowOK_spec b hr g2 g1 g3 (by rw [add_sub_cancel]; exact hw) hw1

/-- **The row of `x`.** -/
theorem xRow_spec (b : Bool) {T : List (BitVec 64)} {j : ℕ} {C : RowCert} {lo hi : ℚ} (h : rwOK T j 2 C = true)
    (hg : xOK lo hi (dq (wAt T j 0)) C = true) {x : Binary64} {w : ℝ} (fx : Fin64 x) (h1 : (lo : ℝ) ≤ -val x)
    (h2 : -val x ≤ hi) (h3 : -val x ≤ 1) (hw : Eqn 2 (val x) w) (hw1 : w ≤ 2 ^ 63) :
    Fin64 (wRow b T (BitVec.ofNat 32 j <<< 4) (x - f64w (rwAt T (BitVec.ofNat 32 j <<< 4) 0))) ∧
      |val (wRow b T (BitVec.ofNat 32 j <<< 4) (x - f64w (rwAt T (BitVec.ofNat 32 j <<< 4) 0))) - -w| ≤ ulp (-w) := by
  obtain ⟨hr, hk⟩ := rowU h
  obtain ⟨fc, vc⟩ := center hr
  simp only [xOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hg
  have a1' := (Rat.cast_le (K := ℝ)).2 a1
  have a2' := (Rat.cast_le (K := ℝ)).2 a2
  have a3' := (Rat.cast_le (K := ℝ)).2 a3
  have a4' := (Rat.cast_le (K := ℝ)).2 a4
  push_cast at a1' a2' a3' a4'
  have hr2 : |val x - dq (wAt T j 0)| ≤ C.r := by
    rw [abs_le]; constructor <;> linarith only [a1', a2', h1, h2]
  have ex := sterbenz (onGrid_neg (onGrid_val fc)) (onGrid_neg (onGrid_val fx)) (by rw [vc]; linarith only [a3', h1])
    (by rw [vc]; linarith only [a4', h2])
  rw [show -val (f64w (wAt T j 0)) - -val x = val x - val (f64w (wAt T j 0)) by ring] at ex
  obtain ⟨g1, g2⟩ := sub_ok fx fc (by
    rw [vc]; have := abs_le.1 hr2
    rw [abs_le]; constructor <;> linarith only [a3', a4', h1, h2, h3])
  rw [ex, vc] at g2
  have k := rowOK_spec b hr g1 (Z := val x - dq (wAt T j 0)) (w := w) (by rw [← C.r_cast]; exact hr2)
    (by rw [g2, sub_self, abs_zero]; positivity) (by rw [hk, add_sub_cancel]; exact hw) hw1
  have s : (C.σ : ℝ) * w = -w := by unfold RowCert.σ; rw [hk]; norm_num
  rw [s] at k
  exact k

/-- What is checked of the `m` rows of `p` from the row `K`. -/
def PRows (T : List (BitVec 64)) (K k m : ℕ) : Prop :=
  (∃ C : RowCert, row0OK (wAt T K 0) (wkW T (BitVec.ofNat 32 K <<< 4)) C = true ∧ C.k = k ∧ isFinW (wAt T K 14) = true ∧
      p0OK (dq (wAt T K 14)) C = true) ∧
    ∀ i, 1 ≤ i → i < m → ∃ C, rwOK T (K + i) k C = true ∧ isFinW (wAt T (K + i) 14) = true ∧
      pOK i (dq (wAt T (K + i) 0)) (dq (wAt T (K + i) 14)) C = true

theorem pRow_spec (b : Bool) {T : List (BitVec 64)} {K k m : ℕ} (H : PRows T K k m) (hk : k = 3 ∨ k = 4) {x : Binary64} {w : ℝ}
    (fx : Fin64 x) (h0 : -(Real.exp 1)⁻¹ ≤ val x) (h1 : val x ≤ -(3 / 20)) (hm : pR (val x) ^ 2 < ((m : ℝ) / 16 - 1 / 30) ^ 2)
    (hm1 : 1 ≤ m) (hw : Eqn k (pR (val x)) w) (hw1 : w ≤ 2 ^ 63) :
    Fin64 (pRow b T (BitVec.ofNat 32 K) x) ∧ |val (pRow b T (BitVec.ofNat 32 K) x) - -w| ≤ ulp (-w) := by
  obtain ⟨f1, f2, p0, p1, p2, p3, p4⟩ := pq_spec b fx h0 h1
  obtain ⟨j, -, hj, hd, -, -⟩ := row_red f1 (by linarith only [p0]) (by linarith only [p1])
  have hr : (rwJ (pq b x).1 + BitVec.ofNat 32 K) <<< 4 = BitVec.ofNat 32 (K + j) <<< 4 := by
    rw [hj, ← BitVec.ofNat_add, Nat.add_comm]
  unfold pRow
  dsimp only
  rw [hr]
  have pp0 : 0 < pR (val x) := lt_of_lt_of_le (by positivity) p2
  have e3 := abs_le.1 p3
  have e4 := abs_le.1 p4
  have d1 := abs_le.1 hd
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hp : pR (val x) < m / 16 - 1 / 30 := lt_of_pow_lt_pow_left₀ 2 (by linarith only [hm1']) hm
  have hjm : j < m := by
    by_contra hc
    have hc' : (m : ℝ) ≤ j := by exact_mod_cast not_lt.1 hc
    have a : (m : ℝ) / 16 - 1 / 32 ≤ val (pq b x).1 := by linarith only [d1.1, hc']
    have a2 := mul_self_le_mul_self (by linarith only [hm1']) a
    have p5 : pR (val x) ≤ 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith only [h, e3.1, e4.2, p0, p1]
    nlinarith only [a2, hp, pp0, hm1', e3.1, e3.2, e4.1, e4.2, hm, p5]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · obtain ⟨C, c1, c2, c3, c4⟩ := H.1
    rw [Nat.add_zero]
    have c1' := c1
    simp only [row0OK, Bool.and_eq_true, decide_eq_true_eq] at c1'
    obtain ⟨fc, vc⟩ := of_decodes (decodes_dq c1'.1.1.1.1.1.1.1.1.1.1.1.2)
    rw [c1'.1.1.1.1.1.1.1.1.1.2, Rat.cast_zero] at vc
    obtain ⟨fv, vv⟩ := of_decodes (decodes_dq c3)
    rw [Nat.cast_zero, zero_div, sub_zero] at d1
    obtain ⟨g1, g2, g3⟩ := pz_zero c4 f1 f2 fc vc fv vv (lt_of_lt_of_le (by positivity) p0) p2 p3 p4 d1.2
    exact row0OK_spec b c1 g2 (le_trans (by norm_num) p2) g1 g3 (by rw [c2]; exact hw) hw1
  · obtain ⟨C, c1, c3, c4⟩ := H.2 j hj1 hjm
    obtain ⟨hr, hC⟩ := rowU c1
    obtain ⟨fc, vc⟩ := center hr
    obtain ⟨fv, vv⟩ := of_decodes (decodes_dq c3)
    obtain ⟨g1, g2, g3⟩ := pz_spec hj1 c4 f1 f2 fc vc fv vv p1 pp0 p3 p4 hd
    have k' := rowOK_spec b hr g2 g1 g3 (w := w) (by rw [hC, add_sub_cancel]; exact hw) hw1
    have s : (C.σ : ℝ) * w = -w := by
      unfold RowCert.σ; rw [hC, ite_eq_right (by omega)]; push_cast; ring
    rw [s] at k'
    exact k'

/-! ## The branches in the arguments -/

private theorem p_log {x : ℝ} (h0 : -(Real.exp 1)⁻¹ ≤ x) (h1 : x < 0) :
    Real.log (1 - pR x ^ 2 / 2) - 1 = Real.log (-x) := by
  have e0 := Real.exp_pos 1
  have : 0 ≤ 2 * (Real.exp 1 * x + 1) := by
    have := mul_le_mul_of_nonneg_left h0 e0.le
    rw [mul_neg, mul_inv_cancel₀ e0.ne'] at this; linarith only [this]
  unfold pR
  rw [Real.sq_sqrt this, show 1 - 2 * (Real.exp 1 * x + 1) / 2 = Real.exp 1 * -x by ring,
    Real.log_mul e0.ne' (by linarith only [h1]), Real.log_exp]
  ring

/-- `x > 0`. -/
theorem eqn0 {x : ℝ} (h : 0 < x) : Eqn 0 (Real.log x) (lambertW0 x) := by
  obtain ⟨-, e⟩ := lambertW0_spec (x := x) (by have := inv_pos.2 (Real.exp_pos 1); linarith only [this, h])
  have w0 : 0 < lambertW0 x := by
    rw [← e] at h; exact pos_of_mul_pos_left h (Real.exp_pos _).le
  refine ⟨w0, ?_⟩
  rw [ite_eq_left rfl]
  conv_rhs => rw [← e, Real.log_mul w0.ne' (Real.exp_pos _).ne', Real.log_exp]

private theorem neg_log {x W : ℝ} (hx : x < 0) (e : W * Real.exp W = x) : 0 < -W ∧ Real.log (-W) - -W = Real.log (-x) := by
  have w0 : 0 < -W := by
    rw [← e] at hx
    have : 0 < -W * Real.exp W := by linarith only [hx]
    exact pos_of_mul_pos_left this (Real.exp_pos _).le
  refine ⟨w0, ?_⟩
  rw [← e, ← neg_mul, Real.log_mul w0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- `x < 0` on the principal branch. -/
theorem eqn23 {x : ℝ} (h0 : -(Real.exp 1)⁻¹ ≤ x) (h1 : x < 0) : Eqn 2 x (-lambertW0 x) ∧ Eqn 3 (pR x) (-lambertW0 x) := by
  obtain ⟨g, e⟩ := lambertW0_spec h0
  obtain ⟨w0, l⟩ := neg_log h1 e
  have g' : -lambertW0 x ≤ 1 := by linarith only [g]
  refine ⟨⟨w0, ?_⟩, ⟨w0, ?_⟩⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact ⟨l, g'⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, p_log h0 h1]; exact ⟨l, g'⟩

/-- The other branch. -/
theorem eqn14 {x : ℝ} (h0 : -(Real.exp 1)⁻¹ ≤ x) (h1 : x < 0) :
    Eqn 1 (-Real.log (-x)) (-lambertWm1 x) ∧ Eqn 4 (pR x) (-lambertWm1 x) := by
  obtain ⟨g, e⟩ := lambertWm1_spec h0 h1
  obtain ⟨w0, l⟩ := neg_log h1 e
  have g' : 1 ≤ -lambertWm1 x := by linarith only [g]
  refine ⟨⟨w0, ?_⟩, ⟨w0, ?_⟩⟩
  · rw [ite_eq_right (by decide), ite_eq_left rfl, neg_neg]; exact ⟨l, g'⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), p_log h0 h1]
    exact ⟨l, g'⟩

theorem Eqn.le_one {a w : ℝ} (h : Eqn 2 a w) : w ≤ 1 := by
  obtain ⟨-, h⟩ := h
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
  exact h.2

theorem pR_sq {x : ℝ} (h0 : -(Real.exp 1)⁻¹ ≤ x) : pR x ^ 2 = 2 * (Real.exp 1 * x + 1) := by
  have e0 := Real.exp_pos 1
  unfold pR
  refine Real.sq_sqrt ?_
  have := mul_le_mul_of_nonneg_left h0 e0.le
  rw [mul_neg, mul_inv_cancel₀ e0.ne'] at this; linarith only [this]

/-! ## Words -/

theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

theorem wa60 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
theorem wa16 : wordAbs 0x3fb0000000000000 = 1 / 16 := by unfold wordAbs; norm_num
theorem wa4 : wordAbs 0x3fd0000000000000 = 1 / 4 := by unfold wordAbs; norm_num

/-- `1/e` lies below the double with the word `0x3fd78b56362cef38`, and above the one before it. -/
theorem below_e : (Real.exp 1)⁻¹ < wordAbs 0x3fd78b56362cef38 ∧ wordAbs 0x3fd78b56362cef37 < (Real.exp 1)⁻¹ := by
  have h := abs_le.1 e_near
  have e0 := Real.exp_pos 1
  constructor
  · rw [show wordAbs 0x3fd78b56362cef38 = 828390857088487 / 2251799813685248 by unfold wordAbs; norm_num,
      inv_lt_comm₀ e0 (by norm_num)]
    linarith only [h.1]
  · rw [show wordAbs 0x3fd78b56362cef37 = 6627126856707895 / 18014398509481984 by unfold wordAbs; norm_num,
      lt_inv_comm₀ (by norm_num) e0]
    linarith only [h.2]

/-- `x < -1/e` by its word. -/
theorem out_e {x : Binary64} (fx : Fin64 x) (x0 : val x < 0) (h : val x < -(Real.exp 1)⁻¹) :
    0x3fd78b56362cef38 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra hc
  have c := word_cmp fx (c := 0x3fd78b56362cef37) (by norm_num)
  rw [abs_of_neg x0] at c
  have E := below_e.2
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (not_le.1 hc)) with h' | h'
  · linarith only [c.1 h', E, h]
  · linarith only [c.2.1 h', E, h]

/-- `|x| < 2^-60`: `x`. -/
theorem tiny_spec {x : Binary64} (fx : Fin64 x) (h : |val x| < 1 / 2 ^ 60)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000) :
    Fin64 (slow0 x) ∧ |val (slow0 x) - lambertW0 (val x)| ≤ ulp (lambertW0 (val x)) := by
  unfold slow0
  rw [sp64_absW, ite_eq_left (show _ < bT.toNat from hw)]
  refine ⟨fx, ?_⟩
  have he : -(Real.exp 1)⁻¹ ≤ val x := by
    have a := Real.exp_one_lt_d9
    have : (1 : ℝ) / 4 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith only [a]
    have b := (abs_lt.1 h).1
    norm_num at b; linarith only [this, b]
  obtain ⟨w1, e⟩ := lambertW0_spec he
  set w := lambertW0 (val x)
  have hu := ulp_ge w
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have a0 := abs_nonneg w
  have ws : |w| ≤ 3 / 2 ^ 60 := by
    have a : |w| = |val x| * Real.exp (-w) := by
      rw [← e, abs_mul, abs_of_pos (Real.exp_pos w), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have b : Real.exp (-w) ≤ 3 := (Real.exp_le_exp.2 (by linarith only [w1] : -w ≤ 1)).trans (by
      have := Real.exp_one_lt_d9; linarith only [this])
    rw [a]
    have := mul_le_mul h.le b (Real.exp_pos _).le (by positivity)
    linarith only [this]
  have hb := Real.abs_exp_sub_one_le (x := w) (ws.trans (by norm_num))
  have d : val x - w = w * (Real.exp w - 1) := by rw [← e]; ring
  rw [d, abs_mul]
  have := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left ws (by norm_num))) a0
  refine this.trans (le_trans ?_ hu)
  linarith only [a0]

end Mathri.Special.Lambertw0.F64
