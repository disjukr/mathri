/-
The argument of the incomplete elliptic integrals (docs/ellint64.md): for `x ≥ 2^-26`, `x = nπ + σr` with `r` in `[0, π/2]`,
`sin r` and `cos r` in pairs and `σ` (`argF`, `argF_ok`), on the reduction and the kernel of `ci`.
-/
module

public import Mathri.Special.F64.EllStart
public import Mathri.Special.F64.EllLast
public import Mathri.Special.Ci.F64.FarIR
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.CR.Fast
import Mathri.Sin.F64.NoFma.FnCW
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.Cos.F64.Fn
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Sin Mathri.NoFma Mathri.Special.Ci.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The sign bit. -/
def sgB (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64

/-- The sign flipped by a sign bit. -/
def sgX (x : Binary64) (s : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ^^^ s).toNat

/-- `|sin x|`, `|cos x|` and the sign of `tan x`. -/
def argF (b : Bool) (x : Binary64) : Pair × Pair × Binary64 :=
  let r := redF b x
  let S := kp r.1 r.2.1 r.2.2
  let C := kp (r.1 + 64#32) r.2.1 r.2.2
  (pF2 (sgX S.1 (sgB S.1)) (sgX S.2 (sgB S.1)), pF2 (sgX C.1 (sgB C.1)) (sgX C.2 (sgB C.1)),
    ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 ||| (sgB S.1 ^^^ sgB C.1)).toNat)

/-- `Mathri.Special.Ci.F64.redF_ok` from `2^-26` on. -/
theorem redF_ok26 (b : Bool) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 26 ≤ val x) :
    ∃ K : ℤ, ((redF b x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (redF b x).2.1 ∧ Fin64 (redF b x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧ |val (redF b x).2.1| ≤ 1 / 80 ∧
      |val (redF b x).2.2| ≤ 1 / 2 ^ 51 * |val (redF b x).2.1| + 1 / 2 ^ 76 ∧
      (val (redF b x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (redF b x).2.1|) ∧
      |val (redF b x).2.1 + val (redF b x).2.2 - (val x - K * Real.pi / 128)| ≤
        1 / 2 ^ 69 * |val x - K * Real.pi / 128| + 1 / 2 ^ 126 := by
  have a : |val x| = val x := abs_of_pos (lt_of_lt_of_le (by positivity) h1)
  have h27 : 1 / 2 ^ 27 ≤ |val x| := by rw [a]; exact le_trans (by norm_num) h1
  cases b
  · exact nfRed_ok hx h27
  · unfold redF
    rw [ite_eq_left rfl, F64.word64_abs_toNat, show (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 from rfl]
    split_ifs with hc
    · have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hhi
      obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := c64CW_ok hx h27 hhi
      refine ⟨K, cw_idx k1, k2, k3, k4, k5, k6, k7, k8.trans ?_⟩
      have := abs_nonneg (val x - K * Real.pi / 128)
      norm_num; linarith only [this]
    · obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := nfPH_spec hx (by rw [a]; exact h1)
      rw [a] at k4 k8
      exact ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩

/-- A pair near `X` with the sign of `X` taken away. -/
theorem abs_pair {S : Pair} {X : ℝ} (f1 : Fin64 S.1) (f2 : Fin64 S.2) (h : |val S.1 + val S.2 - X| ≤ 41 / 2 ^ 64 * |X|) (h2 : |val S.2| ≤ 1 / 2 ^ 10 * |X|)
    (X0 : 1 / 2 ^ 61 ≤ |X|) (X1 : |X| ≤ 1) :
    Prn 0 62 (pF2 (sgX S.1 (sgB S.1)) (sgX S.2 (sgB S.1))) (pv2 (pF2 (sgX S.1 (sgB S.1)) (sgX S.2 (sgB S.1)))) ∧
      |pv2 (pF2 (sgX S.1 (sgB S.1)) (sgX S.2 (sgB S.1))) - (|X|)| ≤ 41 / 2 ^ 64 * |X| ∧ sgB S.1 = if 0 < X then 0#64 else 0x8000000000000000#64 := by
  have Xp : 0 < |X| := lt_of_lt_of_le (by positivity) X0
  have a := abs_le.1 h
  have c := abs_le.1 h2
  have w := val_word_sign S.1 f1
  have lt := toNatBits_lt64 S.1
  obtain ⟨σ, hσ, e1, e2, g1, g2, hs⟩ : ∃ σ : ℝ, X = σ * |X| ∧ val (sgX S.1 (sgB S.1)) = σ * val S.1 ∧ val (sgX S.2 (sgB S.1)) = σ * val S.2 ∧
      Fin64 (sgX S.1 (sgB S.1)) ∧ Fin64 (sgX S.2 (sgB S.1)) ∧ (σ = 1 ∧ 0 < X ∧ sgB S.1 = 0#64 ∨ σ = -1 ∧ X < 0 ∧ sgB S.1 = 0x8000000000000000#64) := by
    unfold sgB
    rw [sp64_sign_mask _ lt]
    have z : ∀ y : Binary64, sgX y 0#64 = y := fun y => by
      unfold sgX
      rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y), ExecFloat.Binary.ofNatBits_toNatBits]
    have n : ∀ y : Binary64, sgX y 0x8000000000000000#64 = -y := fun y => sp64_xor_neg y
    split_ifs with hw
    · have p := w.1 hw
      have : 0 < X := by
        by_contra q
        have q' := abs_of_nonpos (not_lt.1 q)
        linarith only [a.2, c.1, p, q', Xp]
      exact ⟨1, by rw [one_mul, abs_of_pos this], by rw [z, one_mul], by rw [z, one_mul], by rwa [z], by rwa [z], .inl ⟨rfl, this, rfl⟩⟩
    · have p := w.2.1 (not_lt.1 hw)
      have : X < 0 := by
        by_contra q
        have q' := abs_of_nonneg (not_lt.1 q)
        linarith only [a.1, c.2, p, q', Xp]
      exact ⟨-1, by rw [abs_of_neg this]; ring, by rw [n, val_neg f1]; ring, by rw [n, val_neg f2]; ring, by rw [n]; exact neg_fin f1, by rw [n]; exact neg_fin f2,
        .inr ⟨rfl, this, rfl⟩⟩
  have σ1 : |σ| = 1 := by rcases hs with h | h <;> rw [h.1] <;> norm_num
  have σσ : σ * σ = 1 := by rcases hs with h | h <;> rw [h.1] <;> norm_num
  have e : val (sgX S.1 (sgB S.1)) + val (sgX S.2 (sgB S.1)) - |X| = σ * (val S.1 + val S.2 - X) := by
    rw [e1, e2]; linear_combination |X| * σσ + σ * hσ
  have k : |val (sgX S.1 (sgB S.1)) + val (sgX S.2 (sgB S.1)) - (|X|)| ≤ 41 / 2 ^ 64 * |X| := by rw [e, abs_mul, σ1, one_mul]; exact h
  have k2 : |val (sgX S.2 (sgB S.1))| ≤ 1 / 2 ^ 10 * |X| := by rw [e2, abs_mul, σ1, one_mul]; exact h2
  have k' := abs_le.1 k
  have k2' := abs_le.1 k2
  have p := f2_own (n := 62) g1 g2 (by linarith only [k'.1, k2'.2, Xp]) (by linarith only [k'.1, k2, k2'.2, Xp]) (by linarith only [k'.2, k2'.1, X1])
    (by linarith only [k'.1, X0, Xp, (by norm_num : (1 : ℝ) / 2 ^ 62 = 1 / 2 ^ 61 / 2)]) (by norm_num)
  have pe : pv2 (pF2 (sgX S.1 (sgB S.1)) (sgX S.2 (sgB S.1))) = val (sgX S.1 (sgB S.1)) + val (sgX S.2 (sgB S.1)) := by
    have := p.err
    rw [zero_div, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  refine ⟨by rw [pe]; exact p, by rw [pe]; exact k, ?_⟩
  rcases hs with h | h
  · rw [ite_eq_left h.2.1]; exact h.2.2
  · rw [ite_eq_right (not_lt.2 h.2.1.le)]; exact h.2.2

/-- **The argument.** -/
theorem argF_ok (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ val x) :
    ∃ (r σ : ℝ) (n : ℕ), SCOK (argF b x).1 (argF b x).2.1 r ∧ Fin64 (argF b x).2.2 ∧ val (argF b x).2.2 = σ ∧ (σ = 1 ∨ σ = -1) ∧
      val x = n * Real.pi + σ * r ∧ (n = 0 → σ = 1) := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have ax : |val x| = val x := abs_of_pos xp
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := redF_ok26 b fx h0
  have hk : NfKerPOK (nfCRKP Mathri.Sin.F64.TableData.T.ws) := nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok
  have l1 := Mathri.Sin.d1_sin_lower (onGrid_val fx) (by rw [ax]; exact h0) (Mathri.Sin.abs_val_lt_1024 fx)
  have l2 := Mathri.Cos.d1_cos_lower (onGrid_val fx) (Mathri.Sin.abs_val_lt_1024 fx)
  have hS := hk (X := val x) (r := val x - K * Real.pi / 128) k1 k2 k3 k5 k6 k7 (by congr 1; ring) k4 k8 l1
  have hC := hk (X := val x + Real.pi / 2) (r := val x - K * Real.pi / 128) (Mathri.Cos.idx_add64 k1) k2 k3 k5 k6 k7
    (by congr 1; push_cast; ring) k4 k8 (by rwa [Real.sin_add_pi_div_two])
  rw [Real.sin_add_pi_div_two] at hC
  obtain ⟨s1, s2, s3⟩ := abs_pair (S := kp (redF b x).1 (redF b x).2.1 (redF b x).2.2) hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 l1 (Real.abs_sin_le_one _)
  obtain ⟨c1, c2, c3⟩ := abs_pair (S := kp ((redF b x).1 + 64#32) (redF b x).2.1 (redF b x).2.2) hC.1 hC.2.1 hC.2.2.1 hC.2.2.2 l2 (Real.abs_cos_le_one _)
  have pp := Real.pi_pos
  -- the nearest multiple of `π`
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = round (val x / Real.pi) := ⟨_, rfl⟩
  have hd := abs_sub_round (val x / Real.pi)
  rw [← hN] at hd
  obtain ⟨d, hD⟩ : ∃ d, d = val x - N * Real.pi := ⟨_, rfl⟩
  have dd : |d| ≤ Real.pi / 2 := by
    rw [hD, show val x - N * Real.pi = (val x / Real.pi - N) * Real.pi by field_simp, abs_mul, abs_of_pos pp]
    have := mul_le_mul_of_nonneg_right hd pp.le; linarith only [this]
  have dd' := abs_le.1 dd
  have N0 : 0 ≤ N := by
    by_contra q
    have : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    have := mul_le_mul_of_nonneg_right this pp.le
    linarith only [dd'.2, hD, this, xp, pp]
  have xd : val x = d + N * Real.pi := by rw [hD]; ring
  have as : |Real.sin (val x)| = Real.sin |d| := by
    rw [xd, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases abs_cases d with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith only [dd'.2, pp]))
    · rw [e, Real.sin_neg]; exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le (by linarith only [dd'.1, pp]))
  have cd0 : 0 ≤ Real.cos d := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [dd'.1]) dd'.2
  have ac : |Real.cos (val x)| = Real.cos |d| := by
    rw [xd, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Real.cos_abs, abs_of_nonneg cd0]
  have d0 : d ≠ 0 := fun q => by
    rw [as, q, abs_zero, Real.sin_zero] at l1; exact absurd l1 (not_le.2 (by positivity))
  rw [as] at s2
  rw [ac] at c2 l2
  have co : 0 < Real.cos |d| := lt_of_lt_of_le (by positivity) l2
  obtain ⟨σ, hσ, σ1, hv⟩ : ∃ σ : ℝ, d = σ * |d| ∧ (σ = 1 ∧ 0 < d ∨ σ = -1 ∧ d < 0) ∧ Fin64 (argF b x).2.2 ∧ val (argF b x).2.2 = σ := by
    have o1 := of_decodes (show decodes 0x3ff0000000000000 1 = true by decide +kernel)
    have o2 := of_decodes (show decodes 0xbff0000000000000 (-1) = true by decide +kernel)
    have w : (argF b x).2.2 = ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 ||| ((if 0 < Real.sin (val x) then 0#64 else 0x8000000000000000#64) ^^^
        (if 0 < Real.cos (val x) then 0#64 else 0x8000000000000000#64))).toNat := by rw [← s3, ← c3]; rfl
    rw [w]
    -- the sign of `sin·cos` is that of `d`
    have sc : Real.sin (val x) * Real.cos (val x) = Real.sin d * Real.cos d := by
      have q := Real.sin_two_mul (val x)
      have q2 := Real.sin_two_mul d
      have q3 : Real.sin (2 * val x) = Real.sin (2 * d) := by
        rw [xd, show 2 * (d + N * Real.pi) = 2 * d + N * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
      linarith only [q, q2, q3]
    have cd : 0 < Real.cos d := by rwa [Real.cos_abs] at co
    have sn : Real.sin (val x) ≠ 0 := fun q => by rw [q, abs_zero] at as; rw [← as] at s2; rw [q, abs_zero] at l1; exact absurd l1 (not_le.2 (by positivity))
    have cn : Real.cos (val x) ≠ 0 := fun q => by rw [q, abs_zero] at ac; exact absurd ac.symm co.ne'
    rcases lt_or_gt_of_ne d0 with q | q
    · refine ⟨-1, by rw [abs_of_neg q]; ring, .inr ⟨rfl, q⟩, ?_⟩
      have sd : Real.sin d < 0 := Real.sin_neg_of_neg_of_neg_pi_lt q (by linarith only [dd'.1, pp])
      have m := mul_neg_of_neg_of_pos sd cd
      rw [← sc] at m
      rcases mul_neg_iff.1 m with ⟨u, v⟩ | ⟨u, v⟩
      · rw [ite_eq_left u, ite_eq_right (not_lt.2 v.le)]
        exact ⟨o2.1, by have := o2.2; push_cast at this; exact this⟩
      · rw [ite_eq_right (not_lt.2 u.le), ite_eq_left v]
        exact ⟨o2.1, by have := o2.2; push_cast at this; exact this⟩
    · refine ⟨1, by rw [abs_of_pos q]; ring, .inl ⟨rfl, q⟩, ?_⟩
      have sd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi q (by linarith only [dd'.2, pp])
      have m := mul_pos sd cd
      rw [← sc] at m
      rcases mul_pos_iff.1 m with ⟨u, v⟩ | ⟨u, v⟩
      · rw [ite_eq_left u, ite_eq_left v]
        exact ⟨o1.1, by have := o1.2; push_cast at this; exact this⟩
      · rw [ite_eq_right (not_lt.2 u.le), ite_eq_right (not_lt.2 v.le)]
        exact ⟨o1.1, by have := o1.2; push_cast at this; exact this⟩
  refine ⟨|d|, σ, N.toNat, ⟨abs_pos.2 d0, dd, co, s1, c1, s2, c2⟩, hv.1, hv.2, σ1.imp And.left And.left, ?_, fun q => ?_⟩
  · have : ((N.toNat : ℕ) : ℝ) = N := by exact_mod_cast Int.toNat_of_nonneg N0
    rw [this, ← hσ, xd]; ring
  · have z : N = 0 := by omega
    rw [z, Int.cast_zero, zero_mul, sub_zero] at hD
    rcases σ1 with h | h
    · exact h.1
    · linarith only [h.2, hD, xp]

end Mathri.Special.F64
