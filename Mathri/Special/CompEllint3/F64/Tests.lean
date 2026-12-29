/-
The tests of `Mathri.Special.CompEllint3.F64.Fn` on words, and its value for `n > 1` and a tiny `k` (`pi_tiny`).
-/
module

public import Mathri.Special.CompEllint3.F64.Fn
import Mathri.Special.CompEllint3.F64.Word
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Special.F64.DqDiv
import Mathri.Special.Real.CelPi
import Mathri.Special.Real.CelSize
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm)

set_option exponentiation.threshold 2000

theorem and_sgn (w : BitVec 64) : w &&& wSgn = 0#64 ↔ w.toNat < 2 ^ 63 := by
  have h := w.isLt
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show wSgn.toNat = 2 ^ 63 by decide, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro g; by_contra c
    rw [show w.toNat / 2 ^ 63 = 1 by omega] at g
    exact absurd g (by decide)
  · intro g; rw [Nat.div_eq_of_lt g]; decide

theorem or_zero (x y : BitVec 64) : x ||| y = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor <;> ext i hi <;> have := congrArg (fun w => w.getLsbD i) h <;> simp at this ⊢ <;> tauto
  · rintro ⟨rfl, rfl⟩; rfl

theorem below_iff {a c : BitVec 64} (ha : a.toNat < 2 ^ 63) (hc : c.toNat < 2 ^ 63) : (c - a) &&& wSgn = 0#64 ↔ a.toNat ≤ c.toNat := by
  rw [and_sgn, BitVec.toNat_sub]; omega

theorem aw_lt (x : Binary64) : (aw x).toNat < 2 ^ 63 := by rw [aw_toNat]; exact Nat.mod_lt _ (by norm_num)

theorem aw_fin (x : Binary64) : (aw x).toNat ≤ wMaxF.toNat ↔ Fin64 x := by
  have h := toNatBits_lt64 x
  show _ ↔ ExecFloat.Binary.isFinite x = true
  rw [aw_toNat, fin_iff_word64, show wMaxF.toNat = 2047 * 2 ^ 52 - 1 by decide]; omega

theorem aw_below (k : Binary64) : (aw k).toNat ≤ wBelow.toNat ↔ Fin64 k ∧ |val k| < 1 := by
  have e : wUnit.toNat = wBelow.toNat + 1 := by decide
  constructor
  · intro h
    have fk : Fin64 k := (aw_fin k).1 (h.trans (by decide))
    obtain ⟨a, b⟩ := aw_one fk
    refine ⟨fk, lt_of_le_of_ne (not_lt.1 fun g => ?_) fun g => ?_⟩
    · have := a.2 g; omega
    · have := congrArg BitVec.toNat (b.2 g); omega
  · rintro ⟨fk, h⟩
    obtain ⟨a, b⟩ := aw_one fk
    by_contra c
    rcases lt_or_eq_of_le (show wUnit.toNat ≤ (aw k).toNat by omega) with t | t
    · exact absurd (a.1 t) h.asymm
    · exact h.ne (b.1 (BitVec.eq_of_toNat_eq t.symm))

theorem pi3_cond (k n : Binary64) : (wBelow - aw k ||| (wMaxF - aw n)) &&& wSgn = 0#64 ↔ (Fin64 k ∧ |val k| < 1) ∧ Fin64 n := by
  rw [BitVec.and_or_distrib_right, or_zero, below_iff (aw_lt k) (by decide), below_iff (aw_lt n) (by decide), aw_below, aw_fin]

/-- `n = 1` by its word. -/
theorem bw_one {n : Binary64} (fn : Fin64 n) : bw n = wUnit ↔ val n = 1 := by
  have o := dq_one_ok
  have ow : ofW wUnit = d64 0x3ff0000000000000 := rfl
  constructor
  · intro h
    have : ofW (bw n) = n := by unfold ofW; rw [bw_toNat]; exact ExecFloat.Binary.ofNatBits_toNatBits n
    rw [← this, h, ow]; exact o.2
  · intro h
    have a := (aw_one fn).2.2 (by rw [h, abs_one])
    have t := congrArg BitVec.toNat a
    rw [aw_toNat] at t
    have s := (val_word_sign n fn).2.1
    have l := toNatBits_lt64 n
    have : ExecFloat.Binary.toNatBits n < 2 ^ 63 := by
      by_contra c; have := s (not_lt.1 c); rw [h] at this; exact absurd this (by norm_num)
    apply BitVec.eq_of_toNat_eq
    rw [bw_toNat, ← t]; omega

theorem tiny_word {k : Binary64} (fk : Fin64 k) : (aw k).toNat < wTiny.toNat ↔ |val k| < 1 / 2 ^ 537 := by
  obtain ⟨a, b, c⟩ := word_cmp fk (c := wTiny.toNat) (by unfold wTiny; norm_num)
  have e : wordAbs wTiny.toNat = 1 / 2 ^ 537 := by
    unfold wordAbs wTiny; norm_num
  rw [e] at a b c
  rw [aw_toNat]
  refine ⟨a, fun h => ?_⟩
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits k % 2 ^ 63) wTiny.toNat with t | t | t
  · exact t
  · exact absurd (b t) h.ne
  · exact absurd (c t) h.asymm

/-- The value for `n > 1` and a tiny `k`. -/
theorem pi_tiny {m n k : ℝ} (hm : m = k ^ 2) (k1 : |k| < 1 / 2 ^ 537) (n1 : 1 < n) : |Mathri.Real.incP n m (Real.pi / 2)| ≤ 1 / 2 ^ 1074 := by
  have m0 : 0 ≤ m := hm ▸ sq_nonneg k
  have m1 : m ≤ 1 / 2 ^ 1074 := by
    rw [hm, ← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) k1.le 2).trans (le_of_eq ?_); norm_num
  have m2 : m ≤ 1 / 64 := m1.trans (by norm_num)
  have n0 : 0 < n := one_pos.trans n1
  have q0 : 0 ≤ m / n := by positivity
  have q1 : m / n ≤ m := div_le_self m0 n1.le
  rw [Mathri.Real.compPi_gt m0 (by linarith only [m2]) n1, abs_neg]
  have r : ∀ t : ℝ, t ≤ 1 / 64 → 99 / 100 ≤ √(1 - t) := fun t ht => Real.le_sqrt_of_sq_le (by linarith only [ht])
  have b0 := r m m2
  have p0 := r (m / n) (q1.trans m2)
  have b1 : √(1 - m) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [m0])
  obtain ⟨l, u⟩ := Mathri.Real.cJ0_size (b := √(1 - m)) (P := √(1 - m / n)) (by linarith only [b0]) b1 (by linarith only [p0])
  generalize Mathri.Real.cJ 1 √(1 - m) √(1 - m / n) 0 (√(1 - m / n))⁻¹ = J at *
  have p4 := Real.pi_lt_d2
  have J1 : J ≤ 1 := by
    refine u.trans ?_
    have c := mul_le_mul p0 (by linarith only [p0] : 199 / 100 ≤ 1 + √(1 - m / n)) (by norm_num) (by linarith only [p0])
    have a : Real.pi / 2 / (√(1 - m / n) * (1 + √(1 - m / n))) ≤ 8 / 5 / (99 / 100 * (199 / 100)) := div_le_div₀ (by norm_num) (by norm_num at p4 ⊢; linarith only [p4]) (by norm_num) c
    exact (div_le_div₀ (by norm_num) a (by norm_num) b0).trans (by norm_num)
  have J0 : 0 ≤ J := le_trans (by have := Real.pi_pos; positivity) l
  rw [abs_of_nonneg (mul_nonneg q0 J0)]
  refine (mul_le_mul (q1.trans m1) J1 J0 (by positivity)).trans (le_of_eq ?_)
  norm_num

end Mathri.Special.CompEllint3.F64
