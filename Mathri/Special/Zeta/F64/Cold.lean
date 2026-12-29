/-
Where the first term is the whole sum (`s ≥ 2048`, a subnormal `q`, or a first term above `2^889`), `ζ(s, q)` is `q^-s`
to `2^-72` or below `2^-1075`, and `powF` is within an ulp of it (`pow_cold`). `near_split`: the threshold in `nearF`.
-/
module

public import Mathri.Special.Zeta.F64.Terms
public import Mathri.Special.F64.PowNear
import Mathri.Special.Zeta.F64.Near
import Mathri.Special.Zeta.F64.Rest
import Mathri.Special.Zeta.Bounds
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

private theorem next_le {s q : ℝ} (hs : 1 < s) (hq : 0 < q) :
    hz s (q + 1) ≤ (q + 1) ^ (-s) * (1 + (q + 1) / (s - 1)) := by
  have h := hz_le hs (show 0 < q + 1 by linarith only [hq])
  rw [show 1 - s = 1 + -s by ring, Real.rpow_add (by linarith only [hq]), Real.rpow_one] at h
  refine h.trans (le_of_eq ?_); ring

/-- `s ≥ 2048`. -/
theorem cold_big {s q : ℝ} (hs : 2048 ≤ s) (hq : 0 < q) :
    hz s q ≤ (1 + 1 / 2 ^ 72) * q ^ (-s) ∨ hz s q ≤ 2 ^ (-1075 : ℤ) := by
  have s1 : 1 < s := by linarith only [hs]
  have P0 := Real.rpow_pos_of_pos hq (-s)
  rcases le_total q 2 with h | h
  · left
    have q1 : 0 < q + 1 := by linarith only [hq]
    have f0 : 0 ≤ q / (q + 1) := (div_pos hq q1).le
    have f1 : q / (q + 1) ≤ 2 / 3 := by rw [div_le_iff₀ q1]; linarith only [h]
    have a1 := Real.rpow_le_rpow f0 f1 (by linarith only [s1] : 0 ≤ s)
    have a2 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hs
    have a3 : (2 / 3 : ℝ) ^ (2048 : ℝ) ≤ 1 / 2 ^ 74 := by
      rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 200 ≤ 2048 by norm_num)).trans (by norm_num)
    have e : (q + 1) ^ (-s) = q ^ (-s) * (q / (q + 1)) ^ s := by
      rw [Real.div_rpow hq.le q1.le, Real.rpow_neg hq.le, Real.rpow_neg q1.le]
      have := (Real.rpow_pos_of_pos hq s).ne'
      field_simp
    have t : (q + 1) / (s - 1) ≤ 1 := by rw [div_le_iff₀ (by linarith only [s1])]; linarith only [h, hs]
    have n := next_le s1 hq
    have m := mul_le_mul_of_nonneg_left (show 1 + (q + 1) / (s - 1) ≤ 2 by linarith only [t]) (Real.rpow_nonneg q1.le (-s))
    have m2 := mul_le_mul_of_nonneg_left (a1.trans (a2.trans a3)) P0.le
    rw [hz_split s1 hq]
    rw [e] at n m
    generalize q ^ (-s) * (q / (q + 1)) ^ s = Z at *
    generalize q ^ (-s) = P at *
    have k : P * (1 / 2 ^ 74) * 2 ≤ 1 / 2 ^ 72 * P := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 74 * 2 ≤ 1 / 2 ^ 72 by norm_num) P0.le
      linarith only [this]
    linarith only [n, m, m2, k]
  · right
    have b := hz_le s1 hq
    have c1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) h (by linarith only [s1] : -s ≤ 0)
    have c2 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) h (by linarith only [s1] : 1 - s ≤ 0)
    have d1 := Mathri.Real.two_rpow_le (show -s ≤ ((-2047 : ℤ) : ℝ) by push_cast; linarith only [hs])
    have d2 := Mathri.Real.two_rpow_le (show 1 - s ≤ ((-2047 : ℤ) : ℝ) by push_cast; linarith only [hs])
    rw [Real.rpow_intCast] at d1 d2
    have c3 : q ^ (1 - s) / (s - 1) ≤ q ^ (1 - s) :=
      div_le_self (Real.rpow_nonneg hq.le _) (by linarith only [hs])
    have g : 2 * (2 : ℝ) ^ (-2047 : ℤ) ≤ 2 ^ (-1075 : ℤ) := by
      rw [show (2 : ℝ) * 2 ^ (-2047 : ℤ) = 2 ^ (-2046 : ℤ) by
        rw [show (-2046 : ℤ) = 1 + -2047 by norm_num, zpow_add₀ (by norm_num), zpow_one]]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [b, c1, c2, c3, d1, d2, g]

/-- A first term above `2^800`. -/
theorem cold_small {s q : ℝ} (hs : 1 + 1 / 2 ^ 52 ≤ s) (hq : 0 < q) (q1 : q ≤ 1) (h : 2 ^ 800 ≤ q ^ (-s)) :
    hz s q ≤ (1 + 1 / 2 ^ 72) * q ^ (-s) := by
  have e52 : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  have s1 : 1 < s := by linarith only [hs, e52]
  have n := next_le s1 hq
  have a := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ q + 1 by linarith only [hq]) (by linarith only [s1] : -s ≤ 0)
  have t : (q + 1) / (s - 1) ≤ 2 ^ 53 := by
    rw [div_le_iff₀ (by linarith only [s1])]
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ^ 52 ≤ s - 1 by linarith only [hs]) (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at this ⊢; linarith only [this, q1]
  have m := mul_le_mul a (show 1 + (q + 1) / (s - 1) ≤ 2 ^ 54 by norm_num at t ⊢; linarith only [t])
    (by have := div_pos (show 0 < q + 1 by linarith only [hq]) (show 0 < s - 1 by linarith only [s1]); linarith only [this]) zero_le_one
  have k : (2 : ℝ) ^ 54 ≤ 1 / 2 ^ 72 * 2 ^ 800 := by norm_num
  have k2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 72)
  rw [hz_split s1 hq]
  linarith only [n, m, k, k2]

/-- **The slow path.** -/
theorem pow_cold (b : Bool) {s q : Binary64} (fs : Fin64 s) (fq : Fin64 q) (s1 : 1 < val s) (q0 : 0 < val q)
    (h : hz (val s) (val q) ≤ (1 + 1 / 2 ^ 72) * val q ^ (-val s) ∨ hz (val s) (val q) ≤ 2 ^ (-1075 : ℤ)) :
    Close64 (powF b (word64 q) s) (hz (val s) (val q)) 0 := by
  have e := ofW64_word64 q
  have P := Mathri.Special.F64.pow_near (nf := !b) Log2.F64.Inst.inst Exp2.F64.Inst.inst (ax := word64 q) (y := -s)
    (by rw [e]; exact fq) (by rw [e]; exact q0) (neg_fin fs) (r := hz (val s) (val q))
  rw [e, val_neg fs] at P
  refine P ?_ h
  rw [hz_split s1 q0]
  have := hz_pos s1 (show 0 < val q + 1 by linarith only [q0])
  linarith only [this]

private theorem two_logb {q s : ℝ} (hq : 0 < q) : q ^ (-s) = (2 : ℝ) ^ (-s * Real.logb 2 q) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq]

/-- **The threshold**: above it the first term is the sum, below it the sum of terms is within an ulp. -/
theorem near_split (b : Bool) {s q : Binary64} (D : Dom s q) :
    (d64 wCold < (pkF b (upF q) (thrF q) (-s) (d64 0) q).2.2 ∧ hz (val s) (val q) ≤ (1 + 1 / 2 ^ 72) * val q ^ (-val s)) ∨
    (¬ d64 wCold < (pkF b (upF q) (thrF q) (-s) (d64 0) q).2.2 ∧
      Close64 (sumF b s q (pkF b (upF q) (thrF q) (-s) (d64 0) q) * backF q) (hz (val s) (val q)) 0) := by
  obtain ⟨K, S, fb, vb, hK⟩ := scl q D.fq
  have q0 := D.pos
  have s1 := D.one
  have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have z2 : val (d64 0) = 0 := by rw [show val (d64 0) = ((0 : ℚ) : ℝ) from z.2]; norm_num
  have c := of_decodes (w := wCold) (q := 890) (by decide +kernel)
  have vc : val (d64 wCold) = 890 := by rw [show val (d64 wCold) = ((890 : ℚ) : ℝ) from c.2]; norm_num
  have vs := val_neg D.fs
  have as : |val (-s)| = val s := by rw [vs, abs_neg, abs_of_pos (by linarith only [s1])]
  have pk := fun hi => pk_neg b S D.fs s1.le D.s1 D.fq D.q0 z.1 q0 (.inl ⟨z2, rfl⟩)
    (fun h => hK.elim And.left fun h2 => absurd h (by linarith only [h2.2] : val q ≠ 1)) hi
  have th := pk_th b (upF q) (thrF q) D.fq D.q0 z.1 z2 (neg_fin D.fs) (by rw [as]; exact le_trans (by norm_num) s1.le)
    (by rw [as]; exact D.s1)
  rw [vs] at th
  -- the exponent and its approximation
  obtain ⟨ft, nt⟩ : Fin64 (pkF b (upF q) (thrF q) (-s) (d64 0) q).2.2 ∧
      |val (pkF b (upF q) (thrF q) (-s) (d64 0) q).2.2 - -val s * Real.logb 2 (val q)| ≤ 1 / 70 := by
    by_cases h : Real.logb 2 (val q) = 0
    · have p := pk (by
        rw [h, mul_zero, zero_add]; rcases hK with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> norm_num)
      exact ⟨p.fth, p.near⟩
    · exact th h
  obtain ⟨n1, n2⟩ := abs_le.1 nt
  have eP := two_logb (s := val s) q0
  rw [lt_iff c.1 ft, vc]
  by_cases h : 890 < val (pkF b (upF q) (thrF q) (-s) (d64 0) q).2.2
  · refine .inl ⟨h, cold_small D.s0 q0 ?_ ?_⟩
    · by_contra g
      have := mul_nonneg (show 0 ≤ val s by linarith only [s1]) (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (not_le.1 g).le)
      linarith only [this, h, n2]
    · rw [eP]
      have := Mathri.Real.two_rpow_le (show ((800 : ℕ) : ℝ) ≤ -val s * Real.logb 2 (val q) by push_cast; linarith only [h, n2])
      rwa [Real.rpow_natCast] at this
  · refine .inr ⟨h, ?_⟩
    have hi : -val s * Real.logb 2 (val q) + K ≤ 891 := by
      rcases hK with ⟨k, -⟩ | ⟨k, g⟩
      · rw [k]; push_cast; linarith only [h, n1]
      · rw [k]
        have := mul_nonneg (show 0 ≤ val s by linarith only [s1]) (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) g.le)
        push_cast; linarith only [this]
    refine near b D S fb vb hK (pk (hi.trans (by norm_num))) ?_
    rw [eP, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    have := Mathri.Real.two_rpow_le (show (K : ℝ) + -val s * Real.logb 2 (val q) ≤ ((896 : ℕ) : ℝ) by push_cast; linarith only [hi])
    rwa [Real.rpow_natCast] at this

end Mathri.Special.Zeta.F64
