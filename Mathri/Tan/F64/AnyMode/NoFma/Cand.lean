/-
The truncated quotient of two 161-bit integers from a candidate near it (`gCand`): six steps of
restoring division, by exact comparisons.
-/
module

import Mathri.IR.LinInline
public import Mathri.Tan.F64.AnyMode.NoFma.Kernel
public import Mathri.Tan.F64.IN.Acc
public import Mathri.Tan.F64.CR.LinAcc
public import Mathri.Sin.F64.IN.LinAcc
public import Mathri.F64.Scale
public import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.SignBit
import all Mathri.Sin.F64.CR.LinKernel
import all Mathri.Tan.F64.CR.AccDiv
import all Mathri.Tan.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Sin.F64.CR.AccTableData Mathri.Cos Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-- The quotient of 56 steps against that of 136: its range, and the truncated output word. -/
theorem tQuo56 {A D : ℕ} (hA1 : 2 ^ 160 ≤ A) (hA2 : A < 2 ^ 161) (hD1 : 2 ^ 160 ≤ D)
    (hD2 : D < 2 ^ 161) :
    2 ^ 54 ≤ (tDiv D 56 (A, 0)).2 ∧ (tDiv D 56 (A, 0)).2 < 2 ^ 56 ∧
      ∀ s, c64BitsZ (tQuo A D * 2 ^ 64) s =
        c64BitsZ ((tDiv D 56 (A, 0)).2 * 2 ^ 128) s + 16 * 2 ^ 52 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
  have q : ∀ n, (tDiv D (n + 1) (A, 0)).2 = 2 ^ n * A / D := by
    intro n
    obtain ⟨h1, h2⟩ := tDiv_spec (D := D) (n + 1) (A, 0) (by simp only; omega)
    simp only [mul_zero, add_zero] at h2
    set Q := (tDiv D (n + 1) (A, 0)).2
    set R := (tDiv D (n + 1) (A, 0)).1
    have e : R + 2 * (Q * D) = 2 * (2 ^ n * A) := by
      rw [show 2 * (2 ^ n * A) = 2 ^ (n + 1) * A by rw [pow_succ]; ring, ← h2]; ring
    symm
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [add_mul, one_mul]; omega
  have q56 : (tDiv D 56 (A, 0)).2 = 2 ^ 55 * A / D := q 55
  have qq : tQuo A D / 2 ^ 80 = (tDiv D 56 (A, 0)).2 := by
    rw [q56, show tQuo A D = 2 ^ 135 * A / D from q 135, Nat.div_div_eq_div_mul,
      show 2 ^ 135 * A = 2 ^ 80 * (2 ^ 55 * A) by rw [← mul_assoc, ← pow_add], mul_comm D,
      Nat.mul_div_mul_left _ _ (by positivity)]
  have lo : 2 ^ 54 ≤ (tDiv D 56 (A, 0)).2 := by
    rw [q56, Nat.le_div_iff_mul_le hD0]
    calc 2 ^ 54 * D ≤ 2 ^ 54 * 2 ^ 161 := Nat.mul_le_mul_left _ hD2.le
      _ = 2 ^ 55 * 2 ^ 160 := by norm_num
      _ ≤ 2 ^ 55 * A := Nat.mul_le_mul_left _ hA1
  have hi : (tDiv D 56 (A, 0)).2 < 2 ^ 56 := by
    rw [q56, Nat.div_lt_iff_lt_mul hD0]
    calc 2 ^ 55 * A < 2 ^ 55 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hA2 (by positivity)
      _ = 2 ^ 56 * 2 ^ 160 := by norm_num
      _ ≤ 2 ^ 56 * D := Nat.mul_le_mul_left _ hD1
  refine ⟨lo, hi, fun s => ?_⟩
  set Q := (tDiv D 56 (A, 0)).2 with hQ
  set Z := tQuo A D
  have hQ0 : Q ≠ 0 := by have := Nat.two_pow_pos 54; omega
  have hL : 54 ≤ Q.log2 := (Nat.le_log2 hQ0).2 lo
  have h1 : 2 ^ Q.log2 ≤ Q := Nat.log2_self_le hQ0
  have h2 : Q < 2 ^ (Q.log2 + 1) := Nat.lt_log2_self
  have z1 : 2 ^ (Q.log2 + 80) ≤ Z := by
    rw [pow_add, ← Nat.le_div_iff_mul_le (by positivity), qq]; exact h1
  have z2 : Z < 2 ^ (Q.log2 + 81) := by
    rw [show Q.log2 + 81 = Q.log2 + 1 + 80 by omega, pow_add,
      ← Nat.div_lt_iff_lt_mul (by positivity), qq]; exact h2
  have hZ0 : Z ≠ 0 := by have := Nat.two_pow_pos (Q.log2 + 80); omega
  have lz : (Z * 2 ^ 64).log2 = Q.log2 + 144 := by
    rw [Nat.log2_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩
    · rw [show Q.log2 + 144 = Q.log2 + 80 + 64 by omega, pow_add]; exact Nat.mul_le_mul_right _ z1
    · rw [show Q.log2 + 144 + 1 = Q.log2 + 81 + 64 by omega, pow_add _ (Q.log2 + 81)]
      exact Nat.mul_lt_mul_of_pos_right z2 (by positivity)
  have lq : (Q * 2 ^ 128).log2 = Q.log2 + 128 := by
    rw [Nat.log2_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    · rw [show Q.log2 + 128 + 1 = Q.log2 + 1 + 128 by omega, pow_add _ (Q.log2 + 1)]
      exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  have mz : Z * 2 ^ 64 / 2 ^ (Q.log2 + 144 - 52) = Q / 2 ^ (Q.log2 - 52) := by
    rw [show Q.log2 + 144 - 52 = 80 + (Q.log2 - 52) + 64 by omega, pow_add _ (80 + _),
      Nat.mul_div_mul_right _ _ (by positivity), pow_add, ← Nat.div_div_eq_div_mul, qq]
  have mq : Q * 2 ^ 128 / 2 ^ (Q.log2 + 128 - 52) = Q / 2 ^ (Q.log2 - 52) := by
    rw [show Q.log2 + 128 - 52 = Q.log2 - 52 + 128 by omega, pow_add _ (Q.log2 - 52),
      Nat.mul_div_mul_right _ _ (by positivity)]
  unfold c64BitsZ
  rw [lz, lq, mz, mq]
  omega

/-- The truncated core from the 53-bit mantissa `floor(2^(55-s)·A/D)`. -/
theorem c64BitsZ_quo {A D es ec : ℕ} (hA1 : 2 ^ 160 ≤ A) (hA2 : A < 2 ^ 161) (hD1 : 2 ^ 160 ≤ D)
    (hD2 : D < 2 ^ 161) (hes : es ≤ 64) (hec : ec ≤ 64) (sb : Bool) :
    c64BitsZ ((tDiv D 56 (A, 0)).2 * 2 ^ 128) sb + 16 * 2 ^ 52 + (es + 25) * 2 ^ 52 - ec * 2 ^ 52 =
      (if sb then 2 ^ 63 else 0) + (((if D ≤ A then 3 else 2) + 1019 + es - ec) * 2 ^ 52 +
        2 ^ (55 - if D ≤ A then 3 else 2) * A / D) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
  obtain ⟨s, hs⟩ : ∃ s, s = if D ≤ A then 3 else 2 := ⟨_, rfl⟩
  have hs23 : 2 ≤ s ∧ s ≤ 3 := by rw [hs]; split_ifs <;> omega
  rw [← hs]
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (55 - s) * A / D := ⟨_, rfl⟩
  have hMlo : 2 ^ 52 ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le hD0, hs]
    split_ifs with h
    · exact Nat.mul_le_mul_left _ h
    · calc 2 ^ 52 * D ≤ 2 ^ 52 * 2 ^ 161 := Nat.mul_le_mul_left _ hD2.le
        _ = 2 ^ 53 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 53 * A := Nat.mul_le_mul_left _ hA1
  have hMhi : M < 2 ^ 53 := by
    rw [hM, Nat.div_lt_iff_lt_mul hD0, hs]
    split_ifs with h
    · calc 2 ^ 52 * A < 2 ^ 52 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hA2 (by positivity)
        _ = 2 ^ 53 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 53 * D := Nat.mul_le_mul_left _ hD1
    · exact Nat.mul_lt_mul_of_pos_left (not_le.1 h) (by positivity)
  set Q := (tDiv D 56 (A, 0)).2 with hQdef
  have hQ : Q = 2 ^ 55 * A / D := by
    obtain ⟨g1, g2⟩ := tDiv_spec (D := D) 56 (A, 0) (by simp only; omega)
    simp only [mul_zero, add_zero] at g2
    rw [← hQdef] at g2
    set R := (tDiv D 56 (A, 0)).1
    have e : R + 2 * (Q * D) = 2 * (2 ^ 55 * A) := by
      rw [show 2 * (2 ^ 55 * A) = 2 ^ 56 * A by ring, ← g2]; ring
    symm
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [add_mul, one_mul]; omega
  have hQM : Q / 2 ^ s = M := by
    rw [hQ, hM, Nat.div_div_eq_div_mul, show 2 ^ 55 * A = 2 ^ s * (2 ^ (55 - s) * A) by
      rw [← mul_assoc, ← pow_add]; congr 2; omega, mul_comm D, Nat.mul_div_mul_left _ _ (by positivity)]
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, Nat.zero_div] at hQM
    have := Nat.two_pow_pos 52; omega
  have h1 : 2 ^ (52 + s) ≤ Q := by
    rw [pow_add, ← Nat.le_div_iff_mul_le (by positivity), hQM]; exact hMlo
  have h2 : Q < 2 ^ (53 + s) := by
    rw [pow_add, ← Nat.div_lt_iff_lt_mul (by positivity), hQM]; exact hMhi
  have lq : (Q * 2 ^ 128).log2 = 52 + s + 128 := by
    have := Nat.two_pow_pos 128
    rw [Nat.log2_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    · rw [show 52 + s + 128 + 1 = 53 + s + 128 by omega, pow_add _ (53 + s)]
      exact Nat.mul_lt_mul_of_pos_right h2 this
  have mq : Q * 2 ^ 128 / 2 ^ (52 + s + 128 - 52) = M := by
    rw [show 52 + s + 128 - 52 = s + 128 by omega, pow_add, Nat.mul_div_mul_right _ _ (by positivity), hQM]
  unfold c64BitsZ
  rw [lq, mq, ← hM]
  omega

/-! ## The quotient from a candidate -/

/-- `gStep` for a divisor below `2^170`. -/
private theorem gStep_spec_w (ρ₀ : Env Γ₀) {mask one : ℕ} (R Q D : List ℕ) (hR : R.length = 6)
    (hQ : Q.length = 5) (hD : D.length = 6) :
    Spec ρ₀ (gStep mask one R Q D)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ Limbs vs Q ∧ Limbs vs D ∧
        lval vs R < 2 * lval vs D ∧ lval vs D < 2 ^ 170 ∧ lval vs Q < 2 ^ 159)
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 6 ∧ Limbs vs o.2 ∧ o.2.length = 5 ∧
        (lval vs o.1, lval vs o.2) = tStep (lval vs D) (lval vs R, lval vs Q)) := by
  unfold gStep
  refine Spec.start fun vs0 ⟨hm, h1, hRl, hQl, hDl, hlt, hD170, hQb⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) R D (hR.trans hD.symm))
    (fun vs hv => ⟨hm.mono hv, h1.mono hv, hRl.mono hv, hDl.mono hv⟩)
    fun T vs1 e1 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hRl e1, lval_mono hDl e1, hR] at hT3
  set Rv := lval vs0 R
  set Dv := lval vs0 D
  set Qv := lval vs0 Q
  have hRv : Rv < 2 ^ 192 := by have := lval_lt hRl; rwa [hR] at this
  -- the bit, and the difference
  set W := vs1.getD (T.getD 6 0) 0 with hWdef
  have hW : W.toNat = if Dv ≤ Rv then 1 else 0 := by
    rw [hWdef, lval_limb hT1 (by omega)]
    have : lval vs1 T = Rv + 2 ^ 192 - Dv := by omega
    rw [this]
    split_ifs with h
    · rw [show Rv + 2 ^ 192 - Dv = (Rv - Dv) + 2 ^ 192 * 1 by omega,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]; rfl
    · rw [Nat.div_eq_of_lt (by omega)]; rfl
  have hWb : W.toNat < 2 := by rw [hW]; split_ifs <;> norm_num
  have hTlo : lval vs1 (T.take 6) = Rv + 2 ^ 192 - Dv - (if Dv ≤ Rv then 2 ^ 192 else 0) := by
    rw [lval_take hT1]
    have e : lval vs1 T = Rv + 2 ^ 192 - Dv := by omega
    rw [e]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; simp
  have hHW : Has vs1 (T.getD 6 0) W := limbs_has hT1 (by omega)
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := T.getD 6 0) (w := W) (T.take 6) R
      (by rw [List.length_take, hT2, hR]; rfl))
    (fun vs hv => ⟨hHW.mono hv, (Limbs.take hT1 6).mono hv, hRl.mono (e1.trans hv)⟩)
    fun R1 vs2 e2 ⟨hR1, hR1l, hR1v⟩ => ?_
  rw [lval_mono (Limbs.take hT1 6) e2, hTlo, lval_mono hRl (e1.trans e2)] at hR1v
  have hR1v' : lval vs2 R1 = if Dv ≤ Rv then Rv - Dv else Rv := by
    rw [hR1v, hW]; split_ifs <;> omega
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) R1 R1 rfl)
    (fun vs hv => ⟨hm.mono (e1.trans (e2.trans hv)), rfl, hR1.mono hv, hR1.mono hv⟩)
    fun R2 vs3 e3 ⟨hR2, hR2l, hR2v⟩ => ?_
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) (some (T.getD 6 0)) (C := W) (by omega) Q Q rfl)
    (fun vs hv => ⟨hm.mono (e1.trans (e2.trans (e3.trans hv))), hHW.mono (e2.trans (e3.trans hv)),
      hQl.mono (e1.trans (e2.trans (e3.trans hv))), hQl.mono (e1.trans (e2.trans (e3.trans hv)))⟩)
    fun Q2 vs4 e4 ⟨hQ2, hQ2l, hQ2v⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  have e04 : Ext vs0 vs := e1.trans (e2.trans (e3.trans (e4.trans hv)))
  rw [lval_mono hR1 e3, hR1v', show (0 : BitVec 64).toNat = 0 from rfl] at hR2v
  rw [lval_mono hQl (e1.trans (e2.trans (e3.trans e4)))] at hQ2v
  have l1 : (R2.take 6).length = 6 := by
    rw [List.length_take, hR2l, hR1l, List.length_take, hT2, hR]; rfl
  have l2 : (Q2.take 5).length = 5 := by rw [List.length_take, hQ2l, hQ]; rfl
  refine ⟨(Limbs.take hR2 6).mono (e4.trans hv), l1, (Limbs.take hQ2 5).mono hv, l2, ?_⟩
  rw [lval_mono (Limbs.take hR2 6) (e4.trans hv), lval_take hR2, lval_mono (Limbs.take hQ2 5) hv,
    lval_take hQ2, hR2v, hQ2v, hW, lval_mono hRl e04, lval_mono hQl e04, lval_mono hDl e04, tStep]
  simp only
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp only [Prod.mk.injEq]; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp only [Prod.mk.injEq]; omega

private theorem gSteps_spec_w (ρ₀ : Env Γ₀) {mask one : ℕ} (D : List ℕ) (hD : D.length = 6) :
    ∀ (n : ℕ) (R Q : List ℕ), R.length = 6 → Q.length = 5 → n ≤ 159 →
    Spec ρ₀ (gSteps mask one n R Q D)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ Limbs vs Q ∧ Limbs vs D ∧
        lval vs R < 2 * lval vs D ∧ lval vs D < 2 ^ 170 ∧ lval vs Q < 2 ^ (159 - n))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 6 ∧ Limbs vs o.2 ∧ o.2.length = 5 ∧
        (lval vs o.1, lval vs o.2) = tDiv (lval vs D) n (lval vs R, lval vs Q))
  | 0, R, Q, hR, hQ, _ => by
      unfold gSteps
      exact Spec.pure fun vs ⟨_, _, hRl, hQl, _⟩ => ⟨hRl, hR, hQl, hQ, rfl⟩
  | n + 1, R, Q, hR, hQ, hn => by
      unfold gSteps
      refine Spec.start fun vs0 ⟨hm, h1, hRl, hQl, hDl, hlt, hD170, hQb⟩ => ?_
      refine Spec.gen_step (gStep_spec_w ρ₀ (mask := mask) (one := one) R Q D hR hQ hD)
        (fun vs hv => ⟨hm.mono hv, h1.mono hv, hRl.mono hv, hQl.mono hv, hDl.mono hv,
          by rw [lval_mono hRl hv, lval_mono hDl hv]; exact hlt,
          by rw [lval_mono hDl hv]; exact hD170,
          by rw [lval_mono hQl hv]; exact lt_of_lt_of_le hQb (Nat.pow_le_pow_right (by norm_num) (by omega))⟩)
        fun o vs1 e1 ⟨ho1, ho1l, ho2, ho2l, hov⟩ => ?_
      rw [lval_mono hRl e1, lval_mono hQl e1, lval_mono hDl e1] at hov
      obtain ⟨hs1, hs2⟩ := tStep_lt (D := lval vs0 D) (p := (lval vs0 R, lval vs0 Q)) hlt
      rw [← hov] at hs1 hs2
      simp only at hs1 hs2
      refine Spec.last (gSteps_spec_w ρ₀ D hD n o.1 o.2 ho1l ho2l (by omega))
        (fun vs hv => ⟨hm.mono (e1.trans hv), h1.mono (e1.trans hv), ho1.mono hv, ho2.mono hv,
          hDl.mono (e1.trans hv), by rw [lval_mono ho1 hv, lval_mono hDl (e1.trans hv)]; exact hs1,
          by rw [lval_mono hDl (e1.trans hv)]; exact hD170, by
            rw [lval_mono ho2 hv]
            have : 2 * (lval vs0 Q + 1) ≤ 2 ^ (159 - n) := by
              rw [show 159 - n = (159 - (n + 1)) + 1 by omega, pow_succ]; omega
            omega⟩)
        fun o' vs hv ⟨h1', h2', h3', h4', h5'⟩ => ⟨h1', h2', h3', h4', ?_⟩
      rw [h5', lval_mono ho1 hv, lval_mono ho2 hv, lval_mono hDl (e1.trans hv), hov, tDiv,
        lval_mono hRl (e1.trans hv), lval_mono hQl (e1.trans hv)]

/-- The magnitude word from the candidate: `A = ns`, `D = nc`, the shifts `es`, `ec` of the two
kernels and the word `hx` of a double near the quotient. -/
def gCand (mask one zr : ℕ) (A D : List ℕ) (es ec hx : ℕ) : Gen ℕ := do
  let T0 ⇐ subLimbs mask one A D
  let ge ⇐ Gen.noted "ge = 1 iff nc <= ns: the quotient ns/nc is in [1, 2), else in [1/2, 1)."
    (Gen.emit (.const 0))
  let ge1 ⇐ Gen.emit (.or ge (T0.getD 6 0))
  let c20 ⇐ Gen.emit (.const 0x100000)
  let c21 ⇐ Gen.emit (.const 0x200000)
  let k ⇐ Gen.emit (.sel ge1 c20 c21)
  let X ⇐ Gen.noted "\nX = 2^52 ns (2^53 ns if ns < nc): floor(X/nc) is the 53-bit mantissa sought."
    (mulLimbs mask [zr, k] A)
  let c1021 ⇐ Gen.noted
      "\nThe word of the result is base + floor(X/nc), base its exponent field less one."
    (Gen.emit (.const 1021))
  let b0 ⇐ Gen.emit (.add ge1 c1021)
  let b1 ⇐ Gen.emit (.add b0 es)
  let b2 ⇐ Gen.emit (.sub b1 ec)
  let base ⇐ Gen.emit (.shl b2 52)
  let cabs ⇐ Gen.noted
      "\nhx is within 31 of that word: m0 = (hx - base) - 32 is below the mantissa by less than 64."
    (Gen.emit (.const 0x7fffffffffffffff))
  let habs ⇐ Gen.emit (.and hx cabs)
  let mh ⇐ Gen.emit (.sub habs base)
  let c32 ⇐ Gen.emit (.const 32)
  let m0 ⇐ Gen.emit (.sub mh c32)
  let lo ⇐ Gen.emit (.and m0 mask)
  let hi ⇐ Gen.emit (.shr m0 32)
  let P ⇐ Gen.noted "\nR = X - m0 nc, exact; D32 = 32 nc." (mulLimbs mask [lo, hi] D)
  let T ⇐ subLimbs mask one (X.take 6) (P.take 6)
  let D32 ⇐ mulLimbs mask [c32] D
  let o ⇐ Gen.noted "\nSix restoring division steps: q = floor(R/nc), below 64."
    (gSteps mask one 6 (T.take 6) [zr, zr, zr, zr, zr] (D32.take 6))
  let m ⇐ Gen.emit (.add m0 (o.2.getD 0 0))
  Gen.emit (.add base m)

set_option maxHeartbeats 2000000 in
/-- **The word from the candidate**: with `A, D ∈ [2^160, 2^161)`, `W = base + floor(2^(55-s)·A/D)`,
and a word `hx` whose magnitude is within 31 of `W`, `gCand` computes `W`. -/
theorem gCand_spec (ρ₀ : Env Γ₀) {mask one zr es ec hx : ℕ} {A D : List ℕ} {Av Dv ES EC : ℕ}
    {H : BitVec 64} (hA6 : A.length = 6) (hD6 : D.length = 6) (hA1 : 2 ^ 160 ≤ Av) (hA2 : Av < 2 ^ 161)
    (hD1 : 2 ^ 160 ≤ Dv) (hD2 : Dv < 2 ^ 161) (hES : ES ≤ 64) (hEC : EC ≤ 64) {s W : ℕ}
    (hs : s = if Dv ≤ Av then 3 else 2) (hW : W = (s + 1019 + ES - EC) * 2 ^ 52 + 2 ^ (55 - s) * Av / Dv)
    (hlo : W ≤ H.toNat % 2 ^ 63 + 31) (hhi : H.toNat % 2 ^ 63 ≤ W + 31) :
    Spec ρ₀ (gCand mask one zr A D es ec hx)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs zr 0 ∧ Limbs vs A ∧ lval vs A = Av ∧
        Limbs vs D ∧ lval vs D = Dv ∧ Has vs es (BitVec.ofNat 64 ES) ∧
        Has vs ec (BitVec.ofNat 64 EC) ∧ Has vs hx H)
      (fun o vs => Has vs o (BitVec.ofNat 64 W)) := by
  have hD0 : 0 < Dv := lt_of_lt_of_le (by positivity) hD1
  obtain ⟨ge, hge⟩ : ∃ ge, ge = if Dv ≤ Av then 1 else 0 := ⟨_, rfl⟩
  have hge1 : ge ≤ 1 := by rw [hge]; split_ifs <;> omega
  have hsge : s = 2 + ge := by rw [hs, hge]; split_ifs <;> rfl
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (55 - s) * Av / Dv := ⟨_, rfl⟩
  have hMlo : 2 ^ 52 ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le hD0, hs]
    split_ifs with h
    · exact Nat.mul_le_mul_left _ h
    · calc 2 ^ 52 * Dv ≤ 2 ^ 52 * 2 ^ 161 := Nat.mul_le_mul_left _ hD2.le
        _ = 2 ^ 53 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 53 * Av := Nat.mul_le_mul_left _ hA1
  have hMhi : M < 2 ^ 53 := by
    rw [hM, Nat.div_lt_iff_lt_mul hD0, hs]
    split_ifs with h
    · calc 2 ^ 52 * Av < 2 ^ 52 * 2 ^ 161 := Nat.mul_lt_mul_of_pos_left hA2 (by positivity)
        _ = 2 ^ 53 * 2 ^ 160 := by norm_num
        _ ≤ 2 ^ 53 * Dv := Nat.mul_le_mul_left _ hD1
    · exact Nat.mul_lt_mul_of_pos_left (not_le.1 h) (by positivity)
  obtain ⟨base, hbase⟩ : ∃ base, base = (s + 1019 + ES - EC) * 2 ^ 52 := ⟨_, rfl⟩
  have hb1 : 957 * 2 ^ 52 ≤ base := by rw [hbase]; exact Nat.mul_le_mul_right _ (by omega)
  have hb2 : base ≤ 1086 * 2 ^ 52 := by rw [hbase]; exact Nat.mul_le_mul_right _ (by omega)
  have hW' : W = base + M := by rw [hW, hbase, hM]
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = H.toNat % 2 ^ 63 - base - 32 := ⟨_, rfl⟩
  have hb32 : base + 32 ≤ H.toNat % 2 ^ 63 := by omega
  have hm1 : m0 + 1 ≤ M := by omega
  have hm2 : M < m0 + 64 := by omega
  have hm3 : m0 < 2 ^ 53 := by omega
  -- the remainder
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (55 - s) * Av := ⟨_, rfl⟩
  have hMX1 : M * Dv ≤ X := by rw [hM, hX]; exact Nat.div_mul_le_self _ _
  have hMX2 : X < (M + 1) * Dv := by
    rw [add_mul, one_mul, hM, hX]; exact Nat.lt_div_mul_add hD0
  have hm0X : m0 * Dv ≤ X := le_trans (Nat.mul_le_mul_right _ (by omega)) hMX1
  obtain ⟨R, hR⟩ : ∃ R, R = X - m0 * Dv := ⟨_, rfl⟩
  have hR64 : R < 64 * Dv := by
    have : (M + 1) * Dv ≤ (m0 + 64) * Dv := Nat.mul_le_mul_right _ (by omega)
    have e : (m0 + 64) * Dv = m0 * Dv + 64 * Dv := by ring
    omega
  have hRq : R / Dv = M - m0 := by
    have e : (M - m0) * Dv = M * Dv - m0 * Dv := Nat.sub_mul _ _ _
    have h1 : m0 * Dv ≤ M * Dv := Nat.mul_le_mul_right _ (by omega)
    have e2 : (M + 1) * Dv = M * Dv + Dv := by ring
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [add_mul, one_mul]; omega
  unfold gCand
  refine Spec.start fun vs0 ⟨hm, h1, hz, hAl, hAv, hDl, hDv, hes, hec, hhx⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) A D (hA6.trans hD6.symm))
    (fun vs hv => ⟨hm.mono hv, h1.mono hv, hAl.mono hv, hDl.mono hv⟩)
    fun T0 vs1 e1 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hAl e1, lval_mono hDl e1, hA6, hAv, hDv] at hT3
  set G := vs1.getD (T0.getD 6 0) 0 with hGdef
  have hG : G = BitVec.ofNat 64 ge := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [hGdef, lval_limb hT1 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ge < 2 ^ 64), hge]
    split_ifs with h
    · rw [show lval vs1 T0 = (Av - Dv) + 2 ^ 192 * 1 by omega, show 32 * 6 = 192 from rfl,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]
      rfl
    · rw [show 32 * 6 = 192 from rfl, Nat.div_eq_of_lt (by omega)]
      rfl
  have hHG : Has vs1 (T0.getD 6 0) G := limbs_has hT1 (by omega)
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun gz vs2 e2 hgz => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ge) (fun vs hv => by
      rw [sem_or (hgz.mono hv) (hHG.mono (e2.trans hv)), show (0 : BitVec 64) ||| G = G from BitVec.zero_or, hG]) fun ge1 vs3 e3 hge3 => ?_
  refine Spec.emit_step (w := 0x100000) (fun _ _ => rfl) fun c20 vs4 e4 hc20 => ?_
  refine Spec.emit_step (w := 0x200000) (fun _ _ => rfl) fun c21 vs5 e5 hc21 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (2 ^ (23 - s))) (fun vs hv => by
      rw [sem_sel (hge3.mono (by ext_tac)) (hc20.mono (by ext_tac)) (hc21.mono hv), hsge]
      rcases (by omega : ge = 0 ∨ ge = 1) with h | h <;> rw [h] <;> rfl) fun k vs6 e6 hk => ?_
  have hkv : (BitVec.ofNat 64 (2 ^ (23 - s))).toNat = 2 ^ (23 - s) := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) (by norm_num))
  have hk32 : 2 ^ (23 - s) < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) (by norm_num)
  have hzl6 : Limbs vs6 [zr, k] := fun ix hix => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl
    · have := hz.mono (by ext_tac : Ext vs0 vs6); exact ⟨this.1, by rw [this.2]; decide⟩
    · exact ⟨hk.1, by rw [hk.2, hkv]; exact hk32⟩
  have vzk : lval vs6 [zr, k] = 2 ^ 32 * 2 ^ (23 - s) := by
    simp only [lval, hk.2, (hz.mono (by ext_tac : Ext vs0 vs6)).2, hkv]
    simp
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [zr, k] A (by simp [hA6]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hzl6.mono hv, hAl.mono (by ext_tac)⟩)
    fun Xl vs7 e7 ⟨hX1, hX2, hX3⟩ => ?_
  rw [lval_mono hzl6 e7, vzk, lval_mono hAl (by ext_tac), hAv] at hX3
  have hXv : lval vs7 Xl = X := by
    rw [hX3, hX, ← pow_add]; congr 2; omega
  refine Spec.emit_step (w := 1021) (fun _ _ => rfl) fun c1021 vs8 e8 hc1021 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (ge + 1021)) (fun vs hv => by
      rw [sem_add (hge3.mono (by ext_tac)) (hc1021.mono hv), BitVec.ofNat_add]; rfl) fun b0 vs9 e9 hb0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (ge + 1021 + ES)) (fun vs hv => by
      rw [sem_add (hb0.mono hv) (hes.mono (by ext_tac)), BitVec.ofNat_add (ge + 1021)])
    fun b1w vs10 e10 hb1w => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (ge + 1021 + ES - EC)) (fun vs hv => by
      rw [sem_sub (hb1w.mono hv) (hec.mono (by ext_tac)), ofNat_sub64 (by omega)]) fun b2w vs11 e11 hb2w => ?_
  have hb3 : ge + 1021 + ES - EC = s + 1019 + ES - EC := by omega
  refine Spec.emit_step (w := BitVec.ofNat 64 base) (fun vs hv => by
      rw [sem_shl (hb2w.mono hv), shl52 (by omega), hb3, hbase]) fun bs vs12 e12 hbs => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun cabs vs13 e13 hcabs => ?_
  refine Spec.emit_step (w := H &&& 0x7fffffffffffffff) (fun vs hv =>
      sem_and (hhx.mono (by ext_tac)) (hcabs.mono hv)) fun habs vs14 e14 hhabs => ?_
  have hH : H &&& 0x7fffffffffffffff = BitVec.ofNat 64 (H.toNat % 2 ^ 63) := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [show (0x7fffffffffffffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) from rfl,
      bv_and_mask _ 63 (by norm_num), BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))).symm
  refine Spec.emit_step (w := BitVec.ofNat 64 (H.toNat % 2 ^ 63 - base)) (fun vs hv => by
      rw [sem_sub (hhabs.mono hv) (hbs.mono (by ext_tac)), hH, ofNat_sub64 (by omega)])
    fun mh vs15 e15 hmh => ?_
  refine Spec.emit_step (w := 32) (fun _ _ => rfl) fun c32 vs16 e16 hc32 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 m0) (fun vs hv => by
      rw [sem_sub (hmh.mono (by ext_tac)) (hc32.mono hv), hm0]
      exact ofNat_sub64 (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hb32))) fun mw vs17 e17 hmw => ?_
  have vm0 : (BitVec.ofNat 64 m0).toNat = m0 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine Spec.emit_step (w := BitVec.ofNat 64 (m0 % 2 ^ 32)) (fun vs hv => by
      rw [sem_and (hmw.mono hv) (hm.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [show (0xffffffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, bv_and_mask _ _ (by norm_num),
        vm0, BitVec.toNat_ofNat]
      omega) fun lo vs18 e18 hlo' => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (m0 / 2 ^ 32)) (fun vs hv => by
      rw [sem_shr (hmw.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [bv_shr, vm0, BitVec.toNat_ofNat]
      omega) fun hi vs19 e19 hhi' => ?_
  have vlo : (BitVec.ofNat 64 (m0 % 2 ^ 32)).toNat = m0 % 2 ^ 32 := by rw [BitVec.toNat_ofNat]; omega
  have vhi : (BitVec.ofNat 64 (m0 / 2 ^ 32)).toNat = m0 / 2 ^ 32 := by rw [BitVec.toNat_ofNat]; omega
  have hlh : Limbs vs19 [lo, hi] := fun ix hix => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl
    · have := hlo'.mono e19; exact ⟨this.1, by rw [this.2, vlo]; omega⟩
    · exact ⟨hhi'.1, by rw [hhi'.2, vhi]; omega⟩
  have vlh : lval vs19 [lo, hi] = m0 := by
    simp only [lval, (hlo'.mono e19).2, hhi'.2, vlo, vhi]; omega
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [lo, hi] D (by simp [hD6]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hlh.mono hv, hDl.mono (by ext_tac)⟩)
    fun Pl vs20 e20 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hlh e20, vlh, lval_mono hDl (by ext_tac), hDv] at hP3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) (Xl.take 6) (Pl.take 6)
      (by simp [hX2, hP2, hA6, hD6]))
    (fun vs hv => ⟨hm.mono (by ext_tac), h1.mono (by ext_tac), (hX1.take 6).mono (by ext_tac),
      (hP1.take 6).mono hv⟩)
    fun T vs21 e21 ⟨hTl, hTn, hTv⟩ => ?_
  have l6 : (Xl.take 6).length = 6 := by simp [hX2, hA6]
  rw [lval_mono (hX1.take 6) (by ext_tac), lval_mono (hP1.take 6) e21, lval_take hX1, lval_take hP1,
    hXv, hP3, l6] at hTv
  have hTR : lval vs21 (T.take 6) = R := by
    rw [lval_take hTl]
    change lval vs21 T % 2 ^ 192 = R
    have hR192 : R < 2 ^ 192 := lt_of_lt_of_le hR64 (by
      calc 64 * Dv ≤ 64 * 2 ^ 161 := Nat.mul_le_mul_left _ hD2.le
        _ ≤ 2 ^ 192 := by norm_num)
    have e : X = m0 * Dv + R := by omega
    have e2 : X % 2 ^ 192 = (m0 * Dv % 2 ^ 192 + R) % 2 ^ 192 := by
      rw [e, Nat.add_mod, Nat.mod_eq_of_lt hR192]
    change lval vs21 T + m0 * Dv % 2 ^ 192 = X % 2 ^ 192 + 2 ^ 192 at hTv
    omega
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [c32] D (by simp [hD6]))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.of_has (hc32.mono (by ext_tac)) (by decide),
      hDl.mono (by ext_tac)⟩)
    fun E vs22 e22 ⟨hE1, hE2, hE3⟩ => ?_
  have v32 : lval vs22 [c32] = 32 := by
    simp only [lval, (hc32.mono (by ext_tac : Ext vs16 vs22)).2]; rfl
  rw [v32, lval_mono hDl (by ext_tac), hDv] at hE3
  have hD32 : lval vs22 (E.take 6) = 32 * Dv := by
    rw [lval_take hE1, hE3]; exact Nat.mod_eq_of_lt (by omega)
  have hzz : lval vs22 [zr, zr, zr, zr, zr] = 0 ∧ Limbs vs22 [zr, zr, zr, zr, zr] := by
    have h := hz.mono (by ext_tac : Ext vs0 vs22)
    refine ⟨by simp only [lval, h.2]; rfl, fun ix hix => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hix
    subst hix; exact ⟨h.1, by rw [h.2]; decide⟩
  refine Spec.gen_step (gSteps_spec_w ρ₀ (mask := mask) (one := one) (E.take 6) (by simp [hE2, hD6]) 6
      (T.take 6) [zr, zr, zr, zr, zr] (by simp [hTn, l6]) rfl (by norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), h1.mono (by ext_tac), (hTl.take 6).mono (by ext_tac),
      hzz.2.mono hv, (hE1.take 6).mono hv,
      by rw [lval_mono (hTl.take 6) (by ext_tac), hTR, lval_mono (hE1.take 6) hv, hD32]; omega,
      by rw [lval_mono (hE1.take 6) hv, hD32]; omega,
      by rw [lval_mono hzz.2 hv, hzz.1]; positivity⟩)
    fun o vs23 e23 ⟨ho1, ho1l, ho2, ho2l, hov⟩ => ?_
  rw [lval_mono (hE1.take 6) e23, lval_mono (hTl.take 6) (by ext_tac), lval_mono hzz.2 e23, hD32, hTR,
    hzz.1] at hov
  have hq : lval vs23 o.2 = M - m0 := by
    have h2 := congrArg Prod.snd hov
    simp only at h2
    rw [h2]
    obtain ⟨g1, g2⟩ := tDiv_spec (D := 32 * Dv) 6 (R, 0) (by simp only; omega)
    simp only [mul_zero, add_zero] at g2
    set Q := (tDiv (32 * Dv) 6 (R, 0)).2
    set R' := (tDiv (32 * Dv) 6 (R, 0)).1
    rw [← hRq]; symm
    have e : R' + 64 * (Q * Dv) = 64 * R := by
      rw [show 64 * R = 2 ^ 6 * R by norm_num, ← g2]; ring
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [add_mul, one_mul]; omega
  have hq0 : Has vs23 (o.2.getD 0 0) (BitVec.ofNat 64 (M - m0)) := by
    have h0 := limbs_has ho2 (k := 0) (by omega)
    refine ⟨h0.1, h0.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
    rw [lval_limb ho2 (by omega), hq, BitVec.toNat_ofNat, show 32 * 0 = 0 from rfl, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine Spec.emit_step (w := BitVec.ofNat 64 M) (fun vs hv => by
      rw [sem_add (hmw.mono (by ext_tac)) (hq0.mono hv), ← BitVec.ofNat_add]
      congr 1; omega) fun mm vs24 e24 hmm => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (w := BitVec.ofNat 64 W) (fun _ _ _ => trivial))
    (fun vs hv => ⟨?_, trivial⟩) fun o vs hv h => h.1
  rw [sem_add (hbs.mono (by ext_tac)) (hmm.mono hv), ← BitVec.ofNat_add, hW']

end Mathri.Tan
