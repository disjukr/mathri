/-
`1/a` in a pair (`pInv_near`), for `Mathri.Special.F64.EllSum`.
-/
module

public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.F64.EllPoly
import Mathri.Special.F64.EllInit
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/a`. -/
def pInv (b : Bool) (a : Pair) : Pair := pDiv b (d64 0x3ff0000000000000, d64 0) a

/-- The terms of the end that `F` and `E` share: `μ`, `P(μ) - 1`, `S` and `τ·S·(C/U)·μ`. -/
structure SumV where
  mu : Binary64
  p0 : Binary64
  S : Binary64
  G : Binary64

def sumV (b : Bool) (ia f a U s C τ : Binary64) : SumV :=
  let v := f * ia
  let mu := v * v
  let iU := d64 0x3ff0000000000000 / U
  let S := a * s * iU
  { mu := mu, p0 := mu * p0F b mu, S := S, G := S * (C * iU) * (τ * mu) }

variable {a f U s C τ T δ K : ℝ}

/-- `x·y + z` for terms up to `2^980`. -/
theorem pFm_big (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) {M : ℝ}
    (h1 : |val x * val y| ≤ M) (h2 : |val z| ≤ M) (hM : M ≤ 2 ^ 980) :
    Fin64 (pFm b x y z) ∧ |val (pFm b x y z) - (val x * val y + val z)| ≤ 4 / 2 ^ 53 * M + 4 / 2 ^ 1000 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans h1
  have hs := (abs_add_le (val x * val y) (val z)).trans (add_le_add h1 h2)
  have B : (2 : ℝ) ^ 980 * 8 ≤ 2 ^ 1000 := by norm_num
  have M1 : (1 : ℝ) ≤ 2 ^ 980 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  cases b
  · change Fin64 (x * y + z) ∧ |val (x * y + z) - _| ≤ _
    obtain ⟨f1, -, e1⟩ := op_mul fx fy (h1.trans (by linarith only [hM, B, M0]))
    have a1 : |val (x * y) + val z| ≤ 3 * M + 1 / 2 ^ 1000 := by
      have := abs_add_le (val (x * y) - val x * val y) (val x * val y + val z)
      rw [show val (x * y) - val x * val y + (val x * val y + val z) = val (x * y) + val z by ring] at this
      linarith only [this, e1, hs, h1, M0]
    obtain ⟨f2, -, e2⟩ := op_add f1 fz (a1.trans (by linarith only [hM, B, t1, M1]))
    refine ⟨f2, ?_⟩
    have := abs_add_le (val (x * y + z) - (val (x * y) + val z)) (val (x * y) - val x * val y)
    rw [show val (x * y + z) - (val (x * y) + val z) + (val (x * y) - val x * val y) = val (x * y + z) - (val x * val y + val z) by ring] at this
    linarith only [this, e1, e2, a1, h1, M0, t0]
  · change Fin64 (ExecFloat.Binary.fma x y z) ∧ |val (ExecFloat.Binary.fma x y z) - _| ≤ _
    obtain ⟨f, e1⟩ := op_fma fx fy fz (hs.trans (by linarith only [hM, B, M0]))
    exact ⟨f, by linarith only [e1, hs, M0, t0]⟩

/-- `1/a` in a pair, its high part within `2.5·2^-53`. -/
theorem pInv_near (b : Bool) {pa : Pair} {n : ℕ} (ha : Prn K n pa a) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 38) (hn : n ≤ 100) (a0 : 1 / 32 ≤ a) (a1 : a ≤ 1) :
    Fin64 (pInv b pa).1 ∧ Fin64 (pInv b pa).2 ∧ |val (pInv b pa).1 - 1 / a| ≤ 5 / 2 / 2 ^ 53 * (1 / a) ∧ |val (pInv b pa).2| ≤ 3 / 2 ^ 53 * (1 / a) ∧
      |val (pInv b pa).1 + val (pInv b pa).2 - 1 / a| ≤ 1 / 2 ^ 61 * (1 / a) := by
  obtain ⟨fo, vo⟩ := dq_one_ok
  have fz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (show decodes 0 0 = true by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ap : 0 < a := by linarith only [a0]
  have o : Prn 0 1 (d64 0x3ff0000000000000, d64 0) (1 : ℝ) := by
    refine ⟨⟨fo, fz.1, by norm_num, by norm_num, ?_, ?_⟩, ?_⟩ <;> simp only [vo, fz.2, abs_zero, add_zero, sub_self] <;> positivity
  have q := Pr.div b o ha le_rfl K0 (by norm_num) (hK.trans (by norm_num)) (by norm_num) (by omega) (by
    rw [div_le_iff₀ ap]; linarith only [a0])
  have hd := abs_le.1 (ha.headT (hK.trans (by norm_num)))
  have V0 : 0 < 1 / a := by positivity
  have y0 : 0 < val pa.1 := by linarith only [hd.1, ap]
  have h1 : |1 / val pa.1 - 1 / a| ≤ 21 / 16 / 2 ^ 53 * (1 / a) := by
    rw [show 1 / val pa.1 - 1 / a = (a - val pa.1) / val pa.1 * (1 / a) by field_simp, abs_mul, abs_of_pos V0]
    refine mul_le_mul_of_nonneg_right ?_ V0.le
    rw [abs_div, abs_of_pos y0, div_le_iff₀ y0, abs_sub_comm]
    exact (ha.headT (hK.trans (by norm_num))).trans (by linarith only [hd.1, ap])
  have V1 : 1 / a ≤ 32 := by rw [div_le_iff₀ ap]; linarith only [a0]
  have h1' := abs_le.1 h1
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / a) := by
    have : 1 ≤ 1 / a := by rw [le_div_iff₀ ap]; linarith only [a1]
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700)]
  have w0 : 0 ≤ 1 / val pa.1 := by positivity
  obtain ⟨f1, e1⟩ := op_quo fo ha.fh y0.ne' (by rw [vo, abs_of_nonneg w0]; linarith only [h1'.2, V1, V0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000)])
  rw [vo, abs_of_nonneg w0] at e1
  have e1' := abs_le.1 e1
  have o1 : val (d64 0x3ff0000000000000 * (d64 0x3ff0000000000000 / pa.1)) = val (d64 0x3ff0000000000000 / pa.1) := by
    obtain ⟨-, v, -⟩ := op_mul fo f1 (by
      rw [vo, one_mul, abs_le]; constructor <;> linarith only [h1'.1, h1'.2, e1'.1, e1'.2, V1, V0, (by norm_num : (64 : ℝ) ≤ 2 ^ 1000), t])
    rw [v, vo, one_mul, roundAt_of_onGrid (onGrid_val f1)]
  have hh : |val (pInv b pa).1 - 1 / a| ≤ 5 / 2 / 2 ^ 53 * (1 / a) := by
    change |val (d64 0x3ff0000000000000 * (d64 0x3ff0000000000000 / pa.1)) - _| ≤ _
    rw [o1, abs_le]; constructor <;> linarith only [h1'.1, h1'.2, e1'.1, e1'.2, t, V0]
  have k : (0 + K + 64) / 2 ^ 100 ≤ 1 / 2 ^ 61 := by rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]
  have er := q.err.trans (mul_le_mul_of_nonneg_right k V0.le)
  refine ⟨q.fh, q.fl, hh, ?_, er⟩
  have er' := abs_le.1 er
  have hh' := abs_le.1 hh
  change |val (pDiv b _ pa).2| ≤ _
  change -(5 / 2 / 2 ^ 53 * (1 / a)) ≤ val (pDiv b _ pa).1 - _ ∧ val (pDiv b _ pa).1 - _ ≤ _ at hh'
  rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, hh'.1, hh'.2, V0]

end Mathri.Special.F64
