/-
The amplitude of `sumO` (`Mathri.Special.BesselN.F64.OscFn`): `osA` is `√(2/(πr))` within `2^-88` of itself for every `x`.
-/
module

public import Mathri.Special.BesselN.F64.OscGeo
import Mathri.Special.BesselN.F64.OsAmp
import Mathri.Special.BesselN.F64.OscWide
import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- `√(2/(πr))`, scaled. -/
def osAm (b : Bool) (r : Binary64 × Binary64) : Binary64 × Binary64 := rootdD b (nrmD (divdD b (word 0x3fe45f306dc9c883, word 0xbc86b01ec5417056) r))
/-- What undoes the scale. -/
def osSo (x : Binary64) : Binary64 := if word 0x5f30000000000000 < x then word 0x2f10000000000000 else word 0x3ff0000000000000
/-- The amplitude. -/
def osA (b : Bool) (r : Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 := ((osAm b r).1 * osSo x, (osAm b r).2 * osSo x)

private theorem cW : (Fin64 (word 0x3fe45f306dc9c883) ∧ val (word 0x3fe45f306dc9c883) = 5734161139222659 / 2 ^ 53) ∧
    (Fin64 (word 0xbc86b01ec5417056) ∧ val (word 0xbc86b01ec5417056) = -(3193047846271019 / 2 ^ 106)) := by
  have k1 := of_decodes (w := 0x3fe45f306dc9c883) (q := 5734161139222659 / 2 ^ 53) (by decide +kernel)
  have k2 := of_decodes (w := 0xbc86b01ec5417056) (q := -(3193047846271019 / 2 ^ 106)) (by decide +kernel)
  exact ⟨⟨k1.1, by have := k1.2; push_cast at this; exact this⟩, k2.1, by have := k2.2; push_cast at this; exact this⟩

theorem two_pi_near : |val (word 0x3fe45f306dc9c883) + val (word 0xbc86b01ec5417056) - 2 / Real.pi| ≤ 1 / 2 ^ 100 := by
  obtain ⟨⟨-, v1⟩, -, v2⟩ := cW
  have p0 := Mathri.Real.piLo_lt
  have p1 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at p0; unfold Mathri.Real.piHi at p1
  push_cast at p0 p1
  have p := Real.pi_pos
  rw [v1, v2, show ∀ a : ℝ, a - 2 / Real.pi = (a * Real.pi - 2) / Real.pi from fun a => by field_simp, abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]
  constructor <;> linarith only [p0, p1]

private theorem w270 : Fin64 (word 0x2f10000000000000) ∧ val (word 0x2f10000000000000) = 1 / 2 ^ 270 := by
  have k := of_decodes (w := 0x2f10000000000000) (q := 1 / 2 ^ 270) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩

/-- A product by `2^-270` is exact if it is not tiny. -/
private theorem grid270 {a : ℝ} (h : OnGrid a) (h0 : 1 / 2 ^ 300 ≤ |a|) : OnGrid (a * (1 / 2 ^ 270)) := by
  obtain ⟨m, e, rfl, hm, -⟩ := h
  refine ⟨m, e - 270, ?_, hm, ?_⟩
  · rw [zpow_sub₀ two_ne_zero]; norm_num; ring
  · by_contra c
    have c1 : e ≤ -500 := by omega
    have m1 : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm.le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at h0
    have := h0.trans (mul_le_mul m1 (zpow_le_zpow_right₀ one_le_two c1) (by positivity) (by positivity))
    norm_num at this

theorem osA_ok (b : Bool) {n x : Binary64} {r : ℝ} (h : OIn n x r) : Fin64 (osA b (oR b n x) x).1 ∧ Fin64 (osA b (oR b n x) x).2 ∧
    |val (osA b (oR b n x) x).1 - √(2 / (Real.pi * r))| ≤ √(2 / (Real.pi * r)) / 2 ^ 46 ∧ |val (osA b (oR b n x) x).2| ≤ √(2 / (Real.pi * r)) / 2 ^ 45 ∧
      |val (osA b (oR b n x) x).1 + val (osA b (oR b n x) x).2 - √(2 / (Real.pi * r))| ≤ √(2 / (Real.pi * r)) / 2 ^ 88 ∧
      1 / 2 ^ 530 ≤ √(2 / (Real.pi * r)) ∧ √(2 / (Real.pi * r)) ≤ 1 / 4 := by
  obtain ⟨⟨c1, v1⟩, c2, v2⟩ := cW
  obtain ⟨s, hs⟩ := h.scale
  have R := h.r_ok hs b
  obtain ⟨-, k1, k2⟩ := h.rs_ge hs
  have r0 := h.r0
  have s0 := hs.s0
  have ρ0 := mul_pos r0 s0
  have pi0 := Real.pi_pos
  obtain ⟨C, hC⟩ : ∃ C, C = 2 / Real.pi := ⟨_, rfl⟩
  have C0 : 63 / 100 ≤ C := by rw [hC, le_div_iff₀ pi0]; linarith only [Real.pi_lt_d4]
  have C1 : C ≤ 64 / 100 := by rw [hC, div_le_iff₀ pi0]; linarith only [Real.pi_gt_d4]
  obtain ⟨g1, g2, e1, e2, e3⟩ := os_quo b (c := (word 0x3fe45f306dc9c883, word 0xbc86b01ec5417056)) (r := oR b n x) (C := C) (ρ := r * s) c1 c2 R.fh R.fl
    (by rw [v1]; norm_num) (by rw [v1]; norm_num) (by rw [v2, abs_neg, abs_of_pos (by norm_num)]; norm_num) (by rw [hC]; exact two_pi_near) k1 k2
    (R.l.trans (by linarith only [ρ0])) R.e
  set p := divdD b (word 0x3fe45f306dc9c883, word 0xbc86b01ec5417056) (oR b n x) with hp
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / (r * s) := ⟨_, rfl⟩
  have i0 : 0 < i := by rw [hi]; positivity
  have i1 : i ≤ 2 ^ 50 := by rw [hi, div_le_iff₀ ρ0]; linarith only [k1]
  have i2 : 1 / 2 ^ 500 ≤ i := by rw [hi]; exact one_div_le_one_div_of_le ρ0 k2
  rw [div_eq_mul_one_div _ (r * s), div_eq_mul_one_div (1 / 2 ^ 50) (r * s), ← hi] at e1
  rw [div_eq_mul_one_div (2 / 2 ^ 50) (r * s), ← hi] at e2
  rw [div_eq_mul_one_div C (r * s), div_eq_mul_one_div (1 / 2 ^ 94) (r * s), ← hi] at e3
  have q0 := mul_le_mul_of_nonneg_right C0 i0.le
  have q1 := mul_le_mul_of_nonneg_right C1 i0.le
  have e1' := abs_le.1 e1
  have p0 : 0 < val p.1 := by linarith only [e1'.1, q0, i0]
  have B : Pb p (C * i) (val p.1) (2 / 2 ^ 50 * i) (1 / 2 ^ 94 * i) := ⟨g1, g2, by rw [abs_of_pos p0], e2, e3⟩
  have W := (B.nrmW (S := i) (by rw [abs_of_pos p0]; linarith only [e2, e1'.1, q0, i0]) (by rw [abs_of_pos p0]; linarith only [e1'.2, q1, i1, i0, (by norm_num : (2 : ℝ) ^ 50 ≤ 2 ^ 1010)])
    (by rw [abs_of_pos (by linarith only [q0, i0])]; linarith only [q1, i0])).1
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * i := le_trans (by norm_num) (mul_le_mul_of_nonneg_left i2 (by positivity))
  obtain ⟨f1, f2, a1, a2, a3⟩ := os_root b (Q := C * i) W.fh W.fl (by linarith only [q0, i2, i0]) (by linarith only [q1, i1, i0]) (W.l.trans (by linarith only [q0, t, i0]))
    (W.e.trans (by linarith only [q0, i0]))
  change Fin64 (osAm b (oR b n x)).1 at f1
  change Fin64 (osAm b (oR b n x)).2 at f2
  change |val (osAm b (oR b n x)).1 - _| ≤ _ at a1
  change |val (osAm b (oR b n x)).2| ≤ _ at a2
  change |val (osAm b (oR b n x)).1 + val (osAm b (oR b n x)).2 - _| ≤ _ at a3
  obtain ⟨B, hB⟩ : ∃ B, B = √(C * i) := ⟨_, rfl⟩
  rw [← hB] at a1 a2 a3
  have B0 : 1 / 2 ^ 251 ≤ B := by rw [hB]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) (by linarith only [q0, i2, i0] : 63 / 100 * (1 / 2 ^ 500) ≤ C * i))
  have B1 : B ≤ 2 ^ 25 := by rw [hB]; exact Real.sqrt_le_iff.2 ⟨by norm_num, (by linarith only [q1, i1, i0] : C * i ≤ 2 ^ 50).trans (by norm_num)⟩
  have Bp : 0 < B := lt_of_lt_of_le (by positivity) B0
  have a1' := abs_le.1 a1
  have m1 : B / 2 ≤ val (osAm b (oR b n x)).1 := by linarith only [a1'.1, Bp]
  -- the scale undone
  have so : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 1 / 2 ^ 270 ≤ σ ∧ Fin64 (osSo x) ∧ val (osSo x) = σ ∧ OnGrid (val (osAm b (oR b n x)).1 * σ) ∧ √(2 / (Real.pi * r)) = B * σ := by
    have f5 := of_decodes (w := 0x5f30000000000000) (q := 2 ^ 500) (by decide +kernel)
    have v5 : val (word 0x5f30000000000000) = 2 ^ 500 := by have := f5.2; push_cast at this; exact this
    rcases hs.c with ⟨e, c⟩ | ⟨e, c⟩
    · have o : osSo x = word 0x3ff0000000000000 := ite_eq_right (by rw [lt_iff f5.1 h.fx]; exact not_lt.2 (c.trans v5.ge))
      refine ⟨1, one_pos, le_rfl, by norm_num, by rw [o]; exact word_one'.1, by rw [o]; exact word_one'.2, by rw [mul_one]; exact onGrid_val f1, ?_⟩
      rw [mul_one, hB, hC, hi, e, mul_one]; congr 1; field_simp
    · have o : osSo x = word 0x2f10000000000000 := ite_eq_left (by rw [lt_iff f5.1 h.fx]; exact v5.trans_lt c)
      refine ⟨1 / 2 ^ 270, by positivity, by norm_num, le_rfl, by rw [o]; exact w270.1, by rw [o]; exact w270.2,
        grid270 (onGrid_val f1) (by rw [abs_of_pos (by linarith only [m1, Bp])]; linarith only [m1, B0, (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 252)]), ?_⟩
      rw [hB, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 270), ← Real.sqrt_mul (by linarith only [q0, i0] : 0 ≤ C * i), hC, hi, e]
      congr 1; field_simp
  obtain ⟨σ, σ0, σ1, σ2, fo, vo, gr, eA⟩ := so
  have A1 : √(2 / (Real.pi * r)) ≤ 1 / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul Real.pi_gt_three.le h.r22 (by norm_num) pi0.le
    linarith only [this]
  rw [eA] at A1 ⊢
  have A0 : 1 / 2 ^ 530 ≤ B * σ := le_trans (by norm_num) (mul_le_mul B0 σ2 (by positivity) Bp.le)
  have Ap := mul_pos Bp σ0
  have tA : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * (B * σ) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left A0 (by positivity))
  have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have n1 : |val (osAm b (oR b n x)).1 * σ - B * σ| ≤ B * σ / 2 ^ 46 := by
    rw [← sub_mul, abs_mul, abs_of_pos σ0]; have := mul_le_mul_of_nonneg_right a1 σ0.le; linarith only [this]
  have n1' := abs_le.1 n1
  have n2 : |val (osAm b (oR b n x)).2 * σ| ≤ B * σ / 2 ^ 46 := by
    rw [abs_mul, abs_of_pos σ0]; have := mul_le_mul_of_nonneg_right a2 σ0.le; linarith only [this]
  have n3 : |(val (osAm b (oR b n x)).1 + val (osAm b (oR b n x)).2 - B) * σ| ≤ B * σ / 2 ^ 90 := by
    rw [abs_mul, abs_of_pos σ0]; have := mul_le_mul_of_nonneg_right a3 σ0.le; linarith only [this]
  have n3' := abs_le.1 n3
  obtain ⟨o1, -, -⟩ := op_mul f1 fo (by rw [vo, abs_of_pos (by linarith only [n1'.1, Ap])]; linarith only [n1'.2, A1, big, Ap])
  have w1 : val (osA b (oR b n x) x).1 = val (osAm b (oR b n x)).1 * σ := by
    show val ((osAm b (oR b n x)).1 * osSo x) = _
    rw [mul_exact o1 (by rw [vo]; exact gr), vo]
  obtain ⟨o2, -, w2⟩ := op_mul f2 fo (by rw [vo]; linarith only [n2, A1, big, Ap])
  rw [vo] at w2
  change |val (osA b (oR b n x) x).2 - _| ≤ _ at w2
  have w2' := abs_le.1 w2; have n2' := abs_le.1 n2
  refine ⟨o1, o2, by rw [w1]; exact n1, ?_, ?_, A0, A1⟩
  · rw [abs_le]; constructor <;> linarith only [w2'.1, w2'.2, n2, n2'.1, n2'.2, tA, Ap]
  · rw [w1, abs_le]; constructor <;> linarith only [w2'.1, w2'.2, n2, n3'.1, n3'.2, tA, Ap]

end Mathri.Special.BesselN.F64
