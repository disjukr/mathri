/-
`cH` and `cG` in row `k` against `H` and `G` of `Mathri.Special.BesselV.SmallData` (`hg_ok`).
-/
module

public import Mathri.Special.BesselV.F32.CellAt
public import Mathri.Special.BesselV.F32.Data
public import Mathri.Special.BesselV.SmallData
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.Special.BesselV.F32.Tab
import Mathri.Special.BesselV.F32.Cert.S0
import Mathri.Special.BesselV.F32.Cert.S1
import Mathri.Special.BesselV.F32.Cert.S2
import Mathri.Special.BesselV.F32.Cert.S3
import Mathri.Special.BesselV.F32.Cert.S4
import Mathri.Special.BesselV.F32.Cert.S5
import Mathri.Special.BesselV.F32.Cert.S6
import Mathri.Special.BesselV.F32.Cert.S7
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV FloatLib.Floats

set_option exponentiation.threshold 2000

private def cS : Cel := ⟨0, 1, 1, 0, 1, 1, -1, 2, 2, [-1, 2], 2⟩

private theorem hH {k : ℕ} (hk : k < 8) : ∃ n L, cellOK cS n 10 10 9 (Data.eH.getD k 0) (10 ^ 12) (3 ^ 42) L (cwN spH Data.TK (896 + 144 * k)) (sH k) [[3 ^ 42]] = true := by
  interval_cases k
  exacts [⟨_, _, Cert.S0.h⟩, ⟨_, _, Cert.S1.h⟩, ⟨_, _, Cert.S2.h⟩, ⟨_, _, Cert.S3.h⟩, ⟨_, _, Cert.S4.h⟩, ⟨_, _, Cert.S5.h⟩, ⟨_, _, Cert.S6.h⟩, ⟨_, _, Cert.S7.h⟩]
private theorem hG {k : ℕ} (hk : k < 8) : ∃ n L, cellOK cS n 10 10 7 (Data.eG.getD k 0) (10 ^ 12) (3 ^ 42) L (cwN spG Data.TK (976 + 144 * k)) (sG k) [[3 ^ 42]] = true := by
  interval_cases k
  exacts [⟨_, _, Cert.S0.g⟩, ⟨_, _, Cert.S1.g⟩, ⟨_, _, Cert.S2.g⟩, ⟨_, _, Cert.S3.g⟩, ⟨_, _, Cert.S4.g⟩, ⟨_, _, Cert.S5.g⟩, ⟨_, _, Cert.S6.g⟩, ⟨_, _, Cert.S7.g⟩]

private theorem geo : geoOK cS 1 1 0 0 0 = true := by decide +kernel
private theorem ix : ∀ k < 8, ((BitVec.ofNat 32 k &&& 7#32) * 144#32 + 896#32).toNat = 896 + 144 * k ∧
    ((BitVec.ofNat 32 k &&& 7#32) * 144#32 + 896#32 + 80#32).toNat = 976 + 144 * k := by decide

/-- The errors of `H` and `G`, in units of `10^-12`. -/
private theorem eb : ∀ k < 8, Data.eH.getD k 0 ≤ (if k = 0 then 1013 else 2650) ∧ Data.eG.getD k 0 ≤ (if k = 0 then 1013 else 2650) := by decide

private theorem kh : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

theorem ev_one (a b : ℝ) : ev2 a b [[3 ^ 42]] / 3 ^ 42 = 1 := by simp only [ev2, ev1]; norm_num

theorem hg_ok (fma : Bool) {a y : Binary64} (fy : Fin64 y) {k : ℕ} (hk : k < 8) (hw : ixW (ktF a) = BitVec.ofNat 32 k) {α Y : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1)
    (ft : Fin64 (frF (ktF a))) (ht : |val (frF (ktF a))| ≤ 1 / 2) (et : |val (frF (ktF a)) - (1 * α - 1 / 2 - 0)| ≤ 1 / 2 ^ 41)
    (Y0 : 0 ≤ Y) (Y1 : Y ≤ 1) (hy : |val y - Y| ≤ 1 / 2 ^ 50) :
    let e : ℝ := (if k = 0 then 1013 else 2650) / 10 ^ 12 + 1 / 2 ^ 32
    Fin64 (cH fma a y) ∧ Fin64 (cG fma a y) ∧ |val (cH fma a y) - ev2 α Y (sH k) / 3 ^ 42| ≤ e ∧ |val (cG fma a y) - ev2 α Y (sG k) / 3 ^ 42| ≤ e ∧
      |val (cH fma a y)| ≤ 257 ∧ |val (cG fma a y)| ≤ 257 := by
  intro e
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨fu, vu⟩ := sub_ok fy kh.1 (by rw [kh.2]; exact (abs_le.2 ⟨by linarith only [y1, Y0], by linarith only [y2, Y1]⟩ : _ ≤ (1 : ℝ)).trans (one_le_pow₀ (by norm_num)))
  have eu := roundAt_err (val y - val (f64w 0x3fe0000000000000))
  rw [← vu, kh.2, u_eq] at eu
  have ab : |val y - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith only [y1, Y0], by linarith only [y2, Y1]⟩
  have eu' : |val (y - f64w 0x3fe0000000000000) - (Y - 1 / 2)| ≤ 1 / 2 ^ 49 := by
    have t := abs_sub_le (val (y - f64w 0x3fe0000000000000)) (val y - 1 / 2) (Y - 1 / 2)
    rw [show val y - 1 / 2 - (Y - 1 / 2) = val y - Y by ring] at t
    have := η_le
    norm_num at this eu t ab hy ⊢; linarith only [this, eu, t, ab, hy]
  have hu : |val (y - f64w 0x3fe0000000000000)| ≤ 1 := by
    obtain ⟨u1, u2⟩ := abs_le.1 eu'
    exact abs_le.2 ⟨by linarith only [u1, Y0], by linarith only [u2, Y1]⟩
  have eu2 : |val (y - f64w 0x3fe0000000000000) - ((1 : ℚ) * Y + (0 : ℚ) * Y ^ 2 - 1 / 2 - (0 : ℕ))| ≤ 1 / 2 ^ 41 := by
    push_cast; rw [show 1 * Y + 0 * Y ^ 2 - 1 / 2 - 0 = Y - 1 / 2 by ring]; exact eu'.trans (i2_le (by norm_num))
  have hT : |((1 : ℤ) : ℝ) * α - 1 / 2 - (0 : ℕ)| ≤ 1 := by push_cast; exact abs_le.2 ⟨by linarith only [α0], by linarith only [α1]⟩
  have hU : |((1 : ℚ) : ℝ) * Y + (0 : ℚ) * Y ^ 2 - 1 / 2 - (0 : ℕ)| ≤ 1 := by push_cast; exact abs_le.2 ⟨by linarith only [Y0], by linarith only [Y1]⟩
  have et' : |val (frF (ktF a)) - ((1 : ℤ) * α - 1 / 2 - (0 : ℕ))| ≤ 1 / 2 ^ 41 := by push_cast; exact et
  have ht' : |val (frF (ktF a))| ≤ 1 := ht.trans (by norm_num)
  have c1 : (cS.a₀ : ℝ) ≤ cS.A * α := by simp only [cS]; push_cast; linarith only [α0]
  have c2 : (cS.A : ℝ) * α ≤ cS.a₀ + cS.a₁ := by simp only [cS]; push_cast; linarith only [α1]
  have c3 : (cS.b₀ : ℝ) ≤ cS.B * Y := by simp only [cS]; push_cast; linarith only [Y0]
  have c4 : (cS.B : ℝ) * Y ≤ cS.b₀ + cS.b₁ := by simp only [cS]; push_cast; linarith only [Y1]
  obtain ⟨i1, i2⟩ := ix k hk
  obtain ⟨n1, L1, h1⟩ := hH hk
  obtain ⟨n2, L2, h2⟩ := hG hk
  have q1 := cell_val fma (kt := 4) (ku := 4) (by norm_num) (by norm_num) (by decide) h1 (B := 256) (by norm_num) (by norm_num) (tabH hk).1 (tabH hk).2 geo i1
    ft ht' fu hu c1 c2 c3 c4 et' eu2 hT hU
  have q2 := cell_val fma (kt := 4) (ku := 3) (by norm_num) (by norm_num) (by decide) h2 (B := 256) (by norm_num) (by norm_num) (tabG hk).1 (tabG hk).2 geo i2
    ft ht' fu hu c1 c2 c3 c4 et' eu2 hT hU
  have a1 := cwF_ok fma (kt := 4) (ku := 4) (by norm_num) (by norm_num) (by decide) (tabH hk).1 (by norm_num) (by norm_num) i1 ft ht' fu hu
  have a2 := cwF_ok fma (kt := 4) (ku := 3) (by norm_num) (by norm_num) (by decide) (tabG hk).1 (by norm_num) (by norm_num) i2 ft ht' fu hu
  have b1 := ab_ok (tabH hk).1 ht' hu
  have b2 := ab_ok (tabG hk).1 ht' hu
  have e1 : cwF fma spH 4 4 Data.TK ((BitVec.ofNat 32 k &&& 7#32) * 144#32 + 896#32) (frF (ktF a)) (y - f64w 0x3fe0000000000000) = cH fma a y := by
    rw [cH, rkF, hw]
  have e2 : cwF fma spG 4 3 Data.TK ((BitVec.ofNat 32 k &&& 7#32) * 144#32 + 896#32 + 80#32) (frF (ktF a)) (y - f64w 0x3fe0000000000000) = cG fma a y := by
    rw [cG, rkF, hw]
  rw [e1] at q1 a1
  rw [e2] at q2 a2
  obtain ⟨l1, l2⟩ := eb k hk
  have l1' : ((Data.eH.getD k 0 : ℤ) : ℝ) ≤ if k = 0 then 1013 else 2650 := by
    have : ((Data.eH.getD k 0 : ℤ) : ℝ) ≤ ((if k = 0 then 1013 else 2650 : ℤ) : ℝ) := by exact_mod_cast l1
    refine this.trans (le_of_eq ?_); split_ifs <;> norm_num
  have l2' : ((Data.eG.getD k 0 : ℤ) : ℝ) ≤ if k = 0 then 1013 else 2650 := by
    have : ((Data.eG.getD k 0 : ℤ) : ℝ) ≤ ((if k = 0 then 1013 else 2650 : ℤ) : ℝ) := by exact_mod_cast l2
    refine this.trans (le_of_eq ?_); split_ifs <;> norm_num
  have o := ev_one α Y
  simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_ofNat] at q1 q2 a1 a2 b1 b2
  rw [o] at q1 q2
  have m1 := abs_sub_abs_le_abs_sub (val (cH fma a y)) (ev2 (val (frF (ktF a))) (val (y - f64w 0x3fe0000000000000)) (cwN spH Data.TK (896 + 144 * k)) / 2 ^ 120)
  have m2 := abs_sub_abs_le_abs_sub (val (cG fma a y)) (ev2 (val (frF (ktF a))) (val (y - f64w 0x3fe0000000000000)) (cwN spG Data.TK (976 + 144 * k)) / 2 ^ 120)
  refine ⟨q1.1, q2.1, q1.2.trans ?_, q2.2.trans ?_, by linarith only [m1, a1.2, b1], by linarith only [m2, a2.2, b2]⟩
  · simp only [e]; linarith only [l1']
  · simp only [e]; linarith only [l2']

end Mathri.Special.BesselV.F32
