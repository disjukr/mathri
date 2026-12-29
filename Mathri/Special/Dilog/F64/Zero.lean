/-
The row of the second zero of `Li₂` in the binary64 `dilog`, `12.5 ≤ x ≤ 13`: within an ulp (`zero_cell`), by the checks
of the row for each binade of `|x - c|` and by the values on the 3 numbers next to the zero.
-/
module

public import Mathri.Special.Dilog.F64.Cert.Pts
public import Mathri.Special.Dilog.F64.Cert.Rows26
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.F64 Mathri.IR Mathri.Erf Mathri.Special.F64 FloatLib.Floats

/-- Two parts within `2^-54` of the value. -/
theorem sum_ulp {s l : Binary64} {V : ℝ} (fs : Fin64 s) (fl : Fin64 l) (h : |val s + val l - V| ≤ 1 / 2 ^ 54 * |V|)
    (hV : |V| ≤ 2 ^ 63) : Fin64 (s + l) ∧ |val (s + l) - V| ≤ ulp V := by
  have h1 := abs_sub_abs_le_abs_sub (val s + val l) V
  obtain ⟨f, v⟩ := add_ok fs fl (by norm_num at h hV ⊢; linarith only [h, h1, hV])
  refine ⟨f, ?_⟩
  rw [v]
  have hu := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  exact faithful (by linarith only [h, hu])

/-- A binade of `|z|`. -/
private theorem binade {z : ℝ} (h0 : 1 / 2 ^ 48 ≤ |z|) (h1 : |z| < 1 / 2) :
    ∃ i < 47, 1 / 2 ^ (i + 1 + 1) ≤ |z| ∧ |z| ≤ 1 / 2 ^ (i + 1) := by
  classical
  have ex : ∃ i, 1 / 2 ^ (i + 1 + 1) ≤ |z| := ⟨46, h0⟩
  refine ⟨Nat.find ex, lt_of_le_of_lt (Nat.find_min' ex h0) (by norm_num), Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | j
  · norm_num at h1 ⊢; exact h1.le
  · exact (not_le.1 (Nat.find_min ex (m := j) (by omega))).le

/-- The 3 numbers. -/
private theorem pts (b : Bool) {n : ℕ} (hn : n < 3) {x : Binary64} (hx : ExecFloat.Binary.toNatBits x = Cert.Pts.x0 + n) :
    Fin64 ((rowF b Data.T x (d64 wO.toNat - x)).1 + (rowF b Data.T x (d64 wO.toNat - x)).2) ∧
      |val ((rowF b Data.T x (d64 wO.toNat - x)).1 + (rowF b Data.T x (d64 wO.toNat - x)).2) - dilog (val x)| ≤
        ulp (dilog (val x)) := by
  obtain ⟨h1, h2⟩ := Cert.Pts.near n hn
  obtain ⟨h3, h4⟩ := Cert.Pts.run b n hn
  have ex : x = ExecFloat.Binary.ofNatBits (Cert.Pts.x0 + n) := by rw [← hx, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold Cert.Pts.runN at h3 h4
  dsimp only at h3 h4
  rw [← ex] at h3 h4
  set r := (rowF b Data.T x (d64 wO.toNat - x)).1 + (rowF b Data.T x (d64 wO.toNat - x)).2
  obtain ⟨fr, vr⟩ := of_decodes (decodes_dq h3)
  obtain ⟨-, vx⟩ := of_decodes (decodes_dq h1)
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at fr vr
  rw [← ex] at vx
  have hp := dlOK_spec h2
  have h5 := (Rat.cast_le (K := ℝ)).2 h4
  rw [← vx] at hp
  push_cast at h5 hp
  rw [← vr] at h5
  refine ⟨fr, ?_⟩
  have hu := ulp_ge (dilog (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  set Y : ℝ := ((Cert.Pts.ys.getD n 0 : ℤ) : ℝ) / 2 ^ 160
  have t1 := abs_sub_le (val r) Y (dilog (val x))
  rw [abs_sub_comm Y] at t1
  have t2 := abs_sub_abs_le_abs_sub Y (dilog (val x))
  rw [abs_sub_comm Y] at t2
  norm_num at t1 t2 hp h5 hu ⊢
  linarith only [t1, t2, hp, h5, hu]

private theorem three {m : ℤ} (h : |m - 7090450573037741| < 2) : ∃ n < 3, m = 7090450573037740 + ((n : ℕ) : ℤ) := by
  rw [abs_lt] at h
  exact ⟨(m - 7090450573037740).toNat, by omega, by omega⟩

/-- The word of a positive number. -/
theorem pos_word {x : Binary64} (fx : Fin64 x) (h : 1 ≤ val x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := by
  apply Nat.mod_eq_of_lt
  by_contra hc
  have hv := val_word fx (word_normal (le_trans (by norm_num) (h.trans (le_abs_self _))))
  rw [ite_eq_right hc] at hv
  have : 0 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by unfold wordAbs; positivity
  linarith only [hv, this, h]

private theorem x0_val : ∀ n < 3, dq (Cert.Pts.x0 + n) = ((7090450573037740 + n : ℕ) : ℚ) / 2 ^ 49 ∧
    2 ^ 52 ≤ Cert.Pts.x0 + n ∧ Cert.Pts.x0 + n < 2 ^ 63 := by decide +kernel

private theorem ends : cLo 215 = 25 / 2 ∧ cHi 215 = 13 ∧ Cert.Rows26.D215.c = 7090450573037741 / 2 ^ 49 := by decide +kernel

/-- **The row of the zero.** -/
theorem zero_cell (b : Bool) {x : Binary64} (fx : Fin64 x) (er : rowR (d64 wO.toNat - x) = BitVec.ofNat 32 215 * 13#32)
    (l1 : (cLo 215 : ℝ) - 1 / 2 ^ 40 ≤ val x) (l2 : val x ≤ cHi 215 + 1 / 2 ^ 40) (hV : |dilog (val x)| ≤ 2 ^ 63) :
    Fin64 ((rowF b Data.T x (d64 wO.toNat - x)).1 + (rowF b Data.T x (d64 wO.toNat - x)).2) ∧
      |val ((rowF b Data.T x (d64 wO.toNat - x)).1 + (rowF b Data.T x (d64 wO.toNat - x)).2) - dilog (val x)| ≤
        ulp (dilog (val x)) := by
  obtain ⟨E1, E2, E3⟩ := ends
  have H := Cert.Rows26.poly215
  have ht := Cert.Rows26.tay215
  simp only [zeroChk, Bool.and_eq_true] at H
  obtain ⟨⟨⟨hp, hsl⟩, hg⟩, hs⟩ := H
  have hT := tayOK_spec ht
  have hb := ht
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, b1⟩, b2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have b1' : (Cert.Rows26.C215.u : ℝ) + Cert.Rows26.C215.v ≤ Cert.Rows26.C215.b := by exact_mod_cast b1
  have b2' : (Cert.Rows26.C215.v : ℝ) - Cert.Rows26.C215.u ≤ Cert.Rows26.C215.b := by exact_mod_cast b2
  obtain ⟨fc, vc, R⟩ := TayRow.rngOK_spec hg
  obtain ⟨z1, z2⟩ := R _ l1 l2
  have hp2 : (0 : ℝ) < 2 ^ Cert.Rows26.C215.s := by positivity
  rw [E1] at l1
  rw [E2] at l2
  push_cast at l1 l2
  norm_num at l1 l2
  have x1 : 12 < val x := by linarith only [l1]
  have hz : |val x - Cert.Rows26.D215.c| ≤ (Cert.Rows26.C215.b : ℝ) / 2 ^ Cert.Rows26.C215.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hp2.le).trans z1, z2.trans (div_le_div_of_nonneg_right b1' hp2.le)⟩
  obtain ⟨fz, vz, -⟩ := diff_ok fx fc vc hs hz (by rw [abs_of_pos (by linarith only [x1])]; linarith only [x1])
  have e2 : rowF b Data.T x (d64 wO.toNat - x) =
      rowKerF b (rowWs Data.T 215) (x - SL.word (rowC Data.T 215)) (x - SL.word (rowC Data.T 215)) := by
    unfold rowF dK rowWs rowC; rw [er]
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) 3 (by rw [abs_of_pos (by linarith only [x1])]; norm_num; linarith only [x1])
  norm_num at hm
  rw [E3] at vz
  have hzm : val (x - SL.word (rowC Data.T 215)) = ((m - 7090450573037741 : ℤ) : ℝ) / 2 ^ 49 := by
    rw [vz, hm]; push_cast; ring
  by_cases hs : |m - 7090450573037741| < 2
  · -- one of the 3 numbers
    obtain ⟨n, hn3, hn⟩ := three hs
    obtain ⟨o1, o2, o3⟩ := x0_val n hn3
    refine pts b hn3 ?_
    have hW : wordAbs (Cert.Pts.x0 + n) = val x := by
      rw [wordAbs_dq (Cert.Pts.near n hn3).1 o2 o3, o1, hm, hn]; push_cast; ring
    obtain ⟨c1, c2, c3⟩ := word_cmp fx (c := Cert.Pts.x0 + n) o2
    rw [abs_of_pos (by linarith only [x1]), hW] at c1 c3
    have tm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := pos_word fx (by linarith only [x1])
    rw [tm] at c1 c3
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (Cert.Pts.x0 + n) with h | h | h
    · exact absurd (c1 h) (lt_irrefl _)
    · exact h
    · exact absurd (c3 h) (lt_irrefl _)
  · have a0 : 1 / 2 ^ 48 ≤ |val (x - SL.word (rowC Data.T 215))| := by
      rw [hzm, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 49), ← Int.cast_abs]
      have : (2 : ℝ) ≤ ((|m - 7090450573037741| : ℤ) : ℝ) := by exact_mod_cast not_lt.1 hs
      rw [le_div_iff₀ (by positivity)]; norm_num; push_cast at this; exact this
    have a1 : |val (x - SL.word (rowC Data.T 215))| < 1 / 2 := by
      rw [vz, abs_lt]; push_cast; constructor <;> norm_num <;> linarith only [l1, l2]
    obtain ⟨i, hi, i1, i2⟩ := binade a0 a1
    have e : (Cert.Rows26.D215.c : ℝ) + val (x - SL.word (rowC Data.T 215)) = val x := by rw [vz, E3]; ring
    rw [E3] at z1 z2
    obtain ⟨k1, k2, k3⟩ := TayRow.zeroOK_spec b hT hp hsl (Cert.Rows26.zok i hi) fz
      ⟨(m - 7090450573037741) * 32, by rw [hzm]; push_cast; ring⟩ i2 i1 (by rw [vz]; exact z1) (by rw [vz]; exact z2)
    rw [e] at k3
    rw [e2]
    exact sum_ulp k1 k2 k3 hV

end Mathri.Special.Dilog.F64
