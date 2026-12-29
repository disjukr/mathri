/-
The row of the zero of `ψ` in the binary64 `digamma`, `23/16 ≤ x < 3/2`: within an ulp of `ψ(x)` (`zero_cell`), by the
checks of the row for each binade of `|x - c|` and by the values on the 7 numbers next to the zero.
-/
module

public import Mathri.Special.Digamma.F64.Cert.Pts
public import Mathri.Special.Digamma.F64.Cert.Rows0
import Mathri.Special.Digamma.F64.Parts
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binade of `|z|`. -/
private theorem binade {z : ℝ} (h0 : 1 / 2 ^ 50 ≤ |z|) (h1 : |z| ≤ 1 / 16) :
    ∃ i < 46, 1 / 2 ^ (i + 4 + 1) ≤ |z| ∧ |z| ≤ 1 / 2 ^ (i + 4) := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (lt_of_lt_of_le (by positivity) h0) (h1.trans (by norm_num))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h4 : 4 ≤ k := by
    by_contra hc
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (show k + 1 ≤ 4 by omega)
    norm_num at this h1
    linarith only [this, h1, hk1]
  have h50 : k ≤ 50 := by
    by_contra hc
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (show 51 ≤ k by omega)
    norm_num at this h0
    linarith only [this, h0, hk2]
  rw [one_div_pow] at hk1 hk2
  rcases eq_or_lt_of_le h50 with h | h
  · refine ⟨45, by norm_num, h0, ?_⟩
    rw [h] at hk2
    exact hk2.trans (by norm_num)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4
    refine ⟨i, by omega, ?_, ?_⟩
    · rw [add_comm i 4]; exact hk1.le
    · rw [add_comm i 4]; exact hk2

/-- The 7 numbers. -/
private theorem pts (b : Bool) {n : ℕ} (hn : n < 7) {x : Binary64} (hx : ExecFloat.Binary.toNatBits x = Cert.Pts.x0 + n) :
    Fin64 ((dK b Data.T x (x - dW Data.T x 12)).1 + (dK b Data.T x (x - dW Data.T x 12)).2) ∧
      |val ((dK b Data.T x (x - dW Data.T x 12)).1 + (dK b Data.T x (x - dW Data.T x 12)).2) - psi (val x)| ≤
        ulp (psi (val x)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Cert.Pts.near n hn
  have hr : Cert.Pts.runN b n = Cert.Pts.ws.getD n 0 := by
    cases b
    · exact Cert.Pts.okF n hn
    · exact Cert.Pts.okT n hn
  have ex : x = ExecFloat.Binary.ofNatBits (Cert.Pts.x0 + n) := by rw [← hx, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold Cert.Pts.runN at hr
  dsimp only at hr
  rw [← ex] at hr
  set r := (dK b Data.T x (x - dW Data.T x 12)).1 + (dK b Data.T x (x - dW Data.T x 12)).2
  have er : r = ExecFloat.Binary.ofNatBits (Cert.Pts.ws.getD n 0) := by rw [← hr, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨fr, vr⟩ := of_decodes (decodes_dq h1)
  obtain ⟨-, vx⟩ := of_decodes (decodes_dq h2)
  rw [← er] at fr vr
  rw [← ex, h3] at vx
  have hp := psiNear_spec h4
  have h5' := (Rat.cast_le (K := ℝ)).2 h5
  push_cast at h5' vx hp
  rw [← vx] at hp
  rw [← vr] at h5'
  refine ⟨fr, ?_⟩
  have hu := ulp_ge (psi (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  set Y : ℝ := ((Cert.Pts.ys.getD n 0 : ℤ) : ℝ) / 2 ^ 130
  have t1 := abs_sub_le (val r) Y (psi (val x))
  rw [abs_sub_comm Y] at t1
  have t2 := abs_sub_abs_le_abs_sub Y (psi (val x))
  rw [abs_sub_comm Y] at t2
  norm_num at t1 t2 hp h5' hu ⊢
  linarith only [t1, t2, hp, h5', hu]

private theorem seven {m : ℤ} (h : |m - 6582605983432255| < 4) : ∃ n < 7, m = 6582605983432252 + ((n : ℕ) : ℤ) := by
  rw [abs_lt] at h
  exact ⟨(m - 6582605983432252).toNat, by omega, by omega⟩

private theorem x0_mod : ∀ n < 7, 2 ^ 52 + (Cert.Pts.x0 + n) % 2 ^ 52 = 6582605983432252 + n ∧
    2 ^ 52 ≤ Cert.Pts.x0 + n ∧ Cert.Pts.x0 + n < 2 ^ 63 := by decide +kernel

private theorem top_mod {w : ℕ} (h : w / 2 ^ 48 = 0x3ff7) : w % 2 ^ 63 = w := by
  apply Nat.mod_eq_of_lt; omega

/-- **The row of the zero.** -/
theorem zero_cell (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : 1 ≤ val x) (h2 : val x < 16)
    (hb : ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3ff7) :
    Fin64 ((dK b Data.T x (x - dW Data.T x 12)).1 + (dK b Data.T x (x - dW Data.T x 12)).2) ∧
      |val ((dK b Data.T x (x - dW Data.T x 12)).1 + (dK b Data.T x (x - dW Data.T x 12)).2) - psi (val x)| ≤
        ulp (psi (val x)) := by
  obtain ⟨j, hj, er, l1, l2, hb'⟩ := row_of fx h1 h2
  obtain rfl : j = 7 := by rw [hb] at hb'; exact (Nat.add_left_cancel (n := 0x3ff0) (m := 7) hb').symm
  have hg := Cert.Rows0.rng7
  simp only [rngOK, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, f12⟩, -⟩, v12⟩, -⟩, u1⟩, u2⟩ := hg
  obtain ⟨g12, w12⟩ := of_decodes (decodes_dq f12)
  rw [v12] at w12
  have ed : dW Data.T x 12 = ExecFloat.Binary.ofNatBits (rwAt Data.T (BitVec.ofNat 32 7 <<< 4) 12) := by
    unfold dW; rw [er]
  rw [← ed] at g12 w12
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  have hc : val (dW Data.T x 12) = 6582605983432255 / 2 ^ 52 := by
    rw [w12]; simp only [Cert.Rows0.C7]; push_cast; rfl
  push_cast at u1' u2'
  simp only [Cert.Rows0.C7, Nat.cast_ofNat] at u1' u2'
  norm_num only at u1' u2' l1 l2 hc
  obtain ⟨fz, vz⟩ := sub_sterb fx g12 (by linarith only [hc, u2', l2]) (by linarith only [hc, u1', l1])
    (by norm_num; linarith only [h2])
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) 0 (by rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
  norm_num at hm
  have hz : val (x - dW Data.T x 12) = ((m - 6582605983432255 : ℤ) : ℝ) / 2 ^ 52 := by
    rw [vz, hc, hm]; push_cast; ring
  have hxz : val x = (Cert.Rows0.C7.a : ℝ) / 2 ^ Cert.Rows0.C7.t + val (x - dW Data.T x 12) := by
    rw [vz, hc]; simp only [Cert.Rows0.C7]; push_cast; norm_num
  have z1 : ((Cert.Rows0.C7.u : ℝ) - Cert.Rows0.C7.v) / 2 ^ Cert.Rows0.C7.s ≤ val (x - dW Data.T x 12) := by
    rw [vz]; simp only [Cert.Rows0.C7]; push_cast; norm_num only; linarith only [hc, u1', l1]
  have z2 : val (x - dW Data.T x 12) ≤ ((Cert.Rows0.C7.u : ℝ) + Cert.Rows0.C7.v) / 2 ^ Cert.Rows0.C7.s := by
    rw [vz]; simp only [Cert.Rows0.C7]; push_cast; norm_num only; linarith only [hc, u2', l2]
  by_cases hs : |m - 6582605983432255| < 4
  · -- one of the 7 numbers
    obtain ⟨n, hn7, hn⟩ := seven hs
    obtain ⟨o1, o2, o3⟩ := x0_mod n hn7
    refine pts b hn7 ?_
    obtain ⟨-, k2, k3, -, -⟩ := Cert.Pts.near n hn7
    have hW : wordAbs (Cert.Pts.x0 + n) = val x := by
      rw [wordAbs_dq k2 o2 o3, k3, hm, hn, o1]; push_cast; ring
    obtain ⟨c1, c2, c3⟩ := word_cmp fx (c := Cert.Pts.x0 + n) o2
    rw [abs_of_pos (by linarith only [h1]), hW] at c1 c3
    rw [top_mod hb] at c1 c3
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (Cert.Pts.x0 + n) with h | h | h
    · exact absurd (c1 h) (lt_irrefl _)
    · exact h
    · exact absurd (c3 h) (lt_irrefl _)
  · have a0 : 1 / 2 ^ 50 ≤ |val (x - dW Data.T x 12)| := by
      rw [hz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), ← Int.cast_abs]
      have : (4 : ℝ) ≤ ((|m - 6582605983432255| : ℤ) : ℝ) := by exact_mod_cast not_lt.1 hs
      rw [le_div_iff₀ (by positivity)]; norm_num; push_cast at this; exact this
    have a1 : |val (x - dW Data.T x 12)| ≤ 1 / 16 := by
      rw [vz, abs_le]; constructor <;> linarith only [hc, u1', l1, u2', l2]
    obtain ⟨i, hi, i1, i2⟩ := binade a0 a1
    have hp : polyOK (rowWs Data.T 7) Cert.Rows0.C7 = true := by
      have := Cert.Rows0.ok7
      simp only [rowOK, Bool.and_eq_true] at this; exact this.1.1.1.1.1
    obtain ⟨k1, k2, k3⟩ := zeroOK_spec b hp Cert.Rows0.slope7 (Cert.Rows0.zok i hi) fz
      ⟨m - 6582605983432255, by rw [hz]; field_simp⟩ i2 i1 z1 z2
    rw [← hxz] at k3
    have eK : dK b Data.T x (x - dW Data.T x 12) =
        rowKerF b (rowWs Data.T 7) (x - dW Data.T x 12) (x - dW Data.T x 12) := by unfold dK; rw [er]; rfl
    rw [eK]
    exact sum_ulp k1 k2 k3 (psi_le16 h1 h2)

end Mathri.Special.Digamma.F64
