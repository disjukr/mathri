/-
Where the rows of `J_n` and `Y_n` apply (`InRow`), the square of `x`, and the words of the table as the check has them.
-/
module

public import Mathri.Special.BesselN.F32.Rows
public import Mathri.Special.BesselN.F32.RowsData
public import Mathri.Special.BesselN.F32.RowsCell
import Mathri.Special.BesselN.F32.RowsLog
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open RowsData Mathri.Poly Mathri.Special.BesselJ Mathri.Special.BesselK

set_option exponentiation.threshold 2000

/-! ## The square -/

theorem sq_grid {v : ℝ} (h : F32.OnGrid v) : F64.OnGrid (v * v) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  refine ⟨m * m, e + e, ?_, ?_, by omega⟩
  · rw [zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul]
    have := mul_lt_mul'' hm hm (abs_nonneg _) (abs_nonneg _)
    exact this.trans_le (by norm_num)

theorem sq_ok {x : Binary64} (fx : Fin64 x) (gx : F32.OnGrid (val x)) (x0 : 0 ≤ val x) (x1 : val x ≤ 20) :
    Fin64 (x * x) ∧ val (x * x) = val x ^ 2 := by
  have f : Fin64 (x * x) := mul_fin fx fx (le_1023 (k := 10) (by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul x1 x1 x0 (by norm_num)).trans (by norm_num)) (by norm_num))
  exact ⟨f, by rw [mul_val f, roundAt_of_onGrid (sq_grid gx), sq]⟩

/-! ## The margin -/

/-- Where the rows apply. -/
def InRow (n : ℕ) (x : ℝ) : Prop :=
  x ^ 2 - (n : ℝ) ^ 2 < 64 ∨ (x ^ 2 - (n : ℝ) ^ 2) ^ 3 ≤ 100 * (n : ℝ) ^ 4 * (1 + 1 / 2 ^ 40)

theorem in_row {n Y : ℕ} {x : ℝ} (h : InRow n x) (h1 : n ^ 2 + 64 ≤ Y)
    (h2 : 100 * n ^ 4 * (2 ^ 40 + 1) ≤ (Y - n ^ 2) ^ 3 * 2 ^ 40) : x ^ 2 ≤ Y := by
  have h1' : (n : ℝ) ^ 2 + 64 ≤ Y := by exact_mod_cast h1
  rcases h with h | h
  · linarith only [h, h1']
  · have h3 : ((Y - n ^ 2 : ℕ) : ℝ) = Y - (n : ℝ) ^ 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2' : 100 * (n : ℝ) ^ 4 * (2 ^ 40 + 1) ≤ ((Y : ℝ) - (n : ℝ) ^ 2) ^ 3 * 2 ^ 40 := by rw [← h3]; exact_mod_cast h2
    have k : (x ^ 2 - (n : ℝ) ^ 2) ^ 3 ≤ ((Y : ℝ) - (n : ℝ) ^ 2) ^ 3 := by
      refine h.trans (le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 40))
      refine le_trans (le_of_eq ?_) h2'
      ring
    have := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by linarith only [h1'] : 0 ≤ (Y : ℝ) - (n : ℝ) ^ 2) k
    linarith only [this]

/-! ## The computed polynomials -/

theorem T_len : T.length = 512 := by decide +kernel

theorem toFls_G {i : BitVec 32} {j : ℕ} (hi : i.toNat = j) (hj : j < 14) :
    ((List.range 15).map fun k => rwF T (36#32 * i) k) = fls (gwT T j) := by
  unfold fls gwT; rw [List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [Function.comp, rwF, T_len, BitVec.toNat_add, BitVec.toNat_mul, hi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show ((36 % 2 ^ 32 * j) % 2 ^ 32 + k % 2 ^ 32) % 2 ^ 32 % 512 = 36 * j + k by omega]

theorem toFls_H {i : BitVec 32} {j : ℕ} (hi : i.toNat = j) (hj : j < 14) :
    ((List.range 21).map fun k => rwF T (36#32 * i) (k + 15)) = fls (hwT T j) := by
  unfold fls hwT; rw [List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [Function.comp, rwF, T_len, BitVec.toNat_add, BitVec.toNat_mul, hi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show ((36 % 2 ^ 32 * j) % 2 ^ 32 + (k + 15) % 2 ^ 32) % 2 ^ 32 % 512 = 36 * j + (k + 15) by omega]

end Mathri.Special.BesselN.F32
