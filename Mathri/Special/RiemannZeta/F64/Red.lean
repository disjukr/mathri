/-
The reduction of the binary64 `riemann_zeta` on its main range (`red`): the even integer nearest `x`, and the
row that the program reads for it (`negRow_at`, `posRow_at`).
-/
module

public import Mathri.Special.RiemannZeta.F64.Fn
public import Mathri.Special.RiemannZeta.F64.Data
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wM_val : Fin64 (d64 wM) ∧ val (d64 wM) = 13510798882111488 := by
  have := of_decodes (w := wM) (q := 13510798882111488) (by decide +kernel)
  push_cast at this; exact this

/-- `X - 2m` is on the grid, and is 0 or at least `2^-52`. -/
theorem rest_grid {X : ℝ} (g : OnGrid X) {m : ℤ} (hm : m ≠ 0) (h : |X - 2 * m| ≤ 1) :
    OnGrid (X - 2 * m) ∧ (X - 2 * m = 0 ∨ 1 / 2 ^ 52 ≤ |X - 2 * m|) := by
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  have hX : (2 : ℝ) ^ (0 : ℤ) ≤ |X| := by
    have := abs_sub_abs_le_abs_sub (2 * (m : ℝ)) X
    rw [abs_mul, abs_two, abs_sub_comm] at this
    rw [zpow_zero]; linarith only [this, h, hm1]
  obtain ⟨n, hn⟩ := exists_int_of_le g 0 hX
  have z52 : (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 := by norm_num
  have e : X - 2 * m = ((n - 2 * m * 2 ^ 52 : ℤ) : ℝ) * 2 ^ ((0 : ℤ) - 52) := by
    rw [hn, z52]; push_cast; ring
  generalize n - 2 * m * 2 ^ 52 = q at e
  rw [e, z52, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 52)] at h
  have hq : |(q : ℝ)| ≤ 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    linarith only [this]
  rw [← Int.cast_abs] at hq
  have hq : |q| ≤ 2 ^ 52 := by exact_mod_cast hq
  refine ⟨by rw [e]; exact onGrid_of_int q _ (by omega) (by norm_num), ?_⟩
  rcases eq_or_ne q 0 with h0 | h0
  · left; rw [e, h0, Int.cast_zero, zero_mul]
  · right
    have : (1 : ℝ) ≤ |(q : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    rw [e, z52, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 52)]
    linarith only [this]

/-- **The reduction.** -/
theorem red {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|) (h1 : -269 < val x) (h2 : val x < 55) :
    ∃ m : ℤ, -134 ≤ m ∧ m ≤ 27 ∧ ((kF x).toNat : ℤ) = m % 2 ^ 32 ∧ |val x - 2 * m| ≤ 1 ∧
      Fin64 (hF x) ∧ val (hF x) = val x - 2 * m ∧ (val (hF x) = 0 ∨ 1 / 2 ^ 60 ≤ |val (hF x)|) := by
  obtain ⟨fM, vM⟩ := wM_val
  set X := val x with hX
  have big : (13510798882111488 : ℝ) + 300 ≤ 2 ^ 64 := by norm_num
  obtain ⟨ft, vt⟩ := add_ok fx fM (by
    rw [vM, ← hX, abs_le]; constructor <;> linarith only [h1, h2, big])
  rw [vM, ← hX] at vt
  have hv0 : 0 < X + 13510798882111488 := by linarith only [h1]
  obtain ⟨hd, n, hn⟩ := round_near (X + 13510798882111488) 53 (by norm_num)
    (by rw [abs_of_pos hv0]; norm_num; linarith only [h1]) (by rw [abs_of_pos hv0]; norm_num; linarith only [h2])
  rw [← vt] at hd hn
  rw [show (2 : ℝ) ^ ((53 : ℤ) - 53) = 1 by norm_num] at hd
  rw [show (2 : ℝ) ^ ((53 : ℤ) - 52) = 2 by norm_num] at hn
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n = m + 6755399441055744 := ⟨n - 6755399441055744, by ring⟩
  have vt2 : val (x + d64 wM) = 2 * m + 13510798882111488 := by rw [hn, hm]; push_cast; ring
  have hh : |X - 2 * m| ≤ 1 := by
    rw [abs_sub_comm, show 2 * (m : ℝ) - X = val (x + d64 wM) - (X + 13510798882111488) by rw [vt2]; ring]; exact hd
  have hh' := abs_le.1 hh
  have m1 : -134 ≤ m := by
    have : (-135 : ℝ) < m := by linarith only [h1, hh'.2]
    have : (-135 : ℤ) < m := by exact_mod_cast this
    omega
  have m2 : m ≤ 27 := by
    have : (m : ℝ) < 28 := by linarith only [h2, hh'.1]
    have : m < 28 := by exact_mod_cast this
    omega
  have m1R : (-134 : ℝ) ≤ m := by exact_mod_cast m1
  have m2R : (m : ℝ) ≤ 27 := by exact_mod_cast m2
  have hw := toNatBits_mod_normal _ ft n 1 (by rw [hn, zpow_one]) (by omega) (by omega) (by norm_num)
  have hk : ((kF x).toNat : ℤ) = m % 2 ^ 32 := by
    unfold kF
    rw [BitVec.toNat_setWidth, sp64_bits]
    generalize ExecFloat.Binary.toNatBits (x + d64 wM) = w at *
    omega
  have g2m : OnGrid (2 * (m : ℝ)) := by
    have := onGrid_of_int (2 * m) 0 (by rw [abs_lt]; omega) (by norm_num)
    rw [zpow_zero, mul_one] at this; push_cast at this; exact this
  obtain ⟨fc, vc⟩ := sub_ex ft fM (by rw [vt2, vM, add_sub_cancel_right]; exact g2m) (by
    rw [vt2, vM, add_sub_cancel_right, abs_le]; constructor <;> linarith only [m1R, m2R, big])
  rw [vt2, vM, add_sub_cancel_right] at vc
  have gr : OnGrid (X - 2 * m) ∧ (X - 2 * m = 0 ∨ 1 / 2 ^ 60 ≤ |X - 2 * m|) := by
    rcases eq_or_ne m 0 with h | h
    · rw [h, Int.cast_zero, mul_zero, sub_zero]; exact ⟨onGrid_val fx, .inr h0⟩
    · obtain ⟨a, b⟩ := rest_grid (onGrid_val fx) h hh
      exact ⟨a, b.imp_right fun b => le_trans (by norm_num) b⟩
  obtain ⟨fh, vh⟩ := sub_ex fx fc (by rw [vc, ← hX]; exact gr.1) (by
    rw [vc, ← hX]; exact hh.trans (by norm_num))
  rw [vc, ← hX] at vh
  exact ⟨m, m1, m2, hk, hh, fh, vh, by rw [show val (hF x) = X - 2 * m from vh]; exact gr.2⟩

/-! ## The rows of the table -/

private theorem flat_get : ∀ (Rs : List (List ℕ)) {n : ℕ}, (∀ r ∈ Rs, r.length = n) → ∀ i j, i < Rs.length → j < n →
    Rs.flatten[n * i + j]? = some ((Rs.getD i []).getD j 0)
  | [], n, _, i, j, hi, _ => absurd hi (Nat.not_lt_zero i)
  | r :: Rs, n, h, 0, j, _, hj => by
    have hr := h r List.mem_cons_self
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by omega),
      List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  | r :: Rs, n, h, i + 1, j, hi, hj => by
    have hr := h r List.mem_cons_self
    rw [List.flatten_cons, List.getElem?_append_right (by rw [hr, Nat.mul_succ]; omega), List.getD_cons_succ,
      ← flat_get Rs (fun q hq => h q (List.mem_cons_of_mem _ hq)) i j (by simpa using hi) hj]
    congr 1
    rw [hr, Nat.mul_succ]; omega

private theorem neg_len : ∀ r ∈ negRows, r.length = 26 := by decide +kernel
private theorem pos_len : ∀ r ∈ posRows, r.length = 17 := by decide +kernel
private theorem len_neg : negRows.length = 134 ∧ negRows.flatten.length = 3484 := by decide +kernel
private theorem len_pos : posRows.length = 28 ∧ posRows.flatten.length = 476 := by decide +kernel
private theorem small : ∀ w ∈ negRows.flatten ++ posRows.flatten, w < 2 ^ 64 := by decide +kernel
private theorem tab_len : tab.length = 4096 := by
  unfold tab
  rw [List.length_append, List.length_map, List.length_append, len_neg.2, len_pos.2, List.length_replicate]

private theorem tab_get {k w : ℕ} (h : (negRows.flatten ++ posRows.flatten)[k]? = some w) :
    (tab.getD k 0).toNat = w := by
  obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.1 h
  have hs := small w (hw ▸ List.getElem_mem hk)
  unfold tab
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_map]; exact hk), List.getElem?_map, h]
  simp only [Option.map_some, Option.getD_some]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]

private theorem row_eq {L : List ℕ} {n : ℕ} (hL : L.length = n) {r : BitVec 32} {q : ℕ} (hr : r.toNat = q)
    (hq : q + n ≤ 4096) (h : ∀ j < n, (negRows.flatten ++ posRows.flatten)[q + j]? = some (L.getD j 0)) :
    row tab r n = L := by
  refine List.ext_getElem (by simp [row, hL]) fun j h1 h2 => ?_
  have hj : j < n := by rw [← hL]; exact h2
  have := tab_get (h j hj)
  simp only [row, List.getElem_map, List.getElem_range]
  have e : L.getD j 0 = L[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  rw [e] at this
  rw [← this, rwAt, tab_len, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  congr 2
  omega

/-- **The row of `c = 2m < 0`.** -/
theorem negRow_at {m : ℤ} (h1 : -134 ≤ m) (h2 : m < 0) {k : BitVec 32} (hk : (k.toNat : ℤ) = m % 2 ^ 32) :
    ∃ i : ℕ, i < 134 ∧ (i : ℤ) = m + 134 ∧ row tab (k * 26#32 + 3484#32) 26 = negRow i := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = m + 134 := ⟨(m + 134).toNat, by omega⟩
  have hi' : i < 134 := by omega
  refine ⟨i, hi', hi, row_eq (q := 26 * i) ?_ ?_ (by omega) fun j hj => ?_⟩
  · have hi'' : i < negRows.length := by rw [len_neg.1]; exact hi'
    unfold negRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'', Option.getD_some]
    exact neg_len _ (List.getElem_mem hi'')
  · rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [List.getElem?_append_left (by rw [len_neg.2]; omega)]
    exact flat_get negRows neg_len i j (by rw [len_neg.1]; exact hi') hj

/-- **The row of `c = 2m ≥ 0`.** -/
theorem posRow_at {m : ℤ} (h1 : 0 ≤ m) (h2 : m ≤ 27) {k : BitVec 32} (hk : (k.toNat : ℤ) = m % 2 ^ 32) :
    ∃ i : ℕ, i < 28 ∧ (i : ℤ) = m ∧ row tab (k * 17#32 + 3484#32) 17 = posRow i := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = m := ⟨m.toNat, by omega⟩
  have hi' : i < 28 := by omega
  refine ⟨i, hi', hi, row_eq (q := 3484 + 17 * i) ?_ ?_ (by omega) fun j hj => ?_⟩
  · have hi'' : i < posRows.length := by rw [len_pos.1]; exact hi'
    unfold posRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'', Option.getD_some]
    exact pos_len _ (List.getElem_mem hi'')
  · rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [List.getElem?_append_right (by rw [len_neg.2]; omega), len_neg.2,
      show 3484 + 17 * i + j - 3484 = 17 * i + j by omega]
    exact flat_get posRows pos_len i j (by rw [len_pos.1]; exact hi') hj

end Mathri.Special.RiemannZeta.F64
