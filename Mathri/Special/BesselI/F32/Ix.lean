/-
The rows of the binary32 modified Bessel functions together: `RowsOK T base δ N F` says that the table `T` has a checked
row of `F` for each of the `N` intervals `[wordAbs((base + j)·2^49), wordAbs((base + j + 1)·2^49)]` of `x + δ`. The row is
found from the top bits of `x` (`rowK`, `δ = 0`) or of `1 + x` (`rowI`, `δ = 1`).
-/
module

public import Mathri.Special.BesselI.F32.Row
public import Mathri.Special.BesselI.F32.Rel
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselI.F32

set_option exponentiation.threshold 2000

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.F64.LogRow Mathri.Special.F64.TayRow FloatLib.Floats

/-- Each of the `N` rows is checked. -/
def RowsOK (T : List (BitVec 64)) (base δ N : ℕ) (F : ℝ → ℝ) : Prop :=
  T.length = 512 ∧ ∀ j < N, ∃ a t q E, ∃ C : RowC, cellOK T base δ j a t q E C = true ∧ Tay F ((a : ℝ) / 2 ^ t) C

theorem RowsOK.rowM (m : Mode) {T : List (BitVec 64)} {base δ N : ℕ} {F : ℝ → ℝ} (h : RowsOK T base δ N F) (hN : N ≤ 64) {j : ℕ}
    (hj : j < N) {r : BitVec 32} (hr : r.toNat = 8 * j) {x : Binary64} (fx : Fin64 x)
    (h0 : wordAbs ((base + j) * 2 ^ 49) ≤ val x + δ) (h1 : val x + δ ≤ wordAbs ((base + j + 1) * 2 ^ 49)) (fma : Bool) :
    Rl (rowVM m fma T r x) (F (val x)) (1 / 2 ^ 27) ∧ 1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  obtain ⟨a, t, q, E, C, hc, hF⟩ := h.2 j hj
  obtain ⟨f, e, b⟩ := cell_specM m h.1 (hj.trans_le hN) hc hF hr fx h0 h1 fma
  exact ⟨⟨f, e⟩, b⟩

private theorem w1 : wordAbs (8184 * 2 ^ 49) = 1 := by unfold wordAbs; norm_num
private theorem w32 : wordAbs (8224 * 2 ^ 49) = 32 := by unfold wordAbs; norm_num
private theorem w98 : wordAbs (8185 * 2 ^ 49) = 9 / 8 := by unfold wordAbs; norm_num
private theorem wh : wordAbs (8176 * 2 ^ 49) = 1 / 2 := by unfold wordAbs; norm_num

/-- The word of a positive number, by its value. -/
private theorem bits_lt {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) :
    ExecFloat.Binary.toNatBits y % 2 ^ 63 = ExecFloat.Binary.toNatBits y := by
  obtain ⟨-, s2, -, -⟩ := val_word_sign y fy
  refine Nat.mod_eq_of_lt ?_
  by_contra h; linarith only [s2 (by omega), hy]

private theorem bits_ge {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) {c : ℕ} (hc : 2 ^ 52 ≤ c) (h : wordAbs c ≤ val y) :
    c ≤ ExecFloat.Binary.toNatBits y := by
  by_contra hn
  have := (word_cmp fy hc).1 (by rw [bits_lt fy hy]; omega)
  rw [abs_of_pos hy] at this; linarith only [this, h]

private theorem bits_lt' {y : Binary64} (fy : Fin64 y) (hy : 0 < val y) {c : ℕ} (hc : 2 ^ 52 ≤ c) (h : val y < wordAbs c) :
    ExecFloat.Binary.toNatBits y < c := by
  by_contra hn
  obtain ⟨-, h1, h2⟩ := word_cmp fy hc
  rw [bits_lt fy hy, abs_of_pos hy] at h1 h2
  rcases (not_lt.1 hn).eq_or_lt with e | e
  · linarith only [h1 e.symm, h]
  · linarith only [h2 e, h]

/-- **The rows of `K`**, for `1/2 ≤ x < 32`. -/
theorem rowKM (m : Mode) {T : List (BitVec 64)} {F : ℝ → ℝ} (h : RowsOK T 8176 0 48 F) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ≤ val x) (h1 : val x < 32) (fma : Bool) :
    Rl (rowVM m fma T (rowIx 8176 x) x) (F (val x)) (1 / 2 ^ 27) ∧ 1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  have hp : 0 < val x := by linarith only [h0]
  obtain ⟨j, hj, hr, b0, b1⟩ := rowIx_spec (base := 8176) (N := 48) (by norm_num) (by norm_num) fx hp
    (bits_ge fx hp (by norm_num) (by rw [wh]; exact h0)) (bits_lt' fx hp (by norm_num) (by rw [show (8176 + 48) = 8224 from rfl, w32]; exact h1))
  exact h.rowM m (by norm_num) hj hr fx (by rw [Nat.cast_zero, add_zero]; exact b0) (by rw [Nat.cast_zero, add_zero]; exact b1) fma

/-- `1 + x` is exact for a binary32 `x` between `2^-28` and `2^23`. -/
private theorem one_add_grid {a : ℝ} (hg : F32.OnGrid a) (h0 : 1 / 2 ^ 28 ≤ a) (h1 : a < 32) : OnGrid (1 + a) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨E, e0, e1⟩ := exists_mem_Ico_zpow (x := a) (y := 2) hp (by norm_num)
  have E0 : -28 ≤ E := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : E + 1 ≤ -28)
    norm_num at this h0; linarith only [this, h0, e1]
  have E1 : E ≤ 4 := by
    by_contra hc
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (5 : ℤ) ≤ E)
    norm_num at this; linarith only [this, h1, e0]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hg E (by rwa [abs_of_pos hp])
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 23 - E)
  have hE : E - 23 = -(k : ℤ) := by omega
  have k51 : k ≤ 51 := by omega
  rw [hE, zpow_neg, zpow_natCast] at hn
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hE2 : (2 : ℝ) ^ (E + 1) = 2 ^ 24 * (2 ^ k)⁻¹ := by
    rw [show E + 1 = 24 + -(k : ℤ) by omega, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]; norm_num
  have n0 : 0 < (n : ℝ) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (inv_pos.2 hk0).le
    linarith only [this, hn, hp]
  have n1 : (n : ℝ) < 2 ^ 24 := by
    rw [hn, hE2] at e1; exact lt_of_mul_lt_mul_right e1 (inv_pos.2 hk0).le
  have h2k : (2 : ℝ) ^ k ≤ 2 ^ 51 := pow_le_pow_right₀ (by norm_num) k51
  refine ⟨2 ^ k + n, -(k : ℤ), ?_, ?_, by omega⟩
  · rw [zpow_neg, zpow_natCast]; push_cast; rw [add_mul, mul_inv_cancel₀ hk0.ne', ← hn]
  · have : ((|2 ^ k + n| : ℤ) : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
      push_cast
      rw [abs_of_pos (by positivity)]
      norm_num at n1 h2k ⊢; linarith only [n1, h2k]
    exact_mod_cast this

/-- **The rows of `I`**, for a binary32 `0 ≤ x < 31`, by the top bits of `1 + x`. -/
theorem rowIM (m : Mode) {T : List (BitVec 64)} {F : ℝ → ℝ} (h : RowsOK T 8184 1 40 F) {o x : Binary64} (fo : Fin64 o) (vo : val o = 1)
    (fx : Fin64 x) (hg : F32.OnGrid (val x)) (h0 : 0 ≤ val x) (h1 : val x < 31) (fma : Bool) :
    Rl (rowVM m fma T (rowIx 8184 (add64M m o x)) x) (F (val x)) (1 / 2 ^ 27) ∧ 1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  obtain ⟨fy, vy⟩ := addM_spec m fo fx (by
    rw [vo, abs_of_nonneg (by linarith only [h0])]
    refine le_trans (by linarith only [h1] : 1 + val x ≤ 2 ^ (5 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [vo] at vy
  have y1 : 1 ≤ val (add64M m o x) := by rw [vy]; exact (roundAtM_between m (z := 1 + val x) onGrid_one (onGrid_int 32 (by norm_num))
    (by linarith only [h0]) (by push_cast; linarith only [h1])).1
  have hp : 0 < val (add64M m o x) := by linarith only [y1]
  have key : val (add64M m o x) < 32 ∧ ∀ j < 40, wordAbs ((8184 + j) * 2 ^ 49) ≤ val (add64M m o x) →
      val (add64M m o x) ≤ wordAbs ((8184 + j + 1) * 2 ^ 49) → (rowIx 8184 (add64M m o x)).toNat = 8 * j →
      wordAbs ((8184 + j) * 2 ^ 49) ≤ val x + (1 : ℕ) ∧ val x + (1 : ℕ) ≤ wordAbs ((8184 + j + 1) * 2 ^ 49) := by
    by_cases hx : 1 / 2 ^ 28 ≤ val x
    · rw [roundAtM_of_onGrid m (one_add_grid hg hx (by linarith only [h1]))] at vy
      rw [vy, Nat.cast_one, add_comm (val x) 1]
      exact ⟨by linarith only [h1], fun j _ a b _ => ⟨a, b⟩⟩
    · have hx' := (not_le.1 hx).le
      have y2 : val (add64M m o x) ≤ 1 + 1 / 2 ^ 27 := by
        rw [vy]
        have := roundAtM_err m (1 + val x)
        have hu : u = 1 / 2 ^ 53 := u_val
        have he : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
        rw [hu, abs_of_nonneg (by linarith only [h0] : 0 ≤ 1 + val x)] at this
        have := (abs_le.1 this).2
        norm_num at this hx' he ⊢; linarith only [this, hx', he]
      refine ⟨by norm_num at y2 ⊢; linarith only [y2], fun j hj a _ hr => ?_⟩
      have hj0 : j = 0 := by
        by_contra hc
        have : wordAbs (8185 * 2 ^ 49) ≤ wordAbs ((8184 + j) * 2 ^ 49) := by
          rcases (show 8185 ≤ 8184 + j by omega).eq_or_lt with e | e
          · rw [← e]
          · exact (wordAbs_lt (by norm_num) (Nat.mul_lt_mul_of_pos_right e (by norm_num))).le
        rw [w98] at this
        have := this.trans a
        norm_num at y2; linarith only [this, y2]
      subst hj0
      rw [show (8184 + 0) = 8184 from rfl, show (8184 + 1) = 8185 from rfl, w1, w98, Nat.cast_one]
      norm_num at hx' ⊢
      exact ⟨h0, by linarith only [hx']⟩
  obtain ⟨j, hj, hr, b0, b1⟩ := rowIx_spec (base := 8184) (N := 40) (by norm_num) (by norm_num) fy hp
    (bits_ge fy hp (by norm_num) (by rw [w1]; exact y1))
    (bits_lt' fy hp (by norm_num) (by rw [show (8184 + 40) = 8224 from rfl, w32]; exact key.1))
  obtain ⟨c0, c1⟩ := key.2 j hj b0 b1 hr
  exact h.rowM m (by norm_num) hj hr fx c0 c1 fma

/-! ## In round-to-nearest -/

theorem RowsOK.row {T : List (BitVec 64)} {base δ N : ℕ} {F : ℝ → ℝ} (h : RowsOK T base δ N F) (hN : N ≤ 64) {j : ℕ}
    (hj : j < N) {r : BitVec 32} (hr : r.toNat = 8 * j) {x : Binary64} (fx : Fin64 x)
    (h0 : wordAbs ((base + j) * 2 ^ 49) ≤ val x + δ) (h1 : val x + δ ≤ wordAbs ((base + j + 1) * 2 ^ 49)) (fma : Bool) :
    Rl (rowV fma T r x) (F (val x)) (1 / 2 ^ 27) ∧ 1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  rw [← rowVM_nearest]
  exact h.rowM .nearest hN hj hr fx h0 h1 fma

theorem rowK {T : List (BitVec 64)} {F : ℝ → ℝ} (h : RowsOK T 8176 0 48 F) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ≤ val x) (h1 : val x < 32) (fma : Bool) :
    Rl (rowV fma T (rowIx 8176 x) x) (F (val x)) (1 / 2 ^ 27) ∧ 1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  rw [← rowVM_nearest]
  exact rowKM .nearest h fx h0 h1 fma

/-- **The rows of `I`** in round-to-nearest. -/
theorem rowI {T : List (BitVec 64)} {F : ℝ → ℝ} (h : RowsOK T 8184 1 40 F) {o x : Binary64} (fo : Fin64 o) (vo : val o = 1)
    (fx : Fin64 x) (hg : F32.OnGrid (val x)) (h0 : 0 ≤ val x) (h1 : val x < 31) (fma : Bool) :
    Rl (rowV fma T (rowIx 8184 (o + x)) x) (F (val x)) (1 / 2 ^ 27) ∧ 1 / 2 ^ 31 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  rw [← rowVM_nearest]
  exact rowIM .nearest h fo vo fx hg h0 h1 fma

end Mathri.Special.BesselI.F32
