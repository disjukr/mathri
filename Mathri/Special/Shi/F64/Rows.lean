/-
`F` on `[1/4, 22)`, `F` one of `Shi` and `Chi`, by the rows of its table (`hyp_dir`), from their checks (`HiRows`), and by the two tables
that hold them (`hyp_lo`, `hyp_mid`).
-/
module

public import Mathri.Special.Shi.F64.Main
public import Mathri.Special.Shi.F64.Words
import Mathri.Special.F64.ShiftIdxN
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Shi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The row `j` gives `F` to an ulp between the ends of its interval. -/
def RowGood (b : Bool) (T : List (BitVec 64)) (F : ℝ → ℝ) (j : ℕ) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 4 ≤ val x → (dq ((0x3fd0 + j) * 2 ^ 48) : ℝ) ≤ val x → val x ≤ dq ((0x3fd0 + j + 1) * 2 ^ 48) →
    Fin64 (dirF b T (rowS j) x) ∧ |val (dirF b T (rowS j) x) - F (val x)| ≤ ulp (F (val x))

theorem rowGood_of (b : Bool) {T : List (BitVec 64)} {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {j : ℕ}
    (h : ∃ C, cellOK D (rowW T (rowS j) (rowS j)) (rwAt T (rowS j) 12) ((0x3fd0 + j) * 2 ^ 48) ((0x3fd0 + j + 1) * 2 ^ 48) C = true) :
    RowGood b T F j := by
  intro x fx hx l r
  obtain ⟨C, hC⟩ := h
  exact cell_ulp b hF hC fx (le_trans (by norm_num) hx) l r

private theorem fins : ∀ j < 81, isFinW ((0x3fd0 + j) * 2 ^ 48) = true := by decide +kernel

/-- The rows, in one table. -/
private theorem hyp_dir (b : Bool) {T : List (BitVec 64)} {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) (H : HiRows T D)
    (L : ∀ j < 80, RowGood b T F j) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4036000000000000) :
    Fin64 (hypDir b T (bw x) x) ∧ |val (hypDir b T (bw x) x) - F (val x)| ≤ ulp (F (val x)) := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have x0 := (val_word_sign x fx).1 hs
  have gQ := word_ge fx (c := 0x3fd0000000000000) (by norm_num)
  have g8 := word_ge fx (c := 0x4020000000000000) (by norm_num)
  have c22 := (word_cmp fx (c := 0x4036000000000000) (by norm_num)).1
  rw [waQ, abs_of_nonneg x0, hm] at gQ
  rw [wa8, abs_of_nonneg x0, hm] at g8
  rw [wa22, abs_of_nonneg x0, hm] at c22
  have hx := gQ (not_lt.2 h0)
  unfold hypDir hypIdx
  rw [bwn, show w8.toNat = 0x4020000000000000 from rfl]
  by_cases h8 : ExecFloat.Binary.toNatBits x < 0x4020000000000000
  · rw [ite_eq_left h8]
    obtain ⟨j, hj, hn⟩ : ∃ j < 80, ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3fd0 + j :=
      ⟨ExecFloat.Binary.toNatBits x / 2 ^ 48 - 0x3fd0, by omega, by omega⟩
    rw [idx_lo (j := j) (by rw [bwn]; exact hn)]
    obtain ⟨l, r⟩ := top_bounds fx (by linarith only [hx]) hn (by omega) (fins j (by omega)) (fins (j + 1) (by omega))
    exact L j hj fx hx l r
  · rw [ite_eq_right h8]
    exact hi_dir b hF H fx (g8 h8) (c22 h1).le

/-- The center `k/4` for `a ≥ 8`. -/
private theorem quarter {x : Binary64} (fx : Fin64 x) (h0 : 8 ≤ val x) (h1 : val x ≤ 22) :
    ∃ k, (∀ j : ℕ, rowIdx wM2 (BitVec.ofNat 32 j) x = rowS (j + k)) ∧ |val x - k / 2 ^ 2| ≤ 1 / 2 ^ 3 ∧ k < 89 := by
  obtain ⟨k, hk, hi, hd⟩ := idx_specN (n := 2) (w := wM2) (N := 88) (by norm_num) (by norm_num) (by decide +kernel) (by decide)
    (by decide) fx (by linarith only [h0]) (by norm_num; exact h1)
  exact ⟨k, hi, hd, hk⟩

private theorem wa19 : wordAbs 0x4033e00000000000 = 159 / 8 := by unfold wordAbs; norm_num
private theorem wa19' : wordAbs 0x4033e00000000001 = 159 / 8 + 1 / 2 ^ 48 := by unfold wordAbs; norm_num

/-- **`F` below 19.875.** -/
theorem hyp_lo (b : Bool) {T lo hi : List (BitVec 64)} (HT : Split T lo hi) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) (H : HiRows T D)
    (L : ∀ j < 80, RowGood b T F j) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4033e00000000000) :
    Fin64 (hypDir b lo (bw x) x) ∧ |val (hypDir b lo (bw x) x) - F (val x)| ≤ ulp (F (val x)) := by
  suffices e : hypDir b lo (bw x) x = hypDir b T (bw x) x by rw [e]; exact hyp_dir b hF H L fx h0 (by omega)
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have x0 := (val_word_sign x fx).1 hs
  have g8 := word_ge fx (c := 0x4020000000000000) (by norm_num)
  have c19 := (word_cmp fx (c := 0x4033e00000000000) (by norm_num)).1
  rw [wa8, abs_of_nonneg x0, hm] at g8
  rw [wa19, abs_of_nonneg x0, hm] at c19
  unfold hypDir hypIdx
  rw [bwn, show w8.toNat = 0x4020000000000000 from rfl]
  by_cases h8 : ExecFloat.Binary.toNatBits x < 0x4020000000000000
  · rw [ite_eq_left h8, idx_lo (j := ExecFloat.Binary.toNatBits x / 2 ^ 48 - 0x3fd0) (by rw [bwn]; omega)]
    exact dirF_same (HT.1 _ (by omega)) b x
  · rw [ite_eq_right h8]
    have h2 := c19 h1
    obtain ⟨k, hi, hd, -⟩ := quarter fx (g8 h8) (by linarith only [h2])
    have hk : 48 + k < 128 := by
      by_contra hc
      have : (80 : ℝ) ≤ k := by exact_mod_cast (by omega : 80 ≤ k)
      have := (abs_le.1 hd).1
      norm_num at this; linarith
    rw [show (48#32 : BitVec 32) = BitVec.ofNat 32 48 from rfl, hi 48]
    exact dirF_same (HT.1 _ hk) b x

/-- **`F` from there to 22.** -/
theorem hyp_mid (b : Bool) {T lo hi : List (BitVec 64)} (HT : Split T lo hi) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) (H : HiRows T D)
    (L : ∀ j < 80, RowGood b T F j) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x4033e00000000000 ≤ ExecFloat.Binary.toNatBits x) (h1 : ExecFloat.Binary.toNatBits x < 0x4036000000000000) :
    Fin64 (hypMid b hi x) ∧ |val (hypMid b hi x) - F (val x)| ≤ ulp (F (val x)) := by
  suffices e : hypMid b hi x = hypDir b T (bw x) x by rw [e]; exact hyp_dir b hF H L fx (by omega) h1
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have x0 := (val_word_sign x fx).1 hs
  have g19 := word_ge fx (c := 0x4033e00000000001) (by norm_num)
  have g8 := word_ge fx (c := 0x4020000000000000) (by norm_num)
  have c22 := (word_cmp fx (c := 0x4036000000000000) (by norm_num)).1
  rw [wa19', abs_of_nonneg x0, hm] at g19
  rw [wa8, abs_of_nonneg x0, hm] at g8
  rw [wa22, abs_of_nonneg x0, hm] at c22
  unfold hypDir hypIdx hypMid
  rw [bwn, show w8.toNat = 0x4020000000000000 from rfl, ite_eq_right (by omega)]
  by_cases he : ExecFloat.Binary.toNatBits x = 0x4033e00000000000
  · -- a tie, which goes to the even center
    have hx := ExecFloat.Binary.ofNatBits_toNatBits x
    rw [he] at hx
    have e1 : rowIdx wM2 4294967216#32 x = rowS 0 := by rw [← hx]; decide +kernel
    have e2 : rowIdx wM2 48#32 x = rowS (128 + 0) := by rw [← hx]; decide +kernel
    rw [e1, e2]
    exact dirF_same (HT.2 0 (by norm_num)) b x
  · have h2 := g19 (by omega)
    obtain ⟨k, hi', hd, hk⟩ := quarter fx (g8 (by omega)) (c22 h1).le
    have hk8 : 80 ≤ k := by
      by_contra hc
      have : (k : ℝ) ≤ 79 := by exact_mod_cast (by omega : k ≤ 79)
      have := (abs_le.1 hd).2
      norm_num at this h2; linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk8
    rw [show (48#32 : BitVec 32) = BitVec.ofNat 32 48 from rfl, show (4294967216#32 : BitVec 32) = BitVec.ofNat 32 4294967216 from rfl,
      hi' 48, hi' 4294967216, show rowS (4294967216 + (80 + m)) = rowS m by
        unfold rowS; congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega,
      show 48 + (80 + m) = 128 + m by omega]
    exact dirF_same (HT.2 m (by omega)) b x

end Mathri.Special.Shi.F64
