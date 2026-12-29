/-
The last operations of the rows of `Y_n`: `atL_ok`, `yV_ok`.
-/
module

public import Mathri.Special.BesselN.F32.Rows
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Special.BesselN.F32.RowsLog

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem atL_word : Fin64 (ExecFloat.Binary.ofNatBits 0x3370000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3370000000000000 : Binary64) = 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3370000000000000) (q := 1 / 2 ^ 200) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; rfl⟩

theorem atL_ok {q : Binary64} (fq : Fin64 q) : Fin64 (atL q) ∧ val (atL q) = max (val q) (1 / 2 ^ 200) := by
  obtain ⟨fc, vc⟩ := atL_word
  unfold atL
  split_ifs with h
  · rw [lt_iff fq fc, vc] at h; exact ⟨fc, by rw [vc, max_eq_right h.le]⟩
  · rw [lt_iff fq fc, vc, not_lt] at h; exact ⟨fq, by rw [max_eq_left h]⟩

/-- The operations of `yV`. -/
theorem yV_ok (fma : Bool) {x q g h : Binary64} (fq : Fin64 q) (fg : Fin64 g) (fh : Fin64 h) (q0 : 1 / 2 ^ 200 ≤ val q)
    (q1 : val q ≤ 2 ^ 67) (g1 : |val g| ≤ 2 ^ 101) (h1 : |val h| ≤ 2 ^ 101)
    (fL : Fin64 (lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883))
    (L1 : |val (lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883)| ≤ 2 ^ 8) :
    ∃ w D : ℝ, Fin64 (yV fma x q g h) ∧ |w - val q * val g| ≤ |val q * val g| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |D - val h / val q| ≤ |val h / val q| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (yV fma x q g h) - (val (lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883) * w + D)| ≤
        1 / 2 ^ 51 * (|val (lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883) * w| + |D|) + 1 / 2 ^ 198 := by
  have qp : 0 < val q := lt_of_lt_of_le (by positivity) q0
  have b1 : |val q * val g| ≤ 2 ^ 168 := by
    rw [abs_mul, abs_of_pos qp]; exact (mul_le_mul q1 g1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have b2 : |val h / val q| ≤ 2 ^ 301 := by
    rw [abs_div, abs_of_pos qp, div_le_iff₀ qp]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left q0 (by positivity : (0 : ℝ) ≤ 2 ^ 301)
    refine le_trans (le_of_eq ?_) this
    norm_num
  have fw := mul_fin fq fg (le_1023 b1 (by norm_num))
  have fD := div_fin fh fq qp.ne' (le_1023 b2 (by norm_num))
  have rw' := rn_err (val q * val g)
  rw [← mul_val fw] at rw'
  have rD := rn_err (val h / val q)
  rw [← div_val fq fD] at rD
  have c1 : |val (q * g)| ≤ 2 ^ 170 := by
    have := abs_le_of_sub rw'; norm_num [-abs_mul] at this b1 ⊢; linarith only [this, b1]
  have c2 : |val (h / q)| ≤ 2 ^ 302 := by
    have := abs_le_of_sub rD; norm_num at this b2 ⊢; linarith only [this, b2]
  have c3 : |val (lg fma x * ExecFloat.Binary.ofNatBits 0x3fe45f306dc9c883) * val (q * g)| ≤ 2 ^ 178 := by
    rw [abs_mul]; exact (mul_le_mul L1 c1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have m := ma_ok fma fL fw fD le_rfl ((add_le_add c3 c2).trans (by norm_num))
  exact ⟨val (q * g), val (h / q), m.1, rw', rD, m.2⟩

end Mathri.Special.BesselN.F32
