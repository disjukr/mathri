/-
The last rounding of the programs of `Mathri.Special` proved in every rounding mode: a binary64 within
`2^-25` relatively of `F`, rounded to binary32 on its words (`Mathri.F32.rndWF`, to nearest in every
mode), is within an ulp of `F`.
-/
module

public import Mathri.F32.RndW
public import Mathri.F32.EFT
public import Mathri.IR
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem rndW_faithful_max {y : Binary64} {F : ℝ} (hy : F64.Fin64 y)
    (hr : |F64.val y| ≤ 16777215 * 2 ^ (104 : ℤ)) (h : |F64.val y - F| ≤ 1 / 2 ^ 25 * |F|) :
    F32.Fin32 (F32.rndWF y) ∧ |F32.val (F32.rndWF y) - F| ≤ F32.ulp F := by
  obtain ⟨f, hw⟩ := F32.rndWF_spec hy (by rw [F32.posMax_eq]; exact hr)
  refine ⟨f, F32.faithful_of_le hw (le_trans ?_ (F32.half_ulp_rel F))⟩
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  exact h

theorem rndW_faithful {y : Binary64} {F : ℝ} (hy : F64.Fin64 y) (hF : |F| ≤ 2 ^ 126)
    (h : |F64.val y - F| ≤ 1 / 2 ^ 25 * |F|) :
    F32.Fin32 (F32.rndWF y) ∧ |F32.val (F32.rndWF y) - F| ≤ F32.ulp F := by
  have h1 := abs_sub_abs_le_abs_sub (F64.val y) F
  have h2 : 1 / 2 ^ 25 * |F| ≤ 1 * |F| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have h3 : (2 : ℝ) ^ 127 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  have e : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by norm_num
  exact rndW_faithful_max hy (by linarith only [h1, h2, h3, e, h, hF]) h

/-- `x/2` in binary32 in the mode `m`. -/
def halfM (m : Mathri.IR.Mode) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits 0x3f000000) m

/-- `x/2` is exact from `2^-11` on. -/
theorem half_exact (m : Mathri.IR.Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2048 ≤ |F32.val x|) :
    F32.Fin32 (halfM m x) ∧ F32.val (halfM m x) = F32.val x / 2 := by
  obtain ⟨fh, vh⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  obtain ⟨n, e, hv, hn, he⟩ := F32.onGrid_val hx
  have hb := F32.abs_val_lt x hx
  have he' : -148 ≤ e := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(n : ℝ)| ≤ 2 ^ 24 := by exact_mod_cast hn.le
    have h3 : |F32.val x| ≤ 2 ^ 24 * 2 ^ (-149 : ℤ) := by
      rw [hv, abs_mul, abs_of_pos (F32.two_zpow_pos e)]
      exact mul_le_mul h2 h1 (F32.two_zpow_pos e).le (by positivity)
    have h4 := hlo.trans h3
    norm_num at h4
  have eg : F32.val x * (1 / 2) = (n : ℝ) * 2 ^ (e - 1) := by
    rw [hv, zpow_sub_one₀ (by norm_num)]; ring
  have hg : F32.OnGrid (F32.val x * (1 / 2)) := by
    rw [eg]; exact F32.onGrid_of_int n (e - 1) hn (by omega)
  have hr : |F32.val x * F32.val (ExecFloat.Binary.ofNatBits 0x3f000000)| ≤
      (Model.posMaxFinite F32.fmt).toReal := by
    rw [vh, F32.posMax_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h0 := abs_nonneg (F32.val x)
    have h1 : (2 : ℝ) ^ 128 * (1 / 2) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    have h2 : |F32.val x| ≤ 2 ^ 128 := by exact_mod_cast hb.le
    linarith only [h0, h1, h2]
  have key : F32.Fin32 (halfM m x) ∧
      F32.val (halfM m x) = Model.roundAt F32.fmt
        (F32.val x * F32.val (ExecFloat.Binary.ofNatBits 0x3f000000)) m := by
    unfold halfM F32.Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_mul]
    exact Model.mul_finite_roundAt F32.fmt_ieee hx fh hr
  refine ⟨key.1, ?_⟩
  rw [key.2, vh, Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m]
  ring

end Mathri.Special.F32
