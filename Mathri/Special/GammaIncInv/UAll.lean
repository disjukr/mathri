/-
The uniform path with every check done: each row of `UData.lean` is `URow.Ok`, and every `1/a ≤ 1` lies in a row (`up_all`, `un_all`).
-/
module

public import Mathri.Special.GammaIncInv.UMain
public import Mathri.Special.GammaIncInv.UData
import Mathri.Special.GammaIncInv.UCertRow
import Mathri.Special.GammaIncInv.UCertUp0a
import Mathri.Special.GammaIncInv.UCertUp0b
import Mathri.Special.GammaIncInv.UCertUp1a
import Mathri.Special.GammaIncInv.UCertUp1b
import Mathri.Special.GammaIncInv.UCertUp2a
import Mathri.Special.GammaIncInv.UCertUp2b
import Mathri.Special.GammaIncInv.UCertUp3a
import Mathri.Special.GammaIncInv.UCertUp3b
import Mathri.Special.GammaIncInv.UCertUp4a
import Mathri.Special.GammaIncInv.UCertUp4b
import Mathri.Special.GammaIncInv.UCertUp4c
import Mathri.Special.GammaIncInv.UCertUn0a
import Mathri.Special.GammaIncInv.UCertUn0b
import Mathri.Special.GammaIncInv.UCertUn0c
import Mathri.Special.GammaIncInv.UCertUn0d
import Mathri.Special.GammaIncInv.UCertUn0e
import Mathri.Special.GammaIncInv.UCertUn0f
import Mathri.Special.GammaIncInv.UCertUn0g
import Mathri.Special.GammaIncInv.UCertUn0h
import Mathri.Special.GammaIncInv.UCertUn0i
import Mathri.Special.GammaIncInv.UCertUn0j
import Mathri.Special.GammaIncInv.UCertUn0k
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set UData

theorem up0_Ok : up0.Ok := by
  refine ⟨up0_ok, ?_⟩
  have h : ∀ S ∈ up0.P :: up0.Ps, S.ok up0.un up0.I up0.C 39 = true := by
    rw [show up0.P :: up0.Ps = [up0_0, up0_1, up0_2, up0_3, up0_4] from rfl]
    simp only [List.forall_mem_cons]
    exact ⟨up0_0_ok, up0_1_ok, up0_2_ok, up0_3_ok, up0_4_ok, by simp⟩
  exact h

theorem up1_Ok : up1.Ok := by
  refine ⟨up1_ok, ?_⟩
  have h : ∀ S ∈ up1.P :: up1.Ps, S.ok up1.un up1.I up1.C 39 = true := by
    rw [show up1.P :: up1.Ps = [up1_0, up1_1, up1_2, up1_3, up1_4] from rfl]
    simp only [List.forall_mem_cons]
    exact ⟨up1_0_ok, up1_1_ok, up1_2_ok, up1_3_ok, up1_4_ok, by simp⟩
  exact h

theorem up2_Ok : up2.Ok := by
  refine ⟨up2_ok, ?_⟩
  have h : ∀ S ∈ up2.P :: up2.Ps, S.ok up2.un up2.I up2.C 39 = true := by
    rw [show up2.P :: up2.Ps = [up2_0, up2_1, up2_2, up2_3, up2_4, up2_5] from rfl]
    simp only [List.forall_mem_cons]
    exact ⟨up2_0_ok, up2_1_ok, up2_2_ok, up2_3_ok, up2_4_ok, up2_5_ok, by simp⟩
  exact h

theorem up3_Ok : up3.Ok := by
  refine ⟨up3_ok, ?_⟩
  have h : ∀ S ∈ up3.P :: up3.Ps, S.ok up3.un up3.I up3.C 39 = true := by
    rw [show up3.P :: up3.Ps = [up3_0, up3_1, up3_2, up3_3, up3_4, up3_5] from rfl]
    simp only [List.forall_mem_cons]
    exact ⟨up3_0_ok, up3_1_ok, up3_2_ok, up3_3_ok, up3_4_ok, up3_5_ok, by simp⟩
  exact h

theorem up4_Ok : up4.Ok := by
  refine ⟨up4_ok, ?_⟩
  have h : ∀ S ∈ up4.P :: up4.Ps, S.ok up4.un up4.I up4.C 39 = true := by
    rw [show up4.P :: up4.Ps = [up4_0, up4_1, up4_2, up4_3, up4_4, up4_5, up4_6, up4_7] from rfl]
    simp only [List.forall_mem_cons]
    exact ⟨up4_0_ok, up4_1_ok, up4_2_ok, up4_3_ok, up4_4_ok, up4_5_ok, up4_6_ok, up4_7_ok, by simp⟩
  exact h

theorem un0_Ok : un0.Ok := by
  refine ⟨un0_ok, ?_⟩
  have h : ∀ S ∈ un0.P :: un0.Ps, S.ok un0.un un0.I un0.C 39 = true := by
    rw [show un0.P :: un0.Ps = [un0_0, un0_1, un0_2, un0_3, un0_4, un0_5, un0_6, un0_7, un0_8, un0_9, un0_10] from rfl]
    simp only [List.forall_mem_cons]
    exact ⟨un0_0_ok, un0_1_ok, un0_2_ok, un0_3_ok, un0_4_ok, un0_5_ok, un0_6_ok, un0_7_ok, un0_8_ok, un0_9_ok, un0_10_ok, by simp⟩
  exact h

/-- `I = (am + ah·w)/q1` for an `I` of the row's interval. -/
private theorem at_I {I : AI} {i lo hi : ℝ} (h0 : lo ≤ i) (h1 : i ≤ hi) (hq : (0 : ℝ) < I.q1) (ha : (0 : ℝ) < I.ah) (e0 : lo * I.q1 = I.am - 2 * I.ah)
    (e1 : hi * I.q1 = I.am + 2 * I.ah) : ∃ w : ℝ, |w| ≤ 2 ∧ i = (I.am + I.ah * w) / I.q1 := by
  refine ⟨(i * I.q1 - I.am) / I.ah, ?_, by field_simp; ring⟩
  have k0 := mul_le_mul_of_nonneg_right h0 hq.le
  have k1 := mul_le_mul_of_nonneg_right h1 hq.le
  rw [abs_le]; constructor
  · rw [le_div_iff₀ ha]; linarith only [k0, e0]
  · rw [div_le_iff₀ ha]; linarith only [k1, e1]

/-- Every `a ≥ 1` is in a row of `up`. -/
theorem up_all {a z : ℝ} (ha : 1 ≤ a) (z0 : -(1 / 50) ≤ z) (z1 : z ≤ 71 / 5) : ∃ r ∈ [up0, up1, up2, up3, up4], ∃ w : ℝ, |w| ≤ 2 ∧
    1 / a = (r.I.am + r.I.ah * w) / r.I.q1 ∧ ∃ S ∈ r.P :: r.Ps, z / √a ∈ Icc S.lo S.hi := by
  have a0 : 0 < a := by linarith only [ha]
  have i0 : 0 ≤ 1 / a := by positivity
  have i1 : 1 / a ≤ 1 := (div_le_one a0).2 ha
  have go : ∀ r ∈ [up0, up1, up2, up3, up4], r.Ok → r.un = false → (∃ w : ℝ, |w| ≤ 2 ∧ 1 / a = (r.I.am + r.I.ah * w) / r.I.q1) →
      ∃ r ∈ [up0, up1, up2, up3, up4], ∃ w : ℝ, |w| ≤ 2 ∧ 1 / a = (r.I.am + r.I.ah * w) / r.I.q1 ∧ ∃ S ∈ r.P :: r.Ps, z / √a ∈ Icc S.lo S.hi :=
    fun r m h hu ⟨w, hw, e⟩ => ⟨r, m, w, hw, e, up_cover h hu ha hw e z0 z1⟩
  rcases le_total (1 / a) (1 / 16) with h | h
  · exact go up0 (by simp) up0_Ok rfl (at_I i0 h (by simp [up0]) (by simp [up0]) (by simp [up0]) (by simp [up0]; norm_num))
  rcases le_total (1 / a) (1 / 8) with h' | h'
  · exact go up1 (by simp) up1_Ok rfl (at_I h h' (by simp [up1]) (by simp [up1]) (by simp [up1]; norm_num) (by simp [up1]; norm_num))
  clear h; rename' h' => h
  rcases le_total (1 / a) (1 / 4) with h' | h'
  · exact go up2 (by simp) up2_Ok rfl (at_I h h' (by simp [up2]) (by simp [up2]) (by simp [up2]; norm_num) (by simp [up2]; norm_num))
  clear h; rename' h' => h
  rcases le_total (1 / a) (1 / 2) with h' | h'
  · exact go up3 (by simp) up3_Ok rfl (at_I h h' (by simp [up3]) (by simp [up3]) (by simp [up3]; norm_num) (by simp [up3]; norm_num))
  clear h; rename' h' => h
  exact go up4 (by simp) up4_Ok rfl (at_I h i1 (by simp [up4]) (by simp [up4]) (by simp [up4]; norm_num) (by simp [up4]; norm_num))

/-- Every `a ≥ 16` is in the row of `un`. -/
theorem un_all {a z : ℝ} (ha : 16 ≤ a) (z0 : -(71 / 5) ≤ z) (z1 : z ≤ 1 / 50) : ∃ w : ℝ, |w| ≤ 2 ∧
    1 / a = (un0.I.am + un0.I.ah * w) / un0.I.q1 ∧ ∃ S ∈ un0.P :: un0.Ps, z / √a ∈ Icc S.lo S.hi := by
  have a0 : 0 < a := by linarith only [ha]
  have i0 : 0 ≤ 1 / a := by positivity
  have h : 1 / a ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) ha
  obtain ⟨w, hw, e⟩ := at_I (I := un0.I) i0 h (by simp [un0]) (by simp [un0]) (by simp [un0]) (by simp [un0]; norm_num)
  exact ⟨w, hw, e, un_cover un0_Ok rfl (by linarith only [ha]) hw e z0 z1⟩

end Mathri.Special.GammaIncInv
