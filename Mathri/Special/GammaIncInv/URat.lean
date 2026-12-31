/-
Path U of the inverses of the incomplete gamma functions: for `a ≥ 1` and `Q(a, x) = Φ(-z)`, `x` is within `53/2^32` relatively of `a` times the
program's rational at `z'/√a` and `1/a`, `z'` near `z` (`up_rat`); for `a ≥ 16` and `P(a, x) = Φ(z)`, of `a` times the fourth power (`un_rat`).
-/
module

public import Mathri.Special.GammaIncInv.UGen
public import Mathri.Special.GammaIncInv.RatDataU
import Mathri.Special.GammaIncInv.UAll
import Mathri.Special.GammaIncInv.UCmp0
import Mathri.Special.GammaIncInv.UCmp1
import Mathri.Special.GammaIncInv.UCmp2
import Mathri.Special.GammaIncInv.UCmp3
import Mathri.Special.GammaIncInv.UCmp4
import Mathri.Special.GammaIncInv.UCmp5
import Mathri.Special.GammaIncInv.UCmp6
import Mathri.Special.GammaIncInv.UCmp7
import Mathri.Special.GammaIncInv.UCmp8
import Mathri.Special.GammaIncInv.UCmp9
import Mathri.Special.GammaIncInv.UCmp10
import Mathri.Special.GammaIncInv.UCmp11
import Mathri.Special.GammaIncInv.UCmp12
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set UData

private theorem lip_up0 : ∀ S ∈ up0.P :: up0.Ps, S.lip 1 4 9 1 = true := by
  simp only [up0, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

private theorem lip_up1 : ∀ S ∈ up1.P :: up1.Ps, S.lip 5 14 9 1 = true := by
  simp only [up1, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

private theorem lip_up2 : ∀ S ∈ up2.P :: up2.Ps, S.lip 1 2 9 1 = true := by
  simp only [up2, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

private theorem lip_up3 : ∀ S ∈ up3.P :: up3.Ps, S.lip 5 7 9 1 = true := by
  simp only [up3, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

private theorem lip_up4 : ∀ S ∈ up4.P :: up4.Ps, S.lip 1 1 9 1 = true := by
  simp only [up4, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> decide +kernel

private theorem lip_un0 : ∀ S ∈ un0.P :: un0.Ps, S.lip 1 4 43 8 = true ∨ S.hi ≤ -(15 / 4) := by
  simp only [un0, List.forall_mem_cons]
  refine ⟨.inr ?_, .inr ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, .inl ?_, by simp⟩
  · simp only [un0_0, UP.hi]; push_cast; norm_num
  · simp only [un0_1, UP.hi]; push_cast; norm_num
  all_goals decide +kernel

private theorem cmp_up0 {w t : ℝ} (hw : |w| ≤ 2) : ∀ S ∈ up0.P :: up0.Ps, t ∈ Icc S.lo S.hi →
    RatDataU.F8.Good 40 t ((up0.I.am + up0.I.ah * w) / up0.I.q1) (S.R w t) := by
  rw [show up0.P :: up0.Ps = [up0_0, up0_1, up0_2, up0_3, up0_4] from rfl]
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by simp⟩
  · exact u_cmp0 ucmp0 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp1 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp2 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp3 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp4 (by decide) (by decide) hw h

private theorem cmp_up1 {w t : ℝ} (hw : |w| ≤ 2) : ∀ S ∈ up1.P :: up1.Ps, t ∈ Icc S.lo S.hi →
    RatDataU.F8.Good 40 t ((up1.I.am + up1.I.ah * w) / up1.I.q1) (S.R w t) := by
  rw [show up1.P :: up1.Ps = [up1_0, up1_1, up1_2, up1_3, up1_4] from rfl]
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by simp⟩
  · exact u_cmp0 ucmp5 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp6 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp7 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp8 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp9 (by decide) (by decide) hw h

private theorem cmp_up2 {w t : ℝ} (hw : |w| ≤ 2) : ∀ S ∈ up2.P :: up2.Ps, t ∈ Icc S.lo S.hi →
    RatDataU.F8.Good 40 t ((up2.I.am + up2.I.ah * w) / up2.I.q1) (S.R w t) := by
  rw [show up2.P :: up2.Ps = [up2_0, up2_1, up2_2, up2_3, up2_4, up2_5] from rfl]
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by simp⟩
  · exact u_cmp0 ucmp10 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp11 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp12 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp13 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp14 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp15 (by decide) (by decide) hw h

private theorem cmp_up3 {w t : ℝ} (hw : |w| ≤ 2) (ht : t ≤ 81 / 8) : ∀ S ∈ up3.P :: up3.Ps, t ∈ Icc S.lo S.hi →
    RatDataU.F8.Good 40 t ((up3.I.am + up3.I.ah * w) / up3.I.q1) (S.R w t) := by
  rw [show up3.P :: up3.Ps = [up3_0, up3_1, up3_2, up3_3, up3_4, up3_5] from rfl]
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by simp⟩
  · exact u_cmp0 ucmp16 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp17 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp18 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp19 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp20 (by decide) (by decide) hw h
  · have h' := h
    simp only [up3_5, UP.lo, UP.hi, mem_Icc] at h'
    push_cast at h'
    rcases le_total t (10) with m | m
    · exact u_cmp ucmp21 (by decide) (by decide) hw (by
        simp only [UP.z, up3_5]; push_cast; rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, ht, m])
    · exact u_cmp ucmp22 (by decide) (by decide) hw (by
        simp only [UP.z, up3_5]; push_cast; rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, ht, m])

private theorem cmp_up4 {w t : ℝ} (hw : |w| ≤ 2) (ht : t ≤ 57 / 4) : ∀ S ∈ up4.P :: up4.Ps, t ∈ Icc S.lo S.hi →
    RatDataU.F7.Good 40 t ((up4.I.am + up4.I.ah * w) / up4.I.q1) (S.R w t) := by
  rw [show up4.P :: up4.Ps = [up4_0, up4_1, up4_2, up4_3, up4_4, up4_5, up4_6, up4_7] from rfl]
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by simp⟩
  · exact u_cmp0 ucmp23 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp24 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp25 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp26 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp27 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp28 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp29 (by decide) (by decide) hw h
  · have h' := h
    simp only [up4_7, UP.lo, UP.hi, mem_Icc] at h'
    push_cast at h'
    rcases le_total t (27 / 2) with m | m
    · exact u_cmp ucmp30 (by decide) (by decide) hw (by
        simp only [UP.z, up4_7]; push_cast; rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, ht, m])
    · exact u_cmp ucmp31 (by decide) (by decide) hw (by
        simp only [UP.z, up4_7]; push_cast; rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, ht, m])

private theorem cmp_un0 {w t : ℝ} (hw : |w| ≤ 2) (ht : -(57 / 16) ≤ t) : ∀ S ∈ un0.P :: un0.Ps, t ∈ Icc S.lo S.hi →
    RatDataU.F6.Good 6 t ((un0.I.am + un0.I.ah * w) / un0.I.q1) (S.R w t) := by
  rw [show un0.P :: un0.Ps = [un0_0, un0_1, un0_2, un0_3, un0_4, un0_5, un0_6, un0_7, un0_8, un0_9, un0_10] from rfl]
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by simp⟩
  · exact absurd (ht.trans h.2) (by simp only [un0_0, UP.hi]; push_cast; norm_num)
  · exact absurd (ht.trans h.2) (by simp only [un0_1, UP.hi]; push_cast; norm_num)
  · have h' := h
    simp only [un0_2, UP.lo, UP.hi, mem_Icc] at h'
    push_cast at h'
    rcases le_total t (-(55 / 16)) with m | m
    · exact u_cmp ucmp32 (by decide) (by decide) hw (by
        simp only [UP.z, un0_2]; push_cast; rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, ht, m])
    · exact u_cmp ucmp33 (by decide) (by decide) hw (by
        simp only [UP.z, un0_2]; push_cast; rw [abs_le]; constructor <;> linarith only [h'.1, h'.2, ht, m])
  · exact u_cmp0 ucmp34 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp35 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp36 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp37 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp38 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp39 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp40 (by decide) (by decide) hw h
  · exact u_cmp0 ucmp41 (by decide) (by decide) hw h

/-- One row of `Q`. -/
private theorem up_gen {r : URow} (h : r.Ok) (hu : r.un = false) {F : RatP} {sn sd : ℕ} (hd : 0 < sd) (hl : ∀ S ∈ r.P :: r.Ps, S.lip sn sd 9 1 = true)
    {a w z z' x : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1) (hs : (r.I.am + 2 * r.I.ah : ℝ) / r.I.q1 ≤ (sn / sd) ^ 2)
    (hq : 0 < r.I.q1) (z0 : -(1 / 100) ≤ z) (z1 : z ≤ 1415 / 100) (hz : ZN z z') (hx : 0 < x) (hp : igammac a x = ndtr (-z))
    (hF : ∀ S ∈ r.P :: r.Ps, z' / √a ∈ Icc S.lo S.hi → F.Good 40 (z' / √a) ((r.I.am + r.I.ah * w) / r.I.q1) (S.R w (z' / √a))) :
    UGood F (z' / √a) (1 / a) fun R => |x - a * R| ≤ 53 / 2 ^ 32 * (a * R) := by
  have a0 : 0 < a := by linarith only [ha]
  have hj := r.joins_ok h.1
  have az : |z| ≤ 15 := abs_le.2 ⟨by linarith only [z0], by linarith only [z1]⟩
  obtain ⟨y0, y1⟩ := abs_le.1 (show |z' - z| ≤ 1 / 100 from hz.trans (by linarith only [az]))
  obtain ⟨S, m, i⟩ := up_cover h hu ha hw hi (z := z) (by linarith only [z0]) (by linarith only [z1])
  obtain ⟨S', m', i'⟩ := up_cover h hu ha hw hi (z := z') (by linarith only [z0, y0]) (by linarith only [z1, y1])
  have q0 : (0 : ℝ) < r.I.q1 := by exact_mod_cast hq
  have s1 : 1 / √a ≤ sn / sd := by
    have e : 1 / √a = √(1 / a) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [e]
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans ?_ hs⟩
    rw [hi]
    refine div_le_div_of_nonneg_right ?_ q0.le
    have : (0 : ℝ) ≤ r.I.ah := by positivity
    linarith only [mul_le_mul_of_nonneg_left (abs_le.1 hw).2 this]
  have k := r.move h.1 hd one_pos (cn := 9) (by norm_num) a0 hw s1 hz (fun S m => .inl (hl S m)) ((lo_le_of_mem hj m).trans i.1)
    (i.2.trans (hi_le_endOf hj m)) ((lo_le_of_mem hj m').trans i'.1) (i'.2.trans (hi_le_endOf hj m'))
  have n := up_near h hu ha hw hi (by linarith only [z0]) (by linarith only [z1]) hx hp m i
  have g := hF S' m' i'
  rw [← r.f_eq h.1 w m i] at n
  rw [← r.f_eq h.1 w m' i', ← hi] at g
  refine up_comb a0 hx n ?_ g
  have := k.2; push_cast at this; linarith only [this]

/-- **`Q(a, x) = Φ(-z)`.** -/
theorem up_rat {a z z' x : ℝ} (ha : 1 ≤ a) (z0 : -(1 / 100) ≤ z) (z1 : z ≤ 1415 / 100) (hz : ZN z z') (hx : 0 < x) (hp : igammac a x = ndtr (-z)) :
    UGood (if a < 2 then RatDataU.F7 else RatDataU.F8) (z' / √a) (1 / a) fun R => |x - a * R| ≤ 53 / 2 ^ 32 * (a * R) := by
  have a0 : 0 < a := by linarith only [ha]
  have s0 : 0 < √a := Real.sqrt_pos.2 a0
  have az : |z| ≤ 15 := abs_le.2 ⟨by linarith only [z0], by linarith only [z1]⟩
  obtain ⟨y0, y1⟩ := abs_le.1 (show |z' - z| ≤ 1 / 100 from hz.trans (by linarith only [az]))
  by_cases h2 : a < 2
  · rw [ite_eq_left h2]
    have s1 : 1 ≤ √a := Real.one_le_sqrt.2 ha
    have T : z' / √a ≤ 57 / 4 := by rw [div_le_iff₀ s0]; linarith only [s1, z1, y1]
    have i1 : 1 / a ≤ 1 := (div_le_one a0).2 ha
    have i2 : 1 / 2 ≤ 1 / a := one_div_le_one_div_of_le a0 h2.le
    have hi : 1 / a = (up4.I.am + up4.I.ah * (8 * (1 / a) - 6)) / up4.I.q1 := by simp only [up4]; push_cast; ring
    have hw : |8 * (1 / a) - 6| ≤ 2 := abs_le.2 ⟨by linarith only [i2], by linarith only [i1]⟩
    exact up_gen up4_Ok rfl (sn := 1) (sd := 1) one_pos lip_up4 ha hw hi (by simp only [up4]; norm_num) (by decide) z0 z1 hz hx hp (cmp_up4 hw T)
  · rw [ite_eq_right h2]
    have h2 := not_lt.1 h2
    have s1 : 1414 / 1000 ≤ √a := Real.le_sqrt_of_sq_le (by linarith only [h2])
    have T : z' / √a ≤ 81 / 8 := by rw [div_le_iff₀ s0]; linarith only [s1, z1, y1]
    have i1 : 0 < 1 / a := by positivity
    have i2 : 1 / a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    rcases le_total (1 / a) (1 / 16) with h | h
    · have hi : 1 / a = (up0.I.am + up0.I.ah * (64 * (1 / a) - 2)) / up0.I.q1 := by simp only [up0]; push_cast; ring
      have hw : |64 * (1 / a) - 2| ≤ 2 := abs_le.2 ⟨by linarith only [i1], by linarith only [h]⟩
      exact up_gen up0_Ok rfl (sn := 1) (sd := 4) (by norm_num) lip_up0 ha hw hi (by simp only [up0]; norm_num) (by decide) z0 z1 hz hx hp (cmp_up0 hw)
    rcases le_total (1 / a) (1 / 8) with h' | h'
    · have hi : 1 / a = (up1.I.am + up1.I.ah * (64 * (1 / a) - 6)) / up1.I.q1 := by simp only [up1]; push_cast; ring
      have hw : |64 * (1 / a) - 6| ≤ 2 := abs_le.2 ⟨by linarith only [h], by linarith only [h']⟩
      exact up_gen up1_Ok rfl (sn := 5) (sd := 14) (by norm_num) lip_up1 ha hw hi (by simp only [up1]; norm_num) (by decide) z0 z1 hz hx hp (cmp_up1 hw)
    rcases le_total (1 / a) (1 / 4) with j | j
    · have hi : 1 / a = (up2.I.am + up2.I.ah * (32 * (1 / a) - 6)) / up2.I.q1 := by simp only [up2]; push_cast; ring
      have hw : |32 * (1 / a) - 6| ≤ 2 := abs_le.2 ⟨by linarith only [h'], by linarith only [j]⟩
      exact up_gen up2_Ok rfl (sn := 1) (sd := 2) (by norm_num) lip_up2 ha hw hi (by simp only [up2]; norm_num) (by decide) z0 z1 hz hx hp (cmp_up2 hw)
    · have hi : 1 / a = (up3.I.am + up3.I.ah * (16 * (1 / a) - 6)) / up3.I.q1 := by simp only [up3]; push_cast; ring
      have hw : |16 * (1 / a) - 6| ≤ 2 := abs_le.2 ⟨by linarith only [j], by linarith only [i2]⟩
      exact up_gen up3_Ok rfl (sn := 5) (sd := 7) (by norm_num) lip_up3 ha hw hi (by simp only [up3]; norm_num) (by decide) z0 z1 hz hx hp (cmp_up3 hw T)

/-- **`P(a, x) = Φ(z)`.** -/
theorem un_rat {a z z' x : ℝ} (ha : 16 ≤ a) (z0 : -(1415 / 100) ≤ z) (z1 : z ≤ 1 / 100) (hz : ZN z z') (hx : 0 < x) (hp : igamma a x = ndtr z) :
    UGood RatDataU.F6 (z' / √a) (1 / a) fun R => |x - a * R ^ 4| ≤ 499 / 10 / 2 ^ 32 * (a * R ^ 4) := by
  have a0 : 0 < a := by linarith only [ha]
  have a1 : 1 ≤ a := by linarith only [ha]
  have s0 : 0 < √a := Real.sqrt_pos.2 a0
  have s1 : 4 ≤ √a := Real.le_sqrt_of_sq_le (by linarith only [ha])
  have az : |z| ≤ 15 := abs_le.2 ⟨by linarith only [z0], by linarith only [z1]⟩
  obtain ⟨y0, y1⟩ := abs_le.1 (show |z' - z| ≤ 1 / 100 from hz.trans (by linarith only [az]))
  have T : -(57 / 16) ≤ z' / √a := by rw [le_div_iff₀ s0]; linarith only [s1, z0, y0]
  have T' : -(57 / 16) ≤ z / √a := by rw [le_div_iff₀ s0]; linarith only [s1, z0]
  have h := un0_Ok
  have hj := un0.joins_ok h.1
  have i1 : 0 < 1 / a := by positivity
  have i2 : 1 / a ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) ha
  have hi : 1 / a = (un0.I.am + un0.I.ah * (64 * (1 / a) - 2)) / un0.I.q1 := by simp only [un0]; push_cast; ring
  have hw : |64 * (1 / a) - 2| ≤ 2 := abs_le.2 ⟨by linarith only [i1], by linarith only [i2]⟩
  obtain ⟨S, m, i⟩ := un_cover h rfl a1 hw hi (z := z) (by linarith only [z0]) (by linarith only [z1])
  obtain ⟨S', m', i'⟩ := un_cover h rfl a1 hw hi (z := z') (by linarith only [z0, y0]) (by linarith only [z1, y1])
  have s2 : 1 / √a ≤ (1 : ℕ) / (4 : ℕ) := by push_cast; exact one_div_le_one_div_of_le (by norm_num) s1
  have k := un0.move h.1 (sn := 1) (sd := 4) (by norm_num) (cn := 43) (cd := 8) (by norm_num) (by norm_num) a0 hw s2 hz
    (fun S m => (lip_un0 S m).imp id fun e => ⟨by linarith only [e, T'], by linarith only [e, T]⟩) ((lo_le_of_mem hj m).trans i.1)
    (i.2.trans (hi_le_endOf hj m)) ((lo_le_of_mem hj m').trans i'.1) (i'.2.trans (hi_le_endOf hj m'))
  have n := un_near h rfl a1 hw hi (by linarith only [z0]) (by linarith only [z1]) hx hp m i
  have g := cmp_un0 hw T S' m' i'
  rw [← un0.f_eq h.1 _ m i] at n
  rw [← un0.f_eq h.1 _ m' i', ← hi] at g
  refine un_comb a0 hx n ?_ g
  have := k.2; push_cast at this; exact this

end Mathri.Special.GammaIncInv
