/-
The kernel of `gdf` (`Mathri.Special.Gd.gdK`): within `2^-25` relatively of `arctan(sinh a)`,
`a = |x|`, for every finite `x ≠ 0` (`gdK_spec`). The kernel of `logcoshf` is in
`Mathri.Special.Gd.F32.P0.LcKernel`.
-/
module

public import Mathri.Special.Gd.F32.P0.Fn
import Mathri.Sinh.F32.AnyMode.Kernel
import Mathri.Asinh.F32.AnyMode.Lp
import Mathri.Asinh.F32.Kernel
import Mathri.Log2.F64.Inst
import Mathri.Log1p.Real
import Mathri.Atan.F32.AnyMode.Core
import Mathri.Atan.F32.AnyMode.Kernel
import Mathri.Atan.F32.Arc
import Mathri.Atan.F64.PnAtanKer
import Mathri.Atan.F64.SpecReal
import Mathri.Real.Atan
import Mathri.Real.Sinh
import Mathri.F64.ModeDiv
import Mathri.F64.Sign
import Mathri.F32.Cmp
import Mathri.F32.Dual
import Mathri.F32.Sign
import Mathri.Special.Ndtr.F64.Square
import Mathri.Exp.F32.Inst

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem one_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩
private theorem half_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩
private theorem quart_spec : Fin64 (f64w wQuart) ∧ val (f64w wQuart) = 1 / 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := wQuart) (q := 1 / 4) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩
private theorem ln2_spec : Fin64 (f64w wLn2) ∧ |val (f64w wLn2) - Real.log 2| ≤ 1 / 2 ^ 29 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLn2) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  unfold f64w; rw [v]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  push_cast
  norm_num at h1 h2 ⊢
  exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩
private theorem pi2_spec : Fin64 (f64w wPI2) ∧ |val (f64w wPI2) - Real.pi / 2| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f, e⟩ := Mathri.Atan.wPI2_spec
  have := Real.pi_le_four
  exact ⟨f, e.trans (by linarith only [this])⟩

/-- The half-ulp and the least subnormal, as rationals. -/
private theorem err_num {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) (hz : 1 / 2 ^ 900 ≤ |z|) :
    |y - z| ≤ 1 / 2 ^ 51 * |z| := by
  have h1 : 2 * η ≤ 1 / 2 ^ 952 := by norm_num [η]
  have h2 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [h2] at h
  have h3 : (1 : ℝ) / 2 ^ 952 = 1 / 2 ^ 52 * (1 / 2 ^ 900) := by norm_num
  have h4 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  linarith only [h, h1, h3, h4]

/-- `|x|` in binary64. -/
theorem absKM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (absKM m (wordOf x &&& 0x7fffffff#32)) ∧
      val (absKM m (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
  obtain ⟨f, v, -⟩ := Mathri.Atan.ofWM_spec m hx
  exact ⟨f, v⟩

/-- The least nonzero `|x|`. -/
theorem absK_spec {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (absK (wordOf x &&& 0x7fffffff#32)) ∧
      val (absK (wordOf x &&& 0x7fffffff#32)) = |F32.val x| := by
  obtain ⟨f, v, -⟩ := Mathri.Atan.ofWM_spec .nearest hx
  exact ⟨f, v⟩

/-- The least nonzero `|x|`. -/
private theorem abs_ge {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  have := F32.min_le_abs_val hx h0
  rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this

theorem lt32 {x : Binary32} (hx : F32.Fin32 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000) : |F32.val x| < 32 := by
  have := (F32.word_cmp32 hx (c := 0x42000000) (by norm_num)).1 h
  rwa [show F32.wordAbs32 0x42000000 = 32 by unfold F32.wordAbs32; norm_num] at this

theorem ge32 {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000) : 32 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := 0x42000000) (by norm_num)
  rw [show F32.wordAbs32 0x42000000 = 32 by unfold F32.wordAbs32; norm_num] at hc
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x42000000 ∨
    0x42000000 < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
  · exact (hc.2.1 h).ge
  · exact (hc.2.2 h).le

/-- `sinh a`, relatively. -/
private theorem shKM_spec (fm : Bool) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h : |F32.val x| < 32) :
    Fin64 (shKM fm m (wordOf x &&& 0x7fffffff#32)) ∧
      |val (shKM fm m (wordOf x &&& 0x7fffffff#32)) - Real.sinh (|F32.val x|)| ≤
        1 / 2 ^ 41 * Real.sinh (|F32.val x|) := by
  have hr : |F32.val x| ≤ 11719932 / 131072 := by
    linarith only [h, show (32 : ℝ) ≤ 11719932 / 131072 by norm_num]
  cases fm
  · obtain ⟨f, e, -⟩ := Mathri.Sinh.sinhKerM_spec m Mathri.Sinh.F32.Inst.inst
      Mathri.Exp.F32.Inst.poly63 hx hr h0
    exact ⟨f, e⟩
  · obtain ⟨f, e, -⟩ := Mathri.Sinh.sinhKerGM_spec m
      (Mathri.Exp.efKerFmaM_spec m Mathri.Sinh.F32.Inst.inst.exp Mathri.Exp.F32.Inst.poly63)
      (fun _ ha h0 h1 => Mathri.Sinh.shPolyFmaM_spec m Mathri.Sinh.F32.Inst.inst.poly ha h0 h1) hx hr h0
    exact ⟨f, e⟩

/-- `atan q`, of either kernel. -/
private theorem atK_spec (fm : Bool) (m : Mode) {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q)
    (h1 : val q ≤ 1) :
    Fin64 (atKMf fm m q) ∧
      |val (atKMf fm m q) - Real.arctan (val q)| ≤ Real.arctan (val q) / 2 ^ 50 + 1 / 2 ^ 48 := by
  cases fm
  · exact Mathri.Atan.atKM_spec m Mathri.Atan.F32.Data.inst hq h0 h1
  · exact Mathri.Atan.atKFmaM_spec m Mathri.Atan.F32.Data.inst hq h0 h1

/-- `log(1 + u)`, of either kernel. -/
theorem lpKM_spec (fm : Bool) (m : Mode) {u : Binary64} (hu : Fin64 u)
    (hu0 : 1 / 2 ^ 13 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (lpKM fm m u) ∧
      |val (lpKM fm m u) - Real.log (1 + val u)| ≤ Real.log (1 + val u) / 2 ^ 30 := by
  cases fm
  · exact Mathri.Asinh.lpM_spec m Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst hu hu0 hu1
  · exact Mathri.Asinh.lpGM_spec m (Mathri.Asinh.l64fKerM_ok m Mathri.Log2.F64.Inst.inst
      Mathri.Log2.F64.Inst.pinst) hu hu0 hu1

/-- `sinh a ≤ 2^63` below `32`. -/
private theorem sinh_le {a : ℝ} (h : a < 32) : Real.sinh a ≤ 2 ^ 63 := by
  have h1 : Real.sinh a ≤ Real.exp a := by
    rw [Real.sinh_eq]
    have p1 := Real.exp_pos a
    have p2 := Real.exp_pos (-a)
    linarith only [p1, p2]
  have h2 : Real.exp a ≤ Real.exp 1 ^ 32 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
  have h3 : Real.exp 1 ^ 32 ≤ (2.7182818286 : ℝ) ^ 32 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 32
  have h4 : (2.7182818286 : ℝ) ^ 32 ≤ 2 ^ 63 := by norm_num
  linarith only [h1, h2, h3, h4]

/-- A nonnegative value has no sign bit. -/
private theorem pos_word {y : Binary64} (fy : Fin64 y) (h : 0 < val y) :
    ExecFloat.Binary.toNatBits y % 2 ^ 63 = ExecFloat.Binary.toNatBits y ∧
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
  have h1 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign y fy).2.1 (by omega); linarith only [this, h]
  exact ⟨Nat.mod_eq_of_lt h1, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)⟩

/-! ## `gd` -/

/-- The first steps for `s ≤ 1`, on reals. -/
private theorem gd_small {σ s y : ℝ} (hσ : 1 / 2 ^ 12 ≤ σ) (hs : |s - σ| ≤ 1 / 2 ^ 41 * σ)
    (hs1 : s ≤ 1) (hy : |y - Real.arctan s| ≤ Real.arctan s / 2 ^ 50 + 1 / 2 ^ 48) :
    |y - Real.arctan σ| ≤ 1 / 2 ^ 25 * Real.arctan σ := by
  have hσ0 : 0 < σ := lt_of_lt_of_le (by norm_num) hσ
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hs0 : 0 ≤ s := by norm_num at s1; linarith only [s1, hσ0]
  have hσ1 : σ ≤ 11 / 10 := by norm_num at s1; linarith only [s1, hs1]
  have hl := Mathri.Atan.sp64_atan_lip hs0 hσ0.le
  have hA := Mathri.Real.div_one_add_sq_le_arctan hσ0.le
  have h2 : σ * (4 / 10) ≤ σ / (1 + σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : σ ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ hσ0.le hσ1 2
    have := mul_le_mul_of_nonneg_left h3 hσ0.le
    linarith only [this, hσ0]
  have hsa : Real.arctan s ≤ s := Real.arctan_le_self hs0
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨l1, l2⟩ := abs_le.1 (hl.trans hs)
  norm_num at y1 y2 l1 l2 hσ ⊢
  exact abs_le.2 ⟨by linarith only [y1, l1, hA, h2, hσ, hsa, hs1, hσ0],
    by linarith only [y2, l2, hA, h2, hσ, hsa, hs1, hσ0]⟩

/-- `s > 1`. -/
private theorem gd_large {σ s q p z y : ℝ} (hs : |s - σ| ≤ 1 / 2 ^ 41 * σ) (hσ : 0 < σ)
    (hs1 : 1 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : |q - 1 / s| ≤ 1 / 2 ^ 51 * |1 / s|)
    (hp : |p - Real.pi / 2| ≤ 1 / 2 ^ 50)
    (hz : |z - Real.arctan q| ≤ Real.arctan q / 2 ^ 50 + 1 / 2 ^ 48)
    (hy : |y - (p - z)| ≤ 1 / 2 ^ 51 * |p - z|) :
    |y - Real.arctan σ| ≤ 1 / 2 ^ 25 * Real.arctan σ := by
  have hs0 : 0 < s := by linarith only [hs1]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hσ9 : 9 / 10 ≤ σ := by norm_num at s2; linarith only [s2, hs1]
  have e1 : |1 / s - 1 / σ| ≤ 1 / 2 ^ 41 := by
    rw [div_sub_div _ _ hs0.ne' hσ.ne', abs_div, abs_of_pos (mul_pos hs0 hσ),
      div_le_iff₀ (mul_pos hs0 hσ), one_mul, mul_one, abs_sub_comm]
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_mul_of_one_le_left hσ.le hs1
  have hi1 : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
  rw [abs_of_pos (show 0 < 1 / s by positivity)] at hq
  have hl := Mathri.Atan.sp64_atan_lip hq0 (show 0 ≤ 1 / σ by positivity)
  have e2 : |q - 1 / σ| ≤ 1 / 2 ^ 40 := by
    have := abs_sub_le q (1 / s) (1 / σ)
    norm_num at this hq e1 hi1 ⊢; linarith only [this, hq, e1, hi1]
  have hF : Real.arctan σ = Real.pi / 2 - Real.arctan (1 / σ) := by
    rw [one_div, Real.arctan_inv_of_pos hσ]; ring
  have hA := Mathri.Real.div_one_add_sq_le_arctan (show (0 : ℝ) ≤ 9 / 10 by norm_num)
  have hA2 := Real.arctan_strictMono.monotone hσ9
  have hqa : Real.arctan q ≤ q := Real.arctan_le_self hq0
  have hqa0 : 0 ≤ Real.arctan q := Real.arctan_nonneg.2 hq0
  have hp4 := Real.pi_le_four
  have hp3 := Real.pi_gt_three
  obtain ⟨l1, l2⟩ := abs_le.1 (hl.trans e2)
  generalize Real.arctan (1 / σ) = A at l1 l2 hF
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hpz : |p - z| ≤ 3 := by
    norm_num at p1 p2 z1 z2
    exact abs_le.2 ⟨by linarith only [p1, z2, hqa, hq1, hp3], by linarith only [p2, z1, hqa, hq1, hqa0, hp4]⟩
  obtain ⟨y1, y2⟩ := abs_le.1 (hy.trans (mul_le_mul_of_nonneg_left hpz (by positivity)))
  norm_num at y1 y2 l1 l2 p1 p2 z1 z2 hA ⊢
  exact abs_le.2 ⟨by linarith only [y1, l1, l2, p1, z1, z2, hF, hA, hA2, hqa, hq1],
    by linarith only [y2, l1, l2, p2, z1, z2, hF, hA, hA2, hqa, hq1]⟩

/-- `sinh a ≤ a + a³/5` for `0 ≤ a ≤ 2^-12`. -/
theorem sinh_le_tiny {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) : Real.sinh a ≤ a + a ^ 3 / 5 := by
  have h2 : a ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h1 : a ≤ 1 := h.trans (by norm_num)
  have t := (abs_le.1 (Mathri.Real.sinh_taylor9 h0 h1)).2
  have p3 : 0 ≤ a ^ 3 := by positivity
  have p5 : a ^ 5 ≤ a ^ 3 * (1 / 2 ^ 12) ^ 2 := by
    rw [show a ^ 5 = a ^ 3 * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left h2 p3
  have q : ∀ n, 5 ≤ n → a ^ n ≤ a ^ 5 := fun n hn => pow_le_pow_of_le_one h0 h1 hn
  have q7 := q 7 (by norm_num)
  have q9 := q 9 (by norm_num)
  have q11 := q 11 (by norm_num)
  norm_num at t p5 ⊢
  linarith only [t, p3, p5, q7, q9, q11]

/-- `a ≤ 2^-12`. -/
private theorem gd_tiny {a : ℝ} (h0 : 0 < a) (h : a ≤ 1 / 2 ^ 12) :
    |a - Real.arctan (Real.sinh a)| ≤ 1 / 2 ^ 25 * Real.arctan (Real.sinh a) := by
  have h2 : a ^ 2 ≤ (1 / 2 ^ 12) ^ 2 := pow_le_pow_left₀ h0.le h 2
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  have hs := Real.self_le_sinh_iff.2 h0.le
  have h4 := Mathri.Atan.pn_arctan_ge h0.le
  have h5 := Real.arctan_strictMono.monotone hs
  have h6 : Real.arctan (Real.sinh a) ≤ Real.sinh a := Real.arctan_le_self (h0.le.trans hs)
  have h7 := sinh_le_tiny h0.le h
  have e : a ^ 3 = a * a ^ 2 := by ring
  rw [e] at h4 h7
  norm_num at h3 ⊢
  exact abs_le.2 ⟨by linarith only [h6, h7, h3, h4, h5, h0], by linarith only [h4, h5, h3, h0]⟩

/-- `a ≥ 32`. -/
private theorem gd_big {a p : ℝ} (h : 32 ≤ a) (hp : |p - Real.pi / 2| ≤ 1 / 2 ^ 50) :
    |p - Real.arctan (Real.sinh a)| ≤ 1 / 2 ^ 25 * Real.arctan (Real.sinh a) := by
  have h1 : (2 : ℝ) ^ 40 ≤ Real.sinh a := by
    have h2 : Real.exp 1 ^ 32 ≤ Real.exp a := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
    have h3 : (2.7 : ℝ) ^ 32 ≤ Real.exp 1 ^ 32 :=
      pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]) 32
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
    rw [Real.sinh_eq]
    have h5 : (2 : ℝ) * 2 ^ 40 + 1 ≤ 2.7 ^ 32 := by norm_num
    linarith only [h2, h3, h4, h5]
  have hσ : 0 < Real.sinh a := lt_of_lt_of_le (by positivity) h1
  have hF : Real.arctan (Real.sinh a) = Real.pi / 2 - Real.arctan (1 / Real.sinh a) := by
    rw [one_div, Real.arctan_inv_of_pos hσ]; ring
  have h5 : 1 / Real.sinh a ≤ 1 / 2 ^ 40 := one_div_le_one_div_of_le (by positivity) h1
  have h6 : 0 ≤ 1 / Real.sinh a := by positivity
  have h7 := Real.arctan_le_self h6
  have h8 := Real.arctan_nonneg.2 h6
  have hp3 := Real.pi_gt_three
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  rw [hF]
  generalize Real.arctan (1 / Real.sinh a) = A at h7 h8 ⊢
  generalize 1 / Real.sinh a = B at h5 h7
  norm_num at p1 p2 h5 h8 ⊢
  exact abs_le.2 ⟨by linarith only [p1, h7, h8, h5, hp3], by linarith only [p2, h7, h8, h5, hp3]⟩

/-- **The kernel of `gdf`**, in every mode. -/
theorem gdKM_spec (fm : Bool) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (gdKM fm m (wordOf x &&& 0x7fffffff#32)) ∧
      |val (gdKM fm m (wordOf x &&& 0x7fffffff#32)) - Real.arctan (Real.sinh (|F32.val x|))| ≤
        1 / 2 ^ 25 * Real.arctan (Real.sinh (|F32.val x|)) := by
  have ha0 := abs_pos.2 h0
  unfold gdKM
  rw [F32.ax_toNat, show (0x39800001#32).toNat = 0x39800001 from rfl,
    show (0x42000000#32).toNat = 0x42000000 from rfl,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl]
  have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  rw [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at hc
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800001
  · rw [ite_eq_left h1]
    obtain ⟨f, v⟩ := absKM_spec m hx
    have : |F32.val x| ≤ 1 / 2 ^ 12 := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x39800000) with h | h
      · exact (hc.1 h).le
      · exact (hc.2.1 h).le
    exact ⟨f, by rw [v]; exact gd_tiny ha0 this⟩
  rw [ite_eq_right h1]
  have h12 : 1 / 2 ^ 12 ≤ |F32.val x| := (hc.2.2 (by omega)).le
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42000000
  · rw [ite_eq_left h2]
    have hlt := lt32 hx h2
    obtain ⟨sf, se⟩ := shKM_spec fm m hx h0 hlt
    have hσa := Real.self_le_sinh_iff.2 ha0.le
    have hσ : 1 / 2 ^ 12 ≤ Real.sinh (|F32.val x|) := h12.trans hσa
    have hσ0 : 0 < Real.sinh (|F32.val x|) := lt_of_lt_of_le (by norm_num) hσ
    change Fin64 (shKM fm m (wordOf x &&& 0x7fffffff#32)) at sf
    change |val (shKM fm m (wordOf x &&& 0x7fffffff#32)) - _| ≤ _ at se
    set s := shKM fm m (wordOf x &&& 0x7fffffff#32)
    have hs0 : 0 < val s := by
      have := (abs_le.1 se).1; norm_num at this; linarith only [this, hσ0]
    obtain ⟨w1, w2⟩ := pos_word sf hs0
    have hcs := word_cmp sf (c := 0x3ff0000000000000) (by norm_num)
    rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num, w1, abs_of_pos hs0] at hcs
    rw [w2]
    by_cases h3 : ExecFloat.Binary.toNatBits s < 0x3ff0000000000001
    · rw [ite_eq_left h3]
      have hs1 : val s ≤ 1 := by
        rcases (by omega : ExecFloat.Binary.toNatBits s < 0x3ff0000000000000 ∨
          ExecFloat.Binary.toNatBits s = 0x3ff0000000000000) with h | h
        · exact (hcs.1 h).le
        · exact (hcs.2.1 h).le
      obtain ⟨kf, ke⟩ := atK_spec fm m sf hs0.le hs1
      exact ⟨kf, gd_small hσ se hs1 ke⟩
    · rw [ite_eq_right h3]
      have hs1 : 1 ≤ val s := (hcs.2.2 (by omega)).le
      obtain ⟨of', ov⟩ := one_spec
      obtain ⟨pf, pe⟩ := pi2_spec
      have hsb : val s ≤ 2 ^ 64 := by
        have := (abs_le.1 se).2; have h5 := sinh_le hlt
        norm_num at this h5 ⊢; linarith only [this, h5]
      have hi1 : 1 / val s ≤ 1 := by rw [div_le_one hs0]; exact hs1
      have hi2 : 1 / 2 ^ 64 ≤ 1 / val s := one_div_le_one_div_of_le hs0 hsb
      have hqr : |val (f64w wOne) / val s| ≤ 2 ^ (1023 : ℤ) := by
        rw [ov, abs_of_pos (by positivity)]; exact hi1.trans (by norm_num)
      obtain ⟨qf, qe⟩ := divM_err m of' sf hs0.ne' hqr
      have qn := divM_nonneg m of' sf (by rw [ov]; norm_num) hs0 hqr
      have q1 : val (div64M m (f64w wOne) s) ≤ 1 := by
        obtain ⟨-, v⟩ := divM_spec m of' sf hs0.ne' hqr
        rw [ov] at v
        have := Model.roundAt_mono fmt hi1 m
        have g1 : OnGrid (1 : ℝ) := by have := Mathri.F64.onGrid_val of'; rwa [ov] at this
        rw [roundAtM_of_onGrid m g1] at this
        rw [show val (div64M m (f64w wOne) s) = _ from v]; exact this
      rw [ov] at qe
      obtain ⟨kf, ke⟩ := atK_spec fm m qf qn q1
      change Fin64 (atKMf fm m (div64M m (f64w wOne) s)) at kf
      change |val (atKMf fm m (div64M m (f64w wOne) s)) - _| ≤ _ at ke
      have ka : Real.arctan (val (div64M m (f64w wOne) s)) ≤ 1 :=
        (Real.arctan_le_self qn).trans q1
      have ka0 := Real.arctan_nonneg.2 qn
      obtain ⟨k1, k2⟩ := abs_le.1 ke
      obtain ⟨p1, p2⟩ := abs_le.1 pe
      have hp4 := Real.pi_le_four
      have hp3 := Real.pi_gt_three
      norm_num at k1 k2 p1 p2
      have hb1 : 1 / 4 ≤ val (f64w wPI2) - val (atKMf fm m (div64M m (f64w wOne) s)) := by
        norm_num; linarith only [k2, p1, ka, hp3]
      have hb2 : val (f64w wPI2) - val (atKMf fm m (div64M m (f64w wOne) s)) ≤ 4 := by
        norm_num; linarith only [k1, p2, ka0, ka, hp4]
      obtain ⟨rf, re⟩ := subM_err m pf kf (by
        rw [abs_of_nonneg (le_trans (by norm_num) hb1)]; exact hb2.trans (by norm_num))
      refine ⟨rf, gd_large se hσ0 hs1 qn q1 (err_num qe ?_) pe ke (err_num re ?_)⟩
      · rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) hi2
      · rw [abs_of_nonneg (le_trans (by norm_num) hb1)]; exact le_trans (by norm_num) hb1
  · rw [ite_eq_right h2]
    obtain ⟨pf, pe⟩ := pi2_spec
    exact ⟨pf, gd_big (ge32 hx h2) pe⟩

/-- **The kernel of `gdf`** in round-to-nearest. -/
theorem gdK_spec (fm : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    Fin64 (gdK fm (wordOf x &&& 0x7fffffff#32)) ∧
      |val (gdK fm (wordOf x &&& 0x7fffffff#32)) - Real.arctan (Real.sinh (|F32.val x|))| ≤
        1 / 2 ^ 25 * Real.arctan (Real.sinh (|F32.val x|)) :=
  gdKM_spec fm .nearest hx h0

end Mathri.Special.Gd
