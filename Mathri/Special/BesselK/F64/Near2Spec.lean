/-
`K₂` near 0: the sum of the pair `near2`, rounded, is within an ulp of `K₂(x)` for `2^-449 ≤ x < 1` (`near2_spec`).
Next to 1 the half ulp left for everything before that rounding is taken up to `3/10000`: `near2_top` counts each
operation by the binade of its result.
-/
module

public import Mathri.Special.BesselK.F64.NearSpec
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Tight
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Finset Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 ∧ (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 ∧ (0 : ℝ) < 1 / 2 ^ 1000 ∧ (0 : ℝ) < 1 / 2 ^ 998 :=
  ⟨one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num), one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num),
    by positivity, by positivity⟩

/-- `x·y + z` below 1/8. -/
private theorem ma_eighth (b : Bool) {x y z : Binary64} (fx : Fin64 x) (fy : Fin64 y) (fz : Fin64 z) (h1 : |val x * val y| ≤ 1 / 8)
    (h2 : |val x * val y + val z| ≤ 1 / 8 - 1 / 2 ^ 57) :
    Fin64 (ma b x y z) ∧ |val (ma b x y z) - (val x * val y + val z)| ≤ 2 / 2 ^ 57 := by
  have r : ∀ t : ℝ, |t| ≤ 1 / 8 → |Model.roundAt fmt t - t| ≤ 1 / 2 ^ 57 := fun t ht => by
    have := rn_half (-3) (by norm_num) (ht.trans (by norm_num))
    norm_num at this ⊢; exact this
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have h2' : |val x * val y + val z| ≤ 1 / 8 := h2.trans (by norm_num)
  cases b
  · have f1 := mul_fin fx fy (h1.trans (by linarith only [big]))
    have e1 := r _ h1
    rw [← mul_val f1] at e1
    have k : |val (x * y) + val z| ≤ 1 / 8 := by
      rw [show val (x * y) + val z = (val (x * y) - val x * val y) + (val x * val y + val z) by ring]
      exact (abs_add_le _ _).trans (by linarith only [e1, h2])
    have f2 := add_fin f1 fz (k.trans (by linarith only [big]))
    have e2 := r _ k
    rw [← add_val f2] at e2
    refine ⟨f2, ?_⟩
    show |val (x * y + z) - _| ≤ _
    rw [show val (x * y + z) - (val x * val y + val z) = (val (x * y + z) - (val (x * y) + val z)) + (val (x * y) - val x * val y) by ring]
    exact (abs_add_le _ _).trans (by linarith only [e1, e2])
  · have f := fma_fin fx fy fz (h2'.trans (by linarith only [big]))
    have e := r _ h2'
    rw [← fma_val f] at e
    exact ⟨f, e.trans (by norm_num)⟩

/-! ## The sign of the coefficients -/

private theorem sm_first {f : ℕ → ℚ} {N : ℕ} {c : ℚ} {s : ℝ} (h0 : 0 ≤ s) (hN : 0 < N) (hf : ∀ k < N, 0 ≤ f k) (hc : c ≤ f 0) :
    (c : ℝ) ≤ sm f N s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [sm, sum_range_succ']
  have a : 0 ≤ ∑ k ∈ range n, (f (k + 1) : ℝ) * s ^ (k + 1) := sum_nonneg fun k hk =>
    mul_nonneg (by exact_mod_cast hf (k + 1) (Nat.succ_lt_succ (mem_range.1 hk))) (pow_nonneg h0 _)
  have c' : (c : ℝ) ≤ f 0 := by exact_mod_cast hc
  rw [pow_zero, mul_one]
  linarith only [a, c']

private theorem signs {s : ℝ} (h0 : 0 ≤ s) : sA 2 s ≤ 0 ∧ 1 / 100 ≤ sB 2 s := by
  constructor
  · have h := sm_first (f := fun k => -a2 (k + 1)) (N := 9) (c := 0) h0 (by norm_num) (by decide +kernel) (by decide +kernel)
    rw [show sm (fun k => -a2 (k + 1)) 9 s = -sA 2 s by
      simp only [sA, sm]; rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring] at h
    push_cast at h; linarith only [h]
  · have h := sm_first (f := fun k => b2 (k + 1)) (N := 9) (c := 1 / 100) h0 (by norm_num) (by decide +kernel) (by decide +kernel)
    push_cast at h; exact h

/-! ## The parts -/

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- What the parts give: `T = 2/x²`, `s = x²`, `y = s·w`, `K` the value, `P ≈ w`, `Z ≈ s`. -/
private structure Parts (x : ℝ) (p u Z P : Binary64) (T w K : ℝ) : Prop where
  fp : Fin64 p
  fu : Fin64 u
  fZ : Fin64 Z
  fP : Fin64 P
  hT : T = 2 / x ^ 2
  eT : |val p + val u - T| ≤ T / 2 ^ 90
  bu : |val u| ≤ T / 2 ^ 48
  vZ : val Z = Model.roundAt fmt (x ^ 2)
  eZ : |val Z - x ^ 2| ≤ x ^ 2 / 2 ^ 53 + 1 / 2 ^ 1000
  eP : x ^ 2 * |val P - w| ≤ (1020 * x - 46068 / 100 * x ^ 2) / 2 ^ 63
  eP' : |val P - w| ≤ 1 / 2 ^ 40
  w0 : 1 / 100 ≤ w
  w1 : w ≤ 200
  yb : x ^ 2 * w ≤ 1358 / 10000 * x - 1084 / 100000 * x ^ 2
  eK : |K - (T - 1 / 2 + x ^ 2 * w)| ≤ (4 / x + 20465 / 1000) * tl 10 (x ^ 2)

private theorem parts (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ^ 449 ≤ val x) (h1 : val x < 1) :
    ∃ T w, Parts (val x) (sq2 b x).1 (sq2 b x).2 (x * x) (polM b 2 (lgM b W x) (x * x)) T w (kR 2 (val x)) := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
    refine le_trans ?_ h0
    rw [show (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) by rw [zpow_neg, one_div]; norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g0, g1, -⟩ := gK_near
  obtain ⟨-, m2, m3, m4⟩ := m_size hlo h1.le
  obtain ⟨-, m6⟩ := m_one x0 h1.le g0 g1
  obtain ⟨fm, em⟩ := lgM_spec b hI fx hlo h1
  obtain ⟨fp, fu, -, u2, u3⟩ := sq2_spec b fx h0 (h1.le.trans (by norm_num)) rfl
  obtain ⟨fz, vz, ez⟩ := sq_near fx x0 h1.le
  have s0 : 0 ≤ val x ^ 2 := by positivity
  have s1 : val x ^ 2 ≤ 1 := pow_le_one₀ x0.le h1.le
  obtain ⟨-, -, bA⟩ := (pol_spec b (n := 2) (by norm_num) fz vz s0 (s1.trans (by simp [rS]))).1
  obtain ⟨-, -, bB⟩ := (pol_spec b (n := 2) (by norm_num) fz vz s0 (s1.trans (by simp [rS]))).2
  obtain ⟨fP, eP⟩ := polM_spec b (n := 2) (by norm_num) fz vz s0 (s1.trans (by simp [rS])) fm (by linarith only [m3]) m2 em
  obtain ⟨sg1, sg2⟩ := signs s0
  have ks := k2_ser (N := 10) x0 (by norm_num) (by push_cast; linarith only [s1])
  rw [show sm a2 10 (val x ^ 2) = val x ^ 2 * sA 2 (val x ^ 2) by
      rw [sm_succ]; simp [sA, a2, a1, a0, icQ],
    show sm b2 10 (val x ^ 2) = -(1 / 2) + val x ^ 2 * sB 2 (val x ^ 2) by
      rw [sm_succ, show b2 0 = -(1 / 2) by decide +kernel]; push_cast; simp only [sB]] at ks
  have t0 := (tl_le (N := 10) (t := 1) s0 s1 (by simp only [Nat.factorial]; norm_num)).1
  rw [← m4] at m6
  have m7 : |Real.log (val x) - gK| ≤ 1 / val x - 884 / 1000 := by
    rw [le_sub_iff_add_le, le_div_iff₀ x0]; linarith only [m6]
  generalize Real.log (val x) - gK = m at *
  have M0 := abs_nonneg m
  have A0 : -(1358 / 10000) ≤ sA 2 (val x ^ 2) := by
    have := (abs_le.1 bA).1; simp only [mA] at this; norm_num at this ⊢; linarith only [this]
  have B0 : sB 2 (val x ^ 2) ≤ 1092 / 10000 := by
    have := (abs_le.1 bB).2; simp only [mB] at this; norm_num at this ⊢; linarith only [this]
  have mm : m = -|m| := by linarith only [m4]
  have c1 : m * sA 2 (val x ^ 2) ≤ |m| * (1358 / 10000) := by
    rw [show m * sA 2 (val x ^ 2) = |m| * -sA 2 (val x ^ 2) by rw [m4]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [A0]) M0
  have c0 : 0 ≤ m * sA 2 (val x ^ 2) := mul_nonneg_of_nonpos_of_nonpos (by linarith only [mm, M0]) sg1
  have eP' : |val (polM b 2 (lgM b W x) (x * x)) - (m * sA 2 (val x ^ 2) + sB 2 (val x ^ 2))| ≤ (|m| * 1020 + 441) / 2 ^ 63 := by
    simp only [cM, cN] at eP; exact_mod_cast eP
  have sM : val x ^ 2 * |m| ≤ val x - 884 / 1000 * val x ^ 2 := by
    have := mul_le_mul_of_nonneg_left m6 x0.le
    linarith only [this]
  refine ⟨2 / val x ^ 2, m * sA 2 (val x ^ 2) + sB 2 (val x ^ 2), fp, fu, fz, fP, rfl, u3, u2, vz, ez, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left eP' s0).trans ?_
    rw [show val x ^ 2 * ((|m| * 1020 + 441) / 2 ^ 63) = (val x ^ 2 * |m| * 1020 + val x ^ 2 * 441) / 2 ^ 63 by ring]
    exact div_le_div_of_nonneg_right (by linarith only [sM]) (by positivity)
  · refine eP'.trans ?_
    norm_num; linarith only [m2]
  · linarith only [c0, sg2]
  · linarith only [c1, B0, m2]
  · have := mul_le_mul_of_nonneg_left (add_le_add c1 B0) s0
    refine this.trans ?_
    linarith only [sM, s0]
  · rw [show 2 / val x ^ 2 - 1 / 2 + val x ^ 2 * (m * sA 2 (val x ^ 2) + sB 2 (val x ^ 2)) =
      2 / val x ^ 2 + m * (val x ^ 2 * sA 2 (val x ^ 2)) + (-(1 / 2) + val x ^ 2 * sB 2 (val x ^ 2)) by ring]
    refine ks.trans (mul_le_mul_of_nonneg_right ?_ t0)
    push_cast
    rw [show 4 / val x = 4 * (1 / val x) by ring]; linarith only [m7]

/-- `val Z·P` against `x²·w`. -/
private theorem prodErr {x : ℝ} {p u Z P : Binary64} {T w K : ℝ} (h : Parts x p u Z P T w K) {D : ℝ}
    (hD : |val Z - x ^ 2| ≤ D) : |val Z * val P - x ^ 2 * w| ≤ (1020 * x - 46068 / 100 * x ^ 2) / 2 ^ 63 + D * w + D / 2 ^ 40 := by
  have w0 : 0 ≤ w := le_trans (by norm_num) h.w0
  rw [show val Z * val P - x ^ 2 * w = x ^ 2 * (val P - w) + (val Z - x ^ 2) * w + (val Z - x ^ 2) * (val P - w) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2)]; exact h.eP
  · rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul_of_nonneg_right hD w0
  · rw [abs_mul]
    exact (mul_le_mul hD h.eP' (abs_nonneg _) ((abs_nonneg _).trans hD)).trans (le_of_eq (by ring))

private theorem half : Fin64 (d64 wmH) ∧ val (d64 wmH) = -(1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes (w := wmH) (q := -(1 / 2)) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wmH) = _ from v]; push_cast; rfl⟩

/-- Up to 89/100. -/
private theorem near2_low (b : Bool) {x : ℝ} {p u Z P : Binary64} {T w K : ℝ} (h : Parts x p u Z P T w K) (h0 : 0 < x) (h1 : x ≤ 89 / 100)
    (hT1 : T ≤ 2 ^ 899) :
    Fin64 (ma b Z P u + d64 wmH) ∧ 2 ≤ K ∧ |val (ma b Z P u + d64 wmH)| ≤ 1 + T / 2 ^ 40 ∧
      |val p + val (ma b Z P u + d64 wmH) - K| ≤ 17 / 10 / 2 ^ 53 + T / 2 ^ 80 := by
  obtain ⟨t1, t2, t3, t4⟩ := tiny
  have s0 : 0 ≤ x ^ 2 := by positivity
  have s1 : x ^ 2 ≤ 7921 / 10000 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have T0 : 25249 / 10000 ≤ T := by rw [h.hT, le_div_iff₀ (by positivity)]; linarith only [s1]
  have y0 : 0 ≤ x ^ 2 * w := mul_nonneg s0 (le_trans (by norm_num) h.w0)
  have y1 : x ^ 2 * w ≤ 1209 / 10000 := h.yb.trans (by linarith only [h1, s0])
  have e := prodErr h h.eZ
  have e' : |val Z * val P - x ^ 2 * w| ≤ 68 / 100 / 2 ^ 53 := by
    refine e.trans ?_
    have k : (x ^ 2 / 2 ^ 53 + 1 / 2 ^ 1000) * w ≤ x ^ 2 * w / 2 ^ 53 + 1 / 2 ^ 100 * 200 := by
      rw [add_mul, show x ^ 2 / 2 ^ 53 * w = x ^ 2 * w / 2 ^ 53 by ring]
      exact add_le_add le_rfl (mul_le_mul t1 h.w1 (le_trans (by norm_num) h.w0) (by positivity))
    have k2 : 1020 * x - 46068 / 100 * x ^ 2 ≤ 5461 / 10 := by
      have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)
      linarith only [this, h1]
    generalize (x ^ 2 / 2 ^ 53 + 1 / 2 ^ 1000) * w = q at *
    generalize (1 : ℝ) / 2 ^ 1000 = η at *
    norm_num at k k2 t1 y1 s1 ⊢; linarith only [k, k2, t1, y1, s1]
  have b1 := abs_le_of_sub e'
  rw [abs_of_nonneg y0] at b1
  have b9 : (2 : ℝ) ^ 899 * 2 = 2 ^ 900 := by norm_num
  have b10 : (2 : ℝ) ^ 899 * 8 ≤ 2 ^ 1000 := by norm_num
  have bu := h.bu
  obtain ⟨f1, e1⟩ := ma_wide b h.fZ h.fP h.fu (b1.trans (by norm_num at b9 T0 hT1 ⊢; linarith only [y1, b9, T0, hT1]))
    (bu.trans (by norm_num at b9 T0 hT1 ⊢; linarith only [b9, T0, hT1]))
  have b2 := abs_add_le (val Z * val P) (val u)
  have b3 := abs_le_of_sub e1
  generalize (1 : ℝ) / 2 ^ 998 = η' at *
  have b3' : |val (ma b Z P u)| ≤ 1210 / 10000 + T / 2 ^ 47 := by
    norm_num [-abs_mul] at b1 b2 b3 bu t2 ⊢; linarith only [b1, b2, b3, bu, t2, y1, T0]
  have b4 := abs_add_le (val (ma b Z P u)) (val (d64 wmH))
  rw [half.2, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at b4
  obtain ⟨f2, -, e2⟩ := op_add f1 half.1 (by rw [half.2]; refine b4.trans ?_; norm_num at b10 T0 hT1 b3' ⊢; linarith only [b10, T0, hT1, b3'])
  rw [half.2] at e2
  have b5 := abs_le_of_sub e2
  have tk : (4 / x + 20465 / 1000) * tl 10 (x ^ 2) ≤ 1 / 100 / 2 ^ 53 := by
    obtain ⟨c0, c1⟩ := tl_le (N := 9) (t := 1 / 2 ^ 57) s0 (r := 7921 / 10000) s1 (by simp only [Nat.factorial]; norm_num)
    have r : tl 10 (x ^ 2) = tl 9 (x ^ 2) * (x ^ 2 / 400) := by
      simp only [tl, BesselI.ic, Nat.factorial]; push_cast; ring
    rw [r, show (4 / x + 20465 / 1000) * (tl 9 (x ^ 2) * (x ^ 2 / 400)) = tl 9 (x ^ 2) * ((4 * x + 20465 / 1000 * x ^ 2) / 400) by
      field_simp]
    refine (mul_le_mul c1 (show (4 * x + 20465 / 1000 * x ^ 2) / 400 ≤ 1 / 10 by linarith only [h1, s1]) (by positivity) (by positivity)).trans ?_
    norm_num
  have eK := h.eK.trans tk
  have K2 : 2 ≤ K := by have := (abs_le.1 eK).1; norm_num at this; linarith only [this, y0, T0]
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  refine ⟨f2, K2, ?_, ?_⟩
  · norm_num at b5 b4 b3' t1 ⊢; linarith only [b5, b4, b3', t1, T0]
  · rw [show val p + val (ma b Z P u + d64 wmH) - K = (val p + val u - T) + (val (ma b Z P u + d64 wmH) - (val (ma b Z P u) + -(1 / 2))) +
      (val (ma b Z P u) - (val Z * val P + val u)) + (val Z * val P - x ^ 2 * w) - (K - (T - 1 / 2 + x ^ 2 * w)) by ring]
    have a1 := abs_le.1 h.eT; have a2 := abs_le.1 e2; have a3 := abs_le.1 e1; have a4 := abs_le.1 e'; have a5 := abs_le.1 eK
    rw [abs_le]
    norm_num [-abs_mul] at a1 a2 a3 a4 a5 b1 b2 b3' b4 bu t1 t2 y1 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, b1, b2, b3', b4, bu, t1, t2, y1, T0]

/-- From 89/100 on. -/
private theorem near2_top (b : Bool) {x : ℝ} {p u Z P : Binary64} {T w K : ℝ} (h : Parts x p u Z P T w K) (h0 : 89 / 100 ≤ x) (h1 : x ≤ 1) :
    Fin64 (ma b Z P u + d64 wmH) ∧ 1 ≤ K ∧ |val (ma b Z P u + d64 wmH)| ≤ 1 ∧
      |val p + val (ma b Z P u + d64 wmH) - K| ≤ 1 / 2 ^ 53 := by
  have x0 : 0 < x := by linarith only [h0]
  have s0 : 7921 / 10000 ≤ x ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h0 2)
  have s1 : x ^ 2 ≤ 1 := pow_le_one₀ x0.le h1
  have T0 : 2 ≤ T := by rw [h.hT, le_div_iff₀ (by positivity)]; linarith only [s1]
  have T1 : T ≤ 26 / 10 := by rw [h.hT, div_le_iff₀ (by positivity)]; linarith only [s0]
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / x := ⟨_, rfl⟩
  have X1 : X ≤ 1 + 113 / 100 * (1 - x) := by
    rw [hX, div_le_iff₀ x0]
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h0)
    linarith only [this, h1]
  have wX : w ≤ 1358 / 10000 * X - 1084 / 100000 := by
    have := h.yb
    rw [show 1358 / 10000 * x - 1084 / 100000 * x ^ 2 = x ^ 2 * (1358 / 10000 * X - 1084 / 100000) by rw [hX]; field_simp] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have y0 : 79 / 10000 ≤ x ^ 2 * w := le_trans (by norm_num) (mul_le_mul s0 h.w0 (by norm_num) (by positivity))
  have y1 : x ^ 2 * w ≤ 12497 / 100000 := h.yb.trans (by
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1); linarith only [h1, this])
  have hZ : |val Z - x ^ 2| ≤ 1 / 2 ^ 54 := by
    rw [h.vZ]
    refine (rn_half 0 (by norm_num) (by rw [abs_of_pos (by positivity), zpow_zero]; exact s1)).trans (le_of_eq ?_)
    norm_num
  have e := prodErr h hZ
  have k2 : 1020 * x - 46068 / 100 * x ^ 2 ≤ 55932 / 100 - 9864 / 100 * (1 - x) := by
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)
    linarith only [this]
  have e' : |val Z * val P - x ^ 2 * w| ≤
      (55932 / 100 - 9864 / 100 * (1 - x)) / 2 ^ 63 + (1358 / 10000 * X - 1084 / 100000) / 2 ^ 54 + 1 / 2 ^ 94 := by
    refine e.trans ?_
    norm_num; linarith only [k2, wX]
  have b1 := abs_le_of_sub e'
  rw [abs_of_nonneg (a := x ^ 2 * w) (by linarith only [y0])] at b1
  have bu : |val u| ≤ 1 / 2 ^ 46 := h.bu.trans (by norm_num; linarith only [T1])
  have b2 := abs_add_le (val Z * val P) (val u)
  obtain ⟨f1, e1⟩ := ma_eighth b h.fZ h.fP h.fu (by norm_num [-abs_mul] at b1 ⊢; linarith only [b1, y1, X1, h1, h0])
    (by norm_num [-abs_mul] at b1 b2 bu ⊢; linarith only [b1, b2, bu, y1, X1, h1, h0])
  have c1 : |val (ma b Z P u) - x ^ 2 * w| ≤ 1 / 2 ^ 45 := by
    rw [show val (ma b Z P u) - x ^ 2 * w = (val (ma b Z P u) - (val Z * val P + val u)) + (val Z * val P - x ^ 2 * w) + val u by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    norm_num [-abs_mul] at e1 e' bu ⊢; linarith only [e1, e', bu, X1, h1, h0]
  have c2 : |val (ma b Z P u) + -(1 / 2)| ≤ 1 / 2 := by
    have := abs_le.1 c1
    rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, y0, y1]
  have f2 := add_fin f1 half.1 (by rw [half.2]; exact c2.trans (by norm_num))
  have e2 := rn_half (-1) (by norm_num) (c2.trans (by norm_num))
  have v2 := add_val f2
  rw [half.2] at v2
  rw [← v2] at e2
  have tk : (4 / x + 20465 / 1000) * tl 10 (x ^ 2) ≤ (4 * X + 20465 / 1000) * (653 / 1000000 / 2 ^ 53) := by
    obtain ⟨c0, c1⟩ := tl_le (N := 10) (t := 653 / 1000000 / 2 ^ 53) (by positivity) s1 (by simp only [Nat.factorial]; norm_num)
    rw [show 4 / x = 4 * X by rw [hX]; ring]
    exact mul_le_mul_of_nonneg_left c1 (by rw [hX]; positivity)
  have eK := h.eK.trans tk
  refine ⟨f2, ?_, ?_, ?_⟩
  · have := (abs_le.1 eK).1; norm_num at this; linarith only [this, y0, T0, X1, h0]
  · have := abs_le_of_sub e2
    norm_num at this c2 ⊢; linarith only [this, c2]
  · rw [show val p + val (ma b Z P u + d64 wmH) - K = (val p + val u - T) + (val (ma b Z P u + d64 wmH) - (val (ma b Z P u) + -(1 / 2))) +
      (val (ma b Z P u) - (val Z * val P + val u)) + (val Z * val P - x ^ 2 * w) - (K - (T - 1 / 2 + x ^ 2 * w)) by ring]
    have a1 := abs_le.1 h.eT; have a2 := abs_le.1 e2; have a3 := abs_le.1 e1; have a4 := abs_le.1 e'; have a5 := abs_le.1 eK
    rw [abs_le]
    norm_num [-abs_mul] at a1 a2 a3 a4 a5 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, X1, h1, h0, T1]

/-- **`K₂` near 0.** -/
theorem near2_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 1 / 2 ^ 449 ≤ val x) (h1 : val x < 1) :
    Fin64 ((near2 b W x).1 + (near2 b W x).2) ∧ |val ((near2 b W x).1 + (near2 b W x).2) - kR 2 (val x)| ≤ ulp (kR 2 (val x)) := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h0
  obtain ⟨T, w, h⟩ := parts b hI fx h0 h1
  have T1 : T ≤ 2 ^ 899 := by
    rw [h.hT, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) h0 2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
    rw [div_pow, one_pow, ← pow_mul, show 449 * 2 = 898 from rfl, show (2 : ℝ) ^ 899 = 2 ^ 898 * 2 from pow_succ _ _]
    field_simp
  have bp : |val (sq2 b x).1| ≤ T * 2 := by
    have a := abs_le.1 h.eT; have c := abs_le.1 h.bu
    have p0 : 0 < T := by rw [h.hT]; positivity
    rw [abs_le]; norm_num at a c ⊢; constructor <;> linarith only [a.1, a.2, c.1, c.2, p0]
  have b10 : (2 : ℝ) ^ 899 * 8 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have b0 : (1 : ℝ) ≤ 2 ^ 899 := one_le_pow₀ (by norm_num)
  show Fin64 ((sq2 b x).1 + (ma b (x * x) (polM b 2 (lgM b W x) (x * x)) (sq2 b x).2 + d64 wmH)) ∧ _
  suffices H : ∃ (_ : Fin64 (ma b (x * x) (polM b 2 (lgM b W x) (x * x)) (sq2 b x).2 + d64 wmH)),
      |val (ma b (x * x) (polM b 2 (lgM b W x) (x * x)) (sq2 b x).2 + d64 wmH)| ≤ 1 + T ∧
      |val (sq2 b x).1 + val (ma b (x * x) (polM b 2 (lgM b W x) (x * x)) (sq2 b x).2 + d64 wmH) - kR 2 (val x)| ≤ ulp (kR 2 (val x)) / 2 by
    obtain ⟨f, l, e⟩ := H
    have fs := add_fin h.fp f ((abs_add_le _ _).trans (by linarith only [bp, l, T1, b10, b0]))
    refine ⟨fs, ?_⟩
    show |val ((sq2 b x).1 + (ma b (x * x) (polM b 2 (lgM b W x) (x * x)) (sq2 b x).2 + d64 wmH)) - _| ≤ _
    rw [add_val fs]; exact rn_one e
  have p0 : 0 < T := by rw [h.hT]; positivity
  rcases le_total (val x) (89 / 100) with c | c
  · obtain ⟨f, K2, l, e⟩ := near2_low b h x0 c T1
    refine ⟨f, l.trans (by norm_num; linarith only [p0]), e.trans ?_⟩
    have u1 := ulp_ge_pow (v := kR 2 (val x)) (E := 1) (by rw [zpow_one]; exact K2.trans (le_abs_self _))
    have u2 := ulp_ge (kR 2 (val x))
    have l2 := abs_le.1 l; have e2 := abs_le.1 e; have a := abs_le.1 h.eT; have c := abs_le.1 h.bu
    have k3 := le_abs_self (kR 2 (val x))
    norm_num at u1 u2 l2 e2 a c ⊢
    linarith only [u1, u2, l2.1, l2.2, e2.1, e2.2, a.1, a.2, c.1, c.2, k3, p0]
  · obtain ⟨f, K1, l, e⟩ := near2_top b h c h1.le
    refine ⟨f, l.trans (by linarith only [p0]), e.trans ?_⟩
    have u1 := ulp_ge_pow (v := kR 2 (val x)) (E := 0) (by rw [zpow_zero]; exact K1.trans (le_abs_self _))
    norm_num at u1 ⊢; linarith only [u1]

end

end Mathri.Special.BesselK.F64
