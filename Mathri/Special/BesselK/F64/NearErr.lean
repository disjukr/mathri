/-
The parts of the binary64 `K₀`, `K₁`, `K₂` near 0 (`Mathri.Special.BesselK.F64.Near`) with their errors: the polynomials
(`pol_spec`), `log x - gK` (`lgM_spec`), `m·A + B` (`polM_spec`) and `1/x`, `2/x²` as pairs (`rcp_spec`, `sq2_spec`).
-/
module

public import Mathri.Special.BesselK.F64.Near
import Mathri.Special.BesselK.Const
import Mathri.IR.SL.Sound
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathri.F64.Tight
import Mathri.Asinh.F64.Kernel
import Mathri.Asinh.F64.CR.NoFma.Ziv
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Finset Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wOne)

set_option exponentiation.threshold 2000

/-! ## The sums -/

theorem sm_succ (f : ℕ → ℚ) (N : ℕ) (s : ℝ) : sm f (N + 1) s = f 0 + s * sm (fun k => f (k + 1)) N s := by
  unfold sm
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  exact congrArg _ (sum_congr rfl fun k _ => by ring)

theorem sm_abs (f : ℕ → ℚ) (N : ℕ) {s : ℝ} {r c : ℚ} (h0 : 0 ≤ s) (h1 : s ≤ r) (h : ∑ k ∈ range N, |f k| * r ^ k ≤ c) : |sm f N s| ≤ c := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k _ => ?_) ((Rat.cast_le (K := ℝ)).2 h |>.trans' (le_of_eq (by push_cast; rfl))))
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 k) (abs_nonneg _)

/-- What `polA` and `polB` stand for. -/
noncomputable def sA : ℕ → ℝ → ℝ
  | 0 => sm (fun k => a0 (k + 1)) 6
  | 1 => sm a1 6
  | _ => sm (fun k => a2 (k + 1)) 9
noncomputable def sB : ℕ → ℝ → ℝ
  | 0 => sm (fun k => b0 (k + 1)) 6
  | 1 => sm b1 6
  | _ => sm (fun k => b2 (k + 1)) 9

private theorem e6_id (b : Bool) (w0 w1 w2 w3 w4 w5 : ℕ) (f : ℕ → ℚ) (x : Binary64) (X : ℝ) :
    kIdeal (if b then e6Ops else e6OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5)] [x] [X] = sm f 6 X := by
  have h : kIdeal (if b then e6Ops else e6OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5)] [x] [X] =
      ((f 5 : ℝ) * X + f 4) * (X * X * (X * X)) + (((f 3 : ℝ) * X + f 2) * (X * X) + ((f 1 : ℝ) * X + f 0)) := by cases b <;> rfl
  rw [h]; simp only [sm, sum_range_succ, sum_range_zero]; ring

private theorem e6h_id (b : Bool) (w0 w1 w2 w3 w4 w5 : ℕ) (f : ℕ → ℚ) (x : Binary64) (X : ℝ) :
    kIdeal (if b then e6hOps else e6hOpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5)] [x] [X] = sm f 6 X := by
  have h : kIdeal (if b then e6hOps else e6hOpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5)] [x] [X] =
      (((f 5 : ℝ) * X + f 4) * (X * X) + ((f 3 : ℝ) * X + f 2)) * (X * X) + (f 1 : ℝ) * X + f 0 := by cases b <;> rfl
  rw [h]; simp only [sm, sum_range_succ, sum_range_zero]; ring

private theorem e9_id (b : Bool) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ) (f : ℕ → ℚ) (x : Binary64) (X : ℝ) :
    kIdeal (if b then e9Ops else e9OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5), (w6, f 6), (w7, f 7), (w8, f 8)]
      [x] [X] = sm f 9 X := by
  have h : kIdeal (if b then e9Ops else e9OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5), (w6, f 6), (w7, f 7), (w8, f 8)]
      [x] [X] = (f 8 : ℝ) * (X * X * (X * X) * (X * X * (X * X))) + ((((f 7 : ℝ) * X + f 6) * (X * X) + ((f 5 : ℝ) * X + f 4)) * (X * X * (X * X)) +
        (((f 3 : ℝ) * X + f 2) * (X * X) + ((f 1 : ℝ) * X + f 0))) := by cases b <;> rfl
  rw [h]; simp only [sm, sum_range_succ, sum_range_zero]; ring

private theorem idA (b : Bool) {n : ℕ} (hn : n ≤ 2) (x : Binary64) (X : ℝ) : kIdeal (eOps b n) (cA n) [x] [X] = sA n X := by
  interval_cases n
  · exact e6_id b _ _ _ _ _ _ (fun k => a0 (k + 1)) x X
  · exact e6h_id b _ _ _ _ _ _ a1 x X
  · exact e9_id b _ _ _ _ _ _ _ _ _ (fun k => a2 (k + 1)) x X

private theorem idB (b : Bool) {n : ℕ} (hn : n ≤ 2) (x : Binary64) (X : ℝ) : kIdeal (eOps b n) (cB n) [x] [X] = sB n X := by
  interval_cases n
  · exact e6_id b _ _ _ _ _ _ (fun k => b0 (k + 1)) x X
  · exact e6h_id b _ _ _ _ _ _ b1 x X
  · exact e9_id b _ _ _ _ _ _ _ _ _ (fun k => b2 (k + 1)) x X

/-! ## The polynomials -/

/-- Bounds of `|A|`, `|B|` and of the errors of `polA`, `polB`, these in `2^-63`; `s ≤ rS n`. -/
def rS (n : ℕ) : ℚ := if n = 2 then 1 else 1 / 16
def mA : ℕ → ℚ
  | 0 => 2510 / 10000
  | 1 => 5040 / 10000
  | _ => 1358 / 10000
def mB : ℕ → ℚ
  | 0 => 2515 / 10000
  | 1 => 2550 / 10000
  | _ => 1092 / 10000
def eA : ℕ → ℕ
  | 0 => 780
  | 1 => 533
  | _ => 599
def eB : ℕ → ℕ
  | 0 => 781
  | 1 => 278
  | _ => 311

private def avS (n : ℕ) : SL.AV := if n = 2 then absAV (2 ^ 256) (2 ^ 202) else absAV (2 ^ 252) (2 ^ 199)

private theorem ok0 (b : Bool) : kOK (eOps b 0) (cA 0) (2 ^ 196) [avS 0] (eA 0 * 2 ^ 193) = true ∧
    kOK (eOps b 0) (cB 0) (2 ^ 196) [avS 0] (eB 0 * 2 ^ 193) = true := by cases b <;> decide +kernel
private theorem ok1 (b : Bool) : kOK (eOps b 1) (cA 1) (2 ^ 196) [avS 1] (eA 1 * 2 ^ 193) = true ∧
    kOK (eOps b 1) (cB 1) (2 ^ 196) [avS 1] (eB 1 * 2 ^ 193) = true := by cases b <;> decide +kernel
private theorem ok2 (b : Bool) : kOK (eOps b 2) (cA 2) (2 ^ 196) [avS 2] (eA 2 * 2 ^ 193) = true ∧
    kOK (eOps b 2) (cB 2) (2 ^ 195) [avS 2] (eB 2 * 2 ^ 193) = true := by cases b <;> decide +kernel

private theorem run_ok {ops : List SL.Op} {cs : List (ℕ × ℚ)} {e E : ℕ} {a : SL.AV} {z : Binary64} {Z I : ℝ}
    (h : kOK ops cs e [a] (E * 2 ^ 193) = true) (g : a.Good 1 z Z) (hI : kIdeal ops cs [z] [Z] = I) :
    Fin64 (kRun ops cs [z]) ∧ |val (kRun ops cs [z]) - I| ≤ E / 2 ^ 63 := by
  obtain ⟨f, k⟩ := kRun_spec h (xs := [z]) (Xs := [Z]) ⟨g, trivial⟩
  rw [hI] at k
  refine ⟨f, k.trans (le_of_eq ?_)⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 256 = 2 ^ 63 * 2 ^ 193 by rw [← pow_add],
    mul_div_mul_right _ _ (by positivity)]

/-- **The polynomials.** -/
theorem pol_spec (b : Bool) {n : ℕ} (hn : n ≤ 2) {z : Binary64} {s : ℝ} (fz : Fin64 z) (vz : val z = Model.roundAt fmt s) (h0 : 0 ≤ s)
    (h1 : s ≤ (rS n : ℝ)) :
    (Fin64 (polA b n z) ∧ |val (polA b n z) - sA n s| ≤ eA n / 2 ^ 63 ∧ |sA n s| ≤ mA n) ∧
      (Fin64 (polB b n z) ∧ |val (polB b n z) - sB n s| ≤ eB n / 2 ^ 63 ∧ |sB n s| ≤ mB n) := by
  have g : (avS n).Good 1 z s := by
    unfold avS
    split_ifs with h
    · simp only [rS, h, ite_true, Rat.cast_one] at h1
      refine absAV_good fz (by rw [abs_of_nonneg h0]; refine h1.trans (le_of_eq ?_); norm_num) ?_
      rw [vz]
      refine (rn_half 0 (by norm_num) (by rw [abs_of_nonneg h0, zpow_zero]; exact h1)).trans (le_of_eq ?_)
      norm_num
    · simp only [rS, h, ite_false] at h1
      push_cast at h1
      refine absAV_good fz (by rw [abs_of_nonneg h0]; refine h1.trans (le_of_eq ?_); norm_num) ?_
      rw [vz]
      refine (rn_half (-4) (by norm_num) (by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num))).trans ?_
      norm_num
  have iA := idA b hn z s
  have iB := idB b hn z s
  unfold polA polB
  interval_cases n
  · obtain ⟨u, v⟩ := ok0 b
    obtain ⟨f1, k1⟩ := run_ok u g iA
    obtain ⟨f2, k2⟩ := run_ok v g iB
    exact ⟨⟨f1, k1, sm_abs _ _ h0 h1 (by decide +kernel)⟩, f2, k2, sm_abs _ _ h0 h1 (by decide +kernel)⟩
  · obtain ⟨u, v⟩ := ok1 b
    obtain ⟨f1, k1⟩ := run_ok u g iA
    obtain ⟨f2, k2⟩ := run_ok v g iB
    exact ⟨⟨f1, k1, sm_abs _ _ h0 h1 (by decide +kernel)⟩, f2, k2, sm_abs _ _ h0 h1 (by decide +kernel)⟩
  · obtain ⟨u, v⟩ := ok2 b
    obtain ⟨f1, k1⟩ := run_ok u g iA
    obtain ⟨f2, k2⟩ := run_ok v g iB
    exact ⟨⟨f1, k1, sm_abs _ _ h0 h1 (by decide +kernel)⟩, f2, k2, sm_abs _ _ h0 h1 (by decide +kernel)⟩

/-! ## The logarithm -/

/-- `lnPair_spec` for every `X ≠ 1`. -/
theorem lnPair_near (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {X : Binary64} (fX : Fin64 X)
    (hlo : 2 ^ (-1022 : ℤ) ≤ val X) (hL : 1 / 2 ^ 53 ≤ |Real.log (val X)|) :
    Fin64 (lnPair b W X).1 ∧ Fin64 (lnPair b W X).2 ∧
      |val (lnPair b W X).1 + val (lnPair b W X).2 - Real.log (val X)| ≤ |Real.log (val X)| / 2 ^ 61 ∧
      |val (lnPair b W X).2| ≤ |Real.log (val X)| / 2 ^ 11 := by
  have hy1 := Mathri.Asinh.abs_logb2_normal fX hlo
  have hlog : Real.log (val X) = Real.logb 2 (val X) * Real.log 2 := Mathri.Real.log_eq_logb2 _
  have hΛ0 := Mathri.Real.log2_pos
  have hΛ1 := Mathri.Real.log2_lt
  have hΛ2 := Mathri.Real.log2_gt
  have hya : |Real.log (val X)| = |Real.logb 2 (val X)| * Real.log 2 := by
    rw [hlog, abs_mul, abs_of_pos hΛ0]
  have hy0 := abs_nonneg (Real.logb 2 (val X))
  have hy : 1 / 2 ^ 54 ≤ |Real.logb 2 (val X)| := by nlinarith only [hya, hL, hΛ1, hy0]
  have hℓ0 := abs_nonneg (Real.log (val X))
  cases b
  · obtain ⟨g1, g2, k1, k2, -⟩ := Mathri.Asinh.lnKerD_spec hI fX hlo
    obtain ⟨f1, f2, s, d, -⟩ := lnHeadD_spec g1 g2 k1 k2 hy hy1
    rw [← hlog] at s
    simp only [lnPair, Bool.false_eq_true, ite_false]
    refine ⟨f1, f2, s.trans ?_, d.trans ?_⟩
    · linarith only [hℓ0]
    · nlinarith only [hya, hΛ2, hy0]
  · obtain ⟨g1, g2, k1, k2, -⟩ := Mathri.Asinh.lnKer_spec hI fX hlo
    obtain ⟨f1, f2, s1, s2, s3⟩ := lnTail g1 k1 k2 hy hy1
    obtain ⟨fH, -⟩ := lnw64_spec
    rw [← hlog] at s1 s2 s3
    simp only [lnPair, ite_true]
    set h := (l64Ker W X (d64 w1024)).1
    set l := (l64Ker W X (d64 w1024)).2
    set ℓ := Real.log (val X)
    have hℓ1 : |ℓ| ≤ 1074 := by rw [hya]; nlinarith only [hy1, hΛ1, hΛ0, hy0]
    have ht := abs_add_le (val l * val (d64 wLnH)) (val (lnHead h).2)
    have fd : Fin64 (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) :=
      fma_fin g2 fH f2 (big1023 (by linarith only [ht, s2, s3, hℓ1, hℓ0]))
    have ed := rn_err (val l * val (d64 wLnH) + val (lnHead h).2)
    rw [← fma_val fd] at ed
    have tiny : (1 : ℝ) / 2 ^ 200 ≤ |ℓ| / 2 ^ 140 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hL]
    refine ⟨f1, fd, ?_, ?_⟩
    · have e := abs_add_le (val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - ℓ)
        (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - (val l * val (d64 wLnH) + val (lnHead h).2))
      rw [show val (lnHead h).1 + val l * val (d64 wLnH) + val (lnHead h).2 - ℓ +
        (val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - (val l * val (d64 wLnH) + val (lnHead h).2)) =
        val (lnHead h).1 + val (ExecFloat.Binary.fma l (d64 wLnH) (lnHead h).2) - ℓ by ring] at e
      linarith only [e, s1, s2, s3, ed, ht, tiny, hℓ0]
    · have e := abs_le_of_sub ed
      linarith only [e, s2, s3, ht, tiny, hℓ0]

end Mathri.Special.BesselK.F64
