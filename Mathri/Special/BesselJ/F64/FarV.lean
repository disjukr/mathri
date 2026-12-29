/-
The value of the binary64 Bessel functions of large arguments: the amplitude pair over the root (`ampF`, `ampF_spec`), times the pair of
the sine (`farV`), rounded once (`farV_spec`): within one ulp of any value the exact product is close to, also after the power of two.
-/
module

public import Mathri.Special.BesselJ.F64.FarAmp
import Mathri.Special.F64.ScaleBack
import Mathri.F64.Tight
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Sqrt
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(c + l)/√B`, for `y` about `1/B`. -/
def ampF (b : Bool) (B y c l : Binary64) : Binary64 × Binary64 :=
  rootP b B (ExecFloat.Binary.sqrt B) (ExecFloat.Binary.sqrt B * y) c l

/-- The errors of `√B` and of `√B·y`. -/
private theorem root_err {B y : Binary64} (fB : Fin64 B) (fy : Fin64 y) (h1 : 1 ≤ val B) (h4 : val B ≤ 4) (hy : |val y - 1 / val B| ≤ 1 / 2 ^ 52 * (1 / val B)) :
    Fin64 (ExecFloat.Binary.sqrt B) ∧ Fin64 (ExecFloat.Binary.sqrt B * y) ∧ |val (ExecFloat.Binary.sqrt B) - √(val B)| ≤ √(val B) / 2 ^ 52 ∧
      |val (ExecFloat.Binary.sqrt B * y) - 1 / √(val B)| ≤ 1 / 2 ^ 49 / √(val B) := by
  have B0 : 0 < val B := by linarith only [h1]
  have s1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 h1
  have s2 : √(val B) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [h4]⟩
  have s0 : 0 < √(val B) := by linarith only [s1]
  have ss := Real.mul_self_sqrt B0.le
  have hη : η ≤ 1 / 2 ^ 1000 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have fs := sqrt_fin fB B0.le
  have es := sqrt_err fB B0.le
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at es
  set σ := √(val B)
  set s := ExecFloat.Binary.sqrt B
  have es' : |val s - σ| ≤ σ / 2 ^ 52 := by norm_num at es hη z ⊢; linarith only [es, hη, z, s1]
  -- in units of `1/σ`
  have i : 1 / val B = 1 / σ * (1 / σ) := by rw [← ss]; field_simp
  have k0 : 0 < 1 / σ := by positivity
  have k1 : σ * (1 / σ) = 1 := mul_one_div_cancel s0.ne'
  set r := 1 / σ
  have k2 : 1 / 2 ≤ r := by rw [le_div_iff₀ s0]; linarith only [s2]
  have k3 : r ≤ 1 := by rw [div_le_one s0]; exact s1
  rw [i] at hy
  have p : |val s * val y - r| ≤ 1 / 2 ^ 50 * r := by
    rw [show val s * val y - r = (val s - σ) * (val y - r * r) + (val s - σ) * (r * r) + σ * (val y - r * r) by linear_combination r * k1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul (val s - σ) (val y - r * r), abs_mul (val s - σ) (r * r), abs_mul σ, abs_of_pos (mul_pos k0 k0), abs_of_pos s0]
    have a := mul_le_mul es' hy (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_right es' (mul_pos k0 k0).le
    have c := mul_le_mul_of_nonneg_left hy s0.le
    have e1 : σ / 2 ^ 52 * (1 / 2 ^ 52 * (r * r)) = 1 / 2 ^ 104 * r := by linear_combination (1 / 2 ^ 104 * r) * k1
    have e2 : σ / 2 ^ 52 * (r * r) = 1 / 2 ^ 52 * r := by linear_combination (1 / 2 ^ 52 * r) * k1
    have e3 : σ * (1 / 2 ^ 52 * (r * r)) = 1 / 2 ^ 52 * r := by linear_combination (1 / 2 ^ 52 * r) * k1
    rw [e1] at a; rw [e2] at b; rw [e3] at c
    norm_num at a b c ⊢; linarith only [a, b, c, k0]
  have pb := abs_le_of_sub p
  rw [abs_of_pos k0] at pb
  have T : (2 : ℝ) ^ 1 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, -, e⟩ := op_mul fs fy (by norm_num at pb T ⊢; linarith only [pb, T, k3])
  refine ⟨fs, f, es', ?_⟩
  have t := abs_add_le (val (s * y) - val s * val y) (val s * val y - r)
  rw [sub_add_sub_cancel] at t
  rw [show 1 / 2 ^ 49 / σ = 1 / 2 ^ 49 * r by rw [← mul_one_div]]
  norm_num at t e p pb z ⊢; linarith only [t, e, p, pb, k2, z]

/-- **The amplitude.** -/
theorem ampF_gen (b : Bool) {B y c l : Binary64} {V ε ν : ℝ} (P : Pr c l V ε ν) (fB : Fin64 B) (fy : Fin64 y) (h1 : 1 ≤ val B) (h4 : val B ≤ 4)
    (hy : |val y - 1 / val B| ≤ 1 / 2 ^ 52 * (1 / val B)) (hV : 1 / 64 ≤ V) (hV' : V ≤ 2) (e1 : ε ≤ 1 / 2 ^ 55) (n0 : 0 ≤ ν) (n1 : ν ≤ 1 / 2 ^ 11) :
    Pr (ampF b B y c l).1 (ampF b B y c l).2 (V / √(val B)) (ε + ν * (5 / 4 / 2 ^ 49) + 1 / 2 ^ 90) (1 / 2 ^ 8) := by
  obtain ⟨f1, f2, e2, e3⟩ := root_err fB fy h1 h4 hy
  have s1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 h1
  have s2 : √(val B) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [h4]⟩
  obtain ⟨g1, g2, g3, g4⟩ := rootP_spec b P fB f1 f2 s1 (s2.trans (by norm_num)) (Real.mul_self_sqrt (by linarith only [h1])).symm
    (le_trans (by norm_num) hV) (hV'.trans (by norm_num)) (e1.trans (by norm_num)) n0 (n1.trans (by norm_num)) le_rfl e2 e3
  have q0 : 0 ≤ V / √(val B) := div_nonneg (by linarith only [hV]) (by linarith only [s1])
  refine ⟨g1, g2, g3.trans (mul_le_mul_of_nonneg_right ?_ q0), g4.trans (mul_le_mul_of_nonneg_right ?_ q0)⟩
  · norm_num
  · norm_num at n1 ⊢; linarith only [n1]

theorem ampF_spec (b : Bool) {B y c l : Binary64} {V ε ν : ℝ} (P : Pr c l V ε ν) (fB : Fin64 B) (fy : Fin64 y) (h1 : 1 ≤ val B) (h4 : val B ≤ 4)
    (hy : |val y - 1 / val B| ≤ 1 / 2 ^ 52 * (1 / val B)) (hV : 1 / 64 ≤ V) (hV' : V ≤ 2) (e1 : ε ≤ 1 / 2 ^ 56) (n0 : 0 ≤ ν) (n1 : ν ≤ 1 / 2 ^ 12) :
    Pr (ampF b B y c l).1 (ampF b B y c l).2 (V / √(val B)) (ε + 1 / 2 ^ 60) (1 / 2 ^ 8) := by
  have s1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 h1
  obtain ⟨g1, g2, g3, g4⟩ := ampF_gen b P fB fy h1 h4 hy hV hV' (e1.trans (by norm_num)) n0 (n1.trans (by norm_num))
  refine ⟨g1, g2, g3.trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith only [hV]) (by linarith only [s1]))), g4⟩
  norm_num at n1 ⊢; linarith only [n1]

/-- The value: `(p + l)·(wh + wl)`, rounded. -/
def farV (b : Bool) (A W : Binary64 × Binary64) : Binary64 := A.1 * W.1 + mulW b A.1 A.2 W.1 W.2

/-- **The value and its scalings**: `v·2^k` rounded is within one ulp of `V·W·2^k`. -/
theorem farV_spec (b : Bool) {A W : Binary64 × Binary64} {V S ε δ : ℝ} (P : Pr A.1 A.2 V ε (1 / 2 ^ 8)) (f1 : Fin64 W.1) (f2 : Fin64 W.2)
    (hV0 : 1 / 64 ≤ V) (hV1 : V ≤ 4) (ε0 : 0 ≤ ε) (hS : 1 / 2 ^ 80 ≤ |S|) (hS1 : |S| ≤ 2)
    (h3 : |val W.1 + val W.2 - S| ≤ δ * |S|) (h4 : |val W.2| ≤ 1 / 2 ^ 6 * |S|) (δ0 : 0 ≤ δ) (h : ε + δ ≤ 26 / 2 ^ 59) :
    Fin64 (farV b A W) ∧ |val (farV b A W) - V * S| ≤ ulp (V * S) ∧
      (ε + δ ≤ 19 / 2 ^ 59 → ∀ k : ℤ, |Model.roundAt fmt (val (farV b A W) * 2 ^ k) - V * S * 2 ^ k| ≤ ulp (V * S * 2 ^ k)) := by
  have V0 : 0 < V := by linarith only [hV0]
  obtain ⟨g1, g2, g3, g4⟩ := mulW_spec b P f1 f2 hV0 hV1 le_rfl ε0 (by norm_num at h ⊢; linarith only [h, δ0]) hS hS1 h3 h4
    (by norm_num at h ⊢; linarith only [h, ε0])
  obtain ⟨fv, vv, -⟩ := op_add g1 g2 (g3.trans (by
    have T : (2 : ℝ) ^ 4 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [T]))
  have lo : (2 : ℝ) ^ (-900 : ℤ) ≤ |V * S| := by
    rw [abs_mul, abs_of_pos V0]
    exact le_trans (by norm_num) (mul_le_mul hV0 hS (by positivity) V0.le)
  have u1 := ulp_ge (V * S)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have X0 := abs_nonneg (V * S)
  unfold farV
  rw [vv]
  refine ⟨fv, faithful (g4.trans ?_), fun h' k => ?_⟩
  · refine (mul_le_mul_of_nonneg_right (show ε + δ + 5 / 2 ^ 59 ≤ 31 / 2 ^ 59 by norm_num at h ⊢; linarith only [h]) X0).trans ?_
    generalize |V * S| = X at u1 X0 ⊢
    linarith only [u1, X0]
  have g := g4.trans (mul_le_mul_of_nonneg_right (show ε + δ + 5 / 2 ^ 59 ≤ 3 / 2 ^ 56 by norm_num at h' ⊢; linarith only [h']) X0)
  rcases le_total 0 (V * S) with hs | hs
  · rw [abs_of_nonneg hs] at lo g
    exact round_back lo g
  · rw [abs_of_nonpos hs] at lo g
    have r := round_back (k := k) lo (z := -(val (A.1 * W.1) + val (mulW b A.1 A.2 W.1 W.2))) (by rw [← abs_neg]; convert g using 2; ring)
    rw [Model.roundAt_neg_nearest, neg_mul, Model.roundAt_neg_nearest, neg_mul, ulp_neg, ← abs_neg] at r
    convert r using 2; ring

end Mathri.Special.BesselJ.F64
