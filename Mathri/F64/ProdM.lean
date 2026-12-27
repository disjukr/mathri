/-
What a program with FMA and its FMA-free variant share in any rounding mode, besides `x·y + z`
(`Mathri.F64.maM`): the exact error of a product, by an FMA or by Dekker's product (`peM`, `peIR`), and bounds
of `maM` by its own operands (`maM_err`).
-/
module

public import Mathri.F64.MulAddM
public import Mathri.F64.TwoProdM
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## `x·y + z` -/

/-- **`maM` against `ab + c`**: an ulp of it, and without FMA an ulp of `ab` more. -/
theorem maM_err (m : Mode) (f : Bool) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hs : 4 * (A * B) + C ≤ 2 ^ 63) :
    Fin64 (maM m f a b c) ∧
      |val (maM m f a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 52 * |val a * val b + val c| + 1001 / 1000 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 1000 ∧
      |val (maM m f a b c)| ≤ 2 * (A * B + C) + 1 := by
  have hq := pm hA hB
  have q0 := (abs_nonneg _).trans hq
  have c0 := (abs_nonneg _).trans hC
  have h0 : 8 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hz := (abs_add_le (val a * val b) (val c)).trans (add_le_add hq hC)
  have p0 := abs_nonneg (val a * val b)
  cases f with
  | true =>
    obtain ⟨g, e, k⟩ := rm_fma m fa fb fc hA hB hC (hAB := by
      have : (2 : ℝ) ^ 63 ≤ 2 ^ 64 := by norm_num
      linarith only [hs, q0, this])
    rw [u0] at e
    refine ⟨g, ?_, k⟩
    change |val (ExecFloat.Binary.fma a b c m) - _| ≤ _
    have n0 : 0 ≤ η := by unfold η; positivity
    generalize η = n at *
    generalize (1 : ℝ) / 2 ^ 1000 = n' at *
    linarith only [e, h0, p0, n0]
  | false =>
    obtain ⟨f1, e1, -⟩ := rm_mul m fa fb hA hB (by
      have : (2 : ℝ) ^ 63 ≤ 2 ^ 64 := by norm_num
      linarith only [hs, q0, c0, this])
    rw [u0] at e1
    have k1 := abs_le_of_sub e1
    have b1 : |val (ExecFloat.Binary.mul a b m)| ≤ 101 / 100 * (A * B) + 1 / 100 := by
      generalize η = n at *
      generalize (1 : ℝ) / 2 ^ 1000 = n' at *
      linarith only [k1, hq, q0, h0, small]
    obtain ⟨g, e, -⟩ := rm_add m f1 fc b1 hC (by
      have : (2 : ℝ) ^ 63 + 1 ≤ 2 ^ 64 := by norm_num
      linarith only [hs, q0, c0, this])
    rw [u0] at e
    have t1 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul a b m) + val c) (val a * val b + val c)
    have t2 := abs_sub_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m))
      (val (ExecFloat.Binary.mul a b m) + val c) (val a * val b + val c)
    rw [show val (ExecFloat.Binary.mul a b m) + val c - (val a * val b + val c) =
      val (ExecFloat.Binary.mul a b m) - val a * val b by ring] at t1 t2
    have e' : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m) - (val a * val b + val c)| ≤
        1 / 2 ^ 52 * |val a * val b + val c| + 1001 / 1000 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 1000 := by
      have n0 : 0 ≤ η := by unfold η; positivity
      generalize η = n at *
      generalize (1 : ℝ) / 2 ^ 1000 = n' at *
      linarith only [t1, t2, e, e1, p0, h0, n0]
    refine ⟨g, e', ?_⟩
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m)| ≤ _
    have k2 := abs_le_of_sub e'
    generalize (1 : ℝ) / 2 ^ 1000 = n' at *
    linarith only [k2, hz, hq, q0, c0, small]

/-! ## The error of a product -/

/-- `ab - p` for `p` the product `ab` rounded in the mode `m`, exactly, with FMA or without. -/
def peM (m : Mode) (f : Bool) (a b p : Binary64) : Binary64 :=
  if f then ExecFloat.Binary.fma a b (-p) m else dkPM m a b p

/-- The program. -/
def peIR {Γ : List Ty} (f : Bool) (a b p : Exp Γ .f64) : Exp Γ .f64 :=
  match f with
  | true => .fma64 a b (.neg64 p)
  | false => dkPCall a b p

theorem peIR_evalM {Γ : List Ty} (m : Mode) (f : Bool) (a b p : Exp Γ .f64) (rd : ℕ → Binary32)
    (ρ : Env Γ) : (peIR f a b p).evalM m rd ρ =
      peM m f (a.evalM m rd ρ) (b.evalM m rd ρ) (p.evalM m rd ρ) := by
  cases f
  · exact dkPCall_evalM m a b p rd ρ
  · rfl

/-- **The error of the product, exactly**, for factors that are `0` or in `[2^-484, 2^500]`. -/
theorem peM_spec (m : Mode) (f : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : val b = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ Fin64 (peM m f a b (ExecFloat.Binary.mul a b m)) ∧
      val (peM m f a b (ExecFloat.Binary.mul a b m)) =
        val a * val b - val (ExecFloat.Binary.mul a b m) := by
  cases f with
  | false => exact dkPM_spec m fa fb ha0 ha1 hb0 hb1
  | true =>
    have hp : |val a * val b| ≤ 2 ^ (1000 : ℤ) := by
      refine (pm ha1 hb1).trans (le_of_eq ?_)
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have big : 4 * (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have one : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at hp big one
    obtain ⟨fp, vp⟩ := mulM_spec m fa fb (by linarith only [hp, big, one])
    have g : OnGrid (val a * val b + val (-ExecFloat.Binary.mul a b m)) := by
      rw [val_neg fp, vp, ← sub_eq_add_neg]
      rcases ha0 with h0 | h1
      · rw [h0, zero_mul, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
      rcases hb0 with h0 | h2
      · rw [h0, mul_zero, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
      have := onGrid_neg (mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) (Ea := -484) (Eb := -484)
        h1 h2 (by norm_num))
      rwa [neg_sub] at this
    have ep := roundAtM_err m (val a * val b)
    rw [← vp] at ep
    have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    have h0 : 2 * η ≤ 1 := by norm_num [η]
    rw [u0] at ep
    have ep' : |val a * val b + val (-ExecFloat.Binary.mul a b m)| ≤ 2 ^ (1023 : ℤ) := by
      rw [val_neg fp, ← sub_eq_add_neg, abs_sub_comm]
      generalize η = n at *
      linarith only [ep, hp, big, one, h0]
    obtain ⟨g1, v⟩ := fmaM_val m fa fb (neg_fin fp) ep'
    refine ⟨fp, g1, ?_⟩
    change val (ExecFloat.Binary.fma a b (-ExecFloat.Binary.mul a b m) m) = _
    rw [v, roundAtM_of_onGrid m g, val_neg fp]; ring

end Mathri.F64
