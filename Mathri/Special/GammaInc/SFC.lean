/-
The certificate of a polynomial program for `a < 1` (`SCert`): the value itself, `ev q t z/2^86`, with an absolute error and with no
condition on its sign, for `|s|` and `|y|` in given ranges.
-/
module

public import Mathri.Special.GammaInc.TemKer
public import Mathri.Special.GammaInc.KernT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

def avG (Y e g : ℕ) : SL.AV := ⟨Y, 0, e, 0, g⟩

/-- A certificate for `q/2^86`: `|s| ≤ M·2^-256` within `f/8·2^-53`, `|y| ≤ Y·2^-256` within `e·2^-256` and a multiple of `2^-g`. The leading word is between `l/10^4` and
`u/10^4` in magnitude, the other one at most `v/10^4·2^-49`, and the errors come to `h/10^4·2^-53`. -/
def SCert (q : Poly) (os : List SL.Stp) (co : List ℕ) (i j : ℕ) (B : Sb) (M f Y e' g h l u v : ℕ) : Prop :=
  ∃ m k m' e E : ℕ, rndTOK ⟨2 ^ 256, 0⟩ os [avY M f, avG Y e' g] co i j m k m' e = true ∧ polyTOK os [syS, syY] co i j B 86 q E = true ∧
    m * 10000 ≤ u * 2 ^ 256 ∧ l * 2 ^ 256 ≤ k * 10000 ∧ m' * 2 ^ 49 * 10000 ≤ v * 2 ^ 256 ∧ (e + E * 2 ^ 166) * 10000 ≤ h * 2 ^ 203

private theorem avG_good {Y e g : ℕ} {y : Binary64} {y' : ℝ} (fy : Fin64 y) (y1 : |y'| * 2 ^ 256 ≤ Y) (ey : |val y - y'| ≤ (e : ℝ) / 2 ^ 256)
    (gy : ∃ k : ℤ, val y * 2 ^ g = k) : SL.AV.Good 0 (avG Y e g) y y' := by
  refine ⟨fy, ⟨?_, ?_, ?_, fun _ => gy⟩⟩
  · simp only [avG, pow_zero, mul_one]; refine le_trans (le_of_eq ?_) y1; norm_num [SL.S]
  · simp only [avG]; have := mul_nonneg (abs_nonneg y') (by norm_num [SL.S] : (0 : ℝ) ≤ SL.S); simpa using this
  · refine (mul_le_mul_of_nonneg_right ey (by norm_num [SL.S])).trans (le_of_eq ?_)
    simp only [avG, SL.S, pow_zero, mul_one]; ring

private theorem avY_good {Y f : ℕ} {y : Binary64} {y' : ℝ} (fy : Fin64 y) (y1 : |y'| * 2 ^ 256 ≤ Y) (ey : |val y - y'| ≤ (f : ℝ) / 8 / 2 ^ 53)
    (gy : ∃ k : ℤ, val y * 2 ^ 200 = k) : SL.AV.Good 0 (avY Y f) y y' := by
  refine ⟨fy, ⟨?_, ?_, ?_, fun _ => gy⟩⟩
  · simp only [avY, pow_zero, mul_one]; refine le_trans (le_of_eq ?_) y1; norm_num [SL.S]
  · simp only [avY]; have := mul_nonneg (abs_nonneg y') (by norm_num [SL.S] : (0 : ℝ) ≤ SL.S); simpa using this
  · refine (mul_le_mul_of_nonneg_right ey (by norm_num [SL.S])).trans (le_of_eq ?_)
    simp only [avY, SL.S, pow_zero, mul_one]; push_cast; ring

theorem SCert.near {q : Poly} {os : List SL.Stp} {co : List ℕ} {i j : ℕ} {B : Sb} {M f Y e' g h l u v : ℕ} (H : SCert q os co i j B M f Y e' g h l u v) {s y : Binary64}
    {t z : ℝ} (ht : |t| ≤ 2) (hz : |z| ≤ 2) (fs : Fin64 s) (fy : Fin64 y) (s1 : |(B.A + B.B * t) / B.E| * 2 ^ 256 ≤ M) (es : |val s - (B.A + B.B * t) / B.E| ≤ (f : ℝ) / 8 / 2 ^ 53)
    (gs : ∃ k : ℤ, val s * 2 ^ 200 = k) (y1 : |(B.a + B.b * z) / B.D| * 2 ^ 256 ≤ Y) (ey : |val y - (B.a + B.b * z) / B.D| ≤ (e' : ℝ) / 2 ^ 256)
    (gy : ∃ k : ℤ, val y * 2 ^ g = k) :
    let r := SL.run (SL.flat os) ([s, y] ++ co.map SL.word)
    let hi := r.getD i (SL.word 0)
    let lo := r.getD j (SL.word 0)
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (u : ℝ) / 10000 ∧ (l : ℝ) / 10000 ≤ |val hi| ∧ |val lo| ≤ (v : ℝ) / 10000 / 2 ^ 49 ∧
      |val hi + val lo - ev q t z / 2 ^ 86| ≤ (h : ℝ) / 10000 / 2 ^ 53 := by
  intro r hi lo
  obtain ⟨m, k, m', e, E, h1, h2, h3, h4, h5, h6⟩ := H
  have G : SL.Goods 0 [avY M f, avG Y e' g] [s, y] [(B.A + B.B * t) / B.E, (B.a + B.b * z) / B.D] := ⟨avY_good fs s1 es gs, avG_good fy y1 ey gy, trivial⟩
  have ok : SL.Cfg.Ok ⟨2 ^ 256, 0⟩ 0 := ⟨le_refl _, zero_le_one, by rw [zero_mul]; exact Nat.cast_nonneg _, Or.inl rfl⟩
  obtain ⟨f1, f2, b1, b2, b3, b4⟩ := kernT_near ok h1 h2 ht hz G (fun π => sys_sy π)
  have h3' : (m : ℝ) * 10000 ≤ u * 2 ^ 256 := by exact_mod_cast h3
  have h4' : (l : ℝ) * 2 ^ 256 ≤ k * 10000 := by exact_mod_cast h4
  have h5' : (m' : ℝ) * 2 ^ 49 * 10000 ≤ v * 2 ^ 256 := by exact_mod_cast h5
  have h6' : ((e : ℝ) + E * 2 ^ 166) * 10000 ≤ h * 2 ^ 203 := by exact_mod_cast h6
  refine ⟨f1, f2, b1.trans ?_, le_trans ?_ b2, b3.trans ?_, b4.trans ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact h3'
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact h4'
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h5']
  · rw [div_div, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h6' (by positivity : (0 : ℝ) ≤ 2 ^ 143)
    linarith only [this]

end Mathri.Special.GammaInc
