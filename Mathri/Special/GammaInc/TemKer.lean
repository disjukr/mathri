/-
The program of Temme's polynomial on one cell against `S(1/a, x/a)/√(2π)`: what the kernel checks of a certificate (`TemCert`) and what
follows for the pair the program gives (`TemCert.near`).
-/
module

public import Mathri.Special.GammaInc.ACell
public import Mathri.Special.GammaInc.Kern2
public import Mathri.Special.GammaInc.Pair
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

/-- `2^64/√(2π)`. -/
def rt2pi : Int := 7359186146747302452

theorem rt2pi_near : |(rt2pi : ℝ) / 2 ^ 64 - 1 / √(2 * Real.pi)| ≤ 1 / 2 ^ 64 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have r0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by linarith only [p1])
  have q := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by linarith only [p1])
  have lo : (2 : ℝ) ^ 64 / 7359186146747302453 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [p1])
  have hi : √(2 * Real.pi) ≤ (2 : ℝ) ^ 64 / 7359186146747302451 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith only [p2]⟩
  have a := one_div_le_one_div_of_le r0 hi
  have b := one_div_le_one_div_of_le (by norm_num) lo
  rw [show ((rt2pi : Int) : ℝ) = 7359186146747302452 by norm_num [rt2pi], abs_le]
  norm_num at a b ⊢
  constructor <;> linarith only [a, b]

/-- The bounds of the arguments. -/
def avS : SL.AV := ⟨2 ^ 256 + 1, 0, 10 * 2 ^ 203, 0, 1074⟩
def avY (Y f : ℕ) : SL.AV := ⟨Y, 0, f * 2 ^ 200, 0, 200⟩

/-- A certificate: rounding errors for `|y| ≤ Y·2^-256` within `f/8·2^-53`, the polynomial, its range (`U ≤ u/10^4`) and the sum of the errors,
`h/10^4·2^-53`. -/
structure TemCert (K : AC) (os : List SL.Op) (co : List ℕ) (i j : ℕ) (B : Sb) (Y f h u : ℕ) : Prop where
  c : ∃ m l m' e E : ℕ, rndOK ⟨2 ^ 256, 0⟩ os [avS, avY Y f] co i j m l m' e = true ∧ polyOK os [syS, syY] co i j B 150 (pmap (rsc rt2pi) K.s) E = true ∧
    m' * 2 ^ 49 * 1000 ≤ 87 * 2 ^ 256 ∧ (e + E * 2 ^ 166 + 2 ^ 192) * 10000 ≤ h * 2 ^ 203
  r : ∃ c r : ℕ, pmag (pE (padd (pmap (rsc rt2pi) K.s) [[(c : Int)]])) ≤ r ∧ 8701 * 2 ^ 150 + 100000 * r ≤ 100000 * c ∧ 10000 * (c + r) + 2 ^ 101 ≤ u * 2 ^ 150 ∧ u ≤ 1800

theorem TemCert.near {K : AC} {os : List SL.Op} {co : List ℕ} {i j : ℕ} {B : Sb} {Y f h u : ℕ} (H : TemCert K os co i j B Y f h u) {s y : Binary64} {t l : ℝ}
    (ht : |t| ≤ 2) (hz : |wz K.α K.β K.N l| ≤ 2) (fs : Fin64 s) (fy : Fin64 y) (s1 : |(B.A + B.B * t) / B.E| ≤ 1)
    (es : |val s - (B.A + B.B * t) / B.E| ≤ 10 / 2 ^ 53) (y1 : |(B.a + B.b * wz K.α K.β K.N l) / B.D| * 2 ^ 256 ≤ Y)
    (ey : |val y - (B.a + B.b * wz K.α K.β K.N l) / B.D| ≤ (f : ℝ) / 8 / 2 ^ 53) (gy : ∃ k : ℤ, val y * 2 ^ 200 = k) :
    let r := SL.run os ([s, y] ++ co.map SL.word)
    ∃ U : ℝ, U = -(K.S t l / √(2 * Real.pi)) ∧ 87 / 1000 ≤ U ∧ U ≤ u / 10000 ∧ PNear (r.getD i (SL.word 0)) (r.getD j (SL.word 0)) (-U) ((h : ℝ) / 10000 / 2 ^ 53) := by
  intro r
  obtain ⟨⟨m, k, m', e, E, h1, h2, h3, h4⟩, ⟨c, r', h5, h6, h7, h8⟩⟩ := H
  have g : SL.Goods 0 [avS, avY Y f] [s, y] [(B.A + B.B * t) / B.E, (B.a + B.b * wz K.α K.β K.N l) / B.D] := by
    refine ⟨⟨fs, ⟨?_, ?_, ?_, fun h => absurd h (by norm_num [avS])⟩⟩, ⟨fy, ⟨?_, ?_, ?_, fun _ => gy⟩⟩, trivial⟩
    · refine (mul_le_mul_of_nonneg_right s1 (by norm_num [SL.S])).trans ?_; norm_num [avS, SL.S]
    · simp only [avS]; have := mul_nonneg (abs_nonneg ((B.A + B.B * t) / B.E : ℝ)) (by norm_num [SL.S] : (0 : ℝ) ≤ SL.S); simpa using this
    · refine (mul_le_mul_of_nonneg_right es (by norm_num [SL.S])).trans ?_; norm_num [avS, SL.S]
    · simp only [avY, pow_zero, mul_one]; refine le_trans (le_of_eq ?_) y1; norm_num [SL.S]
    · simp only [avY]; have := mul_nonneg (abs_nonneg ((B.a + B.b * wz K.α K.β K.N l) / B.D : ℝ)) (by norm_num [SL.S] : (0 : ℝ) ≤ SL.S); simpa using this
    · refine (mul_le_mul_of_nonneg_right ey (by norm_num [SL.S])).trans (le_of_eq ?_)
      simp only [avY, SL.S, pow_zero, mul_one]; push_cast; ring
  have ok : SL.Cfg.Ok ⟨2 ^ 256, 0⟩ 0 := ⟨le_refl _, zero_le_one, by rw [zero_mul]; exact Nat.cast_nonneg _, Or.inl rfl⟩
  obtain ⟨f1, f2, -, -, b3, b4⟩ := kern_near ok h1 h2 ht hz g (fun π => sys_sy π)
  have R := abs_ev_le ht hz (padd (pmap (rsc rt2pi) K.s) [[(c : Int)]])
  rw [ev_padd] at R
  rw [ev_sc] at R b4
  have e1 : ev [[(c : Int)]] t (wz K.α K.β K.N l) = c := by simp [ev, rv]
  rw [e1] at R
  have hS : K.S t l = ev K.s t (wz K.α K.β K.N l) / 2 ^ 86 := rfl
  generalize ev K.s t (wz K.α K.β K.N l) = T at *
  have RT := rt2pi_near
  have r3 : (rt2pi : ℝ) = 7359186146747302452 := by norm_num [rt2pi]
  have R' : |rt2pi * T + c| ≤ r' := R.trans (by exact_mod_cast h5)
  have h6' : (8701 : ℝ) * 2 ^ 150 + 100000 * r' ≤ 100000 * c := by exact_mod_cast h6
  have h7' : (10000 : ℝ) * (c + r') + 2 ^ 101 ≤ u * 2 ^ 150 := by exact_mod_cast h7
  have h8' : (u : ℝ) ≤ 1800 := by exact_mod_cast h8
  have h3' : (m' : ℝ) * 2 ^ 49 * 1000 ≤ 87 * 2 ^ 256 := by exact_mod_cast h3
  have h4' : ((e : ℝ) + E * 2 ^ 166 + 2 ^ 192) * 10000 ≤ h * 2 ^ 203 := by exact_mod_cast h4
  have R1 := abs_le.1 R'
  -- `P`, the certified polynomial
  have e2 : (rt2pi : ℝ) * T / 2 ^ 150 = rt2pi / 2 ^ 64 * K.S t l := by rw [hS]; ring
  have r0 : (0 : ℝ) ≤ r' := (abs_nonneg _).trans R'
  have T1 : |T / 2 ^ 86| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_one (by positivity), abs_le]
    rw [r3] at R1
    constructor <;> linarith only [R1.1, R1.2, h6', h7', h8', r0]
  have d : |rt2pi * T / 2 ^ 150 - K.S t l / √(2 * Real.pi)| ≤ 1 / 2 ^ 64 := by
    rw [e2, hS, show (rt2pi : ℝ) / 2 ^ 64 * (T / 2 ^ 86) - T / 2 ^ 86 / √(2 * Real.pi) = (rt2pi / 2 ^ 64 - 1 / √(2 * Real.pi)) * (T / 2 ^ 86) by ring, abs_mul]
    exact (mul_le_mul RT T1 (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
  generalize K.S t l / √(2 * Real.pi) = X at *
  have d1 := abs_le.1 d
  have lo1 : (8701 : ℝ) / 100000 ≤ -(rt2pi * T / 2 ^ 150) := by
    rw [← neg_div, le_div_iff₀ (by positivity)]; linarith only [R1.2, h6']
  have hi1 : -(rt2pi * T / 2 ^ 150) ≤ u / 10000 - 1 / 2 ^ 63 := by
    rw [← neg_div, div_le_iff₀ (by positivity)]
    have n : (1 : ℝ) / 2 ^ 63 * 2 ^ 150 * 10000 ≤ 2 ^ 101 := by norm_num
    linarith only [R1.1, h7', n]
  have n1 : (1 : ℝ) / 2 ^ 64 ≤ 1 / 100000 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 63 := by norm_num
  have U1 : 87 / 1000 ≤ -X := by linarith only [d1.1, lo1, n1]
  refine ⟨-X, rfl, U1, by linarith only [d1.2, d1.1, hi1, n2], f1, f2, b3.trans ?_, ?_⟩
  · rw [neg_neg, ← abs_neg, abs_of_pos (by linarith only [U1])]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left U1 (by positivity))
    rw [div_le_iff₀ (by positivity)]; linarith only [h3']
  · rw [neg_neg]
    refine (abs_sub_le _ _ _).trans ((add_le_add b4 d).trans ?_)
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    linarith only [h4']

end Mathri.Special.GammaInc
