/-
The pole's term `T` of `Π = T - X(m/ν)`: its quotient `Y/D = √K sin φ/(Δ cos φ)`, `K = |1 - ν|(1 - m/ν)`, and the term for `ν < 1`,
`arctan(Y/D)/√K` (`telA_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.At
public import Mathri.Special.Ellint3.F64.Core
public import Mathri.Special.F64.WpDiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathri.Special.Real.EllPTau
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real

set_option exponentiation.threshold 2000

/-- `√K`. -/
def qG (b : Bool) (a P2 : Pair) : Pair := pSqrt b (pMul b a P2)

/-- `Δ cos φ`. -/
def qD (b : Bool) (V2 cn : Pair) : Pair := pMul b (pSqrt b V2) cn

/-- `T` for `ν < 1`. -/
def telA (b : Bool) (n1 P2 V2 sn cn : Pair) : Pair :=
  let g := qG b n1 P2
  pNrm (pDiv b (atP b (pMul b g sn) (qD b V2 cn)) g)

variable {A B m σ : ℝ} {a P2 V2 sn cn : Pair}

theorem qG_ok (b : Bool) (ha : Wp 0 2 252 a A) (hP : Wp (2 ^ 20) 7 201 P2 B) (A0 : 0 < A) (B0 : 0 < B) (h0 : 1 / 2 ^ 254 ≤ A * B) (h1 : A * B ≤ 2 ^ 254) :
    Wp (2 ^ 20) 3 127 (qG b a P2) √(A * B) ∧ 0 < √(A * B) := by
  have K0 := mul_pos A0 B0
  have w := (ha.mul b hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => (h.elim A0.ne' B0.ne').elim)).sqrt b K0 (by norm_num) (by norm_num) (by norm_num)
  have g0 := Real.sqrt_pos.2 K0
  refine ⟨(w.mono (by norm_num) (by norm_num) le_rfl).size (.inr ?_) ?_, g0⟩
  · rw [abs_of_pos g0]; exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) h0)
  · rw [abs_of_pos g0]; exact Real.sqrt_le_iff.2 ⟨by positivity, h1.trans (by norm_num)⟩

theorem qD_ok (b : Bool) (hV : Wp (2 * εa + 2 ^ 20 + 2 ^ 17) (9 / 8) 130 V2 (1 - m * σ)) (hc : Wp εa (5 / 4) 62 cn √(1 - σ)) (V0 : 0 < 1 - m * σ) (V1 : 1 - m * σ ≤ 1)
    (s1 : 0 < 1 - σ) (s0 : 0 ≤ σ) : Wp (2 * εa + 2 ^ 20) (9 / 8) 192 (qD b V2 cn) (√(1 - m * σ) * √(1 - σ)) ∧ 0 < √(1 - m * σ) * √(1 - σ) ∧ √(1 - m * σ) * √(1 - σ) ≤ 1 := by
  have v0 := Real.sqrt_pos.2 V0
  have c0 := Real.sqrt_pos.2 s1
  refine ⟨((hV.sqrt b V0 (by norm_num) (by norm_num) (by norm_num)).mul b hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => (h.elim v0.ne' c0.ne').elim)).mono (by norm_num) le_rfl (by norm_num), mul_pos v0 c0, ?_⟩
  exact (mul_le_of_le_one_right v0.le (Real.sqrt_le_one.2 (by linarith only [s0]))).trans (Real.sqrt_le_one.2 V1)

theorem qY_ok (b : Bool) {g : Pair} {G : ℝ} (hg : Wp (2 ^ 20) 3 127 g G) (G0 : 0 < G) (hs : Wp εa (5 / 4) 62 sn √σ) (s0 : 0 < σ) :
    Wp (εa + 2 ^ 21) (9 / 8) 189 (pMul b g sn) (G * √σ) :=
  (hg.mul b hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => (h.elim G0.ne' (Real.sqrt_pos.2 s0).ne').elim)).mono (by norm_num) le_rfl (by norm_num)

theorem atan_lo {x : ℝ} (h : 1 / 2 ^ 189 ≤ x) : 1 / 2 ^ 190 ≤ Real.arctan x := by
  have a := Real.arctan_strictMono.monotone h
  have b := le_arctan (x := 1 / 2 ^ 189) (by positivity)
  exact le_trans (le_trans (by norm_num) b) a

/-- **`T` for `ν < 1`.** -/
theorem telA_ok (b : Bool) (ha : Wp 0 2 252 a A) (hP : Wp (2 ^ 20) 7 201 P2 B) (A0 : 0 < A) (B0 : 0 < B) (h0 : 1 / 2 ^ 254 ≤ A * B) (h1 : A * B ≤ 2 ^ 254)
    (hV : Wp (2 * εa + 2 ^ 20 + 2 ^ 17) (9 / 8) 130 V2 (1 - m * σ)) (V0 : 0 < 1 - m * σ) (V1 : 1 - m * σ ≤ 1)
    (hs : Wp εa (5 / 4) 62 sn √σ) (hc : Wp εa (5 / 4) 62 cn √(1 - σ)) (s0 : 0 < σ) (s1 : 0 < 1 - σ) :
    Wp (637 / 10000 * 2 ^ 47) (9 / 8) 317 (telA b a P2 V2 sn cn) (Real.arctan (√(A * B) * √σ / (√(1 - m * σ) * √(1 - σ))) / √(A * B)) := by
  obtain ⟨hg, g0⟩ := qG_ok b ha hP A0 B0 h0 h1
  obtain ⟨hD, D0, D1⟩ := qD_ok b hV hc V0 V1 s1 s0.le
  have hY := qY_ok b hg g0 hs s0
  have Y0 := mul_pos g0 (Real.sqrt_pos.2 s0)
  unfold telA
  extract_lets g
  have w := atP_ok b (hY.mono le_rfl le_rfl (by norm_num : 189 ≤ 192)) hD Y0 D0 (D1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Yl := (hY.nz Y0.ne').2.1
  rw [abs_of_pos Y0] at Yl
  have q : 1 / 2 ^ 189 ≤ √(A * B) * √σ / (√(1 - m * σ) * √(1 - σ)) := Yl.trans ((le_div_iff₀ D0).2 (mul_le_of_le_one_right Y0.le D1))
  have L := atan_lo q
  have H : Real.arctan (√(A * B) * √σ / (√(1 - m * σ) * √(1 - σ))) ≤ 2 := by linarith only [Real.arctan_lt_pi_div_two (√(A * B) * √σ / (√(1 - m * σ) * √(1 - σ))), Real.pi_lt_four]
  generalize Real.arctan (√(A * B) * √σ / (√(1 - m * σ) * √(1 - σ))) = T at *
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) L
  obtain ⟨-, g1, g2⟩ := hg.nz g0.ne'
  rw [abs_of_pos g0] at g1 g2
  have w := w.size (n' := 190) (.inr (by rw [abs_of_pos T0]; exact L)) (by rw [abs_of_pos T0]; exact H.trans (by norm_num))
  exact ((w.div b hg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) T0.ne' g0.ne').nrm (by norm_num) (by norm_num) (by norm_num)).mono
    (by norm_num) le_rfl le_rfl

end Mathri.Special.Ellint3.F64
