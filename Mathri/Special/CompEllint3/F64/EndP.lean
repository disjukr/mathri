/-
The end of `Mathri.Special.CompEllint3.F64.Pair` (`cEnd`): `Π(n, k²)` from the integral `X J`, for small `n` (`end_near`), beyond the pole
(`end_pole`) and for the rest (`end_far`).
-/
module

public import Mathri.Special.CompEllint3.F64.Arg
public import Mathri.Special.CompEllint3.F64.EndF
public import Mathri.Special.Real.CelSize
import Mathri.Special.CompEllint3.F64.Init
import Mathri.Special.F64.DqDiv
import Mathri.Special.F64.RootScale
import Mathri.Special.Real.CelPi
import Mathri.Special.Real.CelFar
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wSgn)
open Mathri.Special.RootFaithful (scale_exact)

set_option exponentiation.threshold 2000

/-- What one value of `compS` satisfies. -/
def Near (ε : ℝ) (s : Scaled) (P : ℝ) : Prop :=
  ∃ (V : ℝ) (i j : ℤ), Fin64 s.v.1 ∧ Fin64 s.v.2 ∧ Fin64 s.s1 ∧ Fin64 s.s2 ∧
    -1074 ≤ i ∧ i ≤ 1 ∧ -1074 ≤ j ∧ j ≤ 0 ∧ |val s.s1| = 2 ^ i ∧ val s.s2 = 2 ^ j ∧
    1 / 2 ^ 8 ≤ V ∧ V ≤ 2 ^ 70 ∧ |val s.v.2| ≤ 1 / 2 ^ 48 * V ∧ |val s.v.1 + val s.v.2 - V| ≤ ε * V ∧ P = V * val s.s1 * val s.s2

theorem near_of {κ l ε V P : ℝ} {n : ℕ} {p : Pair} {s1 s2 : Binary64} (w : Wp κ l n p V) (hl : l ≤ 32) (hκ : κ ≤ ε * 2 ^ 100) (V0 : 1 / 2 ^ 8 ≤ V)
    (V1 : V ≤ 2 ^ 70) {i j : ℤ} (f1 : Fin64 s1) (f2 : Fin64 s2) (i0 : -1074 ≤ i) (i1 : i ≤ 1) (j0 : -1074 ≤ j) (j1 : j ≤ 0)
    (v1 : |val s1| = 2 ^ i) (v2 : val s2 = 2 ^ j) (h : P = V * val s1 * val s2) : Near ε ⟨p, s1, s2⟩ P := by
  have Vp : 0 < V := lt_of_lt_of_le (by positivity) V0
  have a := abs_of_pos Vp
  refine ⟨V, i, j, w.fh, w.fl, f1, f2, i0, i1, j0, j1, v1, v2, V0, V1, ?_, ?_, h⟩
  · refine w.ln.trans ?_
    rw [a]
    refine mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hl (by positivity)).trans ?_) Vp.le; norm_num
  · refine w.err.trans ?_
    rw [a]
    refine mul_le_mul_of_nonneg_right ?_ Vp.le
    rwa [div_le_iff₀ (by positivity)]

/-- A product of a pair with a larger error. -/
theorem _root_.Mathri.Special.F64.Wp.pmul {κ l κ' l' X X' : ℝ} {n n' : ℕ} {p q : Pair} (b : Bool) (hp : Wp κ l n p X) (hq : Wp κ' l' n' q X') (hk : κ ≤ 2 ^ 46)
    (hj : κ' ≤ 2 ^ 45) (hl : l ≤ 2 ^ 8) (hi : l' ≤ 2 ^ 8) (hn : n ≤ 470) (hm : n' ≤ 470) (hnm : n + n' ≤ 790)
    (hz : X = 0 ∨ X' = 0 → |X| ≤ 2 ^ 60 ∧ |X'| ≤ 2 ^ 60) : Wp (κ + κ' + 2 ^ 15) (9 / 8) (n + n') (pMul b p q) (X * X') :=
  (hp.rmul b hq (hk.trans (by norm_num)) (hj.trans (by norm_num)) (hl.trans (by norm_num)) (hi.trans (by norm_num)) hn hm hnm hz).nrm
    (by norm_num at hk hj ⊢; linarith only [hk, hj]) (by norm_num at hl hi ⊢; linarith only [hl, hi]) (by omega)

theorem cSel_false (p q : Pair) : cSel false p q = q := rfl
theorem cSel_true (p q : Pair) : cSel true p q = p := rfl

theorem inv27 {x : ℝ} (h : 1 / 2 ^ 27 ≤ x) : 1 / x ≤ 2 ^ 27 := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h)]
  norm_num at h ⊢; linarith only [h]

variable {k n : Binary64} {σ e : ℝ} {j : ℤ} {b : Bool} {N Y p n₁ : Pair}

theorem cEnd_pole (r j h : Binary64) (m : Pair) :
    cEnd b true true k r j h m p N n₁ Y = ⟨pDiv b (pMul b Y (pSqD b (mant k))) N, -(pow2 k * r), pow2 k * r⟩ := by
  unfold cEnd
  extract_lets x z V c
  have hV : V = pDiv b (pMul b Y (pSqD b x)) N := by
    show pDiv b (cSel true (pMul b Y (cSel true (pSqD b x) m)) Y) N = _
    rw [cSel_true, cSel_true]
  have hx : x = mant k := rfl
  have hz : z = pow2 k * r := rfl
  rw [cSel_true, ite_eq_left rfl, ite_eq_left rfl, hV, hx, hz]

theorem cEnd_far (r j h : Binary64) (m : Pair) : cEnd b true false k r j h m p N n₁ Y =
    ⟨pAd2 (pDiv b pPio2 (pSqrt b (pMul b n₁ p))) ((pDiv b (pMul b Y m) N).1 * j, (pDiv b (pMul b Y m) N).2 * j), r, d64 0x3ff0000000000000⟩ := by
  unfold cEnd
  extract_lets x z V c
  have hV : V = pDiv b (pMul b Y m) N := by
    show pDiv b (cSel true (pMul b Y (cSel false (pSqD b x) m)) Y) N = _
    rw [cSel_true, cSel_false]
  have hc : c = pDiv b pPio2 (pSqrt b (pMul b n₁ p)) := by
    show pDiv b pPio2 (pSqrt b (pMul b (cSel false (h, d64 0) n₁) p)) = _
    rw [cSel_false]
  rw [cSel_false, cSel_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, hV, hc]

theorem cEnd_near (r j h : Binary64) (m : Pair) :
    cEnd b false false k r j h m p N n₁ Y = ⟨pDiv b Y N, d64 0x3ff0000000000000, d64 0x3ff0000000000000⟩ := by
  unfold cEnd
  extract_lets x z V c
  have hV : V = pDiv b Y N := by
    show pDiv b (cSel false (pMul b Y (cSel false (pSqD b x) m)) Y) N = _
    rw [cSel_false]
  rw [cSel_false, cSel_false, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hV]

/-- `Π` for small `n`. -/
theorem end_near (k0 : 0 ≤ val k) (k1 : val k < 1) (n1 : val n < 1) (m : Pair) (r z h : Binary64) (hβ : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2))
    (hX : 1 / 2 ^ 27 ≤ √(1 - val n)) (hX2 : √(1 - val n) ≤ 3 / 2) (e1 : e ≤ 1 / 2 ^ 54) (wN : Wp (2 ^ 15) (5 / 4) 143 N (1 - val n))
    (wY : Wp (e * 2 ^ 100) (9 / 8) 83 Y ((1 - val n) * cJ 1 √(1 - val k ^ 2) √(1 - val n) 1 (√(1 - val n))⁻¹)) :
    Near (e + 1 / 2 ^ 78) (cEnd b false false k r z h m p N n₁ Y) (incP (val n) (val k ^ 2) (Real.pi / 2)) := by
  have M1 : val k ^ 2 < 1 := by have := mul_lt_mul'' k1 k1 k0 k0; rw [sq]; linarith only [this]
  obtain ⟨l, u⟩ := compPi_size (sq_nonneg (val k)) M1 n1
  rw [← compPi_lt M1 n1] at wY
  generalize incP (val n) (val k ^ 2) (Real.pi / 2) = P at *
  have X0 : 0 < 1 - val n := by linarith only [n1]
  have s0 : 0 < √(1 - val n) := Real.sqrt_pos.2 X0
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have P0 : 1 ≤ P := by
    refine le_trans ?_ l; rw [le_div_iff₀ s0]; linarith only [hX2, p3]
  have P1 : P ≤ 2 ^ 70 := by
    refine u.trans ?_
    have a := mul_le_mul (mul_le_mul (by linarith only [p4] : Real.pi / 2 ≤ 2) (inv27 hX) (by positivity) (by norm_num)) (inv27 hβ) (by positivity) (by positivity)
    rw [show Real.pi / 2 / √(1 - val n) / √(1 - val k ^ 2) = Real.pi / 2 * (1 / √(1 - val n)) * (1 / √(1 - val k ^ 2)) by ring]
    exact a.trans (by norm_num)
  have d := wY.div b wN (by norm_num at e1 ⊢; linarith only [e1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mul_pos X0 (by linarith only [P0])).ne' X0.ne'
  rw [mul_div_cancel_left₀ _ X0.ne'] at d
  obtain ⟨fo, vo⟩ := dq_one_ok
  rw [cEnd_near]
  exact near_of (i := 0) (j := 0) d (by norm_num) (by norm_num; linarith only []) (le_trans (by norm_num) P0) P1 fo fo (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [vo]; norm_num) (by rw [vo]; norm_num) (by rw [vo]; ring)

/-- The size of the integral beyond the pole. -/
theorem pole_size {P B J : ℝ} (s0 : 0 < P) (s1 : P ≤ 1) (hX : 1 / 2 ^ 27 ≤ P) (B0 : 0 < B) (hB : 1 / 2 ^ 27 ≤ B) (l : Real.pi / 2 / (P * (1 + P)) ≤ J)
    (u : J ≤ Real.pi / 2 / (P * (1 + P)) / B) : 3 / 4 ≤ J ∧ J ≤ 2 ^ 55 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  constructor
  · refine le_trans ?_ l
    have := mul_le_mul s1 (by linarith only [s1] : 1 + P ≤ 2) (by positivity) zero_le_one
    rw [le_div_iff₀ (by positivity)]; linarith only [this, p3]
  · refine u.trans ?_
    have c : 1 / (1 + P) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [s0]
    have a := mul_le_mul (mul_le_mul (mul_le_mul (by linarith only [p4] : Real.pi / 2 ≤ 2) (inv27 hX) (by positivity) (by norm_num)) c (by positivity) (by positivity))
      (inv27 hB) (by positivity) (by positivity)
    rw [show Real.pi / 2 / (P * (1 + P)) / B = Real.pi / 2 * (1 / P) * (1 / (1 + P)) * (1 / B) by field_simp]
    exact a.trans (by norm_num)

theorem pole_div {X J a H : ℝ} (X0 : X ≠ 0) (H0 : H ≠ 0) : X * J * a / (H * X) = a * J / H := by field_simp

theorem pole_eq {x E R q z N J : ℝ} (E0 : 0 < E) (R0 : 0 < R) (N0 : 0 < N) (hz : z = E * R) (hq : q = R * R) :
    -((x * E) ^ 2 / N * J) = x ^ 2 * J / (N * q) * -z * z := by
  subst hz hq
  field_simp

/-- The quotient beyond the pole, with `k = x 2^E`. -/
theorem pole_core {x Z : Binary64} {X J ν κ : ℝ} {E : ℤ} (fx : Fin64 x) (x1 : 1 ≤ val x) (x2 : val x < 2) (fz : Fin64 Z ∧ val Z = 2 ^ (E + j))
    (i0 : -1074 ≤ E + j) (i1 : E + j ≤ 0) (e1 : e ≤ 1 / 2 ^ 54) (n0 : 0 < ν) (X0 : 0 < X) (J0 : 3 / 4 ≤ J) (J1 : J ≤ 2 ^ 55)
    (H1 : 2 ≤ ν * 2 ^ (2 * j)) (H8 : ν * 2 ^ (2 * j) < 8) (wN : Wp (2 ^ 15) (5 / 4) 143 N (ν * 2 ^ (2 * j) * X))
    (wY : Wp (e * 2 ^ 100) (9 / 8) 83 Y (X * J)) (hk : κ = val x * 2 ^ E) :
    Near (e + 1 / 2 ^ 78) ⟨pDiv b (pMul b Y (pSqD b x)) N, -Z, Z⟩ (-(κ ^ 2 / ν * J)) := by
  have q0 : (0 : ℝ) < 2 ^ (2 * j) := by positivity
  have qq : (2 : ℝ) ^ (2 * j) = 2 ^ j * 2 ^ j := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have Hp : 0 < ν * 2 ^ (2 * j) := mul_pos n0 q0
  have Jp : 0 < J := by linarith only [J0]
  have wx := sq_ok b fx x1 x2
  have x3 : 1 ≤ val x ^ 2 := one_le_pow₀ x1
  have x4 : val x ^ 2 ≤ 4 := by have := pow_le_pow_left₀ (by linarith only [x1]) x2.le 2; linarith only [this]
  have xp : 0 < val x ^ 2 := by linarith only [x3]
  have w1 := wY.pmul b wx (by norm_num at e1 ⊢; linarith only [e1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h => by rcases h with h | h; exacts [absurd h (mul_pos X0 Jp).ne', absurd h xp.ne'])
  have w2 := w1.div b wN (by norm_num at e1 ⊢; linarith only [e1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
  have ev : X * J * val x ^ 2 / (ν * 2 ^ (2 * j) * X) = val x ^ 2 * J / (ν * 2 ^ (2 * j)) := by
    exact pole_div X0.ne' Hp.ne'
  rw [ev] at w2
  refine near_of (i := E + j) (j := E + j) w2 (by norm_num) (by norm_num; linarith only []) ?_ ?_ (neg_fin fz.1) fz.1 i0 (by omega) i0 i1 ?_ fz.2 ?_
  · rw [le_div_iff₀ Hp]
    have := mul_le_mul x3 J0 (by norm_num) xp.le
    linarith only [this, H8]
  · rw [div_le_iff₀ Hp]
    have := mul_le_mul x4 J1 Jp.le (by norm_num)
    norm_num at this ⊢; linarith only [this, H1]
  · rw [val_neg fz.1, abs_neg, fz.2]; exact abs_of_pos (by positivity)
  · rw [val_neg fz.1, fz.2, hk]
    exact pole_eq (by positivity) (by positivity) n0 (zpow_add₀ (by norm_num) _ _) qq

/-- `Π` beyond the pole. -/
theorem end_pole (fk : Fin64 k) (hk : 1 / 2 ^ 537 ≤ val k) (k1 : val k < 1) (n1 : 1 < val n) (S : ScOk n σ j) (m : Pair) (z h : Binary64)
    (hβ : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2)) (hX : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2 / val n)) (e1 : e ≤ 1 / 2 ^ 54)
    (wN : Wp (2 ^ 15) (5 / 4) 143 N (|val n| * 2 ^ (2 * j) * (1 - val k ^ 2 / val n)))
    (wY : Wp (e * 2 ^ 100) (9 / 8) 83 Y ((1 - val k ^ 2 / val n) * cJ 1 √(1 - val k ^ 2) √(1 - val k ^ 2 / val n) 0 (√(1 - val k ^ 2 / val n))⁻¹)) :
    Near (e + 1 / 2 ^ 78) (cEnd b true true k (cSc n).r z h m p N n₁ Y) (incP (val n) (val k ^ 2) (Real.pi / 2)) := by
  have k0 : 0 < val k := lt_of_lt_of_le (by positivity) hk
  have M0 : 0 < val k ^ 2 := pow_pos k0 2
  have M1 : val k ^ 2 < 1 := by have := mul_lt_mul'' k1 k1 k0.le k0.le; rw [sq]; linarith only [this]
  have n0 : 0 < val n := one_pos.trans n1
  have an : |val n| = val n := abs_of_pos n0
  have Mn : 0 < val k ^ 2 / val n := div_pos M0 n0
  have Mn1 : val k ^ 2 / val n < 1 := by rw [div_lt_one n0]; exact M1.trans n1
  have X0 : 0 < 1 - val k ^ 2 / val n := by linarith only [Mn1]
  have s0 : 0 < √(1 - val k ^ 2 / val n) := Real.sqrt_pos.2 X0
  have s1 : √(1 - val k ^ 2 / val n) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [Mn])
  have β0 : 0 < √(1 - val k ^ 2) := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨l, u⟩ := cJ0_size β0 (Real.sqrt_le_one.2 (by linarith only [M0])) s0
  rw [compPi_gt M0.le M1 n1]
  obtain ⟨E, E0, E1, fx, x1, x2, fs, vs, hkx⟩ := split_ok fk hk k1
  generalize cJ 1 √(1 - val k ^ 2) √(1 - val k ^ 2 / val n) 0 (√(1 - val k ^ 2 / val n))⁻¹ = J at *
  obtain ⟨H1, H8⟩ := S.high (by rw [an]; exact n1.le)
  rw [an] at H1 H8 wN
  obtain ⟨J0, J1⟩ := pole_size s0 s1 hX β0 hβ l u
  have Jp : 0 < J := by linarith only [J0]
  -- the scale
  have fz := scale_exact (m := j) fs S.r.1 S.r.2 (by rw [vs, ← zpow_add₀ (by norm_num)]; exact ⟨1, E + j, by simp, by norm_num, by have := S.j0; omega⟩)
    (by rw [vs, ← zpow_add₀ (by norm_num), abs_of_pos (by positivity)]; exact zpow_le_zpow_right₀ (by norm_num) (by have := S.j1; omega))
  rw [vs, ← zpow_add₀ (by norm_num)] at fz
  have hj0 := S.j0
  have hj1 := S.j1
  rw [cEnd_pole]
  exact pole_core fx x1 x2 fz (by omega) (by omega) e1 n0 X0 J0 J1 H1 H8 wN wY hkx

end Mathri.Special.CompEllint3.F64
