/-
From the core to an incomplete elliptic integral `G` at any amplitude `X`: `s·A` for `|X| < π/2` (`smF`), and
`2N·K ± s·A` beyond, `N` the multiple of `π` nearest to `X` (`bgF`), rounded once to binary32. `A` and `K` approximate
`G/|sin X|` at the reduced amplitude and `G(π/2)` within `4.6·10^-9` relatively; as `|2N·K| - |s·A|` is at least a third of
the sum, both results are within `2^-26` (`smF_spec`, `bgF_spec`).
-/
module

public import Mathri.Special.Ellint1.F32.Arg
public import Mathri.Special.Ellint1.F32.Red
public import Mathri.Pow.Spec
import Mathri.Special.F32.RndClose26
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A value within `4.6·10^-9` of `F`, relatively. -/
structure Cl (a : Binary64) (F : ℝ) : Prop where
  fin : Fin64 a
  lo : 1 ≤ F
  hi : F ≤ 21
  err : |val a - F| ≤ 46 / 10 ^ 10 * F

/-- `|X| < π/2`. -/
def smF (s A : Binary64) : Binary32 := rndF (s * A)

/-- `v`, or `-v` for a negative `c`. -/
def sgF (c v : Binary64) : Binary64 := if c < d64 0 then -v else v

/-- Beyond. -/
def bgF (X s c A K : Binary64) : Binary32 :=
  rndF (d64 0x4000000000000000 * nF X (if c < d64 0 then d64 0x3ff0000000000000 else d64 0) * K + sgF c s * A)

/-- What `G` must satisfy. -/
structure Amp (G : ℝ → ℝ) : Prop where
  shift : ∀ (n : ℤ) (r : ℝ), G (n * Real.pi + r) = 2 * n * G (Real.pi / 2) + G r
  neg : ∀ r, G (-r) = -G r
  mono : ∀ r, 0 ≤ r → r ≤ Real.pi / 2 → 0 ≤ G r ∧ G r ≤ G (Real.pi / 2)

theorem arcsin_sq_abs {r : ℝ} (h : |r| ≤ Real.pi / 2) : Real.arcsin √(Real.sin r ^ 2) = |r| := by
  have h' := abs_le.1 h
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total 0 r with r0 | r0
  · rw [abs_of_nonneg r0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi r0 (by linarith only [h'.2, Real.pi_pos])),
      Real.arcsin_sin h'.1 h'.2]
  · rw [abs_of_nonpos r0, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le r0 (by linarith only [h'.1, Real.pi_pos])),
      ← Real.sin_neg, Real.arcsin_sin (by linarith only [h'.2]) (by linarith only [h'.1])]

/-- `G` at a reduced amplitude, by its sine. -/
theorem at_sin {G : ℝ → ℝ} (hG : ∀ r, G (-r) = -G r) {r F S : ℝ} (h : |r| ≤ Real.pi / 2) (hS : Real.sin r ^ 2 = S ^ 2)
    (hF : G (Real.arcsin √(S ^ 2)) = √(S ^ 2) * F) : G r = Real.sin r * F := by
  rw [← hS, arcsin_sq_abs h, Real.sqrt_sq_eq_abs] at hF
  have h' := abs_le.1 h
  rcases le_total 0 r with r0 | r0
  · rwa [abs_of_nonneg r0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi r0 (by linarith only [h'.2, Real.pi_pos]))] at hF
  · rw [abs_of_nonpos r0, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le r0 (by linarith only [h'.1, Real.pi_pos])), hG] at hF
    linarith only [hF]

/-- The product `s·A`. -/
private theorem prod {s A : Binary64} {S F : ℝ} (fs : Fin64 s) (hs : |val s - S| ≤ 1 / 2 ^ 42 * |S|) (S1 : |S| ≤ 1)
    (hA : Cl A F) : Fin64 (s * A) ∧ |val (s * A) - S * F| ≤ 461 / 10 ^ 11 * |S * F| + 1 / 2 ^ 200 := by
  have F0 : 0 ≤ F := by linarith only [hA.lo]
  have S0 := abs_nonneg S
  have a1 := abs_sub_abs_le_abs_sub (val s) S
  have a2 := abs_sub_abs_le_abs_sub (val A) F
  rw [abs_of_nonneg F0] at a2
  have bs : |val s| ≤ 2 := by linarith only [a1, hs, S1]
  have bA : |val A| ≤ 22 := by linarith only [a2, hA.err, hA.hi]
  obtain ⟨f, e⟩ := mul_ok fs hA.fin (by rw [abs_mul]; exact (mul_le_mul bs bA (abs_nonneg _) (by norm_num)).trans (by norm_num))
  refine ⟨f, ?_⟩
  have r := rn_err (val s * val A)
  rw [← e] at r
  have e1 : |val s * val A - S * F| ≤ (1 / 2 ^ 42 * (1 + 46 / 10 ^ 10) + 46 / 10 ^ 10) * (|S| * F) := by
    rw [show val s * val A - S * F = (val s - S) * val A + S * (val A - F) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hs (show |val A| ≤ (1 + 46 / 10 ^ 10) * F by linarith only [a2, hA.err]) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hA.err S0
    linarith only [h1, h2]
  have a3 := abs_sub_abs_le_abs_sub (val s * val A) (S * F)
  have t := mul_nonneg S0 F0
  rw [abs_mul S, abs_of_nonneg F0] at a3 ⊢
  have := abs_sub_le (val (s * A)) (val s * val A) (S * F)
  linarith only [this, r, e1, a3, t]

/-- **`|X| < π/2`.** -/
theorem smF_spec {G : ℝ → ℝ} (hG : ∀ r, G (-r) = -G r) {s c A : Binary64} {X F : ℝ} (h : SC s c X) (hX : |X| ≤ Real.pi / 2)
    (hF : G (Real.arcsin √(Real.sin X ^ 2)) = √(Real.sin X ^ 2) * F) (hA : Cl A F) : Pow.Close32 (smF s A) (G X) 0 := by
  obtain ⟨f, e⟩ := prod h.fs h.es (Real.abs_sin_le_one X) hA
  refine rnd_close26 f ?_
  rw [at_sin hG hX rfl hF]
  have := abs_nonneg (Real.sin X * F)
  linarith only [e, this, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 152 by norm_num]

/-- **Beyond.** -/
theorem bgF_spec {G : ℝ → ℝ} (hG : Amp G) {X s c A K : Binary64} {F Fk : ℝ} (fX : Fin64 X) (h : SC s c (val X))
    (hX : Real.pi / 2 < |val X|) (hX2 : |val X| ≤ 2 ^ 128)
    (hF : G (Real.arcsin √(Real.sin (val X) ^ 2)) = √(Real.sin (val X) ^ 2) * F) (hA : Cl A F)
    (hFk : G (Real.pi / 2) = Fk) (hK : Cl K Fk) : Pow.Close32 (bgF X s c A K) (G (val X)) 0 := by
  obtain ⟨n, r, hr, hr2, neg, pos⟩ := red_real (val X)
  have hp := Real.pi_pos
  obtain ⟨f0, e0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨f1, e1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨f2, e2⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  have e0' : val (d64 0) = 0 := by exact_mod_cast e0
  have e1' : val (d64 0x3ff0000000000000) = 1 := by exact_mod_cast e1
  have e2' : val (d64 0x4000000000000000) = 2 := by exact_mod_cast e2
  have n0 : n ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero, zero_mul, zero_add] at hr
    rw [hr] at hX; exact absurd hr2 (not_le.2 hX)
  have hn : |val X / Real.pi - n| ≤ 1 / 2 := by
    rw [hr, show (n * Real.pi + r) / Real.pi - n = r / Real.pi by field_simp; ring, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hr2]
  have hc := abs_ap h.fc h.ec h.lc (Real.abs_cos_le_one _)
  have cc : (c < d64 0 ↔ Real.cos (val X) < 0) ∧ Real.cos (val X) ≠ 0 := by
    have : Real.cos (val X) ≠ 0 := fun h0 => by have := h.lc; rw [h0, abs_zero] at this; norm_num at this
    refine ⟨?_, this⟩
    rw [lt_iff h.fc f0, e0']
    rcases lt_or_gt_of_ne this with t | t
    · exact ⟨fun _ => t, fun _ => (hc.2 t).2⟩
    · exact ⟨fun u => absurd (hc.1 t).2 (not_lt.2 u.le), fun u => absurd t (not_lt.2 u.le)⟩
  -- the parity, the sign
  obtain ⟨p, P, hpe, fp, vp, hP, S, hS, hS2, fS, eS⟩ : ∃ (p : Binary64) (P : ℤ),
      (if c < d64 0 then d64 0x3ff0000000000000 else d64 0) = p ∧ Fin64 p ∧ val p = P ∧ P = n % 2 ∧
        ∃ S : ℝ, S = Real.sin r ∧ Real.sin r ^ 2 = Real.sin (val X) ^ 2 ∧ Fin64 (sgF c s) ∧ |val (sgF c s) - S| ≤ 1 / 2 ^ 42 * |S| := by
    unfold sgF
    by_cases t : c < d64 0
    · obtain ⟨a, b⟩ := neg (cc.1.1 t)
      refine ⟨_, 1, ite_eq_left t, f1, by rw [e1']; norm_num, a.symm, _, rfl, by rw [b, neg_sq], ?_⟩
      rw [ite_eq_left t, b, val_neg h.fs]
      refine ⟨neg_fin h.fs, ?_⟩
      rw [show -val s - -Real.sin (val X) = -(val s - Real.sin (val X)) by ring, abs_neg, abs_neg]; exact h.es
    · obtain ⟨a, b⟩ := pos (lt_of_le_of_ne (not_lt.1 (mt cc.1.2 t)) cc.2.symm)
      refine ⟨_, 0, ite_eq_right t, f0, by rw [e0']; norm_num, a.symm, _, rfl, by rw [b], ?_⟩
      rw [ite_eq_right t, b]; exact ⟨h.fs, h.es⟩
  obtain ⟨fN, eN⟩ := nF_spec fX hX2 hn n0 fp vp hP
  unfold bgF
  rw [hpe]
  set N := nF X p
  have S1 : |S| ≤ 1 := by rw [hS]; exact Real.abs_sin_le_one r
  obtain ⟨fg, eg⟩ := prod fS eS S1 hA
  set g := sgF c s * A
  -- the value
  have Gr := at_sin hG.neg hr2 hS2 hF
  rw [← hS] at Gr
  have V : G (val X) = 2 * n * Fk + S * F := by rw [hr, hG.shift, hFk, Gr]
  have a0 : |S * F| ≤ Fk := by
    rw [← Gr, ← hFk]
    rcases le_total 0 r with r0 | r0
    · have := hG.mono r r0 ((le_abs_self r).trans hr2)
      rw [abs_of_nonneg this.1]; exact this.2
    · have := hG.mono (-r) (by linarith only [r0]) ((neg_le_abs r).trans hr2)
      rw [hG.neg] at this
      rw [abs_of_nonpos (by linarith only [this.1])]; exact this.2
  have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  have n128 : |(n : ℝ)| ≤ 2 ^ 128 := by
    have h1 := abs_sub_abs_le_abs_sub (n : ℝ) (val X / Real.pi)
    rw [abs_sub_comm] at h1
    have h2 : |val X / Real.pi| ≤ 2 ^ 128 / 3 := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div₀ (by positivity) hX2 (by norm_num) Real.pi_gt_three.le
    have : (2 : ℝ) ^ 128 / 3 + 1 / 2 ≤ 2 ^ 128 := by norm_num
    linarith only [h1, h2, hn, this]
  have K1 := hK.lo
  have K0 : 0 ≤ Fk := by linarith only [K1]
  have K21 := hK.hi
  set Q := |(n : ℝ)| * Fk with hQ
  have Q1 : Fk ≤ Q := le_mul_of_one_le_left K0 n1
  have Qb : Q ≤ 2 ^ 128 * 21 := mul_le_mul n128 K21 K0 (by positivity)
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 200 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h =>
    h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have cb : (2 : ℝ) ^ 128 * 21 * 8 ≤ 2 ^ 200 := by norm_num
  have aN := abs_sub_abs_le_abs_sub (val N) n
  have aK := abs_sub_abs_le_abs_sub (val K) Fk
  rw [abs_of_nonneg K0] at aK
  -- 2N
  have t2 : |2 * val N| = 2 * |val N| := by rw [abs_mul, abs_two]
  have g1 : Fin64 (d64 0x4000000000000000 * N) := mul_fin f2 fN (big _ (by
    rw [e2', t2]; linarith only [aN, eN, n128, cb, show (0 : ℝ) < 2 ^ 128 by positivity]))
  have v1 := mul_val g1
  rw [e2'] at v1
  have r1 := rn_err (2 * val N)
  rw [← v1, t2] at r1
  set M := d64 0x4000000000000000 * N
  have eM : |val M - 2 * n| ≤ 1 / 2 ^ 34 * |(n : ℝ)| := by
    have h1 : |2 * val N - 2 * n| = 2 * |val N - n| := by rw [← mul_sub, abs_mul, abs_two]
    have := abs_sub_le (val M) (2 * val N) (2 * n)
    linarith only [this, h1, r1, eN, aN, n1, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 by norm_num]
  -- times K
  have e3 : |val M * val K - 2 * n * Fk| ≤ 926 / 10 ^ 11 * Q := by
    rw [show val M * val K - 2 * n * Fk = (val M - 2 * n) * val K + 2 * n * (val K - Fk) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (2 * (n : ℝ)), abs_mul 2, abs_two]
    have h1 := mul_le_mul eM (show |val K| ≤ (1 + 46 / 10 ^ 10) * Fk by linarith only [aK, hK.err]) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hK.err (by positivity : 0 ≤ 2 * |(n : ℝ)|)
    have h3 : 0 ≤ Q := by positivity
    have h4 : 1 / 2 ^ 34 * |(n : ℝ)| * ((1 + 46 / 10 ^ 10) * Fk) = 1 / 2 ^ 34 * (1 + 46 / 10 ^ 10) * Q := by rw [hQ]; ring
    have h5 : 2 * |(n : ℝ)| * (46 / 10 ^ 10 * Fk) = 92 / 10 ^ 10 * Q := by rw [hQ]; ring
    rw [h4] at h1
    rw [h5] at h2
    linarith only [h1, h2, h3]
  have Qn : |2 * (n : ℝ) * Fk| = 2 * Q := by rw [abs_mul, abs_mul, abs_two, abs_of_nonneg K0, hQ]; ring
  have a3 := abs_sub_abs_le_abs_sub (val M * val K) (2 * n * Fk)
  rw [Qn] at a3
  have g3 : Fin64 (M * K) := mul_fin g1 hK.fin (big _ (by linarith only [a3, e3, Qb, cb, Q1, K1]))
  have r3 := rn_err (val M * val K)
  rw [← mul_val g3] at r3
  have a4 := abs_sub_abs_le_abs_sub (val g) (S * F)
  have c200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
  have e4 : |val (M * K) + val g - (2 * n * Fk + S * F)| ≤ 9261 / 10 ^ 12 * Q + 461 / 10 ^ 11 * |S * F| + 1 / 2 ^ 59 := by
    rw [show val (M * K) + val g - (2 * n * Fk + S * F) = (val (M * K) - val M * val K) + (val M * val K - 2 * n * Fk) + (val g - S * F) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [r3, e3, eg, a3, c200, Q1, K1]
  have a5 := abs_sub_abs_le_abs_sub (val (M * K) + val g) (2 * n * Fk + S * F)
  have a6 := abs_add_le (2 * n * Fk) (S * F)
  rw [Qn] at a6
  have g5 : Fin64 (M * K + g) := add_fin g3 fg (big _ (by linarith only [a5, e4, a6, a0, Qb, cb, Q1, K1]))
  have r5 := rn_err (val (M * K) + val g)
  rw [← add_val g5] at r5
  refine rnd_close26 g5 ?_
  rw [V]
  have low : 2 * Q - |S * F| ≤ |2 * n * Fk + S * F| := by
    have := abs_sub_abs_le_abs_sub (2 * n * Fk) (-(S * F))
    rw [Qn, abs_neg, sub_neg_eq_add] at this; exact this
  have := abs_sub_le (val (M * K + g)) (val (M * K) + val g) (2 * n * Fk + S * F)
  linarith only [this, r5, e4, a5, a6, low, a0, Q1, K1, c200, show (0 : ℝ) < 1 / 2 ^ 152 by positivity]

end Mathri.Special.Ellint1.F32
