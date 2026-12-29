/-
`Π(ν, φ)` for `0 < φ ≤ 2^-26`, `1024 ≤ |ν|`, `2^-58 ≤ |ν|φ²` (`tinyO`, a pair and the power of two it is multiplied by): `sin φ·arctan(b/(Δ cos φ))/b`
for `ν < 0` (`tn_neg`), the logarithm for `0 < ν` (`tn_pos`).
-/
module

public import Mathri.Special.Ellint3.F64.TinyArg
public import Mathri.Special.Ellint3.F64.At
public import Mathri.Special.Ellint3.F64.Lg
public import Mathri.Special.Ellint3.F64.QOk
import Mathri.Special.Ellint3.F64.TinyLog
import Mathri.Special.Ellint3.F64.TinyReal
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- `Π`, to be multiplied by a power of two. -/
def tinyO (b : Bool) (W : L64Words) (k n x : Binary64) : Pair × Binary64 :=
  let x2 := x * x
  let p := tPre n x
  let V := tV b p.1 p.2.1 x2
  let Y := tY b (d64 0 < n) (tK V (tG k n x))
  let D := tD (tH k x)
  (tO b (if d64 0 < n then lgP b W D Y (tW V) else atP b Y D) Y p.2.1 x2, p.2.2)

/-- An arctangent of a large argument. -/
private theorem at_far {β E c : ℝ} (b0 : 0 < β) (E0 : 0 < E) (E1 : E ≤ 1) (c0 : 0 < c) (c1 : c ≤ 1) (h : c = 1 ∨ 2 ^ 62 ≤ β * c) :
    |arctan (β * c / E) - arctan (β / E)| ≤ 1 / 2 ^ 61 * arctan (β / E) := by
  have p := arctan_pos.2 (div_pos b0 E0)
  rcases h with rfl | h
  · rw [mul_one, sub_self, abs_zero]; positivity
  have B0 := mul_pos b0 c0
  have a : 2 ^ 62 ≤ β * c / E := h.trans (by rw [le_div_iff₀ E0]; exact mul_le_of_le_one_right B0.le E1)
  have m : β * c / E ≤ β / E := div_le_div_of_nonneg_right (mul_le_of_le_one_right b0.le c1) E0.le
  have A0 : 0 < β * c / E := div_pos B0 E0
  have i := arctan_inv_of_pos A0
  have j : arctan (β * c / E)⁻¹ ≤ 1 / 2 ^ 62 := by
    have := Mathri.Real.abs_arctan_le (β * c / E)⁻¹
    rw [abs_of_pos (inv_pos.2 A0)] at this
    refine (le_abs_self _).trans (this.trans ?_)
    rw [one_div]; exact inv_anti₀ (by positivity) a
  rw [i] at j
  have u := arctan_lt_pi_div_two (β / E)
  have v := arctan_strictMono.monotone m
  have π3 := pi_gt_three
  rw [abs_of_nonpos (by linarith only [v])]
  norm_num at j ⊢; linarith only [j, u, v, π3]

/-- **`ν < 0`.** -/
theorem tn_neg (b : Bool) (W : L64Words) {k n x : Binary64} (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hn : val n ≤ -1024)
    (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) :
    Fin64 (tinyO b W k n x).1.1 ∧ Fin64 (tinyO b W k n x).1.2 ∧ |val (tinyO b W k n x).1.1| ≤ 2 ^ 540 ∧ |val (tinyO b W k n x).1.2| ≤ 2 ^ 540 ∧
      (∃ j : ℕ, j ≤ 961 ∧ Fin64 (tinyO b W k n x).2 ∧ val (tinyO b W k n x).2 = 2 ^ (-(j : ℤ))) ∧
      |(val (tinyO b W k n x).1.1 + val (tinyO b W k n x).1.2) * val (tinyO b W k n x).2 - incP (val n) (val k ^ 2) (val x)| ≤
        3 / 10 / 2 ^ 53 * incP (val n) (val k ^ 2) (val x) := by
  have an : |val n| = -val n := abs_of_neg (by linarith only [hn])
  obtain ⟨c, c0, c1, cs, b0, -, -, Y, D, J, H⟩ := tn_pairs b fk fn fx k0 k1 (by rw [an]; linarith only [hn]) x0 x1 h
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  have i := tn_in0 m0 m1 x0 x1
  have E0 := mul_pos i.D0 i.C0
  have E1 := (tn_E m0 m1 x0 x1).2.2
  have B0 := mul_pos b0 c0
  have t := atP_ok b Y (D.mono le_rfl le_rfl (by norm_num : 1 ≤ 133)) B0 E0 (E1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have T0 := arctan_pos.2 (div_pos B0 E0)
  obtain ⟨o, eo, f1, f2, g1, g2, e⟩ := H (t.mono le_rfl (by norm_num) le_rfl) T0.ne' (by norm_num) (by norm_num) (by norm_num)
  have nn : ¬ 0 < val n := by linarith only [hn]
  have nd : ¬ d64 0 < n := by rw [lt_iff z_ok.1 fn, z_ok.2]; exact nn
  have O : tinyO b W k n x = (o, (tPre n x).2.2) := by unfold tinyO; simp only [ite_eq_right nd]; rw [eo]
  rw [O]
  refine ⟨f1, f2, g1, g2, J, ?_⟩
  rw [ite_eq_right nn, mul_one] at e
  clear eo O H J Y D t
  have q := at_far b0 E0 E1 c0 c1 cs
  have hw : val n * sin (val x) ^ 2 < 1 := by
    have := mul_nonneg (by linarith only [hn] : 0 ≤ -val n) (sq_nonneg (sin (val x))); linarith only [this]
  have hN : val k ^ 2 / val n < 1 := lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos m0 (by linarith only [hn])) one_pos
  have p := piT i (by linarith only [hn] : val n < 0).ne hN (by linarith only [hw])
  unfold tR at p
  rw [ite_eq_left (by linarith only [hn] : val n < 1)] at p
  have X := tn_X (ν := val n) m0 m1 x0 x1 (by rw [an]; linarith only [hn])
  have P0 := incP_ge i.toAng hw (abs_nonneg _) (neg_le_abs (val n))
  have S0 := i.S0
  generalize incP (val n) (val k ^ 2) (val x) = Pv at *
  generalize incX (val k ^ 2 / val n) (val k ^ 2) (val x) = Xv at *
  generalize bR (val n) (val k ^ 2) (sin (val x) ^ 2) = β at *
  generalize dl (val k ^ 2) (val x) * cos (val x) = E at *
  have P1 : 0 < sin (val x) / (1 + |val n| * sin (val x) ^ 2) := by positivity
  generalize sin (val x) / (1 + |val n| * sin (val x) ^ 2) = Z at *
  generalize (val o.1 + val o.2) * val (tPre n x).2.2 = R at *
  have T1 := arctan_pos.2 (div_pos b0 E0)
  have r : |sin (val x) * (arctan (β * c / E) / β) - sin (val x) * (arctan (β / E) / β)| ≤ 1 / 2 ^ 61 * (sin (val x) * (arctan (β / E) / β)) := by
    rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos S0, abs_of_pos b0]
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q b0.le) S0.le
    refine this.trans (le_of_eq ?_); field_simp
  have M0 : 0 < sin (val x) * (arctan (β * c / E) / β) := mul_pos S0 (div_pos T0 b0)
  rw [abs_of_pos M0] at e
  generalize sin (val x) * (arctan (β * c / E) / β) = M at *
  generalize sin (val x) * (arctan (β / E) / β) = N at *
  have e := e.trans (mul_le_mul_of_nonneg_right (show _ ≤ (28 / 100 : ℝ) / 2 ^ 53 by norm_num) M0.le)
  have e := abs_le.1 e; have r := abs_le.1 r; have X := abs_le.1 X
  rw [abs_le]
  norm_num at e r X ⊢
  constructor <;> linarith only [e.1, e.2, r.1, r.2, X.1, X.2, p, P0, P1]

/-- `E² - b² = (1 - ν sin²φ)(1 - (m/ν) sin²φ)`. -/
theorem pole_id {ν m φ : ℝ} (i : In0 m φ) (hn : 1024 ≤ ν) (h : φ ≤ 1 / 2 ^ 26) :
    (dl m φ * cos φ) ^ 2 - bR ν m (sin φ ^ 2) ^ 2 = (1 - ν * sin φ ^ 2) * (1 - m / ν * sin φ ^ 2) ∧ 0 ≤ m / ν * sin φ ^ 2 ∧ m / ν * sin φ ^ 2 ≤ 1 / 2 ^ 62 := by
  have n0 : 0 < ν := by linarith only [hn]
  have q0 : 0 ≤ m / ν := div_nonneg i.m0 n0.le
  have q1 : m / ν ≤ 1 / 1024 := by rw [div_le_iff₀ n0]; linarith only [i.m1, hn]
  have s2 : sin φ ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ i.S0.le ((sin_le i.p0).trans h) 2).trans (by norm_num)
  refine ⟨?_, by positivity, (mul_le_mul q1 s2 (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩
  have k := mul_pos (by linarith only [hn] : 0 < ν - 1) (by linarith only [q1] : 0 < 1 - m / ν)
  unfold bR
  rw [Real.sq_sqrt (by positivity), abs_of_pos k, mul_pow, i.hD, i.hC]
  field_simp; ring

/-- **The logarithm.** -/
private theorem tn_lg (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ν m φ c : ℝ} {D Y V : Pair} (i : In0 m φ) (hn : 1024 ≤ ν) (h : φ ≤ 1 / 2 ^ 26)
    (hw : 1 - ν * sin φ ^ 2 ≠ 0) (c0 : 0 < c) (c1 : c ≤ 1) (cs : c = 1 ∨ 2 ^ 62 ≤ bR ν m (sin φ ^ 2) * c) (b0 : 0 < bR ν m (sin φ ^ 2))
    (hE : 1 - 1 / 2 ^ 51 ≤ dl m φ * cos φ) (E1 : dl m φ * cos φ ≤ 1)
    (hV : Wp (2 ^ 22) 2 132 V (ν * (sin φ ^ 2 * c ^ 2))) (hY : Wp (2 ^ 42 + 2 ^ 15) (9 / 8) 133 Y (bR ν m (sin φ ^ 2) * c)) (hD : Wp 2 (9 / 8) 133 D (dl m φ * cos φ)) :
    ∃ T kt nt, Wp kt 5 nt (lgP b W D Y (tW V)) T ∧ 0 ≤ kt ∧ kt ≤ 9 / 2 * 2 ^ 42 ∧ nt ≤ 330 ∧ 0 < T ∧
      |T * c - lgR (dl m φ * cos φ) (bR ν m (sin φ ^ 2))| ≤ 1 / 2 ^ 59 * lgR (dl m φ * cos φ) (bR ν m (sin φ ^ 2)) +
        bR ν m (sin φ ^ 2) * (1 / 2 ^ 66 * (1 / |1 - ν * sin φ ^ 2|)) := by
  obtain ⟨pd, r0, r1⟩ := pole_id i hn h
  have S0 := i.S0
  obtain ⟨w, w1, Ww, dw⟩ := tW_ok hV (by have : 0 < ν := by linarith only [hn]
                                         positivity)
  clear hV
  generalize bR ν m (sin φ ^ 2) = β at *
  generalize dl m φ * cos φ = E at *
  generalize m / ν * sin φ ^ 2 = r at *
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) w1
  have E9 : 99 / 100 ≤ E := by norm_num at hE; linarith only [hE]
  have E0 : 0 < E := by linarith only [E9]
  have B0 := mul_pos b0 c0
  have W0 := abs_pos.2 hw
  have rp : 0 < 1 - r := by norm_num at r1; linarith only [r1]
  have eP : |E ^ 2 - β ^ 2| = |1 - ν * sin φ ^ 2| * (1 - r) := by rw [pd, abs_mul, abs_of_pos rp]
  have P0 : 0 < |E ^ 2 - β ^ 2| := by rw [eP]; positivity
  have Eb : E ≠ β := fun h => by rw [h, sub_self, abs_zero] at P0; exact lt_irrefl _ P0
  have EB : E ≠ β * c := by
    rcases cs with rfl | t
    · rwa [mul_one]
    · intro h; norm_num at t; linarith only [h, t, E1]
  have L0 := lgR_pos E0 b0 Eb
  have L0' := lgR_pos E0 B0 EB
  -- the logarithm's argument
  have lg : 4145 / 10000 * max E (β * c) ≤ min E (β * c) → c = 1 ∧ 4 / 10 ≤ β ∧ β ≤ 3 ∧ |E ^ 2 - β ^ 2| ≤ 415 / 1000 * ((E + β) * (E + β)) ∧ 2 * w ≤ (E + β) * (E + β) := fun t => by
    have c1' : c = 1 := by
      rcases cs with h | h
      · exact h
      · have a := (mul_le_mul_of_nonneg_left (le_max_right E (β * c)) (by norm_num : (0 : ℝ) ≤ 4145 / 10000)).trans (t.trans (min_le_left _ _))
        norm_num at h; linarith only [a, h, E1]
    subst c1'
    rw [mul_one] at t
    have b1 := (mul_le_mul_of_nonneg_left (le_max_right E β) (by norm_num : (0 : ℝ) ≤ 4145 / 10000)).trans (t.trans (min_le_left _ _))
    have b2 := (mul_le_mul_of_nonneg_left (le_max_left E β) (by norm_num : (0 : ℝ) ≤ 4145 / 10000)).trans (t.trans (min_le_right _ _))
    have g : |E - β| ≤ 415 / 1000 * (E + β) := by rw [abs_le]; constructor <;> linarith only [b1, b2]
    have e : |E ^ 2 - β ^ 2| ≤ 415 / 1000 * ((E + β) * (E + β)) := by
      rw [show E ^ 2 - β ^ 2 = (E - β) * (E + β) by ring, abs_mul, abs_of_pos (add_pos E0 b0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right g (add_pos E0 b0).le
    refine ⟨rfl, by linarith only [b2, E9], by linarith only [b1, E1], e, ?_⟩
    simp only [one_pow, mul_one] at dw
    have a : 1 ≤ (E + β) * (E + β) := by nlinarith only [b2, E9]
    have dw := abs_le.1 dw
    have k : |1 - ν * sin φ ^ 2| * (1 - 1 / 2 ^ 62) ≤ |E ^ 2 - β ^ 2| := by rw [eP]; exact mul_le_mul_of_nonneg_left (by linarith only [r1]) W0.le
    norm_num at dw k; linarith only [dw.2, k, e, a]
  have hL : 4145 / 10000 * max E (β * c) ≤ min E (β * c) → 1 / 2 ≤ Real.log ((E + β * c) * (E + β * c) / w) ∧ (E + β * c) * (E + β * c) / w ≤ 2 ^ 400 := fun t => by
    obtain ⟨rfl, b1, b2, -, e⟩ := lg t
    rw [mul_one]
    constructor
    · have a := Real.log_le_log two_pos ((le_div_iff₀ w0).2 e)
      have := log_two_gt_d9; linarith only [a, this]
    · rw [div_le_iff₀ w0]
      have a : (E + β) * (E + β) ≤ 4 * 4 := mul_le_mul (by linarith only [E1, b2]) (by linarith only [E1, b2]) (by linarith only [E0, b0]) (by norm_num)
      norm_num at w1 ⊢; linarith only [a, w1]
  rcases lgP_ok b hI hD hY Ww E0 B0 w0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL with ⟨q, hq, q1, t⟩ | ⟨g, t, -⟩
  · subst hq
    have q0 : 0 < min E (β * c) / max E (β * c) := div_pos (lt_min E0 B0) (lt_max_of_lt_left E0)
    rw [lgR_ser E0 B0 EB] at t
    generalize min E (β * c) / max E (β * c) = q at *
    have q2 : q * q ≤ 172 / 1000 := (mul_le_mul q1 q1 q0.le (by norm_num)).trans (by norm_num)
    have q4 : (q * q) ^ 2 ≤ 2959 / 100000 := (pow_le_pow_left₀ (mul_pos q0 q0).le q2 2).trans (by norm_num)
    refine ⟨_, _, _, t, by positivity, ?_, by norm_num, L0', ?_⟩
    · norm_num; linarith only [q2, q4]
    · have z : 0 ≤ β * (1 / 2 ^ 66 * (1 / |1 - ν * sin φ ^ 2|)) := by positivity
      rcases cs with rfl | cs
      · rw [mul_one, mul_one, sub_self, abs_zero]; positivity
      · refine (lg_far E0 E1 c0 c1 cs).trans ?_
        norm_num at z ⊢; linarith only [z, L0]
  · obtain ⟨rfl, b1, b2, e, e2⟩ := lg g
    simp only [one_pow, mul_one] at *
    have A0 : 0 < (E + β) * (E + β) := by positivity
    have l0 : 0 < Real.log ((E + β) * (E + β) / w) := by linarith only [(hL g).1]
    refine ⟨_, _, _, t.mono le_rfl (by norm_num) le_rfl, by positivity, ?_, by norm_num, by linarith only [l0], ?_⟩
    · rw [max_eq_right (by norm_num)]; norm_num
    · have k := lg_ratio (δ := 1 / 2 ^ 69) A0 W0 (by positivity) dw (le_trans (by norm_num) w1)
      have k2 : Real.log ((E + β) * (E + β) / |E ^ 2 - β ^ 2|) - Real.log ((E + β) * (E + β) / |1 - ν * sin φ ^ 2|) = -Real.log (1 - r) := by
        rw [eP, Real.log_div A0.ne' (mul_pos W0 rp).ne', Real.log_div A0.ne' W0.ne', Real.log_mul W0.ne' rp.ne']; ring
      have k3 : -Real.log (1 - r) ≤ 1 / 2 ^ 61 := by
        have := Real.one_sub_inv_le_log_of_pos rp
        have : (1 - r)⁻¹ ≤ 1 + 1 / 2 ^ 61 := by rw [inv_le_comm₀ rp (by norm_num)]; norm_num at r1 ⊢; linarith only [r1]
        linarith only [this, ‹1 - (1 - r)⁻¹ ≤ Real.log (1 - r)›]
      have k4 : 0 ≤ -Real.log (1 - r) := neg_nonneg.2 (Real.log_nonpos rp.le (by linarith only [r0]))
      have l1 : 1 / 3 ≤ Real.log ((E + β) * (E + β) / |E ^ 2 - β ^ 2|) := by
        have a := Real.log_le_log two_pos (show 2 ≤ (E + β) * (E + β) / |E ^ 2 - β ^ 2| by rw [le_div_iff₀ P0]; linarith only [e, A0])
        have := log_two_gt_d9; linarith only [a, this]
      unfold lgR
      have z : 1 / 2 ^ 66 * (4 / 10 * (1 / |1 - ν * sin φ ^ 2|)) ≤ β * (1 / 2 ^ 66 * (1 / |1 - ν * sin φ ^ 2|)) := by
        have := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ 1 / 2 ^ 66 * (1 / |1 - ν * sin φ ^ 2|)); linarith only [this]
      rw [show (1 : ℝ) / 2 ^ 69 / |1 - ν * sin φ ^ 2| = 1 / 2 ^ 69 * (1 / |1 - ν * sin φ ^ 2|) by ring] at k
      have u0 : 0 < 1 / |1 - ν * sin φ ^ 2| := by positivity
      generalize 1 / |1 - ν * sin φ ^ 2| = U at *
      have k := abs_le.1 k
      rw [abs_le]; norm_num at k k3 z ⊢
      constructor <;> linarith only [k.1, k.2, k2, k3, k4, z, l1, u0]

/-- **`0 < ν`.** -/
theorem tn_pos (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {k n x : Binary64} (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k)
    (k1 : val k ≤ 1) (hn : 1024 ≤ val n) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) (hw : 1 - val n * sin (val x) ^ 2 ≠ 0) :
    Fin64 (tinyO b W k n x).1.1 ∧ Fin64 (tinyO b W k n x).1.2 ∧ |val (tinyO b W k n x).1.1| ≤ 2 ^ 540 ∧ |val (tinyO b W k n x).1.2| ≤ 2 ^ 540 ∧
      (∃ j : ℕ, j ≤ 961 ∧ Fin64 (tinyO b W k n x).2 ∧ val (tinyO b W k n x).2 = 2 ^ (-(j : ℤ))) ∧
      |(val (tinyO b W k n x).1.1 + val (tinyO b W k n x).1.2) * val (tinyO b W k n x).2 - incP (val n) (val k ^ 2) (val x)| ≤
        3 / 10 / 2 ^ 53 * |incP (val n) (val k ^ 2) (val x)| + 1 / 2 ^ 58 * gG (val n) (val k ^ 2) (val x) := by
  have nn : 0 < val n := by linarith only [hn]
  have an : |val n| = val n := abs_of_pos nn
  obtain ⟨c, c0, c1, cs, b0, -, V, Y, D, J, H⟩ := tn_pairs b fk fn fx k0 k1 (by rw [an]; exact hn) x0 x1 h
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  have i := tn_in0 m0 m1 x0 x1
  obtain ⟨-, E2, E1⟩ := tn_E m0 m1 x0 x1
  obtain ⟨T, kt, nt, t, kt0, kt1, nt1, T0, q⟩ := tn_lg b hI i hn x1 hw c0 c1 cs b0 E2 E1 V Y (D.mono le_rfl le_rfl (by norm_num : 1 ≤ 133))
  obtain ⟨o, eo, f1, f2, g1, g2, e⟩ := H t T0.ne' kt0 (kt1.trans (by norm_num)) nt1
  have nd : d64 0 < n := by rw [lt_iff z_ok.1 fn, z_ok.2]; exact nn
  have O : tinyO b W k n x = (o, (tPre n x).2.2) := by unfold tinyO; simp only [ite_eq_left nd]; rw [eo]
  rw [O]
  refine ⟨f1, f2, g1, g2, J, ?_⟩
  rw [ite_eq_left nn] at e
  clear eo O H J Y D t V
  have hN : val k ^ 2 / val n < 1 := by rw [div_lt_one nn]; linarith only [m1, hn]
  have p := piT i nn.ne' hN hw
  have E0 := mul_pos i.D0 i.C0
  have ne : (dl (val k ^ 2) (val x) * cos (val x)) ^ 2 - bR (val n) (val k ^ 2) (sin (val x) ^ 2) ^ 2 ≠ 0 := by
    obtain ⟨a, r0, r1⟩ := pole_id i hn x1
    rw [a]; exact mul_ne_zero hw (by norm_num at r1; linarith only [r1])
  unfold tR at p
  rw [ite_eq_right (by linarith only [hn] : ¬ val n < 1), ite_eq_right (by linarith only [hn] : ¬ val n = 1), lgR_tL E0 b0 ne] at p
  have X := tn_X (ν := val n) m0 m1 x0 x1 (by rw [an]; exact hn)
  have S0 := i.S0
  have D0 := i.D0
  have D1 : dl (val k ^ 2) (val x) ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg m0 (sq_nonneg (sin (val x)))])
  have W0 := abs_pos.2 hw
  have L0 := lgR_pos E0 b0 (fun h => ne (by rw [h, sub_self]))
  have G1 : sin (val x) * (1 / |1 - val n * sin (val x) ^ 2|) ≤ gG (val n) (val k ^ 2) (val x) := by
    unfold gG
    rw [abs_of_pos S0, mul_one_div]
    exact div_le_div_of_nonneg_left S0.le (mul_pos W0 D0) (mul_le_of_le_one_right W0.le D1)
  have G2 : sin (val x) / (1 + |val n| * sin (val x) ^ 2) ≤ gG (val n) (val k ^ 2) (val x) := by
    refine le_trans ?_ G1
    rw [mul_one_div]
    refine div_le_div_of_nonneg_left S0.le W0 ((abs_sub _ _).trans ?_)
    rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (sin (val x)))]
  have G0 : 0 < sin (val x) * (1 / |1 - val n * sin (val x) ^ 2|) := by positivity
  generalize gG (val n) (val k ^ 2) (val x) = G at *
  generalize incP (val n) (val k ^ 2) (val x) = Pv at *
  generalize incX (val k ^ 2 / val n) (val k ^ 2) (val x) = Xv at *
  generalize bR (val n) (val k ^ 2) (sin (val x) ^ 2) = β at *
  generalize lgR (dl (val k ^ 2) (val x) * cos (val x)) β = L at *
  generalize (val o.1 + val o.2) * val (tPre n x).2.2 = R at *
  generalize 1 / |1 - val n * sin (val x) ^ 2| = U at *
  generalize sin (val x) / (1 + |val n| * sin (val x) ^ 2) = Z at *
  have r : |sin (val x) * (T / β) * c - sin (val x) * (L / β)| ≤ 1 / 2 ^ 59 * (sin (val x) * (L / β)) + 1 / 2 ^ 66 * (sin (val x) * U) := by
    rw [show sin (val x) * (T / β) * c - sin (val x) * (L / β) = sin (val x) / β * (T * c - L) by field_simp, abs_mul, abs_of_pos (div_pos S0 b0)]
    refine (mul_le_mul_of_nonneg_left q (div_pos S0 b0).le).trans (le_of_eq ?_); field_simp
  have M0 : 0 < sin (val x) * (T / β) * c := by positivity
  have N0 : 0 < sin (val x) * (L / β) := by positivity
  rw [abs_of_pos M0] at e
  have e := e.trans (mul_le_mul_of_nonneg_right (show _ ≤ (28 / 100 : ℝ) / 2 ^ 53 by norm_num at kt1 ⊢; linarith only [kt1]) M0.le)
  generalize sin (val x) * (T / β) * c = M at *
  generalize sin (val x) * (L / β) = N at *
  generalize sin (val x) * U = Q at *
  have a := le_abs_self Pv
  have a0 := abs_nonneg Pv
  have e := abs_le.1 e; have r := abs_le.1 r; have X := abs_le.1 X
  rw [abs_le]
  norm_num at e r X ⊢
  constructor <;> linarith only [e.1, e.2, r.1, r.2, X.1, X.2, p, G1, G2, G0, a, a0, N0, M0]

end Mathri.Special.Ellint3.F64
