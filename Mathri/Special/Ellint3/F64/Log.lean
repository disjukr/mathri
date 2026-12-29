/-
The term `R(e)/d` of a halving near the pole `e = -1` of `R` (`tLog`, `tLog_ok`), with the logarithm of a pair (`lnp`):
`R(-r²) = log((1 + r)²/(1 - r²))/(2r)`, where `1 - r² = 1 + e = 2√p·p'/d` has only positive factors (`Mathri.Real.eZ_one`), `p'` the
next `p`.
-/
module

public import Mathri.Special.Ellint3.F64.Halv
public import Mathri.Special.Ellint3.F64.KT
public import Mathri.Special.Ellint3.F64.Lnp
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {k l : ℝ} {n : ℕ} {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- The bound of a relative error of a logarithm's argument. -/
private theorem log_rel {o o' ζ : ℝ} (o0 : 0 < o) (h : |o' - o| ≤ ζ * o) (hζ : ζ ≤ 1 / 2 ^ 50) : 0 < o' ∧ |Real.log o - Real.log o'| ≤ (1 + 1 / 2 ^ 40) * ζ := by
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) o0
  have a := abs_le.1 h
  have m : ζ * o ≤ 1 / 2 ^ 50 * o := mul_le_mul_of_nonneg_right hζ o0.le
  have o1 : 0 < o' := by linarith only [a.1, m, o0]
  refine ⟨o1, ?_⟩
  have u1 := Real.log_le_sub_one_of_pos (div_pos o0 o1)
  have u2 := Real.log_le_sub_one_of_pos (div_pos o1 o0)
  rw [Real.log_div o0.ne' o1.ne'] at u1
  rw [Real.log_div o1.ne' o0.ne'] at u2
  have v1 : o / o' - 1 ≤ (1 + 1 / 2 ^ 40) * ζ := by
    rw [div_sub_one o1.ne', div_le_iff₀ o1]
    have t := mul_nonneg ζ0 (show 0 ≤ (1 + 1 / 2 ^ 40) * o' - o by linarith only [a.1, m, o0])
    linarith only [t, a.1]
  have v2 : o' / o - 1 ≤ (1 + 1 / 2 ^ 40) * ζ := by
    rw [div_sub_one o0.ne', div_le_iff₀ o0]
    linarith only [a.2, mul_nonneg ζ0 o0.le]
  rw [abs_le]; constructor <;> linarith only [u1, u2, v1, v2]

/-- `log((1 + r)²/o)/r` for `r` and `o` with errors: that of `r` counts at most once. -/
private theorem log_ratio {r r' o o' η ζ Λ : ℝ} (r0 : 0 < r) (o0 : 0 < o) (hr : |r' - r| ≤ η * r) (hη : η ≤ 1 / 2 ^ 50) (ho : |o' - o| ≤ ζ * o)
    (hζ : ζ ≤ 1 / 2 ^ 50) (Λ0 : 1 / 2 ≤ Λ) (h1 : Λ ≤ Real.log ((1 + r) * (1 + r) / o)) (h2 : 2 * r ≤ Real.log ((1 + r) * (1 + r) / o)) :
    0 < r' ∧ 0 < o' ∧ |Real.log ((1 + r') * (1 + r') / o') / (2 * r') - Real.log ((1 + r) * (1 + r) / o) / (2 * r)| ≤
      (1 + 1 / 2 ^ 30) * (η + ζ * (1 / Λ)) * (Real.log ((1 + r) * (1 + r) / o) / (2 * r)) := by
  have η0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hr) r0
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ho) o0
  obtain ⟨o1, lo⟩ := log_rel o0 ho hζ
  have a := abs_le.1 hr
  have m : η * r ≤ 1 / 2 ^ 50 * r := mul_le_mul_of_nonneg_right hη r0.le
  have r1 : 0 < r' := by linarith only [a.1, m, r0]
  refine ⟨r1, o1, ?_⟩
  have p : 0 < 1 + r := by linarith only [r0]
  have p' : 0 < 1 + r' := by linarith only [r1]
  have e1 : Real.log ((1 + r') * (1 + r') / o') = 2 * Real.log (1 + r') - Real.log o' := by
    rw [Real.log_div (by positivity) o1.ne', Real.log_mul p'.ne' p'.ne']; ring
  have e : Real.log ((1 + r) * (1 + r) / o) = 2 * Real.log (1 + r) - Real.log o := by
    rw [Real.log_div (by positivity) o0.ne', Real.log_mul p.ne' p.ne']; ring
  set L := Real.log ((1 + r) * (1 + r) / o) with hL
  set M := Real.log ((1 + r') * (1 + r') / o') with hM
  have L0 : 0 < L := by linarith only [Λ0, h1]
  -- the change of `log (1 + r)`
  have u1 := Real.log_le_sub_one_of_pos (div_pos p' p)
  have u2 := Real.log_le_sub_one_of_pos (div_pos p p')
  rw [Real.log_div p'.ne' p.ne', div_sub_one p.ne', show 1 + r' - (1 + r) = r' - r by ring] at u1
  rw [Real.log_div p.ne' p'.ne', div_sub_one p'.ne', show 1 + r - (1 + r') = r - r' by ring] at u2
  have lo := abs_le.1 lo
  have key : |M * r - L * r'| ≤ η * r * L + (1 + 1 / 2 ^ 40) * ζ * r := by
    have q1 : 2 * r * ((r' - r) / (1 + r)) ≤ max 0 (r' - r) * L := by
      rcases le_total r r' with c | c
      · rw [max_eq_right (by linarith only [c])]
        have : (r' - r) / (1 + r) ≤ r' - r := div_le_self (by linarith only [c]) (by linarith only [r0])
        have := mul_le_mul_of_nonneg_left this (by linarith only [r0] : 0 ≤ 2 * r)
        have := mul_le_mul_of_nonneg_left h2 (by linarith only [c] : 0 ≤ r' - r)
        linarith only [this, ‹2 * r * ((r' - r) / (1 + r)) ≤ 2 * r * (r' - r)›]
      · rw [max_eq_left (by linarith only [c]), zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [r0]) (div_nonpos_of_nonpos_of_nonneg (by linarith only [c]) p.le)
    have q2 : 2 * r * ((r - r') / (1 + r')) ≤ max 0 (r - r') * L := by
      rcases le_total r' r with c | c
      · rw [max_eq_right (by linarith only [c])]
        have : (r - r') / (1 + r') ≤ r - r' := div_le_self (by linarith only [c]) (by linarith only [r1])
        have := mul_le_mul_of_nonneg_left this (by linarith only [r0] : 0 ≤ 2 * r)
        have := mul_le_mul_of_nonneg_left h2 (by linarith only [c] : 0 ≤ r - r')
        linarith only [this, ‹2 * r * ((r - r') / (1 + r')) ≤ 2 * r * (r - r')›]
      · rw [max_eq_left (by linarith only [c]), zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [r0]) (div_nonpos_of_nonpos_of_nonneg (by linarith only [c]) p'.le)
    have w1 := mul_le_mul_of_nonneg_left u1 (by linarith only [r0] : 0 ≤ 2 * r)
    have w2 := mul_le_mul_of_nonneg_left u2 (by linarith only [r0] : 0 ≤ 2 * r)
    have w3 := mul_le_mul_of_nonneg_left lo.1 r0.le
    have w4 := mul_le_mul_of_nonneg_left lo.2 r0.le
    have eM : M * r = L * r + 2 * r * (Real.log (1 + r') - Real.log (1 + r)) + r * (Real.log o - Real.log o') := by rw [e1, e]; ring
    have eM' : M * r = L * r - 2 * r * (Real.log (1 + r) - Real.log (1 + r')) + r * (Real.log o - Real.log o') := by rw [e1, e]; ring
    have b1 := mul_le_mul_of_nonneg_right a.1 L0.le
    have b2 := mul_le_mul_of_nonneg_right a.2 L0.le
    rcases le_total r r' with c | c
    · rw [max_eq_right (by linarith only [c])] at q1
      rw [max_eq_left (by linarith only [c])] at q2
      rw [abs_le]
      constructor
      · linarith only [w2, w3, eM', q2, b2]
      · linarith only [w1, w4, eM, q1, mul_nonneg (mul_nonneg η0 r0.le) L0.le]
    · rw [max_eq_left (by linarith only [c])] at q1
      rw [max_eq_right (by linarith only [c])] at q2
      rw [abs_le]
      constructor
      · linarith only [w2, w3, eM', q2, mul_nonneg (mul_nonneg η0 r0.le) L0.le]
      · linarith only [w1, w4, eM, q1, b1]
  have eq : M / (2 * r') - L / (2 * r) = (M * r - L * r') / (2 * r * r') := by field_simp
  rw [eq, abs_div, abs_of_pos (by positivity : 0 < 2 * r * r'), div_le_iff₀ (by positivity)]
  refine key.trans ?_
  have eq2 : (1 + 1 / 2 ^ 30) * (η + ζ * (1 / Λ)) * (L / (2 * r)) * (2 * r * r') = (1 + 1 / 2 ^ 30) * (η * L * r' + ζ * (1 / Λ * L) * r') := by field_simp
  rw [eq2]
  have Λp : 0 < Λ := by linarith only [Λ0]
  have q : 1 ≤ 1 / Λ * L := by rw [one_div_mul_eq_div, le_div_iff₀ Λp]; linarith only [h1]
  have rr : (1 - 1 / 2 ^ 50) * r ≤ r' := by linarith only [a.1, m]
  have t1 := mul_le_mul_of_nonneg_left rr (mul_nonneg η0 L0.le)
  have t2 := mul_le_mul_of_nonneg_left rr ζ0
  have t3 := mul_le_mul_of_nonneg_left q (mul_nonneg ζ0 r1.le)
  linarith only [t1, t2, t3, mul_nonneg (mul_nonneg η0 L0.le) r0.le, mul_nonneg ζ0 r0.le]

/-- `R(e)/d` by the logarithm, from `p`, the next `p`, `1/d` and `e`. -/
def tLog (b : Bool) (W : L64Words) (p p' id ep : Pair) : Pair :=
  let o := rMul b (rMul b (pSc (pSqrt b p) (d64 0x4000000000000000)) p') id
  let rr := pSqrt b (pNeg ep)
  let u := pAd2 pOne rr
  let L := lnp b W (pNrm (pDiv b (pMul b u u) o))
  rMul b id (pDiv b L (pSc rr (d64 0x4000000000000000)))

/-- `R(e)` for a negative `e`. -/
theorem rcI_log {e r : ℝ} (r0 : 0 < r) (r1 : r < 1) (he : e = -(r * r)) :
    rcI e = Real.log ((1 + r) * (1 + r) / (1 + e)) / (2 * r) ∧ 2 * r ≤ Real.log ((1 + r) * (1 + r) / (1 + e)) := by
  have p : 0 < 1 - r * r := by nlinarith only [r0, r1]
  have a : rcI e = Real.log ((1 + r) * (1 + r) / (1 + e)) / (2 * r) := by
    rw [he, rcI_neg r0 r1]
    congr 2
    rw [← sub_eq_add_neg, eq_div_iff p.ne', add_mul, div_mul_cancel₀ _ p.ne']; ring
  refine ⟨a, ?_⟩
  have g : 1 ≤ rcI e := by
    have q : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + e * u ^ 2 ∧ 1 + e * u ^ 2 ≤ 1 := fun u hu => by
      have := pow_le_one₀ hu.1 hu.2 (n := 2)
      have := mul_le_mul_of_nonneg_left this (mul_pos r0 r0).le
      have k : 0 ≤ r * r * u ^ 2 := by positivity
      rw [he]; constructor <;> linarith only [this, p, k]
    have := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := MeasureTheory.volume) (f := fun _ => (1 : ℝ)) (g := fun u => (1 + e * u ^ 2)⁻¹) zero_le_one
      (intervalIntegrable_const) (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact ContinuousOn.inv₀ (by fun_prop) fun u hu => (q u hu).1.ne')) fun u hu => one_le_inv₀ (q u hu).1 |>.2 (q u hu).2
    simpa [rcI, kA] using this
  rw [a, le_div_iff₀ (by linarith only [r0]), one_mul] at g
  exact g

/-- `log` where the logarithm is used. -/
private theorem log_ge {r o : ℝ} (r0 : 4146 / 10000 ≤ r) (r1 : r < 1) (ho : o = 1 - r * r) : 88 / 100 ≤ Real.log ((1 + r) * (1 + r) / o) := by
  have p : 0 < 1 - r := by linarith only [r1]
  have e : (1 + r) * (1 + r) / o = (1 + r) / (1 - r) := by
    rw [ho, show 1 - r * r = (1 - r) * (1 + r) by ring]; field_simp
  have k : (24164 / 10000 : ℝ) ≤ (1 + r) / (1 - r) := by rw [le_div_iff₀ p]; linarith only [r0]
  rw [e, Real.le_log_iff_exp_le (by linarith only [k])]
  refine le_trans ?_ k
  have a := Real.exp_one_lt_d9
  have b := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 12 / 100 by norm_num)
  have c : Real.exp (88 / 100) * Real.exp (12 / 100) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have d := Real.exp_pos (88 / 100 : ℝ)
  have := mul_le_mul_of_nonneg_left b d.le
  linarith only [this, c, a, d]

/-- **The term by the logarithm.** -/
theorem tLog_ok (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {p p' id ep : Pair} {P P' I e k l k' l' ki ke : ℝ} {n : ℕ}
    (hp : Wp k l 130 p P) (hp' : Wp k' l' 130 p' P') (hi : Wp ki (9 / 8) n id I) (he : KT ke (9 / 8) 158 ep e) (P0 : 0 < P) (P1 : 0 < P') (I0 : 0 < I)
    (h1 : 1 + e = 2 * √P * P' * I) (h2 : e ≤ -1719 / 10000) (hn : n ≤ 130) (k0 : 0 ≤ k) (hk : k ≤ 2 ^ 43) (l0 : 0 ≤ l) (hl : l ≤ 2 ^ 8) (k1 : 0 ≤ k') (hk' : k' ≤ 2 ^ 44)
    (l1 : 0 ≤ l') (hl' : l' ≤ 2 ^ 9) (i0 : 0 ≤ ki) (hki : ki ≤ 2 ^ 44) (e0 : 0 ≤ ke) (hke : ke ≤ 2 ^ 46) :
    Wp (ki + (1 + 1 / 2 ^ 30) * (ke / 2 + (k / 2 + k' + ki) * (100 / 88)) + 2 ^ 41) 12 (n + 16) (tLog b W p p' id ep) (I * rcI e) := by
  have R0 := Real.sqrt_pos.2 P0
  have o0 : 0 < 1 + e := by rw [h1]; positivity
  have o1 : 1 + e ≤ 83 / 100 := by linarith only [h2]
  set r := √(-e) with hr
  have rr : r * r = -e := Real.mul_self_sqrt (by linarith only [h2])
  have r0 : 4146 / 10000 ≤ r := Real.le_sqrt_of_sq_le (by linarith only [h2, (by norm_num : (4146 / 10000 : ℝ) ^ 2 ≤ 1719 / 10000)])
  have r1 : r < 1 := by nlinarith only [rr, o0, r0]
  have rp : 0 < r := by linarith only [r0]
  have Lg := log_ge r0 r1 (show 1 + e = 1 - r * r by rw [rr]; ring)
  obtain ⟨R1, R2⟩ := rcI_log rp r1 (show e = -(r * r) by rw [rr]; ring)
  -- the root of `-e`
  have hw : Wp ke (9 / 8) 3 ep e := by
    have a : |e| = -e := abs_of_neg (by linarith only [h2])
    rcases he with h | ⟨-, -, h, -, -⟩
    · exact h.size (.inr (by rw [a]; linarith only [h2])) (by rw [a]; linarith only [o0])
    · exfalso; rw [a] at h; linarith only [h, h2, (by norm_num : (1 : ℝ) / 2 ^ 158 ≤ 1 / 10)]
  have wr := hw.neg.sqrt b (by linarith only [h2] : 0 < -e) (hke.trans (by norm_num)) (by norm_num) (by norm_num)
  rw [← hr] at wr
  -- `1 + e`
  obtain ⟨f2, v2⟩ : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 ^ 1 := by
    have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  norm_num at hk hk' hki hke hl hl'
  have K1 : k / 2 + 2 ^ 15 ≤ 2 ^ 47 := by norm_num; linarith only [hk]
  have L1 : l / 2 + 2 ≤ 2 ^ 10 := by norm_num; linarith only [hl]
  have wo := (((hp.sqrt b P0 (by norm_num; linarith only [hk]) (by norm_num; linarith only [hl]) (by norm_num)).sc f2 v2 K1 L1 (by norm_num)).rmul b hp' K1
    (by norm_num; linarith only [hk']) L1 (by norm_num; linarith only [hl']) (by norm_num) (by norm_num) (by norm_num) (fun z => (z.elim (by positivity) P1.ne').elim)).rmul b hi
    (by norm_num; linarith only [hk, hk']) (by norm_num; linarith only [hki]) (by norm_num; linarith only [hl, hl']) (by norm_num) (by norm_num) (by omega) (by omega)
    (fun z => (z.elim (by positivity) I0.ne').elim)
  rw [show √P * 2 ^ 1 * P' * I = 1 + e by rw [h1]; ring] at wo
  set o := rMul b (rMul b (pSc (pSqrt b p) (d64 0x4000000000000000)) p') id with ho
  set q := pSqrt b (pNeg ep) with hq
  -- the values of the pairs
  set η := (ke / 2 + 2 ^ 15) / 2 ^ 100 with hη
  set ζ := (k / 2 + k' + ki + 2 ^ 17) / 2 ^ 100 with hζ
  have a1 : |pvl q - r| ≤ η * r := wr.err.trans (by rw [abs_of_pos rp])
  have a2 : |pvl o - (1 + e)| ≤ ζ * (1 + e) := wo.err.trans (by
    rw [abs_of_pos o0]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num; linarith only []) (by positivity)) o0.le)
  have η1 : η ≤ 1 / 2 ^ 54 := by rw [hη, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [hke]
  have ζ1 : ζ ≤ 1 / 2 ^ 54 := by rw [hζ, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [hk, hk', hki]
  obtain ⟨q0, o2, key⟩ := log_ratio rp o0 a1 (η1.trans (by norm_num)) a2 (ζ1.trans (by norm_num)) (by norm_num) Lg R2
  rw [← R1] at key
  have sr := wr.self (by norm_num; linarith only [hke]) (by norm_num) (by norm_num)
  have so := wo.self (by norm_num; linarith only [hk, hk', hki]) (by linarith only [l0, l1]) (by norm_num; linarith only [hl, hl'])
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  have m1 : η * r ≤ 1 / 100 * r := mul_le_mul_of_nonneg_right (η1.trans (by norm_num)) rp.le
  have m2 : ζ * (1 + e) ≤ 1 / 2 ^ 54 * (1 + e) := mul_le_mul_of_nonneg_right ζ1 o0.le
  -- the argument of the logarithm
  have sq := (sr.mono (l' := 3) (n' := 4) le_rfl (by norm_num) le_rfl)
  have su := (pOne_wp.mono (k' := 0) (l' := 3) (n' := 4) le_rfl (by norm_num) (by norm_num)).ad2 sq (by rw [one_mul]; exact q0.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u0 : 0 < 1 + pvl q := by linarith only [q0]
  have sU := su.mul b su (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z => (z.elim u0.ne' u0.ne').elim)
  have sY := (sU.div b so (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [hl, hl']) (by omega) (by positivity) o2.ne').nrm (by norm_num)
    (by norm_num; linarith only [hl, hl']) (by omega)
  have M1 : 1 / 2 ≤ Real.log ((1 + pvl q) * (1 + pvl q) / pvl o) := by
    have t := (abs_le.1 key).1
    have w : (1 + 1 / 2 ^ 30) * (η + ζ * (1 / (88 / 100))) ≤ 1 / 100 := by linarith only [η1, ζ1]
    have R3 : 1 ≤ rcI e := by rw [R1, le_div_iff₀ (by linarith only [rp]), one_mul]; exact R2
    have w := mul_le_mul_of_nonneg_right w (by linarith only [R3] : 0 ≤ rcI e)
    have u : 99 / 100 * 1 ≤ Real.log ((1 + pvl q) * (1 + pvl q) / pvl o) / (2 * pvl q) := by linarith only [t, w, R3]
    rw [le_div_iff₀ (by linarith only [q0])] at u
    linarith only [u, b1.1, m1, r0]
  have sL := lnp_ok b hI sY (div_pos (mul_pos u0 u0) o2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) M1
  have sD := sL.div b (sr.sc f2 v2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [M1]) (by positivity)
  rw [show pvl q * 2 ^ 1 = 2 * pvl q by ring] at sD
  have R3 : 1 ≤ rcI e := by rw [R1, le_div_iff₀ (by linarith only [rp]), one_mul]; exact R2
  have c0 : 0 ≤ (1 + 1 / 2 ^ 30) * (η + ζ * (1 / (88 / 100))) := by positivity
  have sT := sD.tr (X := rcI e) (j := (1 + 1 / 2 ^ 30) * (ke / 2 + 2 ^ 15 + (k / 2 + k' + ki + 2 ^ 17) * (100 / 88))) (by
    refine key.trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith only [R3]), hη, hζ]; ring) (by norm_num; linarith only [hk, hk', hki, hke]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (hi.rmul b sT (by norm_num; linarith only [hki]) (by norm_num; linarith only [hk, hk', hki, hke]) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    (fun z => (z.elim I0.ne' (by intro h; linarith only [h, R3])).elim)).mono ?_ (by norm_num) (by omega)
  norm_num
  linarith only [k0, k1, i0, e0]

end Mathri.Special.Ellint3.F64
