/-
`F(1, φ) = -log(cos φ/(1 + sin φ))` in binary64 for `2^-26 ≤ φ < π/2` (`fOne`, `fOne_ok`). The sine and the cosine come in pairs
whose norm is not 1 exactly; as `F` is as small as `φ`, the norm is divided out.
-/
module

public import Mathri.Special.F64.EllArg
public import Mathri.Special.F64.EllStart
public import Mathri.Special.F64.LnPair
public import Mathri.Special.Real.EllOneR
import Mathri.F64.EFT
import Mathri.Special.F64.Plain
import Mathri.Special.Real.EllGaussRun
import Mathri.Special.Real.EllRed
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `F(1, x)`. -/
def fOne (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let R := argF b x
  let U := pNorm (pMul b R.1 R.1) (pMul b R.2.1 R.2.1)
  let D := pDiv b R.2.1 (pAd2 U R.1)
  let l := lnPair b W D.1
  let p := -l.1
  p + -(l.2 + D.2 / D.1)

/-- A last sum. -/
theorem sum_close {p L : Binary64} {Φ : ℝ} (fp : Fin64 p) (fL : Fin64 L) (Φ0 : 0 < Φ) (Φ1 : Φ ≤ 2 ^ 900) (e : |val p + val L - Φ| ≤ 1 / 2 ^ 54 * Φ) :
    Close64 (p + L) Φ 0 := by
  have e1 := abs_le.1 e
  have big : (2 : ℝ) ^ 900 * 2 ≤ 2 ^ 1000 := by norm_num
  have fs : Fin64 (p + L) := add_fin fp fL (by
    rw [abs_le]
    have : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (1000 : ℕ) by norm_cast] at this
    constructor <;> linarith only [e1.1, e1.2, Φ0, Φ1, big, this])
  have u1 := ulp_ge Φ
  rw [abs_of_pos Φ0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  refine .inl ⟨fs, ?_⟩
  rw [add_val fs, zpow_zero, one_mul]
  exact faithful (e.trans (by linarith only [u1]))

/-- `log(D₁ + D₂)` from `log D₁`. -/
theorem log_pair {d1 d2 q : ℝ} (q0 : 0 < q) (h : |d1 + d2 - q| ≤ 1 / 2 ^ 90 * q) (h2 : |d2| ≤ 1 / 2 ^ 48 * q) :
    0 < d1 ∧ |d2 / d1| ≤ 1 / 2 ^ 47 ∧ |Real.log d1 + d2 / d1 - Real.log q| ≤ 1 / 2 ^ 88 := by
  have a := abs_le.1 h
  have c := abs_le.1 h2
  have d0 : 0 < d1 := by linarith only [a.1, c.2, q0]
  have dq : q ≤ 2 * d1 := by linarith only [a.1, c.2, q0]
  have b2 : |d2 / d1| ≤ 1 / 2 ^ 47 := by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]; linarith only [h2, dq]
  refine ⟨d0, b2, ?_⟩
  -- `log d1 - log q = -log (q/d1)`, `q/d1 = 1 + d2/d1 + small`
  have e : Real.log d1 - Real.log q = -Real.log (q / d1) := by rw [Real.log_div q0.ne' d0.ne']; ring
  obtain ⟨v, hv⟩ : ∃ v, v = q / d1 - 1 := ⟨_, rfl⟩
  have v1 : |v - d2 / d1| ≤ 1 / 2 ^ 89 := by
    have : v - d2 / d1 = -((d1 + d2 - q) / d1) := by rw [hv]; field_simp; ring
    rw [this, abs_neg, abs_div, abs_of_pos d0, div_le_iff₀ d0]; linarith only [h, dq]
  have v1' := abs_le.1 v1
  have b2' := abs_le.1 b2
  have v2 : |v| ≤ 1 / 2 ^ 46 := by rw [abs_le]; constructor <;> linarith only [v1'.1, v1'.2, b2'.1, b2'.2]
  have v2' := abs_le.1 v2
  have p : 0 < 1 + v := by linarith only [v2'.1]
  have up := Real.log_le_sub_one_of_pos p
  have lo := Real.one_sub_inv_le_log_of_pos p
  have vv : v ^ 2 ≤ 1 / 2 ^ 92 := by
    have := pow_le_pow_left₀ (abs_nonneg v) v2 2; rw [sq_abs] at this; exact this.trans (by norm_num)
  have lo' : v - 2 * v ^ 2 ≤ 1 - (1 + v)⁻¹ := by
    have : 1 - (1 + v)⁻¹ = v - v ^ 2 / (1 + v) := by field_simp; ring
    rw [this]
    have : v ^ 2 / (1 + v) ≤ 2 * v ^ 2 := by
      rw [div_le_iff₀ p]; have := mul_le_mul_of_nonneg_left v2'.1 (sq_nonneg v); linarith only [this, sq_nonneg v]
    linarith only [this]
  have hq : q / d1 = 1 + v := by rw [hv]; ring
  rw [show Real.log d1 + d2 / d1 - Real.log q = d2 / d1 - Real.log (1 + v) by rw [← hq]; linarith only [e]]
  rw [abs_le]; constructor <;> linarith only [up, lo, lo', vv, v1'.1, v1'.2]

/-- `F(1, r)` from the pairs. -/
theorem fOne_val {ps pc : Pair} {r : ℝ} (h : SCOK ps pc r) :
    |-Real.log (pv2 pc / (scN ps pc + pv2 ps)) - incF 1 r| ≤ 1 / 2 ^ 56 * Real.sin r ∧ r ≤ incF 1 r := by
  have pp := Real.pi_pos
  obtain ⟨N0, N2, -, -⟩ := h.norm
  have p1 := h.hs.pos
  have p2 := h.hc.pos
  have A : Ang 1 r := ⟨zero_le_one, le_rfl, h.r0.le, h.r1, by
    have := Real.sin_sq_add_cos_sq r; have := pow_pos h.c0 2; linarith only [this, Real.sin_sq_add_cos_sq r]⟩
  have R0 : 0 ≤ scA ps pc := Real.arcsin_nonneg.2 (div_nonneg (mul_nonneg zero_le_one p1.le) N0.le)
  have ss : Real.sin (scA ps pc) = pv2 ps / scN ps pc := by
    unfold scA gAng
    rw [one_mul]
    refine Real.sin_arcsin (by have := div_nonneg p1.le N0.le; linarith only [this]) ?_
    rw [div_le_one N0]
    exact le_of_sq_le_sq (by rw [N2]; linarith only [sq_nonneg (pv2 pc)]) N0.le
  have R2 : scA ps pc ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have cc : Real.cos (scA ps pc) = pv2 pc / scN ps pc := by
    have c0 : 0 ≤ Real.cos (scA ps pc) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by
      linarith only [R0, pp]) R2
    refine (pow_left_inj₀ c0 (div_nonneg p2.le N0.le) two_ne_zero).1 ?_
    rw [Real.cos_sq', ss, div_pow, div_pow, N2]
    have : pv2 ps ^ 2 + pv2 pc ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have c1 : 0 < Real.cos (scA ps pc) := by rw [cc]; exact div_pos p2 N0
  have R3 : scA ps pc < Real.pi / 2 := by
    refine lt_of_le_of_ne R2 fun e => ?_
    rw [e, Real.cos_pi_div_two] at c1; exact lt_irrefl _ c1
  have A' : Ang 1 (scA ps pc) := ⟨zero_le_one, le_rfl, R0, R2, by
    have := pow_pos c1 2; linarith only [this, Real.sin_sq_add_cos_sq (scA ps pc)]⟩
  have nr := incF_near_one A A' h.c0 (by norm_num) (by norm_num) h.near
  have L : incF 1 (scA ps pc) = -Real.log (pv2 pc / (scN ps pc + pv2 ps)) := by
    rw [incF_one R0 R3, ss, cc, ← Real.log_inv]
    congr 1; field_simp
  rw [L] at nr
  exact ⟨nr.trans (mul_le_mul_of_nonneg_right (by norm_num) h.sin0.le), le_incF A⟩

/-- The logarithm in floating point. -/
theorem fOne_log (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {D : Pair} {q r F : ℝ} (hD : Pr (2 ^ 9) 67 D q) (_qq : q ≤ 2) (nr : |-Real.log q - F| ≤ 1 / 2 ^ 56 * Real.sin r) (r0 : 1 / 2 ^ 26 ≤ r) (Fr : r ≤ F) :
    Close64 (-(lnPair b W D.1).1 + -((lnPair b W D.1).2 + D.2 / D.1)) F 0 := by
  have Fs : Real.sin r ≤ F := (Real.sin_le (le_trans (by positivity) r0)).trans Fr
  have nr := abs_le.1 nr
  have Q0 := hD.pos
  obtain ⟨d0, d1, d2⟩ := log_pair Q0 (hD.err.trans (mul_le_mul_of_nonneg_right (by norm_num) Q0.le)) hD.ln
  have hl := hD.lo
  have hb := hD.head (by norm_num)
  have fD := hD.fh
  have fD2 := hD.fl
  have F0 : 1 / 2 ^ 26 ≤ F := r0.trans Fr
  have hb := abs_le.1 hb
  have d1' := abs_le.1 d1
  have d2' := abs_le.1 d2
  have ln : |Real.log (val D.1) - -F| ≤ 1 / 2 ^ 20 * F := by
    rw [abs_le]; constructor <;> linarith only [d1'.1, d1'.2, d2'.1, d2'.2, nr.1, nr.2, Fs, F0]
  have ln' := abs_le.1 ln
  have Lp : |Real.log (val D.1)| ≤ (1 + 1 / 2 ^ 20) * F ∧ (1 - 1 / 2 ^ 20) * F ≤ |Real.log (val D.1)| := by
    rw [abs_of_neg (by linarith only [ln'.2, F0])]; constructor <;> linarith only [ln'.1, ln'.2]
  have F1 : F ≤ 2 ^ 20 := by
    have a := Real.log_le_log (by positivity) hl
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at a
    have := Real.log_two_lt_d9
    push_cast at a
    linarith only [a, this, nr.1, Fs, r0, Fr]
  obtain ⟨l1, l2, l3, l4⟩ := lnPair_spec b hI fD (le_trans (by norm_num) (show 1 / 2 ^ 70 ≤ val D.1 by
    have : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 * (1 / 2 ^ 67) := by norm_num
    linarith only [this, hb.1, hl, Q0])) (by linarith only [Lp.2, F0])
  obtain ⟨g1, g2⟩ := op_quo fD2 fD d0.ne' (d1.trans (by norm_num))
  have l3 := abs_le.1 l3
  have g2 := abs_le.1 g2
  have bg : (2 : ℝ) ^ 20 * 4 ≤ 2 ^ 1000 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have l5 := abs_le.1 (show |val (lnPair b W D.1).2| ≤ 1 / 2 ^ 10 * F by linarith only [l4, Lp.1, F0])
  have s1 : |val (lnPair b W D.1).2 + val (D.2 / D.1)| ≤ 1 / 2 ^ 9 * F := by
    rw [abs_le]; constructor <;> linarith only [l5.1, l5.2, g2.1, g2.2, d1, d1'.1, d1'.2, t0, F0]
  obtain ⟨k1, -, k2⟩ := op_add l2 g1 (s1.trans (by linarith only [F1, bg]))
  have k2 := abs_le.1 k2
  refine sum_close (neg_fin l1) (neg_fin k1) (by linarith only [F0]) (F1.trans (by norm_num)) ?_
  rw [val_neg l1, val_neg k1, abs_le]
  constructor <;> linarith only [k2.1, k2.2, s1, g2.1, g2.2, d1, l3.1, l3.2, Lp.1, d2'.1, d2'.2, nr.1, nr.2, Fs, F0, t0]

/-- **`F(1, φ)`.** -/
theorem fOne_ok (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {x : Binary64} (fx : Fin64 x) (x0 : 1 / 2 ^ 26 ≤ val x) (x1 : val x < Real.pi / 2) : Close64 (fOne b W x) (incF 1 (val x)) 0 := by
  obtain ⟨r, σ, n, h, -, -, hσ, hX, hn⟩ := argF_ok b fx x0
  have pp := Real.pi_pos
  have n0 : n = 0 := by
    by_contra q
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 q
    have := mul_le_mul_of_nonneg_right n1 pp.le
    rw [hX] at x1
    rcases hσ with q | q <;> rw [q] at x1 <;> linarith only [this, x1, h.r0, h.r1, pp]
  have xr : val x = r := by rw [hX, hn n0, n0, Nat.cast_zero]; ring
  rw [xr] at x0 x1 ⊢
  unfold fOne
  generalize argF b x = R at *
  obtain ⟨ps, pc, t0⟩ := R
  dsimp only at h ⊢
  obtain ⟨N0, N2, N1, N3⟩ := h.norm
  obtain ⟨S1, C1⟩ := h.size
  have p1 := h.hs.pos
  have p2 := h.hc.pos
  have s0 := h.sin0
  have S2 : pv2 ps ^ 2 ≤ 2 := (pow_le_pow_left₀ p1.le S1 2).trans (by norm_num)
  have C2 : pv2 pc ^ 2 ≤ 2 := (pow_le_pow_left₀ p2.le C1 2).trans (by norm_num)
  have m1 := h.hs.toPr.mul b h.hs.toPr le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [← sq]; linarith only [S2])
  have m2 := h.hc.toPr.mul b h.hc.toPr le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [← sq]; linarith only [C2])
  rw [← sq] at m1 m2
  have hU := norm_pr m1.toPr m2.toPr (by norm_num) (by norm_num) N3
  change Pr _ 1 _ (scN ps pc) at hU
  have N1' := abs_le.1 N1
  have t58 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 1000 := by norm_num
  have t50 : (1 : ℝ) / 2 ^ 50 ≤ 1 / 1000 := by norm_num
  have hS := (hU.mono (k' := 60) (by norm_num) le_rfl).ad2 (h.hs.toPr.mono (k' := 60) (by norm_num) le_rfl) (by norm_num) (by norm_num) (by linarith only [N1'.2, S1, t58, t50])
  have T0 := hS.pos
  have q1 : pv2 pc / (scN ps pc + pv2 ps) ≤ 32 := by
    rw [div_le_iff₀ T0]; linarith only [N1'.1, C1, p1, t58, t50]
  have hD := Pr.div b h.hc hS le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) q1
  obtain ⟨v1, v2⟩ := fOne_val h
  exact fOne_log b hI ((hD.mono (by norm_num) (by norm_num))) (by rw [div_le_iff₀ T0]; linarith only [N1'.1, C1, p1, t58, t50]) v1 x0 v2

end Mathri.Special.F64
