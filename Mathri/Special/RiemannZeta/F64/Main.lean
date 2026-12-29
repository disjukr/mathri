/-
The binary64 `riemann_zeta` on its main range: the two forms of the value are within an ulp of `ζ(x)`
(`negF_spec`, `posF_spec`).
-/
module

public import Mathri.Special.RiemannZeta.F64.Red
public import Mathri.Special.RiemannZeta.Spec
import Mathri.Special.RiemannZeta.Data
import Mathri.Special.RiemannZeta.F64.Cert
import Mathri.Special.RiemannZeta.F64.LowOK
import Mathri.Special.RiemannZeta.Reflect
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.TwoSum
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Sinh Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem w1_val : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel)
  push_cast at this; exact this

theorem wN1_val : Fin64 (d64 wN1) ∧ val (d64 wN1) = -1 := by
  have := of_decodes (w := wN1) (q := -1) (by decide +kernel)
  push_cast at this; exact this

/-! ## `c < 0` -/

/-- The factors, in units of `2^-60`. -/
private theorem chain {h R S A E Z T V κ ε : ℝ} (hA : 0 < A) (κ0 : 0 ≤ κ) (ε0 : 0 ≤ ε) (hκ : κ + ε ≤ 44)
    (hT : T = h * S * E) (e1 : 2 ^ 60 * |V - T| ≤ |T|) (e2 : 2 ^ 60 * |S - R| ≤ κ * |R|)
    (e3 : 2 ^ 60 * |E - A| ≤ A) (e4 : 2 ^ 60 * |h * (R * A) - Z| ≤ ε * |Z|) :
    2 ^ 60 * |V - Z| ≤ 48 * |Z| := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = |h * (R * A)| := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact abs_nonneg _
  have hGe : G = |h| * |R| * A := by rw [hG, abs_mul, abs_mul, abs_of_pos hA, mul_assoc]
  have p1 : 2 ^ 60 * |T - h * (R * A)| ≤ (κ + 1 + κ / 2 ^ 60) * G := by
    have e : T - h * (R * A) = h * ((S - R) * A + (S - R) * (E - A) + R * (E - A)) := by rw [hT]; ring
    have a1 : |(S - R) * A| * 2 ^ 60 ≤ κ * |R| * A := by
      rw [abs_mul, abs_of_pos hA]
      have := mul_le_mul_of_nonneg_right e2 hA.le
      linarith only [this]
    have a2 : |R * (E - A)| * 2 ^ 60 ≤ |R| * A := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left e3 (abs_nonneg R)
      linarith only [this]
    have a3 : |(S - R) * (E - A)| * 2 ^ 60 ≤ κ / 2 ^ 60 * (|R| * A) := by
      rw [abs_mul]
      have := mul_le_mul e2 e3 (by positivity) (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [this]
    have a4 := abs_add_le ((S - R) * A + (S - R) * (E - A)) (R * (E - A))
    have a5 := abs_add_le ((S - R) * A) ((S - R) * (E - A))
    rw [e, abs_mul, hGe]
    have a6 : 2 ^ 60 * |(S - R) * A + (S - R) * (E - A) + R * (E - A)| ≤ (κ + 1 + κ / 2 ^ 60) * (|R| * A) := by
      linarith only [a1, a2, a3, a4, a5]
    have := mul_le_mul_of_nonneg_left a6 (abs_nonneg h)
    linarith only [this]
  have κG : κ * G ≤ 44 * G := mul_le_mul_of_nonneg_right (by linarith only [hκ, ε0]) G0
  have hT2 := abs_le_of_sub (le_refl |T - h * (R * A)|)
  rw [← hG] at hT2
  have hGZ := abs_le_of_sub (le_refl |h * (R * A) - Z|)
  rw [← hG] at hGZ
  have εZ : ε * |Z| ≤ 44 * |Z| := mul_le_mul_of_nonneg_right (by linarith only [hκ, κ0]) (abs_nonneg Z)
  -- `κ·G ≤ κ·|Z|` and a little
  have κZ : κ * G ≤ κ * |Z| + 44 * |h * (R * A) - Z| := by
    have b1 := mul_le_mul_of_nonneg_left hGZ κ0
    have b2 := mul_le_mul_of_nonneg_right (by linarith only [hκ, ε0] : κ ≤ 44) (abs_nonneg (h * (R * A) - Z))
    linarith only [b1, b2]
  have sm : (κ + ε) * |Z| ≤ 44 * |Z| := mul_le_mul_of_nonneg_right hκ (abs_nonneg Z)
  have t1 := abs_sub_le V T (h * (R * A))
  have t2 := abs_sub_le V (h * (R * A)) Z
  have Z0 := abs_nonneg Z
  linarith only [p1, κG, hT2, hGZ, εZ, κZ, sm, t1, t2, e1, e4, G0, Z0]

private theorem exp_range {t : ℝ} (h1 : -(8 : ℝ) ≤ t) (h2 : t ≤ -1 / 16) :
    1 / 2 ^ 12 * (4 / 3) ≤ Real.exp t ∧ Real.exp t ≤ 16 / 17 := by
  constructor
  · have e : Real.exp (-8) = (Real.exp 1 ^ 8)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp 1 ^ 8 ≤ 3000 := by
      refine (pow_le_pow_left₀ (Real.exp_pos 1).le h3.le 8).trans (by norm_num)
    have h5 : (3000 : ℝ)⁻¹ ≤ (Real.exp 1 ^ 8)⁻¹ := inv_anti₀ (by positivity) h4
    have := Real.exp_le_exp.2 h1
    rw [e] at this
    exact le_trans (by norm_num) (h5.trans this)
  · have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 := Real.add_one_le_exp (-t)
    have h5 := mul_le_mul_of_nonneg_left (show (17 : ℝ) / 16 ≤ Real.exp (-t) by linarith only [h4, h2]) (Real.exp_pos t).le
    linarith only [h3, h5]

private theorem exp_move {a b : ℝ} (h : |a - b| ≤ 1 / 2 ^ 96) : |Real.exp a - Real.exp b| ≤ Real.exp b / 2 ^ 90 := by
  have h1 := Real.abs_exp_sub_one_le (x := a - b) (h.trans (by norm_num))
  have e : Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one, add_sub_cancel]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos b)]
  have h2 : |Real.exp (a - b) - 1| ≤ 1 / 2 ^ 90 := h1.trans (by linarith only [h])
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
  linarith only [this]

/-- The factor `e^(λh - 4)`. -/
private theorem exp_part (b : Bool) {K : Ker64} (hK : ChKerGood K) {la h : Binary64} (fl : Fin64 la)
    (l0 : 1 / 2 ^ 10 ≤ |val la|) (l1 : |val la| ≤ 63 / 16) (fh : Fin64 h) (h1 : |val h| ≤ 1)
    (h0 : val h = 0 ∨ 1 / 2 ^ 60 ≤ |val h|) :
    let E := exPair K (d64 w1) (eK b la h).1 (eK b la h).2
    Fin64 E.1 ∧ Fin64 E.2 ∧ 1 / 2 ^ 12 ≤ val E.1 ∧ val E.1 ≤ 1 ∧ |val E.2| ≤ 1 / 2 ^ 40 ∧
      2 ^ 60 * |val E.1 + val E.2 - Real.exp (val la * val h - 4)| ≤ Real.exp (val la * val h - 4) := by
  intro E
  obtain ⟨f1, f2, e1, e2⟩ := eK_close b fl l0 l1 fh h1 h0
  have hp : |val la * val h| ≤ 63 / 16 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans l1
  have hp' := abs_le.1 hp
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have t96 : (1 : ℝ) / 2 ^ 96 ≤ 1 / 100 := by norm_num
  have t46 : (1 : ℝ) / 2 ^ 46 ≤ 1 / 100 := by norm_num
  have lg := Real.log_two_gt_d9
  obtain ⟨g1, g2, c1, c2⟩ := exPair_spec hK (n := 0) w1_val.1 (by rw [w1_val.2, pow_zero]) (by norm_num) f1 f2
    (by linarith only [hp'.1, e1'.1, e2'.2, t96, t46, lg])
    (by rw [Nat.cast_zero]; linarith only [hp'.1, e1'.1, e2'.2, t96, t46, lg])
    (by linarith only [hp'.2, e1'.2, e2'.1, t96, t46]) (e2.trans (by norm_num))
  rw [pow_zero, mul_one] at c1 c2
  have m := exp_move e1
  obtain ⟨r1, r2⟩ := exp_range (t := val la * val h - 4) (by linarith only [hp'.1]) (by linarith only [hp'.2])
  generalize Real.exp (val la * val h - 4) = A at *
  generalize Real.exp (val (eK b la h).1 + val (eK b la h).2) = Y at *
  have m' := abs_le.1 m
  have c1' := abs_le.1 c1
  have c2' := abs_le.1 c2
  have tr := abs_sub_le (val E.1 + val E.2) Y A
  refine ⟨g1, g2, ?_, ?_, ?_, ?_⟩
  · linarith only [m'.1, c1'.1, c2'.2, r1]
  · linarith only [m'.2, c1'.2, c2'.1, r2]
  · linarith only [c2, m'.2, r2]
  · linarith only [tr, c1, m, m'.2, r1]

/-- **The value for `c < 0`**, and the exact zeros. -/
theorem negF_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) {m : ℤ} (m1 : -134 ≤ m) (m2 : m < 0) {k : BitVec 32}
    (hk : (k.toNat : ℤ) = m % 2 ^ 32) {h : Binary64} (fh : Fin64 h) (h1 : |val h| ≤ 1)
    (h0 : val h = 0 ∨ 1 / 2 ^ 60 ≤ |val h|) :
    Close64 (negF b K tab k h) (zetaR (2 * m + val h)) 0 ∧
      (val h = 0 → Fin64 (negF b K tab k h) ∧ val (negF b K tab k h) = 0) := by
  obtain ⟨i, hi, him, hr⟩ := negRow_at m1 m2 hk
  obtain ⟨sC, κC, εC, n1, n2, ⟨fS, vS⟩, ⟨fl, l0, l1⟩, hz⟩ := neg_cells i hi
  have hz := hz (val h) h1
  have hc : 2 * (i : ℝ) - 268 = 2 * m := by
    have : (i : ℝ) = m + 134 := by exact_mod_cast him
    rw [this]; ring
  rw [hc] at hz
  unfold negF
  dsimp only
  rw [hr]
  generalize negRow i = W at *
  obtain ⟨g1, g2, E0, E1, El, e3⟩ := exp_part b hK fl l0 l1 fh h1 h0
  obtain ⟨e2, f1, f2, e1, b1, b2, b3⟩ := nK_close n1 b fh h1 h0 g1 g2 E0 E1 El
  generalize exPair K (d64 w1) (eK b (d64 (W.getD 1 0)) h).1 (eK b (d64 (W.getD 1 0)) h).2 = E at *
  generalize nK b (W.drop 2) h = s at *
  generalize mK b h s.1 s.2 E.1 E.2 = v at *
  change |val h * (2 ^ sC * polR (W.drop 2) (val h) * Real.exp (val (d64 (W.getD 1 0)) * val h - 4)) - _| ≤ _ at hz
  have vS' : val (d64 (W.getD 0 0)) = 2 ^ (sC : ℤ) := by rw [zpow_natCast]; exact vS
  have hsum : |val v.1 + val v.2| ≤ 2 ^ 64 := by
    have := abs_add_le (val v.1) (val v.2)
    linarith only [this, b1, b2, h1]
  obtain ⟨fR, vR⟩ := add_ok f1 f2 hsum
  set Z := zetaR (2 * m + val h) with hZ
  have p0 : (0 : ℝ) < 2 ^ sC := by positivity
  have hZ2 : Z / 2 ^ sC * 2 ^ (sC : ℤ) = Z := by rw [zpow_natCast]; field_simp
  by_cases hh : val h = 0
  · -- a trivial zero
    have hv : val v.1 + val v.2 = 0 := by
      rw [hh, zero_mul, zero_mul, sub_zero, abs_zero] at e1
      have := abs_nonneg (val v.1 + val v.2)
      exact abs_eq_zero.1 (by linarith only [this, e1])
    rw [hv, roundAt_of_onGrid onGrid_zero] at vR
    have z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
    have hn : ¬ v.1 + v.2 < d64 0 := fun j => by
      have := (lt_iff fR z0.1).1 j; rw [z0.2, vR] at this; exact lt_irrefl _ this
    obtain ⟨fP, vP⟩ := mul_ok fR fS (by rw [vR, zero_mul, abs_zero]; positivity)
    rw [vR, zero_mul, roundAt_of_onGrid onGrid_zero] at vP
    have hs : sback (v.1 + v.2) (d64 (W.getD 0 0)) = (v.1 + v.2) * d64 (W.getD 0 0) := by
      unfold sback; rw [ite_eq_right hn]
    have hz0 : Z = 0 := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -(n + 1) := ⟨(-m - 1).toNat, by omega⟩
      rw [hZ, hh, add_zero, hn]
      have := zetaR_trivial n
      rw [← this]; congr 1; push_cast; ring
    rw [hs]
    refine ⟨.inl ⟨fP, ?_⟩, fun _ => ⟨fP, vP⟩⟩
    rw [hz0]
    rw [vP, sub_zero, abs_zero]
    have := ulp_ge 0
    rw [abs_zero, mul_zero] at this
    rw [zpow_zero, one_mul]; exact this
  refine ⟨?_, fun h => absurd h hh⟩
  have hb0 := h0.resolve_left hh
  have e4 : 2 ^ 60 * |val h * (polR (W.drop 2) (val h) * Real.exp (val (d64 (W.getD 1 0)) * val h - 4)) - Z / 2 ^ sC| ≤
      (εC : ℝ) * |Z / 2 ^ sC| := by
    have e : val h * (2 ^ sC * polR (W.drop 2) (val h) * Real.exp (val (d64 (W.getD 1 0)) * val h - 4)) - Z =
        2 ^ sC * (val h * (polR (W.drop 2) (val h) * Real.exp (val (d64 (W.getD 1 0)) * val h - 4)) - Z / 2 ^ sC) := by
      field_simp
    have eZ : |Z| = 2 ^ sC * |Z / 2 ^ sC| := by
      rw [abs_div, abs_of_pos p0]; field_simp
    rw [e, abs_mul, abs_of_pos p0, eZ] at hz
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    refine le_of_mul_le_mul_left ?_ p0
    linarith only [this]
  have key := chain (Real.exp_pos _) (Nat.cast_nonneg κC) (Nat.cast_nonneg εC) (by exact_mod_cast n2) rfl e1 e2 e3 e4
  have low : (2 : ℝ) ^ (-900 : ℤ) ≤ |Z / 2 ^ sC| := by
    have a1 := abs_le_of_sub (le_refl |val h * (val s.1 + val s.2) * (val E.1 + val E.2) - (val v.1 + val v.2)|)
    rw [abs_sub_comm (val h * (val s.1 + val s.2) * (val E.1 + val E.2))] at a1
    have a2 := abs_le_of_sub (le_refl |val v.1 + val v.2 - Z / 2 ^ sC|)
    have a3 : (1 : ℝ) / 2 ^ 120 ≤ |Z / 2 ^ sC| := by linarith only [a1, a2, key, b3, hb0, e1]
    exact le_trans (by norm_num) a3
  have := sback_spec (k := sC) fR fS vS' vR low (by linarith only [key])
  rw [hZ2] at this
  exact this

/-! ## `c ≥ 0` -/

/-- **A reciprocal as a pair.** -/
private theorem invP_spec (b : Bool) {w we : Binary64} {D : ℝ} (fw : Fin64 w) (fe : Fin64 we)
    (hD0 : 1 / 2 ^ 54 ≤ |D|) (hD1 : |D| ≤ 60) (hw : val w + val we = D) (he : |val we| ≤ |D| / 2 ^ 52) :
    Fin64 (invP b w we).1 ∧ Fin64 (invP b w we).2 ∧ |val (invP b w we).1| ≤ 2 / |D| ∧
      |val (invP b w we).2| ≤ 1 / 2 ^ 49 / |D| ∧
      |val (invP b w we).1 + val (invP b w we).2 - 1 / D| ≤ 1 / 2 ^ 99 / |D| := by
  obtain ⟨f1, v1⟩ := w1_val
  have D0 : 0 < |D| := lt_of_lt_of_le (by positivity) hD0
  have hDne : D ≠ 0 := abs_pos.1 D0
  -- sizes of `w`
  have w0 : |D| * (1 - 1 / 2 ^ 52) ≤ |val w| := by
    have := abs_sub_abs_le_abs_sub D (val we)
    rw [show D - val we = val w by rw [← hw]; ring] at this
    linarith only [this, he]
  have w2 : |val w| ≤ |D| * (1 + 1 / 2 ^ 52) := by
    have := abs_sub D (val we)
    rw [show D - val we = val w by rw [← hw]; ring] at this
    linarith only [this, he]
  have wpos : 0 < |val w| := by linarith only [w0, D0]
  have wne : val w ≠ 0 := abs_pos.1 wpos
  have hinv : |1 / val w| ≤ 2 ^ 55 := by
    rw [abs_div, abs_one, div_le_iff₀ wpos]
    linarith only [w0, hD0]
  -- `q`
  obtain ⟨fq, vq⟩ := div_ok f1 fw wne (by rw [v1]; exact hinv.trans (by norm_num))
  rw [v1] at vq
  have eq := rn_err (1 / val w)
  rw [← vq] at eq
  have hqw : |val (d64 w1 / w) * val w - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 190 := by
    have e : val (d64 w1 / w) * val w - 1 = (val (d64 w1 / w) - 1 / val w) * val w := by field_simp
    have a := mul_le_mul_of_nonneg_right eq wpos.le
    have a2 : |1 / val w| * |val w| = 1 := by rw [← abs_mul, one_div_mul_cancel wne, abs_one]
    rw [e, abs_mul]
    linarith only [a, a2, w2, hD1]
  unfold invP
  dsimp only
  set q := d64 w1 / w
  have hqw' := abs_le.1 hqw
  have hqw2 : |val q * val w| ≤ 1 + 1 / 2 ^ 52 := by rw [abs_le]; constructor <;> linarith only [hqw'.1, hqw'.2]
  have q2 : |val q| * |D| ≤ 1 + 1 / 2 ^ 50 := by
    have := mul_le_mul_of_nonneg_left w0 (abs_nonneg (val q))
    rw [abs_mul] at hqw2
    linarith only [this, hqw2]
  have q55 : |val q| ≤ 2 ^ 56 := by
    have := mul_le_mul_of_nonneg_left hD0 (abs_nonneg (val q))
    linarith only [this, q2]
  have q0 : 1 / 2 ^ 100 ≤ |val q| := by
    by_contra hc
    have a := mul_le_mul_of_nonneg_right (not_le.1 hc).le wpos.le
    have : 1 / 2 ≤ |val q * val w| := by
      have := le_abs_self (val q * val w); linarith only [this, hqw'.1]
    rw [abs_mul] at this
    linarith only [a, this, w2, hD1]
  -- the product and its error
  obtain ⟨fp, fpe, ep, epe⟩ := mulE_spec b fq fw q0 (q55.trans (by norm_num))
    (by linarith only [w0, hD0]) (by linarith only [w2, hD1]) (hqw2.trans (by norm_num))
  set p := q * w
  set pe := mulE b q w p
  have ep' := abs_le.1 ep
  have epe' := abs_le.1 epe
  obtain ⟨fa, va⟩ := sub_sterb f1 fp (by rw [v1]; linarith only [ep'.1, hqw'.1, hqw2])
    (by rw [v1]; linarith only [ep'.2, hqw'.2, hqw2]) (by rw [v1]; norm_num)
  rw [v1] at va
  have hpe : |val pe| ≤ 1 / 2 ^ 52 := by
    have := abs_le_of_sub epe
    rw [abs_sub_comm (val q * val w)] at this
    linarith only [this, ep, hqw2]
  have ha1 : |1 - val p - val pe| ≤ 1 / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [epe'.1, epe'.2, hqw'.1, hqw'.2, hqw2]
  obtain ⟨fc, vc⟩ := sub_ok fa fpe (by rw [va]; exact ha1.trans (by norm_num))
  rw [va] at vc
  have ec := rn_err (1 - val p - val pe)
  rw [← vc] at ec
  -- `q·we`
  have hqe : |val q * val we| ≤ 1 / 2 ^ 51 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left he (abs_nonneg (val q))
    linarith only [this, q2]
  obtain ⟨fd, vd⟩ := mul_ok fq fe (hqe.trans (by norm_num))
  have ed := rn_err (val q * val we)
  rw [← vd] at ed
  set c := d64 w1 - p - pe
  set d := q * we
  obtain ⟨fr, vr⟩ := sub_ok fc fd (by
    have a1 := abs_le_of_sub ec; have a2 := abs_le_of_sub ed; have a3 := abs_sub (val c) (val d)
    refine le_trans ?_ (by norm_num : (1 : ℝ) ≤ 2 ^ 64)
    linarith only [a1, a2, a3, ha1, hqe])
  have er := rn_err (val c - val d)
  rw [← vr] at er
  set ρ := c - d
  -- `ρ` is `δ = 1 - q·D`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - val q * D := ⟨_, rfl⟩
  have hδ' : δ = 1 - val q * val w - val q * val we := by rw [hδ, ← hw]; ring
  have dδ : |δ| ≤ 1 / 2 ^ 50 := by
    rw [hδ', abs_le]
    have := abs_le.1 hqe
    constructor <;> linarith only [this.1, this.2, hqw'.1, hqw'.2]
  have cd : |val c - val d| ≤ 1 / 2 ^ 49 := by
    have a1 := abs_le_of_sub ec; have a2 := abs_le_of_sub ed; have a3 := abs_sub (val c) (val d)
    linarith only [a1, a2, a3, ha1, hqe]
  have hρ : |val ρ - δ| ≤ 1 / 2 ^ 101 := by
    have e : val ρ - δ = (val ρ - (val c - val d)) + (val c - (1 - val p - val pe)) - (val d - val q * val we) -
        (val pe - (val q * val w - val p)) := by rw [hδ']; ring
    have b1 := abs_sub ((val ρ - (val c - val d)) + (val c - (1 - val p - val pe)) - (val d - val q * val we))
      (val pe - (val q * val w - val p))
    have b2 := abs_sub ((val ρ - (val c - val d)) + (val c - (1 - val p - val pe))) (val d - val q * val we)
    have b3 := abs_add_le (val ρ - (val c - val d)) (val c - (1 - val p - val pe))
    rw [e]
    linarith only [b1, b2, b3, er, ec, ed, epe, cd, ha1, hqe, hqw2]
  have hρ2 : |val ρ| ≤ 1 / 2 ^ 49 * (3 / 4) := by
    have := abs_le_of_sub hρ; linarith only [this, dδ]
  have hqρ : |val q * val ρ| ≤ |val q| * (1 / 2 ^ 49 * (3 / 4)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hρ2 (abs_nonneg _)
  obtain ⟨fz, vz⟩ := mul_ok fq fr (by linarith only [hqρ, q55])
  have ez := rn_err (val q * val ρ)
  rw [← vz] at ez
  have t200 : (1 : ℝ) / 2 ^ 200 * |D| ≤ 1 / 2 ^ 190 := by linarith only [hD1]
  refine ⟨fq, fz, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ D0]; linarith only [q2]
  · rw [le_div_iff₀ D0]
    have a1 := mul_le_mul_of_nonneg_right (abs_le_of_sub ez) D0.le
    have a2 := mul_le_mul_of_nonneg_right hqρ D0.le
    linarith only [a1, a2, q2, t200]
  · rw [le_div_iff₀ D0]
    have e : (val q + val (q * ρ) - 1 / D) * D = (val (q * ρ) - val q * val ρ) * D + val q * D * (val ρ - δ) - δ * δ := by
      have : (1 : ℝ) / D * D = 1 := one_div_mul_cancel hDne
      rw [sub_mul, this, add_mul]
      have : val q * D = 1 - δ := by rw [hδ]; ring
      linear_combination (1 + δ) * this
    have a1 := mul_le_mul_of_nonneg_right ez D0.le
    have a2 := mul_le_mul_of_nonneg_right hqρ D0.le
    have a3 : |val q * D * (val ρ - δ)| ≤ (1 + 1 / 2 ^ 50) * (1 / 2 ^ 101) := by
      rw [abs_mul, abs_mul]; exact mul_le_mul q2 hρ (abs_nonneg _) (by positivity)
    have a4 : |δ * δ| ≤ 1 / 2 ^ 50 * (1 / 2 ^ 50) := by
      rw [abs_mul]; exact mul_le_mul dδ dδ (abs_nonneg _) (by positivity)
    have b1 := abs_sub ((val (q * ρ) - val q * val ρ) * D + val q * D * (val ρ - δ)) (δ * δ)
    have b2 := abs_add_le ((val (q * ρ) - val q * val ρ) * D) (val q * D * (val ρ - δ))
    rw [abs_mul _ D] at b2
    rw [← abs_mul, e]
    linarith only [a1, a2, a3, a4, b1, b2, q2, t200]

/-- **The value for `c ≥ 0`.** -/
theorem posF_spec (b : Bool) {m : ℤ} (m1 : 0 ≤ m) (m2 : m ≤ 27) {k : BitVec 32} (hk : (k.toNat : ℤ) = m % 2 ^ 32)
    {x h : Binary64} (fx : Fin64 x) (hx1 : val x ≠ 1) (fh : Fin64 h) (vh : val h = val x - 2 * m) (h1 : |val h| ≤ 1)
    (h0 : val h = 0 ∨ 1 / 2 ^ 60 ≤ |val h|) :
    Fin64 (posF b tab k h x) ∧ |val (posF b tab k h x) - zetaR (val x)| ≤ ulp (zetaR (val x)) := by
  obtain ⟨i, hi, him, hr⟩ := posRow_at m1 m2 hk
  obtain ⟨C, hC⟩ := pos_cells i hi
  obtain ⟨n1, hz⟩ := pCell_spec emData_ok hC
  have hc : (i : ℝ) = m := by exact_mod_cast him
  have hX : 2 * (i : ℝ) + val h = val x := by rw [vh, hc]; ring
  have hz := hz (val h) h1 (by rw [hX]; exact hx1)
  rw [hX] at hz
  have hiR : (i : ℝ) ≤ 27 := by exact_mod_cast (by omega : i ≤ 27)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1' := abs_le.1 h1
  obtain ⟨fs, fl, e1, e2, e3⟩ := pK_close n1 b fh h1 h0
  unfold posF
  dsimp only
  rw [hr]
  generalize posRow i = W at *
  generalize pK b W h = s at *
  set X := val x
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = X - 1 := ⟨_, rfl⟩
  have hD1 : |D| ≤ 60 := by rw [hD, abs_le]; constructor <;> linarith only [hX, hiR, hi0, h1'.1, h1'.2]
  have hD0 : 1 / 2 ^ 54 ≤ |D| := by
    by_cases hc2 : 1 / 2 ≤ |D|
    · exact le_trans (by norm_num) hc2
    have hc3 := abs_lt.1 (not_le.1 hc2)
    have hX0 : 1 / 2 ≤ X := by linarith only [hc3.1, hD]
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-1) (by
      rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact hX0.trans (le_abs_self _))
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hn
    have e : D = ((n - 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by rw [hD, show X = _ from hn]; push_cast; ring
    have hne : n - 2 ^ 53 ≠ 0 := fun h => hx1 (by
      rw [h, Int.cast_zero, zero_mul] at e; linarith only [e, hD])
    have : (1 : ℝ) ≤ |((n - 2 ^ 53 : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 53)]
    generalize |((n - 2 ^ 53 : ℤ) : ℝ)| = t at this ⊢
    linarith only [this]
  have D0 : 0 < |D| := lt_of_lt_of_le (by positivity) hD0
  obtain ⟨fN, vN⟩ := wN1_val
  have b900 : (100 : ℝ) ≤ 2 ^ 900 := by norm_num
  obtain ⟨fw, fwe, vw, vwe⟩ := t2s_spec fx fN (by
    rw [abs_le]; constructor <;> linarith only [hX, hiR, hi0, h1'.1, h1'.2, b900]) (by rw [vN]; norm_num)
  rw [vN, show X + -1 = D by rw [hD]; ring] at vw vwe
  have ew := rn_err D
  rw [← vw] at ew
  have hwe : |val (t2s x (d64 wN1)).2| ≤ |D| / 2 ^ 52 := by
    rw [show val (t2s x (d64 wN1)).2 = -(val (t2s x (d64 wN1)).1 - D) by linarith only [vwe], abs_neg]
    linarith only [ew, hD0]
  obtain ⟨fq, fq2, k1, k2, k3⟩ := invP_spec b fw fwe hD0 hD1 vwe hwe
  generalize invP b (t2s x (d64 wN1)).1 (t2s x (d64 wN1)).2 = q at *
  -- in units of `1/|D|`
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = 1 / |D| := ⟨_, rfl⟩
  have I0 : 0 < I := by rw [hI]; positivity
  have I1 : I ≤ 2 ^ 54 := by rw [hI, div_le_iff₀ D0]; linarith only [hD0]
  rw [show 2 / |D| = 2 * I by rw [hI]; ring] at k1
  rw [show 1 / 2 ^ 49 / |D| = 1 / 2 ^ 49 * I by rw [hI]; ring] at k2
  rw [show 1 / 2 ^ 99 / |D| = 1 / 2 ^ 99 * I by rw [hI]; ring] at k3
  obtain ⟨fr, w, vr, hr2⟩ := pairSum_spec fs fl fq fq2 (by linarith only [e3, k1, I1]) (by linarith only [e2, k2, I1])
  refine ⟨fr, ?_⟩
  rw [vr]
  refine faithful ?_
  set Z := zetaR X
  have hsq := abs_add_le (val s.1) (val q.1)
  -- the sum of the errors
  have hz' : |polP W (val h) - (Z - 1 / D)| ≤ if i ≤ 1 then 1 / 2 ^ 61 else 1 / 2 ^ 59 := by rw [hD]; exact hz
  have tot : |w - Z| ≤ 1 / 2 ^ 58 + |polP W (val h) - (Z - 1 / D)| + 1 / 2 ^ 59 * (1025 / 1024) + 1 / 2 ^ 98 * I +
      1 / 2 ^ 104 := by
    have e : w - Z = (w - (val s.1 + val s.2 + val q.1 + val q.2)) + (val s.1 + val s.2 - polP W (val h)) +
        (polP W (val h) - (Z - 1 / D)) + (val q.1 + val q.2 - 1 / D) := by ring
    have b1 := abs_add_le ((w - (val s.1 + val s.2 + val q.1 + val q.2)) + (val s.1 + val s.2 - polP W (val h)) +
        (polP W (val h) - (Z - 1 / D))) (val q.1 + val q.2 - 1 / D)
    have b2 := abs_add_le ((w - (val s.1 + val s.2 + val q.1 + val q.2)) + (val s.1 + val s.2 - polP W (val h)))
        (polP W (val h) - (Z - 1 / D))
    have b3 := abs_add_le (w - (val s.1 + val s.2 + val q.1 + val q.2)) (val s.1 + val s.2 - polP W (val h))
    rw [e]
    linarith only [b1, b2, b3, hr2, e1, e2, e3, k1, k2, k3, hsq, I0]
  -- `1/|D| ≤ |ζ| + 2`
  have hP : |polP W (val h)| ≤ 1 + 1 / 2 ^ 7 + 1 / 2 ^ 58 := by
    have a1 := abs_add_le (val s.1) (val s.2)
    have a2 := abs_le_of_sub (le_refl |polP W (val h) - (val s.1 + val s.2)|)
    rw [abs_sub_comm] at a2
    linarith only [a1, a2, e1, e2, e3]
  have hz59 : |polP W (val h) - (Z - 1 / D)| ≤ 1 / 2 ^ 59 := hz'.trans (by split_ifs <;> norm_num)
  have hIZ : I ≤ |Z| + 2 := by
    have a1 : I = |1 / D| := by rw [hI, abs_div, abs_one]
    have a2 := abs_add_le (Z - polP W (val h)) (polP W (val h) - (Z - 1 / D))
    have a3 := abs_sub Z (polP W (val h))
    rw [show Z - polP W (val h) + (polP W (val h) - (Z - 1 / D)) = 1 / D by ring] at a2
    rw [a1]; linarith only [a2, a3, hP, hz59]
  have u0 := ulp_ge Z
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u0
  rcases lt_or_ge X 1 with hlt | hge
  · -- below the pole
    have hi1 : i ≤ 1 := by
      by_contra hc'
      have : (2 : ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
      linarith only [this, hX, h1'.1, hlt]
    rw [ite_eq_left hi1] at hz'
    have hl := lowOK16_spec emData_ok low_ok (s := X) (by linarith only [hX, hi0, h1'.1]) hlt
    have hu := ulp_ge_pow (v := Z) (E := -4) (by
      rw [abs_of_neg (by linarith only [hl]), show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]; linarith only [hl])
    rw [show (2 : ℝ) ^ ((-4 : ℤ) - 52) = 1 / 2 ^ 56 by norm_num] at hu
    linarith only [tot, hz', hIZ, u0, hu]
  · have hgt : 1 < X := lt_of_le_of_ne hge (Ne.symm hx1)
    have hl := one_le_zetaR hgt
    have hu := ulp_ge_pow (v := Z) (E := 0) (by rw [zpow_zero]; exact hl.trans (le_abs_self _))
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    linarith only [tot, hz59, hIZ, u0, hu]

end Mathri.Special.RiemannZeta.F64
