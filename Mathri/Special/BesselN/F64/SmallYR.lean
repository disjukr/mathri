/-
The kernel of `Y_n` for small `x` against the function: `cellY_spec`, the reading of the checks of `SmallCellY` in reals.
-/
module

public import Mathri.Special.BesselN.F64.SmallCellY
public import Mathri.Special.BesselN.F64.SmallJ
public import Mathri.Special.BesselN.F64.SmallY
import Mathri.Special.BesselN.F64.Cert.FitSmY
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.BesselK Mathri.Special.RiemannZeta FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- `-π·x^n·Y_n + 2·log (x/2)·x^n·J_n` at `y = x²`. -/
noncomputable def tYR (n : ℕ) (y : ℝ) : ℝ := hR n y - 2 * Real.log 2 * y ^ n * gR n y

theorem lz_near : |2 ^ 64 * Real.log 2 - lz| ≤ 1 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  rw [lz]
  generalize Real.log 2 = l at *
  rw [abs_le]
  norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

theorem t_near {P Y n N : ℕ} (n1 : 1 ≤ n) (hn : tOK P Y n N = true) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ (P + 64) * tYR n (w * Y) - ev (serT P Y n N) w| ≤ errT P Y n N := by
  have h1 := g_near n1 hn w0 w1
  have h2 := h_near n1 hn w0 w1
  have h4 := ev_le_l1 (serA P Y n N) (by rwa [abs_of_nonneg w0] : |w| ≤ 1)
  have h5 := lz_near
  have z0 : (0 : ℝ) ≤ lz := Nat.cast_nonneg _
  rw [serT, ev_add, ev_shift, ev_smul, tYR, errT]
  push_cast
  generalize (lz : ℝ) = z at *
  generalize ev (serA P Y n N) w = A at *
  generalize ev (serK P Y n N) w = K at *
  generalize (l1 (serA P Y n N) : ℝ) = l at *
  generalize hR n (w * Y) = h at *
  generalize gR n (w * Y) = g at *
  generalize Real.log 2 = L at *
  have p0 : 0 ≤ (Y : ℝ) ^ n := by positivity
  have p1 : w ^ n * (Y : ℝ) ^ n ≤ Y ^ n := mul_le_of_le_one_left p0 (pow_le_one₀ w0 w1)
  have hg : |2 ^ P * g| ≤ l + N + 1 := by
    have := abs_sub_abs_le_abs_sub (2 ^ P * g) A; linarith only [this, h1, h4]
  have t1 : |(2 ^ 64 * L - z) * (2 ^ P * g)| ≤ 1 * (l + N + 1) := by
    rw [abs_mul]; exact mul_le_mul h5 hg (abs_nonneg _) zero_le_one
  have t2 : |z * (2 ^ P * g - A)| ≤ z * (N + 1) := by
    rw [abs_mul, abs_of_nonneg z0]; exact mul_le_mul_of_nonneg_left h1 z0
  have t3 : |2 * ((2 ^ 64 * L - z) * (2 ^ P * g)) + 2 * (z * (2 ^ P * g - A))| ≤ 2 * (l + N + 1) + 2 * z * (N + 1) := by
    rw [abs_le] at *
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2]
  have t4 := mul_le_mul p1 t3 (abs_nonneg _) p0
  rw [← abs_of_nonneg (by positivity : 0 ≤ w ^ n * (Y : ℝ) ^ n), ← abs_mul] at t4
  have t5 := abs_sub (2 ^ (P + 64) * h - K) (w ^ n * (Y : ℝ) ^ n * (2 * ((2 ^ 64 * L - z) * (2 ^ P * g)) + 2 * (z * (2 ^ P * g - A))))
  rw [show 2 ^ (P + 64) * (h - 2 * L * (w * Y) ^ n * g) - (K + w ^ n * (-(2 * z * Y ^ n) * A)) =
    2 ^ (P + 64) * h - K - w ^ n * (Y : ℝ) ^ n * (2 * ((2 ^ 64 * L - z) * (2 ^ P * g)) + 2 * (z * (2 ^ P * g - A))) by rw [pow_add, mul_pow]; ring]
  linarith only [t4, t5, h2]

/-- `|y·log y| ≤ 3/8 + y²`, and `3/8` up to 1. -/
theorem ylog_le {y : ℝ} (y0 : 0 < y) : |y * Real.log y| ≤ 3 / 8 + y ^ 2 ∧ (y ≤ 1 → |y * Real.log y| ≤ 3 / 8) := by
  have a : -(3 / 8) ≤ y * Real.log y := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 8) / y by positivity)
    have h3 : -1 ≤ Real.log (3 / 8) := by
      rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg]
      have := Real.exp_one_gt_d9
      exact (inv_anti₀ (by norm_num) (show (8 / 3 : ℝ) ≤ Real.exp 1 by linarith only [this])).trans (by norm_num)
    rw [Real.log_div (by norm_num) y0.ne'] at h
    have := mul_le_mul_of_nonneg_left h y0.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ y0.ne'] at this
    linarith only [this, mul_le_mul_of_nonneg_left h3 y0.le]
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos y0) y0.le
  refine ⟨abs_le.2 ⟨by linarith only [a, sq_nonneg y], by linarith only [b, y0]⟩, fun h => abs_le.2 ⟨a, ?_⟩⟩
  linarith only [mul_nonpos_of_nonneg_of_nonpos y0.le (Real.log_nonpos y0.le h)]

theorem ylog4_le {y : ℝ} (y0 : 0 < y) : |y * Real.log (y / 4)| ≤ |y * Real.log y| + 1387 / 1000 * y := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div y0.ne' (by norm_num), mul_sub, h4]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  have l0 := Mathri.Real.log2_pos; have l1 := Mathri.Real.log2_lt
  rw [abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left l1.le y0.le, y0]

/-! ## The checks -/

/-- `z²` times the tail. -/
theorem horY_spec {b : Bool} {n Ey : ℕ} (h : horY b n Ey = true) (ht : ((tailY n).all fun w => decodes w (mkRat (wz 200 w) (2 ^ 200))) = true)
    {v : Binary64} {Z : ℝ} (fv : Fin64 v) (hv : |val v - Z| ≤ 3 / 2 ^ 54) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1) :
    let r := hyV b v ((tailY n).map word)
    Fin64 r ∧ |val r| ≤ 1 ∧ |val r - Z * Z * rv 0 (tailY n) Z| + 4 * |val r| / 2 ^ 53 + 255 / 256 / 2 ^ 91 ≤ Ey / 2 ^ 200 := by
  intro r
  have p : (0 : ℝ) < 2 ^ 200 := by positivity
  unfold horY at h
  split at h
  case h_2 => simp at h
  rename_i s hs
  simp only [Option.bind_eq_some_iff] at hs
  obtain ⟨r1, hr1, q, hq, hs⟩ := hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have a : argY.Good 200 v Z := by
    refine ⟨fv, ?_, ?_, ?_⟩
    · show ((0 : ℤ) : ℝ) ≤ _; push_cast; positivity
    · show _ ≤ ((2 ^ 200 : ℤ) : ℝ); push_cast; linarith only [mul_le_mul_of_nonneg_right Z1 p.le]
    · show _ ≤ ((3 * 2 ^ 146 : ℕ) : ℝ); push_cast
      exact (mul_le_mul_of_nonneg_right hv p.le).trans (by norm_num)
  have g := mulI_ok (by norm_num) hs (sqI_ok (by norm_num) hq a) (horI_good (by norm_num) hr1 (goodL_words ht) a)
  rw [← rv_pv] at g
  have e : |val r - Z * Z * rv 0 (tailY n) Z| * 2 ^ 200 ≤ s.e := g.e
  have m : |Z * Z * rv 0 (tailY n) Z| * 2 ^ 200 ≤ mg s.lo s.hi := by
    have a1 : ((s.lo.natAbs : ℕ) : ℝ) = |(s.lo : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have a2 : ((s.hi.natAbs : ℕ) : ℝ) = |(s.hi : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [← abs_of_pos p, ← abs_mul, mg, Nat.cast_max, a1, a2]
    exact abs_le_max_abs_abs g.lo g.hi
  have t := mul_le_mul_of_nonneg_right (abs_add_le (val r - Z * Z * rv 0 (tailY n) Z) (Z * Z * rv 0 (tailY n) Z)) p.le
  rw [sub_add_cancel, add_mul] at t
  have h2' : (mg s.lo s.hi : ℝ) + s.e ≤ 2 ^ 200 := by exact_mod_cast h2
  refine ⟨g.fin, le_of_mul_le_mul_right (by linarith only [t, e, m, h2']) p, ?_⟩
  have d : (4 * (mg s.lo s.hi + s.e) : ℝ) ≤ ((4 * (mg s.lo s.hi + s.e) / 2 ^ 53 : ℕ) + 1) * 2 ^ 53 := by
    have := (Nat.lt_div_mul_add (a := 4 * (mg s.lo s.hi + s.e)) (b := 2 ^ 53) (by positivity)).le
    rw [← Nat.succ_mul] at this
    exact_mod_cast this
  have h1' : (s.e : ℝ) + (4 * (mg s.lo s.hi + s.e) / 2 ^ 53 : ℕ) + 2 ^ 109 ≤ Ey := by exact_mod_cast h1
  rw [le_div_iff₀ p]
  have d2 : 4 * (|val r| * 2 ^ 200) / 2 ^ 53 ≤ (4 * (mg s.lo s.hi + s.e) / 2 ^ 53 : ℕ) + 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [d, t, e, m]
  rw [show (|val r - Z * Z * rv 0 (tailY n) Z| + 4 * |val r| / 2 ^ 53 + 255 / 256 / 2 ^ 91) * 2 ^ 200 =
    |val r - Z * Z * rv 0 (tailY n) Z| * 2 ^ 200 + 4 * (|val r| * 2 ^ 200) / 2 ^ 53 + 255 * 2 ^ 101 by ring]
  linarith only [d2, h1', e]

private theorem log_part {W Yp Q E A e g y Y εE εA : ℝ} (W0 : 0 ≤ W) (W1 : W ≤ Yp) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 3 / 8 + Y ^ 2) (y0 : 0 ≤ y) (y1 : y ≤ Y)
    (hE : |e - E| ≤ εE) (hA : |g - A| ≤ εA) :
    W * (7840 * Q * e + (8000 * Q + 11096 * y) * (8 * g + e)) ≤ W * (7840 * Q * E + (8000 * Q + 11096 * y) * (8 * A + E)) +
      Yp * (980 * (3 + 8 * Y ^ 2) * εE + (3000 + 11096 * Y + 8000 * Y ^ 2) * (8 * εA + εE)) := by
  have E0 := (abs_nonneg _).trans hE
  have A0 := (abs_nonneg _).trans hA
  have a1 := mul_le_mul_of_nonneg_left (abs_le.1 hE).2 (by positivity : 0 ≤ 7840 * Q)
  have a2 := mul_le_mul_of_nonneg_left (show 8 * g + e - (8 * A + E) ≤ 8 * εA + εE by linarith only [(abs_le.1 hE).2, (abs_le.1 hA).2])
    (by positivity : 0 ≤ 8000 * Q + 11096 * y)
  have b1 := mul_le_mul_of_nonneg_right (show 7840 * Q ≤ 980 * (3 + 8 * Y ^ 2) by linarith only [Q1]) E0
  have b2 := mul_le_mul_of_nonneg_right (show 8000 * Q + 11096 * y ≤ 3000 + 11096 * Y + 8000 * Y ^ 2 by linarith only [Q1, y1]) (by positivity : 0 ≤ 8 * εA + εE)
  have c0 : 0 ≤ 980 * (3 + 8 * Y ^ 2) * εE + (3000 + 11096 * Y + 8000 * Y ^ 2) * (8 * εA + εE) := by
    have := y0.trans y1
    positivity
  have d := mul_le_mul_of_nonneg_left (show 7840 * Q * e + (8000 * Q + 11096 * y) * (8 * g + e) - (7840 * Q * E + (8000 * Q + 11096 * y) * (8 * A + E)) ≤
    980 * (3 + 8 * Y ^ 2) * εE + (3000 + 11096 * Y + 8000 * Y ^ 2) * (8 * εA + εE) by linarith only [a1, a2, b1, b2]) W0
  have f := mul_le_mul_of_nonneg_right W1 c0
  linarith only [d, f]

/-- The three parts of the error. -/
private theorem parts_le {π' κ B V sT t T' r D ρ ε : ℝ} (h1 : |B - V| ≤ r) (h2 : |V - sT * T'| ≤ D) (h3 : |π' * κ * sT - 1| ≤ ρ) (h4 : |t - T'| ≤ ε) (k0 : 0 ≤ π' * κ) (T0 : 0 ≤ T') :
    |π' * (κ * B) - t| ≤ π' * κ * (r + D) + ρ * T' + ε := by
  have a := mul_le_mul_of_nonneg_left (tri2 h1 h2) k0
  rw [← abs_of_nonneg k0, ← abs_mul, abs_of_nonneg k0] at a
  have b := mul_le_mul_of_nonneg_right h3 T0
  rw [← abs_of_nonneg T0, ← abs_mul, abs_of_nonneg T0] at b
  have := tri3 a b (ng h4)
  rwa [show π' * κ * (B - V + (V - sT * T')) + (π' * κ * sT - 1) * T' + -(t - T') = π' * (κ * B) - t by ring] at this

/-- The inequality of the checks, from the polynomials to the functions. -/
private theorem pos_arith {h1 h2 H1 H2 T g A e E W Yp Q y Y n εA εE ε1 ε2 eT dR S r : ℝ}
    (p2 : 0 ≤ 2 ^ 443 * (7840 * H2 - 7840 * n * H1 - W * 2 ^ 64 * (7840 * Q * E + (8000 * Q + 11096 * y) * (8 * A + E))) - 8000 * dR * T -
      (8000 * (2 ^ 199 * (248902613312231085230521944624 * S * r) + 2 ^ 496 * eT) + 2 ^ 443 * (7840 * (ε2 + n * ε1) +
        2 ^ 64 * (Yp * (980 * (3 + 8 * Y ^ 2) * εE + (3000 + 11096 * Y + 8000 * Y ^ 2) * (8 * εA + εE))) + 500 * 2 ^ 199)))
    (n0 : 0 ≤ n) (W0 : 0 ≤ W) (W1 : W ≤ Yp) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 3 / 8 + Y ^ 2) (y0 : 0 ≤ y) (y1 : y ≤ Y)
    (hE : |2 ^ 135 * e - E| ≤ εE) (hA : |2 ^ 135 * g - A| ≤ εA) (k1 : |2 ^ 199 * h1 - H1| ≤ ε1) (k2 : |2 ^ 199 * h2 - H2| ≤ ε2) :
    248902613312231085230521944624 / 2 ^ 96 * (S / 2 ^ 200) * (r / 2 ^ 200) + dR / 2 ^ 496 * (T / 2 ^ 199) + eT / 2 ^ 199 ≤
      1 / 2 ^ 53 * (98 / 100 * (h2 - n * h1) - W * (98 / 100 * Q * e + (Q + 1387 / 1000 * y) * (8 * g + e)) - 1 / 16) := by
  have l := log_part W0 W1 Q0 Q1 y0 y1 hE hA
  have m := mul_le_mul_of_nonneg_left (abs_le.1 k1).2 n0
  have m2 := (abs_le.1 k2).1
  have q : 8000 * (2 ^ 199 * (248902613312231085230521944624 * S * r) + 2 ^ 496 * eT) + 8000 * dR * T ≤
      2 ^ 443 * (2 ^ 199 * (7840 * (h2 - n * h1) - W * (7840 * Q * e + (8000 * Q + 11096 * y) * (8 * g + e)) - 500)) := by
    linear_combination p2 + 2 ^ 443 * 7840 * m2 + 2 ^ 443 * 7840 * m + 2 ^ 443 * 2 ^ 64 * l
  have f := div_le_div_of_nonneg_right q (by positivity : (0 : ℝ) ≤ 8000 * (2 ^ 496 * 2 ^ 199))
  refine (le_of_eq ?_).trans (f.trans (le_of_eq ?_)) <;> field_simp <;> ring

/-- **The checks in reals.** -/
theorem cellY_spec {n : ℕ} (c : CellY n) (hn : 2 ≤ n) {y : ℝ} (y0 : 0 < y) (g0 : 0 ≤ gR n y) (e0 : 0 ≤ eR n y) :
    ∃ q κ : ℝ, Fin64 (word (smJ n 23)) ∧ val (word (smJ n 23)) = q ∧ Fin64 (word (smJ n 24)) ∧ val (word (smJ n 24)) = -κ ∧ 0 ≤ q ∧ q ≤ 8 ∧ 1 ≤ κ ∧ κ ≤ 2 ^ 55 ∧
      (y * q ≤ 1 → (0 ≤ tYR n y ∧ hR (n + 1) y - n * hR n y ≤ 2 ^ 10 * tYR n y) ∧ ∀ {B : ℝ}, |B - rv 0 (rowY n) (y * q)| ≤ EyY n / 2 ^ 200 →
        |Real.pi * (κ * B) - tYR n y| + 1 / 2 ^ 53 * (y ^ (n - 1) * (|y * Real.log (y / 4)| * (8 * gR n y + eR n y))) + 1 / 2 ^ 57 ≤
          98 / 100 * (1 / 2 ^ 53 * (hR (n + 1) y - n * hR n y - y ^ (n - 1) * (|y * Real.log y| * eR n y)))) := by
  have h := c.pos
  have hf := c.fit
  simp only [posY, forceN_eq, forceZ_eq, force_eq, Int.ofNat_eq_natCast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8, h8', h9⟩ := h
  simp only [fitY, forceN_eq, forceZ_eq, force_eq, Bool.and_eq_true] at hf
  obtain ⟨-, ⟨t1, t2⟩, h10⟩ := hf
  obtain ⟨f1, v1⟩ := dec_val' h1
  obtain ⟨f2, v2⟩ := dec_val' h2
  rw [Int.cast_natCast] at v1
  rw [Int.cast_neg, Int.cast_natCast, neg_div] at v2
  set C := cY n
  set Y := YY n
  set S := (wz 200 (smJ n 24)).natAbs
  set N := NY n
  have C0 : (0 : ℝ) < C := by exact_mod_cast h3
  have h4' : (2 : ℝ) ^ 40 ≤ C * Y := by exact_mod_cast h4
  have h5' : (2 : ℝ) ^ 200 ≤ S := by exact_mod_cast h5
  have h6' : (S : ℝ) ≤ 2 ^ 255 := by exact_mod_cast h6
  have h7' : (C : ℝ) ≤ 2 ^ 43 := by exact_mod_cast h7
  have p : (0 : ℝ) < 2 ^ 200 := by positivity
  refine ⟨C / 2 ^ 40, S / 2 ^ 200, f1, v1, f2, v2, by positivity, ?_, ?_, ?_, fun hy => ?_⟩
  · rw [div_le_iff₀ (by positivity)]; exact h7'.trans (by norm_num)
  · rw [le_div_iff₀ p]; linarith only [h5']
  · rw [div_le_iff₀ p]; exact h6'.trans (by norm_num)
  have Y0 : (0 : ℝ) < Y := by
    by_contra hh
    have : (C : ℝ) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos C0.le (not_lt.1 hh)
    linarith only [this, h4', show (0 : ℝ) < 2 ^ 40 by positivity]
  have CY : (0 : ℝ) < C * Y := by positivity
  obtain ⟨w, hw⟩ : ∃ w, w = y / Y := ⟨_, rfl⟩
  have wy : w * Y = y := by rw [hw]; field_simp
  have yC : y * C ≤ 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_right hy (by positivity : (0 : ℝ) ≤ 2 ^ 40)
    rw [show y * (C / 2 ^ 40) * 2 ^ 40 = y * C by field_simp] at this
    exact this.trans (by norm_num)
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have aw : (C * Y : ℝ) * w = y * C := by rw [← wy]; ring
  have w1 : w ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ CY
    rw [aw, mul_one]; exact yC.trans h4'
  have wh : ((101 : ℤ) : ℝ) * w ≤ ((101 * 2 ^ 40 / ((C * Y : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    have a0 : (0 : ℤ) < ((C * Y : ℕ) : ℤ) := by
      have : (0 : ℝ) < ((C * Y : ℕ) : ℝ) := by push_cast; positivity
      exact_mod_cast this
    have k := (Int.lt_ediv_add_one_mul_self (101 * 2 ^ 40 : ℤ) a0).le
    have k' : (101 : ℝ) * 2 ^ 40 ≤ ((101 * 2 ^ 40 / ((C * Y : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (C * Y) := by exact_mod_cast k
    refine le_of_mul_le_mul_right (le_trans ?_ k') CY
    push_cast; linarith only [aw, yC]
  have w0' : 0 ≤ ((101 : ℤ) : ℝ) * w := by push_cast; positivity
  have p1 := posT_spec h8 w0' wh
  have p2 := posT_spec h9 w0' wh
  have p3 := posT_spec h8' w0' wh
  -- the logarithm
  obtain ⟨Q, hQ, Q1, Q2, Q3⟩ : ∃ Q, ev (lq Y (101 * 2 ^ 40 / ((C * Y : ℕ) : ℤ) + 1)) w = 8 * Q ∧ |y * Real.log y| ≤ Q ∧ 0 ≤ Q ∧ Q ≤ 3 / 8 + Y ^ 2 := by
    obtain ⟨l1, l2⟩ := ylog_le y0
    have yY : y ≤ Y := by rw [← wy]; exact mul_le_of_le_one_left Y0.le w1
    by_cases hh : (101 * 2 ^ 40 / ((C * Y : ℕ) : ℤ) + 1 : ℤ) * (Y : ℤ) ≤ 101
    · refine ⟨3 / 8, by rw [lq, ite_eq_left hh]; simp [ev]; norm_num, l2 ?_, by norm_num, by linarith only [sq_nonneg (Y : ℝ)]⟩
      have hh' : ((101 * 2 ^ 40 / ((C * Y : ℕ) : ℤ) + 1 : ℤ) : ℝ) * Y ≤ 101 := by exact_mod_cast hh
      have := (mul_le_mul_of_nonneg_right wh Y0.le).trans hh'
      push_cast at this
      linarith only [this, wy]
    · refine ⟨3 / 8 + y ^ 2, by rw [lq, ite_eq_right hh]; simp only [ev]; push_cast; rw [← wy]; ring, l1, by positivity, ?_⟩
      linarith only [pow_le_pow_left₀ y0.le yY 2]
  have g1 := g_near (by omega) t1 w0 w1
  have e1 := e_near (by omega) t1 t2 w0 w1
  have k1 := h_near (by omega) t1 w0 w1
  have k2 := h_near (by omega) t2 w0 w1
  have k3 := t_near (by omega) t1 w0 w1
  have ft := fitOK_spec h10 (w := y * (C / 2 ^ 40)) (by push_cast; positivity) (by push_cast; linarith only [hy])
  rw [show ((((0 : ℤ) : ℝ) + ((2 ^ 40 : ℤ) : ℝ) * (y * (C / 2 ^ 40))) / (((C : ℤ) * (Y : ℤ) : ℤ) : ℝ)) = w by
    push_cast; rw [hw]; field_simp; ring] at ft
  rw [wy] at g1 e1 k1 k2 k3
  have hyY : y ≤ Y := by rw [← wy]; exact mul_le_of_le_one_left Y0.le w1
  have hW : w ^ (n - 1) * (Y : ℝ) ^ (n - 1) = y ^ (n - 1) := by rw [← mul_pow, wy]
  have W0 : 0 ≤ y ^ (n - 1) := by positivity
  have W1 : y ^ (n - 1) ≤ (Y : ℝ) ^ (n - 1) := pow_le_pow_left₀ y0.le hyY _
  have hB := ylog4_le y0
  obtain ⟨π0, π1⟩ := Mathri.Real.pi_mem96
  simp only [ev_add, ev_smul, ev_shift, ev_mul, ev, hQ] at p1 p2 p3
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ 200 / (2 ^ n * (n - 1).factorial) := ⟨_, rfl⟩
  rw [← hs] at p2
  rw [show (2 ^ 200 / (2 ^ n * ((n - 1).factorial : ℤ)) : ℤ) = ((s : ℕ) : ℤ) by rw [hs]; push_cast; rfl, Int.cast_natCast] at ft
  obtain ⟨dR, hdR⟩ : ∃ d, d = (((248902613312231085230521944621 * (S * s) : ℕ) : ℤ) - 2 ^ 496).natAbs + 3 * (S * s) := ⟨_, rfl⟩
  rw [← hdR] at p2
  have dR1 : (dR : ℝ) = |248902613312231085230521944621 * ((S : ℝ) * s) - 2 ^ 496| + 3 * (S * s) := by
    rw [hdR, Nat.cast_add, show ((((248902613312231085230521944621 * (S * s) : ℕ) : ℤ) - 2 ^ 496 : ℤ).natAbs : ℝ) =
      ((((248902613312231085230521944621 * (S * s) : ℕ) : ℤ) - 2 ^ 496 : ℤ).natAbs : ℤ) from rfl, ← Int.abs_eq_natAbs, Int.cast_abs]
    push_cast; congr 2; norm_num
  set A := ev (serA 135 Y n N) w
  set E := ev (serE 135 Y n N) w
  set H1 := ev (serK 135 Y n N) w
  set H2 := ev (serK 135 Y (n + 1) N) w
  set T := ev (serT 135 Y n N) w
  have T0 : 0 ≤ T := by push_cast at p1; linarith only [p1, Nat.cast_nonneg (α := ℝ) (errT 135 Y n N)]
  have z := pos_arith (h1 := hR n y) (h2 := hR (n + 1) y) (H1 := H1) (H2 := H2) (T := T) (g := gR n y) (A := A) (e := eR n y) (E := E) (W := y ^ (n - 1)) (Yp := (Y : ℝ) ^ (n - 1))
    (Q := Q) (y := y) (Y := Y) (n := n) (εA := N + 1) (εE := (n + Y) * (N + 1)) (ε1 := errK 135 Y n N) (ε2 := errK 135 Y (n + 1) N) (eT := errT 135 Y n N) (dR := dR) (S := S) (r := EyY n + efY n)
    (by rw [← hW, ← wy]; refine p2.trans_eq ?_; push_cast; ring) (Nat.cast_nonneg n) W0 W1 Q2 Q3 y0.le hyY e1 g1 k1 k2
  refine ⟨?_, fun {B} hB' => ?_⟩
  · have := (abs_le.1 k3).1
    push_cast at p1 p3
    refine ⟨?_, le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ (135 + 64))⟩
    swap
    · have m := mul_le_mul_of_nonneg_left (abs_le.1 k1).1 (Nat.cast_nonneg (α := ℝ) n)
      linarith only [p3, this, m, (abs_le.1 k2).2]
    exact nonneg_of_mul_nonneg_right (by linarith only [this, p1] : 0 ≤ 2 ^ (135 + 64) * tYR n y) (by positivity)
  have P : (0 : ℝ) < 2 ^ 199 := by positivity
  have S0 : (0 : ℝ) < S := lt_of_lt_of_le p h5'
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have r3 : |Real.pi * (S / 2 ^ 200) * (s / 2 ^ 200) - 1| ≤ (dR : ℝ) / 2 ^ 496 := by
    have Ss : 0 ≤ (S : ℝ) * s := mul_nonneg S0.le s0
    have a := mul_le_mul_of_nonneg_right π0 Ss
    have b := mul_le_mul_of_nonneg_right π1 Ss
    have e : |(Real.pi * 2 ^ 96 - 248902613312231085230521944621) * ((S : ℝ) * s)| ≤ 3 * ((S : ℝ) * s) := by
      rw [abs_mul, abs_of_nonneg Ss]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) Ss
      · linarith only [π0]
      · linarith only [π1]
    have f := tri2 e (le_refl |248902613312231085230521944621 * ((S : ℝ) * s) - 2 ^ 496|)
    rw [add_comm (3 * ((S : ℝ) * s)), ← dR1] at f
    rw [le_div_iff₀ (by positivity), ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 496), ← abs_mul]
    refine le_trans (le_of_eq ?_) f
    congr 1; field_simp; ring
  have r4 : |tYR n y - T / 2 ^ 199| ≤ (errT 135 Y n N : ℝ) / 2 ^ 199 := by
    rw [le_div_iff₀ P, ← abs_of_pos P, ← abs_mul, abs_of_pos P]
    refine le_trans (le_of_eq ?_) k3
    congr 1; field_simp
  have m := parts_le hB' ft r3 r4 (by positivity) (by positivity)
  have n1 : Real.pi * (S / 2 ^ 200) * (EyY n / 2 ^ 200 + efY n / 2 ^ 200) ≤
      248902613312231085230521944624 / 2 ^ 96 * (S / 2 ^ 200) * ((EyY n + efY n) / 2 ^ 200) := by
    rw [← add_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (π1.trans (by norm_num)) (by positivity)) (by positivity)
  have q1 := mul_le_mul_of_nonneg_right Q1 e0
  have q2 := mul_le_mul_of_nonneg_right (hB.trans (add_le_add Q1 le_rfl)) (by positivity : 0 ≤ 8 * gR n y + eR n y)
  have q3 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0 : ℝ) ≤ 98 / 100)) q2) W0
  generalize |y * Real.log (y / 4)| = L2 at *
  generalize |y * Real.log y| = L1 at *
  clear * - m n1 z q3
  linarith only [m, n1, z, q3]

/-- **The kernel against the function**: the error, `2^-50` of the second word more, and that of the term with the logarithm. -/
theorem py_ok (b : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 32) (hx : val x ^ 2 * val (word (smJ n 23)) ≤ 1)
    (g0 : 0 ≤ gR n (val x ^ 2)) (e0 : 0 ≤ eR n (val x ^ 2)) {P : Binary64 × Binary64} {X : ℝ} (hP : RelP P X 40) (hX : X ≤ 2 ^ 16) :
    let p := pyV b x P (word (smY n 1)) ((tailY n).map word) (word (smJ n 23)) (word (smJ n 24))
    let y := val x ^ 2
    Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1| ≤ 2 ^ 60 ∧ |val p.2| ≤ 2 ^ 60 ∧ (0 ≤ tYR n y ∧ hR (n + 1) y - n * hR n y ≤ 2 ^ 10 * tYR n y) ∧
      Real.pi * X * (|val p.1 + val p.2 + tYR n y / (Real.pi * X)| + |val p.2| / 2 ^ 50) +
        1 / 2 ^ 53 * (y ^ (n - 1) * (|y * Real.log (y / 4)| * (8 * gR n y + eR n y))) + 1 / 2 ^ 57 ≤
          98 / 100 * (1 / 2 ^ 53 * (hR (n + 1) y - n * hR n y - y ^ (n - 1) * (|y * Real.log y| * eR n y))) := by
  intro p y
  have c := Cert.FitSmY.ok n h2 h15
  obtain ⟨q, κ, f1, v1, f2, v2, q0, q1, k0, k1, k⟩ := cellY_spec c h2 (y := y) (by positivity) g0 e0
  rw [v1] at hx
  obtain ⟨t0, k⟩ := k hx
  have hf := c.fit
  simp only [fitY, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, at'⟩, -⟩ := hf
  have z := zyV_ok b fx h0.le h1 f1 (by rw [v1]; exact q0) (by rw [v1]; exact q1) (by rw [v1]; exact hx)
  rw [v1] at z
  set Z := val x ^ 2 * q with hZ
  have Z0 : 0 ≤ Z := by positivity
  have Z1 : |Z| ≤ 1 := by rw [abs_of_nonneg Z0]; exact hx
  have zh : |val (zyV b x (word (smJ n 23))).1 - Z| ≤ 3 / 2 ^ 54 := by
    have := tri2 z.e (ng z.l)
    rw [show val (zyV b x (word (smJ n 23))).1 + val (zyV b x (word (smJ n 23))).2 - Z + -val (zyV b x (word (smJ n 23))).2 =
      val (zyV b x (word (smJ n 23))).1 - Z by ring] at this
    exact this.trans (by norm_num)
  obtain ⟨t1, t2, t3⟩ := horY_spec (b := b) (Ey := EyY n) (by cases b; exacts [c.hor0, c.hor1]) at' z.fh zh Z0 hx
  obtain ⟨fc, vc⟩ := dec_val a1
  have c1 : |val (word (smY n 1))| ≤ 1 := by
    rw [vc, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200), div_le_one (by positivity)]; exact (natAbs_le a2).trans (by norm_num)
  have m := polY_ok b z Z1 fc c1 t1 t2
  set h := hyV b (zyV b x (word (smJ n 23))).1 ((tailY n).map word)
  have hh0 := abs_nonneg (val h)
  have u := quot_ok b (C := κ) hP hX m ((tri3 (abs_one (α := ℝ)).le (mul_le' Z1 c1) t2).trans (by norm_num)) (by positivity) (by linarith only [t2]) f2
    (by rw [v2, abs_neg, abs_of_nonneg (by linarith only [k0])]) k0 k1
  rw [v2] at u
  have X1 := hP.1
  have Xp : 0 < X := by linarith only [X1]
  have κp : 0 < κ := by linarith only [k0]
  have kX : κ / X ≤ 2 ^ 55 := (div_le_self κp.le X1).trans k1
  have kX0 : 0 < κ / X := by positivity
  have rw0 : rv 0 (rowY n) Z = 1 + Z * val (word (smY n 1)) + Z * Z * rv 0 (tailY n) Z := by
    show val (word (smY n 0)) + Z * (val (word (smY n 1)) + Z * rv 0 (tailY n) Z) = _
    rw [a0, one_ok.2]; ring
  have w : pyV b x P (word (smY n 1)) ((tailY n).map word) (word (smJ n 23)) (word (smJ n 24)) = p := rfl
  change Pb p _ _ _ _ at u
  have ue := u.e
  have ul := u.l
  set s := val p.1 + val p.2
  -- the two ends
  have key : ∀ d : ℝ, |d| ≤ 1 / 2 ^ 99 → |-(s * X / κ) + d - rv 0 (rowY n) Z| ≤ EyY n / 2 ^ 200 := fun d hd => by
    have e1 : |s * X / κ + (1 + Z * val (word (smY n 1)) + val h)| ≤ 17 / 16 * ((3 * |val h| + 1 / 2 ^ 40) / 2 ^ 53) + 1 / 2 ^ 92 := by
      rw [show s * X / κ + (1 + Z * val (word (smY n 1)) + val h) = (s - (1 + Z * val (word (smY n 1)) + val h) * -κ / X) * (X / κ) by field_simp; ring,
        abs_mul, abs_of_pos (show 0 < X / κ by positivity)]
      refine (mul_le_mul_of_nonneg_right ue (by positivity)).trans (le_of_eq ?_)
      field_simp
    have := tri3 (ng e1) (le_refl |val h - Z * Z * rv 0 (tailY n) Z|) hd
    rw [rw0, show -(s * X / κ) + d - (1 + Z * val (word (smY n 1)) + Z * Z * rv 0 (tailY n) Z) =
      -(s * X / κ + (1 + Z * val (word (smY n 1)) + val h)) + (val h - Z * Z * rv 0 (tailY n) Z) + d by ring]
    exact this.trans (by linarith only [t3, hh0])
  have hκ : 0 < Real.pi * κ := by positivity
  have a1 := k (key (1 / 2 ^ 99) (by rw [abs_of_pos (by positivity)]))
  have a2 := k (key (-(1 / 2 ^ 99)) (by rw [abs_neg, abs_of_pos (by positivity)]))
  have b1 : |Real.pi * (s * X) + tYR n y| + Real.pi * κ / 2 ^ 99 ≤
      max |Real.pi * (κ * (-(s * X / κ) + 1 / 2 ^ 99)) - tYR n y| |Real.pi * (κ * (-(s * X / κ) + -(1 / 2 ^ 99))) - tYR n y| := by
    rw [show Real.pi * (κ * (-(s * X / κ) + 1 / 2 ^ 99)) - tYR n y = -(Real.pi * (s * X) + tYR n y) + Real.pi * κ / 2 ^ 99 by field_simp; ring,
      show Real.pi * (κ * (-(s * X / κ) + -(1 / 2 ^ 99))) - tYR n y = -(Real.pi * (s * X) + tYR n y) - Real.pi * κ / 2 ^ 99 by field_simp; ring]
    generalize Real.pi * (s * X) + tYR n y = a
    have c0 : 0 < Real.pi * κ / 2 ^ 99 := by positivity
    generalize Real.pi * κ / 2 ^ 99 = c at *
    rcases le_total 0 a with ha | ha
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_of_nonneg ha, abs_of_nonpos (by linarith only [ha, c0])]; linarith only
    · refine le_trans ?_ (le_max_left _ _)
      rw [abs_of_nonpos ha, abs_of_nonneg (by linarith only [ha, c0])]
  have b2 : Real.pi * X * (|s + tYR n y / (Real.pi * X)| + |val p.2| / 2 ^ 50) ≤ |Real.pi * (s * X) + tYR n y| + Real.pi * κ / 2 ^ 99 := by
    have pX : 0 < Real.pi * X := by positivity
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [← abs_of_pos pX, ← abs_mul, abs_of_pos pX]; congr 1; field_simp
    · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ul (by positivity)) pX.le).trans (le_of_eq ?_)
      field_simp
  refine ⟨u.fh, u.fl, u.h.trans (by linarith only [kX]), ul.trans (by linarith only [kX]), t0, ?_⟩
  have b3 := b2.trans b1
  rcases max_cases |Real.pi * (κ * (-(s * X / κ) + 1 / 2 ^ 99)) - tYR n y| |Real.pi * (κ * (-(s * X / κ) + -(1 / 2 ^ 99))) - tYR n y| with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e] at b3; linarith only [b3, a1]
  · rw [e] at b3; linarith only [b3, a2]

end Mathri.Special.BesselN.F64
