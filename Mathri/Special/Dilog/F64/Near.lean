/-
The binary64 `dilog` next to `1` (docs/dilog.md): `Li₂(1 - t) = π²/6 - log(1 - t)·log|t| - Li₂(t)` for `|t| ≤ 1/8`
(`near_spec`), with the logarithm `log|t|` as a pair.
-/
module

public import Mathri.Special.Dilog.F64.Small
import Mathri.Special.F64.SLRun
import Mathri.Special.Dilog.Bounds
import Mathri.Special.Dilog.F64.Cert.Runs
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Real FloatLib.Floats Finset

set_option exponentiation.threshold 2000

/-! ## The function -/

/-- `Li₂` across `1`. -/
theorem dilog_one_sub {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 1) :
    dilog (1 - t) = Real.pi ^ 2 / 6 - Real.log (1 - t) * Real.log |t| - dilog t := by
  obtain ⟨t1, t2⟩ := abs_lt.1 h1
  rcases lt_or_gt_of_ne h0 with h | h
  · have a := dilog_gt_one (x := 1 - t) (by linarith only [h])
    have b := dilog_landen h
    rw [abs_of_neg h, a, b, show 1 - t - 1 = -t by ring, show -t / (1 - t) = t / (t - 1) by
      rw [← neg_sub t 1, neg_div_neg_eq]]
    ring
  · have a := dilog_reflect (x := 1 - t) (by linarith only [t2]) (by linarith only [h])
    rw [sub_sub_cancel] at a
    rw [abs_of_pos h, a]

/-- The coefficients of `(-log(1 - t) - t)/t²`. -/
def aC (k : ℕ) : ℚ := 1 / ((k : ℚ) + 2)

/-- `-log(1 - t) = t + t²·Σ aC k·t^k`. -/
theorem log_aC {t : ℝ} (n : ℕ) (ht : |t| ≤ 1 / 7) :
    |-Real.log (1 - t) - (t + t ^ 2 * ∑ j ∈ range n, (aC j : ℝ) * t ^ j)| ≤ (1 / 7) ^ n * (1 / 6) * |t| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := t) (by linarith only [ht]) (n + 1)
  have e : ∑ i ∈ range (n + 1), t ^ (i + 1) / ((i : ℝ) + 1) = t + t ^ 2 * ∑ j ∈ range n, (aC j : ℝ) * t ^ j := by
    unfold aC
    rw [sum_range_succ', mul_sum, add_comm]
    congr 1
    · norm_num
    · refine sum_congr rfl fun j _ => ?_
      push_cast; ring
  rw [e] at h
  have t0 := abs_nonneg t
  rw [← abs_neg, show -(-Real.log (1 - t) - (t + t ^ 2 * ∑ j ∈ range n, (aC j : ℝ) * t ^ j)) =
    (t + t ^ 2 * ∑ j ∈ range n, (aC j : ℝ) * t ^ j) + Real.log (1 - t) by ring]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith only [ht]), pow_succ, pow_succ]
  have p := pow_le_pow_left₀ t0 ht n
  have p1 : |t| ^ n * |t| * |t| ≤ (1 / 7) ^ n * |t| * (1 / 7) :=
    mul_le_mul (mul_le_mul_of_nonneg_right p t0) ht t0 (by positivity)
  have p2 : (1 / 7 : ℝ) ^ n * (1 / 6) * |t| * (6 / 7) ≤ (1 / 7) ^ n * (1 / 6) * |t| * (1 - |t|) :=
    mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
  linarith only [p1, p2]

/-! ## The program -/

set_option maxRecDepth 4000 in
private theorem nearIdeal (t rh d : Binary64) (T R D : ℝ) :
    (SL.irun nearOps [t, rh, d] [T, R, D]).getD 0 0 + (SL.irun nearOps [t, rh, d] [T, R, D]).getD 3 0 =
      val (SL.word wP6h) + val (SL.word wP6l) + T * ((R + D) + val (SL.word 0xbff0000000000000)) +
        T ^ 2 * ((R + D) * evw aW T - evw bW T) := by
  simp only [nearOps, aW, bW, wP6h, wP6l, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, evw]
  ring

set_option maxRecDepth 4000 in
private theorem nearIdealN (t rh d : Binary64) (T R D : ℝ) :
    (SL.irun nearOpsN [t, rh, d] [T, R, D]).getD 0 0 + (SL.irun nearOpsN [t, rh, d] [T, R, D]).getD 3 0 =
      val (SL.word wP6h) + val (SL.word wP6l) + T * ((R + D) + val (SL.word 0xbff0000000000000)) +
        T ^ 2 * ((R + D) * evw aW T - evw bW T) := by
  simp only [nearOpsN, aW, bW, wP6h, wP6l, SL.irun, SL.Op.ideal, SL.Op.eval, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, evw]
  ring

private theorem ok_a : polyNear 100 aC 24 aW 3 1 (13 * 2 ^ 46) = true := by decide +kernel
private theorem ok_b : polyNear 100 bC 24 bW 3 1 (2 ^ 50) = true := by decide +kernel

private theorem pi6 : |Real.pi ^ 2 / 6 - (val (SL.word wP6h) + val (SL.word wP6l))| ≤ 1 / 2 ^ 100 := by
  obtain ⟨-, v1⟩ := of_decodes (decodes_dq (w := wP6h) (by decide +kernel))
  obtain ⟨-, v2⟩ := of_decodes (decodes_dq (w := wP6l) (by decide +kernel))
  have p0 : (0 : ℝ) ≤ piLo270 := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ piLo270)
  have t1 := pow_le_pow_left₀ p0 piLo270_lt.le 2
  have t2 := pow_le_pow_left₀ Real.pi_pos.le lt_piHi270.le 2
  have h1 : ((dq wP6h + dq wP6l - 1 / 2 ^ 100 : ℚ) : ℝ) ≤ ((piLo270 ^ 2 / 6 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  have h2 : ((piHi270 ^ 2 / 6 : ℚ) : ℝ) ≤ ((dq wP6h + dq wP6l + 1 / 2 ^ 100 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  push_cast at h1 h2
  rw [show val (SL.word wP6h) = _ from v1, show val (SL.word wP6l) = _ from v2, abs_le]
  constructor <;> linarith only [t1, t2, h1, h2]

private theorem mone : val (SL.word 0xbff0000000000000) = -1 := by
  have := (of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)).2; push_cast at this; exact this

private theorem lg {t : ℝ} {k : ℕ} (h1 : 1 / 2 ^ (k + 1) ≤ |t|) (h2 : |t| ≤ 1 / 2 ^ k) :
    -Real.log |t| ≤ (k + 1) * Real.log 2 ∧ k * Real.log 2 ≤ -Real.log |t| := by
  have hp : 0 < |t| := lt_of_lt_of_le (by positivity) h1
  have a := Real.log_le_log (by positivity) h1
  have b := Real.log_le_log hp h2
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at a b
  push_cast at a
  constructor <;> linarith only [a, b]

private theorem k_le : ∀ k : ℕ, 3 ≤ k → ((k : ℝ) + 1) ≤ 1 / 2 * 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => push_cast; rw [pow_succ]; have : (3 : ℝ) ≤ n := by exact_mod_cast hn
                    linarith only [ih, this]

/-- The polynomials against the function. -/
private theorem approx {t L W V : ℝ} (ht : |t| ≤ 1 / 8) (hL : |t * L| ≤ 35 / 100)
    (hW : |W - ∑ j ∈ range 24, (aC j : ℝ) * t ^ j| ≤ 13 / 2 ^ 54) (hV : |V - ∑ j ∈ range 24, (bC j : ℝ) * t ^ j| ≤ 1 / 2 ^ 50) :
    |(t * (L + -1) + t ^ 2 * (L * W - V)) - (-Real.log (1 - t) * L - dilog t)| ≤ 42 / 100 / 2 ^ 53 := by
  have h1 := log_aC 24 (t := t) (by linarith only [ht])
  have h2 := dilog_bC 24 ht (by norm_num)
  set A := ∑ j ∈ range 24, (aC j : ℝ) * t ^ j
  set B := ∑ j ∈ range 24, (bC j : ℝ) * t ^ j
  set lo := Real.log (1 - t)
  have t0 := abs_nonneg t
  have L1 : |(-lo - (t + t ^ 2 * A)) * L| ≤ 1 / 2 ^ 60 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg L)).trans ?_
    rw [show (1 / 7 : ℝ) ^ 24 * (1 / 6) * |t| * |L| = (1 / 7) ^ 24 * (1 / 6) * |t * L| by rw [abs_mul]; ring]
    norm_num at hL ⊢; linarith only [hL]
  have L2 : |t * L * (t * (W - A))| ≤ 35 / 100 * (1 / 8 * (13 / 2 ^ 54)) := by
    rw [abs_mul (t * L), abs_mul t (W - A)]
    exact mul_le_mul hL (mul_le_mul ht hW (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
  have L3 : |t * (t * (V - B))| ≤ 1 / 8 * (1 / 8 * (1 / 2 ^ 50)) := by
    rw [abs_mul t (t * (V - B)), abs_mul t (V - B)]
    exact mul_le_mul ht (mul_le_mul ht hV (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
  rw [show (t * (L + -1) + t ^ 2 * (L * W - V)) - (-lo * L - dilog t) =
    (t * L * (t * (W - A)) - t * (t * (V - B))) + ((dilog t - (t + t ^ 2 * B)) - (-lo - (t + t ^ 2 * A)) * L) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  norm_num at L1 L2 L3 h2 ⊢
  linarith only [L1, L2, L3, h2, ht]

/-- `1 ≤ Li₂(1 - t) ≤ 3`. -/
private theorem big {t : ℝ} (h0 : t ≠ 0) (ht : |t| ≤ 1 / 8) (hL : |t * Real.log (|t|)| ≤ 35 / 100) :
    1 ≤ dilog (1 - t) ∧ dilog (1 - t) ≤ 3 := by
  rw [dilog_one_sub h0 (by linarith only [ht])]
  have h1 := log_aC 0 (t := t) (by linarith only [ht])
  have h2 := dilog_bC 0 (t := t) ht (by norm_num)
  rw [sum_range_zero, mul_zero, add_zero] at h1 h2
  have p := pi_sq_bounds
  obtain ⟨h3, h3'⟩ := p
  set L := Real.log |t|
  have e1 : |(-Real.log (1 - t) - t) * L| ≤ 1 / 6 * (35 / 100) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg L)).trans ?_
    rw [pow_zero, one_mul, mul_assoc, ← abs_mul]; linarith only [hL]
  obtain ⟨a1, a1'⟩ := abs_le.1 e1
  obtain ⟨a2, a2'⟩ := abs_le.1 hL
  obtain ⟨a3', a3⟩ := abs_le.1 h2
  obtain ⟨a4', a4⟩ := abs_le.1 ht
  norm_num at a3 a3'
  have : -Real.log (1 - t) * L = (-Real.log (1 - t) - t) * L + t * L := by ring
  have h4 : Real.pi ^ 2 / 3 = Real.pi ^ 2 / 6 * 2 := by ring
  norm_num at h3 h3'
  constructor
  · linarith only [a1, a2, a3, a4, ht, this, h3, h4]
  · linarith only [a1', a2', a3', a4', ht, this, h3', h4]

/-- **`Li₂(1 - t)`** for `2^-53 ≤ |t| ≤ 1/8`. -/
theorem near_spec (b : Bool) {t rh d : Binary64} {k : ℕ} (hk : k < 50) (ft : Fin64 t) (fr : Fin64 rh) (fd : Fin64 d)
    (hg : ∃ n : ℤ, val t * 2 ^ 53 = n) (h1 : 1 / 2 ^ (k + 3 + 1) ≤ |val t|) (h2 : |val t| ≤ 1 / 2 ^ (k + 3))
    (e1 : |val rh + val d - Real.log (|val t|)| ≤ |Real.log (|val t|)| / 2 ^ 61) (e2 : |val d| ≤ |Real.log (|val t|)| / 2 ^ 11) :
    Fin64 (nearF b t rh d) ∧ |val (nearF b t rh d) - dilog (1 - val t)| ≤ ulp (dilog (1 - val t)) := by
  obtain ⟨l1, l2⟩ := lg h1 h2
  have g1 := Real.log_two_gt_d9
  have g2 := Real.log_two_lt_d9
  have t0 : 0 < |val t| := lt_of_lt_of_le (by positivity) h1
  have t8 : |val t| ≤ 1 / 8 := h2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul, pow_add]
    have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := k); linarith only [this])
  push_cast at l1 l2
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set L := Real.log |val t| with hLd
  have hLa : |L| = -L := abs_of_nonpos (by nlinarith only [l2, g1, k0])
  have la : |L| ≤ ((k : ℝ) + 4) * (693148 / 10 ^ 6) := by rw [hLa]; nlinarith only [l1, g2, k0]
  have lb : ((k : ℝ) + 3) * (693147 / 10 ^ 6) ≤ |L| := by rw [hLa]; nlinarith only [l2, g1, k0]
  have hL : |val t * L| ≤ 35 / 100 := by
    rw [abs_mul]
    refine (mul_le_mul h2 la (abs_nonneg _) (by positivity)).trans ?_
    have := k_le (k + 3) (by omega)
    push_cast at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [this]
  have hR : |val rh - (L - val d)| ≤ |L| / 2 ^ 61 := by rw [show val rh - (L - val d) = val rh + val d - L by ring]; exact e1
  -- the inputs
  have G : SL.Goods 1 (nearAV (k + 3)) [t, rh, d] [val t, val rh, L - val rh] := by
    have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
    have q1 : (2 : ℝ) ^ (256 - (k + 3)) = 1 / 2 ^ (k + 3) * 2 ^ 256 := by
      rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
    have q2 : (2 : ℝ) ^ (255 - (k + 3)) = 1 / 2 ^ (k + 3 + 1) * 2 ^ 256 := by
      rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add]; congr 1; omega
    have up : ∀ n m : ℕ, 0 < m → (n : ℝ) / m ≤ ((n / m + 1 : ℕ) : ℝ) := fun n m hm => by
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_iff₀ hm']
      have := (Nat.lt_div_mul_add (a := n) hm).le
      have h : n ≤ (n / m + 1) * m := by linarith only [this]
      exact_mod_cast h
    have dn : ∀ n m : ℕ, 0 < m → ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := fun n m _ => Nat.cast_div_le
    have r1 := abs_sub_abs_le_abs_sub (val rh) L
    have r2 := abs_sub_abs_le_abs_sub L (val rh)
    have r3 : |L - val rh| ≤ |L| / 2 ^ 11 + |L| / 2 ^ 61 := by
      rw [show L - val rh = val d - (val rh + val d - L) by ring]
      exact (abs_sub _ _).trans (add_le_add e2 e1)
    rw [abs_sub_comm] at r1
    refine ⟨good_of ft ?_ ?_ ?_ (fun _ => hg), good_of fr ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)),
      good_of fd ?_ ?_ ?_ (fun h => absurd h (lt_irrefl _)), trivial⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat, q1]; exact mul_le_mul_of_nonneg_right h2 S0.le
    · rw [Nat.cast_pow, Nat.cast_ofNat, q2]; exact mul_le_mul_of_nonneg_right h1 S0.le
    · rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]
    · refine le_trans ?_ (up _ _ (by norm_num))
      push_cast
      have : |val rh| ≤ ((k : ℝ) + 4) * (7 / 10) := by norm_num at r1 r3 la; linarith only [r1, r3, la, k0]
      have := mul_le_mul_of_nonneg_right this S0.le
      refine this.trans (le_of_eq (by ring))
    · refine (dn _ _ (by norm_num)).trans ?_
      push_cast
      have : ((k : ℝ) + 3) * (69 / 100) ≤ |val rh| := by norm_num at r2 r3 lb; linarith only [r2, r3, lb, k0]
      have := mul_le_mul_of_nonneg_right this S0.le
      refine le_trans (le_of_eq (by ring)) this
    · rw [sub_self, abs_zero, zero_mul, Nat.cast_zero]
    · refine le_trans ?_ (up _ _ (by norm_num))
      push_cast
      have : |L - val rh| ≤ ((k : ℝ) + 4) * (35 / 10 ^ 5) := by norm_num at r3 la ⊢; linarith only [r3, la, k0]
      have := mul_le_mul_of_nonneg_right this S0.le
      refine this.trans (le_of_eq (by ring))
    · rw [Nat.cast_zero]; positivity
    · refine le_trans ?_ (up _ _ (by norm_num))
      push_cast
      have : |val d - (L - val rh)| ≤ ((k : ℝ) + 4) * (7 / 10) / 2 ^ 61 := by
        rw [show val d - (L - val rh) = val rh + val d - L by ring]
        exact e1.trans (div_le_div_of_nonneg_right (by linarith only [la, k0]) (by positivity))
      have := mul_le_mul_of_nonneg_right this S0.le
      refine this.trans (le_of_eq (by ring))
  have ha := polyNear_spec ok_a (t := val t) (by push_cast; norm_num at t8 ⊢; exact t8)
  have hb := polyNear_spec ok_b (t := val t) (by push_cast; norm_num at t8 ⊢; exact t8)
  have key := approx t8 hL (ha.trans (by norm_num)) (hb.trans (by norm_num))
  have hne : val t ≠ 0 := abs_pos.1 t0
  obtain ⟨hV, hub⟩ := big hne t8 hL
  have hF := dilog_one_sub hne (by linarith only [t8])
  have hP := pi6
  have fin : ∀ ops : List SL.Op, outOK ops (nearAV (k + 3)) 3 (2 ^ 201) = true →
      (SL.irun ops [t, rh, d] [val t, val rh, L - val rh]).getD 0 0 + (SL.irun ops [t, rh, d] [val t, val rh, L - val rh]).getD 3 0 =
        val (SL.word wP6h) + val (SL.word wP6l) + val t * ((val rh + (L - val rh)) + val (SL.word 0xbff0000000000000)) +
          val t ^ 2 * ((val rh + (L - val rh)) * evw aW (val t) - evw bW (val t)) →
      Fin64 ((SL.run ops [t, rh, d]).getD 3 (SL.word 0) + (SL.run ops [t, rh, d]).getD 0 (SL.word 0)) ∧
        |val ((SL.run ops [t, rh, d]).getD 3 (SL.word 0) + (SL.run ops [t, rh, d]).getD 0 (SL.word 0)) - dilog (1 - val t)| ≤
          ulp (dilog (1 - val t)) := by
    intro ops ho hi
    obtain ⟨f0, f3, a1, a2⟩ := out_spec ho G
    replace a2 := a2.resolve_left (by norm_num)
    rw [mone, add_sub_cancel] at hi
    set r0 := (SL.run ops [t, rh, d]).getD 0 (SL.word 0)
    set r3 := (SL.run ops [t, rh, d]).getD 3 (SL.word 0)
    have e : |val r3 + val r0 - dilog (1 - val t)| ≤ 1 / 2 ^ 53 * (99 / 200) * 2 := by
      rw [hF]
      set M := val t * (L + -1) + val t ^ 2 * (L * evw aW (val t) - evw bW (val t))
      rw [a2, show ∀ i3 : ℝ, i3 + val r0 - (Real.pi ^ 2 / 6 - Real.log (1 - val t) * L - dilog (val t)) =
        (val r0 - (SL.irun ops [t, rh, d] [val t, val rh, L - val rh]).getD 0 0) +
          (((SL.irun ops [t, rh, d] [val t, val rh, L - val rh]).getD 0 0 + i3 - (val (SL.word wP6h) + val (SL.word wP6l)) -
            (-Real.log (1 - val t) * L - dilog (val t))) - (Real.pi ^ 2 / 6 - (val (SL.word wP6h) + val (SL.word wP6l)))) from fun i3 => by ring, hi,
        show ∀ c : ℝ, c + val t * (L + -1) + val t ^ 2 * (L * evw aW (val t) - evw bW (val t)) - c = M from fun c => by ring]
      refine (abs_add_le _ _).trans ((add_le_add a1 ((abs_sub _ _).trans (add_le_add key hP))).trans ?_)
      norm_num
    have u1 := ulp_ge_pow (v := dilog (1 - val t)) (E := 0) (by rw [zpow_zero, abs_of_pos (by linarith only [hV])]; exact hV)
    obtain ⟨f, v⟩ := add_ok f3 f0 (by
      have := abs_sub_abs_le_abs_sub (val r3 + val r0) (dilog (1 - val t))
      rw [abs_of_pos (by linarith only [hV] : 0 < dilog (1 - val t))] at this
      norm_num at this e ⊢; linarith only [this, e, hub])
    refine ⟨f, ?_⟩
    rw [v]
    refine faithful (e.trans ?_)
    norm_num at u1 ⊢; linarith only [u1]
  unfold nearF
  cases b
  · exact fin _ (near_run k hk).2 (nearIdealN t rh d _ _ _)
  · exact fin _ (near_run k hk).1 (nearIdeal t rh d _ _ _)

end Mathri.Special.Dilog.F64
