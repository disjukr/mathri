/-
The part of the phase after its reduction (`sF`): with `T = r/n` or `n/(x + r)` and `κ = -1/π` or `2/π` it is
`κ·n·(arctan T - T) + (κ·n·T/2) + F` in half turns, within `|κ|·n·T·(4.8e-14·T² + 1e-15)`, without the `1e-15` and the `1/2` for the first `κ` (`sF_ok`).
-/
module

public import Mathri.Special.BesselN.F32.OscPoly
public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.OscRel
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.F64.Exact
import Mathri.Real.PiBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem at_l1 : wordsOK 120 OscData.atW (OscData.atW.map (wz 120)) = true ∧ 5 * l1 (OscData.atW.map (wz 120)) ≤ 6 * 2 ^ 120 := by
  decide +kernel

theorem at_abs : absF (fls OscData.atW) ≤ 6 / 5 := by
  obtain ⟨-, -, h⟩ := wordsOK_spec at_l1.1
  have h2 : ((5 * l1 (OscData.atW.map (wz 120)) : ℕ) : ℝ) ≤ (6 * 2 ^ 120 : ℕ) := by exact_mod_cast at_l1.2
  rw [Nat.cast_mul, ← h] at h2
  push_cast at h2
  norm_num at h2 ⊢; linarith only [h2]

/-- `arctan h - h` moves by less than `M²` times as much as `h`. -/
theorem phi_lip {a b M : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : a ≤ M) (hb : b ≤ M) :
    |(Real.arctan a - a) - (Real.arctan b - b)| ≤ M ^ 2 * |a - b| := by
  have h := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => Real.arctan x - x)
    (f' := fun x => 1 / (1 + x ^ 2) - 1) (C := M ^ 2) (fun x _ => ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).hasDerivWithinAt)
    (fun x hx => by
      have p : 0 < 1 + x ^ 2 := by positivity
      have q : x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      rw [Real.norm_eq_abs, show 1 / (1 + x ^ 2) - 1 = -(x ^ 2 / (1 + x ^ 2)) by field_simp; ring, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_self (sq_nonneg x) (by linarith only [sq_nonneg x])).trans q)
    (Set.mem_Icc.2 ⟨b0, hb⟩) (Set.mem_Icc.2 ⟨a0, ha⟩)
  simpa only [Real.norm_eq_abs] using h

/-- `T³·b` against `arctan T - T`, for `w` near `T²` and the computed `b`. -/
theorem corr_near {T w b : ℝ} (T0 : 0 < T) (T1 : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3) (hw : Rl w (T ^ 2) 11)
    (hb : |b - pvF (fls OscData.atW) w| ≤ 172 / 10 ^ 16) :
    |T * T ^ 2 * b - (Real.arctan T - T)| ≤ T * T ^ 2 * (437 / 10 ^ 16) ∧ |b| ≤ 13 / 10 := by
  have W0 : 0 < T ^ 2 := by positivity
  have ww := hw.pos W0 (by norm_num)
  have w0 : 0 < w := (mul_pos W0 (by norm_num)).trans_le ww.1
  have w1 : w ≤ (1 + 1 / 2 ^ 21) / 3 := by norm_num at ww T1 ⊢; linarith only [ww.2, T1]
  have hh := hw.sqrt (by norm_num) W0
  rw [Real.sqrt_sq T0.le] at hh
  set h := √w with hd
  have h0 : 0 < h := Real.sqrt_pos.2 w0
  have h2 : h ^ 2 = w := Real.sq_sqrt w0.le
  have a := at_near h0.le (h2.trans_le w1)
  rw [h2] at a
  have B : |pvF (fls OscData.atW) w| ≤ 6 / 5 := (pvF_le (abs_le.2 ⟨by linarith only [w0], by norm_num at w1; linarith only [w1]⟩)).trans at_abs
  generalize pvF (fls OscData.atW) w = B0 at *
  have b1 : |b| ≤ 13 / 10 := by
    have := abs_sub_abs_le_abs_sub b B0
    norm_num at hb; linarith only [this, hb, B]
  refine ⟨?_, b1⟩
  have hx := hh.pos T0 (by norm_num)
  have p := phi_lip (M := 1001 / 1000 * T) h0.le T0.le (by norm_num at hx ⊢; linarith only [hx.2, T0]) (by linarith only [T0])
  have e3 := hh.mul hw (by norm_num) (by norm_num) (by norm_num)
  have q0 : 0 < T * T ^ 2 := by positivity
  rw [Rl, abs_of_pos q0] at e3
  rw [Rl, abs_of_pos T0] at hh
  have p' : (1001 / 1000 * T) ^ 2 * |h - T| ≤ T * T ^ 2 * (7 / 10 ^ 16) := by
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [show (1001 / 1000 * T) ^ 2 * ((11 / 2 + 1 / 1000) / 2 ^ 53 * T) = T * T ^ 2 * ((1001 / 1000) ^ 2 * ((11 / 2 + 1 / 1000) / 2 ^ 53)) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) q0.le
  have p := p.trans p'
  have m1 : |(T * T ^ 2 - h * w) * b| ≤ T * T ^ 2 * (26 / 10 ^ 16) := by
    rw [abs_mul, abs_sub_comm]
    refine (mul_le_mul e3 b1 (abs_nonneg _) (by positivity)).trans ?_
    norm_num; linarith only [q0]
  have hq : h * w ≤ T * T ^ 2 * (1001 / 1000) := by
    have := (abs_le.1 e3).2
    norm_num at this; linarith only [this, q0]
  have m2 : |h * w * (b - B0)| ≤ T * T ^ 2 * (173 / 10 ^ 16) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul hq hb (abs_nonneg _) (by positivity)).trans ?_
    norm_num; linarith only [q0]
  have a' := a.trans (mul_le_mul_of_nonneg_right hq (by norm_num))
  rw [show T * T ^ 2 * b - (Real.arctan T - T) = (T * T ^ 2 - h * w) * b + h * w * (b - B0) + (h + h * w * B0 - Real.arctan h) +
    ((Real.arctan h - h) - (Real.arctan T - T)) by ring]
  have t1 := abs_add_le ((T * T ^ 2 - h * w) * b + h * w * (b - B0) + (h + h * w * B0 - Real.arctan h)) ((Real.arctan h - h) - (Real.arctan T - T))
  have t2 := abs_add_le ((T * T ^ 2 - h * w) * b + h * w * (b - B0)) (h + h * w * B0 - Real.arctan h)
  have t3 := abs_add_le ((T * T ^ 2 - h * w) * b) (h * w * (b - B0))
  norm_num [-abs_mul] at a' m1 m2 p t1 t2 t3 ⊢; linarith only [a', m1, m2, p, t1, t2, t3, q0]

/-- The factor of the phase in half turns. -/
noncomputable def kap (c : Bool) : ℝ := if c then -(1 / Real.pi) else 2 / Real.pi

theorem kap_abs (c : Bool) : |kap c| ≤ 2 / 3 ∧ 1 / 4 ≤ |kap c| := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have p0 := Real.pi_pos
  cases c
  · rw [kap, ite_eq_right (by decide), abs_of_pos (by positivity)]
    exact ⟨div_le_div_of_nonneg_left (by norm_num) (by norm_num) p3.le, by rw [div_le_div_iff₀ (by norm_num) p0]; linarith only [p4]⟩
  · rw [kap, ite_eq_left rfl, abs_neg, abs_of_pos (by positivity)]
    exact ⟨by rw [div_le_div_iff₀ p0 (by norm_num)]; linarith only [p3], one_div_le_one_div_of_le p0 p4.le⟩

theorem w_kap (c : Bool) : Fin64 (if c then f64w 0xbfd45f306dc9c883 else f64w 0x3fe45f306dc9c883) ∧
    Rl (val (if c then f64w 0xbfd45f306dc9c883 else f64w 0x3fe45f306dc9c883)) (kap c) 1 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbfd45f306dc9c883) (q := -(0x145f306dc9c883 / 2 ^ 54)) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fe45f306dc9c883) (q := 0x145f306dc9c883 / 2 ^ 53) (by decide +kernel)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have p0 := Real.pi_pos
  have k : |(0x145f306dc9c883 / 2 ^ 54 : ℝ) - 1 / Real.pi| ≤ 1 / 2 ^ 53 * (1 / Real.pi) := by
    rw [abs_le]
    constructor
    · rw [← sub_nonneg]
      have : (0x145f306dc9c883 / 2 ^ 54 : ℝ) - 1 / Real.pi - -(1 / 2 ^ 53 * (1 / Real.pi)) =
        (0x145f306dc9c883 / 2 ^ 54 * Real.pi - 1 + 1 / 2 ^ 53) * (1 / Real.pi) := by field_simp; ring
      rw [this]; refine mul_nonneg ?_ (by positivity); norm_num at p1 ⊢; linarith only [p1]
    · rw [← sub_nonneg]
      have : 1 / 2 ^ 53 * (1 / Real.pi) - ((0x145f306dc9c883 / 2 ^ 54 : ℝ) - 1 / Real.pi) =
        (1 / 2 ^ 53 + 1 - 0x145f306dc9c883 / 2 ^ 54 * Real.pi) * (1 / Real.pi) := by field_simp; ring
      rw [this]; refine mul_nonneg ?_ (by positivity); norm_num at p2 ⊢; linarith only [p2]
  cases c
  · refine ⟨f2, ?_⟩
    rw [ite_eq_right (by decide), f64w, v2, kap, ite_eq_right (by decide), Rl, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    rw [show ((0x145f306dc9c883 / 2 ^ 53 : ℚ) : ℝ) - 2 / Real.pi = 2 * (0x145f306dc9c883 / 2 ^ 54 - 1 / Real.pi) by push_cast; ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left k (by norm_num)).trans (le_of_eq (by ring))
  · refine ⟨f1, ?_⟩
    rw [ite_eq_left rfl, f64w, v1, kap, ite_eq_left rfl, Rl, abs_neg, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    rw [show ((-(0x145f306dc9c883 / 2 ^ 54) : ℚ) : ℝ) - -(1 / Real.pi) = -(0x145f306dc9c883 / 2 ^ 54 - 1 / Real.pi) by push_cast; ring, abs_neg]
    exact k

private theorem w_half (c : Bool) : Fin64 (if c then f64w 0 else f64w 0x3fe0000000000000) ∧
    val (if c then f64w 0 else f64w 0x3fe0000000000000) = if c then 0 else 1 / 2 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  cases c
  · exact ⟨f2, by rw [ite_eq_right (by decide), ite_eq_right (by decide), f64w, v2]; norm_num⟩
  · exact ⟨f1, by rw [ite_eq_left rfl, ite_eq_left rfl, f64w, v1]; norm_num⟩

/-- **The phase after the reduction**, for small `N` too. -/
theorem sF_ok2 (fma c : Bool) {y w F : Binary64} {N T B : ℝ} (fy : Fin64 y) (fw : Fin64 w) (fF : Fin64 F) (hF : |val F| ≤ B) (B2 : B ≤ 2) (N0 : 0 < N)
    (N2 : N ≤ 2 ^ 32) (T0 : 1 / 2 ^ 278 ≤ T) (NTl : 1 / 2 ^ 427 ≤ N * T) (T1 : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3) (hy : Rl (val y) (N * T) 6) (hw : Rl (val w) (T ^ 2) 11) :
    Fin64 (sF fma c y w F) ∧ |val (sF fma c y w F)| ≤ 2 ^ 40 ∧
      |val (sF fma c y w F) - (kap c * (N * (Real.arctan T - T) + (if c then 0 else 1 / 2) * (N * T)) + val F)| ≤
        |kap c| * (N * T) * (T ^ 2 * (48 / 10 ^ 15) + (if c then 0 else 1 / 2) * (2 / 10 ^ 15)) + (B + 1) / 2 ^ 50 := by
  have B0 := (abs_nonneg _).trans hF
  have T00 : 0 < T := (by positivity : (0 : ℝ) < 1 / 2 ^ 278).trans_le T0
  have W0 : 0 < T ^ 2 := by positivity
  have NT0 : 0 < N * T := by positivity
  have T3 : T ≤ 6 / 10 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (T1.trans (by norm_num))
  have NT1 : N * T ≤ 2 ^ 32 := (mul_le_mul N2 (T3.trans (by norm_num)) T00.le (by positivity)).trans (by norm_num : (2 : ℝ) ^ 32 * 1 ≤ _)
  obtain ⟨k1, k0⟩ := kap_abs c
  have kp : 0 < |kap c| := by linarith only [k0]
  obtain ⟨fk, ek⟩ := w_kap c
  obtain ⟨fh, vh⟩ := w_half c
  set K := N * T * |kap c| with hK
  have K0 : 0 < K := by positivity
  have K1 : K ≤ 2 ^ 32 := (mul_le_mul NT1 k1 kp.le (by positivity)).trans (by norm_num)
  have Kl : 1 / 2 ^ 429 ≤ K := (by norm_num : (1 : ℝ) / 2 ^ 429 = 1 / 2 ^ 427 * (1 / 4)).trans_le (mul_le_mul NTl k0 (by norm_num) NT0.le)
  have pw : ∀ {m : ℕ}, m ≤ 990 → (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ m := fun h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  -- `k`
  obtain ⟨f1, e1⟩ := rl_mul fy fk hy ek (by norm_num) (by norm_num) (by norm_num) (.inr (by
    rw [abs_mul, abs_of_pos NT0, ← hK]
    exact ⟨(pw (by norm_num)).trans Kl, K1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩))
  have W1 : T ^ 2 ≤ 34 / 100 := T1.trans (by norm_num)
  have Wl : 1 / 2 ^ 556 ≤ T ^ 2 := (by rw [div_pow, one_pow, ← pow_mul] : (1 : ℝ) / 2 ^ 556 = (1 / 2 ^ 278) ^ 2).trans_le
    (pow_le_pow_left₀ (by positivity) T0 2)
  have aKW : |N * T * kap c * T ^ 2| = K * T ^ 2 := by rw [abs_mul, abs_mul, abs_of_pos NT0, abs_of_pos W0]
  obtain ⟨f2, e2⟩ := rl_mul f1 fw e1 hw (by norm_num) (by norm_num) (by norm_num) (.inr (by
    rw [aKW]
    refine ⟨le_trans ?_ (mul_le_mul Kl Wl (by positivity) K0.le), ?_⟩
    · rw [div_mul_div_comm, one_mul, ← pow_add]; exact pw (by norm_num)
    · exact (mul_le_mul K1 W1 W0.le (by positivity)).trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 32 ≤ 1000)))))
  -- the polynomial
  have ww := hw.pos W0 (by norm_num)
  have w1 : |val w| ≤ 1 := by
    rw [abs_le]; norm_num at ww ⊢; constructor <;> linarith only [ww.1, ww.2, W0, W1]
  obtain ⟨f3, e3⟩ := est5 fma fw w1 (k := 4) (by norm_num) at_fin.1 (by decide +kernel) (at_fin.2.trans (by norm_num))
  change Fin64 (poF fma 4 OscData.atW w) at f3
  change |val (poF fma 4 OscData.atW w) - _| ≤ _ at e3
  have e3' : |val (poF fma 4 OscData.atW w) - pvF (fls OscData.atW) (val w)| ≤ 172 / 10 ^ 16 := by
    refine e3.trans ((add_le_add_left (mul_le_mul_of_nonneg_left at_abs (by positivity)) _).trans ?_)
    push_cast; norm_num
  obtain ⟨c1, b1⟩ := corr_near T00 T1 hw e3'
  set b := val (poF fma 4 OscData.atW w) with hb
  set k := y * (if c then f64w 0xbfd45f306dc9c883 else f64w 0x3fe45f306dc9c883) with hk
  set H : ℝ := if c then 0 else 1 / 2 with hH
  have H0 : 0 ≤ H := by rw [hH]; split_ifs <;> norm_num
  have H1 : H ≤ 1 / 2 := by rw [hH]; split_ifs <;> norm_num
  rw [Rl, abs_mul, abs_of_pos NT0, ← hK] at e1
  rw [Rl, aKW] at e2
  have ak : |val k| ≤ K * (1001 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val k) (N * T * kap c)
    rw [abs_mul, abs_of_pos NT0, ← hK] at this
    norm_num at e1; linarith only [this, e1, K0]
  have KW0 : 0 < K * T ^ 2 := by positivity
  have KW1 : K * T ^ 2 ≤ K * (34 / 100) := mul_le_mul_of_nonneg_left W1 K0.le
  have akw : |val (k * w)| ≤ K * T ^ 2 * (1001 / 1000) := by
    have := abs_sub_abs_le_abs_sub (val (k * w)) (N * T * kap c * T ^ 2)
    rw [aKW] at this
    norm_num at e2; linarith only [this, e2, KW0]
  -- the inner sum
  have m1 : |val k * val (if c then f64w 0 else f64w 0x3fe0000000000000)| + |val F| ≤ K * H * (1001 / 1000) + B := by
    rw [vh, abs_mul, abs_of_nonneg H0]
    exact add_le_add ((mul_le_mul_of_nonneg_right ak H0).trans (le_of_eq (by ring))) hF
  have KH0 : 0 ≤ K * H := mul_nonneg K0.le H0
  have KH1 : K * H ≤ K * (1 / 2) := mul_le_mul_of_nonneg_left H1 K0.le
  obtain ⟨f4, e4⟩ := ma_ok fma f1 fh fF m1 (by norm_num at K1 ⊢; linarith only [K1, KH1, B2])
  set I := maM .nearest fma k (if c then f64w 0 else f64w 0x3fe0000000000000) F with hI
  have aI : |val I| ≤ K * H * (1002 / 1000) + (B + 1 / 10) := by
    have t := abs_sub_abs_le_abs_sub (val I) (val k * val (if c then f64w 0 else f64w 0x3fe0000000000000) + val F)
    have t2 := abs_add_le (val k * val (if c then f64w 0 else f64w 0x3fe0000000000000)) (val F)
    norm_num at e4 m1 t t2 ⊢; linarith only [e4, m1, t, t2, KH0, B2]
  have m2 : |val (k * w) * b| + |val I| ≤ K * T ^ 2 * (14 / 10) + (K * H * (1002 / 1000) + (B + 1 / 10)) := by
    refine add_le_add ?_ aI
    rw [abs_mul]
    refine (mul_le_mul akw b1 (abs_nonneg _) (by positivity)).trans ?_
    linarith only [KW0]
  obtain ⟨f5, e5⟩ := ma_ok fma f2 f3 f4 m2 (by norm_num at K1 KW1 ⊢; linarith only [K1, KW1, KH1, B2])
  refine ⟨f5, ?_, ?_⟩
  · have t := abs_sub_abs_le_abs_sub (val (maM .nearest fma (k * w) (poF fma 4 OscData.atW w) I)) (val (k * w) * b + val I)
    have t2 := abs_add_le (val (k * w) * b) (val I)
    change |val (maM .nearest fma (k * w) (poF fma 4 OscData.atW w) I)| ≤ _
    norm_num [-abs_mul] at e5 t t2 m2 K1 KW1 ⊢; linarith only [e5, t, t2, m2, K1, KW1, KH1, B2]
  change |val (sF fma c y w F) - (val (k * w) * b + val I)| ≤ _ at e5
  rw [vh] at e4
  -- the parts
  have p1 : |(val (k * w) - N * T * kap c * T ^ 2) * b| ≤ K * T ^ 2 * (30 / 10 ^ 16) := by
    rw [abs_mul]
    refine (mul_le_mul e2 b1 (abs_nonneg _) (by positivity)).trans ?_
    norm_num; linarith only [KW0]
  have p2 : |N * kap c * (T * T ^ 2 * b - (Real.arctan T - T))| ≤ K * T ^ 2 * (437 / 10 ^ 16) := by
    rw [abs_mul, abs_mul, abs_of_pos N0]
    exact (mul_le_mul_of_nonneg_left c1 (by positivity)).trans (le_of_eq (by rw [hK]; ring))
  have p3 : |(val k - N * T * kap c) * H| ≤ K * H * (81 / 10 / 2 ^ 53) := by
    rw [abs_mul, abs_of_nonneg H0]
    refine (mul_le_mul_of_nonneg_right e1 H0).trans ?_
    norm_num; linarith only [KH0]
  rw [show val (sF fma c y w F) - (kap c * (N * (Real.arctan T - T) + H * (N * T)) + val F) =
    (val (sF fma c y w F) - (val (k * w) * b + val I)) + (val I - (val k * H + val F)) + (val (k * w) - N * T * kap c * T ^ 2) * b +
      N * kap c * (T * T ^ 2 * b - (Real.arctan T - T)) + (val k - N * T * kap c) * H by ring]
  have t1 := abs_add_le ((val (sF fma c y w F) - (val (k * w) * b + val I)) + (val I - (val k * H + val F)) + (val (k * w) - N * T * kap c * T ^ 2) * b +
    N * kap c * (T * T ^ 2 * b - (Real.arctan T - T))) ((val k - N * T * kap c) * H)
  have t2 := abs_add_le ((val (sF fma c y w F) - (val (k * w) * b + val I)) + (val I - (val k * H + val F)) + (val (k * w) - N * T * kap c * T ^ 2) * b)
    (N * kap c * (T * T ^ 2 * b - (Real.arctan T - T)))
  have t3 := abs_add_le ((val (sF fma c y w F) - (val (k * w) * b + val I)) + (val I - (val k * H + val F))) ((val (k * w) - N * T * kap c * T ^ 2) * b)
  have t4 := abs_add_le (val (sF fma c y w F) - (val (k * w) * b + val I)) (val I - (val k * H + val F))
  rw [show |kap c| * (N * T) * (T ^ 2 * (48 / 10 ^ 15) + H * (2 / 10 ^ 15)) = K * T ^ 2 * (48 / 10 ^ 15) + K * H * (2 / 10 ^ 15) by rw [hK]; ring]
  refine t1.trans ((add_le_add (t2.trans (add_le_add (t3.trans (add_le_add (t4.trans (add_le_add e5 e4)) p1)) p2)) p3).trans ?_)
  generalize K * T ^ 2 = J at *
  generalize K * H = L at *
  clear * - KW0 KH0 B0
  norm_num; linarith only [KW0, KH0, B0]

theorem sF_ok (fma c : Bool) {y w F : Binary64} {N T : ℝ} (fy : Fin64 y) (fw : Fin64 w) (fF : Fin64 F) (hF : |val F| ≤ 1) (N1 : 1 ≤ N)
    (N2 : N ≤ 2 ^ 32) (T0 : 1 / 2 ^ 200 ≤ T) (T1 : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3) (hy : Rl (val y) (N * T) 6) (hw : Rl (val w) (T ^ 2) 11) :
    Fin64 (sF fma c y w F) ∧ |val (sF fma c y w F)| ≤ 2 ^ 40 ∧
      |val (sF fma c y w F) - (kap c * (N * (Real.arctan T - T) + (if c then 0 else 1 / 2) * (N * T)) + val F)| ≤
        |kap c| * (N * T) * (T ^ 2 * (48 / 10 ^ 15) + (if c then 0 else 1 / 2) * (2 / 10 ^ 15)) + 1 / 2 ^ 49 := by
  have T00 : 0 < T := (by positivity : (0 : ℝ) < 1 / 2 ^ 200).trans_le T0
  have p : ∀ {m : ℕ}, 200 ≤ m → (1 : ℝ) / 2 ^ m ≤ 1 / 2 ^ 200 := fun h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have := sF_ok2 fma c fy fw fF hF (by norm_num) (by linarith only [N1]) N2 ((p (by norm_num)).trans T0)
    (((p (by norm_num)).trans T0).trans (le_mul_of_one_le_left T00.le N1)) T1 hy hw
  rwa [show ((1 : ℝ) + 1) / 2 ^ 50 = 1 / 2 ^ 49 by norm_num] at this

end Mathri.Special.BesselN.F32
