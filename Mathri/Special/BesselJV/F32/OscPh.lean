/-
The computed phase of the oscillating region of the binary32 `jv` and `yv` for a real order `a = |v|`: the order's part less an even number of
half turns (`oh_ok`), and the whole (`ph_ok`), with an error `e` that times `u + g` is at most `1e-12`.
-/
module

public import Mathri.Special.BesselJV.F32.Fn
public import Mathri.Special.BesselJV.Osc
public import Mathri.Special.BesselN.F32.OscPhase
import Mathri.Special.BesselJV.F32.Est
import Mathri.Special.BesselN.F32.OscArg
import Mathri.Special.BesselK.F32.Small
import Mathri.Special.BesselN.F32.OscSf
import Mathri.Tgamma.F64.Red
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats
open Mathri.Tgamma (wMagic)
open Mathri.Sin (phHI phMID)

set_option exponentiation.threshold 2000

/-! ## The order's part -/

/-- 0 or not tiny. -/
def Nt (z : ℝ) : Prop := z = 0 ∨ 1 / 2 ^ 160 ≤ |z|

private theorem w_h : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem w_mh : Fin64 (f64w 0xbfe0000000000000) ∧ val (f64w 0xbfe0000000000000) = -(1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

private theorem grid_half {z : ℝ} (g : OnGrid z) (h : Nt z) : OnGrid (z / 2) := by
  rcases h with rfl | h
  · rw [zero_div]; exact onGrid_zero
  · refine onGrid_half g (le_trans ?_ h)
    rw [show ((2 : ℝ) ^ (-1000 : ℤ)) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem oh_ok (c : Bool) {b v : Binary64} (fb : Fin64 b) (fv : Fin64 v) (hb : |val b| ≤ 2 ^ 24) (hv : |val v| ≤ 2 ^ 24) (nb : Nt (val b)) (nv : Nt (val v)) :
    Fin64 (ohF c b v) ∧ |val (ohF c b v)| ≤ 1 ∧ ∃ k : ℤ, val (ohF c b v) = (if c then val b else -(val v / 2)) - 2 * k := by
  obtain ⟨fh, vh, bh, nh⟩ : Fin64 (if c then b else v * f64w 0xbfe0000000000000) ∧ val (if c then b else v * f64w 0xbfe0000000000000) = (if c then val b else -(val v / 2)) ∧
      |(if c then val b else -(val v / 2))| ≤ 2 ^ 24 ∧ OnGrid ((if c then val b else -(val v / 2)) / 2) := by
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      have e : val v * val (f64w 0xbfe0000000000000) = -(val v / 2) := by rw [w_mh.2]; ring
      have g := onGrid_neg (grid_half (onGrid_val fv) nv)
      have l : |-(val v / 2)| ≤ 2 ^ 24 := by rw [abs_neg, abs_div, abs_two]; linarith only [hv, abs_nonneg (val v)]
      obtain ⟨f, -⟩ := mul_ok fv w_mh.1 (by rw [e]; exact l.trans (by norm_num))
      refine ⟨f, (mul_exact f (by rw [e]; exact g)).trans e, l, ?_⟩
      rw [neg_div]; refine onGrid_neg ?_
      rcases nv with h | h
      · rw [h, zero_div, zero_div]; exact onGrid_zero
      · refine onGrid_half (grid_half (onGrid_val fv) (.inr h)) ?_
        rw [show ((2 : ℝ) ^ (-1000 : ℤ)) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast, abs_div, abs_two]
        refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num))
        rw [div_div, ← pow_succ]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨fb, rfl, hb, grid_half (onGrid_val fb) nb⟩
  unfold ohF
  generalize (if c then b else v * f64w 0xbfe0000000000000) = h at *
  generalize (if c then val b else -(val v / 2)) = H at *
  have e : val h * val (f64w 0x3fe0000000000000) = H / 2 := by rw [vh, w_h.2]; ring
  have l : |H / 2| ≤ 2 ^ 23 := by rw [abs_div, abs_two]; linarith only [bh]
  obtain ⟨f1, -⟩ := mul_ok fh w_h.1 (by rw [e]; exact l.trans (by norm_num))
  have v1 := (mul_exact f1 (by rw [e]; exact nh)).trans e
  obtain ⟨M, m1, -, -, f2, v2⟩ := Mathri.Tgamma.tg_rint f1 (by rw [v1]; exact l.trans (by norm_num))
  obtain ⟨f3, v3⟩ := Mathri.Tgamma.sub_rint_exact f1 f2 v2 m1
  rw [v1] at m1 v3
  change Fin64 (mgF (h * f64w 0x3fe0000000000000) - f64w wMagic) at f2
  change val (mgF (h * f64w 0x3fe0000000000000) - f64w wMagic) = M at v2
  have g3 := onGrid_two_mul (onGrid_val f3)
  rw [v3, show 2 * (H / 2 - M) = H - 2 * M by ring] at g3
  have bM : |(M : ℝ)| ≤ 2 ^ 24 := by
    have := abs_sub_abs_le_abs_sub (M : ℝ) (H / 2)
    rw [abs_sub_comm] at this; norm_num at l ⊢; linarith only [this, m1, l]
  have bM' : |2 * M| < 2 ^ 53 := by
    have : |(2 * (M : ℝ))| ≤ 2 ^ 25 := by rw [abs_mul, abs_two]; norm_num at bM ⊢; linarith only [bM]
    have : (|2 * M| : ℤ) ≤ 2 ^ 25 := by exact_mod_cast this
    exact this.trans_lt (by norm_num)
  have g4 : OnGrid ((M : ℝ) + M) := by have := onGrid_int _ bM'; push_cast at this; rwa [← two_mul]
  obtain ⟨f4, v4⟩ := add_ex f2 f2 (by rw [v2]; exact g4) (by
    rw [v2, ← two_mul, abs_mul, abs_two]; norm_num at bM ⊢; linarith only [bM])
  rw [v2, ← two_mul] at v4
  have b5 : |H - 2 * M| ≤ 1 := by
    rw [show H - 2 * (M : ℝ) = 2 * (H / 2 - M) by ring, abs_mul, abs_two]; linarith only [m1]
  obtain ⟨f5, v5⟩ := sub_ex fh f4 (by rw [vh, v4]; exact g3) (by rw [vh, v4]; exact b5.trans (by norm_num))
  rw [vh, v4] at v5
  exact ⟨f5, by rw [v5]; exact b5, M, v5⟩

/-! ## The phase -/

/-- `thV` where `r` is small against `a`. -/
theorem thV_low {a x : ℝ} (δ : ℝ) (n0 : 0 < a) (hx : 0 < x) (h : a ^ 2 < x ^ 2) :
    thV a δ x = -(a * (Real.arctan (√(x ^ 2 - a ^ 2) / a) - √(x ^ 2 - a ^ 2) / a)) + δ := by
  rw [thV, Real.arccos_eq_arctan (div_pos n0 hx)]
  have e : √(1 - (a / x) ^ 2) / (a / x) = √(x ^ 2 - a ^ 2) / a := by
    rw [show 1 - (a / x) ^ 2 = (x ^ 2 - a ^ 2) / x ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hx.le]
    field_simp
  rw [e]; field_simp; ring

/-- `thV` by the half angle. -/
theorem thV_eq {a x : ℝ} (δ : ℝ) (n0 : 0 ≤ a) (hx : 0 < x) (hn : a ≤ x) :
    let t := a / (x + √(x ^ 2 - a ^ 2))
    thV a δ x = x - a * (Real.pi / 2) + a * (2 * Real.arctan t - t) + δ := by
  intro t
  have h0 : 0 ≤ x ^ 2 - a ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ n0 hn 2)
  set r := √(x ^ 2 - a ^ 2) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = x ^ 2 - a ^ 2 := Real.sq_sqrt h0
  have s0 : 0 < x + r := by linarith only [hx, r0]
  have t0 : 0 ≤ t := div_nonneg n0 s0.le
  have t1 : t ≤ 1 := (div_le_one s0).2 (by linarith only [hn, r0])
  have ht : a = t * (x + r) := (div_mul_cancel₀ _ s0.ne').symm
  have hs : 2 * t / (1 + t ^ 2) = a / x := by
    rw [div_eq_div_iff (by positivity) hx.ne']
    have e : (x + r) ^ 2 * (2 * t * x) = (x + r) ^ 2 * (a * (1 + t ^ 2)) := by
      have e1 : (x + r) ^ 2 * (a * (1 + t ^ 2)) = a * ((x + r) ^ 2 + (t * (x + r)) ^ 2) := by ring
      rw [e1, ← ht, show (x + r) ^ 2 * (2 * t * x) = 2 * (t * (x + r)) * (x + r) * x by ring, ← ht]
      linear_combination (-a) * r2
    exact mul_left_cancel₀ (pow_ne_zero 2 s0.ne') e
  have ha : Real.arcsin (a / x) = 2 * Real.arctan t := by
    have a0 := Real.arctan_nonneg.2 t0
    have a1 : Real.arctan t ≤ Real.pi / 4 := by rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone t1
    refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith only [a0, Real.pi_pos], by linarith only [a1]⟩
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ← hs]
    have q0 : 0 < 1 + t ^ 2 := by positivity
    have q := Real.sq_sqrt q0.le
    have q1 := (Real.sqrt_pos.2 q0).ne'
    field_simp; rw [q]
  have hac : Real.arccos (a / x) = Real.pi / 2 - 2 * Real.arctan t := by rw [Real.arccos, ha]
  have hnt : a * t = x - r := by
    have : (x + r) * (a * t) = (x + r) * (x - r) := by
      rw [show (x + r) * (a * t) = a * (t * (x + r)) by ring, ← ht]; linear_combination r2
    exact mul_left_cancel₀ s0.ne' this
  rw [thV, ← hr, hac]; linear_combination hnt

private theorem mid_of {V : ℝ} {a b : ℕ} (h1 : 1 / 2 ^ a ≤ V) (h2 : V ≤ 2 ^ b) (ha : a ≤ 990) (hb : b ≤ 1000) : Mid V := .inr (by
  have : 0 < V := (by positivity : (0 : ℝ) < 1 / 2 ^ a).trans_le h1
  rw [abs_of_pos this]
  exact ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)).trans h1, h2.trans (pow_le_pow_right₀ (by norm_num) hb)⟩)

private theorem pi_abs (z : ℝ) : Real.pi * |z| = |Real.pi * z| := by rw [abs_mul, abs_of_pos Real.pi_pos]

private theorem w3 : Fin64 (f64w 0x4008000000000000) ∧ val (f64w 0x4008000000000000) = 3 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4008000000000000) (q := 3) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

private theorem phD_val (y : Bool) : Fin64 (phF (phD y)) ∧ |val (phF (phD y))| ≤ 1 ∧ |Real.pi * val (phF (phD y)) - dY y| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f, h1, h2⟩ := phF_spec (phD y)
  refine ⟨f, h1, ?_⟩
  have e : Real.pi * (((phD y).toInt : ℝ) / 2 ^ 63) = dY y := by
    cases y
    · rw [show (phD false).toInt = -2 ^ 61 by decide, dY]; push_cast; norm_num; ring
    · rw [show (phD true).toInt = -(3 * 2 ^ 61) by decide, dY]; push_cast; norm_num; ring
  rw [← e, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have := mul_le_mul Real.pi_lt_four.le h2 (abs_nonneg _) (by norm_num)
  norm_num at this ⊢; linarith only [this]

/-- The constant part `F` for a phase `Θ`. -/
structure Fc (F : Binary64) (Θ : ℝ) : Prop where
  f : Fin64 F
  l : |val F| ≤ 2
  e : ∃ m : ℤ, |Real.pi * val F + 2 * Real.pi * m - Θ| ≤ 1 / 2 ^ 44

private theorem fc_add {p o : Binary64} {Θ H : ℝ} (fp : Fin64 p) (fo : Fin64 o) (lp : |val p| ≤ 1) (lo : |val o| ≤ 1) {m k : ℤ}
    (hp : |Real.pi * val p + 2 * Real.pi * m - Θ| ≤ 1 / 2 ^ 45) (ho : val o = H - 2 * k) : Fc (p + o) (Θ + Real.pi * H) := by
  have s := (abs_add_le (val p) (val o)).trans (add_le_add lp lo)
  obtain ⟨f, v⟩ := add_ok fp fo (s.trans (by norm_num))
  have g : OnGrid (2 : ℝ) := by simpa using onGrid_int 2 (by norm_num)
  have g' : OnGrid (-2 : ℝ) := onGrid_neg g
  have s' : |val p + val o| ≤ 2 := by linarith only [s]
  obtain ⟨s1, s2⟩ := abs_le.1 s'
  refine ⟨f, by rw [v]; exact abs_le.2 ⟨rn_ge g' s1, rn_le g s2⟩, m + k, ?_⟩
  have r := rn_err (val p + val o)
  rw [← v] at r
  have r' : |Real.pi * (val (p + o) - (val p + val o))| ≤ 4 * (1 / 2 ^ 51) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul Real.pi_lt_four.le (r.trans (by norm_num [-abs_mul] at s' ⊢; linarith only [s'])) (abs_nonneg _) (by norm_num)
  rw [show Real.pi * val (p + o) + 2 * Real.pi * ((m + k : ℤ) : ℝ) - (Θ + Real.pi * H) =
    Real.pi * (val (p + o) - (val p + val o)) + (Real.pi * val p + 2 * Real.pi * m - Θ) by push_cast; rw [ho]; ring]
  refine (abs_add_le _ _).trans ((add_le_add r' hp).trans (by norm_num))

/-- What is asked of the computed phase `s`: near `θ` modulo `2π`. -/
structure Ph (s : Binary64) (θ w : ℝ) : Prop where
  f : Fin64 s
  l : |val s| ≤ 2 ^ 40
  e : ∃ (m : ℤ) (e : ℝ), |Real.pi * val s + 2 * Real.pi * m - θ| ≤ e ∧ e ≤ 1 / 10 ^ 6 ∧ e * w ≤ 1 / 10 ^ 12

/-- The form for `3r² < a²`. -/
private theorem ph_low (fma : Bool) {r N F : Binary64} {X R Θ : ℝ} (fr : Fin64 r) (fN : Fin64 N) (er : Rl (val r) R (254 / 100))
    (n0 : 1 / 2 ^ 149 ≤ val N) (n2 : val N ≤ 2 ^ 24) (X0 : 0 < X) (hR : R = √(X ^ 2 - val N ^ 2)) (R1 : 58 / 10 ≤ R)
    (hc : 3 * R ^ 2 ≤ val N ^ 2 * (1 + 1 / 2 ^ 41)) (hg : val N ^ 2 * (1 / R) ^ 3 ≤ 1 / 5) (hF : Fc F Θ) :
    Ph (sF fma true (N * (r / N)) (r / N * (r / N)) F) (thV (val N) Θ X) (1 / R + val N ^ 2 * (1 / R) ^ 3) := by
  have R0 : 0 < R := by linarith only [R1]
  have np : 0 < val N := (by positivity : (0 : ℝ) < 1 / 2 ^ 149).trans_le n0
  have T2 : (R / val N) ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := sq_nonneg (val N)
    norm_num at hc ⊢; linarith only [hc, this]
  have T1 : R / val N ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (T2.trans (by norm_num))
  have Tl : 1 / 2 ^ 32 ≤ R / val N := by
    rw [div_le_div_iff₀ (by positivity) np, one_mul]
    norm_num at n2 ⊢; linarith only [n2, R1]
  have T0 : 0 < R / val N := by positivity
  have eN : Rl (val N) (val N) 0 := Rl.refl _
  obtain ⟨ft, et⟩ := rl_div fr fN er eN (by norm_num) le_rfl (by norm_num) (by norm_num) np.ne' (mid_of (b := 0) Tl (by rwa [pow_zero]) (by norm_num) (by norm_num))
  have nT : val N * (R / val N) = R := by field_simp
  have h58 : R / val N ≤ 58 / 100 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (T2.trans (by norm_num))
  have R2 : R ≤ 58 / 100 * 2 ^ 24 := by rw [← nT, mul_comm]; exact mul_le_mul h58 n2 np.le (by norm_num)
  obtain ⟨fy, ey⟩ := rl_mul fN ft eN et le_rfl (by norm_num) (by norm_num) (by
    rw [nT]; exact mid_of (a := 0) (b := 24) (by rw [pow_zero]; linarith only [R1]) (R2.trans (by norm_num)) (by norm_num) (by norm_num))
  obtain ⟨fw, ew⟩ := rl_mul ft ft et et (by norm_num) (by norm_num) (by norm_num) (mid_of (a := 64) (b := 0)
    ((by norm_num : (1 : ℝ) / 2 ^ 64 = 1 / 2 ^ 32 * (1 / 2 ^ 32)).trans_le (mul_le_mul Tl Tl (by positivity) T0.le))
    (by rw [pow_zero]; exact (mul_le_mul T1 T1 T0.le zero_le_one).trans (mul_one _).le) (by norm_num) (by norm_num))
  obtain ⟨m, eF⟩ := hF.e
  obtain ⟨f, l, e⟩ := sF_ok2 fma true (T := R / val N) (N := val N) fy fw hF.f hF.l le_rfl np (n2.trans (by norm_num))
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans Tl)
    (by rw [nT]; refine le_trans ?_ R1; norm_num) T2 (ey.mono (by norm_num)) (by rw [sq]; exact ew.mono (by norm_num))
  refine ⟨f, l, m, R * ((R / val N) ^ 2 * (48 / 10 ^ 15)) + 1 / 2 ^ 43, ?_, ?_, ?_⟩
  · have hN : val N ^ 2 < X ^ 2 := by
      have := Real.sqrt_pos.1 (hR ▸ R0); linarith only [this]
    rw [thV_low Θ np X0 hN, ← hR]
    have kpi : Real.pi * kap true = -1 := by rw [kap, ite_eq_left rfl]; field_simp
    have akp : Real.pi * |kap true| = 1 := by
      have := Real.pi_pos
      rw [kap, ite_eq_left rfl, abs_neg, abs_of_pos (by positivity)]; field_simp
    rw [ite_eq_left rfl, zero_mul, zero_mul, add_zero, add_zero, nT] at e
    generalize val (sF _ _ _ _ _) = v at *
    generalize val F = F at *
    have e2 := mul_le_mul_of_nonneg_left e Real.pi_pos.le
    rw [pi_abs] at e2
    have r1 : Real.pi * (|kap true| * R * ((R / val N) ^ 2 * (48 / 10 ^ 15)) + (2 + 1) / 2 ^ 50) = R * ((R / val N) ^ 2 * (48 / 10 ^ 15)) + Real.pi * ((2 + 1) / 2 ^ 50) := by
      linear_combination R * ((R / val N) ^ 2 * (48 / 10 ^ 15)) * akp
    rw [r1] at e2
    rw [show Real.pi * v + 2 * Real.pi * m - (-(val N * (Real.arctan (R / val N) - R / val N)) + Θ) =
      Real.pi * (v - (kap true * (val N * (Real.arctan (R / val N) - R / val N)) + F)) + (Real.pi * F + 2 * Real.pi * m - Θ) by
        linear_combination (val N * (Real.arctan (R / val N) - R / val N)) * kpi]
    refine (abs_add_le _ _).trans ((add_le_add e2 eF).trans ?_)
    have := Real.pi_lt_four
    norm_num; linarith only [this]
  · have a := mul_le_mul R2 T2 (by positivity) (by positivity)
    norm_num at a ⊢; linarith only [a]
  · have U1 : 1 / R ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith only [R1])
    have e1 : R * ((R / val N) ^ 2 * (48 / 10 ^ 15)) * (1 / R + val N ^ 2 * (1 / R) ^ 3) = ((R / val N) ^ 2 + 1) * (48 / 10 ^ 15) := by field_simp
    rw [add_mul, e1]
    have := add_le_add U1 hg
    norm_num at T2 this ⊢; linarith only [T2, this]

/-- `T = a/(x + r)` where `3r² ≥ a²`. -/
private theorem high_T {n X R T : ℝ} (n0 : 0 < n) (X0 : 0 < X) (R0 : 0 < R) (h : R ^ 2 = X ^ 2 - n ^ 2) (hT : T = n / (X + R))
    (hc : n ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * R ^ 2) : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3 ∧ n * T ≤ R * (1 + 1 / 1000) := by
  have D0 : 0 < X + R := by positivity
  have T0 : 0 < T := hT ▸ div_pos n0 D0
  have e1 : n = T * (X + R) := by rw [hT]; field_simp
  have e2 : 2 * R = (X + R) * (1 - T ^ 2) := by
    refine mul_right_cancel₀ D0.ne' ?_
    have : (X + R) * (1 - T ^ 2) * (X + R) = (X + R) ^ 2 - (T * (X + R)) ^ 2 := by ring
    rw [this, ← e1]; linear_combination h
  have t1 : T ^ 2 < 1 := by
    have : 0 < (X + R) * (1 - T ^ 2) := by rw [← e2]; positivity
    linarith only [(mul_pos_iff_of_pos_left D0).1 this]
  have c1 : 4 * T ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * (1 - T ^ 2) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (X + R) ^ 2)
    calc _ = 4 * ((T * (X + R)) ^ 2 * (1 - 1 / 2 ^ 41)) := by ring
      _ ≤ 4 * (3 * R ^ 2) := by rw [← e1]; linarith only [hc]
      _ = 3 * (2 * R) ^ 2 := by ring
      _ = _ := by rw [e2]; ring
  have t2 : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3 := by
    by_contra hh
    rw [not_le] at hh
    have : (1 - T ^ 2) ^ 2 ≤ (1 - (1 + 1 / 2 ^ 40) / 3) ^ 2 := pow_le_pow_left₀ (by linarith only [t1]) (by linarith only [hh]) 2
    norm_num at this c1 hh; linarith only [this, c1, hh]
  refine ⟨t2, ?_⟩
  have : n * T = T ^ 2 * (X + R) := by rw [e1]; ring
  rw [this, show R = (X + R) * (1 - T ^ 2) / 2 by linarith only [e2]]
  rw [show (X + (X + R) * (1 - T ^ 2) / 2) = X + R by linarith only [e2]]
  rw [show T ^ 2 * (X + R) = (X + R) * T ^ 2 by ring, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ D0.le
  norm_num at t2 ⊢; linarith only [t2]

/-- The form for `3r² ≥ a²`; `Θ` has `x - aπ/2` in it. -/
private theorem ph_high (fma : Bool) {r N x F : Binary64} {R Θ : ℝ} (fr : Fin64 r) (fN : Fin64 N) (er : Rl (val r) R (254 / 100))
    (n0 : 1 / 2 ^ 149 ≤ val N) (n2 : val N ≤ 2 ^ 24) (fx : Fin64 x) (x0 : 0 < val x) (X1 : val x ≤ 2 ^ 128)
    (hR : R = √(val x ^ 2 - val N ^ 2)) (R1 : 58 / 10 ≤ R) (hc : val N ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * R ^ 2) (hg : val N ^ 2 * (1 / R) ^ 3 ≤ 1 / 5)
    (hF : Fc F (val x - val N * (Real.pi / 2) + Θ)) :
    Ph (sF fma false (N * (N / (x + r))) (N / (x + r) * (N / (x + r))) F) (thV (val N) Θ (val x)) (1 / R + val N ^ 2 * (1 / R) ^ 3) := by
  have np : 0 < val N := (by positivity : (0 : ℝ) < 1 / 2 ^ 149).trans_le n0
  have R0 : 0 < R := by linarith only [R1]
  have R2 : R ^ 2 = val x ^ 2 - val N ^ 2 := by rw [hR]; exact Real.sq_sqrt (Real.sqrt_pos.1 (hR ▸ R0)).le
  have nx : val N ≤ val x := le_of_pow_le_pow_left₀ two_ne_zero x0.le (by linarith only [R2, sq_nonneg R])
  have Rx : R ≤ val x := le_of_pow_le_pow_left₀ two_ne_zero x0.le (by linarith only [R2, sq_nonneg (val N)])
  have th := thV_eq Θ np.le x0 nx
  rw [← hR] at th
  obtain ⟨T2, nT⟩ := high_T np x0 R0 R2 rfl hc
  obtain ⟨m, eF⟩ := hF.e
  have D0 : 0 < val x + R := by linarith only [x0, R0]
  have D1 : val x + R ≤ 2 ^ 129 := by norm_num at X1 ⊢; linarith only [X1, Rx]
  set T := val N / (val x + R) with hT
  have T0 : 0 < T := div_pos np D0
  have T1 : T ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (T2.trans (by norm_num))
  have Tl : 1 / 2 ^ 278 ≤ T := by
    refine le_trans (le_of_eq ?_) (div_le_div₀ np.le n0 D0 D1)
    rw [div_div, ← pow_add]
  have eN : Rl (val N) (val N) 0 := Rl.refl _
  obtain ⟨fd, ed⟩ := rl_add fx fr ((Rl.refl _).mono (by norm_num)) er (by norm_num) x0.le R0.le
    (mid_of (a := 0) (by rw [pow_zero]; linarith only [R1, x0]) D1 (by norm_num) (by norm_num))
  obtain ⟨ft, et⟩ := rl_div fN fd eN ed le_rfl (by norm_num) (by norm_num) (by norm_num) D0.ne' (mid_of (b := 0) Tl (by rwa [pow_zero]) (by norm_num) (by norm_num))
  rw [← hT] at et
  have NTl : 1 / 2 ^ 427 ≤ val N * T := by
    refine le_trans (le_of_eq ?_) (mul_le_mul n0 Tl (by positivity) np.le)
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have h58 : T ≤ 5774 / 10000 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (T2.trans (by norm_num))
  obtain ⟨fy, ey⟩ := rl_mul fN ft eN et le_rfl (by norm_num) (by norm_num) (mid_of (b := 24) NTl
    ((mul_le_mul n2 T1 T0.le (by positivity)).trans (le_of_eq (mul_one _))) (by norm_num) (by norm_num))
  obtain ⟨fw, ew⟩ := rl_mul ft ft et et (by norm_num) (by norm_num) (by norm_num) (mid_of (a := 556) (b := 0)
    ((by rw [div_mul_div_comm, one_mul, ← pow_add] : (1 : ℝ) / 2 ^ 556 = 1 / 2 ^ 278 * (1 / 2 ^ 278)).trans_le (mul_le_mul Tl Tl (by positivity) T0.le))
    (by rw [pow_zero]; exact (mul_le_mul T1 T1 T0.le zero_le_one).trans (mul_one _).le) (by norm_num) (by norm_num))
  obtain ⟨f, l, e⟩ := sF_ok2 fma false (T := T) (N := val N) fy fw hF.f hF.l le_rfl np (n2.trans (by norm_num)) Tl NTl T2
    (ey.mono (by norm_num)) (by rw [sq]; exact ew.mono (by norm_num))
  have nT0 : 0 < val N * T := by positivity
  refine ⟨f, l, m, val N * T * (2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15)) + 1 / 2 ^ 43, ?_, ?_, ?_⟩
  · rw [th]
    have kpi : Real.pi * kap false = 2 := by rw [kap, ite_eq_right (by decide)]; field_simp
    have akp : Real.pi * |kap false| = 2 := by
      have := Real.pi_pos
      rw [kap, ite_eq_right (by decide), abs_of_pos (by positivity)]; field_simp
    rw [ite_eq_right (by decide)] at e
    generalize val (sF _ _ _ _ _) = v at *
    generalize val F = F at *
    have e2 := mul_le_mul_of_nonneg_left e Real.pi_pos.le
    rw [pi_abs] at e2
    have r1 : Real.pi * (|kap false| * (val N * T) * (T ^ 2 * (48 / 10 ^ 15) + 1 / 2 * (2 / 10 ^ 15)) + (2 + 1) / 2 ^ 50) =
        val N * T * (2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15)) + Real.pi * ((2 + 1) / 2 ^ 50) := by
      linear_combination val N * T * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15) * akp
    rw [r1] at e2
    rw [show Real.pi * v + 2 * Real.pi * m - (val x - val N * (Real.pi / 2) + val N * (2 * Real.arctan T - T) + Θ) =
      Real.pi * (v - (kap false * (val N * (Real.arctan T - T) + 1 / 2 * (val N * T)) + F)) +
        (Real.pi * F + 2 * Real.pi * m - (val x - val N * (Real.pi / 2) + Θ)) by
        linear_combination (val N * (Real.arctan T - T) + 1 / 2 * (val N * T)) * kpi]
    refine (abs_add_le _ _).trans ((add_le_add e2 eF).trans ?_)
    have := Real.pi_lt_four
    norm_num; linarith only [this]
  · have a := mul_le_mul n2 h58 T0.le (by positivity)
    have b : 2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15) ≤ 3401 / 10 ^ 17 := by norm_num at T2 ⊢; linarith only [T2]
    have c := mul_le_mul a b (by positivity) (by positivity)
    norm_num at c ⊢; linarith only [c]
  · have U1 : 1 / R ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith only [R1])
    have b : 2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15) ≤ 4 / 10 ^ 14 := by norm_num at T2 ⊢; linarith only [T2]
    have a1 : val N * T * (1 / R) ≤ 1001 / 1000 := by
      rw [mul_one_div, div_le_iff₀ R0]; linarith only [nT]
    have a2 : val N ^ 2 * (1 / R) ^ 2 ≤ 31 / 10 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; norm_num at hc ⊢; linarith only [hc, sq_nonneg (val N)]
    have a3 : val N * T * (1 / R + val N ^ 2 * (1 / R) ^ 3) ≤ 5 := by
      have := mul_le_mul a1 a2 (by positivity) (by norm_num)
      calc _ = val N * T * (1 / R) + val N * T * (1 / R) * (val N ^ 2 * (1 / R) ^ 2) := by ring
        _ ≤ _ := by norm_num at this a1 ⊢; linarith only [this, a1]
    have a4 := mul_le_mul a3 b (by positivity) (by norm_num)
    have a5 := add_le_add U1 hg
    calc _ = val N * T * (1 / R + val N ^ 2 * (1 / R) ^ 3) * (2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15)) + 1 / 2 ^ 43 * (1 / R + val N ^ 2 * (1 / R) ^ 3) := by ring
      _ ≤ _ := by norm_num at a4 a5 ⊢; linarith only [a4, a5]

/-- The order 0. -/
private theorem sF_zero (fma : Bool) {y w F : Binary64} (fy : Fin64 y) (fw : Fin64 w) (fF : Fin64 F) (y0 : val y = 0) (w0 : val w = 0) (hF : |val F| ≤ 2) :
    Fin64 (sF fma false y w F) ∧ |val (sF fma false y w F) - val F| ≤ 3 / 2 ^ 49 := by
  obtain ⟨fk, -⟩ := w_kap false
  obtain ⟨f3, -⟩ := est_fine fma fw (by rw [w0, abs_zero]; exact zero_le_one) (k := 4) (by norm_num) at_fin.1 (by decide +kernel) (at_fin.2.trans (by norm_num))
  change Fin64 (poF fma 4 OscData.atW w) at f3
  have g0 : OnGrid (0 : ℝ) := onGrid_zero
  unfold sF
  rw [ite_eq_right (by decide)] at fk
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  obtain ⟨f1, -⟩ := mul_ok fy fk (by rw [y0, zero_mul, abs_zero]; positivity)
  have v1 := mul_exact f1 (by rw [y0, zero_mul]; exact g0)
  rw [y0, zero_mul] at v1
  obtain ⟨f2, -⟩ := mul_ok f1 fw (by rw [v1, zero_mul, abs_zero]; positivity)
  have v2 := mul_exact f2 (by rw [v1, zero_mul]; exact g0)
  rw [v1, zero_mul] at v2
  obtain ⟨f4, e4⟩ := Mathri.Special.BesselK.F32.ma_ok fma f1 w_h.1 fF (M := 2) (by rw [v1, zero_mul, abs_zero, zero_add]; exact hF) (by norm_num)
  rw [v1, zero_mul, zero_add] at e4
  obtain ⟨f5, e5⟩ := Mathri.Special.BesselK.F32.ma_ok fma f2 f3 f4 (M := 3) (by
    rw [v2, zero_mul, abs_zero, zero_add]
    have := abs_sub_abs_le_abs_sub (val (maM .nearest fma (y * f64w 0x3fe45f306dc9c883) (f64w 0x3fe0000000000000) F)) (val F)
    norm_num at e4 ⊢; linarith only [this, e4, hF]) (by norm_num)
  rw [v2, zero_mul, zero_add] at e5
  refine ⟨f5, (abs_sub_le _ _ _).trans ((add_le_add e5 e4).trans (by norm_num))⟩

private theorem ph_zero (fma : Bool) {r N x F : Binary64} {R Θ : ℝ} (fr : Fin64 r) (fa : Fin64 N) (er : BesselN.F32.Rl (val r) R (254 / 100))
    (h0 : val N = 0) (fx : Fin64 x) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 128) (hR : R = √(val x ^ 2 - val N ^ 2)) (R1 : 58 / 10 ≤ R)
    (hg : val N ^ 2 * (1 / R) ^ 3 ≤ 1 / 5) (FF : Fc F (val x - val N * (Real.pi / 2) + Θ)) :
    Ph (sF fma false (N * (N / (x + r))) (N / (x + r) * (N / (x + r))) F) (thV (val N) Θ (val x)) (1 / R + val N ^ 2 * (1 / R) ^ 3) := by
  have R0 : 0 < R := by linarith only [R1]
  have R3 : R = val x := by rw [hR, h0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq x0.le]
  have D0 : 0 < val x + R := by positivity
  obtain ⟨f4, e4⟩ := rl_add fx fr ((Rl.refl _).mono (by norm_num)) er (by norm_num) x0.le R0.le
    (mid_of (a := 0) (by rw [pow_zero]; linarith only [R1, x0]) (by rw [R3]; norm_num at x1 ⊢; linarith only [x1] : _ ≤ (2 : ℝ) ^ 129) (by norm_num) (by norm_num))
  have v4 : val (x + r) ≠ 0 := (mul_pos D0 (by norm_num)).trans_le (e4.pos D0 (by norm_num)).1 |>.ne'
  obtain ⟨f5, -⟩ := div_ok fa f4 v4 (by rw [h0, zero_div, abs_zero]; positivity)
  have v5 : val (N / (x + r)) = 0 := by rw [div_val f4 f5, h0, zero_div]; exact roundAt_of_onGrid onGrid_zero
  obtain ⟨f6, -⟩ := mul_ok fa f5 (by rw [h0, zero_mul, abs_zero]; positivity)
  have v6 := mul_exact f6 (by rw [h0, zero_mul]; exact onGrid_zero)
  obtain ⟨f7, -⟩ := mul_ok f5 f5 (by rw [v5, zero_mul, abs_zero]; positivity)
  have v7 := mul_exact f7 (by rw [v5, zero_mul]; exact onGrid_zero)
  obtain ⟨m, eF⟩ := FF.e
  obtain ⟨f8, e8⟩ := sF_zero fma f6 f7 FF.f (by rw [v6, h0, zero_mul]) (by rw [v7, v5, zero_mul]) FF.l
  refine ⟨f8, ?_, m, 1 / 2 ^ 43, ?_, by norm_num, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (sF fma false (N * (N / (x + r))) (N / (x + r) * (N / (x + r))) F)) (val F)
    refine (sub_le_iff_le_add.1 (this.trans e8)).trans ((add_le_add_right FF.l _).trans (by norm_num))
  · rw [thV, h0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq x0.le, zero_mul, sub_zero]
    rw [h0, zero_mul, sub_zero] at eF
    generalize val (sF _ _ _ _ _) = w at *
    generalize val F = G at *
    have e9 := mul_le_mul Real.pi_lt_four.le e8 (abs_nonneg _) (by norm_num)
    rw [pi_abs] at e9
    rw [show Real.pi * w + 2 * Real.pi * m - (val x + Θ) = Real.pi * (w - G) +
      (Real.pi * G + 2 * Real.pi * m - (val x + Θ)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add e9 eF).trans (by norm_num))
  · have U1 : 1 / R ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith only [R1])
    have := add_le_add U1 hg
    norm_num at this ⊢; linarith only [this]

/-- **The phase**, whichever its form: `b = 0`, `v = a` or `b = a`, `v = -a`. -/
theorem ph_ok (fma y : Bool) {d m r x a b v : Binary64} {z : Binary32} {R : ℝ} (fd : Fin64 d) (fm : Fin64 m) (fa : Fin64 a) (fb : Fin64 b) (fv : Fin64 v)
    (hv : val b = 0 ∧ val v = val a ∨ val b = val a ∧ val v = -val a) (ed : Rl (val d) (val x ^ 2 - val a ^ 2) (304 / 100)) (em : Rl (val m) (val a ^ 2) (101 / 100))
    (fr : Fin64 r) (er : Rl (val r) R (254 / 100)) (na : val a = 0 ∨ 1 / 2 ^ 149 ≤ val a) (a2 : val a ≤ 2 ^ 24) (fx : Fin64 x) (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 128)
    (fz : F32.Fin32 z) (vz : |F32.val z| = val x) (hR : R = √(val x ^ 2 - val a ^ 2)) (R1 : 58 / 10 ≤ R) (hg : val a ^ 2 * (1 / R) ^ 3 ≤ 1 / 5) :
    let c := decide (f64w 0x4008000000000000 * d < m)
    let t := (if c then r else a) / (if c then a else x + r)
    let F := phF (if c then phD y else phU (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) 0#32) + ohF c b v
    Ph (sF fma c (a * t) (t * t) F) (thV (val a) (-(Real.pi / 4)) (val x) + (Real.pi * val b - (if y then Real.pi / 2 else 0)))
      (1 / R + val a ^ 2 * (1 / R) ^ 3) := by
  intro c t F
  have R0 : 0 < R := by linarith only [R1]
  have R2 : R ^ 2 = val x ^ 2 - val a ^ 2 := by rw [hR]; exact Real.sq_sqrt (Real.sqrt_pos.1 (hR ▸ R0)).le
  have a0 : 0 ≤ val a := na.elim (fun h => h.ge) fun h => (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149).trans h
  have Na : Nt (val a) := na.imp id fun h => (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans
    (h.trans (le_abs_self _))
  have la : |val a| ≤ 2 ^ 24 := by rw [abs_of_nonneg a0]; exact a2
  have ov : Nt (val v) ∧ |val v| ≤ 2 ^ 24 := by
    rcases hv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact ⟨Na, la⟩
    · unfold Nt; rw [neg_eq_zero, abs_neg]; exact ⟨Na, la⟩
  have ob : Nt (val b) ∧ |val b| ≤ 2 ^ 24 := by
    rcases hv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ⟨.inl rfl, by rw [abs_zero]; positivity⟩
    · exact ⟨Na, la⟩
  obtain ⟨fo, lo, k, vo⟩ := oh_ok c fb fv ob.2 ov.2 ob.1 ov.1
  have S2 : val x ^ 2 - val a ^ 2 ≤ 2 ^ 256 := by
    have := pow_le_pow_left₀ x0.le x1 2
    rw [← pow_mul, show 128 * 2 = 256 from rfl] at this
    linarith only [this, sq_nonneg (val a)]
  have S0 : 1 ≤ val x ^ 2 - val a ^ 2 := by rw [← R2]; exact one_le_pow₀ (by linarith only [R1])
  obtain ⟨f3, e3⟩ := rl_mul w3.1 fd (by rw [w3.2]; exact Rl.refl 3) ed le_rfl (by norm_num) (by norm_num) (.inr (by
    rw [abs_of_pos (by positivity)]
    refine ⟨le_trans (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 990)) (by linarith only [S0]), ?_⟩
    exact (mul_le_mul (by norm_num : (3 : ℝ) ≤ 2 ^ 2) S2 (by linarith only [S0]) (by positivity)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have p := e3.pos (by linarith only [S0]) (by norm_num)
  have q : val a ^ 2 * (1 - 1 / 2 ^ 43) ≤ val m ∧ val m ≤ val a ^ 2 * (1 + 1 / 2 ^ 43) := by
    rcases na with h | h
    · rw [BesselN.F32.Rl, h] at em; norm_num at em; rw [em, h]; norm_num
    · exact em.pos (pow_pos ((by positivity : (0 : ℝ) < 1 / 2 ^ 149).trans_le h) 2) (by norm_num)
  have th : ∀ e : ℝ, thV (val a) (-(Real.pi / 4)) (val x) + (e - (if y then Real.pi / 2 else 0)) = thV (val a) (dY y + e) (val x) := fun e => by
    simp only [thV, dY]; ring
  rw [th]
  by_cases h : f64w 0x4008000000000000 * d < m
  · have hc : c = true := decide_eq_true h
    rw [lt_iff f3 fm] at h
    have k3 : 3 * R ^ 2 ≤ val a ^ 2 * (1 + 1 / 2 ^ 41) := by
      rw [R2]; norm_num at p q ⊢; linarith only [p.1, q.2, h, S0, sq_nonneg (val a)]
    have n1 : 1 / 2 ^ 149 ≤ val a := na.resolve_left fun h0 => by
      rw [h0] at k3; norm_num at k3; linarith only [k3, pow_pos R0 2]
    obtain ⟨f1, l1, e1⟩ := phD_val y
    rw [hc, ite_eq_left rfl] at vo
    rw [hc] at fo lo
    have FF := fc_add (H := val b) (k := k) (m := 0) (Θ := dY y) f1 fo l1 lo (by
      rw [Int.cast_zero, mul_zero, add_zero]; exact e1.trans (by norm_num)) vo
    have := ph_low fma fr fa er n1 a2 x0 hR R1 k3 hg FF
    simp only [t, F, hc, ite_true]
    exact this
  · have hc : c = false := decide_eq_false h
    rw [lt_iff f3 fm, not_lt] at h
    have k3 : val a ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * R ^ 2 := by
      rw [R2]; norm_num at p q ⊢; linarith only [p.2, q.1, h, S0, sq_nonneg (val a)]
    have Rx : R ≤ val x := le_of_pow_le_pow_left₀ two_ne_zero x0.le (by linarith only [R2, sq_nonneg (val a)])
    obtain ⟨f1, l1, m1, e1⟩ := ph_spec fz (by rw [vz]; linarith only [Rx, R1]) 0#32 y
    rw [hc, ite_eq_right (by decide)] at vo
    rw [hc] at fo lo
    have FF := fc_add (H := -(val v / 2)) (k := k) (m := m1) (Θ := val x + dY y) f1 fo l1 lo (by
      rw [vz] at e1
      refine (le_of_eq (congrArg _ ?_)).trans e1
      rw [dY, show (0#32).toNat = 0 from rfl]; push_cast; ring) vo
    rw [show val x + dY y + Real.pi * -(val v / 2) = val x - val a * (Real.pi / 2) + (dY y + Real.pi * val b) by
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring] at FF
    simp only [t, F, hc, Bool.false_eq_true, ite_false]
    rcases na with h0 | n1
    · exact ph_zero fma fr fa er h0 fx x0 x1 hR R1 hg FF
    · exact ph_high fma fr fa er n1 a2 fx x0 x1 hR R1 k3 hg FF

end Mathri.Special.BesselJV.F32
