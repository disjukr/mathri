/-
The value before the last rounding for `2^-26 ≤ |φ|`: `smD` for `|φ| < π/2` (`sm_err`) and `bgD` beyond (`bg_err`), from binary64 sine and
cosine. `G = |sin φ|/(|1 - ν sin²φ|·Δ)` is at most `|φ·∂Π/∂φ|`.
-/
module

public import Mathri.Special.Ellint3.F32.Red
public import Mathri.Special.Ellint3.F32.Shell
public import Mathri.Special.CompEllint3.F32.Fn
import Mathri.Special.Ellint3.F32.Size
import Mathri.Special.CompEllint3.F32.Proof
import Mathri.Special.Real.EllPRed
import Mathri.F32.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

/-- `redV` on `|c|`. -/
def redA (b : Bool) (s c m m1 v : Binary64) : Binary64 := redV b (if c < d64 0 then -c else c) (c * c + m1 * (s * s)) (s * s) m m1 v

def smD (b : Bool) (s c m m1 v : Binary64) : Binary64 := s * redA b s c m m1 v

def bgD (b : Bool) (X s c m m1 v : Binary64) : Binary64 := bgV X s c (CompEllint3.F32.mainD m v) (redA b s c m m1 v)

variable {ν m : ℝ}

noncomputable def gR (ν m φ : ℝ) : ℝ := |sin φ| / (|1 - ν * sin φ ^ 2| * dl m φ)

private theorem cabs {s c : Binary64} {X : ℝ} (h : SC s c X) : Ap 1024 64 (if c < d64 0 then -c else c) |cos X| := by
  obtain ⟨p, n⟩ := abs_ap h.fc h.ec h.lc (Real.abs_cos_le_one _)
  obtain ⟨f0, e0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have e0' : val (d64 0) = 0 := by exact_mod_cast e0
  have c0 : cos X ≠ 0 := fun h0 => by have := h.lc; rw [h0, abs_zero] at this; norm_num at this
  rcases lt_or_gt_of_ne c0 with t | t
  · rw [ite_eq_left ((lt_iff h.fc f0).2 (by rw [e0']; exact (n t).2)), abs_of_neg t]; exact (n t).1
  · rw [ite_eq_right (fun u => absurd ((lt_iff h.fc f0).1 u) (by rw [e0']; exact (p t).2.not_gt)), abs_of_pos t]; exact (p t).1

/-- What `redA` is given, at the reduced amplitude `|r|`. -/
theorem rin_of {s c mf m1 v : Binary64} {X r : ℝ} (h : SC s c X) (hm : MM mf m1 m) (hp : PI ν m v mf) (hr : |r| ≤ π / 2) (hs : sin r ^ 2 = sin X ^ 2)
    (hc : cos r ^ 2 = cos X ^ 2) (h1 : 1 / 2 ^ 24 ≤ 1 - m ∨ 1 / 2 ^ 24 ≤ |cos X|) (h2 : ν = 1 → 1 / 2 ^ 24 ≤ |cos X|) :
    RIn ν m |r| (if c < d64 0 then -c else c) (c * c + m1 * (s * s)) (s * s) mf m1 v := by
  have r0 := abs_nonneg r
  have es : sin |r| ^ 2 = sin X ^ 2 := by rcases abs_choice r with t | t <;> rw [t] <;> [exact hs; (rw [sin_neg, neg_sq]; exact hs)]
  have ec : cos |r| = |cos X| := by
    rw [cos_abs, ← abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [(abs_le.1 hr).1]) (abs_le.1 hr).2)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hc
  have S0 : 0 < sin |r| := lt_of_le_of_ne (sin_nonneg_of_nonneg_of_le_pi r0 (by linarith only [hr, pi_pos])) fun t => by
    rw [← t] at es; have := h.sin2; rw [← es] at this; norm_num at this
  have C0 : 1 / 2 ^ 61 ≤ cos |r| := by rw [ec]; exact h.lc
  have c1 := h.lc
  have cs := Real.sin_sq_add_cos_sq X
  have σ0 := sq_nonneg (sin X)
  have q : (1 / 2 ^ 12) ^ 2 ≤ 1 - m * sin X ^ 2 ∨ (1 / 2 ^ 24 ≤ |cos X| ∧ cos X ^ 2 ≤ 1 - m * sin X ^ 2) := by
    rcases h1 with t | t
    · left; have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one X) hm.m0; norm_num at t ⊢; linarith only [this, t]
    · right; exact ⟨t, by linarith only [mul_le_mul_of_nonneg_right hm.h1 σ0, cs]⟩
  have q0 : 1 / 2 ^ 48 ≤ 1 - m * sin X ^ 2 := by
    rcases q with t | ⟨t, u⟩
    · exact le_trans (by norm_num) t
    · refine le_trans ?_ u; rw [← sq_abs]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) t 2)
  have cA := cabs h
  refine ⟨hp, ⟨⟨hm.m0, hm.h1, r0, hr, by rw [es]; exact lt_of_lt_of_le (by positivity) q0⟩, S0, lt_of_lt_of_le (by positivity) C0⟩, ?_, ?_, by rw [ec]; exact cA, ?_, fun t => ?_⟩
  · rw [es]; exact corIn_of h hm q0 cA
  · rw [es]; exact sq_ap h.fs h.es h.ls (Real.abs_sin_le_one X)
  · unfold dl
    rw [es, ec]
    rcases q with t | ⟨t, u⟩
    · exact le_trans (by norm_num) (mul_le_mul (Real.le_sqrt_of_sq_le t) c1 (by positivity) (Real.sqrt_nonneg _))
    · exact le_trans (by norm_num) (mul_le_mul (t.trans (Real.le_sqrt_of_sq_le ((sq_abs _).le.trans u))) t (by positivity) (Real.sqrt_nonneg _))
  · rw [ec]; exact le_trans (by norm_num) (h2 t)

/-- The sign. -/
theorem odd_at {r V : ℝ} (h : In0 m |r|) (hw : 1 - ν * sin r ^ 2 ≠ 0) (e : incP ν m |r| = sin |r| * V) :
    incP ν m r = sin r * V ∧ Filter.Tendsto (cutP ν m r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m r)) := by
  rcases abs_choice r with t | t
  · rw [t] at h e; exact ⟨e, lim0 h hw⟩
  · have hw' : 1 - ν * sin |r| ^ 2 ≠ 0 := by rw [t, sin_neg, neg_sq]; exact hw
    have l := lim0 h hw'
    have k := incP_neg l
    have k' := (l.neg).congr fun ε => (cutP_neg ν m |r| ε).symm
    rw [show -|r| = r by linarith only [t]] at k k'
    refine ⟨by rw [k, e, t, sin_neg]; ring, by rw [k]; exact k'⟩

theorem facts {φ : ℝ} {v mf : Binary64} (h : In0 m φ) (hf : PI ν m v mf) (hν : 1 < ν) (hw : 1 - ν * sin φ ^ 2 ≠ 0) :
    0 ≤ incX (m / ν) m φ ∧ incX (m / ν) m φ ≤ |incP ν m φ| + 2 * gR ν m φ ∧ |incP ν m φ| ≤ 2 * gR ν m φ + incX (m / ν) m φ ∧ 0 ≤ gR ν m φ := by
  have hN : m / ν < 1 := (div_lt_one (by linarith only [hν])).2 (hf.m1.trans_lt hν)
  have x := (incX_mono (div_nonneg hf.m0 (by linarith only [hν])) hN h.toAng h.p0 le_rfl).1
  have t := T_le h hν.le hN hw
  have t0 := mul_nonneg h.S0.le (T_nn (ν := ν) h hN)
  have e := piT h (by linarith only [hν] : ν ≠ 0) hN hw
  have w0 := abs_pos.2 hw
  have D0 := h.D0
  have S0 := h.S0
  have G0 : 0 ≤ gR ν m φ := by unfold gR; positivity
  have c := mul_le_mul_of_nonneg_right (cos_le_one φ) G0
  rw [show sin φ * cos φ / (|1 - ν * sin φ ^ 2| * dl m φ) = cos φ * gR ν m φ by unfold gR; rw [abs_of_pos S0]; ring] at t
  refine ⟨x, by linarith only [neg_abs_le (incP ν m φ), e, t, c], ?_, G0⟩
  rw [abs_le]; constructor <;> linarith only [e, t, c, t0, x, G0]

theorem gR_abs (r : ℝ) : gR ν m |r| = gR ν m r := by
  have : sin |r| ^ 2 = sin r ^ 2 := by rcases abs_choice r with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  have a := (sq_eq_sq_iff_abs_eq_abs _ _).1 this
  unfold gR dl; rw [this, a]

/-- Neither `G` nor `Π` is tiny. -/
theorem base_low {s : ℝ} (hν : |ν| ≤ 2 ^ 128) (s0 : 1 / 2 ^ 79 ≤ s) (s1 : s ≤ 1) : 1 / 2 ^ 130 ≤ s / (1 + |ν| * s ^ 2) := by
  have p0 : 0 < s := lt_of_lt_of_le (by positivity) s0
  rw [le_div_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_right hν (sq_nonneg s)
  have b : s ^ 2 ≤ s := by rw [sq]; exact mul_le_of_le_one_left p0.le s1
  norm_num at a s0 ⊢
  linarith only [a, b, s0]

theorem gR_low {φ : ℝ} (hν : |ν| ≤ 2 ^ 128) (m0 : 0 ≤ m) (hd : 0 < 1 - m * sin φ ^ 2) (hw : 1 - ν * sin φ ^ 2 ≠ 0) (s0 : 1 / 2 ^ 79 ≤ |sin φ|) :
    1 / 2 ^ 130 ≤ gR ν m φ := by
  refine (base_low hν s0 (abs_sin_le_one φ)).trans ?_
  unfold gR
  have D0 : 0 < dl m φ := Real.sqrt_pos.2 hd
  refine div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (abs_pos.2 hw) D0) ?_
  have d1 : dl m φ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [mul_nonneg m0 (sq_nonneg (sin φ))])
  have d2 : |1 - ν * sin φ ^ 2| ≤ 1 + |ν| * |sin φ| ^ 2 := by
    refine (abs_sub _ _).trans ?_; rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (sin φ)), sq_abs]
  exact (mul_le_mul d2 d1 D0.le (by positivity)).trans (mul_one _).le

/-- `redV` at `|r|`, for all three bounds at once: the error `e` times `|sin r|`. -/
theorem red_all {r : ℝ} {c q s2 mf m1 v : Binary64} (h : RIn ν m |r| c q s2 mf m1 v) (b : Bool) (hw : 1 - ν * sin r ^ 2 ≠ 0) :
    ∃ V e, incP ν m r = sin r * V ∧ Filter.Tendsto (cutP ν m r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (incP ν m r)) ∧
      |sin r| * |val (redV b c q s2 mf m1 v) - V| ≤ e ∧ abs (incP ν m |r|) = |incP ν m r| ∧ (ν ≤ 1 → e ≤ 3 / 10 ^ 9 * |incP ν m r|) ∧
      (1 < ν → e ≤ 11 / 10 ^ 10 * gR ν m r + 122 / 10 ^ 12 * incX (m / ν) m |r|) ∧
      (1 < ν → cos r ^ 2 ≤ 2 ^ 9 * (1 - ν * sin r ^ 2) → e ≤ 142 / 10 ^ 10 * |incP ν m r|) := by
  have es : sin |r| ^ 2 = sin r ^ 2 := by rcases abs_choice r with t | t <;> rw [t]; rw [sin_neg, neg_sq]
  have as : |sin r| = sin |r| := by rw [← abs_of_pos h.an.S0]; exact ((sq_eq_sq_iff_abs_eq_abs _ _).1 es).symm
  have ec : cos |r| = cos r := cos_abs r
  have hw' : 1 - ν * sin |r| ^ 2 ≠ 0 := by rw [es]; exact hw
  have ex : ∃ V, incP ν m |r| = sin |r| * V ∧ (ν ≤ 1 → sin |r| * |val (redV b c q s2 mf m1 v) - V| ≤ 3 / 10 ^ 9 * abs (incP ν m |r|)) ∧
      (1 < ν → sin |r| * |val (redV b c q s2 mf m1 v) - V| ≤ 11 / 10 ^ 10 * gR ν m r + 122 / 10 ^ 12 * incX (m / ν) m |r|) ∧
      (1 < ν → cos r ^ 2 ≤ 2 ^ 9 * (1 - ν * sin r ^ 2) → sin |r| * |val (redV b c q s2 mf m1 v) - V| ≤ 142 / 10 ^ 10 * abs (incP ν m |r|)) := by
    rcases le_or_gt ν 1 with t | t
    · obtain ⟨V, e1, e2⟩ := redV_le h b t
      exact ⟨V, e1, fun _ => e2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)), fun u => absurd t (not_le.2 u), fun u => absurd t (not_le.2 u)⟩
    · obtain ⟨V, e1, e2⟩ := redV_gt h b t hw'
      refine ⟨V, e1, fun u => absurd u (not_le.2 t), fun _ => ?_, fun _ n => ?_⟩
      · rw [← gR_abs]; unfold gR; rw [abs_of_pos h.an.S0]; exact e2
      · obtain ⟨V', e1', e2'⟩ := redV_near h b t (by rw [ec, es]; exact n)
        have : V' = V := mul_left_cancel₀ h.an.S0.ne' (e1'.symm.trans e1)
        rw [this] at e2'
        exact e2'.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  obtain ⟨V, e1, a1, a2, a3⟩ := ex
  obtain ⟨o1, o2⟩ := odd_at h.an hw e1
  have ap : abs (incP ν m |r|) = |incP ν m r| := by rw [e1, o1, abs_mul, abs_mul, as, abs_of_pos h.an.S0]
  rw [ap] at a1 a3
  exact ⟨V, _, o1, o2, by rw [as], ap, a1, a2, a3⟩

/-- **`|X| < π/2`.** -/
theorem sm_err {s c mf m1 v : Binary64} {X : ℝ} (h : SC s c X) (hm : MM mf m1 m) (hp : PI ν m v mf) (b : Bool) (hr : |X| ≤ π / 2) (hc : 1 / 2 ^ 24 ≤ |cos X|) :
    Fin64 (smD b s c mf m1 v) ∧ (1 - ν * sin X ^ 2 ≠ 0 →
      (ν ≤ 1 → |val (smD b s c mf m1 v) - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190) ∧
      (1 < ν → |val (smD b s c mf m1 v) - incP ν m X| ≤ 3 / 10 ^ 9 * (|incP ν m X| + gR ν m X) + 1 / 2 ^ 190) ∧
      (1 < ν → cos X ^ 2 ≤ 2 ^ 9 * (1 - ν * sin X ^ 2) → |val (smD b s c mf m1 v) - incP ν m X| ≤ 145 / 10 ^ 10 * |incP ν m X| + 1 / 2 ^ 190)) := by
  have R := rin_of h hm hp hr rfl rfl (.inr hc) fun _ => hc
  obtain ⟨f, bA⟩ := redV_fin R b
  have go : ∀ {V e : ℝ}, |sin X| * |val (redA b s c mf m1 v) - V| ≤ e → _ := fun {V e} k => smV_spec h.fs h.es (Real.abs_sin_le_one X) f bA k
  refine ⟨(go (V := 0) le_rfl).1, fun hw => ?_⟩
  obtain ⟨V, e, o1, -, k, ap, a1, a2, a3⟩ := red_all R b hw
  have g := (go k).2.2
  rw [← o1] at g
  have P0 := abs_nonneg (incP ν m X)
  have c200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 190 := by norm_num
  refine ⟨fun t => ?_, fun t => ?_, fun t n => ?_⟩
  · have := a1 t
    refine g.trans ?_
    norm_num at c200 ⊢; linarith only [this, P0]
  · obtain ⟨x0, x1, -, G0⟩ := facts R.an hp t (by rcases abs_choice X with u | u <;> rw [u] <;> [exact hw; (rw [sin_neg, neg_sq]; exact hw)])
    rw [ap, gR_abs] at x1
    rw [gR_abs] at G0
    have := a2 t
    refine g.trans ?_
    norm_num at c200 ⊢; linarith only [this, P0, x0, x1, G0]
  · have := a3 t n
    refine g.trans ?_
    norm_num at c200 ⊢; linarith only [this, P0]

end Mathri.Special.Ellint3.F32
