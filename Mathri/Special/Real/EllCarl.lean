/-
The elliptic integrals of `Mathri.Special.Real.EllInc` after `n` halvings, from `z = 1` (`incF_chain`, `incE_chain`), and the
integrals that are left, as `Mathri.Special.Real.EllSer` expands them (`F_end`, `E_end`). `z_ge2`, `z_ge3` and `z_ge6` bound the
`z` that is reached from below.
-/
module

public import Mathri.Special.Real.EllInc
public import Mathri.Special.Real.EllSer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Real

open _root_.Real intervalIntegral Set EllSer

variable {m σ z : ℝ}

/-- `z` after `n` halvings. -/
noncomputable def zs (m σ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextZ m σ (zs m σ n)

/-- What the halvings leave behind in `E`. -/
noncomputable def sumS (m σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sumS m σ n + 2 ^ n / (zs m σ (n + 1) * √(zs m σ n))

theorem zs_st (h : StZ m σ 1) : ∀ n, StZ m σ (zs m σ n)
  | 0 => h
  | n + 1 => (zs_st h n).next

theorem zs_lt (h : StZ m σ 1) (n : ℕ) : σ < zs m σ (n + 1) := (zs_st h n).next_lt

theorem incF_chain (h : StZ m σ 1) : ∀ n, incF m (arcsin √σ) = 2 ^ n * incF m (angZ σ (zs m σ n))
  | 0 => by simp [zs, angZ]
  | n + 1 => by
    rw [incF_chain h n, (zs_st h n).incF_next, pow_succ]
    show _ = 2 ^ n * 2 * incF m (angZ σ (nextZ m σ (zs m σ n)))
    ring

theorem incE_chain (h : StZ m σ 1) : ∀ n, incE m (arcsin √σ) = 2 ^ n * incE m (angZ σ (zs m σ n)) - m * σ * √σ * sumS m σ n
  | 0 => by simp [zs, angZ, sumS]
  | n + 1 => by
    have z0 := (zs_st h n).z0
    rw [incE_chain h n, (zs_st h n).incE_next, pow_succ, Real.sqrt_div h.s0]
    simp only [zs, sumS]
    ring

/-- **The first kind about its center.** -/
theorem F_end (h : StZ m σ z) (hx : σ < z) {t : ℝ} (ht : t = σ / (z - (1 + m) / 3 * σ)) :
    incF m (angZ σ z) = √t * ∫ w in (0 : ℝ)..1, w ^ 0 *
      (√(1 - ((1 - m + m ^ 2) / 3 * t ^ 2 * (w ^ 2) ^ 2 + (2 - m) * (1 - 2 * m) * (1 + m) / 27 * t ^ 3 * (w ^ 2) ^ 3)))⁻¹ := by
  have c := center h hx (β := (1 + m) / 3) (by linarith only [h.m0]) (by linarith only [h.m1]) (g := fun _ => 1) continuous_const
  simp only [one_mul] at c
  rw [← ht] at c
  refine c.trans (congrArg _ (integral_congr fun w _ => ?_))
  simp only [pow_zero, one_mul]
  congr 2
  unfold cenH; ring

/-- **The second kind about its center.** -/
theorem E_end (h : StZ m σ z) (hx : σ < z) {T β : ℝ} (hβ : β = (1 + m) / 5) (hT : T = σ / (z - β * σ)) :
    incE m (angZ σ z) = incF m (angZ σ z) - m * (T * √T) * ∫ w in (0 : ℝ)..1, w ^ 2 *
      (√(1 - (-((m - 10 * β ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (3 * β * m - 20 * β ^ 3) * T ^ 3 * (w ^ 2) ^ 3 +
        (3 * β ^ 2 * m - 15 * β ^ 4) * T ^ 4 * (w ^ 2) ^ 4 + (β ^ 3 * m - 4 * β ^ 5) * T ^ 5 * (w ^ 2) ^ 5))))⁻¹ := by
  have b0 : 0 ≤ β := by rw [hβ]; linarith only [h.m0]
  have b1 : β < 1 := by rw [hβ]; linarith only [h.m1]
  have c := center h hx b0 b1 (g := fun s => s) continuous_id
  rw [← hT] at c
  have ha := h.ang
  have e1 : incE m (angZ σ z) = incF m (angZ σ z) - m * ∫ θ in (0 : ℝ)..angZ σ z, sin θ ^ 2 * (√(1 - m * sin θ ^ 2))⁻¹ := by
    have i2 : IntervalIntegrable (fun θ => sin θ ^ 2 * (√(1 - m * sin θ ^ 2))⁻¹) MeasureTheory.volume 0 (angZ σ z) :=
      (incF_integrable ha).continuousOn_mul (by fun_prop)
    unfold incE incF
    rw [← integral_const_mul, ← integral_sub (incF_integrable ha) (i2.const_mul m)]
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le ha.p0] at hθ
    have d := (ha.sub hθ.1 hθ.2).d
    have r := Real.sqrt_pos.2 d
    have q := Real.sq_sqrt d.le
    rw [← mul_assoc, ← one_sub_mul, eq_mul_inv_iff_mul_eq₀ r.ne']; linear_combination q
  rw [e1, c, mul_assoc m, mul_comm T, mul_assoc (√T), ← integral_const_mul T]
  congr 3
  refine integral_congr fun w hw => ?_
  rw [uIcc_of_le zero_le_one] at hw
  obtain ⟨p1, p2, p3⟩ := cen_pos h hx b0 b1 hw
  rw [← hT] at p1 p2 p3
  have H := cenH_pos h hx b0 b1 hw
  rw [← hT] at H
  rw [show 1 - (-((m - 10 * β ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (3 * β * m - 20 * β ^ 3) * T ^ 3 * (w ^ 2) ^ 3 +
        (3 * β ^ 2 * m - 15 * β ^ 4) * T ^ 4 * (w ^ 2) ^ 4 + (β ^ 3 * m - 4 * β ^ 5) * T ^ 5 * (w ^ 2) ^ 5)) =
      cenH m β T (w ^ 2) * (1 + β * T * w ^ 2) ^ 2 by
    have : m = 5 * β - 1 := by rw [hβ]; ring
    unfold cenH; rw [this]; ring, Real.sqrt_mul H.le, Real.sqrt_sq p3.le, mul_inv]
  ring

/-- The size of an integrated polynomial. -/
theorem itM_le {xs : List ℝ} {Xs : List ℚ} (h : LeL xs Xs) (d K : ℕ) :
    ∀ {l : List Mono}, (∀ t ∈ l, K ≤ t.2.2) → |itM xs d l| ≤ bdM Xs l / (2 * K + d + 1)
  | [], _ => by simp [itM, bdM]
  | (c, es, k) :: l, hk => by
    have i := itM_le h d K (l := l) fun t ht => hk t (List.mem_cons_of_mem _ ht)
    obtain ⟨m1, m2⟩ := mon_le h es
    have p : (2 * K + d + 1 : ℝ) ≤ 2 * k + d + 1 := by
      have : (K : ℝ) ≤ k := by exact_mod_cast hk _ List.mem_cons_self
      linarith only [this]
    have a : |(c : ℝ) * mon xs es / (2 * k + d + 1)| ≤ |(c : ℝ)| * monQ Xs es / (2 * K + d + 1) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * k + d + 1)]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left m1 (abs_nonneg _)) (by positivity) p
    unfold itM bdM
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [add_div]
    exact add_le_add a i

/-! ## The size of `z` -/

theorem sig_le (h : StZ m σ 1) : σ ≤ 1 := h.x

/-- One more halving of a `z` far from `1`. -/
theorem next_ge (h : StZ m σ z) (s1 : σ ≤ 1) {r p : ℝ} (r0 : 0 ≤ r) (p0 : 0 ≤ p) (hr : r ^ 2 ≤ z) (hp : p ^ 2 ≤ z - 1) :
    (r + p) ^ 2 ≤ nextZ m σ z := by
  have a := Real.le_sqrt_of_sq_le hr
  have b := Real.le_sqrt_of_sq_le (hp.trans (by linarith only [s1] : z - 1 ≤ z - σ))
  have ms : m * σ ≤ 1 := (mul_le_mul h.m1 s1 h.s0 zero_le_one).trans (by norm_num)
  have c := Real.le_sqrt_of_sq_le (hp.trans (by linarith only [ms] : z - 1 ≤ z - m * σ))
  unfold nextZ
  rw [sq]
  exact mul_le_mul (add_le_add a b) (add_le_add a c) (by positivity) (by positivity)

private theorem z1_ge (h : StZ m σ 1) {d : ℝ} (hd : d ^ 2 ≤ 1 - m * σ) :
    1 + d ≤ zs m σ 1 ∧ d ≤ zs m σ 1 - σ ∧ d + d ^ 2 ≤ zs m σ 1 - m * σ := by
  have a := Real.le_sqrt_of_sq_le hd
  have b := Real.sqrt_nonneg (1 - σ)
  have c : 1 + √(1 - m * σ) ≤ zs m σ 1 := by
    simp only [zs, nextZ, Real.sqrt_one]
    have := mul_nonneg b (by positivity : 0 ≤ 1 + √(1 - m * σ))
    linarith only [this]
  refine ⟨by linarith only [a, c], by linarith only [a, c, h.x], by linarith only [a, c, hd]⟩

/-- Two halvings from `1 - mσ ≥ 0.0499`. -/
theorem z_ge2 (h : StZ m σ 1) (hq : 499 / 10000 ≤ 1 - m * σ) : 257 / 100 ≤ zs m σ 2 := by
  obtain ⟨a, b, c⟩ := z1_ge h (d := 2233 / 10000) (le_trans (by norm_num) hq)
  have r1 := Real.le_sqrt_of_sq_le (le_trans (by norm_num : (11059 / 10000 : ℝ) ^ 2 ≤ _) a)
  have r2 := Real.le_sqrt_of_sq_le (le_trans (by norm_num : (4725 / 10000 : ℝ) ^ 2 ≤ _) b)
  have r3 := Real.le_sqrt_of_sq_le (le_trans (by norm_num : (5226 / 10000 : ℝ) ^ 2 ≤ _) c)
  show _ ≤ nextZ m σ (zs m σ 1)
  unfold nextZ
  exact le_trans (by norm_num) (mul_le_mul (add_le_add r1 r2) (add_le_add r1 r3) (by norm_num) (by positivity))

/-- Three. -/
theorem z_ge3 (h : StZ m σ 1) (hq : 499 / 10000 ≤ 1 - m * σ) : 815 / 100 ≤ zs m σ 3 := by
  have a := z_ge2 h hq
  have := next_ge (zs_st h 2) h.x (r := 1603 / 1000) (p := 12529 / 10000) (by norm_num) (by norm_num)
    (le_trans (by norm_num) a) (le_trans (by norm_num) (sub_le_sub_right a 1))
  exact le_trans (by norm_num) this

/-- Six halvings from `1 - mσ ≥ 2^-48`. -/
theorem z_ge6 (h : StZ m σ 1) (hq : 1 / 2 ^ 48 ≤ 1 - m * σ) : 1316 / 100 ≤ zs m σ 6 := by
  obtain ⟨a, b, c⟩ := z1_ge h (d := 1 / 2 ^ 24) (le_trans (by norm_num) hq)
  have z2 : 1 + 1 / 2 ^ 11 ≤ zs m σ 2 := by
    have r1 := Real.le_sqrt_of_sq_le (le_trans (by norm_num : (1 : ℝ) ^ 2 ≤ _) a)
    have r2 := Real.le_sqrt_of_sq_le (le_trans (by norm_num : (1 / 2 ^ 12 : ℝ) ^ 2 ≤ _) b)
    have r3 := Real.le_sqrt_of_sq_le (le_trans (by norm_num : (1 / 2 ^ 12 : ℝ) ^ 2 ≤ _) c)
    show _ ≤ nextZ m σ (zs m σ 1)
    unfold nextZ
    exact le_trans (by norm_num) (mul_le_mul (add_le_add r1 r2) (add_le_add r1 r3) (by norm_num) (by positivity))
  have z3 := next_ge (zs_st h 2) h.x (r := 1) (p := 2209 / 100000) (by norm_num) (by norm_num)
    (le_trans (by norm_num) z2) (le_trans (by norm_num) (sub_le_sub_right z2 1))
  have z4 := next_ge (zs_st h 3) h.x (r := 1022 / 1000) (p := 211 / 1000) (by norm_num) (by norm_num)
    (le_trans (by norm_num) z3) (le_trans (by norm_num) (sub_le_sub_right z3 1))
  have z5 := next_ge (zs_st h 4) h.x (r := 1232 / 1000) (p := 7205 / 10000) (by norm_num) (by norm_num)
    (le_trans (by norm_num) z4) (le_trans (by norm_num) (sub_le_sub_right z4 1))
  have z6 := next_ge (zs_st h 5) h.x (r := 1952 / 1000) (p := 1676 / 1000) (by norm_num) (by norm_num)
    (le_trans (by norm_num) z5) (le_trans (by norm_num) (sub_le_sub_right z5 1))
  exact le_trans (by norm_num) z6

end Mathri.Real
