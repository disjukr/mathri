/-
The functions of a row in `a = 16y/N` and `s = 2|μ|`: `t^{-v}·J_v` and `t^{-v}·x·J_v'` are near integer polynomials (`j_mat`, `jd_mat`), and
`t^v·Y_v`, `t^v·x·Y_v'` are, but for the logarithm's part `qh` times those (`y_mat`, `yd_up`, `yd_dn`).
-/
module

public import Mathri.Special.BesselJV.SmallLog
public import Mathri.Special.BesselJV.SmallBox
public import Mathri.Special.BesselN.TransPol
import Mathri.Special.BesselJV.Ord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Filter Topology Mathri.Special.BesselN Mathri.Special.BesselV

/-! ## Rounded matrices -/

/-- Row `j` of the matrix is `d_j/c_j·F_j`, within 10 in the sum of its coefficients. -/
def clOK (c d : ℕ → ℤ) (F : ℕ → List ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | j, r :: M => decide (0 < c j) && Nat.ble (asum (ax (c j) r (ax (-(d j)) (F j) []))) (10 * (c j).toNat) && clOK c d F (j + 1) M

theorem clOK_spec {c d : ℕ → ℤ} {F : ℕ → List ℤ} {a s : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∀ (M : List (List ℤ)) (j : ℕ), clOK c d F j M = true →
      |ev2 a s M - ∑ i ∈ range M.length, a ^ i * (d (j + i) / c (j + i) * ev1 s (F (j + i)))| ≤ 10 * M.length
  | [], _, _ => by simp [ev2]
  | r :: M, j, h => by
    rw [clOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have ih := clOK_spec a0 a1 s0 s1 M (j + 1) h2
    have c0 : (0 : ℝ) < c j := by exact_mod_cast h0
    have b := asum_le s0 s1 (ax (c j) r (ax (-(d j)) (F j) []))
    have b2 : (asum (ax (c j) r (ax (-(d j)) (F j) [])) : ℝ) ≤ 10 * c j := by
      have : (((c j).toNat : ℤ) : ℝ) = c j := by rw [Int.toNat_of_nonneg h0.le]
      rw [← this]; exact_mod_cast Nat.le_of_ble_eq_true h1
    rw [ax_ev, ax_ev, ev1] at b
    push_cast at b
    have e : c j * ev1 s r + (-(d j) * ev1 s (F j) + 0) = c j * (ev1 s r - d j / c j * ev1 s (F j)) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos c0] at b
    have b := le_of_mul_le_mul_left ((b.trans b2).trans (le_of_eq (mul_comm _ _))) c0
    rw [List.length_cons, sum_range_succ', ev2]
    simp only [pow_zero, one_mul, add_zero, pow_succ]
    have S : ∑ i ∈ range M.length, a ^ i * a * (d (j + (i + 1)) / c (j + (i + 1)) * ev1 s (F (j + (i + 1)))) =
        a * ∑ i ∈ range M.length, a ^ i * (d (j + 1 + i) / c (j + 1 + i) * ev1 s (F (j + 1 + i))) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [show j + (i + 1) = j + 1 + i by ring]; ring
    rw [S]
    set Z := ∑ i ∈ range M.length, a ^ i * (d (j + 1 + i) / c (j + 1 + i) * ev1 s (F (j + 1 + i)))
    have k : |a * (ev2 a s M - Z)| ≤ 10 * M.length := by
      rw [abs_mul, abs_of_nonneg a0]
      exact (mul_le_of_le_one_left (abs_nonneg _) a1).trans ih
    have t := abs_add_le (ev1 s r - d j / c j * ev1 s (F j)) (a * (ev2 a s M - Z))
    rw [show ev1 s r + a * ev2 a s M - (a * Z + d j / c j * ev1 s (F j)) = ev1 s r - d j / c j * ev1 s (F j) + a * (ev2 a s M - Z) by ring]
    push_cast
    linarith only [t, k, b]

def jOKm (P : List (List ℤ)) (m : ℕ) (N : ℤ) (M : List (List ℤ)) : Bool :=
  clOK (fun j => 16 ^ j * 2 ^ 8 * (j.factorial * (m + j).factorial : ℕ)) (fun j => (-N) ^ j) (fun j => P.getD (m + j) []) 0 M

def hOKm (N : ℤ) (L : List (List ℤ × ℕ)) (M : List (List ℤ)) : Bool :=
  clOK (fun j => 256 ^ j) (fun j => (-N) ^ j) (fun j => (L.getD j ([], 0)).1) 0 M

section
variable {P : List (List ℤ)} {N : ℤ} {m : ℕ} {M : List (List ℤ)} {s y a : ℝ}

theorem jOKm_spec (h : jOKm P m N M = true) (hy : 16 * y = N * a) (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |ev2 a s M / 2 ^ 64 - jS P m s y M.length| ≤ (10 * M.length : ℝ) / 2 ^ 64 := by
  have k := clOK_spec a0 a1 s0 s1 M 0 h
  have e : ∑ i ∈ range M.length, a ^ i * ((((-N) ^ (0 + i) : ℤ) : ℝ) / ((16 ^ (0 + i) * 2 ^ 8 * ((0 + i).factorial * (m + (0 + i)).factorial : ℕ) : ℤ) : ℝ) *
      ev1 s (P.getD (m + (0 + i)) [])) = 2 ^ 64 * jS P m s y M.length := by
    rw [jS, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (-y) ^ i = ((-N : ℤ) : ℝ) ^ i * a ^ i / 16 ^ i := by
      rw [← mul_pow, ← div_pow]; congr 1; push_cast; linear_combination (-1 / 16) * hy
    rw [this, zero_add, SD]; push_cast
    field_simp
    ring
  rw [e] at k
  rw [show ev2 a s M / 2 ^ 64 - jS P m s y M.length = (ev2 a s M - 2 ^ 64 * jS P m s y M.length) / 2 ^ 64 by field_simp, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  exact div_le_div_of_nonneg_right k (by positivity)

theorem hOKm_spec {L : List (List ℤ × ℕ)} (h : hOKm N L M = true) (hL : M.length = L.length) (hy : 16 * y = N * a) (a0 : 0 ≤ a) (a1 : a ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |ev2 a s M / 2 ^ 48 - suV s y 0 L| ≤ (10 * M.length : ℝ) / 2 ^ 48 := by
  have k := clOK_spec a0 a1 s0 s1 M 0 h
  have e : ∑ i ∈ range M.length, a ^ i * ((((-N) ^ (0 + i) : ℤ) : ℝ) / ((256 ^ (0 + i) : ℤ) : ℝ) * ev1 s (L.getD (0 + i) ([], 0)).1) = 2 ^ 48 * suV s y 0 L := by
    rw [suV_eq, mul_sum, hL]
    refine sum_congr rfl fun i _ => ?_
    have : (-y) ^ i = ((-N : ℤ) : ℝ) ^ i * a ^ i / 16 ^ i := by
      rw [← mul_pow, ← div_pow]; congr 1; push_cast; linear_combination (-1 / 16) * hy
    have h2 : (256 : ℝ) ^ i = 16 ^ i * 16 ^ i := by rw [← mul_pow]; norm_num
    rw [zero_add, this, coV]; push_cast
    rw [h2]
    field_simp
  rw [e] at k
  rw [show ev2 a s M / 2 ^ 48 - suV s y 0 L = (ev2 a s M - 2 ^ 48 * suV s y 0 L) / 2 ^ 48 by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  exact div_le_div_of_nonneg_right k (by positivity)
end

/-! ## The rows for every `s`, `0` included -/

section
variable {P Q : List (List ℤ)} {S : List ℤ} {σ : ℤ} {m : ℕ}

theorem jraw (HS : ∀ s : ℝ, 0 < s → s ≤ 1 → Side (σ * s / 2) s P Q S) {I : ℕ} (hI : m + I ≤ P.length) {x : ℝ} {Y : ℚ} (hx : 0 < x) (yY : x ^ 2 / 4 ≤ Y)
    (hY : 4 * Y ≤ (I + 1 : ℚ) * (m + I + 1)) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |jS P m s (x ^ 2 / 4) I - (x / 2) ^ (-(m + σ * s / 2)) * jV (m + σ * s / 2) x| ≤ jE m Y I := by
  rcases s0.eq_or_lt with rfl | h
  swap
  · exact jV_row (HS s h s1) hI hx yY hY
  have t0 := half_pos hx
  have ce : ∀ p : List ℤ, Continuous fun s : ℝ => ev1 s p := fun p => by
    induction p with
    | nil => simp only [ev1]; exact continuous_const
    | cons c p ih => simp only [ev1]; exact continuous_const.add (continuous_id.mul ih)
  have v : Continuous fun s : ℝ => (m : ℝ) + σ * s / 2 := by fun_prop
  have a : Tendsto (fun s : ℝ => jS P m s (x ^ 2 / 4) I) (𝓝[>] 0) (𝓝 (jS P m 0 (x ^ 2 / 4) I)) := by
    have : Continuous fun s : ℝ => jS P m s (x ^ 2 / 4) I := by
      simp only [jS]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (((ce _).div_const _).div_const _)
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have b : Tendsto (fun s : ℝ => (x / 2) ^ (-((m : ℝ) + σ * s / 2))) (𝓝[>] 0) (𝓝 ((x / 2) ^ (-((m : ℝ) + σ * 0 / 2)))) := by
    have : Continuous fun s : ℝ => (x / 2) ^ (-((m : ℝ) + σ * s / 2)) := Continuous.rpow continuous_const v.neg fun _ => .inl t0.ne'
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have c : Tendsto (fun s : ℝ => jV ((m : ℝ) + σ * s / 2) x) (𝓝[>] 0) (𝓝 (jV ((m : ℝ) + σ * 0 / 2) x)) := by
    have k := jV_lim m hx
    rw [show (m : ℝ) = m + σ * 0 / 2 by ring] at k
    exact (k.comp (v.tendsto 0)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (a.sub (b.mul c)).abs ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs using jV_row (HS s hs.1 hs.2) hI hx yY hY

theorem yraw (HS : ∀ s : ℝ, 0 < s → s ≤ 1 → Side (σ * s / 2) s P Q S) (hσ : σ ≠ 0) {L : List (List ℤ × ℕ)} (h : rowOK P Q S σ m 0 L = true) (hm : m ≤ L.length)
    {x : ℝ} {Y : ℚ} (hx : 0 < x) (yY : x ^ 2 / 4 ≤ Y) (hY : 4 * Y ≤ (L.length - m + 1 : ℚ) * (L.length + 1)) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |yF L m (σ * s / 2) s x| ≤ rowE m Y L := by
  have k : ∀ s : ℝ, 0 < s → s ≤ 1 → |yF L m (σ * s / 2) s x| ≤ rowE m Y L := fun s h0 h1 => yV_row (HS s h0 h1) (by ring) h hm hx yY hY
  rcases s0.eq_or_lt with rfl | h
  · rw [show (σ : ℝ) * 0 / 2 = 0 by ring]; exact yV_row0 hx hσ k
  · exact k s h s1

/-- The recurrence at integers as well. -/
theorem yV_rec' {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 < x) : yV (v + 2) x = 2 * (v + 1) / x * yV (v + 1) x - yV v x := by
  by_cases h : NI v
  · exact yV_rec h hx
  · have e : (round v : ℝ) = v := not_not.1 h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by have := hv; rw [← e] at this; exact_mod_cast this : 0 ≤ round v)
    have e : v = n := by rw [← e, hn]; push_cast; rfl
    rw [e, show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      yV_nat, yV_nat, yV_nat, ← sN_yR _ hx, ← sN_yR _ hx, ← sN_yR _ hx, sN]
    push_cast; ring

/-! ## The four functions -/

variable {x μ : ℝ}

/-- `t^{-v}·J_v` and `t^{-v}·x·J_v'`. -/
noncomputable def jh (m : ℕ) (μ x : ℝ) : ℝ := (x / 2) ^ (-(m + μ)) * jV (m + μ) x
noncomputable def jdh (m : ℕ) (μ x : ℝ) : ℝ := (x / 2) ^ (-(m + μ)) * jD (m + μ) x
noncomputable def yh (m : ℕ) (μ x : ℝ) : ℝ := (x / 2) ^ (m + μ) * yV (m + μ) x
noncomputable def ydh (m : ℕ) (μ x : ℝ) : ℝ := (x / 2) ^ (m + μ) * yD (m + μ) x

theorem jdh_eq (hx : 0 < x) : jdh m μ x = (m + μ) * jh m μ x - x ^ 2 / 2 * jh (m + 1) μ x := by
  have t0 := half_pos hx
  rw [jdh, jh, jh, jD, show ((m + 1 : ℕ) : ℝ) + μ = m + μ + 1 by push_cast; ring, neg_add (m + μ), Real.rpow_add t0 (-(m + μ)), Real.rpow_neg_one]
  field_simp

theorem yF_eq (hx : 0 < x) (L : List (List ℤ × ℕ)) (s : ℝ) : yF L m μ s x = yh m μ x - ((-1) ^ m * suV s (x ^ 2 / 4) 0 L + qh m μ (x / 2) * jh m μ x) := by
  have t0 := half_pos hx
  have k : (x / 2) ^ (m + μ) * (x / 2) ^ (-(m + μ)) = 1 := by rw [← Real.rpow_add t0, add_neg_cancel, Real.rpow_zero]
  rw [yF, yh, qh, jh]
  linear_combination ((x / 2) ^ (m + μ) * (cC μ * lam μ (x / 2)) * jV (m + μ) x) * k

theorem qh_succ (hx : 0 < x) : qh (m + 1) μ (x / 2) = x ^ 2 / 4 * qh m μ (x / 2) := by
  have t0 := half_pos hx
  rw [qh, qh, show ((m + 1 : ℕ) : ℝ) + μ = m + μ + 1 by push_cast; ring, Real.rpow_add_one t0.ne']; ring

theorem ydh_up (hx : 0 < x) : ydh m μ x = (m + μ) * yh m μ x - 2 * yh (m + 1) μ x := by
  have t0 := half_pos hx
  rw [ydh, yh, yh, yD, show ((m + 1 : ℕ) : ℝ) + μ = m + μ + 1 by push_cast; ring, Real.rpow_add_one t0.ne']
  field_simp

theorem ydh_dn (hx : 0 < x) (hv : 0 ≤ m + μ) : ydh (m + 1) μ x = -((m + 1 : ℕ) + μ) * yh (m + 1) μ x + x ^ 2 / 2 * yh m μ x := by
  have t0 := half_pos hx
  have r := yV_rec' hv hx
  rw [ydh, yh, yh, yD, show ((m + 1 : ℕ) : ℝ) + μ = m + μ + 1 by push_cast; ring, show (m : ℝ) + μ + 1 + 1 = m + μ + 2 by ring, r, Real.rpow_add_one t0.ne']
  field_simp; ring

theorem jdh_dn (hx : 0 < x) : jdh (m + 1) μ x = -((m + 1 : ℕ) + μ) * jh (m + 1) μ x + 2 * jh m μ x := by
  have t0 := half_pos hx
  have r := jV_rec (m + μ) hx
  have r : jV (m + μ + 2) x = 2 * (m + μ + 1) / x * jV (m + μ + 1) x - jV (m + μ) x := by linarith only [r]
  rw [jdh, jh, jh, jD, show ((m + 1 : ℕ) : ℝ) + μ = m + μ + 1 by push_cast; ring, show (m : ℝ) + μ + 1 + 1 = m + μ + 2 by ring, r, neg_add, Real.rpow_add t0, Real.rpow_neg_one]
  field_simp; ring

/-- `t^v·x·Y'` is the series' part and `qh` times `t^{-v}·x·J'`, by the order above. -/
theorem yd_up (hx : 0 < x) (h h' s : ℝ) (L L' : List (List ℤ × ℕ)) (e1 : h = suV s (x ^ 2 / 4) 0 L) (e2 : h' = suV s (x ^ 2 / 4) 0 L') :
    ydh m μ x - ((-1) ^ m * ((m + μ) * h + 2 * h') + qh m μ (x / 2) * jdh m μ x) = (m + μ) * yF L m μ s x - 2 * yF L' (m + 1) μ s x := by
  rw [ydh_up hx, yF_eq hx, yF_eq hx, jdh_eq hx, qh_succ hx, e1, e2, pow_succ]; ring

/-- The same by the order below. -/
theorem yd_dn (hx : 0 < x) (hv : 0 ≤ m + μ) (h h' s : ℝ) (L L' : List (List ℤ × ℕ)) (e1 : h = suV s (x ^ 2 / 4) 0 L) (e2 : h' = suV s (x ^ 2 / 4) 0 L') :
    ydh (m + 1) μ x - ((-1) ^ m * (((m + 1 : ℕ) + μ) * h + x ^ 2 / 2 * h') + qh (m + 1) μ (x / 2) * jdh (m + 1) μ x) =
      -((m + 1 : ℕ) + μ) * yF L (m + 1) μ s x + x ^ 2 / 2 * yF L' m μ s x := by
  rw [ydh_dn hx hv, yF_eq hx, yF_eq hx, jdh_dn hx, qh_succ hx, e1, e2, pow_succ]; ring
end

end Mathri.Special.BesselJV
