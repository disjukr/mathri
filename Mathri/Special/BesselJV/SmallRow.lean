/-
A row of coefficients of `H/sin(πμ)` (`Mathri.Special.BesselJV.hN`), checked one by one in the kernel (`rowOK`), and the error of their sum (`row_err`).
Coefficient `j` is a polynomial in `s = 2|μ|` over `2^48·16^j`.
-/
module

public import Mathri.Special.BesselJV.SmallChk
public import Mathri.Special.BesselJV.BaseData
import Mathri.Special.BesselJV.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Mathri.Special.BesselN Mathri.Special.BesselV
open Mathri.Poly (force force_eq forceN forceN_eq forceZ forceZ_eq)

/-- What the checks use of the tables, for one sign of `μ`. -/
structure Side (μ s : ℝ) (P Q : List (List ℤ)) (S : List ℤ) : Prop where
  mu : |μ| = s / 2
  s0 : 0 < s
  s1 : s ≤ 1
  hP : ∀ i p, P[i]? = some p → |ev1 s p / 2 ^ SD - gh i μ| ≤ 1 / 2 ^ 48 * (2 * i + 1) * s ∧ |ev1 s p / 2 ^ SD| ≤ 8
  hQ : ∀ i p, Q[i]? = some p → |ev1 s p / 2 ^ SD - gh i (-μ)| ≤ 1 / 2 ^ 48 * (2 * i + 1) * s ∧ |ev1 s p / 2 ^ SD| ≤ 8
  p0 : |1 - gh 0 μ| ≤ s
  q0 : |1 - gh 0 (-μ)| ≤ s
  hS : |ev1 s S / 2 ^ SD - Real.sin (Real.pi * μ)| ≤ 1 / 2 ^ 53 * s

/-- `-sinP`. -/
def sinN : List ℤ := ax (-1) sinP []

theorem side_pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Side (s / 2) s gamP gamM sinP :=
  ⟨abs_of_pos (half_pos h0), h0, h1, fun _ _ h => gamP_near h0 h1 h, fun _ _ h => gamM_near h0 h1 h, gh0_pos h0 h1, gh0_neg h0 h1, sinP_near h0.le h1⟩

theorem side_neg {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : Side (-(s / 2)) s gamM gamP sinN :=
  ⟨by rw [abs_neg, abs_of_pos (half_pos h0)], h0, h1, fun _ _ h => gamM_near h0 h1 h, fun _ _ h => by rw [neg_neg]; exact gamP_near h0 h1 h, gh0_neg h0 h1,
    by rw [neg_neg]; exact gh0_pos h0 h1, by
    have := sinP_near h0.le h1
    rw [sinN, ax_ev, ev1, mul_neg, Real.sin_neg, ← abs_neg]
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    push_cast; ring⟩

/-- `2^r·fall μ r` for `2μ = σ·s`. -/
def fallI (σ : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | r + 1 => ax (-(2 * r : ℕ)) (fallI σ r) (0 :: ax (-σ) (fallI σ r) [])

theorem fallI_ev {σ : ℤ} {μ s : ℝ} (h : 2 * μ = σ * s) : ∀ r : ℕ, ev1 s (fallI σ r) = 2 ^ r * fall μ r
  | 0 => by simp [fallI, ev1, fall]
  | r + 1 => by
    rw [fallI, ax_ev, ev1, ax_ev, fallI_ev h r, fall, ev1]; push_cast
    linear_combination (2 ^ r * fall μ r) * h

/-- `mul1` for the kernel: every partial sum is evaluated. -/
def mulF : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => force (mulF p q) fun r => ax c q (0 :: r)

theorem mulF_ev (b : ℝ) : ∀ p q : List ℤ, ev1 b (mulF p q) = ev1 b p * ev1 b q
  | [], q => by simp [mulF, ev1]
  | c :: p, q => by rw [mulF, force_eq, ax_ev, ev1, mulF_ev b p q, ev1]; push_cast; ring

/-- The residual of coefficient `j`, over `2^144·16^j`, and `2^(m-j)` below `m`. -/
def coR (P Q : List (List ℤ)) (S : List ℤ) (σ : ℤ) (m j : ℕ) (h : List ℤ) : Option (List ℤ) :=
  if m ≤ j then
    match P[j]?, Q[j - m]? with
    | some p, some q => some (forceZ (((j - m).factorial * j.factorial * 2 ^ 24 : ℕ) : ℤ) fun a => forceZ (-(16 ^ j : ℕ)) fun b =>
        forceZ ((16 ^ j * 2 ^ 72 : ℕ) : ℤ) fun c => force (mulF h S) fun u => force (mulF p cosP) fun v => ax a u (ax b v (ax c q [])))
    | _, _ => none
  else match Q[0]? with
    | some q => some (forceZ ((j.factorial * 2 ^ 24 * 2 ^ (m - j) : ℕ) : ℤ) fun a => forceZ ((16 ^ j * 2 ^ 72 : ℕ) : ℤ) fun b =>
        force (fallI σ (m - j)) fun f => force (mulF h S) fun u => ax a u (ax b (mulF f q) []))
    | none => none

def rowOK (P Q : List (List ℤ)) (S : List ℤ) (σ : ℤ) (m : ℕ) : ℕ → List (List ℤ × ℕ) → Bool
  | _, [] => true
  | j, (h, e) :: L => (match coR P Q S σ m j h with
    | some r => forceN (2 ^ e) fun e => bz e r
    | none => false) && forceN (j + 1) fun j => rowOK P Q S σ m j L

/-- One coefficient a theorem: the kernel frees its memory between them. -/
theorem rowOK_cons {P Q : List (List ℤ)} {S : List ℤ} {σ : ℤ} {m j : ℕ} {h : List ℤ × ℕ} {L : List (List ℤ × ℕ)} (a : rowOK P Q S σ m j [h] = true)
    (b : rowOK P Q S σ m (j + 1) L = true) : rowOK P Q S σ m j (h :: L) = true := by
  rw [rowOK, Bool.and_eq_true] at a ⊢
  exact ⟨a.1, by rw [forceN_eq]; exact b⟩

def asum : List ℤ → ℕ
  | [] => 0
  | c :: p => c.natAbs + asum p

theorem asum_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ p : List ℤ, |ev1 s p| ≤ asum p
  | [] => by simp [ev1, asum]
  | c :: p => by
    rw [ev1, asum]; push_cast
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (by rw [Nat.cast_natAbs, Int.cast_abs])) ?_)
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (asum_le h0 h1 p)

/-- The error of coefficient `j`. -/
def coE (m j : ℕ) (h : List ℤ × ℕ) : ℚ :=
  (if m ≤ j then (2 ^ h.2 / (2 ^ 144 * 16 ^ j) + 8 * (1 / 2 ^ 50) + 1 / 2 ^ 48 * (2 * j + 1) + 1 / 2 ^ 48 * (2 * (j - m : ℕ) + 1)) / (((j - m).factorial : ℚ) * j.factorial)
    else (2 ^ h.2 / (2 ^ 144 * 16 ^ j * 2 ^ (m - j)) + ((m - j).factorial : ℚ) * (1 / 2 ^ 48)) / (j.factorial : ℚ)) + (asum h.1 : ℚ) / (2 ^ 48 * 16 ^ j) * (1 / 2 ^ 53)

/-- The coefficient. -/
noncomputable def coV (s : ℝ) (j : ℕ) (h : List ℤ) : ℝ := ev1 s h / (2 ^ 48 * 16 ^ j)

theorem fall_le {μ : ℝ} (h : |μ| ≤ 1 / 2) : ∀ r : ℕ, |fall μ r| ≤ r.factorial
  | 0 => by simp [fall]
  | r + 1 => by
    rw [fall, abs_mul, Nat.factorial_succ, mul_comm]; push_cast
    have := abs_le.1 h
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact mul_le_mul (abs_le.2 ⟨by linarith only [this.2], by linarith only [this.1, r0]⟩) (fall_le h r) (abs_nonneg _) (by positivity)

theorem D_err_lt {j k : ℕ} {μ s Q S h B eQ eS r : ℝ} (hk : 0 < k) (hμ : |μ| ≤ 1 / 2) (hs : 0 < s) (sn : s ≤ |Real.sin (Real.pi * μ)|)
    (hQ : |Q - gh 0 (-μ)| ≤ eQ * s) (hS : |S - Real.sin (Real.pi * μ)| ≤ eS * s) (hB : |h| ≤ B) (hr : |(j.factorial : ℝ) * (h * S) + fall μ k * Q| ≤ r * s) :
    |h - dJ (j + k) μ j / Real.sin (Real.pi * μ)| ≤ (r + (k.factorial : ℝ) * eQ) / (j.factorial : ℝ) + B * eS := by
  set F := (j.factorial : ℝ) with hF
  have F0 : 0 < F := by positivity
  have s0 : Real.sin (Real.pi * μ) ≠ 0 := fun e => by rw [e, abs_zero] at sn; exact absurd hs (not_lt.2 sn)
  have e := dJ_lt j k hk μ
  rw [← hF] at e
  have B0 : 0 ≤ B := (abs_nonneg _).trans hB
  have k1 : F * (h * Real.sin (Real.pi * μ) - dJ (j + k) μ j) = (F * (h * S) + fall μ k * Q) - fall μ k * (Q - gh 0 (-μ)) - F * (h * (S - Real.sin (Real.pi * μ))) := by
    linear_combination -e
  have t2 : |fall μ k * (Q - gh 0 (-μ))| ≤ k.factorial * (eQ * s) := by
    rw [abs_mul]; exact mul_le_mul (fall_le hμ k) hQ (abs_nonneg _) (by positivity)
  have t3 : |F * (h * (S - Real.sin (Real.pi * μ)))| ≤ F * (B * (eS * s)) := by
    rw [abs_mul, abs_of_pos F0, abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul hB hS (abs_nonneg _) B0) F0.le
  have b : F * |h * Real.sin (Real.pi * μ) - dJ (j + k) μ j| ≤ (r + k.factorial * eQ + F * (B * eS)) * s := by
    rw [← abs_of_pos F0, ← abs_mul, abs_of_pos F0, k1]
    have := abs_le.1 hr; have := abs_le.1 t2; have := abs_le.1 t3
    rw [abs_le]; constructor <;> linarith
  have d : |h - dJ (j + k) μ j / Real.sin (Real.pi * μ)| = |h * Real.sin (Real.pi * μ) - dJ (j + k) μ j| / |Real.sin (Real.pi * μ)| := by
    rw [← abs_div, sub_div, mul_div_cancel_right₀ _ s0]
  rw [d, div_le_iff₀ (hs.trans_le sn), show (r + k.factorial * eQ) / F + B * eS = (r + k.factorial * eQ + F * (B * eS)) / F by field_simp]
  have c0 : 0 ≤ r + k.factorial * eQ + F * (B * eS) := nonneg_of_mul_nonneg_left ((mul_nonneg F0.le (abs_nonneg _)).trans b) hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sn (div_nonneg c0 F0.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ F0]; linarith only [b]

variable {μ s : ℝ} {P Q : List (List ℤ)} {S : List ℤ} {σ : ℤ} {m : ℕ}

theorem Side.sn (H : Side μ s P Q S) : s ≤ |Real.sin (Real.pi * μ)| := by
  have := sin_ge H.s0.le H.s1
  rcases abs_eq (by linarith only [H.s0]) |>.1 H.mu with h | h
  · rw [h]; exact this.trans (le_abs_self _)
  · rw [h, mul_neg, Real.sin_neg, abs_neg]; exact this.trans (le_abs_self _)

private theorem scale {x r : ℝ} {D : ℝ} (hD : 0 < D) {e : ℕ} (h : |x| ≤ ((2 ^ e : ℕ) : ℝ) * s) (k : r = x / D) : |r| ≤ 2 ^ e / D * s := by
  rw [k, abs_div, abs_of_pos hD, div_mul_eq_mul_div]
  push_cast at h
  exact div_le_div_of_nonneg_right h hD.le

theorem co_err (H : Side μ s P Q S) (hσ : 2 * μ = σ * s) {j : ℕ} {h : List ℤ × ℕ} {r : List ℤ} (e : coR P Q S σ m j h.1 = some r)
    (hr : bz (2 ^ h.2) r = true) : |coV s j h.1 - dJ m μ j / Real.sin (Real.pi * μ)| ≤ coE m j h := by
  have b := bz_spec hr H.s0.le H.s1
  have hB : |coV s j h.1| ≤ asum h.1 / (2 ^ 48 * 16 ^ j) := by
    rw [coV, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48 * 16 ^ j)]
    exact div_le_div_of_nonneg_right (asum_le H.s0.le H.s1 _) (by positivity)
  have m2 : |μ| ≤ 1 / 2 := by linarith only [H.mu, H.s1]
  rw [coR] at e
  simp only [force_eq, forceZ_eq] at e
  rw [coE]
  split_ifs at e ⊢ with hm
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left] at e ⊢
    split at e
    · rename_i p q hp hq
      obtain rfl := Option.some.inj e
      rw [ax_ev, ax_ev, ax_ev, mulF_ev, mulF_ev, ev1] at b
      have k := scale (r := (i.factorial : ℝ) * (m + i).factorial * (coV s (m + i) h.1 * (ev1 s S / 2 ^ SD)) - (ev1 s cosP / 2 ^ SD * (ev1 s p / 2 ^ SD) - ev1 s q / 2 ^ SD))
        (by positivity : (0 : ℝ) < 2 ^ 144 * 16 ^ (m + i)) b (by rw [coV, SD]; push_cast; field_simp; ring)
      have := D_err H.s0 H.sn (H.hP _ _ hp).1 (H.hQ _ _ hq).1 (by
        rcases abs_eq (by linarith only [H.s0]) |>.1 H.mu with h | h
        · rw [h]; exact cosP_near H.s0.le H.s1
        · rw [h, mul_neg, Real.cos_neg]; exact cosP_near H.s0.le H.s1) H.hS hB (H.hP _ _ hp).2 k
      push_cast at this ⊢; exact this
    · exact absurd e (by simp)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hm)
    rw [show j + k + 1 - j = k + 1 by omega] at e ⊢
    split at e
    · rename_i q hq
      obtain rfl := Option.some.inj e
      rw [ax_ev, ax_ev, mulF_ev, mulF_ev, ev1, fallI_ev hσ] at b
      have t := scale (r := (j.factorial : ℝ) * (coV s j h.1 * (ev1 s S / 2 ^ SD)) + fall μ (k + 1) * (ev1 s q / 2 ^ SD))
        (by positivity : (0 : ℝ) < 2 ^ 144 * 16 ^ j * 2 ^ (k + 1)) b (by rw [coV, SD]; push_cast; field_simp; ring)
      have q0 := (H.hQ _ _ hq).1
      rw [Nat.cast_zero, mul_zero, zero_add, mul_one] at q0
      have := D_err_lt (j := j) (Nat.succ_pos k) m2 H.s0 H.sn q0 H.hS hB t
      push_cast at this ⊢; exact this
    · exact absurd e (by simp)

theorem rowOK_spec (H : Side μ s P Q S) (hσ : 2 * μ = σ * s) : ∀ (L : List (List ℤ × ℕ)) (j : ℕ), rowOK P Q S σ m j L = true →
    ∀ i h, L[i]? = some h → |coV s (j + i) h.1 - dJ m μ (j + i) / Real.sin (Real.pi * μ)| ≤ coE m (j + i) h
  | [], _, _, i, h, e => by simp at e
  | q :: L, j, k, i, h, e => by
    rw [rowOK, Bool.and_eq_true] at k
    simp only [forceN_eq] at k
    cases i with
    | zero =>
      obtain rfl : q = h := by simpa using e
      cases c : coR P Q S σ m j q.1 with
      | none => rw [c] at k; exact absurd k.1 (by simp)
      | some r => rw [c] at k; exact co_err H hσ c k.1
    | succ i =>
      rw [show j + (i + 1) = j + 1 + i by ring]
      exact rowOK_spec H hσ L (j + 1) k.2 i h (by simpa using e)

/-- `Σ v_j(x)·y^j` from `j` on. -/
def suE (m : ℕ) (y : ℚ) : ℕ → List (List ℤ × ℕ) → ℚ
  | _, [] => 0
  | j, h :: L => coE m j h * y ^ j + suE m y (j + 1) L

noncomputable def suV (s y : ℝ) : ℕ → List (List ℤ × ℕ) → ℝ
  | _, [] => 0
  | j, h :: L => (-y) ^ j * coV s j h.1 + suV s y (j + 1) L

/-- The error of the whole row for `y ≤ Y`. -/
def rowE (m : ℕ) (Y : ℚ) (L : List (List ℤ × ℕ)) : ℚ :=
  suE m Y 0 L + 16 * (L.length + 1) / (((L.length - m).factorial : ℚ) * L.length.factorial) * Y ^ L.length

theorem suV_eq (s y : ℝ) : ∀ (L : List (List ℤ × ℕ)) (j : ℕ), suV s y j L = ∑ i ∈ range L.length, (-y) ^ (j + i) * coV s (j + i) (L.getD i ([], 0)).1
  | [], j => by simp [suV]
  | h :: L, j => by
    rw [suV, suV_eq s y L (j + 1), List.length_cons, sum_range_succ', add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring, List.getD_cons_succ]

private theorem suE_eq (m : ℕ) (y : ℚ) : ∀ (L : List (List ℤ × ℕ)) (j : ℕ), suE m y j L = ∑ i ∈ range L.length, coE m (j + i) (L.getD i ([], 0)) * y ^ (j + i)
  | [], j => by simp [suE]
  | h :: L, j => by
    rw [suE, suE_eq m y L (j + 1), List.length_cons, sum_range_succ', add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring, List.getD_cons_succ]

private theorem coE_nn (m j : ℕ) (h : List ℤ × ℕ) : 0 ≤ coE m j h := by unfold coE; split_ifs <;> positivity

/-- **A row of `H`.** -/
theorem row_err (H : Side μ s P Q S) (hσ : 2 * μ = σ * s) {L : List (List ℤ × ℕ)} (h : rowOK P Q S σ m 0 L = true) (hm : m ≤ L.length) {y : ℝ} {Y : ℚ}
    (y0 : 0 ≤ y) (yY : y ≤ Y) (hY : 4 * Y ≤ (L.length - m + 1 : ℚ) * (L.length + 1)) :
    |(-1) ^ m * suV s y 0 L - hN m μ y / Real.sin (Real.pi * μ)| ≤ rowE m Y L := by
  obtain ⟨I, hI⟩ := Nat.exists_eq_add_of_le hm
  have k := rowOK_spec H hσ L 0 h
  have hY' : 4 * (Y : ℝ) ≤ (L.length - m + 1 : ℝ) * (L.length + 1) := by exact_mod_cast hY
  rw [hI] at hY'; push_cast at hY'
  have e := hN_err (m := m) (I := I) (y := y) (h := fun i => coV s (0 + i) (L.getD i ([], 0)).1) (ε := fun i => (coE m (0 + i) (L.getD i ([], 0)) : ℝ))
    H.mu H.s0 H.s1 H.p0 H.q0 y0 (by linarith only [hY', yY]) (fun j hj => by
      have l : j < L.length := by omega
      have := k j L[j] (List.getElem?_eq_getElem l)
      simp only [List.getD_eq_getElem _ _ l]
      rw [zero_add] at this ⊢; exact this)
  rw [suV_eq, rowE, suE_eq, hI, Nat.add_sub_cancel_left]
  simp only [zero_add] at e ⊢
  refine e.trans ?_
  push_cast
  have t := pow_le_pow_left₀ y0 yY (m + I)
  refine add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 yY j) (by exact_mod_cast coE_nn _ _ _)) ?_
  exact mul_le_mul_of_nonneg_left t (by positivity)

end Mathri.Special.BesselJV
