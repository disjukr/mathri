/-
How near a zero the binary32 `digamma` comes at a negative argument, by monotony between grid points next to the zeros.

* `psi_mono_neg`: `ψ` increases between two poles;
* `upOK`, `dnOK`: checks that `ψ(-m/2^t) ≥ 2^-28` and `≤ -2^-28`, from `ψ(-a) = ψ(1 + a) + π·cot(πa)`;
* `pole_low` (one interval between poles) and `frac_low` (one fraction, many intervals): what two checks give.
-/
module

public import Mathri.Special.Digamma.Encl
public import FloatLib.Numerics.Enclosure.Trigonometric.Pi.Runtime
import FloatLib.Numerics.Enclosure.Trigonometric.Pi.Proof
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Digamma.F32

open FloatLib.Numerics.Enclosure

/-! ## Monotony -/

private theorem psi_shift' {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) : ∀ N : ℕ,
    psi (x + N) = psi x + ∑ k ∈ Finset.range N, 1 / (x + k)
  | 0 => by simp
  | N + 1 => by
    have r : Reg (x + N) := fun n h => hx (-(n : ℤ) - N) (by push_cast; linarith only [h])
    rw [Finset.sum_range_succ, ← add_assoc, ← psi_shift' hx N, Nat.cast_add, Nat.cast_one, ← add_assoc, psi_step r]

/-- **`ψ` increases** between two poles. -/
theorem psi_mono_neg {n : ℕ} {x y : ℝ} (h1 : -(n : ℝ) - 1 < x) (h : x ≤ y) (h2 : y < -(n : ℝ)) : psi x ≤ psi y := by
  have ni : ∀ z : ℝ, x ≤ z → z ≤ y → ∀ k : ℤ, z ≠ k := by
    intro z a b k hk
    have c1 : ((-(n : ℤ) - 1 : ℤ) : ℝ) < k := by push_cast; linarith only [h1, a, hk]
    have c2 : (k : ℝ) < ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; linarith only [h2, b, hk]
    have c1' := Int.cast_lt.1 c1
    have c2' := Int.cast_lt.1 c2
    omega
  have ex := psi_shift' (ni x le_rfl h) (n + 1)
  have ey := psi_shift' (ni y h le_rfl) (n + 1)
  have m := psi_mono (x := x + ((n + 1 : ℕ) : ℝ)) (y := y + ((n + 1 : ℕ) : ℝ)) (by push_cast; linarith only [h1])
    (by linarith only [h])
  have s : ∑ k ∈ Finset.range (n + 1), 1 / (y + k) ≤ ∑ k ∈ Finset.range (n + 1), 1 / (x + k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact one_div_le_one_div_of_neg_of_le (by linarith only [h2, hk']) (by linarith only [h])
  linarith only [ex, ey, m, s]

/-! ## The checks -/

/-- `ψ(1 + m/2^t)` within `2^-38`, from `S` terms. -/
def near (t m S : ℕ) (z : ℤ) : Bool := psiNear 48 t (2 ^ t + m) S 40 60 (2 ^ 8) z (2 ^ 10)

/-- `ψ(-m/2^t) ≥ 2^-28`. -/
def upOK (t m S : ℕ) (z : ℤ) : Bool :=
  let l : ℚ := ((z - 2 ^ 10 : ℤ) : ℚ) / 2 ^ 48 - 1 / 2 ^ 28
  let s := (sinPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).lo
  let c := (cosPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).lo
  near t m S z && decide (0 ≤ l ∧ 0 < s ∧ c ≤ 0 ∧ 0 ≤ l * s + 3141592653589794 / 1000000000000000 * c)

/-- `ψ(-m/2^t) ≤ -2^-28`. -/
def dnOK (t m S : ℕ) (z : ℤ) : Bool :=
  let h : ℚ := ((z + 2 ^ 10 : ℤ) : ℚ) / 2 ^ 48 + 1 / 2 ^ 28
  let s := sinPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26
  let c := (cosPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).hi
  near t m S z && decide (0 ≤ h ∧ 0 < s.lo ∧ c ≤ 0 ∧ h * s.hi + 3141592653589793 / 1000000000000000 * c ≤ 0)

private theorem near_spec {t m S : ℕ} {z : ℤ} (h : near t m S z = true) :
    |psi (1 + (m : ℝ) / 2 ^ t) - z / 2 ^ 48| ≤ 2 ^ 10 / 2 ^ 48 := by
  have := psiNear_spec h
  rwa [show (((2 ^ t + m : ℕ) : ℝ)) / 2 ^ t = 1 + (m : ℝ) / 2 ^ t by push_cast; field_simp, Nat.cast_pow, Nat.cast_ofNat]
    at this

/-- `ψ(-a)·sin(πv) = ψ(1 + a)·sin(πv) + π·cos(πv)`, `v` the fraction of `a`. -/
private theorem refl_sin {t m : ℕ} (h : m % 2 ^ t ≠ 0) :
    psi (-((m : ℝ) / 2 ^ t)) * Real.sin (((m % 2 ^ t : ℕ) : ℝ) / 2 ^ t * Real.pi) =
      psi (1 + (m : ℝ) / 2 ^ t) * Real.sin (((m % 2 ^ t : ℕ) : ℝ) / 2 ^ t * Real.pi) +
        Real.pi * Real.cos (((m % 2 ^ t : ℕ) : ℝ) / 2 ^ t * Real.pi) := by
  have hT : (0 : ℝ) < 2 ^ t := by positivity
  have ed : (m : ℝ) / 2 ^ t = ((m / 2 ^ t : ℕ) : ℝ) + ((m % 2 ^ t : ℕ) : ℝ) / 2 ^ t := by
    have : (m : ℝ) = ((2 ^ t * (m / 2 ^ t) + m % 2 ^ t : ℕ) : ℝ) := by rw [Nat.div_add_mod]
    rw [div_eq_iff hT.ne', add_mul, div_mul_cancel₀ _ hT.ne']
    push_cast at this ⊢; linarith only [this]
  set v := ((m % 2 ^ t : ℕ) : ℝ) / 2 ^ t with hv
  have v0 : 0 < v := div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) hT
  have v1 : v < 1 := by rw [hv, div_lt_one hT]; exact_mod_cast Nat.mod_lt m (Nat.pow_pos (by norm_num) : 0 < 2 ^ t)
  have hs : 0 < Real.sin (v * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos v0 Real.pi_pos) (by nlinarith only [v1, Real.pi_pos])
  have hn : ∀ k : ℤ, (m : ℝ) / 2 ^ t ≠ k := by
    intro k hk
    rw [ed] at hk
    have c1 : (((m / 2 ^ t : ℕ) : ℤ) : ℝ) < k := by rw [Int.cast_natCast]; linarith only [hk, v0]
    have c2 : (k : ℝ) < ((((m / 2 ^ t : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith only [hk, v1]
    have c1' := Int.cast_lt.1 c1
    have c2' := Int.cast_lt.1 c2
    omega
  rw [psi_neg hn, show Real.pi * -((m : ℝ) / 2 ^ t) + Real.pi / 2 = Real.pi / 2 - v * Real.pi - ((m / 2 ^ t : ℕ) : ℝ) * Real.pi by
    rw [ed]; ring, Real.tan_sub_nat_mul_pi, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, add_mul, mul_assoc Real.pi, div_mul_cancel₀ _ hs.ne']

private theorem pi_bds : (3141592653589793 / 1000000000000000 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 3141592653589794 / 1000000000000000 := by
  have := Mathri.Real.pi_mem96
  constructor
  · refine le_trans ?_ this.1; norm_num
  · refine this.2.trans ?_; norm_num

private theorem mod_ne {t m : ℕ} (h : 0 < (sinPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).lo) : m % 2 ^ t ≠ 0 := by
  intro h0
  have := (contains_sinPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).1
  rw [h0] at this h
  simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul, Real.sin_zero] at this h
  exact absurd (Rat.cast_pos.2 h) (not_lt.2 this)

theorem upOK_spec {t m S : ℕ} {z : ℤ} (h : upOK t m S z = true) : 1 / 2 ^ 28 ≤ psi (-((m : ℝ) / 2 ^ t)) := by
  simp only [upOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h1, h2, h3, h4⟩ := h
  have e := refl_sin (mod_ne h2)
  have cs := (contains_sinPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).1
  have cc := (contains_cosPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).1
  have p := abs_le.1 (near_spec hn)
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_lt (K := ℝ)).2 h2
  have h3' := (Rat.cast_le (K := ℝ)).2 h3
  have h4' := (Rat.cast_le (K := ℝ)).2 h4
  push_cast at h1' h2' h3' h4' cs cc e
  generalize Real.sin _ = s at *
  generalize Real.cos _ = c at *
  generalize ((sinPi _ 26).lo : ℝ) = sl at *
  generalize ((cosPi _ 26).lo : ℝ) = cl at *
  generalize psi (1 + _) = A at *
  generalize psi (-_) = V at *
  have hs : 0 < s := lt_of_lt_of_le h2' cs
  have t1 := mul_le_mul_of_nonneg_left cs h1'
  have t2 := mul_le_mul_of_nonneg_right (show ((z : ℝ) - 2 ^ 10) / 2 ^ 48 - 1 / 2 ^ 28 ≤ A - 1 / 2 ^ 28 by linarith only [p.1]) hs.le
  have t3 := mul_le_mul_of_nonneg_left cc Real.pi_pos.le
  have t4 := mul_le_mul_of_nonpos_right pi_bds.2 h3'
  have : 1 / 2 ^ 28 * s ≤ V * s := by linarith only [e, t1, t2, t3, t4, h4']
  exact le_of_mul_le_mul_right this hs

theorem dnOK_spec {t m S : ℕ} {z : ℤ} (h : dnOK t m S z = true) : psi (-((m : ℝ) / 2 ^ t)) ≤ -(1 / 2 ^ 28) := by
  simp only [dnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h1, h2, h3, h4⟩ := h
  have e := refl_sin (mod_ne h2)
  have cs := (contains_sinPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26)
  have cc := (contains_cosPi (((m % 2 ^ t : ℕ) : ℚ) / 2 ^ t) 26).2
  have p := abs_le.1 (near_spec hn)
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_lt (K := ℝ)).2 h2
  have h3' := (Rat.cast_le (K := ℝ)).2 h3
  have h4' := (Rat.cast_le (K := ℝ)).2 h4
  obtain ⟨cs1, cs2⟩ := cs
  push_cast at h1' h2' h3' h4' cs1 cs2 cc e
  generalize Real.sin _ = s at *
  generalize Real.cos _ = c at *
  generalize ((sinPi _ 26).lo : ℝ) = sl at *
  generalize ((sinPi _ 26).hi : ℝ) = sh at *
  generalize ((cosPi _ 26).hi : ℝ) = cl at *
  generalize psi (1 + _) = A at *
  generalize psi (-_) = V at *
  have hs : 0 < s := lt_of_lt_of_le h2' cs1
  have t1 := mul_le_mul_of_nonneg_left cs2 h1'
  have t2 := mul_le_mul_of_nonneg_right (show A + 1 / 2 ^ 28 ≤ ((z : ℝ) + 2 ^ 10) / 2 ^ 48 + 1 / 2 ^ 28 by linarith only [p.2]) hs.le
  have t3 := mul_le_mul_of_nonneg_left cc Real.pi_pos.le
  have t4 := mul_le_mul_of_nonpos_right pi_bds.1 h3'
  have : V * s ≤ -(1 / 2 ^ 28) * s := by linarith only [e, t1, t2, t3, t4, h4']
  exact le_of_mul_le_mul_right this hs

/-! ## What the checks give -/

/-- **Between two poles**: `ψ(-m/2^t) ≥ 2^-28` and `ψ(-(m + 1)/2^t) ≤ -2^-28`, for `a` between `n` and `n + 1` outside
`(m/2^t, (m + 1)/2^t)`. -/
theorem pole_low {t m S n : ℕ} {z1 z2 : ℤ} (h1 : upOK t m S z1 = true) (h2 : dnOK t (m + 1) S z2 = true)
    (b1 : n * 2 ^ t < m) (b2 : m + 1 < (n + 1) * 2 ^ t) {a : ℝ} (a1 : (n : ℝ) < a) (a2 : a < n + 1)
    (ha : a ≤ (m : ℝ) / 2 ^ t ∨ ((m + 1 : ℕ) : ℝ) / 2 ^ t ≤ a) : 1 / 2 ^ 28 ≤ |psi (-a)| := by
  have hT : (0 : ℝ) < 2 ^ t := by positivity
  have b2' : ((m + 1 : ℕ) : ℝ) / 2 ^ t < n + 1 := by rw [div_lt_iff₀ hT]; exact_mod_cast b2
  have b1' : (n : ℝ) < (m : ℝ) / 2 ^ t := by rw [lt_div_iff₀ hT]; exact_mod_cast b1
  have mm : (m : ℝ) / 2 ^ t ≤ ((m + 1 : ℕ) : ℝ) / 2 ^ t := div_le_div_of_nonneg_right (by push_cast; linarith only) hT.le
  rcases ha with ha | ha
  · have := psi_mono_neg (n := n) (x := -((m : ℝ) / 2 ^ t)) (y := -a) (by linarith only [b2', mm]) (by linarith only [ha])
      (by linarith only [a1])
    exact (upOK_spec h1).trans (this.trans (le_abs_self _))
  · have := psi_mono_neg (n := n) (x := -a) (y := -(((m + 1 : ℕ) : ℝ) / 2 ^ t)) (by linarith only [a2]) (by linarith only [ha])
      (by linarith only [b1', mm])
    have h := dnOK_spec h2
    have := neg_abs_le (psi (-a))
    linarith only [this, h, ‹psi (-a) ≤ _›]

/-- One fraction `v`, two integers. -/
theorem psi_frac_mono {n k : ℕ} (h : n ≤ k) {v : ℝ} (v0 : 0 < v) (v1 : v < 1) : psi (-(n + v)) ≤ psi (-(k + v)) := by
  have ni : ∀ n : ℕ, ∀ i : ℤ, (n : ℝ) + v ≠ i := by
    intro n i hi
    have c1 : ((n : ℤ) : ℝ) < i := by rw [Int.cast_natCast]; linarith only [hi, v0]
    have c2 : (i : ℝ) < (((n : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith only [hi, v1]
    have c1' := Int.cast_lt.1 c1
    have c2' := Int.cast_lt.1 c2
    omega
  have e : ∀ n : ℕ, Real.tan (Real.pi * -(n + v) + Real.pi / 2) = Real.tan (Real.pi / 2 - v * Real.pi) := fun n => by
    rw [show Real.pi * -(n + v) + Real.pi / 2 = Real.pi / 2 - v * Real.pi - n * Real.pi by ring, Real.tan_sub_nat_mul_pi]
  rw [psi_neg (ni n), psi_neg (ni k), e, e]
  have h' : (n : ℝ) ≤ k := by exact_mod_cast h
  have := psi_mono (x := 1 + (n + v)) (y := 1 + (k + v)) (by positivity) (by linarith only [h'])
  linarith only [this]

/-- The grid of the binary32 numbers in `(n, n + 1)`; for `n = 0`, from `1/2` up. -/
def grid (n : ℕ) : ℕ := if n = 0 then 24 else 23 - Nat.log2 n

/-- The check for `n`. -/
def poleOK (n : ℕ) (c : ℕ × ℤ × ℤ) : Bool :=
  decide (n * 2 ^ grid n < c.1 ∧ c.1 + 1 < (n + 1) * 2 ^ grid n ∧ (n = 0 → 2 ^ 23 ≤ c.1)) &&
    upOK (grid n) c.1 (if n < 16 then 16 else 0) c.2.1 && dnOK (grid n) (c.1 + 1) (if n < 16 then 16 else 0) c.2.2

/-- The check for the binade `[2^e, 2^(e+1))` and the fraction `j/2^t`, `t = 23 - e`: `ψ(-(n + j/2^t))` changes its sign
after `n = c.1`. -/
def fracOK (e j : ℕ) (c : ℕ × ℤ × ℤ) : Bool :=
  (decide (c.1 < 2 ^ e) || dnOK (23 - e) (c.1 * 2 ^ (23 - e) + j) 0 c.2.1) &&
    (decide (2 ^ (e + 1) ≤ c.1 + 1) || upOK (23 - e) ((c.1 + 1) * 2 ^ (23 - e) + j) 0 c.2.2)

/-- The checks of the binade: the fractions up to `j1` and from `j2` on, by one value each, and those between. -/
def binadeOK (e j1 j2 : ℕ) (z1 z2 : ℤ) (L : List (ℕ × ℤ × ℤ)) : Bool :=
  decide (j1 < 2 ^ (23 - e) ∧ 0 < j2 ∧ j2 = j1 + 1 + L.length) &&
    (j1 == 0 || upOK (23 - e) (2 ^ e * 2 ^ (23 - e) + j1) 0 z1) &&
    (decide (2 ^ (23 - e) ≤ j2) || dnOK (23 - e) ((2 ^ (e + 1) - 1) * 2 ^ (23 - e) + j2) 0 z2) &&
    (List.range L.length).all fun i => fracOK e (j1 + 1 + i) (L.getD i (0, 0, 0))

private theorem split (t n j : ℕ) : ((n * 2 ^ t + j : ℕ) : ℝ) / 2 ^ t = n + (j : ℝ) / 2 ^ t := by
  push_cast; field_simp

/-- **A binade**: `|ψ(-(n + j/2^t))| ≥ 2^-28`. -/
theorem binade_low {e j1 j2 : ℕ} {z1 z2 : ℤ} {L : List (ℕ × ℤ × ℤ)} (h : binadeOK e j1 j2 z1 z2 L = true) {n j : ℕ}
    (n1 : 2 ^ e ≤ n) (n2 : n < 2 ^ (e + 1)) (hj0 : 0 < j) (hj1 : j < 2 ^ (23 - e)) :
    1 / 2 ^ 28 ≤ |psi (-(n + (j : ℝ) / 2 ^ (23 - e)))| := by
  simp only [binadeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨a1, a2, a3⟩, h1⟩, h2⟩, h3⟩ := h
  have hT : (0 : ℝ) < 2 ^ (23 - e) := by positivity
  have vv : ∀ {i : ℕ}, 0 < i → i < 2 ^ (23 - e) → 0 < (i : ℝ) / 2 ^ (23 - e) ∧ (i : ℝ) / 2 ^ (23 - e) < 1 := fun p q =>
    ⟨div_pos (by exact_mod_cast p) hT, by rw [div_lt_one hT]; exact_mod_cast q⟩
  have v := vv hj0 hj1
  have up : ∀ y : ℝ, 1 / 2 ^ 28 ≤ y → y ≤ psi (-(n + (j : ℝ) / 2 ^ (23 - e))) → 1 / 2 ^ 28 ≤ |psi (-(n + (j : ℝ) / 2 ^ (23 - e)))| :=
    fun y p q => p.trans (q.trans (le_abs_self _))
  have dn : ∀ y : ℝ, y ≤ -(1 / 2 ^ 28) → psi (-(n + (j : ℝ) / 2 ^ (23 - e))) ≤ y → 1 / 2 ^ 28 ≤ |psi (-(n + (j : ℝ) / 2 ^ (23 - e)))| := by
    intro y p q
    have := neg_abs_le (psi (-(n + (j : ℝ) / 2 ^ (23 - e)))); linarith only [this, p, q]
  rcases Nat.lt_or_ge j1 j with hj | hj
  · rcases Nat.lt_or_ge j j2 with hj' | hj'
    · -- between
      have k := h3 (j - (j1 + 1)) (by omega)
      rw [show j1 + 1 + (j - (j1 + 1)) = j by omega] at k
      simp only [fracOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at k
      generalize L.getD (j - (j1 + 1)) (0, 0, 0) = c at k
      rcases Nat.lt_or_ge c.1 n with hc | hc
      · rcases k.2 with k | k
        · omega
        · have u := upOK_spec k
          rw [split] at u
          exact up _ u (psi_frac_mono hc v.1 v.2)
      · rcases k.1 with k | k
        · omega
        · have u := dnOK_spec k
          rw [split] at u
          exact dn _ u (psi_frac_mono hc v.1 v.2)
    · rcases h2 with h2 | h2
      · omega
      · have u := dnOK_spec h2
        rw [split] at u
        have w := vv a2 (lt_of_le_of_lt hj' hj1)
        have m1 := psi_frac_mono (show n ≤ 2 ^ (e + 1) - 1 by omega) v.1 v.2
        have m2 := psi_mono_neg (n := 2 ^ (e + 1) - 1) (x := -(((2 ^ (e + 1) - 1 : ℕ) : ℝ) + (j : ℝ) / 2 ^ (23 - e)))
          (y := -(((2 ^ (e + 1) - 1 : ℕ) : ℝ) + (j2 : ℝ) / 2 ^ (23 - e))) (by linarith only [v.2])
          (by have := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 hj') hT.le; linarith only [this]) (by linarith only [w.1])
        exact dn _ u (m1.trans m2)
  · rcases h1 with h1 | h1
    · omega
    · have u := upOK_spec h1
      rw [split] at u
      have w := vv (lt_of_lt_of_le hj0 hj) a1
      have m1 := psi_frac_mono n1 v.1 v.2
      have m2 := psi_mono_neg (n := 2 ^ e) (x := -(((2 ^ e : ℕ) : ℝ) + (j1 : ℝ) / 2 ^ (23 - e)))
        (y := -(((2 ^ e : ℕ) : ℝ) + (j : ℝ) / 2 ^ (23 - e))) (by linarith only [w.2])
        (by have := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 hj) hT.le; linarith only [this]) (by linarith only [v.1])
      exact up _ u (m2.trans m1)

end Mathri.Special.Digamma.F32
