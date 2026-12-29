/-
The value of `dilog` at a rational by computation (`dlOK`, `dlOK_spec`): a functional equation takes `x` to an argument
`|u| ≤ 1/2` (`rep`), where `Σ uᵏ/k²` is summed in fixed point by Horner's scheme (`hsum`).
-/
module

public import Mathri.Special.Dilog.Real
public import Mathri.Real.PiBounds
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

@[expose] public section

namespace Mathri.Special.Dilog

open FloatLib.Numerics Mathri.Real Finset

/-! ## The series -/

/-- `2^F·Σ_{j < m} u^(j+1)/(k+j)²`, `u = n/d`, rounded down at each step. -/
def hsum (F : ℕ) (n : ℤ) (d : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | m + 1, k => Int.ediv (Int.mul (Int.add (Int.ofNat (Nat.div (Nat.pow 2 F) (Nat.mul k k))) (hsum F n d m (Nat.succ k))) n) (Int.ofNat d)

private noncomputable def hs (u : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, k => (1 / (k : ℝ) ^ 2 + hs u m (k + 1)) * u

private theorem hs_sum (u : ℝ) : ∀ m k : ℕ, hs u m k = ∑ j ∈ range m, u ^ (j + 1) / ((k : ℝ) + j) ^ 2
  | 0, _ => by simp [hs]
  | m + 1, k => by
    rw [hs, hs_sum u m (k + 1), sum_range_succ', add_mul, sum_mul, add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      push_cast; rw [show (k : ℝ) + 1 + j = k + (j + 1) by ring]; ring
    · rw [Nat.cast_zero, add_zero, zero_add, pow_one]; ring

private theorem hsum_near {F : ℕ} {n : ℤ} {d : ℕ} (hd : 0 < d) (hu : |(n : ℝ) / d| ≤ 1 / 2) : ∀ m k : ℕ, 0 < k →
    |(hsum F n d m k : ℝ) - 2 ^ F * hs ((n : ℝ) / d) m k| ≤ 4
  | 0, _, _ => by simp [hsum, hs]
  | m + 1, k, hk => by
    have ih := hsum_near (F := F) hd hu m (k + 1) (Nat.succ_pos _)
    have e : hsum F n d (m + 1) k = (((2 ^ F / (k * k) : ℕ) : ℤ) + hsum F n d m (k + 1)) * n / (d : ℤ) := rfl
    set q : ℕ := 2 ^ F / (k * k) with hq
    set S := hsum F n d m (k + 1)
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hk' : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have q1 : (q : ℝ) ≤ 2 ^ F / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ hk', sq]; exact_mod_cast Nat.div_mul_le_self (2 ^ F) (k * k)
    have q2 : (2 : ℝ) ^ F / (k : ℝ) ^ 2 ≤ q + 1 := by
      rw [div_le_iff₀ hk', sq, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := 2 ^ F) (Nat.mul_pos hk hk)).le
    have f1 : ((((q : ℤ) + S) * n / (d : ℤ) : ℤ) : ℝ) ≤ ((q : ℝ) + S) * (n / d) := by
      have := Int.ediv_mul_le (((q : ℤ) + S) * n) (b := (d : ℤ)) (by omega)
      have h2 : ((((q : ℤ) + S) * n / (d : ℤ) : ℤ) : ℝ) * d ≤ ((q : ℝ) + S) * n := by exact_mod_cast this
      rw [← mul_div_assoc, le_div_iff₀ hd']; exact h2
    have f2 : ((q : ℝ) + S) * (n / d) ≤ ((((q : ℤ) + S) * n / (d : ℤ) : ℤ) : ℝ) + 1 := by
      have := (Int.lt_ediv_add_one_mul_self (((q : ℤ) + S) * n) (b := (d : ℤ)) (by omega)).le
      have h2 : ((q : ℝ) + S) * n ≤ ((((q : ℤ) + S) * n / (d : ℤ) : ℤ) : ℝ) * d + d := by
        have h3 : ((q : ℤ) + S) * n ≤ (((q : ℤ) + S) * n / (d : ℤ)) * d + d := by linarith only [this]
        exact_mod_cast h3
      rw [← mul_div_assoc, div_le_iff₀ hd']; linarith only [h2]
    rw [e, hs]
    set u := (n : ℝ) / d
    set H := hs u m (k + 1)
    have t : |((q : ℝ) + S) * u - 2 ^ F * ((1 / (k : ℝ) ^ 2 + H) * u)| ≤ 5 * (1 / 2) := by
      rw [show ((q : ℝ) + S) * u - 2 ^ F * ((1 / (k : ℝ) ^ 2 + H) * u) = (-(2 ^ F / (k : ℝ) ^ 2 - q) + (S - 2 ^ F * H)) * u by ring, abs_mul]
      refine mul_le_mul ?_ hu (abs_nonneg _) (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (by linarith only [q1])]; linarith only [q2, ih]
    obtain ⟨t1, t2⟩ := abs_le.1 t
    rw [abs_le]; constructor <;> linarith only [t1, t2, f1, f2]

/-- The series against `dilog`. -/
theorem hsum_spec {F m : ℕ} {u : ℚ} (hu : |(u : ℝ)| ≤ 1 / 2) :
    |dilog u - hsum F u.num u.den m 1 / 2 ^ F| ≤ 4 / 2 ^ F + 1 / 2 ^ m := by
  have eu : (u : ℝ) = u.num / u.den := by exact_mod_cast (Rat.num_div_den u).symm
  have h1 := hsum_near (F := F) u.den_pos (by rw [← eu]; exact hu) m 1 one_pos
  rw [← eu, hs_sum] at h1
  have h2 := dilog_series m hu (by norm_num)
  have e : psum m u = ∑ j ∈ range m, (u : ℝ) ^ (j + 1) / (((1 : ℕ) : ℝ) + j) ^ 2 :=
    sum_congr rfl fun j _ => by push_cast; rw [add_comm (1 : ℝ)]
  rw [← e] at h1
  have hF : (0 : ℝ) < 2 ^ F := by positivity
  have h3 : |psum m u - hsum F u.num u.den m 1 / 2 ^ F| ≤ 4 / 2 ^ F := by
    rw [show psum m u - hsum F u.num u.den m 1 / 2 ^ F = -((hsum F u.num u.den m 1 : ℝ) - 2 ^ F * psum m u) / 2 ^ F by
      field_simp; ring, abs_div, abs_neg, abs_of_pos hF]
    exact div_le_div_of_nonneg_right h1 hF.le
  have h4 : (1 / 2 : ℝ) ^ m / (1 - 1 / 2) * |(u : ℝ)| ≤ 1 / 2 ^ m := by
    rw [one_div_pow]
    have := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 / 2 ^ m / (1 - 1 / 2) by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  have := abs_add_le (dilog u - psum m u) (psum m u - hsum F u.num u.den m 1 / 2 ^ F)
  rw [sub_add_sub_cancel] at this
  linarith only [this, h2, h3, h4]

/-! ## The functional equations -/

/-- `κ·π² + log a·(β·log a + γ·log b) + σ·Li₂(u)`. -/
structure Rep where
  κ : ℚ
  a : ℚ
  β : ℚ
  γ : ℚ
  b : ℚ
  σ : ℚ
  u : ℚ

/-- `Li₂(x)` by an argument in `[-1/2, 1/2]`. -/
def rep (x : ℚ) : Rep :=
  if |x| ≤ 1 / 2 then ⟨0, 1, 0, 0, 1, 1, x⟩
  else if 0 < x then
    if x < 1 then ⟨1 / 6, x, 0, -1, 1 - x, -1, 1 - x⟩
    else if x ≤ 2 then ⟨1 / 6, x, 1 / 2, -1, x - 1, 1, (x - 1) / x⟩
    else ⟨1 / 3, x, -1 / 2, 0, 1, -1, 1 / x⟩
  else if -1 ≤ x then ⟨0, 1 - x, -1 / 2, 0, 1, -1, x / (x - 1)⟩
  else if -2 ≤ x then ⟨-1 / 6, 1 - x, 1 / 2, -1, -x, 1, 1 / (1 - x)⟩
  else ⟨-1 / 6, -x, -1 / 2, 0, 1, -1, 1 / x⟩

theorem rep_spec {x : ℚ} (hx : x ≠ 1) : 0 < (rep x).a ∧ 0 < (rep x).b ∧ |((rep x).u : ℝ)| ≤ 1 / 2 ∧
    dilog x = (rep x).κ * Real.pi ^ 2 + Real.log (rep x).a * ((rep x).β * Real.log (rep x).a + (rep x).γ * Real.log (rep x).b) +
      (rep x).σ * dilog (rep x).u := by
  have half : ∀ q : ℚ, |q| ≤ 1 / 2 → |(q : ℝ)| ≤ 1 / 2 := fun q h => by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  unfold rep
  split_ifs with h0 h1 h2 h3 h4 h5
  · refine ⟨one_pos, one_pos, half _ h0, ?_⟩
    push_cast; ring
  · rw [abs_of_pos h1, not_le] at h0
    refine ⟨h1, by dsimp only; linarith only [h2], half _ (by dsimp only; rw [abs_of_pos (by linarith only [h2])]; linarith only [h0]), ?_⟩
    have := dilog_reflect (x := (x : ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
    push_cast; rw [this]; ring
  · have g : 1 < x := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hx)
    refine ⟨h1, by dsimp only; linarith only [g], half _ ?_, ?_⟩
    · dsimp only
      rw [abs_of_nonneg (div_nonneg (by linarith only [g]) h1.le), div_le_iff₀ h1]; linarith only [h3]
    have := dilog_gt_one (x := (x : ℝ)) (by exact_mod_cast g)
    push_cast; rw [this]; ring
  · have g : 2 < x := not_le.1 h3
    refine ⟨h1, one_pos, half _ ?_, ?_⟩
    · dsimp only
      rw [abs_of_nonneg (by positivity), div_le_iff₀ h1]; linarith only [g]
    have := dilog_inv (x := (x : ℝ)) (by exact_mod_cast (by linarith only [g] : (1 : ℚ) < x))
    push_cast; rw [this]; ring
  · have g : x < 0 := lt_of_le_of_ne (not_lt.1 h1) fun h => h0 (by rw [h]; norm_num)
    refine ⟨by dsimp only; linarith only [g], one_pos, half _ ?_, ?_⟩
    · dsimp only
      rw [abs_of_nonneg (div_nonneg_of_nonpos g.le (by linarith only [g])), div_le_iff_of_neg (by linarith only [g])]; linarith only [h4]
    have := dilog_landen (x := (x : ℝ)) (by exact_mod_cast g)
    push_cast; rw [this]; ring
  · have g : x < 0 := by linarith only [not_le.1 h4]
    refine ⟨by dsimp only; linarith only [g], by dsimp only; linarith only [g], half _ ?_, ?_⟩
    · dsimp only
      have : 0 < 1 - x := by linarith only [g]
      rw [abs_of_nonneg (by positivity), div_le_iff₀ this]; linarith only [not_le.1 h4]
    have := dilog_neg_mid (x := (x : ℝ)) (by exact_mod_cast g)
    push_cast; rw [this]; ring
  · have g : x < 0 := by linarith only [not_le.1 h4]
    refine ⟨by dsimp only; linarith only [g], one_pos, half _ ?_, ?_⟩
    · dsimp only
      rw [abs_div, abs_one, abs_of_neg g, div_le_iff₀ (by linarith only [g])]; linarith only [not_le.1 h5]
    have := dilog_inv_neg (x := (x : ℝ)) (by exact_mod_cast g)
    push_cast; rw [this]; ring

/-! ## The value -/

/-- `Li₂(x)` is within `e` of `y`: `m` terms in units of `2^-F`, the logarithms with the parameters `N`, `B`. -/
def dlOK (F m N B : ℕ) (x y e : ℚ) : Bool :=
  decide (x ≠ 1) && (fun r : Rep => (fun I J : RationalInterval =>
    decide (|r.κ * piLo270 ^ 2 + I.lo * (r.β * I.lo + r.γ * J.lo) + r.σ * (hsum F r.u.num r.u.den m 1 / 2 ^ F) - y| +
      (|r.κ| * (piHi270 ^ 2 - piLo270 ^ 2) + (I.hi - I.lo) * |r.β * I.lo + r.γ * J.lo| +
        (|I.lo| + (I.hi - I.lo)) * (|r.β| * (I.hi - I.lo) + |r.γ| * (J.hi - J.lo)) + |r.σ| * (4 / 2 ^ F + 1 / 2 ^ m)) ≤ e))
    (Enclosure.BinaryGrid.log r.a N B) (Enclosure.BinaryGrid.log r.b N B)) (rep x)

private theorem prod_near {A B a b r s : ℝ} (h1 : |A - a| ≤ r) (h2 : |B - b| ≤ s) :
    |A * B - a * b| ≤ r * |b| + (|a| + r) * s := by
  have r0 := (abs_nonneg _).trans h1
  have hA : |A| ≤ |a| + r := by have := abs_add_le (A - a) a; rw [sub_add_cancel] at this; linarith only [this, h1]
  rw [show A * B - a * b = (A - a) * b + A * (B - b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (mul_le_mul hA h2 (abs_nonneg _) (by positivity))

theorem dlOK_spec {F m N B : ℕ} {x y e : ℚ} (h : dlOK F m N B x y e = true) : |dilog x - y| ≤ e := by
  simp only [dlOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hx, h⟩ := h
  obtain ⟨ha, hb, hu, hv⟩ := rep_spec hx
  have h := (Rat.cast_le (K := ℝ)).2 h
  generalize rep x = R at ha hb hu hv h
  obtain ⟨κ, a, β, γ, b, σ, u⟩ := R
  dsimp only at ha hb hu hv h
  have k1 := Enclosure.BinaryGrid.contains_log a N B ha
  have k2 := Enclosure.BinaryGrid.contains_log b N B hb
  have k3 := hsum_spec (F := F) (m := m) hu
  obtain ⟨p1, p2⟩ := k1
  obtain ⟨q1, q2⟩ := k2
  rw [hv]
  set I := Enclosure.BinaryGrid.log a N B
  set J := Enclosure.BinaryGrid.log b N B
  push_cast at h
  set H : ℝ := (hsum F u.num u.den m 1 : ℝ) / 2 ^ F
  have l1 : |Real.log a - I.lo| ≤ I.hi - I.lo := by rw [abs_of_nonneg (by linarith only [p1])]; linarith only [p2]
  have l2 : |Real.log b - J.lo| ≤ J.hi - J.lo := by rw [abs_of_nonneg (by linarith only [q1])]; linarith only [q2]
  have l3 : |((β : ℝ) * Real.log a + γ * Real.log b) - (β * I.lo + γ * J.lo)| ≤ |(β : ℝ)| * (I.hi - I.lo) + |(γ : ℝ)| * (J.hi - J.lo) := by
    rw [show ((β : ℝ) * Real.log a + γ * Real.log b) - (β * I.lo + γ * J.lo) = β * (Real.log a - I.lo) + γ * (Real.log b - J.lo) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left l1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left l2 (abs_nonneg _))
  have l4 := prod_near l1 l3
  have p0 : (0 : ℝ) ≤ piLo270 := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ piLo270)
  have l5 : |(κ : ℝ) * Real.pi ^ 2 - κ * piLo270 ^ 2| ≤ |(κ : ℝ)| * (piHi270 ^ 2 - piLo270 ^ 2) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have t1 := pow_le_pow_left₀ p0 piLo270_lt.le 2
    have t2 := pow_le_pow_left₀ Real.pi_pos.le lt_piHi270.le 2
    rw [abs_of_nonneg (by linarith only [t1])]; linarith only [t2]
  have l6 : |(σ : ℝ) * dilog u - σ * H| ≤ |(σ : ℝ)| * (4 / 2 ^ F + 1 / 2 ^ m) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left k3 (abs_nonneg _)
  set X := (β : ℝ) * Real.log a + γ * Real.log b
  set Y := (β : ℝ) * I.lo + γ * J.lo
  rw [show (κ : ℝ) * Real.pi ^ 2 + Real.log a * X + σ * dilog u - y =
    (κ * piLo270 ^ 2 + I.lo * Y + σ * H - y) + ((κ * Real.pi ^ 2 - κ * piLo270 ^ 2) + (Real.log a * X - I.lo * Y) + (σ * dilog u - σ * H)) by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add_right ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _) ?_)
  linarith only [h, l4, l5, l6]

end Mathri.Special.Dilog
