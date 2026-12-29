/-
The bound of a polynomial of two variables on a cell by its Bernstein coefficients, as `Mathri.Special.BesselJV.BoxAbs`, but all of them at
once, as the digits of one integer: with `x₁ = (l₁α + h₁β)/(D(α + β))`, the homogeneous form at `α = 1`, `β = Z` (and `X` for the other
variable, `Z = X^m`) is a number whose digits are the coefficients, and Horner's rule takes a multiplication a step (`cellB`, `cellB_spec`).
-/
module

public import Mathri.Special.BesselN.OscRes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Mathri.Special.BesselN
open Mathri.Poly (force forceZ forceZ_eq forceN forceN_eq)

/-- The entries of a table of bounds. -/
def rAt (R : List (List ℕ)) (i j : ℕ) : ℕ := (R.getD i []).getD j 0

/-- `k [E^(n-1), …, 1]`. -/
def pwF {α : Type} (E : ℤ) : ℕ → (List ℤ → α) → α
  | 0, k => k []
  | n + 1, k => pwF E n fun S => forceZ (match S with | [] => 1 | s :: _ => Int.mul E s) fun s => k (s :: S)

/-- `Σ_i c_i L^i E^(n-1-i)`, with `S` the powers of `E`. -/
def hbF {α : Type} (L : ℤ) : List ℤ → List ℤ → (ℤ → α) → α
  | s :: S, c :: p, k => hbF L S p fun r => forceZ (Int.add (Int.mul c s) (Int.mul L r)) k
  | _, _, k => k 0

def pwL (E : ℤ) (n : ℕ) : List ℤ := (List.range n).reverse.map (E ^ ·)

theorem pwL_succ (E : ℤ) (n : ℕ) : pwL E (n + 1) = E ^ n :: pwL E n := by simp [pwL, List.range_succ]

theorem pwF_eq {α : Type} (E : ℤ) : ∀ (n : ℕ) (k : List ℤ → α), pwF E n k = k (pwL E n)
  | 0, _ => rfl
  | n + 1, k => by
    rw [pwF, pwF_eq E n, forceZ_eq, pwL_succ]
    cases n with
    | zero => simp [pwL]
    | succ n => rw [pwL_succ]; change k (E * E ^ n :: _) = _; rw [← pow_succ']

theorem hbF_eq {α : Type} (L E : ℤ) : ∀ (p : List ℤ) (k : ℤ → α),
    hbF L (pwL E p.length) p k = k (∑ i ∈ range p.length, p.getD i 0 * (L ^ i * E ^ (p.length - 1 - i)))
  | [], _ => rfl
  | c :: p, k => by
    rw [List.length_cons, pwL_succ, hbF, hbF_eq L E p, forceZ_eq]
    congr 1
    change c * E ^ p.length + L * _ = _
    rw [sum_range_succ', mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [List.getD_cons_succ, show p.length + 1 - 1 - (i + 1) = p.length - 1 - i by omega]; ring
    · simp

/-- `Σ_{i<n} c·Z^i`. -/
def offF (c Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => forceN (offF c Z n) fun o => Nat.add c (Nat.mul Z o)

theorem offF_eq (c Z : ℕ) : ∀ n, offF c Z n = ∑ i ∈ range n, c * Z ^ i
  | 0 => rfl
  | n + 1 => by
    rw [offF, forceN_eq, offF_eq c Z n, sum_range_succ']
    change c + Z * _ = _
    rw [pow_zero, mul_one, add_comm, mul_sum]
    congr 1; exact sum_congr rfl fun i _ => by ring

/-- The digits `g + H` of `W` against `r` times those of `S`. -/
def dch (H X r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, W, S => forceN (Nat.mod W X) fun w => forceN (Nat.mul r (Nat.mod S X)) fun s => Nat.ble w (Nat.add H s) && Nat.ble H (Nat.add w s) &&
      forceN (Nat.div W X) fun W => forceN (Nat.div S X) fun S => dch H X r k W S

/-- The same for the digits of the digits. -/
def dch2 (H X m Z r Sx : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, W, S => forceN (Nat.mod W Z) fun w => forceN (Nat.mul r (Nat.mod S Z)) fun s => dch H X s m w Sx &&
      forceN (Nat.div W Z) fun W => forceN (Nat.div S Z) fun S => dch2 H X m Z r Sx n W S

private theorem digit {X : ℕ} {d : ℕ → ℕ} (h : ∀ i, d i < X) (n : ℕ) :
    (∑ i ∈ range (n + 1), d i * X ^ i) % X = d 0 ∧ (∑ i ∈ range (n + 1), d i * X ^ i) / X = ∑ i ∈ range n, d (i + 1) * X ^ i := by
  have X0 : 0 < X := (Nat.zero_le _).trans_lt (h 0)
  have e : ∑ i ∈ range (n + 1), d i * X ^ i = d 0 + X * ∑ i ∈ range n, d (i + 1) * X ^ i := by
    rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0), Nat.add_mul_div_left _ _ X0, Nat.div_eq_of_lt (h 0), zero_add]
  exact ⟨rfl, rfl⟩

theorem dch_spec {H X r : ℕ} : ∀ (k : ℕ) (d s : ℕ → ℕ), (∀ i, d i < X) → (∀ i, s i < X) →
    dch H X r k (∑ i ∈ range k, d i * X ^ i) (∑ i ∈ range k, s i * X ^ i) = true → ∀ i < k, |((d i : ℤ) - H : ℤ)| ≤ r * s i
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, d, s, hd, hs, h, i, hi => by
    simp only [dch, forceN_eq, Bool.and_eq_true] at h
    obtain ⟨d1, d2⟩ := digit hd k
    obtain ⟨s1, s2⟩ := digit hs k
    change (Nat.ble (_ % X) (H + r * (_ % X)) = true ∧ Nat.ble H (_ % X + r * (_ % X)) = true) ∧ dch H X r k (_ / X) (_ / X) = true at h
    rw [d1, s1, d2, s2] at h
    obtain ⟨⟨a, b⟩, h⟩ := h
    cases i with
    | zero =>
      have a := Nat.le_of_ble_eq_true a
      have b := Nat.le_of_ble_eq_true b
      rw [abs_le]; constructor <;> push_cast [← Int.ofNat_le] at a b ⊢ <;> linarith only [a, b]
    | succ i => exact dch_spec k (fun i => d (i + 1)) (fun i => s (i + 1)) (fun i => hd _) (fun i => hs _) h i (by omega)

theorem dch2_spec {H X m Z r Sx : ℕ} : ∀ (n : ℕ) (d s : ℕ → ℕ), (∀ i, d i < Z) → (∀ i, s i < Z) →
    dch2 H X m Z r Sx n (∑ i ∈ range n, d i * Z ^ i) (∑ i ∈ range n, s i * Z ^ i) = true → ∀ i < n, dch H X (r * s i) m (d i) Sx = true
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, d, s, hd, hs, h, i, hi => by
    simp only [dch2, forceN_eq, Bool.and_eq_true] at h
    obtain ⟨d1, d2⟩ := digit hd n
    obtain ⟨s1, s2⟩ := digit hs n
    change dch H X (r * (_ % Z)) m (_ % Z) Sx = true ∧ dch2 H X m Z r Sx n (_ / Z) (_ / Z) = true at h
    rw [d1, s1, d2, s2] at h
    cases i with
    | zero => exact h.1
    | succ i => exact dch2_spec n (fun i => d (i + 1)) (fun i => s (i + 1)) (fun i => hd _) (fun i => hs _) h.2 i (by omega)

/-- The coefficients of `(lx + hy)^i (Dx + Dy)^k`. -/
theorem lin_coef {l h D : ℤ} (hD : 0 ≤ D) (hl : |l| + |h| ≤ 2 * D) : ∀ i k : ℕ, ∃ β : ℕ → ℤ,
    (∀ x y : ℝ, ∑ p ∈ range (i + k + 1), (β p : ℝ) * (x ^ (i + k - p) * y ^ p) = (l * x + h * y) ^ i * (D * x + D * y) ^ k) ∧
    ∑ p ∈ range (i + k + 1), |β p| ≤ (2 * D) ^ (i + k) := by
  have step : ∀ (u v : ℤ) (n : ℕ) (β : ℕ → ℤ), |u| + |v| ≤ 2 * D → ∑ p ∈ range (n + 1), |β p| ≤ (2 * D) ^ n → ∃ γ : ℕ → ℤ,
      (∀ x y : ℝ, ∑ p ∈ range (n + 1 + 1), (γ p : ℝ) * (x ^ (n + 1 - p) * y ^ p) = (u * x + v * y) * ∑ p ∈ range (n + 1), (β p : ℝ) * (x ^ (n - p) * y ^ p)) ∧
      ∑ p ∈ range (n + 1 + 1), |γ p| ≤ (2 * D) ^ (n + 1) := fun u v n β huv hβ => by
    refine ⟨fun p => u * (if p ≤ n then β p else 0) + v * (if p = 0 then 0 else β (p - 1)), fun x y => ?_, ?_⟩
    · simp only [Int.cast_add, Int.cast_mul, add_mul, sum_add_distrib]
      congr 1
      · rw [sum_range_succ, ite_eq_right (by omega), mul_sum]
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
        refine sum_congr rfl fun p hp => ?_
        have hp := mem_range.1 hp
        rw [ite_eq_left (by omega), show n + 1 - p = n - p + 1 by omega, pow_succ]; ring
      · rw [sum_range_succ', ite_eq_left rfl, mul_sum]
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
        refine sum_congr rfl fun p hp => ?_
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, show n + 1 - (p + 1) = n - p by omega, pow_succ]; ring
    · refine (sum_le_sum fun p _ => abs_add_le _ _).trans ?_
      simp only [abs_mul]
      rw [sum_add_distrib, sum_range_succ, ite_eq_right (by omega), sum_range_succ' (fun p => |v| * _), ite_eq_left rfl, abs_zero, mul_zero, mul_zero, add_zero, add_zero]
      have e1 : ∑ p ∈ range (n + 1), |u| * |if p ≤ n then β p else 0| = |u| * ∑ p ∈ range (n + 1), |β p| := by
        rw [mul_sum]; exact sum_congr rfl fun p hp => by rw [ite_eq_left (by have := mem_range.1 hp; omega)]
      have e2 : ∑ p ∈ range (n + 1), |v| * |if p + 1 = 0 then 0 else β (p + 1 - 1)| = |v| * ∑ p ∈ range (n + 1), |β p| := by
        rw [mul_sum]; exact sum_congr rfl fun p _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      rw [e1, e2, ← add_mul, pow_succ']
      exact mul_le_mul huv hβ (sum_nonneg fun _ _ => abs_nonneg _) (by linarith only [hD])
  have base : ∀ k : ℕ, ∃ β : ℕ → ℤ, (∀ x y : ℝ, ∑ p ∈ range (k + 1), (β p : ℝ) * (x ^ (k - p) * y ^ p) = (D * x + D * y) ^ k) ∧
      ∑ p ∈ range (k + 1), |β p| ≤ (2 * D) ^ k := fun k => by
    induction k with
    | zero => exact ⟨fun _ => 1, fun _ _ => by simp, by simp⟩
    | succ k ih =>
      obtain ⟨β, h1, h2⟩ := ih
      obtain ⟨γ, g1, g2⟩ := step D D k β (by rw [abs_of_nonneg hD, two_mul]) h2
      exact ⟨γ, fun x y => by rw [g1, h1, pow_succ'], g2⟩
  intro i k
  induction i with
  | zero => simpa using base k
  | succ i ih =>
    obtain ⟨β, h1, h2⟩ := ih
    obtain ⟨γ, g1, g2⟩ := step l h (i + k) β hl h2
    refine ⟨γ, fun x y => ?_, ?_⟩
    · rw [show i + 1 + k = i + k + 1 by ring, g1, h1, pow_succ']; ring
    · rw [show i + 1 + k = i + k + 1 by ring]; exact g2

/-- `Σ |c_ij|`. -/
def sabs : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => forceN (r.foldl (fun s c => Nat.add s c.natAbs) 0) fun a => forceN (sabs M) fun b => Nat.add a b

private theorem foldl_abs : ∀ (r : List ℤ) (s : ℕ), ((r.foldl (fun s c => Nat.add s c.natAbs) s : ℕ) : ℤ) = s + ∑ j ∈ range r.length, |r.getD j 0|
  | [], s => by simp
  | c :: r, s => by
    rw [List.foldl_cons, foldl_abs r, List.length_cons, sum_range_succ']
    change (((s + c.natAbs : ℕ) : ℤ)) + _ = _
    push_cast; simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem sabs_eq {m : ℕ} : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → (sabs M : ℤ) = ∑ i ∈ range M.length, ∑ j ∈ range m, |(M.getD i []).getD j 0|
  | [], _ => rfl
  | r :: M, h => by
    have ih := sabs_eq M fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [sabs, forceN_eq, forceN_eq, List.length_cons, sum_range_succ', ← h r List.mem_cons_self]
    change ((_ + sabs M : ℕ) : ℤ) = _
    rw [← h r List.mem_cons_self] at ih
    push_cast; rw [ih, foldl_abs]; simp only [List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring

private theorem getD_get {α : Type} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d = l[i] := by simp [List.getD, h]

/-- What the cells of a table share: `H`, `X = 2H`, `Z = X^m`, the powers of `D + DZ`, the offset and the coefficients of `1`. -/
structure Sh where
  H : ℕ
  X : ℕ
  Z : ℕ
  P : List ℤ
  O : ℕ
  Sx : ℕ
  Sz : ℕ

/-- `|p| ≤ r` on a cell of `a`, from the rows `R` of a strip of `b`; `n` rows of `m`. -/
def cellB (n m : ℕ) (s : Sh) (l h : ℤ) (r : ℕ) (R : List ℤ) : Bool :=
  hbF (Int.add l (Int.mul h s.Z)) s.P R fun V => forceN (Int.toNat (Int.add V s.O)) fun W => dch2 s.H s.X m s.Z r s.Sx n W s.Sz

/-- The shared numbers are right. -/
structure Sh.Ok (s : Sh) (D : ℕ) (n m A : ℕ) : Prop where
  H0 : A * (2 * D) ^ (n - 1 + (m - 1)) < s.H
  H1 : D ^ (m - 1) * 2 ^ (m - 1) < s.H
  H2 : D ^ (n - 1) * 2 ^ (n - 1) < s.H
  X : s.X = 2 * s.H
  Z : s.Z = s.X ^ m
  P : s.P = pwL (D + D * s.Z : ℤ) n
  O : s.O = ∑ i ∈ range n, (∑ j ∈ range m, s.H * s.X ^ j) * s.Z ^ i
  Sx : s.Sx = (D + D * s.X) ^ (m - 1)
  Sz : s.Sz = (D + D * s.Z) ^ (n - 1)

private theorem le_sum_abs {n p : ℕ} {β : ℕ → ℤ} {B : ℤ} (h : ∑ p ∈ range n, |β p| ≤ B) (hp : p < n) : |β p| ≤ B :=
  (single_le_sum (f := fun p => |β p|) (fun _ _ => abs_nonneg _) (mem_range.2 hp)).trans h

/-- The coefficients of `(Dx + Dy)^k`. -/
def one (D k p : ℕ) : ℕ := D ^ k * k.choose p

private theorem one_sum (D k : ℕ) (x y : ℝ) : ∑ p ∈ range (k + 1), (one D k p : ℝ) * (x ^ (k - p) * y ^ p) = (D * x + D * y) ^ k := by
  rw [← mul_add, mul_pow, add_comm x y, add_pow, mul_sum]
  exact sum_congr rfl fun p _ => by rw [one]; push_cast; ring

private theorem one_le (D k p : ℕ) : one D k p ≤ D ^ k * 2 ^ k := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

private theorem dig_lt {X : ℕ} {d : ℕ → ℕ} (h : ∀ i, d i < X) : ∀ n, ∑ i ∈ range n, d i * X ^ i < X ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have a := dig_lt h n
    have b := Nat.mul_le_mul_right (X ^ n) (Nat.succ_le_of_lt (h n))
    rw [Nat.succ_mul] at b
    linarith only [a, b]

theorem ev1_sum (b : ℝ) : ∀ r : List ℤ, ev1 b r = ∑ j ∈ range r.length, (r.getD j 0 : ℝ) * b ^ j
  | [] => rfl
  | c :: r => by
    rw [ev1, ev1_sum b r, List.length_cons, sum_range_succ', mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [List.getD_cons_succ]; ring
    · simp

theorem ev2_sum (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b M = ∑ i ∈ range M.length, ev1 b (M.getD i []) * a ^ i
  | [] => rfl
  | r :: M => by
    rw [ev2, ev2_sum a b M, List.length_cons, sum_range_succ', mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by rw [List.getD_cons_succ]; ring
    · simp

private theorem swap4 {R : Type} [CommRing R] (n m : ℕ) (M u v : ℕ → ℕ → R) (f g : ℕ → R) :
    ∑ p ∈ range n, (∑ q ∈ range m, (∑ i ∈ range n, ∑ j ∈ range m, M i j * u i p * v j q) * g q) * f p =
      ∑ i ∈ range n, (∑ j ∈ range m, M i j * ∑ q ∈ range m, v j q * g q) * ∑ p ∈ range n, u i p * f p := by
  have l : ∀ p q, (∑ i ∈ range n, ∑ j ∈ range m, M i j * u i p * v j q) = ∑ i ∈ range n, u i p * ∑ j ∈ range m, M i j * v j q := fun p q =>
    sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [l]
  calc _ = ∑ p ∈ range n, ∑ i ∈ range n, (∑ j ∈ range m, M i j * ∑ q ∈ range m, v j q * g q) * (u i p * f p) := by
        refine sum_congr rfl fun p _ => ?_
        have : ∑ q ∈ range m, (∑ i ∈ range n, u i p * ∑ j ∈ range m, M i j * v j q) * g q = ∑ i ∈ range n, u i p * ∑ j ∈ range m, M i j * ∑ q ∈ range m, v j q * g q := by
          simp only [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          simp only [mul_assoc, ← mul_sum, sum_mul]
          congr 1
          rw [sum_comm]
          exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
        rw [this, sum_mul]
        exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- **A cell**: `R` the rows of the strip. -/
theorem cellB_spec {s : Sh} {D n m A r : ℕ} {l₁ h₁ l₂ h₂ : ℤ} {M : List (List ℤ)} (n0 : 0 < n) (m0 : 0 < m) (hs : s.Ok D n m A) (hD : 0 < D)
    (hA : sabs M = A) (hn : M.length = n) (hM : ∀ r ∈ M, r.length = m) (w₁ : l₁ < h₁) (w₂ : l₂ < h₂) (c₁ : |l₁| + |h₁| ≤ 2 * D) (c₂ : |l₂| + |h₂| ≤ 2 * D)
    (h : cellB n m s l₁ h₁ r (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) m) r fun v => v) = true) {a b : ℝ}
    (a0 : (l₁ : ℝ) ≤ D * a) (a1 : D * a ≤ h₁) (b0 : (l₂ : ℝ) ≤ D * b) (b1 : D * b ≤ h₂) : |ev2 a b M| ≤ r := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have H0 := hs.H0; have H1 := hs.H1; have H2 := hs.H2; have hO := hs.O; have hSx := hs.Sx; have hSz := hs.Sz
  simp only [Nat.add_sub_cancel] at H0 H1 H2 hSx hSz
  have Hp : 0 < s.H := (Nat.zero_le _).trans_lt H0
  have D0 : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  -- the coefficients
  have k₁ := fun i => lin_coef D0 c₁ i (n - i)
  have k₂ := fun j => lin_coef D0 c₂ j (m - j)
  choose u hu hu' using k₁
  choose v hv hv' using k₂
  set c : ℕ → ℕ → ℤ := fun i j => (M.getD i []).getD j 0 with hc
  set g : ℕ → ℕ → ℤ := fun p q => ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), c i j * u i p * v j q with hg
  have gH : ∀ p q, p < n + 1 → q < m + 1 → |g p q| < s.H := fun p q hp hq => by
    have : |g p q| ≤ (A : ℤ) * (2 * D) ^ (n + m) := by
      rw [← hA, sabs_eq (m := m + 1) M hM, hn, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have hi := mem_range.1 hi; have hj := mem_range.1 hj
      have a := hu' i; have b := hv' j
      rw [show i + (n - i) = n by omega] at a
      rw [show j + (m - j) = m by omega] at b
      rw [abs_mul, abs_mul, mul_assoc, pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (le_sum_abs a hp) (le_sum_abs b hq) (abs_nonneg _) (by positivity)) (abs_nonneg _)
    exact this.trans_lt (by exact_mod_cast H0)
  have eu : ∀ i ∈ range (n + 1), ∑ p ∈ range (n + 1), u i p * (s.Z : ℤ) ^ p = (l₁ + h₁ * s.Z) ^ i * (D + D * s.Z) ^ (n - i) := fun i hi => by
    have hi := mem_range.1 hi
    have := hu i 1 s.Z
    rw [show i + (n - i) = n by omega] at this
    have e : ((∑ p ∈ range (n + 1), u i p * (s.Z : ℤ) ^ p : ℤ) : ℝ) = (((l₁ + h₁ * s.Z) ^ i * (D + D * s.Z) ^ (n - i) : ℤ) : ℝ) := by
      push_cast; simpa using this
    exact_mod_cast e
  have ev : ∀ j ∈ range (m + 1), ∑ q ∈ range (m + 1), v j q * (s.X : ℤ) ^ q = (l₂ + h₂ * s.X) ^ j * (D + D * s.X) ^ (m - j) := fun j hj => by
    have hj := mem_range.1 hj
    have := hv j 1 s.X
    rw [show j + (m - j) = m by omega] at this
    have e : ((∑ q ∈ range (m + 1), v j q * (s.X : ℤ) ^ q : ℤ) : ℝ) = (((l₂ + h₂ * s.X) ^ j * (D + D * s.X) ^ (m - j) : ℤ) : ℝ) := by
      push_cast; simpa using this
    exact_mod_cast e
  -- the number
  set V : ℤ := ∑ p ∈ range (n + 1), (∑ q ∈ range (m + 1), g p q * (s.X : ℤ) ^ q) * (s.Z : ℤ) ^ p with hV
  have rowE : ∀ r ∈ M, hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r (fun v => v) =
      ∑ j ∈ range (m + 1), r.getD j 0 * ((l₂ + h₂ * s.X) ^ j * (D + D * s.X : ℤ) ^ (m - j)) := fun r hr => by
    have := hbF_eq (l₂ + h₂ * s.X) (D + D * s.X) r (fun v => v)
    rw [hM r hr] at this
    exact this
  have hR : hbF (Int.add l₁ (Int.mul h₁ s.Z)) s.P (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v) (fun v => v) = V := by
    have lR : (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v).length = n + 1 := by rw [List.length_map, hn]
    have := hbF_eq (l₁ + h₁ * s.Z) (D + D * s.Z) (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v) (fun v => v)
    rw [lR] at this
    rw [hs.P]
    refine this.trans ?_
    rw [hV, hg, swap4]
    refine sum_congr rfl fun i hi => ?_
    rw [eu i hi]
    have hi := mem_range.1 hi
    have e : (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v).getD i 0 =
        ∑ j ∈ range (m + 1), c i j * ((l₂ + h₂ * s.X) ^ j * (D + D * s.X : ℤ) ^ (m - j)) := by
      have hi' : i < M.length := by omega
      rw [getD_get _ (by rw [List.length_map]; exact hi'), List.getElem_map, rowE _ (List.getElem_mem _)]
      exact sum_congr rfl fun j _ => by rw [hc]; simp only [getD_get _ hi']
    rw [e, Nat.add_sub_cancel]
    congr 1
    exact sum_congr rfl fun j hj => by rw [ev j hj]
  have hk : ∀ k : ℤ → Bool, hbF (Int.add l₁ (Int.mul h₁ s.Z)) s.P (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v) k = k V := fun k => by
    have lR : (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v).length = n + 1 := by rw [List.length_map, hn]
    have e := fun {α : Type} (k : ℤ → α) => hbF_eq (l₁ + h₁ * s.Z) (D + D * s.Z) (M.map fun r => hbF (l₂ + h₂ * s.X) (pwL (D + D * s.X : ℤ) (m + 1)) r fun v => v) k
    rw [lR] at e
    rw [hs.P] at hR ⊢
    rw [← hR]
    exact (e k).trans (congrArg k (e fun v => v).symm)
  -- its digits
  set d₂ : ℕ → ℕ → ℕ := fun p q => if p < n + 1 ∧ q < m + 1 then (g p q + s.H).toNat else 0 with hd₂
  have X0 : 0 < s.X := by rw [hs.X]; omega
  have d₂lt : ∀ p q, d₂ p q < s.X := fun p q => by
    rw [hd₂]; dsimp only; split_ifs with k
    · have := abs_lt.1 (gH p q k.1 k.2); rw [hs.X]; omega
    · exact X0
  have d₂e : ∀ p q, p < n + 1 → q < m + 1 → (d₂ p q : ℤ) = g p q + s.H := fun p q hp hq => by
    rw [hd₂]; dsimp only; rw [ite_eq_left ⟨hp, hq⟩]
    have := abs_lt.1 (gH p q hp hq); omega
  set d₁ : ℕ → ℕ := fun p => ∑ q ∈ range (m + 1), d₂ p q * s.X ^ q with hd₁
  have d₁lt : ∀ p, d₁ p < s.Z := fun p => by rw [hs.Z]; exact dig_lt (d₂lt p) _
  have hW : Int.toNat (Int.add V s.O) = ∑ p ∈ range (n + 1), d₁ p * s.Z ^ p := by
    have : V + s.O = ((∑ p ∈ range (n + 1), d₁ p * s.Z ^ p : ℕ) : ℤ) := by
      rw [hO, hV]; push_cast
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [← add_mul, ← sum_add_distrib, hd₁]
      push_cast
      congr 1
      exact sum_congr rfl fun q hq => by rw [d₂e p q (mem_range.1 hp) (mem_range.1 hq)]; ring
    change (V + s.O).toNat = _
    rw [this, Int.toNat_natCast]
  have Zp : s.X ≤ s.Z := by rw [hs.Z, pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos X0 _)
  have HX : s.H < s.X := by rw [hs.X]; omega
  have one_nat : ∀ k Y : ℕ, (D + D * Y) ^ k = ∑ p ∈ range (k + 1), one D k p * Y ^ p := fun k Y => by
    have := one_sum D k 1 Y
    simp only [one_pow, one_mul, mul_one] at this
    exact_mod_cast this.symm
  rw [cellB, hk, forceN_eq, hW, hSx, hSz, one_nat, one_nat] at h
  have key : ∀ p ∈ range (n + 1), ∀ q ∈ range (m + 1), |g p q| ≤ (r * one D n p : ℕ) * one D m q := fun p hp q hq => by
    have hp := mem_range.1 hp
    have hq := mem_range.1 hq
    have a := dch2_spec (n + 1) d₁ (one D n) d₁lt (fun i => ((one_le D n i).trans_lt H2).trans (HX.trans_le Zp)) h p hp
    have b := dch_spec (m + 1) (d₂ p) (one D m) (d₂lt p) (fun i => ((one_le D m i).trans_lt H1).trans HX) a q hq
    rwa [d₂e p q hp hq, add_sub_cancel_right] at b
  -- the value
  set α₁ := (h₁ : ℝ) - D * a with hα₁
  set β₁ := (D : ℝ) * a - l₁ with hβ₁
  set α₂ := (h₂ : ℝ) - D * b with hα₂
  set β₂ := (D : ℝ) * b - l₂ with hβ₂
  have p1 : 0 ≤ α₁ := sub_nonneg.2 a1
  have p2 : 0 ≤ β₁ := sub_nonneg.2 a0
  have p3 : 0 ≤ α₂ := sub_nonneg.2 b1
  have p4 : 0 ≤ β₂ := sub_nonneg.2 b0
  have Dp : (0 : ℝ) < D := by exact_mod_cast hD
  have W1 : (0 : ℝ) < D * (h₁ - l₁) := mul_pos Dp (sub_pos.2 (by exact_mod_cast w₁))
  have W2 : (0 : ℝ) < D * (h₂ - l₂) := mul_pos Dp (sub_pos.2 (by exact_mod_cast w₂))
  have E : ∑ p ∈ range (n + 1), (∑ q ∈ range (m + 1), (g p q : ℝ) * (α₂ ^ (m - q) * β₂ ^ q)) * (α₁ ^ (n - p) * β₁ ^ p) =
      (D * (h₁ - l₁)) ^ n * (D * (h₂ - l₂)) ^ m * ev2 a b M := by
    have := swap4 (n + 1) (m + 1) (fun i j => (c i j : ℝ)) (fun i p => (u i p : ℝ)) (fun j q => (v j q : ℝ)) (fun p => α₁ ^ (n - p) * β₁ ^ p) (fun q => α₂ ^ (m - q) * β₂ ^ q)
    rw [hg]; push_cast
    rw [this, ev2_sum, hn, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have hu := hu i α₁ β₁
    rw [show i + (n - i) = n by omega] at hu
    have hi' : i < M.length := by omega
    have lr : (M.getD i []).length = m + 1 := by rw [getD_get _ hi']; exact hM _ (List.getElem_mem _)
    have e1 : ((l₁ : ℝ) * α₁ + h₁ * β₁) ^ i * ((D : ℤ) * α₁ + (D : ℤ) * β₁) ^ (n - i) = (D * (h₁ - l₁)) ^ n * a ^ i := by
      rw [show (l₁ : ℝ) * α₁ + h₁ * β₁ = D * (h₁ - l₁) * a by rw [hα₁, hβ₁]; ring, show (((D : ℤ) : ℝ)) * α₁ + ((D : ℤ) : ℝ) * β₁ = D * (h₁ - l₁) by rw [hα₁, hβ₁]; push_cast; ring,
        mul_pow, mul_right_comm, ← pow_add, show i + (n - i) = n by omega]
    rw [hu, e1, ev1_sum, lr]
    have e2 : ∑ j ∈ range (m + 1), (c i j : ℝ) * ∑ q ∈ range (m + 1), (v j q : ℝ) * (α₂ ^ (m - q) * β₂ ^ q) = (D * (h₂ - l₂)) ^ m * ∑ j ∈ range (m + 1), (c i j : ℝ) * b ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      have hv := hv j α₂ β₂
      rw [show j + (m - j) = m by omega] at hv
      rw [hv, show (l₂ : ℝ) * α₂ + h₂ * β₂ = D * (h₂ - l₂) * b by rw [hα₂, hβ₂]; ring, show (((D : ℤ) : ℝ)) * α₂ + ((D : ℤ) : ℝ) * β₂ = D * (h₂ - l₂) by rw [hα₂, hβ₂]; push_cast; ring,
        mul_pow, mul_right_comm (_ ^ j), ← pow_add, show j + (m - j) = m by omega]
      ring
    rw [e2]; ring
  have F : ∑ p ∈ range (n + 1), (∑ q ∈ range (m + 1), ((r : ℝ) * one D n p * one D m q) * (α₂ ^ (m - q) * β₂ ^ q)) * (α₁ ^ (n - p) * β₁ ^ p) =
      (D * (h₁ - l₁)) ^ n * (D * (h₂ - l₂)) ^ m * r := by
    have o1 := one_sum D n α₁ β₁
    have o2 := one_sum D m α₂ β₂
    rw [show (D : ℝ) * α₁ + D * β₁ = D * (h₁ - l₁) by rw [hα₁, hβ₁]; ring] at o1
    rw [show (D : ℝ) * α₂ + D * β₂ = D * (h₂ - l₂) by rw [hα₂, hβ₂]; ring] at o2
    rw [← o1, ← o2, sum_mul, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun q _ => by ring
  have B : |∑ p ∈ range (n + 1), (∑ q ∈ range (m + 1), (g p q : ℝ) * (α₂ ^ (m - q) * β₂ ^ q)) * (α₁ ^ (n - p) * β₁ ^ p)| ≤
      ∑ p ∈ range (n + 1), (∑ q ∈ range (m + 1), ((r : ℝ) * one D n p * one D m q) * (α₂ ^ (m - q) * β₂ ^ q)) * (α₁ ^ (n - p) * β₁ ^ p) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
    have x1 : 0 ≤ α₁ ^ (n - p) * β₁ ^ p := by positivity
    rw [abs_mul, abs_of_nonneg x1]
    refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)) x1
    have x2 : 0 ≤ α₂ ^ (m - q) * β₂ ^ q := by positivity
    rw [abs_mul, abs_of_nonneg x2]
    refine mul_le_mul_of_nonneg_right ?_ x2
    exact_mod_cast key p hp q hq
  rw [E, F, abs_mul, abs_of_pos (by positivity)] at B
  exact le_of_mul_le_mul_left B (by positivity)

/-- `|p| ≤ R i j` for `b` in cell `i` of the edges `S/D` and `a` in cell `j` of `E/D`; rows of `m + 1` entries. -/
def bxG (m : ℕ) (D : ℤ) (S E : List ℤ) (R : List (List ℕ)) (M : List (List ℤ)) : Bool :=
  force2 M fun M => M.all (fun r => decide (r.length = m + 1)) && Nat.ble 1 M.length &&
    forceN D.toNat fun d => forceN M.length fun n => forceN (sabs M) fun A =>
      forceN (A * (2 * d) ^ (n - 1 + m) + d ^ m * 2 ^ m + d ^ (n - 1) * 2 ^ (n - 1) + 1) fun H => forceN (2 * H) fun X => forceN (X ^ (m + 1)) fun Z =>
        pwF (d + d * Z : ℤ) n fun P => forceN (offF H X (m + 1)) fun o => forceN (offF o Z n) fun O => forceN ((d + d * X) ^ m) fun Sx =>
          forceN ((d + d * Z) ^ (n - 1)) fun Sz => pwF (d + d * X : ℤ) (m + 1) fun P₂ => (List.range (S.length - 1)).all fun i =>
            decide (S.getD i 0 < S.getD (i + 1) 0 ∧ |S.getD i 0| + |S.getD (i + 1) 0| ≤ 2 * d) && forceZ (S.getD i 0 + S.getD (i + 1) 0 * X) fun L =>
              force (M.map fun r => hbF L P₂ r fun v => v) fun B => (List.range (E.length - 1)).all fun j =>
                decide (E.getD j 0 < E.getD (j + 1) 0 ∧ |E.getD j 0| + |E.getD (j + 1) 0| ≤ 2 * d) &&
                  cellB n (m + 1) ⟨H, X, Z, P, O, Sx, Sz⟩ (E.getD j 0) (E.getD (j + 1) 0) (rAt R i j) B

theorem bxG_spec {m : ℕ} {D : ℤ} {S E : List ℤ} {R : List (List ℕ)} {M : List (List ℤ)} (h : bxG m D S E R M = true) (hD : 0 < D) {i j : ℕ}
    (hi : i + 1 < S.length) (hj : j + 1 < E.length) {a b : ℝ} (a0 : (E.getD j 0 : ℝ) ≤ D * a) (a1 : D * a ≤ (E.getD (j + 1) 0 : ℤ))
    (b0 : (S.getD i 0 : ℝ) ≤ D * b) (b1 : D * b ≤ (S.getD (i + 1) 0 : ℤ)) : |ev2 a b M| ≤ rAt R i j := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, D = d := ⟨D.toNat, by omega⟩
  simp only [bxG, force2_eq, forceN_eq, forceZ_eq, pwF_eq, Mathri.Poly.force_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Int.toNat_natCast] at h
  obtain ⟨⟨hM, n0⟩, h⟩ := h
  obtain ⟨w₂, h⟩ := h i (by omega)
  obtain ⟨w₁, h⟩ := h j (by omega)
  obtain ⟨w₁, c₁⟩ := of_decide_eq_true w₁
  obtain ⟨w₂, c₂⟩ := of_decide_eq_true w₂
  refine cellB_spec (Nat.le_of_ble_eq_true n0) (Nat.succ_pos m) ?_ (by exact_mod_cast hD) rfl rfl (fun r hr => of_decide_eq_true (hM r hr)) w₁ w₂ c₁ c₂ h
    (by exact_mod_cast a0) (by exact_mod_cast a1) (by exact_mod_cast b0) (by exact_mod_cast b1)
  exact ⟨by dsimp only; rw [show m.succ - 1 = m from rfl]; omega, by dsimp only; rw [show m.succ - 1 = m from rfl]; omega, by simp only; omega, rfl, rfl, by push_cast; rfl, by simp only [offF_eq], rfl, rfl⟩

/-- `bxG` for a table of multiples of `2^t`, divided by it: the kernel is slow with many multiples of `2^64`. -/
def bxS (t m : ℕ) (D : ℤ) (S E : List ℤ) (R : List (List ℕ)) (M : List (List ℤ)) : Bool :=
  force2 M fun M => forceN (2 ^ t) fun T => (M.all fun r => r.all fun x => Nat.beq (Nat.mod x.natAbs T) 0) &&
    bxG m D S E R (M.map fun r => r.map fun x => Int.ediv x (Int.ofNat T))

theorem bxS_spec {t m : ℕ} {D : ℤ} {S E : List ℤ} {R : List (List ℕ)} {M : List (List ℤ)} (h : bxS t m D S E R M = true) (hD : 0 < D) {i j : ℕ}
    (hi : i + 1 < S.length) (hj : j + 1 < E.length) {a b : ℝ} (a0 : (E.getD j 0 : ℝ) ≤ D * a) (a1 : D * a ≤ (E.getD (j + 1) 0 : ℤ))
    (b0 : (S.getD i 0 : ℝ) ≤ D * b) (b1 : D * b ≤ (S.getD (i + 1) 0 : ℤ)) : |ev2 a b M| ≤ rAt R i j * 2 ^ t := by
  rw [bxS, force2_eq, forceN_eq, Bool.and_eq_true] at h
  obtain ⟨h, B₀⟩ := h
  have B := bxG_spec B₀ hD hi hj a0 a1 b0 b1
  have e : ev2 a b M = 2 ^ t * ev2 a b (M.map fun r => r.map fun x => Int.ediv x (Int.ofNat (2 ^ t))) := by
    clear B B₀
    have r1 : ∀ r : List ℤ, (r.all fun x => Nat.beq (Nat.mod x.natAbs (2 ^ t)) 0) = true →
        ev1 b r = 2 ^ t * ev1 b (r.map fun x => Int.ediv x (Int.ofNat (2 ^ t))) := fun r => by
      induction r with
      | nil => intro _; simp [ev1]
      | cons x r ih =>
        intro h
        rw [List.all_cons, Bool.and_eq_true] at h
        have d : ((2 ^ t : ℕ) : ℤ) ∣ x := Int.natCast_dvd.2 (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1))
        have k : (x : ℝ) = 2 ^ t * ((x / ((2 ^ t : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast (Int.mul_ediv_cancel' d).symm
        rw [List.map_cons, ev1, ev1, ih h.2]
        change (x : ℝ) + _ = 2 ^ t * (((x / ((2 ^ t : ℕ) : ℤ) : ℤ) : ℝ) + _)
        linear_combination k
    induction M with
    | nil => simp [ev2]
    | cons r M ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      rw [List.map_cons, ev2, ev2, r1 r h.1, ih h.2]; ring
  rw [e, abs_mul, abs_of_pos (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right B (by positivity)

end Mathri.Special.BesselJV
