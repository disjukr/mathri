/-
The phase `φ(x) = y·p(y²)/2^D`, `y = 1/x`, of the Bessel functions at a large `x`, `p` an integer polynomial, and how
near the numbers `x = j·2^m/2^Q` come to the solutions of `x + φ(x) = z_k`, `z_k = (4k + o)·τ/4` with a period `τ`:

* `phOK`: a check that `φ` is monotone for `x ≥ 16` with a slope below `1/256` (`ph_mono`, `ph_lip`);
* `phB`, `phB_ok`: `φ` in balls;
* `blockOK`, `block_spec`: for `n` consecutive `k` none of these numbers is within `H/2^Q`. All values `φ(x)` that matter
  are between those at the two ends of the block, so that the question is one of residues (`Mathri.Special.Window.miss`).
-/
module

public import Mathri.Special.Real.Window
public import Mathri.Special.Real.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselJ

open Mathri.Poly Mathri.Special.Ball Mathri.Special.Window

/-- `y·p(y²)`. -/
noncomputable def odd (p : List ℤ) (y : ℝ) : ℝ := y * ev p (y ^ 2)

/-- `φ(x)`. -/
noncomputable def ph (D : ℕ) (p : List ℤ) (x : ℝ) : ℝ := odd p (1 / x) / 2 ^ D

/-- Bounds of `|y·p(y²)|/y` and of the slope of `y·p(y²)`, `0 ≤ y ≤ 1/16`. -/
def bnd : List ℤ → ℚ × ℚ
  | [] => (0, 0)
  | c :: p => (|(c : ℚ)| + (bnd p).1 / 256, |(c : ℚ)| + ((bnd p).2 + 2 * (bnd p).1) / 256)

theorem odd_cons (c : ℤ) (p : List ℤ) (y : ℝ) : odd (c :: p) y = c * y + y ^ 2 * odd p y := by
  simp only [odd, ev]; ring

theorem bnd_nonneg : ∀ p : List ℤ, 0 ≤ (bnd p).1 ∧ 0 ≤ (bnd p).2
  | [] => ⟨le_rfl, le_rfl⟩
  | c :: p => by
    obtain ⟨h1, h2⟩ := bnd_nonneg p
    simp only [bnd]; constructor <;> positivity

theorem odd_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 16) : ∀ p : List ℤ, |odd p y| ≤ (bnd p).1 * y
  | [] => by simp [odd, ev, bnd]
  | c :: p => by
    have ih := odd_le h0 h1 p
    have b0 : (0 : ℝ) ≤ (bnd p).1 := by exact_mod_cast (bnd_nonneg p).1
    have h2 : y ^ 2 ≤ 1 / 256 := by nlinarith only [h0, h1]
    rw [odd_cons]; simp only [bnd]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg y)]
    have h3 := mul_le_mul h2 ih (abs_nonneg _) (by norm_num)
    linarith only [h3]

theorem odd_lip {y z : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ z) (h2 : z ≤ 1 / 16) : ∀ p : List ℤ,
    |odd p z - odd p y| ≤ (bnd p).2 * (z - y)
  | [] => by simp [odd, ev, bnd]
  | c :: p => by
    have ih := odd_lip h0 h1 h2 p
    have ib := odd_le h0 (h1.trans h2) p
    have b0 : (0 : ℝ) ≤ (bnd p).1 := by exact_mod_cast (bnd_nonneg p).1
    have hd : 0 ≤ z - y := by linarith only [h1]
    have z2 : z ^ 2 ≤ 1 / 256 := by nlinarith only [h0, h1, h2]
    have e : odd (c :: p) z - odd (c :: p) y = c * (z - y) + (z ^ 2 * (odd p z - odd p y) + (z - y) * ((z + y) * odd p y)) := by
      rw [odd_cons, odd_cons]; ring
    rw [e]; simp only [bnd]; push_cast
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul (z - y), abs_mul (z + y), abs_of_nonneg hd, abs_of_nonneg (sq_nonneg z),
      abs_of_nonneg (by linarith only [h0, h1] : 0 ≤ z + y)]
    have k1 := mul_le_mul z2 ih (abs_nonneg _) (by norm_num)
    have k2 : (z + y) * |odd p y| ≤ 1 / 8 * ((bnd p).1 * (1 / 16)) := by
      refine mul_le_mul (by linarith only [h1, h2]) (ib.trans ?_) (abs_nonneg _) (by norm_num)
      exact mul_le_mul_of_nonneg_left (h1.trans h2) b0
    have k3 := mul_le_mul_of_nonneg_left k2 hd
    linarith only [k1, k3]

/-- The checks of `p`: the first coefficient dominates the slope, which is below `2^D`. -/
def phOK (D : ℕ) : List ℤ → Bool
  | [] => false
  | c :: p => decide (((bnd p).2 + 2 * (bnd p).1) / 256 ≤ |(c : ℚ)|) && decide ((bnd (c :: p)).2 ≤ 2 ^ D)

theorem inv_sub {x x' : ℝ} (h0 : 16 ≤ x) (h : x ≤ x') :
    0 ≤ 1 / x' ∧ 1 / x' ≤ 1 / x ∧ 1 / x ≤ 1 / 16 ∧ 1 / x - 1 / x' ≤ (x' - x) / 256 := by
  have hx : 0 < x := by linarith only [h0]
  have hx' : 0 < x' := hx.trans_le h
  refine ⟨by positivity, one_div_le_one_div_of_le hx h, one_div_le_one_div_of_le (by norm_num) h0, ?_⟩
  rw [div_sub_div _ _ hx.ne' hx'.ne', one_mul, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (256 : ℝ) ≤ x * x' := by nlinarith only [h0, h]
  exact mul_le_mul_of_nonneg_left this (by linarith only [h])

theorem ph_lip {D : ℕ} {p : List ℤ} (h : phOK D p = true) {x x' : ℝ} (h0 : 16 ≤ x) (hx : x ≤ x') :
    |ph D p x' - ph D p x| ≤ (x' - x) / 256 := by
  cases p with
  | nil => simp [phOK] at h
  | cons c p =>
    simp only [phOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i0, i1, i2, i3⟩ := inv_sub h0 hx
    have hK : (((bnd (c :: p)).2 : ℚ) : ℝ) ≤ 2 ^ D := by exact_mod_cast h.2
    have k := odd_lip i0 i1 i2 (c :: p)
    have hD : (0 : ℝ) < 2 ^ D := by positivity
    rw [ph, ph, ← sub_div, abs_div, abs_of_pos hD, abs_sub_comm, div_le_iff₀ hD]
    refine k.trans ?_
    have := mul_le_mul hK i3 (by linarith only [i1]) hD.le
    linarith only [this]

/-- `φ` is monotone: it decreases if its first coefficient is positive, and increases if it is negative. -/
theorem ph_mono {D : ℕ} {c : ℤ} {p : List ℤ} (h : phOK D (c :: p) = true) {x x' : ℝ} (h0 : 16 ≤ x) (hx : x ≤ x') :
    (0 ≤ c → ph D (c :: p) x' ≤ ph D (c :: p) x) ∧ (c ≤ 0 → ph D (c :: p) x ≤ ph D (c :: p) x') := by
  simp only [phOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i0, i1, i2, -⟩ := inv_sub h0 hx
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  -- the terms after the first
  have hK : (((bnd p).2 : ℝ) + 2 * (bnd p).1) / 256 ≤ |(c : ℝ)| := by exact_mod_cast h.1
  have k := odd_lip i0 i1 i2 (0 :: p)
  rw [odd_cons, odd_cons] at k
  simp only [bnd, Int.cast_zero, abs_zero, zero_add, zero_mul] at k
  push_cast at k
  have hd : 0 ≤ 1 / x - 1 / x' := by linarith only [i1]
  have k' := abs_le.1 (k.trans (mul_le_mul_of_nonneg_right hK hd))
  simp only [ph, odd_cons]
  constructor <;> intro hc <;> refine div_le_div_of_nonneg_right ?_ hD.le
  · have : (0 : ℝ) ≤ c := by exact_mod_cast hc
    rw [abs_of_nonneg this] at k'; linarith only [k'.1]
  · have : (c : ℝ) ≤ 0 := by exact_mod_cast hc
    rw [abs_of_nonpos this] at k'; linarith only [k'.2]

/-! ## In balls -/

/-- `p(t)`. -/
def evB (Q : ℕ) (T : B) : List ℤ → B
  | [] => ofZ Q 0
  | c :: p => forceB (mulB Q T (evB Q T p)) fun V => forceB (lin 1 1 1 (ofZ Q c) V) id

theorem evB_ok {Q : ℕ} {T : B} {t : ℝ} (h : In Q T t) : ∀ p : List ℤ, In Q (evB Q T p) (ev p t)
  | [] => by simpa [evB, ev] using ofZ_ok (P := Q) 0
  | c :: p => by
    have := lin_ok (ofZ_ok (P := Q) c) (mulB_ok h (evB_ok h p)) 1 1 one_pos
    simp only [evB, forceB_eq, id, ev]
    convert this using 1; push_cast; ring

/-- `φ(X/2^Q)`. -/
def phB (Q D : ℕ) (p : List ℤ) (X : ℕ) : B :=
  forceB (ofQ Q ((2 ^ Q : ℕ) : ℤ) X) fun Y => forceB (mulB Q Y Y) fun T => forceB (evB Q T p) fun V =>
    forceB (mulB Q Y V) fun V => forceB (lin 1 0 (2 ^ D) V V) id

theorem phB_ok {Q D : ℕ} (p : List ℤ) {X : ℕ} (hX : 0 < X) : In Q (phB Q D p X) (ph D p ((X : ℝ) / 2 ^ Q)) := by
  have h1 := ofQ_ok (P := Q) ((2 ^ Q : ℕ) : ℤ) hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have e : (((2 ^ Q : ℕ) : ℤ) : ℝ) / (X : ℝ) = 1 / ((X : ℝ) / 2 ^ Q) := by push_cast; field_simp
  rw [e] at h1
  have h2 := mulB_ok h1 h1
  rw [← sq] at h2
  have h3 := mulB_ok h1 (evB_ok h2 p)
  have h4 := lin_ok h3 h3 1 0 (Nat.two_pow_pos D)
  simp only [phB, forceB_eq, id]
  convert h4 using 1
  rw [ph, odd]; push_cast; ring

/-! ## The blocks -/

/-- `x + φ(x) = z/2^Q` solved by `i` steps of the fixed point iteration from `X`. -/
def solve (Q D : ℕ) (p : List ℤ) (z : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | i + 1, X => forceN (((z : ℤ) - (phB Q D p X).m).toNat) fun X => solve Q D p z i X

/-- An end of a block at `z = z_k`, `E` the error of `z`: an interval, in `2^-Q`, that holds `φ` of every number that
is within `H/2^Q` of the solution. -/
def endB (Q D : ℕ) (p : List ℤ) (it z E H : ℕ) (K : ℤ → ℤ → Bool) : Bool :=
  forceN (solve Q D p z it z) fun X => Nat.ble (18 * 2 ^ Q) X && forceB (phB Q D p X) fun F =>
    forceN (((X : ℤ) + F.m - z).natAbs + F.r + E + H) fun s =>
      Nat.ble s (2 ^ Q) && forceN (s / 128 + 1) fun t => forceZ (F.m - F.r - t) fun l => forceZ (F.m + F.r + t) fun h => K l h

/-- The check of the `n` zeros from `k` on, `A` an integer within 1 of `2^Q·τ/4`. -/
def blockOK (Q D : ℕ) (p : List ℤ) (it A o m H k n : ℕ) : Bool :=
  forceN (4 * (k + n) + o) fun E => forceN ((4 * k + o) * A) fun z =>
    Nat.ble 1 n && endB Q D p it z E H fun l1 h1 => endB Q D p it (z + 4 * (n - 1) * A) E H fun l2 h2 =>
      forceZ (min l1 l2 - H - E) fun L => forceN (max h1 h2 + H + E - L).toNat fun w =>
        forceN (2 ^ m) fun M => forceN ((z - L) % (M : ℤ)).toNat fun b => forceN (4 * A % M) fun a => miss 400 M a b n w

theorem endB_spec {Q D : ℕ} {p : List ℤ} {it z E H : ℕ} {K : ℤ → ℤ → Bool} (h : endB Q D p it z E H K = true) :
    ∃ (X : ℝ) (l u : ℤ) (s : ℝ), 18 ≤ X ∧ K l u = true ∧ 0 ≤ s ∧ s ≤ 1 ∧ E + H ≤ s * 2 ^ Q ∧
      |2 ^ Q * (X + ph D p X) - z| + E + H ≤ s * 2 ^ Q ∧ l ≤ 2 ^ Q * (ph D p X - s / 128) ∧ 2 ^ Q * (ph D p X + s / 128) ≤ u := by
  simp only [endB, forceN_eq, forceB_eq, forceZ_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  generalize solve Q D p z it z = X at h1 h2 h3
  have hX : 0 < X := (Nat.mul_pos (by norm_num) (Nat.two_pow_pos _)).trans_le h1
  have hF := phB_ok (Q := Q) (D := D) p hX
  generalize phB Q D p X = F at h2 h3 hF
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  set s := ((X : ℤ) + F.m - z).natAbs + F.r + E + H with hs
  have es : (s : ℝ) = |(X : ℝ) + F.m - z| + F.r + E + H := by
    rw [hs]; push_cast; rw [Nat.cast_natAbs]; push_cast; ring
  have h1' : (18 : ℝ) * 2 ^ Q ≤ X := by exact_mod_cast h1
  have h2' : (s : ℝ) ≤ 2 ^ Q := by exact_mod_cast h2
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
  have a0 := abs_nonneg ((X : ℝ) + F.m - z)
  have hF' : |2 ^ Q * ph D p ((X : ℝ) / 2 ^ Q) - F.m| ≤ F.r := hF
  have ez : (s : ℝ) / 2 ^ Q * 2 ^ Q = s := div_mul_cancel₀ _ hQ.ne'
  clear_value s
  have hd : (s : ℝ) / 128 ≤ ((s / 128 + 1 : ℕ) : ℝ) := by
    have := nat_div_err (by norm_num : 0 < 128) s
    rw [Nat.cast_add, Nat.cast_one]; exact this
  generalize s / 128 + 1 = t at h3 hd
  have eX : 2 ^ Q * ((X : ℝ) / 2 ^ Q) = X := mul_div_cancel₀ _ hQ.ne'
  refine ⟨(X : ℝ) / 2 ^ Q, _, _, (s : ℝ) / 2 ^ Q, ?_, h3, by positivity, (div_le_one hQ).2 h2', ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hQ]; exact h1'
  · rw [ez, es]; linarith only [a0, hr]
  · rw [ez, es, mul_add, eX]
    have := abs_add_le ((X : ℝ) + F.m - z) (2 ^ Q * ph D p ((X : ℝ) / 2 ^ Q) - F.m)
    rw [show (X : ℝ) + F.m - z + (2 ^ Q * ph D p ((X : ℝ) / 2 ^ Q) - F.m) = X + 2 ^ Q * ph D p ((X : ℝ) / 2 ^ Q) - z by ring] at this
    linarith only [this, hF']
  · push_cast; rw [mul_sub, mul_div_assoc', mul_comm _ ((s : ℝ) / 2 ^ Q), ez]; linarith only [(abs_le.1 hF').1, hd]
  · push_cast; rw [mul_add, mul_div_assoc', mul_comm _ ((s : ℝ) / 2 ^ Q), ez]; linarith only [(abs_le.1 hF').2, hd]

/-- **No number near a zero of the block.** -/
theorem block_spec {Q D : ℕ} {c : ℤ} {p : List ℤ} (hp : phOK D (c :: p) = true) {it A o m H k₀ n : ℕ}
    (h : blockOK Q D (c :: p) it A o m H k₀ n = true) {τ : ℝ} (hτ : |2 ^ Q * (τ / 4) - A| ≤ 1) {x : ℝ} (hx : 16 ≤ x)
    {j : ℤ} (hj : 2 ^ Q * x = j * 2 ^ m) {k : ℕ} (h1 : k₀ ≤ k) (h2 : k < k₀ + n) :
    H / 2 ^ Q ≤ |x + ph D (c :: p) x - (4 * k + o) * (τ / 4)| := by
  simp only [blockOK, forceN_eq, forceZ_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨X1, l1, u1, s1, r1, h, s10, s11, e1, d1, a1, b1⟩ := endB_spec h
  obtain ⟨X2, l2, u2, s2, r2, h, s20, s21, e2, d2, a2, b2⟩ := endB_spec h
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  by_contra hlt
  rw [not_le, lt_div_iff₀ hQ] at hlt
  set φ := ph D (c :: p) with hφ
  set E := 4 * (k₀ + n) + o with hE
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  -- the zeros by the integer `A`
  have zerr : ∀ i : ℕ, i < k₀ + n → |2 ^ Q * ((4 * i + o) * (τ / 4)) - (4 * i + o) * A| ≤ E := fun i hi => by
    have hc : (0 : ℝ) ≤ 4 * i + o := by positivity
    rw [show 2 ^ Q * ((4 * (i : ℝ) + o) * (τ / 4)) - (4 * i + o) * A = (4 * i + o) * (2 ^ Q * (τ / 4) - A) by ring, abs_mul,
      abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left hτ hc).trans ?_
    rw [mul_one]; exact_mod_cast (by omega : 4 * i + o ≤ E)
  have hk := zerr k h2
  -- `x` between the ends
  have hl : ∀ {a b : ℝ}, 16 ≤ a → a ≤ b → |φ b - φ a| ≤ (b - a) / 256 := fun ha hab => ph_lip hp ha hab
  have hlt' : |2 ^ Q * (x + φ x) - 2 ^ Q * ((4 * k + o) * (τ / 4))| < H := by
    rw [← mul_sub, abs_mul, abs_of_pos hQ, mul_comm]; exact hlt
  have hkA : ((4 * k₀ + o : ℕ) : ℝ) * A ≤ (4 * k + o) * A ∧
      (4 * (k : ℝ) + o) * A ≤ (((4 * k₀ + o) * A + 4 * (n - 1) * A : ℕ) : ℝ) := by
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hA0; exact_mod_cast (by omega : 4 * k₀ + o ≤ 4 * k + o)
    · rw [← add_mul, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ hA0; exact_mod_cast (by omega : 4 * k + o ≤ 4 * k₀ + o + 4 * (n - 1))
  have lo1 : X1 - 2 * s1 ≤ x := by
    by_contra hc
    rw [not_le] at hc
    have hxX : x ≤ X1 := by linarith only [hc, s10]
    have k1 := (abs_le.1 (hl hx hxX)).1
    have k2 : 2 ^ Q * (x + φ x) ≥ 2 ^ Q * (X1 + φ X1) - s1 * 2 ^ Q := by
      push_cast at d1 hkA
      linarith only [(abs_lt.1 hlt').1, (abs_le.1 hk).1, neg_abs_le (2 ^ Q * (X1 + φ X1) - (4 * k₀ + o) * A), d1, hkA.1,
        le_abs_self (2 ^ Q * (X1 + φ X1) - (4 * k₀ + o) * A)]
    have k3 : X1 + φ X1 - s1 ≤ x + φ x := le_of_mul_le_mul_left (by linarith only [k2]) hQ
    linarith only [k1, k3, hc, s10]
  have hi1 : x ≤ X2 + 2 * s2 := by
    by_contra hc
    rw [not_le] at hc
    have hxX : X2 ≤ x := by linarith only [hc, s20]
    have k1 := (abs_le.1 (hl (by linarith only [r2]) hxX)).1
    have k2 : 2 ^ Q * (x + φ x) ≤ 2 ^ Q * (X2 + φ X2) + s2 * 2 ^ Q := by
      have := neg_abs_le (2 ^ Q * (X2 + φ X2) - (((4 * k₀ + o) * A + 4 * (n - 1) * A : ℕ) : ℝ))
      linarith only [(abs_lt.1 hlt').2, (abs_le.1 hk).2, this, d2, hkA.2]
    have k3 : x + φ x ≤ X2 + φ X2 + s2 := le_of_mul_le_mul_left (by linarith only [k2]) hQ
    linarith only [k1, k3, hc, s20]
  -- `φ x` between the bounds
  have near : ∀ {X s : ℝ}, 18 ≤ X → 0 ≤ s → |x - X| ≤ 2 * s → |φ x - φ X| ≤ s / 128 := by
    intro X s hX hs hd
    rcases le_total x X with hc | hc
    · have := hl hx hc; rw [abs_sub_comm] at this
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hc])] at hd; linarith only [this, hd, hs]
    · have := hl (by linarith only [hX]) hc
      rw [abs_of_nonneg (by linarith only [hc])] at hd; linarith only [this, hd, hs]
  have m1 : ((min l1 l2 : ℤ) : ℝ) ≤ l1 := by exact_mod_cast min_le_left l1 l2
  have m2 : ((min l1 l2 : ℤ) : ℝ) ≤ l2 := by exact_mod_cast min_le_right l1 l2
  have M1 : (u1 : ℝ) ≤ ((max u1 u2 : ℤ) : ℝ) := by exact_mod_cast le_max_left u1 u2
  have M2 : (u2 : ℝ) ≤ ((max u1 u2 : ℤ) : ℝ) := by exact_mod_cast le_max_right u1 u2
  have key : ((min l1 l2 : ℤ) : ℝ) ≤ 2 ^ Q * φ x ∧ 2 ^ Q * φ x ≤ ((max u1 u2 : ℤ) : ℝ) := by
    have fin : ∀ {X s : ℝ} {l u : ℤ}, (l : ℝ) ≤ 2 ^ Q * (φ X - s / 128) → 2 ^ Q * (φ X + s / 128) ≤ u → |φ x - φ X| ≤ s / 128 →
        (l : ℝ) ≤ 2 ^ Q * φ x ∧ 2 ^ Q * φ x ≤ u := fun ha hb hc => by
      obtain ⟨c1, c2⟩ := abs_le.1 hc
      exact ⟨ha.trans (mul_le_mul_of_nonneg_left (by linarith only [c1]) hQ.le),
        (mul_le_mul_of_nonneg_left (by linarith only [c2]) hQ.le).trans hb⟩
    by_cases c1 : x ≤ X1
    · obtain ⟨g1, g2⟩ := fin a1 b1 (near r1 s10 (by rw [abs_le]; constructor <;> linarith only [c1, lo1, s10]))
      exact ⟨m1.trans g1, g2.trans M1⟩
    by_cases c2 : X2 ≤ x
    · obtain ⟨g1, g2⟩ := fin a2 b2 (near r2 s20 (by rw [abs_le]; constructor <;> linarith only [c2, hi1, s20]))
      exact ⟨m2.trans g1, g2.trans M2⟩
    rw [not_le] at c1 c2
    have g1 := ph_mono hp (by linarith only [r1]) c1.le
    have g2 := ph_mono hp hx c2.le
    have q1 := mul_nonneg hQ.le s10
    have q2 := mul_nonneg hQ.le s20
    rcases le_total 0 c with hc | hc
    · have v1 := mul_le_mul_of_nonneg_left (g1.1 hc) hQ.le
      have v2 := mul_le_mul_of_nonneg_left (g2.1 hc) hQ.le
      exact ⟨by linarith only [v2, a2, m2, q2], by linarith only [v1, b1, M1, q1]⟩
    · have v1 := mul_le_mul_of_nonneg_left (g1.2 hc) hQ.le
      have v2 := mul_le_mul_of_nonneg_left (g2.2 hc) hQ.le
      exact ⟨by linarith only [v1, a1, m1, q1], by linarith only [v2, b2, M2, q2]⟩
  -- the residue
  obtain ⟨i, rfl⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
  set L := min l1 l2 - H - E with hL
  set U := max u1 u2 + H + E with hU
  have hM : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  set v : ℤ := ((4 * (k₀ + i) + o) * A : ℕ) - j * ((2 ^ m : ℕ) : ℤ) - L with hv
  have v1 : 0 ≤ v ∧ v < U - L := by
    have hr : ((((4 * (k₀ + i) + o) * A : ℕ) - j * ((2 ^ m : ℕ) : ℤ) : ℤ) : ℝ) = (4 * ((k₀ + i : ℕ) : ℝ) + o) * A - 2 ^ Q * x := by
      rw [hj]; push_cast; ring
    obtain ⟨t1, t2⟩ := abs_lt.1 hlt'
    obtain ⟨t3, t4⟩ := abs_le.1 hk
    have w1 : ((L : ℤ) : ℝ) < ((((4 * (k₀ + i) + o) * A : ℕ) - j * ((2 ^ m : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [hr, hL]; push_cast at key ⊢; push_cast at t1 t2 t3 t4; linarith only [t1, t4, t3, t2, key.1]
    have w2 : ((((4 * (k₀ + i) + o) * A : ℕ) - j * ((2 ^ m : ℕ) : ℤ) : ℤ) : ℝ) < ((U : ℤ) : ℝ) := by
      rw [hr, hU]; push_cast at key ⊢; push_cast at t1 t2 t3 t4; linarith only [t1, t4, t3, t2, key.2]
    have w1' := Int.cast_lt.1 w1
    have w2' := Int.cast_lt.1 w2
    exact ⟨by rw [hv]; linarith only [w1'], by rw [hv]; linarith only [w2']⟩
  have hw := miss_spec h i (by omega)
  have e : ((4 * A % 2 ^ m * i + (((((4 * k₀ + o) * A : ℕ) : ℤ) - L) % ((2 ^ m : ℕ) : ℤ)).toNat) % 2 ^ m : ℕ) = (v % ((2 ^ m : ℕ) : ℤ)).toNat := by
    have hM' : (0 : ℤ) < 2 ^ m := by positivity
    zify
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne'), Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne')]
    rw [hv]
    push_cast
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.mul_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.add_emod,
      show ((4 * ((k₀ : ℤ) + i) + o) * A - j * 2 ^ m - L) = (4 * A * i + ((4 * k₀ + o) * A - L)) - 2 ^ m * j by ring,
      Int.sub_mul_emod_self_left]
  rw [e] at hw
  have hvm : v % ((2 ^ m : ℕ) : ℤ) ≤ v := by
    have q1 := Int.emod_add_mul_ediv v ((2 ^ m : ℕ) : ℤ)
    have q2 := mul_nonneg hM.le (Int.ediv_nonneg v1.1 hM.le)
    linarith only [q1, q2]
  omega

end Mathri.Special.BesselJ
