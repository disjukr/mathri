/-
How near the numbers `x = j·M/2^Q` come to the solutions of `x ± φ(x) = z₀ + k·τ`, for blocks of consecutive `k`, faster
than `Mathri.Special.BesselJ.Phase` for the many blocks of binary64: `φ` is replaced on a block by its secant, whose
slope goes into the step of the descent (`Mathri.Special.Window.miss`), and one end of a block is the start of the next.

All numbers are natural, in units of `2^-Q`. The coefficients `p` of `φ(x) = y·(p₀ - y²·(p₁ - y²·(p₂ - …)))`,
`y = 1/x`, are too: they alternate in sign.

* `pOK`: the checks of `p`; `phiN`, `phiN_ok`: `φ` within `256` units;
* `blocks`, `blocks_spec`: for `k₀ ≤ k < k₀ + Σ n` none of the numbers `x ≥ 2^e` is within `H` units.
-/
module

public import Mathri.Special.Real.Window
public import Mathri.Special.BesselJ.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselJ.Blocks

open Mathri.Poly Mathri.Special.Window Mathri.Special.BesselJ

/-! ## The phase -/

/-- `p₀ - t·(p₁ - t·(p₂ - …))`. -/
def alt : List ℕ → ℝ → ℝ
  | [], _ => 0
  | c :: p, t => c - t * alt p t

/-- The coefficients with their signs. -/
def altZ : List ℕ → List ℤ
  | [] => []
  | c :: p => (c : ℤ) :: (altZ p).map (- ·)

theorem ev_neg (t : ℝ) : ∀ p : List ℤ, ev (p.map (- ·)) t = -ev p t
  | [] => by simp [ev]
  | c :: p => by simp only [List.map_cons, ev, ev_neg t p]; push_cast; ring

theorem ev_altZ (t : ℝ) : ∀ p : List ℕ, ev (altZ p) t = alt p t
  | [] => by simp [altZ, alt, ev]
  | c :: p => by simp only [altZ, ev, ev_neg, ev_altZ t p, alt]; push_cast; ring

/-- The coefficients are at most `2^15` and do not grow too fast. -/
def coefB (Q : ℕ) : List ℕ → Bool
  | [] => true
  | c :: p => Nat.ble c (2 ^ (Q + 15)) && Nat.ble (p.headD 0) (256 * c) && coefB Q p

/-- The checks of the coefficients: the first three, whose rounding errors count, are at most `64`. -/
def coefOK (Q : ℕ) (p : List ℕ) : Bool :=
  coefB Q p && Nat.ble (p.headD 0) (2 ^ (Q + 6)) && Nat.ble (p.tail.headD 0) (2 ^ (Q + 6)) && Nat.ble (p.tail.tail.headD 0) (2 ^ (Q + 6))

theorem coefOK_B {Q : ℕ} {p : List ℕ} (h : coefOK Q p = true) : coefB Q p = true := by
  simp only [coefOK, Bool.and_eq_true] at h; exact h.1.1.1

theorem alt_bd {Q : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 256) : ∀ {p : List ℕ}, coefB Q p = true →
    0 ≤ alt p t ∧ alt p t ≤ p.headD 0 ∧ (p.headD 0 : ℝ) ≤ 2 ^ (Q + 15)
  | [], _ => by simp [alt]
  | c :: p, h => by
    simp only [coefB, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨i0, i1, -⟩ := alt_bd h0 h1 h.2
    have k1 : (p.headD 0 : ℝ) ≤ 256 * c := by exact_mod_cast h.1.2
    have k2 : (c : ℝ) ≤ 2 ^ (Q + 15) := by exact_mod_cast h.1.1
    have k3 := mul_le_mul h1 (i1.trans k1) i0 (by norm_num)
    have k4 := mul_nonneg h0 i0
    simp only [alt, List.headD_cons]
    exact ⟨by linarith only [k3], by linarith only [k4], k2⟩

/-- `p₀ - T·(p₁ - …)/2^Q`, rounded. -/
def altN (Q T : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: p => forceN (altN Q T p) fun v => c - Nat.shiftRight (T * v) Q

theorem shr_real (a Q : ℕ) : (a : ℝ) / 2 ^ Q - 1 ≤ (Nat.shiftRight a Q : ℕ) ∧ ((Nat.shiftRight a Q : ℕ) : ℝ) ≤ a / 2 ^ Q := by
  have e : Nat.shiftRight a Q = a / 2 ^ Q := Nat.shiftRight_eq_div_pow a Q
  rw [e]
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  have h3 := Nat.div_add_mod a (2 ^ Q)
  have h4 : ((a % 2 ^ Q : ℕ) : ℝ) ≤ 2 ^ Q := by exact_mod_cast (Nat.mod_lt a (Nat.two_pow_pos Q)).le
  have h5 : (2 : ℝ) ^ Q * ((a / 2 ^ Q : ℕ) : ℝ) + ((a % 2 ^ Q : ℕ) : ℝ) = a := by exact_mod_cast h3
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ h2]; linarith only [h4, h5]
  · rw [le_div_iff₀ h2]; have := (Nat.cast_nonneg (a % 2 ^ Q) : (0 : ℝ) ≤ _); linarith only [h5, this]

theorem altN_step {Q T : ℕ} {t : ℝ} (hT0 : (T : ℝ) ≤ 2 ^ Q * t) (hT : 2 ^ Q * t ≤ T + 2) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 256)
    {c : ℕ} {p : List ℕ} (h : p.headD 0 ≤ 256 * c) {B E : ℝ} (hB : ((p.headD 0 : ℕ) : ℝ) ≤ 2 ^ Q * B)
    (i1 : |(altN Q T p : ℝ) - alt p t| ≤ E) (i2 : altN Q T p ≤ p.headD 0) :
    |(altN Q T (c :: p) : ℝ) - alt (c :: p) t| ≤ E / 256 + 2 * B + 1 ∧ altN Q T (c :: p) ≤ c := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  simp only [altN, forceN_eq]
  generalize altN Q T p = v at i1 i2
  obtain ⟨s1, s2⟩ := shr_real (T * v) Q
  have hv : (v : ℝ) ≤ p.headD 0 := by exact_mod_cast i2
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have k1 : (p.headD 0 : ℝ) ≤ 256 * c := by exact_mod_cast h
  have hT1 : (T : ℝ) * v / 2 ^ Q ≤ t * v := by
    rw [div_le_iff₀ hQ]; have := mul_le_mul_of_nonneg_right hT0 hv0; linarith only [this]
  have hT2 : t * v - 2 * B ≤ (T : ℝ) * v / 2 ^ Q := by
    rw [le_div_iff₀ hQ]
    have g1 := mul_le_mul_of_nonneg_right hT hv0
    have g2 := hv.trans hB
    linarith only [g1, g2]
  push_cast at s1 s2
  have hsub : Nat.shiftRight (T * v) Q ≤ c := by
    have : ((Nat.shiftRight (T * v) Q : ℕ) : ℝ) ≤ c := by
      have g3 := mul_le_mul h1 (hv.trans k1) hv0 (by norm_num)
      linarith only [s2, hT1, g3]
    exact_mod_cast this
  refine ⟨?_, Nat.sub_le _ _⟩
  rw [Nat.cast_sub hsub]
  simp only [alt]
  have g4 : |t * (v - alt p t)| ≤ 1 / 256 * E := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul h1 i1 (abs_nonneg _) (by norm_num)
  obtain ⟨g5, g6⟩ := abs_le.1 g4
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg (p.headD 0)).trans hB) hQ
  rw [abs_le]; constructor <;> linarith only [s1, s2, hT1, hT2, g5, g6, B0]

theorem altN_gen {Q T : ℕ} {t : ℝ} (hT0 : (T : ℝ) ≤ 2 ^ Q * t) (hT : 2 ^ Q * t ≤ T + 2) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 256) :
    ∀ {p : List ℕ}, coefB Q p = true → |(altN Q T p : ℝ) - alt p t| ≤ 65900 ∧ altN Q T p ≤ p.headD 0
  | [], _ => by simp [altN, alt]
  | c :: p, h => by
    simp only [coefB, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨i1, i2⟩ := altN_gen hT0 hT h0 h1 h.2
    have a := (alt_bd h0 h1 h.2).2.2
    obtain ⟨k1, k2⟩ := altN_step hT0 hT h0 h1 h.1.2 (B := 2 ^ 15) (by rwa [← pow_add]) i1 i2
    exact ⟨k1.trans (by norm_num), k2⟩

theorem altN_ok {Q T : ℕ} {t : ℝ} (hT0 : (T : ℝ) ≤ 2 ^ Q * t) (hT : 2 ^ Q * t ≤ T + 2) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 256)
    {p : List ℕ} (h : coefOK Q p = true) : |(altN Q T p : ℝ) - alt p t| ≤ 140 := by
  simp only [coefOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hb, -⟩, h2⟩, h3⟩ := h
  have six : ∀ {n : ℕ}, n ≤ 2 ^ (Q + 6) → (n : ℝ) ≤ 2 ^ Q * 64 := fun {n} hn => by
    have : (n : ℝ) ≤ 2 ^ (Q + 6) := by exact_mod_cast hn
    refine this.trans (le_of_eq ?_); rw [pow_add]; norm_num
  match p, hb, h2, h3 with
  | [], _, _, _ => simp [altN, alt]
  | [c], hb, h2, h3 =>
    simp only [coefB, Bool.and_eq_true, Nat.ble_eq] at hb
    refine (altN_step hT0 hT h0 h1 (p := []) (c := c) hb.1.2 (B := 64) (E := 0) (six h2) (by simp [altN, alt]) (by simp [altN])).1.trans (by norm_num)
  | c :: d :: p, hb, h2, h3 =>
    simp only [coefB, Bool.and_eq_true, Nat.ble_eq] at hb
    obtain ⟨⟨-, hc⟩, ⟨-, hd⟩, hp⟩ := hb
    obtain ⟨i1, i2⟩ := altN_gen hT0 hT h0 h1 hp
    obtain ⟨j1, j2⟩ := altN_step hT0 hT h0 h1 hd (B := 64) (six h3) i1 i2
    exact (altN_step hT0 hT h0 h1 (p := d :: p) hc (B := 64) (six h2) j1 j2).1.trans (by norm_num)

/-- `φ(X/2^Q)`, `QQ = 2^(2Q)`. -/
def phiN (Q QQ : ℕ) (p : List ℕ) (X : ℕ) : ℕ :=
  forceN (QQ / X) fun y => forceN (Nat.shiftRight (y * y) Q) fun t => forceN (altN Q t p) fun v => Nat.shiftRight (y * v) Q

/-- `φ`, in units. -/
noncomputable def phi (p : List ℕ) (x : ℝ) : ℝ := 1 / x * alt p ((1 / x) ^ 2)

theorem phiN_ok {Q : ℕ} {p : List ℕ} (hp : coefOK Q p = true) {X : ℕ} (hX : 16 * 2 ^ Q ≤ X) :
    |(phiN Q (2 ^ (2 * Q)) p X : ℝ) - phi p ((X : ℝ) / 2 ^ Q)| ≤ 256 := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hX' : (16 : ℝ) * 2 ^ Q ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX'
  simp only [phiN, forceN_eq, phi]
  set y := 1 / ((X : ℝ) / 2 ^ Q) with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 / 16 := by
    rw [hy]; refine one_div_le_one_div_of_le (by norm_num) ?_; rw [le_div_iff₀ hQ]; exact hX'
  -- `y`
  obtain ⟨c1, c2⟩ : ((2 ^ (2 * Q) / X : ℕ) : ℝ) ≤ 2 ^ Q * y ∧ 2 ^ Q * y ≤ ((2 ^ (2 * Q) / X : ℕ) : ℝ) + 1 := by
    have e : 2 ^ Q * y = 2 ^ (2 * Q) / X := by rw [hy]; field_simp; ring
    have h3 := Nat.div_add_mod (2 ^ (2 * Q)) X
    have h4 : ((2 ^ (2 * Q) % X : ℕ) : ℝ) ≤ X := by
      exact_mod_cast (Nat.mod_lt _ (by exact_mod_cast hX0)).le
    have h5 : (X : ℝ) * ((2 ^ (2 * Q) / X : ℕ) : ℝ) + ((2 ^ (2 * Q) % X : ℕ) : ℝ) = 2 ^ (2 * Q) := by exact_mod_cast h3
    have h6 := (Nat.cast_nonneg (2 ^ (2 * Q) % X) : (0 : ℝ) ≤ _)
    rw [e]
    constructor
    · rw [le_div_iff₀ hX0]; linarith only [h5, h6]
    · rw [div_le_iff₀ hX0]; linarith only [h5, h4]
  generalize 2 ^ (2 * Q) / X = Y at c1 c2
  have Y0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  -- `y²`
  obtain ⟨s1, s2⟩ := shr_real (Y * Y) Q
  push_cast at s1 s2
  have t1 : ((Nat.shiftRight (Y * Y) Q : ℕ) : ℝ) ≤ 2 ^ Q * y ^ 2 := by
    refine s2.trans ?_
    rw [div_le_iff₀ hQ]
    have := mul_le_mul c1 c1 Y0 (by positivity)
    linarith only [this]
  have t2 : 2 ^ Q * y ^ 2 ≤ ((Nat.shiftRight (Y * Y) Q : ℕ) : ℝ) + 2 := by
    have g : (2 : ℝ) ^ Q * y ^ 2 ≤ Y * Y / 2 ^ Q + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hQ]
      have g1 : (2 ^ Q * y - 1 / 2) ^ 2 ≤ (Y + 1 / 2) ^ 2 + 0 := by
        rcases le_total (1 / 2) (2 ^ Q * y) with h | h
        · rw [add_zero]; exact pow_le_pow_left₀ (by linarith only [h]) (by linarith only [c2]) 2
        · have : 0 ≤ 2 ^ Q * y := by positivity
          nlinarith only [h, this, Y0]
      have g2 : 2 ^ Q * y ≤ Y + 1 := c2
      have g3 : (0 : ℝ) ≤ 2 ^ Q := hQ.le
      have g4 := mul_le_mul_of_nonneg_left y1 hQ.le
      nlinarith only [g1, g2, g4, c1, c2, Y0, hQ]
    linarith only [g, s1]
  have ht1 : y ^ 2 ≤ 1 / 256 := by nlinarith only [y0, y1]
  have a1 := altN_ok t1 t2 (sq_nonneg y) ht1 hp
  obtain ⟨b0, b1, -⟩ := alt_bd (sq_nonneg y) ht1 (coefOK_B hp)
  have b2 : (p.headD 0 : ℝ) ≤ 2 ^ (Q + 6) := by
    simp only [coefOK, Bool.and_eq_true, Nat.ble_eq] at hp; exact_mod_cast hp.1.1.2
  generalize altN Q (Nat.shiftRight (Y * Y) Q) p = v at a1
  obtain ⟨r1, r2⟩ := shr_real (Y * v) Q
  push_cast at r1 r2
  set w := alt p (y ^ 2)
  have w2 : w ≤ 2 ^ Q * 64 := by refine (b1.trans b2).trans (le_of_eq ?_); rw [pow_add]; norm_num
  obtain ⟨a2, a3⟩ := abs_le.1 a1
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  -- `Y·v/2^Q` against `y·w`
  have u1 : (Y : ℝ) * v / 2 ^ Q ≤ y * v := by
    rw [div_le_iff₀ hQ]; have := mul_le_mul_of_nonneg_right c1 v0; linarith only [this]
  have u2 : y * v - 65 - 140 / 2 ^ Q ≤ (Y : ℝ) * v / 2 ^ Q := by
    rw [le_div_iff₀ hQ, sub_mul, sub_mul, div_mul_cancel₀ _ hQ.ne']
    have := mul_le_mul_of_nonneg_right c2 v0
    linarith only [this, a3, w2, hQ]
  have u3 : (140 : ℝ) / 2 ^ Q ≤ 140 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have u4 : |y * (v - w)| ≤ 1 / 16 * 140 := by
    rw [abs_mul, abs_of_pos y0]; exact mul_le_mul y1 a1 (abs_nonneg _) (by norm_num)
  obtain ⟨a4, a5⟩ := abs_le.1 u4
  rw [abs_le]; constructor <;> linarith only [r1, r2, u1, u2, u3, a4, a5]

theorem phi_eq (p : List ℕ) (x : ℝ) : phi p x = odd (altZ p) (1 / x) := by rw [phi, odd, ev_altZ]

/-- The slope of `φ` for `x ≥ 2^e`. -/
theorem phi_lip {Q e : ℕ} {p : List ℕ} (hb : (bnd (altZ p)).2 ≤ 2 ^ Q) (he : 4 ≤ e) {x x' : ℝ} (h0 : 2 ^ e ≤ x) (h1 : 2 ^ e ≤ x') :
    |phi p x - phi p x'| ≤ 2 ^ Q * |x - x'| / 2 ^ (2 * e) := by
  wlog h : x ≤ x' generalizing x x'
  · rw [abs_sub_comm, abs_sub_comm x]; exact this h1 h0 (le_of_not_ge h)
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have x0 : 0 < x := lt_of_lt_of_le e0 h0
  have x1 : 0 < x' := lt_of_lt_of_le e0 h1
  have e16 : (16 : ℝ) ≤ 2 ^ e := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
  have k := odd_lip (by positivity : 0 ≤ 1 / x') (one_div_le_one_div_of_le x0 h)
    (one_div_le_one_div_of_le (by norm_num) (e16.trans h0)) (altZ p)
  rw [phi_eq, phi_eq]
  have hb' : (((bnd (altZ p)).2 : ℚ) : ℝ) ≤ 2 ^ Q := by exact_mod_cast hb
  have hd : 1 / x - 1 / x' = (x' - x) / (x * x') := by field_simp
  have hd0 : 0 ≤ 1 / x - 1 / x' := by rw [hd]; exact div_nonneg (by linarith only [h]) (by positivity)
  refine k.trans ((mul_le_mul_of_nonneg_right hb' hd0).trans ?_)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hd, abs_sub_comm, abs_of_nonneg (by linarith only [h])]
  refine div_le_div_of_nonneg_left (by linarith only [h]) (by positivity) ?_
  rw [two_mul, pow_add]; exact mul_le_mul h0 h1 e0.le x0.le

/-- `φ` against its secant between `a` and `b`, for `2^e ≤ a ≤ b`. -/
theorem phi_sec {Q e c : ℕ} {q : List ℕ} (hp : coefOK Q (c :: q) = true) (he : 4 ≤ e) {a b θ : ℝ} (ha : 2 ^ e ≤ a) (hab : a ≤ b)
    (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    |phi (c :: q) (a + θ * (b - a)) - ((1 - θ) * phi (c :: q) a + θ * phi (c :: q) b)| ≤
      c * (b - a) ^ 2 / (4 * 2 ^ (3 * e)) + (q.headD 0 : ℕ) / 2 ^ (3 * e) := by
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have hb : 2 ^ e ≤ b := ha.trans hab
  have a0 : 0 < a := lt_of_lt_of_le e0 ha
  have b0 : 0 < b := lt_of_lt_of_le e0 hb
  have hd : 0 ≤ b - a := by linarith only [hab]
  set ξ := a + θ * (b - a) with hξ
  have hx : 2 ^ e ≤ ξ := by rw [hξ]; linarith only [ha, mul_nonneg t0 hd]
  have x0 : 0 < ξ := lt_of_lt_of_le e0 hx
  have e16 : (16 : ℝ) ≤ 2 ^ e := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
  have hq : coefB Q q = true := by
    have := coefOK_B hp
    simp only [coefB, Bool.and_eq_true] at this; exact this.2
  have e3 : (2 : ℝ) ^ (3 * e) = 2 ^ e * 2 ^ e * 2 ^ e := by rw [← pow_add, ← pow_add]; congr 1; ring
  -- the terms after the first
  have rest : ∀ x : ℝ, 2 ^ e ≤ x → phi (c :: q) x = c * (1 / x) - (1 / x) ^ 3 * alt q ((1 / x) ^ 2) ∧
      0 ≤ (1 / x) ^ 3 * alt q ((1 / x) ^ 2) ∧ (1 / x) ^ 3 * alt q ((1 / x) ^ 2) ≤ (q.headD 0 : ℕ) / 2 ^ (3 * e) := fun x hx => by
    have x0 : 0 < x := lt_of_lt_of_le e0 hx
    have y0 : 0 < 1 / x := by positivity
    have y1 : 1 / x ≤ 1 / 2 ^ e := one_div_le_one_div_of_le e0 hx
    have y2 : 1 / x ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (e16.trans hx)
    obtain ⟨g0, g1, -⟩ := alt_bd (sq_nonneg (1 / x)) (by nlinarith only [y0, y2]) hq
    refine ⟨by simp only [phi, alt]; ring, by positivity, ?_⟩
    have g2 : (1 / x) ^ 3 ≤ 1 / 2 ^ (3 * e) := by
      refine (pow_le_pow_left₀ y0.le y1 3).trans (le_of_eq ?_); rw [e3]; field_simp
    refine (mul_le_mul g2 g1 g0 (by positivity)).trans (le_of_eq ?_); ring
  obtain ⟨p1, p2, p3⟩ := rest ξ hx
  obtain ⟨p4, p5, p6⟩ := rest a ha
  obtain ⟨p7, p8, p9⟩ := rest b hb
  rw [p1, p4, p7]
  set R0 := (1 / ξ) ^ 3 * alt q ((1 / ξ) ^ 2)
  set R1 := (1 / a) ^ 3 * alt q ((1 / a) ^ 2)
  set R2 := (1 / b) ^ 3 * alt q ((1 / b) ^ 2)
  set K : ℝ := (q.headD 0 : ℕ) / 2 ^ (3 * e)
  have s0 : 0 ≤ 1 - θ := by linarith only [t1]
  -- the first
  have f1 : (1 - θ) * (1 / a) + θ * (1 / b) - 1 / ξ = θ * (1 - θ) * (b - a) ^ 2 / (a * b * ξ) := by
    rw [hξ]; rw [hξ] at x0; field_simp; ring
  have f2 : 0 ≤ (1 - θ) * (1 / a) + θ * (1 / b) - 1 / ξ := by rw [f1]; positivity
  have f3 : (1 - θ) * (1 / a) + θ * (1 / b) - 1 / ξ ≤ (b - a) ^ 2 / (4 * 2 ^ (3 * e)) := by
    rw [f1, div_le_div_iff₀ (by positivity) (by positivity)]
    have g1 : 4 * (θ * (1 - θ)) ≤ 1 := by nlinarith only [sq_nonneg (2 * θ - 1)]
    have g2 : (2 : ℝ) ^ (3 * e) ≤ a * b * ξ := by
      rw [e3]; exact mul_le_mul (mul_le_mul ha hb e0.le a0.le) hx e0.le (by positivity)
    have g3 := mul_le_mul g1 g2 (by positivity) (by norm_num)
    have g4 := mul_le_mul_of_nonneg_left g3 (sq_nonneg (b - a))
    linarith only [g4]
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have f4 := mul_le_mul_of_nonneg_left f3 c0
  have f5 := mul_nonneg c0 f2
  have q1 := mul_le_mul_of_nonneg_left p6 s0
  have q2 := mul_le_mul_of_nonneg_left p9 t0
  have q3 := mul_nonneg s0 p5
  have q4 := mul_nonneg t0 p8
  rw [mul_div_assoc]
  rw [abs_le]; constructor <;> linarith only [f4, f5, q1, q2, q3, q4, p2, p3]

/-! ## The blocks -/

/-- `x ± φ(x) = z`, by `i + 1` steps from `G`; `K` gets the last value and the last change. -/
def solveN (Q QQ : ℕ) (p : List ℕ) (s : Bool) (L z : ℕ) (K : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, G => forceN (phiN Q QQ p G) fun f => forceN (bif s then z - f else z + f) fun X =>
      Nat.ble L X && forceN (bif Nat.ble G X then X - G else G - X) fun d => K X d
  | i + 1, G => forceN (phiN Q QQ p G) fun f => forceN (bif s then z - f else z + f) fun X =>
      Nat.ble L X && solveN Q QQ p s L z K i X

/-- The blocks of `n` for the `n` of the list, one after the other: `z` is `z_k`, `X` the solution there, `E` the error
of `X ± φ(X)`; `A` is `τ`, `M` the spacing of the numbers, `S` a bound of the slopes; `m₀ = 2H + …`. -/
def blocks (Q QQ : ℕ) (p : List ℕ) (s : Bool) (i e L A M S H C dv e3 : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | n :: l, z, X, a, E =>
    forceN (z + n * A) fun z' => solveN Q QQ p s L z' (fun X' d =>
      forceN (Nat.shiftRight d (2 * e) + C) fun E' => forceN ((X' - X) / n) fun a' =>
        Nat.ble X X' && Nat.ble a' S && Nat.ble 1 n &&
        (bif Nat.beq n 1 then
          forceN (H + E) fun m => forceN (m + m / 128 + 2) fun w => forceN ((X + w) % M) fun b => Nat.ble (2 * w) b
        else
          forceN (H + E + E' + (Nat.shiftRight (n * n * dv) 7 + e3)) fun m => forceN (m + n + m / 128 + 2) fun w =>
            forceN ((X + w) % M) fun b => forceN (a' % M) fun a1 => miss 400 M a1 b n (2 * w)) &&
        blocks Q QQ p s i e L A M S H C dv e3 l z' X' a' E') i (X + a * n)

/-- The sign of `φ`. -/
def sg (s : Bool) : ℝ := if s then 1 else -1

theorem abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> simp [sg]

theorem solveN_spec {Q e : ℕ} {p : List ℕ} {s : Bool} (hp : coefOK Q p = true) (hb : (bnd (altZ p)).2 ≤ 2 ^ Q) (he : 4 ≤ e)
    {z : ℕ} {K : ℕ → ℕ → Bool} : ∀ {i G : ℕ}, 2 ^ (Q + e) ≤ G → solveN Q (2 ^ (2 * Q)) p s (2 ^ (Q + e)) z K i G = true →
      ∃ X d : ℕ, 2 ^ (Q + e) ≤ X ∧ K X d = true ∧ |(X : ℝ) + sg s * phi p ((X : ℝ) / 2 ^ Q) - z| ≤ d / 2 ^ (2 * e) + 256 := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have h16 : ∀ {X : ℕ}, 2 ^ (Q + e) ≤ X → 16 * 2 ^ Q ≤ X := fun h => by
    refine le_trans ?_ h
    rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he)
  -- the value of a step
  have val : ∀ {f X : ℕ}, (bif s then z - f else z + f) = X → 2 ^ (Q + e) ≤ X → (X : ℝ) = z - sg s * f := by
    intro f X h h0
    have : 0 < X := (Nat.two_pow_pos _).trans_le h0
    cases s
    · simp only [Bool.cond_false] at h; rw [← h]; push_cast; simp [sg]
    · simp only [Bool.cond_true] at h
      have : f ≤ z := by omega
      rw [← h, Nat.cast_sub this]; simp [sg]
  intro i
  induction i with
  | zero =>
    intro G hG h
    simp only [solveN, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hf := phiN_ok hp (h16 hG)
    generalize phiN Q (2 ^ (2 * Q)) p G = f at h1 h2 hf
    generalize hX : (bif s then z - f else z + f) = X at h1 h2
    refine ⟨X, _, h1, h2, ?_⟩
    have hv := val hX h1
    have hd : (((bif Nat.ble G X then X - G else G - X : ℕ)) : ℝ) = |(X : ℝ) - G| := by
      cases hc : Nat.ble G X
      · have : X ≤ G := by
          have := (Bool.eq_false_iff.1 hc); rw [Ne, Nat.ble_eq] at this; omega
        rw [Bool.cond_false, Nat.cast_sub this, abs_sub_comm, abs_of_nonneg]
        have : (X : ℝ) ≤ G := by exact_mod_cast this
        linarith only [this]
      · have : G ≤ X := by rwa [Nat.ble_eq] at hc
        rw [Bool.cond_true, Nat.cast_sub this, abs_of_nonneg]
        have : (G : ℝ) ≤ X := by exact_mod_cast this
        linarith only [this]
    rw [hd]
    have nrm : ∀ {Y : ℕ}, 2 ^ (Q + e) ≤ Y → (2 : ℝ) ^ e ≤ Y / 2 ^ Q := fun h => by
      rw [le_div_iff₀ hQ, ← pow_add, add_comm]; exact_mod_cast h
    have k := phi_lip hb he (nrm h1) (nrm hG)
    rw [← sub_div, abs_div, abs_of_pos hQ, mul_div_cancel₀ _ hQ.ne'] at k
    rw [show (X : ℝ) + sg s * phi p (X / 2 ^ Q) - z = sg s * ((phi p (X / 2 ^ Q) - phi p (G / 2 ^ Q)) - (f - phi p (G / 2 ^ Q))) by
      rw [hv]; ring, abs_mul, abs_sg, one_mul]
    refine (abs_sub _ _).trans (add_le_add k hf)
  | succ i ih =>
    intro G hG h
    simp only [solveN, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h
    exact ih h.1 h.2

/-- The point `X₀ + i·a` of the secant is near every number whose value is near the target `i`. -/
theorem near_line {Q e c n i : ℕ} {q : List ℕ} {s : Bool} (hp : coefOK Q (c :: q) = true) (hb : (bnd (altZ (c :: q))).2 ≤ 2 ^ Q)
    (he : 4 ≤ e) {X X' x Z τ E E' H D : ℝ} (hX : 2 ^ (Q + e) ≤ X) (hXX : X ≤ X') (hx : 2 ^ e ≤ x) (hin : i ≤ n) (hn : 0 < n)
    (h0 : |X + sg s * phi (c :: q) (X / 2 ^ Q) - Z| ≤ E) (h1 : |X' + sg s * phi (c :: q) (X' / 2 ^ Q) - (Z + n * τ)| ≤ E')
    (hD : c * ((X' - X) / 2 ^ Q) ^ 2 / (4 * 2 ^ (3 * e)) + (q.headD 0 : ℕ) / 2 ^ (3 * e) ≤ D)
    (hH : |2 ^ Q * x + sg s * phi (c :: q) x - (Z + i * τ)| < H) :
    |2 ^ Q * x - (X + i * ((X' - X) / n))| ≤ (H + E + E' + D) * (256 / 255) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have E0 : 0 ≤ E := (abs_nonneg _).trans h0
  have E1 : 0 ≤ E' := (abs_nonneg _).trans h1
  set θ : ℝ := i / n with hθ
  have t0 : 0 ≤ θ := by positivity
  have t1 : θ ≤ 1 := by rw [hθ, div_le_one hn']; exact_mod_cast hin
  have nX : (2 : ℝ) ^ e ≤ X / 2 ^ Q := by rw [le_div_iff₀ hQ, ← pow_add, add_comm]; exact hX
  have nXX : X / 2 ^ Q ≤ X' / 2 ^ Q := div_le_div_of_nonneg_right hXX hQ.le
  have k := phi_sec hp he nX nXX t0 t1
  rw [← sub_div] at k
  replace k := k.trans hD
  set ξ := X / 2 ^ Q + θ * ((X' - X) / 2 ^ Q) with hξ
  have hξ' : 2 ^ Q * ξ = X + i * ((X' - X) / n) := by rw [hξ, hθ]; field_simp
  have hξe : 2 ^ e ≤ ξ := by
    have : 0 ≤ (X' - X) / 2 ^ Q := div_nonneg (by linarith only [hXX]) hQ.le
    rw [hξ]; linarith only [nX, mul_nonneg t0 this]
  have hi : (i : ℝ) = θ * n := by rw [hθ, div_mul_cancel₀ _ hn'.ne']
  -- the value at `ξ`
  have v : |2 ^ Q * ξ + sg s * phi (c :: q) ξ - (Z + i * τ)| ≤ E + E' + D := by
    have e1 : 2 ^ Q * ξ + sg s * phi (c :: q) ξ - (Z + i * τ) =
        ((1 - θ) * (X + sg s * phi (c :: q) (X / 2 ^ Q) - Z) + θ * (X' + sg s * phi (c :: q) (X' / 2 ^ Q) - (Z + n * τ))) +
        sg s * (phi (c :: q) ξ - ((1 - θ) * phi (c :: q) (X / 2 ^ Q) + θ * phi (c :: q) (X' / 2 ^ Q))) := by
      have : 2 ^ Q * ξ = (1 - θ) * X + θ * X' := by rw [hξ]; field_simp; ring
      rw [this, hi]; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (by linarith only [t1] : 0 ≤ 1 - θ)]
      have a1 := mul_le_mul_of_nonneg_left h0 (by linarith only [t1] : 0 ≤ 1 - θ)
      have a2 := mul_le_mul_of_nonneg_left h1 t0
      have a3 := mul_nonneg t0 E0
      have a4 := mul_nonneg (by linarith only [t1] : 0 ≤ 1 - θ) E1
      linarith only [a1, a2, a3, a4]
    · rw [abs_mul, abs_sg, one_mul]; exact k
  have l := phi_lip hb he hx hξe
  have l2 : 2 ^ Q * |x - ξ| / 2 ^ (2 * e) ≤ |2 ^ Q * x - 2 ^ Q * ξ| / 256 := by
    rw [← mul_sub, abs_mul, abs_of_pos hQ]
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (2 * e) := pow_le_pow_right₀ (by norm_num) (by omega)
  replace l := l.trans l2
  rw [← hξ']
  have t : |2 ^ Q * x - 2 ^ Q * ξ| ≤ H + (E + E' + D) + |phi (c :: q) x - phi (c :: q) ξ| := by
    rw [show 2 ^ Q * x - 2 ^ Q * ξ = (2 ^ Q * x + sg s * phi (c :: q) x - (Z + i * τ)) - (2 ^ Q * ξ + sg s * phi (c :: q) ξ - (Z + i * τ)) -
      sg s * (phi (c :: q) x - phi (c :: q) ξ) by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hH.le v)) ?_)
    rw [abs_mul, abs_sg, one_mul]
  linarith only [t, l]

/-- Near one solution. -/
theorem near_one {Q e : ℕ} {p : List ℕ} {s : Bool} (hb : (bnd (altZ p)).2 ≤ 2 ^ Q) (he : 4 ≤ e) {X x Z E H : ℝ}
    (hX : 2 ^ (Q + e) ≤ X) (hx : 2 ^ e ≤ x) (h0 : |X + sg s * phi p (X / 2 ^ Q) - Z| ≤ E)
    (hH : |2 ^ Q * x + sg s * phi p x - Z| < H) : |2 ^ Q * x - X| ≤ (H + E) * (256 / 255) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have nX : (2 : ℝ) ^ e ≤ X / 2 ^ Q := by rw [le_div_iff₀ hQ, ← pow_add, add_comm]; exact hX
  have l := phi_lip hb he hx nX
  have l2 : 2 ^ Q * |x - X / 2 ^ Q| / 2 ^ (2 * e) ≤ |2 ^ Q * x - X| / 256 := by
    have : |2 ^ Q * x - X| = 2 ^ Q * |x - X / 2 ^ Q| := by
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, mul_div_cancel₀ _ hQ.ne']
    rw [this]
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (2 * e) := pow_le_pow_right₀ (by norm_num) (by omega)
  replace l := l.trans l2
  have t : |2 ^ Q * x - X| ≤ H + E + |phi p x - phi p (X / 2 ^ Q)| := by
    rw [show 2 ^ Q * x - X = (2 ^ Q * x + sg s * phi p x - Z) - (X + sg s * phi p (X / 2 ^ Q) - Z) -
      sg s * (phi p x - phi p (X / 2 ^ Q)) by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hH.le h0)) ?_)
    rw [abs_mul, abs_sg, one_mul]
  linarith only [t, l]

theorem div_real (a n : ℕ) (hn : 0 < n) : ((a / n : ℕ) : ℝ) ≤ a / n ∧ (a : ℝ) / n ≤ (a / n : ℕ) + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 := Nat.div_add_mod a n
  have h4 : ((a % n : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.mod_lt a hn).le
  have h5 : (n : ℝ) * ((a / n : ℕ) : ℝ) + ((a % n : ℕ) : ℝ) = a := by exact_mod_cast h3
  have h6 := (Nat.cast_nonneg (a % n) : (0 : ℝ) ≤ _)
  constructor
  · rw [le_div_iff₀ hn']; linarith only [h5, h6]
  · rw [div_le_iff₀ hn']; linarith only [h5, h4]

/-- A number near the line has a small residue. -/
theorem residue {M a₁ X w n i j v2 : ℕ} (h1 : (j * M : ℝ) < X + w + a₁ * i) (h2 : (X : ℝ) + w + a₁ * i < j * M + v2)
    (hi : i < n) (h : miss 400 M (a₁ % M) ((X + w) % M) n v2 = true) : False := by
  have k := miss_spec h i hi
  have e : (a₁ % M * i + (X + w) % M) % M = (X + w + a₁ * i) % M := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, add_comm]
  rw [e] at k
  have g1 : j * M < X + w + a₁ * i := by exact_mod_cast h1
  have g2 : X + w + a₁ * i < j * M + v2 := by exact_mod_cast h2
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt g1
  rw [hv, show j * M + v + 1 = (v + 1) + M * j by ring, Nat.add_mul_mod_self_left] at k
  have := Nat.mod_le (v + 1) M
  omega

/-- What the checks are given besides the blocks: the constants fit together. -/
structure Cst (Q : ℕ) (p : List ℕ) (e S dv e3 : ℕ) : Prop where
  p0 : coefOK Q p = true
  bn : (bnd (altZ p)).2 ≤ 2 ^ Q
  he : 4 ≤ e
  dv : p.headD 0 * (S + 1) ^ 2 * 2 ^ 7 ≤ dv * (4 * 2 ^ (3 * e) * 2 ^ (2 * Q))
  e3 : p.tail.headD 0 + 2 ^ (3 * e) ≤ e3 * 2 ^ (3 * e)
  ne : p ≠ []

theorem blocks_spec {Q : ℕ} {p : List ℕ} {s : Bool} {i₀ e A M S H C dv e3 : ℕ} (hc : Cst Q p e S dv e3) {τ : ℝ} (hτ : |τ - A| ≤ 1)
    {x : ℝ} (hx : 2 ^ e ≤ x) {j : ℕ} (hj : 2 ^ Q * x = j * M) :
    ∀ (l : List ℕ) (z X a E k₀ : ℕ) (Z : ℝ), blocks Q (2 ^ (2 * Q)) p s i₀ e (2 ^ (Q + e)) A M S H C dv e3 l z X a E = true →
      |Z - z| ≤ k₀ + 1 → k₀ + l.sum + 258 ≤ C → 2 ^ (Q + e) ≤ X → |(X : ℝ) + sg s * phi p ((X : ℝ) / 2 ^ Q) - Z| ≤ E →
        ∀ i < l.sum, (H : ℝ) ≤ |2 ^ Q * x + sg s * phi p x - (Z + i * τ)|
  | [], _, _, _, _, _, _, _, _, _, _, _ => fun i hi => absurd hi (by simp)
  | n :: l, z, X, a, E, k₀, Z, h, hZ, hC, hX, hE => by
    obtain ⟨c, q, rfl⟩ := List.exists_cons_of_ne_nil hc.ne
    simp only [blocks, forceN_eq] at h
    obtain ⟨X', d, hX', h, hs⟩ := solveN_spec hc.p0 hc.bn hc.he (hX.trans (Nat.le_add_right _ _)) h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hXX, hS⟩, hn⟩, hm⟩, hl⟩ := h
    simp only [List.sum_cons] at hC ⊢
    have hQ : (0 : ℝ) < 2 ^ Q := by positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    -- the next end
    have hZ' : |(Z + n * τ) - (z + n * A : ℕ)| ≤ ((k₀ + n : ℕ) : ℝ) + 1 := by
      rw [show Z + n * τ - ((z + n * A : ℕ) : ℝ) = (Z - z) + n * (τ - A) by push_cast; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hn']
      have := mul_le_mul_of_nonneg_left hτ hn'.le
      push_cast; linarith only [hZ, this]
    have hE' : |(X' : ℝ) + sg s * phi (c :: q) ((X' : ℝ) / 2 ^ Q) - (Z + n * τ)| ≤ ((Nat.shiftRight d (2 * e) + C : ℕ) : ℝ) := by
      have g1 := (shr_real d (2 * e)).1
      have g2 : ((k₀ + n : ℕ) : ℝ) + 258 ≤ C := by exact_mod_cast (by omega : k₀ + n + 258 ≤ C)
      rw [show (X' : ℝ) + sg s * phi (c :: q) ((X' : ℝ) / 2 ^ Q) - (Z + n * τ) =
        ((X' : ℝ) + sg s * phi (c :: q) ((X' : ℝ) / 2 ^ Q) - (z + n * A : ℕ)) - ((Z + n * τ) - (z + n * A : ℕ)) by ring]
      refine (abs_sub _ _).trans ?_
      push_cast at hs hZ' g2 ⊢; linarith only [hs, hZ', g1, g2]
    generalize Nat.shiftRight d (2 * e) + C = E' at hm hl hE'
    intro i hi
    by_cases hin : i < n
    swap
    · -- a later block
      have k := blocks_spec hc hτ hx hj l _ _ _ _ (k₀ + n) (Z + n * τ) hl hZ' (by omega) hX' hE' (i - n) (by omega)
      rwa [show Z + n * τ + ((i - n : ℕ) : ℝ) * τ = Z + i * τ by rw [Nat.cast_sub (by omega)]; ring] at k
    by_contra hlt
    rw [not_le] at hlt
    have hXr : (2 : ℝ) ^ (Q + e) ≤ X := by exact_mod_cast hX
    have hXXr : (X : ℝ) ≤ X' := by exact_mod_cast hXX
    cases h1 : Nat.beq n 1
    · -- the line
      rw [h1, Bool.cond_false] at hm
      obtain ⟨d1, d2⟩ := div_real (X' - X) n hn
      rw [Nat.cast_sub hXX] at d1 d2
      generalize (X' - X) / n = a' at hS hm hl d1 d2
      have hD : (c : ℝ) * (((X' : ℝ) - X) / 2 ^ Q) ^ 2 / (4 * 2 ^ (3 * e)) + (q.headD 0 : ℕ) / 2 ^ (3 * e) ≤
          ((Nat.shiftRight (n * n * dv) 7 + e3 : ℕ) : ℝ) := by
        have g1 := (shr_real (n * n * dv) 7).1
        have e0 : (0 : ℝ) < 2 ^ (3 * e) := by positivity
        have g2 : ((q.headD 0 : ℕ) : ℝ) / 2 ^ (3 * e) ≤ e3 - 1 := by
          rw [div_le_iff₀ e0]
          have : ((q.headD 0 : ℕ) : ℝ) + 2 ^ (3 * e) ≤ e3 * 2 ^ (3 * e) := by exact_mod_cast hc.e3
          linarith only [this]
        have g3 : (X' : ℝ) - X ≤ n * (S + 1) := by
          have : (a' : ℝ) ≤ S := by exact_mod_cast hS
          rw [div_le_iff₀ hn'] at d2
          have := mul_le_mul_of_nonneg_left this hn'.le
          linarith only [this, d2]
        have g4 : (c : ℝ) * (((X' : ℝ) - X) / 2 ^ Q) ^ 2 / (4 * 2 ^ (3 * e)) ≤ (n * n * dv : ℕ) / 2 ^ 7 := by
          have g5 : (c : ℝ) * (S + 1) ^ 2 * 2 ^ 7 ≤ dv * (4 * 2 ^ (3 * e) * 2 ^ (2 * Q)) := by exact_mod_cast hc.dv
          have g6 := pow_le_pow_left₀ (by linarith only [hXXr]) g3 2
          rw [div_pow, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have g7 := mul_le_mul_of_nonneg_left g6 (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
          have g8 := mul_le_mul_of_nonneg_left g5 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
          push_cast
          rw [show (2 ^ Q : ℝ) ^ 2 = 2 ^ (2 * Q) by rw [← pow_mul, mul_comm]]
          linarith only [g7, g8]
        push_cast at g1 g4 ⊢; linarith only [g1, g2, g4]
      have k := near_line hc.p0 hc.bn hc.he hXr hXXr hx hin.le hn hE hE' hD hlt
      generalize Nat.shiftRight (n * n * dv) 7 + e3 = D at hm k
      rw [show (H : ℝ) + E + E' + D = ((H + E + E' + D : ℕ) : ℝ) by push_cast; ring] at k
      generalize H + E + E' + D = m at hm k
      have g := (div_real m 128 (by norm_num)).2
      push_cast at g
      generalize m / 128 = m1 at hm g
      have hii : (i : ℝ) ≤ n := by exact_mod_cast hin.le
      have b1 := mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
      have b2 := mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      obtain ⟨k1, k2⟩ := abs_le.1 k
      rw [hj] at k1 k2
      refine residue (X := X) (j := j) ?_ ?_ hin hm
      · push_cast; linarith only [k2, b2, g, hii, m0]
      · push_cast; linarith only [k1, b1, g, m0, hn']
    · -- one number
      have h1' : n = 1 := Nat.eq_of_beq_eq_true h1
      subst h1'
      obtain rfl : i = 0 := by omega
      rw [h1, Bool.cond_true] at hm
      have k := near_one hc.bn hc.he hXr hx hE (by simpa using hlt)
      rw [show (H : ℝ) + E = ((H + E : ℕ) : ℝ) by push_cast; ring] at k
      generalize H + E = m at hm k
      have g := (div_real m 128 (by norm_num)).2
      push_cast at g
      generalize m / 128 = m1 at hm g
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      obtain ⟨k1, k2⟩ := abs_le.1 k
      rw [hj] at k1 k2
      refine residue (X := X) (j := j) (a₁ := 0) (i := 0) (n := 1) (w := m + m1 + 2) ?_ ?_ one_pos ?_ (M := M) (v2 := 2 * (m + m1 + 2))
      · push_cast; linarith only [k2, g, m0]
      · push_cast; linarith only [k1, g, m0]
      · by_cases hM : M = 0
        · subst hM
          exfalso
          push_cast at k1 k2
          have := Nat.le_of_ble_eq_true hm
          have e1 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hXr
          have x0 : (0 : ℝ) < 2 ^ Q * x := mul_pos hQ (lt_of_lt_of_le (by positivity) hx)
          rw [hj] at x0; simp at x0
        · have hb := Nat.mod_lt (X + (m + m1 + 2)) (Nat.pos_of_ne_zero hM)
          unfold miss
          simp only [forceN_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.sub_self, mul_zero, zero_add]
          rw [ite_eq_left ⟨by omega, Nat.le_of_ble_eq_true hm⟩]

end Mathri.Special.BesselJ.Blocks
