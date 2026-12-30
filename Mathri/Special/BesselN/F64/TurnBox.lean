/-
The check of the total near `x = n` on a box of the place in a row of Airy's functions, for a class of orders (`test`), and what it proves (`pre_ok`, `test_ok`).
`R` and `D` are the row and its derivative in units of `2^-128`; all is linear in them.
-/
module

public import Mathri.Special.BesselN.F64.TurnSum
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly (forceN forceN_eq)

/-- A class of orders `n₀ ≤ n ≤ n₁`: bounds of `θ` in units of `2^-20`, one of `n^(-4/3)` in units of `2^-40`, and the edges for `t` in units of `2^-20`, the lower one
as its magnitude. -/
structure Cls where
  n₀ : ℕ
  n₁ : ℕ
  tl : ℕ
  th : ℕ
  q : ℕ
  top : ℕ
  bot : ℕ

/-- What the cells of `σ` say for a piece of `t` and a class: the errors of `H` and `φ` (`2^-80`), of `A` and of `B/n^(-4/3)` (`2^-128`), `θ/S` from below (`2^-20`), and
bounds of `cφ·S/θ` (`2^-40`). -/
structure Grp where
  rH : ℕ
  rP : ℕ
  a : ℕ
  b : ℕ
  X : ℕ
  pl : ℤ
  ph : ℤ

/-- The error of the place, for `|t| ≤ tm/2^20`; `w` is 2 where `|t| ≤ 1/4`. -/
def teI (rH tm w : ℕ) : ℕ := tm * (rH + rH / 2 ^ 18 + 516) * 2 ^ 28 + w * 2 ^ 72 + 2 ^ 8

/-- A bound of `B`, in units of `2^-40`. -/
def Cls.B (c : Cls) : ℕ := 27 * c.q / 1000 + 2

/-- The error of `h + l` as `R`. -/
def e₁I (f te R D : ℕ) (r : AirB) : ℕ := r.l.e + te * D / 2 ^ 128 + f + R / 2 ^ 80 + 4

/-- The error of `R'`. -/
def e₃I (fd L te D : ℕ) (r : AirB) : ℕ := r.D.e + L * te / 2 ^ 128 + fd + D / 2 ^ 80 + 4

/-- The total. -/
def toI (ρ B e₁ e₃ R D W : ℕ) (c : Cls) (G : Grp) : ℕ :=
  e₁ + e₁ / 2 ^ 14 + (R * G.a + D * (c.q * G.b / 2 ^ 40 + 2)) / 2 ^ 128 + B * e₃ / 2 ^ 40 + ρ * (R + 8 * D) / (200 * 2 ^ 53) + (R / 2 ^ 13 + W * 4 + W / 2 ^ 6 + 2) / 2 ^ 53 +
    (R + W) * (257 * (G.rP + G.rP / 2 ^ 18 + 258)) / 2 ^ 88 + 2 ^ 40

/-- The value from below. -/
def gI (W : ℕ) (r : AirB) : ℤ := let l := max 0 (max r.lo (-r.hi)); l - l / 2 ^ 15 - W - 2 ^ 96

/-- The derivative from below. -/
def kI' (B tm R D : ℕ) (G : Grp) (r : AirB) : ℤ :=
  let a := r.lo * G.pl; let b := r.lo * G.ph; let c := r.hi * G.pl; let d := r.hi * G.ph
  let m : ℤ := max (r.D.lo + min (min a b) (min c d) / 2 ^ 40) (-(r.D.hi + max (max a b) (max c d) / 2 ^ 40 + 1))
  max 0 (m - (R * (tm * B) / 2 ^ 60 + R * 3 / 2 ^ 16 + D * 3 / 2 ^ 13 + 2 ^ 96 : ℕ)) * G.X / 2 ^ 20

def test (ρ f fd L : ℕ) (c : Cls) (G : Grp) (r : AirB) (tm w : ℕ) : Bool :=
  forceN (mg r.lo r.hi + 2 ^ 96) fun R => forceN (mg r.D.lo r.D.hi + 2 ^ 96) fun D => forceN (teI G.rH tm w) fun te => forceN c.B fun B =>
    forceN (B * D / 2 ^ 40 + 1) fun W => forceN (e₁I f te R D r) fun e₁ => forceN (e₃I fd L te D r) fun e₃ => forceN (toI ρ B e₁ e₃ R D W c G) fun T =>
      Nat.ble e₁ (2 ^ 95) && Nat.ble e₃ (2 ^ 95) && Nat.ble R (2 ^ 138) && Nat.ble (R + 8 * D) (2 ^ 143) && Mathri.Poly.forceZ (kI' B tm R D G r) fun k =>
        decide ((200 * 2 ^ 53 * T : ℕ) ≤ 99 * (max 0 (gI W r) + k)) || decide ((100 * 2 ^ 53 * T : ℕ) ≤ 99 * k)

/-! ## The errors of the parts, in units of `2^-128` -/

theorem ndiv (a b : ℕ) (h : 0 < b) : (a : ℝ) / b ≤ (a / b : ℕ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast h)]
  exact_mod_cast (Nat.lt_div_mul_add h (a := a)).le.trans (by rw [Nat.add_mul, one_mul])

/-- What a box gives for the row and the derivative. -/
structure Par (R D e₁ e₃ : ℕ) (Rc Dc Rw Dw Rt Dt : ℝ) : Prop where
  rw : |Rw - Rt| ≤ e₁
  dw : |Dw - Dt| ≤ e₃
  r : |Rc - Rt| ≤ e₁
  d : |Dc - Dt| ≤ e₃
  rc : |Rc| ≤ R
  rt : |Rt| ≤ R
  dc : |Dc| ≤ D
  dt : |Dt| ≤ D

theorem pre_ok {f fd L te R D : ℕ} {r : AirB} {Rc Dc Rw Dw Rv Dv Rt Dt τ : ℝ} (hR : R = mg r.lo r.hi + 2 ^ 96) (hD : D = mg r.D.lo r.D.hi + 2 ^ 96)
    (h1 : e₁I f te R D r ≤ 2 ^ 95) (h3 : e₃I fd L te D r ≤ 2 ^ 95) (hτ : τ * 2 ^ 128 ≤ te) (τ0 : 0 ≤ τ)
    (a1 : |Rc - Rw| ≤ r.l.e + 1) (a2 : (r.lo : ℝ) ≤ Rw) (a3 : Rw ≤ r.hi) (b1 : |Dc - Dw| ≤ r.D.e) (b2 : (r.D.lo : ℝ) ≤ Dw) (b3 : Dw ≤ r.D.hi)
    (n1 : |Rv - Rw| ≤ τ * (|Dw| + L * τ)) (n2 : |Dv - Dw| ≤ L * τ) (f1 : |Rv - Rt| ≤ f + |Rt| / 2 ^ 86) (f2 : |Dv - Dt| ≤ fd + |Dt| / 2 ^ 86) :
    Par R D (e₁I f te R D r) (e₃I fd L te D r) Rc Dc Rw Dw Rt Dt := by
  have mR := mg_bd a2 a3
  have mD := mg_bd b2 b3
  have R0 : (R : ℝ) = mg r.lo r.hi + 2 ^ 96 := by rw [hR]; push_cast; ring
  have D0 : (D : ℝ) = mg r.D.lo r.D.hi + 2 ^ 96 := by rw [hD]; push_cast; ring
  have h1' : ((e₁I f te R D r : ℕ) : ℝ) ≤ 2 ^ 95 := by exact_mod_cast h1
  have h3' : ((e₃I fd L te D r : ℕ) : ℝ) ≤ 2 ^ 95 := by exact_mod_cast h3
  have q1 := ndiv (te * D) (2 ^ 128) (by positivity)
  have q2 := ndiv R (2 ^ 80) (by positivity)
  have q3 := ndiv (L * te) (2 ^ 128) (by positivity)
  have q4 := ndiv D (2 ^ 80) (by positivity)
  generalize hE1 : e₁I f te R D r = E1 at *
  generalize hE3 : e₃I fd L te D r = E3 at *
  have hE1 : (E1 : ℝ) = r.l.e + (te * D / 2 ^ 128 : ℕ) + f + (R / 2 ^ 80 : ℕ) + 4 := by rw [← hE1, e₁I]; push_cast; ring
  have hE3 : (E3 : ℝ) = r.D.e + (L * te / 2 ^ 128 : ℕ) + fd + (D / 2 ^ 80 : ℕ) + 4 := by rw [← hE3, e₃I]; push_cast; ring
  generalize te * D / 2 ^ 128 = x1 at *
  generalize R / 2 ^ 80 = x2 at *
  generalize L * te / 2 ^ 128 = x3 at *
  generalize D / 2 ^ 80 = x4 at *
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q1 q2 q3 q4
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have t3 : L * τ ≤ x3 + 1 := by
    refine le_trans ?_ q3
    rw [le_div_iff₀ p, mul_assoc]; exact mul_le_mul_of_nonneg_left hτ L0
  have n : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have c1 : |Dw| + L * τ ≤ D := by
    linarith only [mD, D0, t3, h3', hE3, n r.D.e, n fd, n x4, (by norm_num : (2 : ℝ) ^ 95 + 1 ≤ 2 ^ 96)]
  have t1 : τ * (|Dw| + L * τ) ≤ x1 + 1 := by
    refine le_trans ?_ q1
    rw [le_div_iff₀ p]
    have := mul_le_mul hτ c1 (add_nonneg (abs_nonneg _) (mul_nonneg L0 τ0)) (n te)
    linarith only [this]
  -- the true values
  have back : ∀ {m x : ℝ}, 0 ≤ m → m ≤ 2 ^ 176 → x ≤ m + 2 ^ 95 + x / 2 ^ 86 → x ≤ m + 2 ^ 96 - 2 ^ 80 := fun h0 h1 h => by
    norm_num at h h1 ⊢; linarith only [h, h0, h1]
  have R1 : (R : ℝ) ≤ 2 ^ 176 := by
    rw [div_le_iff₀ (by positivity)] at q2
    have : (x2 : ℝ) + 1 ≤ 2 ^ 96 := by linarith only [h1', hE1, n r.l.e, n x1, n f, (by norm_num : (2 : ℝ) ^ 95 + 1 ≤ 2 ^ 96)]
    exact q2.trans ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))
  have D1 : (D : ℝ) ≤ 2 ^ 176 := by
    rw [div_le_iff₀ (by positivity)] at q4
    have : (x4 : ℝ) + 1 ≤ 2 ^ 96 := by linarith only [h3', hE3, n r.D.e, n x3, n fd, (by norm_num : (2 : ℝ) ^ 95 + 1 ≤ 2 ^ 96)]
    exact q4.trans ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))
  have p88 : (0 : ℝ) ≤ 2 ^ 96 := by positivity
  have rt : |Rt| ≤ R := by
    have := tri2 (tri2 (ng f1) n1) mR
    rw [show -(Rv - Rt) + (Rv - Rw) + Rw = Rt by ring] at this
    have := back (n (mg r.lo r.hi)) (by linarith only [R1, R0, p88]) (this.trans (by linarith only [t1, h1', hE1, n r.l.e, n x2]))
    linarith only [this, R0, (by positivity : (0 : ℝ) ≤ 2 ^ 80)]
  have dt : |Dt| ≤ D := by
    have := tri2 (tri2 (ng f2) n2) mD
    rw [show -(Dv - Dt) + (Dv - Dw) + Dw = Dt by ring] at this
    have := back (n (mg r.D.lo r.D.hi)) (by linarith only [D1, D0, p88]) (this.trans (by linarith only [t3, h3', hE3, n r.D.e, n x4]))
    linarith only [this, D0, (by positivity : (0 : ℝ) ≤ 2 ^ 80)]
  have small : ∀ {x y z : ℝ}, 0 ≤ y → x ≤ y → y / 2 ^ 80 ≤ z + 1 → x / 2 ^ 86 ≤ z + 1 := fun h0 h1 h2 => by linarith only [h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, rt, ?_, dt⟩
  · have := tri2 (ng n1) f1
    rw [show -(Rv - Rw) + (Rv - Rt) = Rw - Rt by ring] at this
    linarith only [this, t1, hE1, small (n R) rt q2, n r.l.e]
  · have := tri2 (ng n2) f2
    rw [show -(Dv - Dw) + (Dv - Dt) = Dw - Dt by ring] at this
    linarith only [this, t3, hE3, small (n D) dt q4, n r.D.e]
  · have := tri3 a1 (ng n1) f1
    rw [show Rc - Rw + -(Rv - Rw) + (Rv - Rt) = Rc - Rt by ring] at this
    linarith only [this, t1, hE1, small (n R) rt q2]
  · have := tri3 b1 (ng n2) f2
    rw [show Dc - Dw + -(Dv - Dw) + (Dv - Dt) = Dc - Dt by ring] at this
    linarith only [this, t3, hE3, small (n D) dt q4]
  · have := tri2 a1 mR
    rw [sub_add_cancel] at this
    linarith only [this, R0, hE1, h1', n f, n x1, n x2, (by norm_num : (2 : ℝ) ^ 95 ≤ 2 ^ 96)]
  · have := tri2 b1 mD
    rw [sub_add_cancel] at this
    linarith only [this, D0, hE3, h3', n fd, n x3, n x4, (by norm_num : (2 : ℝ) ^ 95 ≤ 2 ^ 96)]

/-- `T`, on reals. -/
private theorem toI_ge {ρ B e₁ e₃ R D W : ℕ} {c : Cls} {G : Grp} {x y : ℝ} (hx : x ≤ ρ / 200 / 2 ^ 53 * (R + 8 * D))
    (hy : y ≤ ((51 / 10 * (R * (22 / 10 ^ 6)) + 401 / 100 * W) / 2 ^ 53 + R / 2 ^ 102 + 1 / 2 ^ 72) * (1 + 1 / 2 ^ 18) +
      (1 + 1 / 2 ^ 8) * (G.rP / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72) * (R + W) + 2 ^ 38) :
    e₁ * (1 + 22 / 10 ^ 6) + R * (G.a / 2 ^ 128) + (c.q * G.b / 2 ^ 168 + 1 / 2 ^ 128) * D + B / 2 ^ 40 * e₃ + x + y ≤ toI ρ B e₁ e₃ R D W c G := by
  have n : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have q0 := ndiv e₁ (2 ^ 14) (by positivity)
  have q1 := ndiv (c.q * G.b) (2 ^ 40) (by positivity)
  have q2 := ndiv (R * G.a + D * (c.q * G.b / 2 ^ 40 + 2)) (2 ^ 128) (by positivity)
  have q3 := ndiv (B * e₃) (2 ^ 40) (by positivity)
  have q4 := ndiv (ρ * (R + 8 * D)) (200 * 2 ^ 53) (by positivity)
  have q5 := ndiv R (2 ^ 13) (by positivity)
  have q6 := ndiv W (2 ^ 6) (by positivity)
  have q7 := ndiv (R / 2 ^ 13 + W * 4 + W / 2 ^ 6 + 2) (2 ^ 53) (by positivity)
  have q8 := ndiv G.rP (2 ^ 18) (by positivity)
  have q9 := ndiv ((R + W) * (257 * (G.rP + G.rP / 2 ^ 18 + 258))) (2 ^ 88) (by positivity)
  rw [toI]
  generalize e₁ / 2 ^ 14 = x0 at *
  generalize c.q * G.b / 2 ^ 40 = x1 at *
  generalize (R * G.a + D * (x1 + 2)) / 2 ^ 128 = x2 at *
  generalize B * e₃ / 2 ^ 40 = x3 at *
  generalize ρ * (R + 8 * D) / (200 * 2 ^ 53) = x4 at *
  generalize R / 2 ^ 13 = x5 at *
  generalize W / 2 ^ 6 = x6 at *
  generalize (x5 + W * 4 + x6 + 2) / 2 ^ 53 = x7 at *
  generalize G.rP / 2 ^ 18 = x8 at *
  generalize (R + W) * (257 * (G.rP + x8 + 258)) / 2 ^ 88 = x9 at *
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 ⊢
  have k1 : (c.q * G.b / 2 ^ 168 + 1 / 2 ^ 128) * (D : ℝ) ≤ D * ((x1 : ℝ) + 2) / 2 ^ 128 := by
    have := mul_le_mul_of_nonneg_left q1 (n D)
    norm_num at this ⊢; linarith only [this]
  have k2 : (1 + 1 / 2 ^ 8) * (G.rP / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72) * (R + W) ≤ ((R : ℝ) + W) * (257 * (G.rP + x8 + 258)) / 2 ^ 88 := by
    have := mul_le_mul_of_nonneg_left q8 (add_nonneg (n R) (n W))
    norm_num at this ⊢; linarith only [this, n R, n W]
  have k3 : ((51 / 10 * (R * (22 / 10 ^ 6)) + 401 / 100 * W) / 2 ^ 53 + R / 2 ^ 102 + 1 / 2 ^ 72) * (1 + 1 / 2 ^ 18) ≤ ((x5 : ℝ) + W * 4 + x6 + 2) / 2 ^ 53 + 1 := by
    norm_num at q5 q6 ⊢; linarith only [q5, q6, n R, n W]
  have k4 : (ρ : ℝ) / 200 / 2 ^ 53 * (R + 8 * D) = ρ * (R + 8 * D) / (200 * 2 ^ 53) := by field_simp
  rw [k4] at hx
  have k5 : R * (G.a / 2 ^ 128) + D * ((x1 : ℝ) + 2) / 2 ^ 128 = (R * G.a + D * (x1 + 2)) / 2 ^ 128 := by ring
  have k6 : (B : ℝ) / 2 ^ 40 * e₃ = B * e₃ / 2 ^ 40 := by ring
  rw [k6]
  linarith only [hx, hy, q0, q2, q3, q4, q7, q9, k1, k2, k3, k5, n e₁, (by norm_num : (2 : ℝ) ^ 38 + 10 ≤ 2 ^ 40)]

theorem idiv_ge (a : ℤ) (k : ℕ) : (a : ℝ) / 2 ^ k ≤ (a / 2 ^ k : ℤ) + 1 := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a (show (0 : ℤ) < 2 ^ k by positivity)).le

theorem idiv_le (a : ℤ) (k : ℕ) : ((a / 2 ^ k : ℤ) : ℝ) ≤ a / 2 ^ k := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Int.ediv_mul_le a (show (2 : ℤ) ^ k ≠ 0 by positivity)

/-- The value is at least `gI`. -/
private theorem gI_le {W : ℕ} {r : AirB} {Rw Rt α y E v : ℝ} (a2 : (r.lo : ℝ) ≤ Rw) (a3 : Rw ≤ r.hi) (h : |Rw - Rt| ≤ 2 ^ 95) (hα : |α| ≤ 22 / 10 ^ 6)
    (hy : |y| ≤ W) (hE : |E| ≤ 2 ^ 93) (hv : v = Rt * (1 + α) - y + E) : (gI W r : ℝ) ≤ |v| := by
  obtain ⟨l, hl⟩ : ∃ l, l = max 0 (max r.lo (-r.hi)) := ⟨_, rfl⟩
  have l0 : (l : ℝ) ≤ |Rw| := by
    rw [hl]; push_cast
    exact max_le (abs_nonneg _) (max_le (a2.trans (le_abs_self _)) ((neg_le_neg a3).trans (neg_le_abs _)))
  have g : (gI W r : ℝ) = l - (l / 2 ^ 15 : ℤ) - W - 2 ^ 96 := by rw [gI, ← hl]; push_cast; ring
  have q := idiv_ge l 15
  have t := tri2 (tri2 (tri2 h (show |v| ≤ |v| from le_rfl)) (mul_le' (show |Rt| ≤ |Rt| from le_rfl) (ng hα))) (tri2 hy (ng hE))
  rw [show Rw - Rt + v + Rt * -α + (y + -E) = Rw by rw [hv]; ring] at t
  have t' := tri2 (ng h) (show |Rw| ≤ |Rw| from le_rfl)
  rw [show -(Rw - Rt) + Rw = Rt by ring] at t'
  rw [g]
  have b : (1 : ℝ) ≤ 2 ^ 93 := by norm_num
  generalize |Rt| = x at *
  generalize |Rw| = w at *
  have w0 : 0 ≤ (l : ℝ) := by rw [hl]; exact_mod_cast le_max_left _ _
  norm_num at t t' b q ⊢
  linarith only [t, t', q, l0, b, w0]

private theorem lin_le {a b x p : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : min (a * p) (b * p) ≤ x * p ∧ x * p ≤ max (a * p) (b * p) := by
  rcases le_total 0 p with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h), (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h), (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩

/-- A product is between those of the ends. -/
theorem corner {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧ x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have p := lin_le (p := y) h1 h2
  have q := lin_le (p := a) h3 h4
  have r := lin_le (p := b) h3 h4
  rw [mul_comm c, mul_comm d, mul_comm y] at q r
  exact ⟨(min_le_min q.1 r.1).trans p.1, p.2.trans (max_le_max q.2 r.2)⟩

/-- The derivative is at least `kI'`. -/
private theorem kI_le {B tm R D : ℕ} {G : Grp} {r : AirB} {Rw Dw Rt Dt c' s d X : ℝ} (a2 : (r.lo : ℝ) ≤ Rw) (a3 : Rw ≤ r.hi) (b2 : (r.D.lo : ℝ) ≤ Dw) (b3 : Dw ≤ r.D.hi)
    (h1 : |Rw - Rt| ≤ 2 ^ 95) (h2 : |Dw - Dt| ≤ 2 ^ 95) (c0 : (G.pl : ℝ) / 2 ^ 40 ≤ c') (c1 : c' ≤ (G.ph : ℝ) / 2 ^ 40) (c2 : |c'| ≤ 1 / 16)
    (hs : |s| ≤ R * (tm / 2 ^ 20 * (B / 2 ^ 40) + 3 / 2 ^ 16) + D * (3 / 2 ^ 13) + 2 ^ 94) (hX : (G.X : ℝ) / 2 ^ 20 ≤ X) (hd : d = X * (Dt + c' * Rt + s)) :
    (kI' B tm R D G r : ℝ) ≤ |d| := by
  have n : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have p : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ p] at c0
  rw [le_div_iff₀ p] at c1
  obtain ⟨u0, u1⟩ := corner a2 a3 c0 c1
  rw [kI']
  obtain ⟨m0, hm0⟩ : ∃ m, m = min (min (r.lo * G.pl) (r.lo * G.ph)) (min (r.hi * G.pl) (r.hi * G.ph)) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = max (max (r.lo * G.pl) (r.lo * G.ph)) (max (r.hi * G.pl) (r.hi * G.ph)) := ⟨_, rfl⟩
  have u0 : (m0 : ℝ) ≤ Rw * (c' * 2 ^ 40) := by rw [hm0]; push_cast; exact u0
  have u1 : Rw * (c' * 2 ^ 40) ≤ m1 := by rw [hm1]; push_cast; exact u1
  rw [← hm0, ← hm1]
  have w0 := idiv_le m0 40
  have w1 := idiv_ge m1 40
  have s1 := ndiv (R * (tm * B)) (2 ^ 60) (by positivity)
  have s2 := ndiv (R * 3) (2 ^ 16) (by positivity)
  have s3 := ndiv (D * 3) (2 ^ 13) (by positivity)
  generalize R * (tm * B) / 2 ^ 60 = x1 at *
  generalize R * 3 / 2 ^ 16 = x2 at *
  generalize D * 3 / 2 ^ 13 = x3 at *
  generalize m0 / 2 ^ 40 = y0 at *
  generalize m1 / 2 ^ 40 = y1 at *
  -- the distance from 0 of `R' + c'R`
  set m := max (r.D.lo + y0) (-(r.D.hi + y1 + 1)) with hm
  have M : (m : ℝ) ≤ |Dw + c' * Rw| := by
    rw [hm]; push_cast
    refine max_le (le_trans ?_ (le_abs_self _)) (le_trans ?_ (neg_le_abs _))
    · rw [le_div_iff₀ p] at w0
      linarith only [b2, w0, u0]
    · rw [div_le_iff₀ p] at w1
      linarith only [b3, w1, u1]
  have t := tri2 (tri3 h2 (mul_le' c2 h1) (show |Dt + c' * Rt + s| ≤ _ from le_rfl)) (ng hs)
  rw [show Dw - Dt + c' * (Rw - Rt) + (Dt + c' * Rt + s) + -s = Dw + c' * Rw by ring] at t
  have N : (m : ℝ) - ((x1 + x2 + x3 + 2 ^ 96 : ℕ) : ℤ) ≤ |Dt + c' * Rt + s| := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at s1 s2 s3
    push_cast
    norm_num at t s1 s2 s3 ⊢
    linarith only [M, t, s1, s2, s3]
  refine (idiv_le _ 20).trans ?_
  have X0 : 0 ≤ X := le_trans (by positivity) hX
  rw [hd, abs_mul, abs_of_nonneg X0]
  push_cast at N ⊢
  rw [mul_div_assoc, mul_comm]
  exact mul_le_mul hX (max_le (abs_nonneg _) N) (le_max_left _ _) X0

/-- **A box.** `z` is the pair of the result before its rounding, over `P = n^(-1/3)·κ√S`; `v` and `d` are the value and `x` times the derivative over `P`. -/
theorem test_ok {ρ f fd L tm w : ℕ} {c : Cls} {G : Grp} {r : AirB} (H : test ρ f fd L c G r tm w = true) {Rc Dc Rw Dw Rt Dt Ac Bc α β E z v d A₁ B₁ V₁ c' X : ℝ}
    (hP : Par (mg r.lo r.hi + 2 ^ 96) (mg r.D.lo r.D.hi + 2 ^ 96) (e₁I f (teI G.rH tm w) (mg r.lo r.hi + 2 ^ 96) (mg r.D.lo r.D.hi + 2 ^ 96) r)
      (e₃I fd L (teI G.rH tm w) (mg r.D.lo r.D.hi + 2 ^ 96) r) Rc Dc Rw Dw Rt Dt)
    (a2 : (r.lo : ℝ) ≤ Rw) (a3 : Rw ≤ r.hi) (b2 : (r.D.lo : ℝ) ≤ Dw) (b3 : Dw ≤ r.D.hi) (ρ1 : ρ ≤ 20)
    (hA : |Ac| ≤ 22 / 10 ^ 6) (hα : |α| ≤ 22 / 10 ^ 6) (hAa : |Ac - α| ≤ G.a / 2 ^ 128) (hB : |Bc| ≤ c.B / 2 ^ 40) (hβ : |β| ≤ c.B / 2 ^ 40)
    (hBb : |Bc - β| ≤ c.q * G.b / 2 ^ 168 + 1 / 2 ^ 128) (hE : |E| ≤ ρ / 200 / 2 ^ 53 * (|Rt| + 8 * |Dt|))
    (hz : ∀ V W : ℝ, |Rc| ≤ V → V ≤ 2 ^ 138 → |Bc * Dc| ≤ W → W ≤ 2 ^ 132 → |z - (Rc * (1 + Ac) - Bc * Dc)| ≤
      ((51 / 10 * (V * (22 / 10 ^ 6)) + 401 / 100 * W) / 2 ^ 53 + V / 2 ^ 102 + 1 / 2 ^ 72) * (1 + 1 / 2 ^ 18) +
        (1 + 1 / 2 ^ 8) * (G.rP / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72) * (V + W) + 2 ^ 38)
    (hv : v = Rt * (1 + α) - β * Dt + E) (hd : d = X * (Dt + c' * Rt + (A₁ * Rt + B₁ * Dt + V₁ + c' * (α * Rt - β * Dt + E))))
    (h1 : |A₁| ≤ tm / 2 ^ 20 * (c.B / 2 ^ 40) + 42 / 10 ^ 6) (h2 : |B₁| ≤ 22 / 10 ^ 5) (h3 : |V₁| ≤ 1 / 2 ^ 53 * (|Rt| + 8 * |Dt|)) (hX : (G.X : ℝ) / 2 ^ 20 ≤ X)
    (c0 : (G.pl : ℝ) / 2 ^ 40 ≤ c') (c1 : c' ≤ (G.ph : ℝ) / 2 ^ 40) (c2 : |c'| ≤ 1 / 16) (cB : c.B ≤ 2 ^ 30) :
    |z - v| ≤ 99 / 100 * max ((|v| + |d|) / 2 ^ 53 / 2) (|d| / 2 ^ 53) := by
  have n : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  simp only [test, forceN_eq, Mathri.Poly.forceZ_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at H
  set R := mg r.lo r.hi + 2 ^ 96
  set D := mg r.D.lo r.D.hi + 2 ^ 96
  set te := teI G.rH tm w
  obtain ⟨⟨⟨⟨H1, H2⟩, H0⟩, H3⟩, H4⟩ := H
  have H0 : (R : ℝ) ≤ 2 ^ 138 := by exact_mod_cast Nat.le_of_ble_eq_true H0
  have H1 : ((e₁I f te R D r : ℕ) : ℝ) ≤ 2 ^ 95 := by exact_mod_cast Nat.le_of_ble_eq_true H1
  have H2 : ((e₃I fd L te D r : ℕ) : ℝ) ≤ 2 ^ 95 := by exact_mod_cast Nat.le_of_ble_eq_true H2
  have H3 : (R : ℝ) + 8 * D ≤ 2 ^ 143 := by exact_mod_cast Nat.le_of_ble_eq_true H3
  set e₁ := e₁I f te R D r
  set e₃ := e₃I fd L te D r
  have q := ndiv (c.B * D) (2 ^ 40) (by positivity)
  obtain ⟨W, hW⟩ : ∃ W, W = c.B * D / 2 ^ 40 + 1 := ⟨_, rfl⟩
  rw [← hW] at H4
  have hW' : (W : ℝ) ≤ (c.B : ℝ) / 2 ^ 40 * D + 1 := by
    rw [hW, Nat.cast_add, Nat.cast_one]
    have := Nat.cast_div_le (α := ℝ) (m := c.B * D) (n := 2 ^ 40)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    linarith only [this]
  have hW : (c.B : ℝ) / 2 ^ 40 * D ≤ W := by
    rw [hW]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at q ⊢
    linarith only [q]
  have cB : (c.B : ℝ) ≤ 2 ^ 30 := by exact_mod_cast cB
  have ρ1 : (ρ : ℝ) ≤ 20 := by exact_mod_cast ρ1
  have b0 : 0 ≤ (c.B : ℝ) / 2 ^ 40 := by positivity
  have hE' : |E| ≤ ρ / 200 / 2 ^ 53 * (R + 8 * D) := hE.trans (mul_le_mul_of_nonneg_left (by linarith only [hP.rt, hP.dt]) (by positivity))
  have RD : (0 : ℝ) ≤ R + 8 * D := by linarith only [n R, n D]
  have E85 : |E| ≤ 2 ^ 93 := by
    refine hE'.trans ((mul_le_mul (b := 20 / 200 / 2 ^ 53) (by linarith only [ρ1]) H3 RD (by positivity)).trans (by norm_num))
  -- the total
  have T : |z - v| ≤ toI ρ c.B e₁ e₃ R D W c G := by
    have t := tot_ok hP.r hAa hA hBb hβ hP.d hP.dc hP.rt (E := E)
    have b1 : (c.B : ℝ) / 2 ^ 40 * D ≤ 2 ^ 130 := by
      refine (mul_le_mul (div_le_div_of_nonneg_right cB (by positivity)) (show (D : ℝ) ≤ 2 ^ 140 by linarith only [H3, n R]) (n D) (by positivity)).trans ?_
      norm_num
    have u := hz R W hP.rc H0 ((mul_le' hB hP.dc).trans hW) (hW'.trans (by linarith only [b1, (by norm_num : (2 : ℝ) ^ 130 + 1 ≤ 2 ^ 132)]))
    have := tri2 u t
    rw [← hv, sub_add_sub_cancel] at this
    exact this.trans (le_trans (by linarith only) (toI_ge hE' le_rfl))
  have g := gI_le (W := W) a2 a3 (hP.rw.trans H1) hα ((mul_le' hβ hP.dt).trans hW) E85 hv
  have k : (kI' c.B tm R D G r : ℝ) ≤ |d| := by
    refine kI_le a2 a3 b2 b3 (hP.rw.trans H1) (hP.dw.trans H2) c0 c1 c2 ?_ hX hd
    have a := tri2 (tri2 (tri2 (mul_le' h1 hP.rt) (mul_le' h2 hP.dt)) h3) (mul_le' c2 (tri2 (tri2 (mul_le' hα hP.rt) (ng (mul_le' hβ hP.dt))) E85))
    rw [← sub_eq_add_neg] at a
    have r0 := hP.rt
    have d1 := hP.dt
    have b2 : (c.B : ℝ) / 2 ^ 40 * D ≤ 1 / 2 ^ 10 * D := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right cB (by positivity)).trans (by norm_num)) (n D)
    refine a.trans ?_
    generalize (c.B : ℝ) / 2 ^ 40 = B at *
    generalize (tm : ℝ) / 2 ^ 20 * B = x at *
    norm_num at b2 ⊢
    linarith only [r0, d1, b2, n R, n D]
  have v0 := abs_nonneg v
  have d0 := abs_nonneg d
  rcases H4 with h | h
  · have h : (200 * 2 ^ 53 * (toI ρ c.B e₁ e₃ R D W c G) : ℝ) ≤ 99 * (max 0 (gI W r : ℝ) + kI' c.B tm R D G r) := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have := max_le v0 g
    norm_num at h ⊢; linarith only [h, T, this, k]
  · have h : (100 * 2 ^ 53 * (toI ρ c.B e₁ e₃ R D W c G) : ℝ) ≤ 99 * (kI' c.B tm R D G r) := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    norm_num at h ⊢; linarith only [h, T, k]

end Mathri.Special.BesselN.F64
