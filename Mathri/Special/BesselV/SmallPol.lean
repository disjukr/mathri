/-
The polynomials that the certificates of `K_v`, `x ≤ 2`, are about. In row `k`, `v = (k + a)/2` and `n = (k+1)/2`: twice the residuals `R₁`
and `R₂` of `sD_has` (`rA`, `rB`; `rB'` is over `y` in row 0), and the join at `x = 2`. There `K_v(2)` is `T(1, 4v²)` for `v ≤ 1`, and
`K_(v+1)(2) = K_|v-1|(2) + v·K_v(2)` leads on (`jl`): value and slope of the row against it (`jVal`, `jSlope`).
-/
module

public import Mathri.Special.BesselV.MidErr
public import Mathri.Special.BesselV.SmallK
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV

open Mathri.Special.BesselN

/-- `c·b^n`. -/
def yp (n : ℕ) (c : ℤ) : List ℤ := List.replicate n 0 ++ [c]

theorem yp_ev (b : ℝ) (c : ℤ) : ∀ n : ℕ, ev1 b (yp n c) = c * b ^ n
  | 0 => by simp [yp, ev1]
  | n + 1 => by rw [yp, List.replicate_succ, List.cons_append, ev1, ← yp, yp_ev b c n]; push_cast; ring

/-- `2·R₁`. -/
def rA (k : ℕ) (H G : List (List ℤ)) : List (List ℤ) :=
  force2 (dB H) fun H1 => add2 (mul2 [[0, 2]] (dB H1)) (add2 (mul2 [[2 - k], [-1]] H1) (add2 (mul2 [[-2]] H)
    (add2 (mul2 [yp ((k + 1) / 2 - 1) (-((k + 1) / 2 : ℕ))] G) (mul2 [yp ((k + 1) / 2) (-2)] (dB G)))))

/-- `2·R₂`. -/
def rB (k : ℕ) (G : List (List ℤ)) : List (List ℤ) :=
  force2 (dB G) fun G1 => add2 (mul2 [[0, 2]] (dB G1)) (add2 (mul2 [[2 + k], [1]] G1) (mul2 [[-2]] G))

/-- No constant terms in the rows. -/
def heads0 (M : List (List ℤ)) : Bool := M.all fun r => r.headD 0 == 0

def rB' : ℕ → List (List ℤ) → List (List ℤ)
  | 0, G => (rB 0 G).map List.tail
  | k + 1, G => rB (k + 1) G

theorem tail_ev (a b : ℝ) : ∀ M : List (List ℤ), heads0 M = true → ev2 a b M = b * ev2 a b (M.map List.tail)
  | [], _ => by simp [ev2]
  | r :: M, h => by
    rw [heads0, List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, ev2, ev2, tail_ev a b M h.2]
    cases r with
    | nil => simp only [ev1, List.tail_nil]; ring
    | cons c r =>
      have := h.1
      simp only [List.headD_cons, beq_iff_eq] at this
      rw [this, List.tail_cons, ev1]; push_cast; ring

/-- `2^m·T(1, 4u²)`, continued to `v = m + u` for `u = (e + a)/2`, in `a`. -/
def jl (q : List ℤ) (e : ℤ) : ℕ → List ℤ
  | 0 => cmp1 [e * e, 2 * e, 1] q
  | 1 => ax 2 (cmp1 [(2 - e) ^ 2, 2 * e - 4, 1] q) (mul1 [e, 1] (jl q e 0))
  | m + 2 => ax 4 (jl q e m) (mul1 [e + 2 * m + 2, 1] (jl q e (m + 1)))

/-- `2^m` times the value of the row at `x = 2` less the one it should have. -/
def jVal (k : ℕ) (H _G : List (List ℤ)) (q : List ℤ) : List ℤ :=
  ax (-1) (jl q (k % 2 : ℕ) (k / 2)) (ax (2 ^ (k / 2)) (atB1 H) [])

/-- The same for `x·∂/∂x`, times `2^(m+1)`. -/
def jSlope (k : ℕ) (H G : List (List ℤ)) (q : List ℤ) : List ℤ :=
  ax (2 ^ (k / 2)) (ax 4 (atB1 (dB H)) (ax (-1) (mul1 [k, 1] (atB1 H)) (ax (-2) (atB1 G) [])))
    (ax (-1) (mul1 [k, 1] (jl q (k % 2 : ℕ) (k / 2))) (ax 2 (jl q (k % 2 : ℕ) (k / 2 + 1)) []))

theorem rA_ev (k : ℕ) (H G : List (List ℤ)) (a : ℝ) {S : ℝ} (hS : S ≠ 0) (y : ℝ) :
    sR1 ((k + a) / 2) ((k + 1) / 2) (fun y => ev2 a y H / S) (fun y => ev2 a y (dB H) / S) (fun y => ev2 a y (dB (dB H)) / S)
      (fun y => ev2 a y G / S) (fun y => ev2 a y (dB G) / S) y = ev2 a y (rA k H G) / (2 * S) := by
  simp only [rA, force2_eq, add2_ev, mul2_ev, sR1]
  generalize (k + 1) / 2 = n
  simp only [ev2, yp_ev]
  simp only [ev1]
  push_cast
  field_simp
  ring

theorem rB_ev (k : ℕ) (G : List (List ℤ)) (a : ℝ) {S : ℝ} (hS : S ≠ 0) (y : ℝ) :
    sR2 ((k + a) / 2) (fun y => ev2 a y G / S) (fun y => ev2 a y (dB G) / S) (fun y => ev2 a y (dB (dB G)) / S) y =
      ev2 a y (rB k G) / (2 * S) := by
  simp only [rB, force2_eq, add2_ev, mul2_ev, sR2]
  simp only [ev2, ev1]
  push_cast
  field_simp
  ring

/-- `K_v(2)/(√(π/2)·e^(-2)/√2)`. -/
noncomputable def kap (v : ℝ) : ℝ := kV v 2 / gK 2

theorem kap_pos (v : ℝ) : 0 < kap v := div_pos (kV_pos v two_pos) (gK_pos two_pos)

theorem kap_rec (v : ℝ) : kap (v + 2) = kap v + (v + 1) * kap (v + 1) := by
  rw [kap, kV_rec v two_pos, kap, kap]; ring

theorem kap_one (u : ℝ) : kap (1 + u) = kap (1 - u) + u * kap u := by
  have h := kap_rec (u - 1)
  have e : kap (u - 1) = kap (1 - u) := by rw [kap, kap, ← kV_neg, neg_sub]
  rw [show u - 1 + 2 = 1 + u by ring, show u - 1 + 1 = u by ring, e] at h
  exact h

/-- **The values at `x = 2`.** -/
theorem jl_ok {q : List ℤ} {S δ : ℝ} (hq : ∀ v, 0 ≤ v → v ≤ 1 → |ev1 (4 * v ^ 2) q - S * kap v| ≤ δ * kap v) {e : ℤ} {a : ℝ}
    (h0 : 0 ≤ (e + a) / 2) (h1 : (e + a) / 2 ≤ 1) :
    ∀ m : ℕ, |ev1 a (jl q e m) - 2 ^ m * (S * kap (m + (e + a) / 2))| ≤ 2 ^ m * (δ * kap (m + (e + a) / 2))
  | 0 => by
    have h := hq _ h0 h1
    rw [jl, cmp1_ev, show ev1 a [e * e, 2 * e, 1] = 4 * ((e + a) / 2) ^ 2 by simp only [ev1]; push_cast; ring]
    simpa using h
  | 1 => by
    have h := hq _ h0 h1
    have h' := hq (1 - (e + a) / 2) (by linarith only [h1]) (by linarith only [h0])
    have h2 := mul_le_mul_of_nonneg_left h (by linarith only [h0] : 0 ≤ (e : ℝ) + a)
    have ea : |(e : ℝ) + a| = e + a := abs_of_nonneg (by linarith only [h0])
    rw [jl, ax_ev, mul1_ev, jl, cmp1_ev, cmp1_ev, show ev1 a [e * e, 2 * e, 1] = 4 * ((e + a) / 2) ^ 2 by simp only [ev1]; push_cast; ring,
      show ev1 a [(2 - e) ^ 2, 2 * e - 4, 1] = 4 * (1 - (e + a) / 2) ^ 2 by simp only [ev1]; push_cast; ring,
      show ev1 a [e, 1] = e + a by simp only [ev1]; push_cast; ring, Nat.cast_one, kap_one, pow_one]
    generalize kap (1 - (e + a) / 2) = p at *
    generalize kap ((e + a) / 2) = r at *
    generalize ev1 (4 * ((e + a) / 2) ^ 2) q = X at *
    generalize ev1 (4 * (1 - (e + a) / 2) ^ 2) q = Y at *
    have t := abs_add_le (2 * (Y - S * p)) ((e + a) * (X - S * r))
    rw [abs_mul, abs_mul, ea, abs_two] at t
    rw [show ((2 : ℤ) : ℝ) * Y + (e + a) * X - 2 * (S * (p + (e + a) / 2 * r)) = 2 * (Y - S * p) + (e + a) * (X - S * r) by push_cast; ring]
    linarith only [t, h2, h']
  | m + 2 => by
    have i0 := jl_ok hq h0 h1 m
    have i1 := jl_ok hq h0 h1 (m + 1)
    have hr := kap_rec (m + (e + a) / 2)
    have c0 : 0 ≤ (e : ℝ) + a + 2 * m + 2 := by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith only [h0, this]
    have h2 := mul_le_mul_of_nonneg_left i1 c0
    rw [jl, ax_ev, mul1_ev, show ev1 a [e + 2 * (m : ℤ) + 2, 1] = e + a + 2 * m + 2 by simp only [ev1]; push_cast; ring]
    push_cast at i1 h2 ⊢
    rw [show (m : ℝ) + 2 + (e + a) / 2 = m + (e + a) / 2 + 2 by ring, hr]
    rw [show (m : ℝ) + 1 + (e + a) / 2 = m + (e + a) / 2 + 1 by ring] at i1 h2
    generalize kap (m + (e + a) / 2) = p at *
    generalize kap (m + (e + a) / 2 + 1) = r at *
    generalize ev1 a (jl q e m) = X at *
    generalize ev1 a (jl q e (m + 1)) = Y at *
    have t := abs_add_le (4 * (X - 2 ^ m * (S * p))) ((e + a + 2 * m + 2) * (Y - 2 ^ (m + 1) * (S * r)))
    rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at t
    rw [show 4 * X + (e + a + 2 * m + 2) * Y - 2 ^ (m + 2) * (S * (p + (m + (e + a) / 2 + 1) * r)) =
      4 * (X - 2 ^ m * (S * p)) + (e + a + 2 * m + 2) * (Y - 2 ^ (m + 1) * (S * r)) by ring]
    refine t.trans ?_
    have e2 : 2 ^ (m + 2) * (δ * (p + (m + (e + a) / 2 + 1) * r)) = 4 * (2 ^ m * (δ * p)) + (e + a + 2 * m + 2) * (2 ^ (m + 1) * (δ * r)) := by ring
    linarith only [i0, h2, e2]

theorem jVal_ev (k : ℕ) (H G : List (List ℤ)) (q : List ℤ) (a : ℝ) :
    ev1 a (jVal k H G q) = 2 ^ (k / 2) * ev2 a 1 H - ev1 a (jl q (k % 2 : ℕ) (k / 2)) := by
  rw [jVal, ax_ev, ax_ev, atB1_ev, ev1]; push_cast; ring

theorem jSlope_ev (k : ℕ) (H G : List (List ℤ)) (q : List ℤ) (a : ℝ) :
    ev1 a (jSlope k H G q) = 2 ^ (k / 2) * (4 * ev2 a 1 (dB H) - (k + a) * ev2 a 1 H - 2 * ev2 a 1 G)
      - ((k + a) * ev1 a (jl q (k % 2 : ℕ) (k / 2)) - 2 * ev1 a (jl q (k % 2 : ℕ) (k / 2 + 1))) := by
  simp only [jSlope, ax_ev, mul1_ev, atB1_ev]
  simp only [ev1]; push_cast; ring

end Mathri.Special.BesselV
