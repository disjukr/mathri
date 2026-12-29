/-
Orders `0 ≤ a ≤ 1/2` and `x²/4 ≤ 137/1440`, down to `x = 0`: `J_a > 0 > Y_a` (`low_neg`) and `J/3 ≤ x·Y' - |x·J'|` (`low_key`), by the Wronskian and
`J_a·J_{-a} ≤ sin(πa)/(πa)`. So errors relative to `J` and `Y` come out at most 7/2 times as large in `J_{±a}` and `Y_{±a}` (`low_refl`).
-/
module

public import Mathri.Special.BesselJV.Refl
public import Mathri.Special.BesselJV.SmallY
public import Mathri.Special.BesselJV.Row0
import Mathri.Special.BesselJV.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Filter Topology Mathri.Special.BesselN Mathri.Special.BesselV

/-- `gE v (-y)` against its first terms. -/
theorem gE_alt {v y : ℝ} (hv : -1 / 2 ≤ v) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2) :
    (1 - y / (v + 1)) * (Real.Gamma (v + 1))⁻¹ ≤ gE v (-y) ∧ gE v (-y) ≤ (Real.Gamma (v + 1))⁻¹ := by
  have g0 : ∀ k : ℕ, 0 < Real.Gamma (v + k + 1) := fun k => Real.Gamma_pos_of_pos (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith only [this, hv])
  have h := (gc_summable v (-y)).hasSum.tendsto_sum_nat
  rw [show ∑' k, gc v k * (-y) ^ k = gE v (-y) from (gE_eq _ _).symm] at h
  have h : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * (gc v i * y ^ i)) atTop (𝓝 (gE v (-y))) :=
    h.congr fun n => sum_congr rfl fun i _ => by rw [neg_pow]; ring
  have a : Antitone fun i : ℕ => gc v i * y ^ i := antitone_nat_of_succ_le fun k => by
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have g := g0 k
    have p : 0 < v + k + 1 := by linarith only [k0, hv]
    have e : gc v (k + 1) = gc v k / ((k + 1) * (v + k + 1)) := by
      rw [gc, gc, Nat.factorial_succ, show v + ((k + 1 : ℕ) : ℝ) + 1 = v + k + 1 + 1 by push_cast; ring, Real.Gamma_add_one p.ne']
      push_cast; field_simp
    have c0 : 0 ≤ gc v k * y ^ k := by rw [gc]; positivity
    rw [e, pow_succ, show gc v k / ((k + 1) * (v + k + 1)) * (y ^ k * y) = gc v k * y ^ k * (y / ((k + 1) * (v + k + 1))) by ring]
    refine mul_le_of_le_one_right c0 ((div_le_one (by positivity)).2 (y1.trans ?_))
    have := mul_le_mul (by linarith only [k0] : (1 : ℝ) ≤ k + 1) (by linarith only [k0, hv] : (1 / 2 : ℝ) ≤ v + k + 1) (by norm_num) (by positivity)
    linarith only [this]
  have p : 0 < v + 1 := by linarith only [hv]
  have c0 : gc v 0 = (Real.Gamma (v + 1))⁻¹ := by rw [gc]; simp
  have c1 : gc v 1 = (Real.Gamma (v + 1))⁻¹ / (v + 1) := by
    rw [gc, show v + ((1 : ℕ) : ℝ) + 1 = v + 1 + 1 by push_cast; ring, Real.Gamma_add_one p.ne']; simp; ring
  constructor
  · have := a.alternating_series_le_tendsto h 1
    rw [show 2 * 1 = 0 + 1 + 1 by rfl, sum_range_succ, sum_range_succ, sum_range_zero, c0, zero_add, c1] at this
    refine (le_of_eq ?_).trans this
    ring
  · have := a.tendsto_le_alternating_series h 0
    rw [show 2 * 0 + 1 = 0 + 1 by rfl, sum_range_succ, sum_range_zero, c0] at this
    refine this.trans (le_of_eq ?_)
    ring

/-- `1/Γ(1 + a)` and `cos(πa)`, `2a = s`, by the polynomials. -/
private theorem gc_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |ev1 s gamP0 / 2 ^ 72 - (Real.Gamma (s / 2 + 1))⁻¹| ≤ 1 / 2 ^ 48 ∧ |ev1 s cosP / 2 ^ 72 - Real.cos (Real.pi * (s / 2))| ≤ 1 / 2 ^ 50 := by
  constructor
  · rcases h0.eq_or_lt with rfl | h
    · rw [zero_div, zero_add, Real.Gamma_one, gamP0, ev1]; norm_num
    · have := (gamP_near h h1 (i := 0) rfl).1
      rw [gh, SD] at this
      push_cast at this
      rw [Nat.factorial_zero, Nat.cast_one, one_mul, add_zero] at this
      refine this.trans ?_
      linarith only [h1]
  · refine (cosP_near h0 h1).trans ?_
    linarith only [h1]

private def e1 (u v : ℤ) : List ℤ :=
  mulF (mulF (ax 1 gamP0 [2 ^ 24]) (ax 1 gamP0 [2 ^ 24])) (mulF [u, v] (ax (-3183) (ax 1 cosP [-2 ^ 22]) [3334 * 2 ^ 72, 5000 * 2 ^ 72]))

private theorem e1_lo : absF 0 1 2 (2182 * 10 ^ 4 * 2 ^ 216) (ax 1 (e1 10000 (-8890)) [-1000 * 10 ^ 4 * 2 ^ 216]) = true := by decide +kernel
private theorem gam_le : absF 0 1 1 (2 * 2 ^ 72) (ax 20 gamP0 [-21 * 2 ^ 72]) = true := by decide +kernel

/-- `y^a` below the chords of `(137/1440)^a`. -/
private theorem pow_chord {a y : ℝ} (y0 : 0 < y) (y1 : y ≤ 137 / 1440) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) :
    (a ≤ 1 / 4 → y ^ a ≤ (10000 - 8890 * (2 * a)) / 10000) ∧ (1 / 4 ≤ a → y ^ a ≤ (8025 - 4940 * (2 * a)) / 10000) := by
  have m := Real.rpow_le_rpow y0.le y1 a0
  have c := convexOn_rpow_left (b := 137 / 1440) (by norm_num)
  have q : (137 / 1440 : ℝ) ^ (1 / 4 : ℝ) ≤ 5555 / 10000 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h : (137 / 1440 : ℝ) ^ (1 / 2 : ℝ) ≤ 3085 / 10000 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  constructor <;> intro k <;> refine m.trans ?_
  · have := c.2 (Set.mem_univ 0) (Set.mem_univ (1 / 4)) (by linarith only [k] : 0 ≤ 1 - 4 * a) (by linarith only [a0] : 0 ≤ 4 * a) (by ring)
    simp only [smul_eq_mul, Real.rpow_zero] at this
    rw [show (1 - 4 * a) * 0 + 4 * a * (1 / 4) = a by ring] at this
    linarith only [this, mul_le_mul_of_nonneg_left q (by linarith only [a0] : 0 ≤ 4 * a)]
  · have := c.2 (Set.mem_univ (1 / 4)) (Set.mem_univ (1 / 2)) (by linarith only [a1] : 0 ≤ 2 - 4 * a) (by linarith only [k] : 0 ≤ 4 * a - 1) (by ring)
    simp only [smul_eq_mul] at this
    rw [show (2 - 4 * a) * (1 / 4) + (4 * a - 1) * (1 / 2) = a by ring] at this
    linarith only [this, mul_le_mul_of_nonneg_left q (by linarith only [a1] : 0 ≤ 2 - 4 * a), mul_le_mul_of_nonneg_left h (by linarith only [k] : 0 ≤ 4 * a - 1)]

/-- `Σ_j (-137/23040)^j·h_j` over `23040^length`. -/
private def hor : List (List ℤ × ℕ) → List ℤ
  | [] => []
  | h :: L => ax (23040 ^ (L.length + 1)) h.1 (ax (-137) (hor L) [])

private theorem hor_ev (s : ℝ) : ∀ (L : List (List ℤ × ℕ)) (j : ℕ),
    suV s (137 / 1440) j L = (-(137 / 1440)) ^ j / (2 ^ 48 * 16 ^ j) * (ev1 s (hor L) / 23040 ^ L.length)
  | [], j => by simp [suV, hor, ev1]
  | h :: L, j => by
    rw [suV, hor_ev s L (j + 1), hor, ax_ev, ax_ev, ev1, coV, List.length_cons]
    push_cast
    field_simp
    ring

/-- `2·(…) - cos(πa)/Γ(1 + a)`, over `2^144·23040^22`. -/
private def nP (k : ℕ) : List ℤ := ax (2 ^ (k + 96)) (hor Row0.row) (mulF [-23040 ^ 22] (mulF (ax 1 cosP [-2 ^ 22]) (ax 1 gamP0 [-2 ^ 24])))

private theorem nP_lo : absF 0 1 2 (4 * 2 ^ 144 * 23040 ^ 22) (ax 10 (nP 1) [5 * 2 ^ 144 * 23040 ^ 22]) = true := by decide +kernel
private theorem nP_hi : absF 1 2 2 (9 * 2 ^ 144 * 23040 ^ 22) (ax 10 (nP 2) [11 * 2 ^ 144 * 23040 ^ 22]) = true := by decide +kernel
private theorem e_row : rowE 0 (137 / 1440) Row0.row ≤ 1 / 1000 := by decide +kernel

private theorem pi_lo : (3183 / 10000 : ℝ) ≤ 1 / Real.pi := by
  rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d4]

section
variable {a : ℝ}

private theorem cos_nn (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : 0 ≤ Real.cos (Real.pi * a) := by
  have hp := Real.pi_pos
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [mul_nonneg hp.le a0, hp], by linarith only [mul_le_mul_of_nonneg_left a1 hp.le]⟩

/-- `G = 1/Γ(1 + a)`: `G²·y^a` against what is left of the Wronskian. -/
private theorem key_num (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 137 / 1440) :
    (Real.Gamma (a + 1))⁻¹ ≤ 116 / 100 ∧ (a ≤ 1 / 4 → (Real.Gamma (a + 1))⁻¹ ^ 2 * y ^ a * (a + 1 / 3 - Real.cos (Real.pi * a) * (1 / Real.pi)) ≤ 1 / Real.pi) := by
  obtain ⟨g, c⟩ := gc_near (s := 2 * a) (by linarith only [a0]) (by linarith only [a1])
  rw [show 2 * a / 2 = a by ring] at g c
  have G0 : 0 < (Real.Gamma (a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have g := (abs_le.1 g).1
  have c := (abs_le.1 c).2
  have c0 := cos_nn a0 a1
  have Y0 := Real.rpow_pos_of_pos y0 a
  have lo := e1_lo
  constructor
  · have := (abs_le.1 (absF_spec one_pos one_pos (x := 2 * a) (by push_cast; linarith only [a0]) (by push_cast; linarith only [a1]) gam_le)).2
    rw [ax_ev, ev1, ev1] at this; push_cast at this
    linarith only [this, g]
  intro h
  set G := (Real.Gamma (a + 1))⁻¹
  set C := Real.cos (Real.pi * a)
  set P := ev1 (2 * a) gamP0 with hP
  set Q := ev1 (2 * a) cosP with hQ
  rcases le_total (a + 1 / 3 - C * (1 / Real.pi)) 0 with n | n
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) n).trans (by have := Real.pi_pos; positivity)
  have E : a + 1 / 3 - C * (1 / Real.pi) ≤ (-3183 * (Q - 2 ^ 22) + (3334 * 2 ^ 72 + 5000 * 2 ^ 72 * (2 * a))) / (10000 * 2 ^ 72) := by
    have := mul_le_mul_of_nonneg_left pi_lo c0
    linarith only [this, c]
  have F : G ^ 2 ≤ ((P + 2 ^ 24) / 2 ^ 72) ^ 2 := pow_le_pow_left₀ G0.le (by linarith only [g]) 2
  have key : ∀ u v : ℝ, y ^ a ≤ (u + v * (2 * a)) / 10000 → (P + 2 ^ 24) * (P + 2 ^ 24) * ((u + v * (2 * a)) *
      (-3183 * (Q - 2 ^ 22) + (3334 * 2 ^ 72 + 5000 * 2 ^ 72 * (2 * a)))) ≤ 3182 * 10 ^ 4 * 2 ^ 216 → G ^ 2 * y ^ a * (a + 1 / 3 - C * (1 / Real.pi)) ≤ 1 / Real.pi := by
    intro u v h k
    refine (mul_le_mul (mul_le_mul F h Y0.le (by positivity)) E n (mul_nonneg (by positivity) (Y0.le.trans h))).trans (le_trans ?_ pi_lo)
    rw [show ((P + 2 ^ 24) / 2 ^ 72) ^ 2 * ((u + v * (2 * a)) / 10000) * ((-3183 * (Q - 2 ^ 22) + (3334 * 2 ^ 72 + 5000 * 2 ^ 72 * (2 * a))) / (10000 * 2 ^ 72)) =
      (P + 2 ^ 24) * (P + 2 ^ 24) * ((u + v * (2 * a)) * (-3183 * (Q - 2 ^ 22) + (3334 * 2 ^ 72 + 5000 * 2 ^ 72 * (2 * a)))) / (10 ^ 8 * 2 ^ 216) by ring,
      div_le_iff₀ (by positivity)]
    exact k.trans (by norm_num)
  refine key 10000 (-8890) (((pow_chord y0 y1 a0 a1).1 h).trans (le_of_eq (by ring))) ?_
  have := (abs_le.1 (absF_spec two_pos one_pos (x := 2 * a) (by push_cast; linarith only [a0]) (by push_cast; linarith only [h]) lo)).2
  rw [ax_ev, e1, mulF_ev, mulF_ev, mulF_ev, ax_ev, ax_ev, ax_ev, ← hP, ← hQ] at this
  simp only [ev1] at this; push_cast at this
  linarith only [this]

private theorem ni (a0 : 0 < a) (a1 : a ≤ 1 / 2) : NI a ∧ 0 < Real.sin (Real.pi * a) := by
  have hp := Real.pi_pos
  have s0 : 0 < Real.sin (Real.pi * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [mul_le_mul_of_nonneg_left a1 hp.le, hp])
  have := ni_of (m := 0) s0.ne'
  rw [Nat.cast_zero, zero_add] at this
  exact ⟨this, s0⟩

/-- `cos(πa)/π ≤ a·cot(πa)`. -/
private theorem cC_ge (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : Real.cos (Real.pi * a) * (1 / Real.pi) ≤ cC a := by
  rcases a0.eq_or_lt with rfl | h
  · rw [cC, ite_eq_left rfl]; simp
  · have s0 := (ni h a1).2
    have := Real.sin_le (mul_nonneg Real.pi_pos.le a0)
    rw [cC, ite_eq_right h.ne', show a * (Real.cos (Real.pi * a) / Real.sin (Real.pi * a)) = Real.cos (Real.pi * a) * (a / Real.sin (Real.pi * a)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (cos_nn a0 a1)
    rw [div_le_div_iff₀ Real.pi_pos s0]; linarith only [this]

/-- `J_a` and `x·J_{a+1}`. -/
theorem j_bd (a0 : 0 ≤ a) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 1440) :
    (1 - x ^ 2 / 4) * ((x / 2) ^ a * (Real.Gamma (a + 1))⁻¹) ≤ jV a x ∧ jV a x ≤ (x / 2) ^ a * (Real.Gamma (a + 1))⁻¹ ∧ 0 ≤ x * jV (a + 1) x ∧
      x * jV (a + 1) x ≤ x ^ 2 / 2 * ((x / 2) ^ a * (Real.Gamma (a + 1))⁻¹) := by
  have t0 := half_pos hx
  have T := Real.rpow_pos_of_pos t0 a
  have y0 : 0 ≤ x ^ 2 / 4 := by positivity
  have a2 : 1 ≤ a + 1 := by linarith only [a0]
  have G0 : 0 < (Real.Gamma (a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have b := gE_alt (v := a) (by linarith only [a0]) y0 (by linarith only [y1])
  have d := gE_alt (v := a + 1) (by linarith only [a0]) y0 (by linarith only [y1])
  have G1 : (Real.Gamma (a + 1 + 1))⁻¹ ≤ (Real.Gamma (a + 1))⁻¹ := by
    rw [Real.Gamma_add_one (by linarith only [a0] : a + 1 ≠ 0), mul_inv]
    exact mul_le_of_le_one_left G0.le (inv_le_one_of_one_le₀ a2)
  have G2 : 0 < (Real.Gamma (a + 1 + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have e : x * jV (a + 1) x = x ^ 2 / 2 * ((x / 2) ^ a * gE (a + 1) (-(x ^ 2 / 4))) := by
    rw [jV, Real.rpow_add_one t0.ne']; ring
  have q : x ^ 2 / 4 / (a + 1 + 1) ≤ 1 := (div_le_one (by linarith only [a0])).2 (by linarith only [a0, y1])
  refine ⟨?_, mul_le_mul_of_nonneg_left b.2 T.le, ?_, ?_⟩
  · rw [jV, show (1 - x ^ 2 / 4) * ((x / 2) ^ a * (Real.Gamma (a + 1))⁻¹) = (x / 2) ^ a * ((1 - x ^ 2 / 4) * (Real.Gamma (a + 1))⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ?_ G0.le).trans b.1) T.le
    linarith only [div_le_self y0 a2]
  · rw [e]
    have := (mul_nonneg (sub_nonneg.2 q) G2.le).trans d.1
    positivity
  · rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d.2.trans G1) T.le) (by positivity)

/-- `1/Γ(a + 1)` on the row. -/
theorem gam_bd (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : 19 / 20 ≤ (Real.Gamma (a + 1))⁻¹ + 1 / 2 ^ 48 ∧ (Real.Gamma (a + 1))⁻¹ ≤ 23 / 20 + 1 / 2 ^ 40 := by
  obtain ⟨g, -⟩ := gc_near (s := 2 * a) (by linarith only [a0]) (by linarith only [a1])
  rw [show 2 * a / 2 = a by ring] at g
  have h := abs_le.1 (absF_spec one_pos one_pos (x := 2 * a) (by push_cast; linarith only [a0]) (by push_cast; linarith only [a1]) gam_le)
  rw [ax_ev, ev1, ev1] at h; push_cast at h
  have g := abs_le.1 g
  constructor
  · linarith only [h.1, g.2]
  · linarith only [h.2, g.1]

theorem low_pos (a0 : 0 ≤ a) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 1440) : 0 < jV a x := by
  have G0 : 0 < (Real.Gamma (a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have T := Real.rpow_pos_of_pos (half_pos hx) a
  exact lt_of_lt_of_le (mul_pos (by linarith only [y1]) (by positivity)) (j_bd a0 hx y1).1

/-- The logarithm's part, `2·t^{2a}·Φ(-a)`, at `t² = 137/1440`. -/
private theorem phi_ge (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {t : ℝ} (t0 : 0 < t) (ht : t ^ 2 = 137 / 1440) :
    (a ≤ 1 / 4 → 1778 / 1000 ≤ t ^ a * t ^ a * (2 * phi (-a) t)) ∧ (1 / 4 ≤ a → 889 / 1000 ≤ t ^ a * t ^ a * (2 * phi (-a) t)) := by
  have w := pow_chord (y := 137 / 1440) (by norm_num) le_rfl a0 a1
  have e : t ^ a * t ^ a = (137 / 1440 : ℝ) ^ a := by rw [← ht, ← Real.mul_rpow t0.le t0.le, sq]
  rcases a0.eq_or_lt with rfl | h
  · refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
    have q := (pow_chord (a := 1 / 4) (y := 137 / 1440) (by norm_num) le_rfl (by norm_num) (by norm_num)).1 le_rfl
    have l := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 137 / 1440) (1 / 4))
    rw [Real.log_rpow (by norm_num), ← ht, Real.log_pow] at l
    rw [ht] at l
    rw [neg_zero, phi, ite_eq_left rfl, Real.rpow_zero]
    push_cast at l
    linarith only [l, q]
  · have p : t ^ a * t ^ a * (2 * phi (-a) t) = (1 - (137 / 1440 : ℝ) ^ a) / a := by
      have T := Real.rpow_pos_of_pos t0 a
      rw [← e, phi, ite_eq_right (neg_ne_zero.2 h.ne'), show 2 * -a = -(a + a) by ring, Real.rpow_neg t0.le, Real.rpow_add t0]
      field_simp; ring
    rw [p]
    constructor <;> intro k <;> rw [le_div_iff₀ h]
    · linarith only [w.1 k]
    · linarith only [w.2 k, k]

/-- `Y_a < 0` at `x²/4 = 137/1440`, from the row. -/
private theorem neg_at (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (hy : x ^ 2 / 4 = 137 / 1440) : yV a x < 0 := by
  have t0 := half_pos hx
  have T := Real.rpow_pos_of_pos t0 a
  have ht : (x / 2) ^ 2 = 137 / 1440 := by rw [← hy]; ring
  have r : |yF Row0.row 0 a (2 * a) x| ≤ (rowE 0 (137 / 1440) Row0.row : ℚ) := by
    have R : ∀ s : ℝ, 0 < s → s ≤ 1 → |yF Row0.row 0 ((1 : ℤ) * s / 2) s x| ≤ (rowE 0 (137 / 1440) Row0.row : ℚ) := fun s s0 s1 => by
      rw [Int.cast_one, one_mul]
      exact yV_row (side_pos s0 s1) (by push_cast; ring) Row0.row_ok (Nat.zero_le _) hx (by rw [hy]; norm_num) (by norm_num [Row0.row])
    rcases a0.eq_or_lt with rfl | h
    · rw [mul_zero]; exact yV_row0 hx one_ne_zero R
    · have := R (2 * a) (by linarith only [h]) (by linarith only [a1])
      rwa [show ((1 : ℤ) : ℝ) * (2 * a) / 2 = a by push_cast; ring] at this
  have r := (abs_le.1 (r.trans (by exact_mod_cast e_row : ((rowE 0 (137 / 1440) Row0.row : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ)))).2
  rw [yF, hy, Nat.cast_zero, zero_add, pow_zero, one_mul, hor_ev, pow_zero, pow_zero] at r
  push_cast at r
  obtain ⟨g, c⟩ := gc_near (s := 2 * a) (by linarith only [a0]) (by linarith only [a1])
  rw [show 2 * a / 2 = a by ring] at g c
  have g := (abs_le.1 g).2
  have c := (abs_le.1 c).2
  have c0 := cos_nn a0 a1
  have k := cC_ge a0 a1
  have J := (j_bd a0 hx hy.le).1
  have G0 : 0 < (Real.Gamma (a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have w := phi_ge a0 a1 t0 ht
  have len : Row0.row.length = 22 := rfl
  rw [len] at r
  have lo := nP_lo
  have hi := nP_hi
  set G := (Real.Gamma (a + 1))⁻¹
  set C := Real.cos (Real.pi * a)
  set P := ev1 (2 * a) gamP0 with hP
  set Q := ev1 (2 * a) cosP with hQ
  set H := ev1 (2 * a) (hor Row0.row) with hH
  have Gl : 0 ≤ (P - 2 ^ 24) / 2 ^ 72 := by
    have := (abs_le.1 (absF_spec one_pos one_pos (x := 2 * a) (by push_cast; linarith only [a0]) (by push_cast; linarith only [a1]) gam_le)).1
    rw [ax_ev, ← hP, ev1, ev1] at this; push_cast at this
    exact div_nonneg (by linarith only [this]) (by positivity)
  have key : ∀ q m : ℝ, 0 ≤ m → m ≤ 1 → m ≤ 9 / 10 * (3183 / 10000) * q → q ≤ (x / 2) ^ a * (x / 2) ^ a * (2 * phi (-a) (x / 2)) →
      H / 23040 ^ 22 / 2 ^ 48 - m * (((Q - 2 ^ 22) / 2 ^ 72) * ((P - 2 ^ 24) / 2 ^ 72)) ≤ -1 / 100 → yV a x < 0 := by
    intro q m m0 m1 mq hq h
    have f : (x / 2) ^ a * (cC a * (jV a x * lam a (x / 2))) ≤ -(m * (C * G)) := by
      have q0 : 0 ≤ q := by linarith only [m0, mq]
      have p0 : 0 ≤ 2 * phi (-a) (x / 2) := by
        by_contra n
        have := mul_neg_of_pos_of_neg (mul_pos T T) (not_le.1 n)
        linarith only [this, hq, q0]
      have j : 9 / 10 * ((x / 2) ^ a * G) ≤ jV a x := (mul_le_mul_of_nonneg_right (by rw [hy]; norm_num) (by positivity)).trans J
      have k' : 3183 / 10000 * C ≤ cC a := by linarith only [k, mul_le_mul_of_nonneg_left pi_lo c0]
      have m1 := mul_le_mul k' j (by positivity) ((by positivity : 0 ≤ 3183 / 10000 * C).trans k')
      have m2 := mul_le_mul_of_nonneg_left m1 T.le
      have m3 := mul_le_mul_of_nonneg_right m2 p0
      have m4 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 9 / 10 * (3183 / 10000) * (C * G))
      have m5 := mul_le_mul_of_nonneg_right mq (by positivity : 0 ≤ C * G)
      rw [lam]
      linarith only [m3, m4, m5]
    have f2 : m * (((Q - 2 ^ 22) / 2 ^ 72) * ((P - 2 ^ 24) / 2 ^ 72)) ≤ m * (C * G) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by linarith only [c]) Gl).trans (mul_le_mul_of_nonneg_left (by linarith only [g]) c0)) m0
    have : (x / 2) ^ a * yV a x < 0 := by linarith only [r, f, f2, h, m0]
    exact (pos_iff_neg_of_mul_neg this).1 T
  have fin : ∀ k : ℕ, k = 1 ∨ k = 2 → 10 * ev1 (2 * a) (nP k) ≤ -2 * (2 ^ 144 * 23040 ^ 22) / 2 →
      H / 23040 ^ 22 / 2 ^ 48 - 1 / 2 ^ k * (((Q - 2 ^ 22) / 2 ^ 72) * ((P - 2 ^ 24) / 2 ^ 72)) ≤ -1 / 100 := by
    intro k hk h
    have e : ev1 (2 * a) (nP k) = 2 ^ k * (2 ^ 144 * 23040 ^ 22) * (H / 23040 ^ 22 / 2 ^ 48 - 1 / 2 ^ k * (((Q - 2 ^ 22) / 2 ^ 72) * ((P - 2 ^ 24) / 2 ^ 72))) := by
      rw [nP, ax_ev, mulF_ev, mulF_ev, ax_ev, ax_ev, ← hP, ← hQ, ← hH]
      simp only [ev1]; push_cast
      field_simp; ring
    rw [e] at h
    rcases hk with rfl | rfl
    · linarith only [h]
    · linarith only [h]
  rcases le_total a (1 / 4) with h | h
  · refine key _ (1 / 2 ^ 1) (by norm_num) (by norm_num) (by norm_num) (w.1 h) (fin 1 (.inl rfl) ?_)
    have := (abs_le.1 (absF_spec two_pos one_pos (x := 2 * a) (by push_cast; linarith only [a0]) (by push_cast; linarith only [h]) lo)).2
    rw [ax_ev] at this; simp only [ev1] at this; push_cast at this
    linarith only [this]
  · refine key _ (1 / 2 ^ 2) (by norm_num) (by norm_num) (by norm_num) (w.2 h) (fin 2 (.inr rfl) ?_)
    have := (abs_le.1 (absF_spec two_pos (by norm_num) (x := 2 * a) (by push_cast; linarith only [h]) (by push_cast; linarith only [a1]) hi)).2
    rw [ax_ev] at this; simp only [ev1] at this; push_cast at this
    linarith only [this]

/-- **`Y_a < 0`**, as `Y/J` increases. -/
theorem low_neg (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 1440) : yV a x < 0 := by
  set z : ℝ := Real.sqrt (4 * (137 / 1440)) with hz
  have z2 : z ^ 2 / 4 = 137 / 1440 := by rw [hz, Real.sq_sqrt (by norm_num)]; norm_num
  have z0 : 0 < z := Real.sqrt_pos.2 (by norm_num)
  have xz : x ≤ z := Real.le_sqrt_of_sq_le (by linarith only [y1])
  have J : ∀ u ∈ Set.Icc x z, 0 < jV a u := fun u hu => low_pos a0 (hx.trans_le hu.1) (by
    have := pow_le_pow_left₀ (hx.le.trans hu.1) hu.2 2
    linarith only [this, z2])
  have d : ∀ u ∈ Set.Icc x z, HasDerivAt (fun u => yV a u / jV a u) (2 / Real.pi / (u * jV a u ^ 2)) u := fun u hu => by
    have u0 := hx.trans_le hu.1
    have j := J u hu
    refine ((yV_eq (.inl a0) u0).1.div (jV_has a u0) j.ne').congr_deriv ?_
    rw [← wr_jv a0 u0]; field_simp
  have m : MonotoneOn (fun u => yV a u / jV a u) (Set.Icc x z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu := interior_subset hu
    rw [(d u hu).deriv]
    have := hx.trans_le hu.1
    have := Real.pi_pos
    positivity
  have h := m (Set.left_mem_Icc.2 xz) (Set.right_mem_Icc.2 xz) xz
  have n := div_neg_of_neg_of_pos (neg_at a0 a1 z0 z2) (J z (Set.right_mem_Icc.2 xz))
  have := (div_neg_iff.1 (h.trans_lt n))
  have j := J x (Set.left_mem_Icc.2 xz)
  rcases this with h | h
  · exact absurd j (not_lt.2 h.2.le)
  · exact h.1

/-- `a·J_a·|Y_a|` is at most half of the Wronskian. -/
private theorem prod_le (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 1440) :
    a * (jV a x * -yV a x) ≤ 1 / Real.pi - Real.cos (Real.pi * a) * (1 / Real.pi) * jV a x ^ 2 := by
  have t0 := half_pos hx
  have y0 : 0 ≤ x ^ 2 / 4 := by positivity
  have j0 := low_pos a0 hx y1
  have jl := (j_bd a0 hx y1).2.1
  have pp : 0 < 1 / Real.pi := by have := Real.pi_pos; positivity
  rcases a0.eq_or_lt with rfl | h
  · rw [Real.rpow_zero, zero_add, Real.Gamma_one, inv_one, one_mul] at jl
    rw [zero_mul, mul_zero, Real.cos_zero, one_mul]
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) j0.le jl) pp.le
    linarith only [this]
  obtain ⟨n, s0⟩ := ni h a1
  have k := cC_ge a0 a1
  rw [cC, ite_eq_right h.ne'] at k
  have G0 : 0 < (Real.Gamma (a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have T := Real.rpow_pos_of_pos t0 a
  have T' := Real.rpow_pos_of_pos t0 (-a)
  have b := (gE_alt (v := -a) (by linarith only [a1]) y0 (by linarith only [y1])).2
  have p : jV a x * jV (-a) x ≤ Real.sin (Real.pi * a) / (Real.pi * a) := by
    have b' : jV (-a) x ≤ (x / 2) ^ (-a) * (Real.Gamma (-a + 1))⁻¹ := mul_le_mul_of_nonneg_left b T'.le
    have g : 0 < (Real.Gamma (-a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a1]))
    refine (mul_le_mul_of_nonneg_left b' j0.le).trans ((mul_le_mul_of_nonneg_right jl (by positivity)).trans (le_of_eq ?_))
    have r := Real.Gamma_mul_Gamma_one_sub a
    have t1 : (x / 2) ^ a * (x / 2) ^ (-a) = 1 := by rw [← Real.rpow_add t0, add_neg_cancel, Real.rpow_zero]
    rw [show (x / 2) ^ a * (Real.Gamma (a + 1))⁻¹ * ((x / 2) ^ (-a) * (Real.Gamma (-a + 1))⁻¹) =
      (x / 2) ^ a * (x / 2) ^ (-a) * ((Real.Gamma (a + 1))⁻¹ * (Real.Gamma (-a + 1))⁻¹) by ring, t1, one_mul, Real.Gamma_add_one h.ne', ← mul_inv,
      show a * Real.Gamma a * Real.Gamma (-a + 1) = a * (Real.Gamma a * Real.Gamma (1 - a)) by rw [show -a + 1 = 1 - a by ring]; ring, r]
    have := Real.pi_pos.ne'
    have := h.ne'
    have := s0.ne'
    field_simp
  have e : a * (jV a x * -yV a x) = a / Real.sin (Real.pi * a) * (jV a x * jV (-a) x) - a * (Real.cos (Real.pi * a) / Real.sin (Real.pi * a)) * jV a x ^ 2 := by
    rw [yV_ni n]; field_simp; ring
  have q := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ a / Real.sin (Real.pi * a))
  have z : ∀ S : ℝ, S ≠ 0 → a / S * (S / (Real.pi * a)) = 1 / Real.pi := fun S hS => by have := Real.pi_pos.ne'; have := h.ne'; field_simp
  rw [z _ s0.ne'] at q
  have r := mul_le_mul_of_nonneg_right k (sq_nonneg (jV a x))
  rw [e]; linarith only [q, r]

/-- **`J/3 ≤ x·Y' - |x·J'|`** for `a ≤ 1/4`, and `x·Y' ≥ a·|Y|`, `x·J' ≥ (a - 3/50)·J`. -/
theorem low_key (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (y2 : x ^ 2 / 4 ≤ 137 / 5040) :
    (a ≤ 1 / 4 → 1 / 3 * jV a x ≤ yD a x - |jD a x|) ∧ a * -yV a x ≤ yD a x ∧ (a - 3 / 50) * jV a x ≤ jD a x := by
  have y0 : 0 < x ^ 2 / 4 := by positivity
  have y1 : x ^ 2 / 4 ≤ 137 / 1440 := y2.trans (by norm_num)
  have t0 := half_pos hx
  have w := wr_jv a0 hx
  have p := prod_le a0 a1 hx y1
  have N := low_neg a0 a1 hx y1
  have j0 := low_pos a0 hx y1
  obtain ⟨b1, b2, b3, b4⟩ := j_bd a0 hx y1
  obtain ⟨n1, n2⟩ := key_num a0 a1 y0 y1
  have pl := pi_lo
  have G0 : 0 < (Real.Gamma (a + 1))⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos (by linarith only [a0]))
  have T := Real.rpow_pos_of_pos t0 a
  have T1 : (x / 2) ^ a ≤ 1 := Real.rpow_le_one t0.le (by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [div_pow]; linarith only [y1]) a0
  have e : (x / 2) ^ a * (x / 2) ^ a = (x ^ 2 / 4) ^ a := by rw [← Real.mul_rpow t0.le t0.le]; congr 1; ring
  have c0 := cos_nn a0 a1
  rw [show 2 / Real.pi = 2 * (1 / Real.pi) by ring] at w
  set J := jV a x
  set Y := yV a x
  set d := yD a x
  set G := (Real.Gamma (a + 1))⁻¹
  have hd : jD a x = a * J - x * jV (a + 1) x := rfl
  set r := x * jV (a + 1) x
  set C := Real.cos (Real.pi * a)
  set q := 1 / Real.pi
  have J1 : J ≤ 116 / 100 := b2.trans ((mul_le_of_le_one_left G0.le T1).trans n1)
  have r1 : r ≤ 544 / 10000 * (116 / 100) := b4.trans (mul_le_mul (by linarith only [y2]) ((mul_le_of_le_one_left G0.le T1).trans n1) (by positivity) (by norm_num))
  have CJ : 0 ≤ C * q * J ^ 2 := by have : 0 ≤ q := by linarith only [pl]
                                    positivity
  rw [hd] at w ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro a4
    have n2 := n2 a4
    refine le_of_mul_le_mul_left ?_ j0
    rcases le_total 0 (a * J - r) with h | h
    · rw [abs_of_nonneg h]
      have m := mul_nonneg b3 (by linarith only [N] : 0 ≤ -Y)
      have m2 := mul_nonneg j0.le b3
      have m3 : J ^ 2 * (a + 1 / 3 - C * q) ≤ q := by
        rcases le_total 0 (a + 1 / 3 - C * q) with u | u
        · refine le_trans (mul_le_mul_of_nonneg_right ?_ u) n2
          refine (pow_le_pow_left₀ j0.le b2 2).trans (le_of_eq ?_)
          rw [← e]; ring
        · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg J) u).trans (by linarith only [pl])
      linarith only [m, m2, m3, w, p]
    · rw [abs_of_nonpos h]
      have m := mul_nonneg (neg_nonneg.2 h) (by linarith only [N] : 0 ≤ -Y)
      have m2 := mul_le_mul J1 (by linarith only [r1, mul_nonneg a0 j0.le] : -(a * J - r) ≤ 544 / 10000 * (116 / 100)) (neg_nonneg.2 h) (by norm_num)
      have m3 := mul_le_mul J1 J1 j0.le (by norm_num)
      linarith only [m, m2, m3, w, pl]
  · refine le_of_mul_le_mul_left ?_ j0
    have m := mul_nonneg b3 (by linarith only [N] : 0 ≤ -Y)
    linarith only [m, w, p, CJ]
  · have B : 0 ≤ (x / 2) ^ a * G := by positivity
    have u := mul_le_mul_of_nonneg_right (by linarith only [y2] : x ^ 2 / 2 ≤ 3 / 50 * (1 - x ^ 2 / 4)) B
    linarith only [u, b1, b4]

/-- **Row 0 below `y = 137/5040`**, for `J_{±a}` and `Y_{±a}`. -/
theorem low_refl (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (y1 : x ^ 2 / 4 ≤ 137 / 5040) {c s ε eJ eY : ℝ}
    (cs : 0 ≤ c ∧ 0 ≤ s ∨ 0 ≤ c ∧ s ≤ 0 ∧ (c ≤ -s ∧ a ≤ 1 / 4 ∨ 1 / 4 ≤ a)) (e1 : |eJ| ≤ ε * jV a x) (e2 : |eY| ≤ ε * -yV a x) :
    |c * eJ - s * eY| ≤ 7 / 2 * ε * aL (c * jV a x - s * yV a x) (c * jD a x - s * yD a x) := by
  have N := low_neg a0 a1 hx (y1.trans (by norm_num))
  have j0 := low_pos a0 hx (y1.trans (by norm_num))
  obtain ⟨k1, k2, k3⟩ := low_key a0 a1 hx y1
  refine refl_low j0 N (cs.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp (fun h => ⟨h.1, k1 h.2⟩) fun h => ⟨?_, ?_⟩⟩) e1 e2
  · exact (mul_le_mul_of_nonneg_right (by linarith only [h]) j0.le).trans k3
  · exact (mul_le_mul_of_nonneg_right (by linarith only [h]) (by linarith only [N])).trans k2
end

end Mathri.Special.BesselJV
