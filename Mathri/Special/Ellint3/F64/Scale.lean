/-
**Scaling of a large `ν`**, `|ν| ≥ 2^249`, `ν' = ν·t²` still that large:

- `ν < 0`: `√|ν|·Π(ν, φ)` is within `2^-62` of `π/2` in the first quadrant (`neg_lim`), so `t·Π(ν')` is `Π(ν)` within a relative `2^-60` (`big_neg`);
- `ν > 1`: `ScalePos.lean`.

It needs `|sin φ| ≥ 2^-62`, as every binary64 `φ ≥ 2^-26` has, and `Δ` not tiny.
-/
module

public import Mathri.Special.Ellint3.F64.Args
import Mathri.Special.Ellint3.F32.Size
import Mathri.Special.Real.EllPRed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real Filter Topology intervalIntegral

variable {ν ν' m X φ t : ℝ}

theorem pi_hi : π ≤ 3.15 := by linarith only [pi_lt_d2]
theorem pi_lo : 3.14 ≤ π := by linarith only [pi_gt_d2]

theorem phi_div (h : Ang m φ) (hd : 1 / 2 ^ 60 ≤ dl m φ) : φ / dl m φ ≤ 1.575 * 2 ^ 60 := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)]
  have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 1.575 * 2 ^ 60)
  norm_num at this ⊢
  linarith only [this, h.p1, pi_hi]

/-- `X(m/ν, φ)` for a large `-ν`. -/
private theorem X_neg (h : Ang m φ) (hd : 1 / 2 ^ 60 ≤ dl m φ) (hν : ν ≤ -2 ^ 249) : |incX (m / ν) m φ| ≤ 1.575 * 2 ^ 60 / -ν := by
  have n0 : 0 < -ν := by linarith only [hν, show (0 : ℝ) < 2 ^ 249 by positivity]
  have D0 : 0 < dl m φ := lt_of_lt_of_le (by positivity) hd
  have := norm_integral_le_of_norm_le_const (a := 0) (b := φ) (C := 1 / -ν * (1 / dl m φ))
    (f := fun θ => m / ν * sin θ ^ 2 * ((1 - m / ν * sin θ ^ 2) * √(1 - m * sin θ ^ 2))⁻¹) fun θ ht => by
      rw [Set.uIoc_of_le h.p0] at ht
      have x1 := (sin_le_of ht.1.le ht.2 h.p1).2
      have x0 := sq_nonneg (sin θ)
      have x2 := sin_sq_le_one θ
      have hD : dl m φ ≤ √(1 - m * sin θ ^ 2) := Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left x1 h.m0])
      have k : m / ν = -(m / -ν) := by rw [div_neg, neg_neg]
      have k0 : 0 ≤ m / -ν := div_nonneg h.m0 n0.le
      have k1 : m / -ν ≤ 1 / -ν := div_le_div_of_nonneg_right h.m1 n0.le
      rw [k, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg k0, abs_of_nonneg x0]
      have y : 1 ≤ 1 - -(m / -ν) * sin θ ^ 2 := by linarith only [mul_nonneg k0 x0]
      have z := mul_le_mul y hD D0.le (zero_le_one.trans y)
      rw [one_mul] at z
      rw [abs_inv, abs_of_pos (D0.trans_le z), ← one_div]
      exact mul_le_mul ((mul_le_of_le_one_right k0 x2).trans k1) (one_div_le_one_div_of_le D0 z) (one_div_nonneg.2 (D0.trans_le z).le) (one_div_nonneg.2 n0.le)
  rw [sub_zero, abs_of_nonneg h.p0] at this
  refine (show |incX (m / ν) m φ| ≤ _ from this).trans ?_
  rw [show 1 / -ν * (1 / dl m φ) * φ = φ / dl m φ / -ν by ring]
  exact div_le_div_of_nonneg_right (phi_div h hd) n0.le

/-- `√(1 + small)`. -/
private theorem sqrt1 {a : ℝ} (a0 : 0 ≤ a) : 1 ≤ √(1 + a) ∧ √(1 + a) ≤ 1 + a := by
  refine ⟨Real.one_le_sqrt.2 (by linarith only [a0]), ?_⟩
  rw [Real.sqrt_le_left (by linarith only [a0])]
  linarith only [a0, sq_nonneg a]

private theorem q_big (hν : ν ≤ -2 ^ 249) : 1.4142 * 2 ^ 124 ≤ √(-ν) :=
  Real.le_sqrt_of_sq_le (le_trans (by norm_num) (show (2 : ℝ) ^ 249 ≤ -ν by linarith only [hν]))

private theorem tiny3 {p q : ℝ} (q0 : 0 ≤ q) (hp : p ≤ 1 / 2 ^ 249) (hq : q ≤ 1 / 2 ^ 249) : p + q + p * q ≤ 1 / 2 ^ 247 := by
  have := mul_le_mul_of_nonneg_right hp q0
  norm_num at *; linarith only [hp, hq, this, q0]

private theorem k_eq (n : ν < 0) : (ν - 1) * (1 - m / ν) = -(-ν * (1 + (1 / -ν + m / -ν + 1 / -ν * (m / -ν)))) := by
  have := n.ne
  field_simp; ring

private theorem x_eq {q C : ℝ} (hq : 0 < q) (h : q * q = -ν) : q * (C / -ν) = C / q := by rw [← h]; field_simp

/-- **`√|ν|·Π`** in the open quadrant. -/
private theorem neg_quad (h : In0 m φ) (hs : 1 / 2 ^ 62 ≤ sin φ) (hd : 1 / 2 ^ 60 ≤ dl m φ) (hν : ν ≤ -2 ^ 249) :
    |√(-ν) * incP ν m φ - π / 2| ≤ 1 / 2 ^ 62 := by
  have n0 : 0 < -ν := by linarith only [hν, show (0 : ℝ) < 2 ^ 249 by positivity]
  have ν0 : ν < 0 := by linarith only [n0]
  have Q := q_big hν
  have QQ := Real.mul_self_sqrt n0.le
  have Q0 : 0 < √(-ν) := lt_of_lt_of_le (by positivity) Q
  have S0 := h.S0
  have hw : 1 - ν * sin φ ^ 2 ≠ 0 := by have := mul_nonneg n0.le (sq_nonneg (sin φ)); intro t; linarith only [this, t]
  have N0 : m / ν ≤ 0 := div_nonpos_of_nonneg_of_nonpos h.m0 ν0.le
  -- `β = √|ν|·(1 + a tiny part)`
  set a := 1 / -ν + m / -ν + 1 / -ν * (m / -ν) with ha
  have i0 : 0 ≤ 1 / -ν := one_div_nonneg.2 n0.le
  have i1 : 1 / -ν ≤ 1 / 2 ^ 249 := one_div_le_one_div_of_le (by positivity) (by linarith only [hν])
  have j0 : 0 ≤ m / -ν := div_nonneg h.m0 n0.le
  have j1 : m / -ν ≤ 1 / 2 ^ 249 := (div_le_div_of_nonneg_right h.m1 n0.le).trans i1
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 / 2 ^ 247 := tiny3 j0 i1 j1
  have hb : bR ν m (sin φ ^ 2) = √(-ν) * √(1 + a) * sin φ := by
    have e : |(ν - 1) * (1 - m / ν)| * sin φ ^ 2 = -ν * (1 + a) * sin φ ^ 2 := by
      rw [abs_of_neg (mul_neg_of_neg_of_pos (by linarith only [ν0]) (by linarith only [N0])), k_eq ν0, neg_neg]
    unfold bR
    rw [e, Real.sqrt_mul (mul_nonneg n0.le (by linarith only [a0])), Real.sqrt_mul n0.le, Real.sqrt_sq S0.le]
  obtain ⟨r1, r2⟩ := sqrt1 a0
  generalize √(1 + a) = R at *
  have R0 : 0 < R := by linarith only [r1]
  have E0 : 0 < dl m φ * cos φ := mul_pos h.D0 h.C0
  have E1 : dl m φ * cos φ ≤ 1 :=
    (mul_le_mul (Real.sqrt_le_one.2 (by linarith only [mul_nonneg h.m0 (sq_nonneg (sin φ))])) (cos_le_one φ) h.C0.le zero_le_one).trans (mul_one 1).le
  have b0 : 0 < √(-ν) * R * sin φ := by positivity
  -- the arctangent
  have at1 : arctan (√(-ν) * R * sin φ / (dl m φ * cos φ)) ≤ π / 2 := (arctan_lt_pi_div_two _).le
  have at2 : π / 2 - 0.70712 / 2 ^ 62 ≤ arctan (√(-ν) * R * sin φ / (dl m φ * cos φ)) := by
    have k := arctan_inv_of_pos (div_pos E0 b0)
    rw [inv_div] at k
    have l : arctan (dl m φ * cos φ / (√(-ν) * R * sin φ)) ≤ dl m φ * cos φ / (√(-ν) * R * sin φ) := arctan_le_self (div_pos E0 b0).le
    have l2 : dl m φ * cos φ / (√(-ν) * R * sin φ) ≤ 0.70712 / 2 ^ 62 := by
      rw [div_le_iff₀ b0]
      have := mul_le_mul (mul_le_mul Q r1 zero_le_one Q0.le) hs (by positivity) (by positivity)
      norm_num at this ⊢; linarith only [this, E1]
    linarith only [k, l, l2]
  have hX := X_neg h.toAng hd hν
  have eT : √(-ν) * incP ν m φ = arctan (√(-ν) * R * sin φ / (dl m φ * cos φ)) / R - √(-ν) * incX (m / ν) m φ := by
    rw [piT h ν0.ne (by linarith only [N0]) hw]
    unfold tR
    rw [ite_eq_left (by linarith only [ν0]), hb]
    field_simp
  have x : |√(-ν) * incX (m / ν) m φ| ≤ 0.2786 / 2 ^ 62 := by
    rw [abs_mul, abs_of_pos Q0]
    refine (mul_le_mul_of_nonneg_left hX Q0.le).trans ?_
    rw [x_eq Q0 QQ, div_le_iff₀ Q0]
    norm_num at Q ⊢; linarith only [Q]
  rw [eT]
  generalize arctan (√(-ν) * R * sin φ / (dl m φ * cos φ)) = A at *
  have A0 : 0 ≤ A := le_trans (by norm_num; linarith only [pi_lo]) at2
  have u1 : A / R ≤ A := div_le_self A0 r1
  have u2 : A * (1 - 1 / 2 ^ 247) ≤ A / R := by
    rw [le_div_iff₀ R0, mul_assoc]
    refine mul_le_of_le_one_right A0 ?_
    have : R ≤ 1 + 1 / 2 ^ 247 := r2.trans (by linarith only [a1])
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 247)
    exact this.trans (by norm_num)
  have x' := abs_le.1 x
  have pp := pi_hi
  rw [abs_le]
  norm_num at x' at2 u2 ⊢
  constructor
  · linarith only [x'.2, at2, u2, at1, pp]
  · linarith only [x'.1, at1, u1]

/-- `Δ` grows towards 0. -/
theorem dl_anti (h : Ang m φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ φ) : dl m φ ≤ dl m θ :=
  Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left (sin_le_of h0 h1 h.p1).2 h.m0])

/-- The same at `π/2`. -/
private theorem neg_top (m0 : 0 ≤ m) (m1 : m < 1) (hd : 1 / 2 ^ 60 ≤ dl m (π / 2)) (hν : ν ≤ -2 ^ 249) :
    |√(-ν) * incP ν m (π / 2) - π / 2| ≤ 1 / 2 ^ 62 := by
  have pp := pi_pos
  have ν0 : ν < 0 := by linarith only [hν, show (0 : ℝ) < 2 ^ 249 by positivity]
  have A := ang_top m0 m1
  have below : ∀ θ, ν * sin θ ^ 2 < 1 := fun θ => by linarith only [mul_nonneg (neg_nonneg.2 ν0.le) (sq_nonneg (sin θ))]
  obtain ⟨e, i, -⟩ := incP_int A (below (π / 2))
  have c : ContinuousWithinAt (fun φ => ∫ θ in (0 : ℝ)..φ, piI ν m θ) (Set.Icc 0 (π / 2)) (π / 2) :=
    (continuousOn_primitive_interval' i Set.left_mem_uIcc) (π / 2) (Set.right_mem_uIcc) |>.mono (by rw [Set.uIcc_of_le A.p0])
  have t : Tendsto (fun φ => |√(-ν) * (∫ θ in (0 : ℝ)..φ, piI ν m θ) - π / 2|) (𝓝[<] (π / 2)) (𝓝 |√(-ν) * (∫ θ in (0 : ℝ)..π / 2, piI ν m θ) - π / 2|) := by
    have hle : 𝓝[<] (π / 2) ≤ 𝓝[Set.Icc 0 (π / 2)] (π / 2) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (show 0 < π / 2 by positivity)]
      exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
    exact (((c.tendsto.mono_left hle).const_mul _).sub_const _).abs
  rw [e]
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT (show 1 < π / 2 by linarith only [pi_lo])] with φ hφ
  have p0 : 0 ≤ φ := by linarith only [hφ.1]
  have a := A.sub p0 hφ.2.le
  have s : 1 / 2 ≤ sin φ := by
    have := mul_le_sin p0 hφ.2.le
    have k : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pp]; linarith only [pi_hi]
    linarith only [this, mul_le_mul_of_nonneg_right k p0, hφ.1]
  rw [← (incP_int a (below φ)).1]
  exact neg_quad ⟨a, by linarith only [s], cos_pos_of_mem_Ioo ⟨by linarith only [p0, pp], hφ.2⟩⟩ (le_trans (by norm_num) s) (hd.trans (dl_anti A p0 hφ.2.le)) hν

/-- What scaling needs of `φ`. -/
structure Sca (m X : ℝ) : Prop where
  m0 : 0 ≤ m
  m1 : m ≤ 1
  X0 : 0 < X
  hs : 1 / 2 ^ 62 ≤ |sin X|
  hc : cos X ≠ 0
  hd : 1 / 2 ^ 60 ≤ dl m X
  dom : X < π / 2 ∨ (m < 1 ∧ 1 / 2 ^ 60 ≤ dl m (π / 2))

theorem Sca.sin_ne (h : Sca m X) : sin X ≠ 0 := fun t => by
  have := h.hs; rw [t, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

theorem sg_abs {r : ℝ} : |((SignType.sign r : SignType) : ℝ)| ≤ 1 := by rcases lt_trichotomy r 0 with t | t | t <;> simp [t]

/-- `X = jπ + r` for `Sca`. -/
theorem Sca.red (h : Sca m X) : ∃ (j : ℕ) (r : ℝ), X = j * π + r ∧ |r| < π / 2 ∧ (j = 0 → r = X) ∧ (X < π / 2 → j = 0) ∧ In0 m |r| ∧
    1 / 2 ^ 62 ≤ sin |r| ∧ 1 / 2 ^ 60 ≤ dl m |r| := by
  obtain ⟨j, r, e, hr, j0, jq⟩ := red_ex h.X0 h.hc
  have i := in_red e hr h.m0 h.m1 h.sin_ne
  have s := (sin_red e).1
  refine ⟨j, r, e, hr, j0, jq, i, ?_, ?_⟩
  · have := h.hs; rwa [(sq_eq_sq_iff_abs_eq_abs _ _).1 s, abs_of_pos i.S0] at this
  · have := h.hd; unfold dl at this ⊢; rwa [s] at this

/-- `√|ν|·Π(φ)` is near a number that does not depend on `ν`, and that is not small against the error. -/
private theorem neg_lim (h : Sca m X) : ∃ L δ : ℝ, 0 ≤ δ ∧ 2 * δ ≤ 1 / 2 ^ 60 * (L - δ) ∧ ∀ {ν : ℝ}, ν ≤ -2 ^ 249 → |√(-ν) * incP ν m X - L| ≤ δ := by
  obtain ⟨j, r, e, hr, j0, jq, i, s, d⟩ := h.red
  have pl := pi_lo
  rcases Nat.eq_zero_or_pos j with q | q
  · have t : r = X := j0 q
    rw [t, abs_of_pos h.X0] at i s d
    exact ⟨π / 2, 1 / 2 ^ 62, by positivity, by norm_num; linarith only [pl], fun hν => neg_quad i s d hν⟩
  · obtain ⟨m1, d1⟩ := h.dom.resolve_left fun t => q.ne' (jq t)
    have J : (1 : ℝ) ≤ j := by exact_mod_cast q
    have sg := abs_le.1 (sg_abs (r := r))
    refine ⟨(2 * j + SignType.sign r) * (π / 2), (2 * j + 1) / 2 ^ 62, by positivity, ?_, fun {ν} hν => ?_⟩
    · have k1 := mul_le_mul_of_nonneg_right (show 2 * (j : ℝ) - 1 ≤ 2 * j + SignType.sign r by linarith only [sg.1]) (show 0 ≤ π / 2 by positivity)
      have k2 := mul_le_mul_of_nonneg_left (show 1.57 ≤ π / 2 by linarith only [pl]) (show 0 ≤ 2 * (j : ℝ) - 1 by linarith only [J])
      norm_num at k2 ⊢
      linarith only [k1, k2, J]
    · have ν0 : ν < 0 := by linarith only [hν, show (0 : ℝ) < 2 ^ 249 by positivity]
      have hw : 1 - ν * sin |r| ^ 2 ≠ 0 := by have := mul_nonneg (neg_nonneg.2 ν0.le) (sq_nonneg (sin |r|)); intro t; linarith only [this, t]
      have E := incP_shift m1 (comp_lim h.m0 m1 (by linarith only [ν0] : ν ≠ 1)) (lim_odd i hw) j
      push_cast at E
      rw [← e] at E
      have a := neg_top h.m0 m1 d1 hν
      have b := neg_quad i s d hν
      rw [E, show √(-ν) * (2 * j * incP ν m (π / 2) + SignType.sign r * incP ν m |r|) - (2 * j + SignType.sign r) * (π / 2) =
        2 * j * (√(-ν) * incP ν m (π / 2) - π / 2) + SignType.sign r * (√(-ν) * incP ν m |r| - π / 2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (2 * (j : ℝ)), abs_mul (SignType.sign r : ℝ), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * j)]
      have u1 := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 2 * j)
      have u2 := (mul_le_of_le_one_left (abs_nonneg (√(-ν) * incP ν m |r| - π / 2)) (sg_abs (r := r))).trans b
      linarith only [u1, u2]

/-- **A large `-ν`.** -/
theorem big_neg (h : Sca m X) (t0 : 0 < t) (hν : ν ≤ -2 ^ 249) (hν' : ν * t ^ 2 ≤ -2 ^ 249) :
    |t * incP (ν * t ^ 2) m X - incP ν m X| ≤ 1 / 2 ^ 60 * incP ν m X := by
  obtain ⟨L, δ, d0, hδ, k⟩ := neg_lim h
  have n0 : 0 < -ν := by linarith only [hν, show (0 : ℝ) < 2 ^ 249 by positivity]
  have Q0 := Real.sqrt_pos.2 n0
  have a := abs_le.1 (k hν)
  have b := abs_le.1 (k hν')
  rw [show -(ν * t ^ 2) = -ν * t ^ 2 by ring, Real.sqrt_mul n0.le, Real.sqrt_sq t0.le] at b
  have key : √(-ν) * |t * incP (ν * t ^ 2) m X - incP ν m X| ≤ √(-ν) * (1 / 2 ^ 60 * incP ν m X) := by
    rw [← abs_of_pos Q0, ← abs_mul, abs_of_pos Q0, abs_le]
    have u := hδ.trans (mul_le_mul_of_nonneg_left (show L - δ ≤ √(-ν) * incP ν m X by linarith only [a.1]) (by positivity))
    constructor
    · linarith only [a.2, b.1, u]
    · linarith only [a.1, b.2, u]
  exact le_of_mul_le_mul_left key Q0

end Mathri.Special.Ellint3.F64
