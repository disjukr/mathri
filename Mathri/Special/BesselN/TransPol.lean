/-
A polynomial in the transition region (`Mathri.Special.BesselN.Trans`) on a cell `S = (L + 1125·a)/1250`, `q = 4b/25`, `a`, `b` in
`[0, 1]`: `pT = Σ M_ij·a^i·b^j/2^50`, `vT' = 2z·∂pT/∂S` (`pV`, the matrix `vM`), and the residual
`4z²·p_SS + 4qz·p_S + S·p` (the matrix `rM`, scaled by `39550781250·2^50`), bounded by a certificate (`cellOK`).
`step` carries a bound of `(μ·E)² + V²` from the right end of a part of the cell to the left; its numbers are checked by `stepOK`.
-/
module

public import Mathri.Special.BesselN.OscRes
public import Mathri.Special.BesselN.Trans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

/-- The derivative in `a`. -/
def dA : List (List ℤ) → List (List ℤ)
  | [] => []
  | _ :: M => ad2 1 ([] :: dA M) M

/-- `(A + C·b)·M`. -/
def mB (A C : ℤ) (M : List (List ℤ)) : List (List ℤ) := M.map fun r => ad1 1 (r.map (A * ·)) (0 :: r.map (C * ·))

/-- `(A + B·a + C·b + D·a·b)·M`. -/
def mAB (A B C D : ℤ) (M : List (List ℤ)) : List (List ℤ) := ad2 1 (mB A C M) ([] :: mB B D M)

theorem dA_has (b : ℝ) : ∀ (M : List (List ℤ)) (a : ℝ), HasDerivAt (fun a => ev2 a b M) (ev2 a b (dA M)) a
  | [], a => by simpa [ev2, dA] using hasDerivAt_const a (0 : ℝ)
  | r :: M, a => by
    have := ((hasDerivAt_id a).mul (dA_has b M a)).const_add (ev1 b r)
    refine this.congr_deriv ?_
    rw [dA, ad2_ev, ev2, ev1]; simp only [id]; push_cast; ring

theorem smul_ev (c : ℤ) (b : ℝ) : ∀ r : List ℤ, ev1 b (r.map (c * ·)) = c * ev1 b r
  | [] => by simp [ev1]
  | x :: r => by rw [List.map_cons, ev1, smul_ev c b r, ev1]; push_cast; ring

theorem mB_ev (A C : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (mB A C M) = (A + C * b) * ev2 a b M
  | [] => by simp [mB, ev2]
  | r :: M => by
    have := mB_ev A C a b M
    simp only [mB] at this
    simp only [mB, List.map_cons, ev2, this, ad1_ev, ev1, smul_ev]
    push_cast; ring

theorem mAB_ev (A B C D : ℤ) (a b : ℝ) (M : List (List ℤ)) : ev2 a b (mAB A B C D M) = (A + B * a + C * b + D * (a * b)) * ev2 a b M := by
  rw [mAB, ad2_ev, ev2, ev1, mB_ev, mB_ev]; push_cast; ring

/-- `140625·2z·∂/∂S`. -/
def vM (L : ℤ) (M : List (List ℤ)) : List (List ℤ) := force2 (dA M) fun D => force2 (mAB 312500 0 (40 * L) 45000 D) fun R => R

/-- `39550781250·(4z²·p_SS + 4qz·p_S + S·p)`. -/
def rM (L : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (vM L (vM L M)) fun D => ad2 2 (mAB (31640625 * L) 35595703125 0 0 M) D

/-- `a` of `S`. -/
noncomputable def aS (L : ℤ) (S : ℝ) : ℝ := (1250 * S - L) / 1125

noncomputable def pT (L : ℤ) (M : List (List ℤ)) (q S : ℝ) : ℝ := ev2 (aS L S) (25 / 4 * q) M / 2 ^ 50

noncomputable def pV (L : ℤ) (M : List (List ℤ)) (q S : ℝ) : ℝ := ev2 (aS L S) (25 / 4 * q) (vM L M) / (140625 * 2 ^ 50)

noncomputable def pR (L : ℤ) (M : List (List ℤ)) (q S : ℝ) : ℝ := ev2 (aS L S) (25 / 4 * q) (rM L M) / (39550781250 * 2 ^ 50)

theorem aS_has (L : ℤ) (S : ℝ) : HasDerivAt (aS L) (10 / 9) S := by
  refine ((((hasDerivAt_id S).const_mul (1250 : ℝ)).sub_const (L : ℝ)).div_const 1125).congr_deriv ?_
  norm_num

theorem vM_ev (L : ℤ) (M : List (List ℤ)) (q S : ℝ) :
    ev2 (aS L S) (25 / 4 * q) (vM L M) = 140625 * (2 * (1 + q * S)) * (10 / 9 * ev2 (aS L S) (25 / 4 * q) (dA M)) := by
  simp only [vM, force2_eq, mAB_ev]
  rw [aS]; push_cast; ring

theorem pT_has (L : ℤ) (M : List (List ℤ)) {q S : ℝ} (hz : 0 < 1 + q * S) :
    HasDerivAt (pT L M q) (pV L M q S / (2 * (1 + q * S))) S := by
  refine (((dA_has (25 / 4 * q) M (aS L S)).comp S (aS_has L S)).div_const _).congr_deriv ?_
  rw [pV, vM_ev]
  have := hz.ne'
  field_simp

theorem pV_has (L : ℤ) (M : List (List ℤ)) {q S : ℝ} (hz : 0 < 1 + q * S) :
    HasDerivAt (pV L M q) (-(S * pT L M q S) / (2 * (1 + q * S)) + pR L M q S / (2 * (1 + q * S))) S := by
  refine (((dA_has (25 / 4 * q) (vM L M) (aS L S)).comp S (aS_has L S)).div_const _).congr_deriv ?_
  have e : ev2 (aS L S) (25 / 4 * q) (rM L M) = 2 * (140625 * (2 * (1 + q * S)) * (10 / 9 * ev2 (aS L S) (25 / 4 * q) (dA (vM L M)))) +
      39550781250 * S * ev2 (aS L S) (25 / 4 * q) M := by
    simp only [rM, force2_eq]
    rw [ad2_ev, vM_ev, mAB_ev]
    have : (L : ℝ) = 1250 * S - 1125 * aS L S := by rw [aS]; ring
    push_cast
    linear_combination 31640625 * ev2 (aS L S) (25 / 4 * q) M * this
  rw [pR, e, pT]
  have := hz.ne'
  field_simp; ring

/-- The certificate of `|pR| ≤ K/2^50` on the cell. -/
def cellOK (m : ℕ) (D : ℤ) (E : List ℤ) (L K : ℤ) (M : List (List ℤ)) : Bool :=
  nnOK m D E ((ad2 1 [[39550781250 * K]] (rM L M)).map (pad m)) && nnOK m D E ((ad2 (-1) [[39550781250 * K]] (rM L M)).map (pad m))

theorem cellOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {L K : ℤ} {M : List (List ℤ)} (h : cellOK m D E L K M = true) {q S : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 4 / 25) (h1 : (L : ℝ) / 1250 ≤ S) (h2 : S ≤ (L + 1125) / 1250) : |pR L M q S| ≤ K / 2 ^ 50 := by
  rw [cellOK, Bool.and_eq_true] at h
  have a0 : 0 ≤ aS L S := by rw [aS]; linarith only [h1]
  have a1 : aS L S ≤ 1 := by rw [aS]; linarith only [h2]
  have x := nnOK_spec h.1 a0 a1 (by positivity : 0 ≤ 25 / 4 * q) (by linarith only [hq1])
  have y := nnOK_spec h.2 a0 a1 (by positivity : 0 ≤ 25 / 4 * q) (by linarith only [hq1])
  rw [pad2_ev, ad2_ev] at x y
  simp only [ev2, ev1] at x y
  push_cast at x y
  rw [pR, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · linarith only [x]
  · linarith only [y]

/-! ## One step of the bound -/

/-- A solution of `Φ' = V/(2z)`, `V' = -S·Φ/(2z)`. -/
def TSol (q : ℝ) (Φ V : ℝ → ℝ) : Prop := ∀ S, 0 < 1 + q * S →
  HasDerivAt Φ (V S / (2 * (1 + q * S))) S ∧ HasDerivAt V (-(S * Φ S) / (2 * (1 + q * S))) S

/-- `(μ·E)² + V² ≤ H` for the errors at `S`. -/
def EB (L : ℤ) (M : List (List ℤ)) (q : ℝ) (Φ V : ℝ → ℝ) (μ H S : ℝ) : Prop :=
  (μ * (Φ S - pT L M q S)) ^ 2 + (V S - pV L M q S) ^ 2 ≤ H

/-- `l ≤ S ≤ h`; `(μ₀, H₀)` at `h` becomes `(μ, H)` on `[l, h]`; `ζ` bounds `z` from below, `κ` the rate; `ρ` the residual. -/
def stepOK (l h μ₀ H₀ μ H ρ ζ κ η t : ℚ) : Bool :=
  decide (l ≤ h ∧ 0 < μ₀ ∧ 0 < μ ∧ 0 ≤ H₀ ∧ 0 ≤ ρ ∧ 0 < ζ ∧ ζ ≤ 1 ∧ ζ ≤ 1 + 4 / 25 * l ∧ 0 ≤ κ ∧ 0 < η ∧ 1 ≤ t ∧ μ ^ 2 ≤ t * μ₀ ^ 2) &&
  (decide (μ ^ 2 - l ≤ κ * (2 * μ * ζ) ∧ h - μ ^ 2 ≤ κ * (2 * μ * ζ)) &&
  decide ((κ + η) * (h - l) < 32 ∧
    (1 / (1 - (κ + η) * (h - l) / 32)) ^ 32 * (t * H₀ + (ρ / (2 * ζ)) ^ 2 / (η * (κ + η))) ≤ H + (ρ / (2 * ζ)) ^ 2 / (η * (κ + η))))

theorem step {l h μ₀ H₀ μ H ρ ζ κ η t : ℚ} (ok : stepOK l h μ₀ H₀ μ H ρ ζ κ η t = true) {L : ℤ} {M : List (List ℤ)} {q : ℝ} {Φ V : ℝ → ℝ}
    (hs : TSol q Φ V) (hq : 0 < q) (hq1 : q ≤ 4 / 25) (hR : ∀ S : ℝ, (l : ℝ) ≤ S → S ≤ h → |pR L M q S| ≤ ρ) (h0 : EB L M q Φ V μ₀ H₀ h)
    {S : ℝ} (h1 : (l : ℝ) ≤ S) (h2 : S ≤ h) : EB L M q Φ V μ H S := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, m0, m1, H0, r0, z0, z1, zl, k0, e0, t1, mt⟩, ⟨k1, k2⟩, x32, ex⟩ := ok
  have m0 : (0 : ℝ) < μ₀ := by exact_mod_cast m0
  have m1 : (0 : ℝ) < μ := by exact_mod_cast m1
  have H0 : (0 : ℝ) ≤ H₀ := by exact_mod_cast H0
  have r0 : (0 : ℝ) ≤ ρ := by exact_mod_cast r0
  have z0 : (0 : ℝ) < ζ := by exact_mod_cast z0
  have z1 : (ζ : ℝ) ≤ 1 := by exact_mod_cast z1
  have zl : (ζ : ℝ) ≤ 1 + 4 / 25 * l := by
    have := (Rat.cast_le (K := ℝ)).2 zl
    push_cast at this; exact this
  have k0 : (0 : ℝ) ≤ κ := by exact_mod_cast k0
  have e0 : (0 : ℝ) < η := by exact_mod_cast e0
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast t1
  have mt : (μ : ℝ) ^ 2 ≤ t * μ₀ ^ 2 := by exact_mod_cast mt
  have k1 : (μ : ℝ) ^ 2 - l ≤ κ * (2 * μ * ζ) := by exact_mod_cast k1
  have k2 : (h : ℝ) - μ ^ 2 ≤ κ * (2 * μ * ζ) := by exact_mod_cast k2
  have x32 : ((κ : ℝ) + η) * (h - l) < 32 := by exact_mod_cast x32
  have ex : (1 / (1 - ((κ : ℝ) + η) * (h - l) / 32)) ^ 32 * (t * H₀ + (ρ / (2 * ζ)) ^ 2 / (η * (κ + η))) ≤
      H + (ρ / (2 * ζ)) ^ 2 / (η * (κ + η)) := by exact_mod_cast ex
  have hz : ∀ s : ℝ, (l : ℝ) ≤ s → (ζ : ℝ) ≤ 1 + q * s := fun s hs => by
    rcases le_or_gt 0 s with c | c
    · have := mul_nonneg hq.le c; linarith only [this, z1]
    · have := mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 c.le)
      linarith only [this, zl, hs]
  have g := gron (l := l) (h := h) (μ := μ) (κ := κ) (η := η) (ρ := ρ / (2 * ζ)) (E := fun S => Φ S - pT L M q S)
    (V := fun S => V S - pV L M q S) (r := fun S => -(pR L M q S / (2 * (1 + q * S)))) (z := fun S => 1 + q * S) k0 e0
    (fun s a _ => by
      have z := z0.trans_le (hz s a)
      exact ((hs s z).1.sub (pT_has L M z)).congr_deriv (by ring))
    (fun s a _ => by
      have z := z0.trans_le (hz s a)
      exact ((hs s z).2.sub (pV_has L M z)).congr_deriv (by ring))
    (fun s a _ => z0.trans_le (hz s a))
    (fun s a b => by
      have z := z0.trans_le (hz s a)
      rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + q * s))]
      exact div_le_div₀ r0 (hR s a b) (by positivity) (by linarith only [hz s a]))
    (fun s a b => by
      have p := mul_le_mul_of_nonneg_left (hz s a) (by positivity : 0 ≤ (κ : ℝ) * (2 * μ))
      rw [abs_le]
      constructor <;> linarith only [p, k1, k2, a, b]) h1 h2
  have c0 : 0 ≤ (ρ / (2 * ζ) : ℝ) ^ 2 / (η * (κ + η)) := by positivity
  have hh : (μ * (Φ h - pT L M q h)) ^ 2 + (V h - pV L M q h) ^ 2 ≤ t * H₀ := by
    have a := mul_le_mul_of_nonneg_right mt (sq_nonneg (Φ h - pT L M q h))
    have b := mul_le_mul_of_nonneg_left h0 (zero_le_one.trans t1)
    have c := mul_nonneg (sub_nonneg.2 t1) (sq_nonneg (V h - pV L M q h))
    linarith only [a, b, c]
  have ek : Real.exp ((κ + η) * (h - S)) ≤ (1 / (1 - ((κ : ℝ) + η) * (h - l) / 32)) ^ 32 :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity))).trans (exp_ub x32)
  have := mul_le_mul ek (add_le_add_left hh ((ρ / (2 * ζ) : ℝ) ^ 2 / (η * (κ + η)))) (by positivity) ((Real.exp_pos _).le.trans ek)
  rw [EB]
  linarith only [g, this, ex]

/-- From one cell to the next: the polynomials differ by at most `d` and `d'` at `S`. -/
theorem join {L L' : ℤ} {M M' : List (List ℤ)} {q μ H H' S d d' τ : ℝ} {Φ V : ℝ → ℝ} (hτ : 0 < τ) (h : EB L M q Φ V μ H S)
    (h1 : |pT L M q S - pT L' M' q S| ≤ d) (h2 : |pV L M q S - pV L' M' q S| ≤ d')
    (hH : (1 + τ) * H + (1 + 1 / τ) * ((μ * d) ^ 2 + d' ^ 2) ≤ H') : EB L' M' q Φ V μ H' S := by
  rw [EB] at *
  have k : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + τ) * x ^ 2 + (1 + 1 / τ) * y ^ 2 := fun x y => by
    have : (1 + τ) * x ^ 2 + (1 + 1 / τ) * y ^ 2 - (x + y) ^ 2 = (τ * x - y) ^ 2 / τ := by field_simp; ring
    have : 0 ≤ (τ * x - y) ^ 2 / τ := by positivity
    linarith only [this, ‹(1 + τ) * x ^ 2 + (1 + 1 / τ) * y ^ 2 - (x + y) ^ 2 = (τ * x - y) ^ 2 / τ›]
  have a := k (μ * (Φ S - pT L M q S)) (μ * (pT L M q S - pT L' M' q S))
  have b := k (V S - pV L M q S) (pV L M q S - pV L' M' q S)
  have c : (μ * (pT L M q S - pT L' M' q S)) ^ 2 ≤ (μ * d) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [(abs_le.1 h1).1]) (abs_le.1 h1).2) (sq_nonneg _)
  have e : (pV L M q S - pV L' M' q S) ^ 2 ≤ d' ^ 2 := sq_le_sq' (by linarith only [(abs_le.1 h2).1]) (abs_le.1 h2).2
  have t : 0 ≤ 1 + 1 / τ := by positivity
  have c := mul_le_mul_of_nonneg_left c t
  have e := mul_le_mul_of_nonneg_left e t
  have g := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + τ)
  have r1 : μ * (Φ S - pT L' M' q S) = μ * (Φ S - pT L M q S) + μ * (pT L M q S - pT L' M' q S) := by ring
  have r2 : V S - pV L' M' q S = V S - pV L M q S + (pV L M q S - pV L' M' q S) := by ring
  rw [r1, r2]
  linarith only [a, b, c, e, g, hH]

end Mathri.Special.BesselN
