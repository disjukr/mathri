/-
The numbers of `Mathri.Special.BesselN.Edge` as integer lists in `b = 25q/4`: the checks of the start of the first cell (`edgeOK`)
and of the passage from a cell to the next (`joinOK`).
-/
module

public import Mathri.Special.BesselN.Edge
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (force force_eq mul deriv)

theorem ev1_ev (b : ℝ) : ∀ p : List ℤ, ev1 b p = Mathri.Poly.ev p b
  | [] => rfl
  | c :: p => by rw [ev1, Mathri.Poly.ev, ev1_ev b p]

theorem mul_ev1 (b : ℝ) (p q : List ℤ) : ev1 b (mul p q) = ev1 b p * ev1 b q := by simp only [ev1_ev, Mathri.Poly.ev_mul]

theorem ev1_has (p : List ℤ) (b : ℝ) : HasDerivAt (fun b => ev1 b p) (ev1 b (deriv p)) b := by
  simp only [ev1_ev]; exact Mathri.Poly.hasDerivAt_ev p b

/-- `|r| ≤ K` for `b` in `[0, 1]`. -/
def linOK (m : ℕ) (D : ℤ) (E : List ℤ) (K : ℤ) (r : List ℤ) : Bool :=
  force r fun r => nnOK m D E [pad m (ad1 1 [K] r)] && nnOK m D E [pad m (ad1 (-1) [K] r)]

theorem linOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {K : ℤ} {r : List ℤ} (h : linOK m D E K r = true) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    |ev1 b r| ≤ K := by
  rw [linOK, force_eq, Bool.and_eq_true] at h
  have x := nnOK_spec h.1 le_rfl zero_le_one b0 b1
  have y := nnOK_spec h.2 le_rfl zero_le_one b0 b1
  simp only [ev2, pad_ev, ad1_ev, ev1] at x y
  push_cast at x y
  rw [abs_le]; constructor
  · linarith only [x]
  · linarith only [y]

/-- The value at `a = 1`. -/
def sumR (M : List (List ℤ)) : List ℤ := M.foldr (fun r s => force (ad1 1 r s) fun x => x) []

theorem sumR_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (sumR M) = ev2 1 b M
  | [] => rfl
  | r :: M => by
    have := sumR_ev b M
    rw [sumR] at this
    rw [sumR, List.foldr_cons, force_eq, ad1_ev, this, ev2]; push_cast; ring

/-- The value at `a = 0`. -/
def hdR : List (List ℤ) → List ℤ
  | [] => []
  | r :: _ => r

theorem hdR_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (hdR M) = ev2 0 b M
  | [] => rfl
  | r :: M => by rw [hdR, ev2]; ring

/-- From the cell `(L, M)` to `(L - 1125, M')`. -/
def joinOK (m : ℕ) (D : ℤ) (E : List ℤ) (K K' L : ℤ) (M M' : List (List ℤ)) : Bool :=
  linOK m D E K (ad1 (-1) (hdR M) (sumR M')) && linOK m D E K' (ad1 (-1) (hdR (vM L M)) (sumR (vM (L - 1125) M')))

theorem joinOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {K K' L L' : ℤ} {M M' : List (List ℤ)} (h : joinOK m D E K K' L M M' = true)
    (hL : L' = L - 1125) {q S : ℝ} (hS : S = L / 1250) (hq : 0 < q) (hq1 : q ≤ 4 / 25) :
    |pT L M q S - pT L' M' q S| ≤ K / 2 ^ 50 ∧ |pV L M q S - pV L' M' q S| ≤ K' / (140625 * 2 ^ 50) := by
  subst hL
  rw [joinOK, Bool.and_eq_true] at h
  have b0 : 0 ≤ 25 / 4 * q := by positivity
  have b1 : 25 / 4 * q ≤ 1 := by linarith only [hq1]
  have x := linOK_spec h.1 b0 b1
  have y := linOK_spec h.2 b0 b1
  rw [ad1_ev, hdR_ev, sumR_ev] at x y
  have a0 : aS L S = 0 := by rw [aS, hS]; ring
  have a1 : aS (L - 1125) S = 1 := by rw [aS, hS]; push_cast; ring
  rw [pT, pT, pV, pV, a0, a1, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50),
    abs_of_pos (by positivity : (0 : ℝ) < 140625 * 2 ^ 50)]
  push_cast at x y
  constructor
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    convert x using 2; ring
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    convert y using 2; ring

/-- `join` with its numbers. -/
theorem join_of {m : ℕ} {D : ℤ} {E : List ℤ} {K K' L L' : ℤ} {M M' : List (List ℤ)} (h : joinOK m D E K K' L M M' = true)
    (hL : L' = L - 1125) {μ H H' τ S : ℚ} (hS : S = L / 1250)
    (ok : decide (0 < τ ∧ (1 + τ) * H + (1 + 1 / τ) * ((μ * (K / 2 ^ 50)) ^ 2 + (K' / (140625 * 2 ^ 50)) ^ 2) ≤ H') = true)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) {Φ V : ℝ → ℝ} (hE : EB L M q Φ V μ H S) : EB L' M' q Φ V μ H' S := by
  obtain ⟨t0, ok⟩ := of_decide_eq_true ok
  obtain ⟨a, b⟩ := joinOK_spec h hL (S := S) (by rw [hS]; push_cast; ring) hq hq1
  exact join (τ := τ) (by exact_mod_cast t0) hE a b (by exact_mod_cast ok)

/-! ## The start -/

/-- `Σ_j (i + 3j)^k·M_ij`. -/
def cs (k : ℕ) (M : List (List ℤ)) : List ℤ := (matF (fun e => (e : ℤ) ^ k) 0 M).map fun r => r.foldr (fun x y => Int.add x y) 0

private theorem foldr_ev : ∀ r : List ℤ, ((r.foldr (fun x y => Int.add x y) 0 : ℤ) : ℝ) = ev1 1 r
  | [] => by simp [ev1]
  | c :: r => by
    rw [List.foldr_cons, ev1, ← foldr_ev r, show ∀ x y : ℤ, Int.add x y = x + y from fun _ _ => rfl]; push_cast; ring

private theorem map_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (M.map fun r => r.foldr (fun x y => Int.add x y) 0) = ev2 b 1 M
  | [] => rfl
  | r :: M => by rw [List.map_cons, ev1, foldr_ev, map_ev b M, ev2]

theorem cs_ev (k : ℕ) (M : List (List ℤ)) (q : ℝ) :
    ev1 (25 / 4 * q) (cs k M) = 2 ^ 50 * pe k (polM (27 / 2) (157464 / 15625) 0 M) (25 / 54 * q) (15625 / 157464) := by
  rw [cs, map_ev, polM_pe, pow_zero, one_mul]
  congr 1 <;> push_cast <;> ring

/-- `2^100·eF`. -/
def eFL (P Q : List (List ℤ)) (C S : List ℤ) : List ℤ := ad1 (-1) (mul (cs 0 P) C) (mul (cs 0 Q) S)

/-- `145800·2^100·eV`. -/
def eVL (P Q : List (List ℤ)) (C S : List ℤ) : List ℤ :=
  ad1 (-314928) (mul [-15625, -11664] (ad1 (-1) (mul (ad1 2 (cs 0 P) (cs 1 P)) C) (mul (ad1 2 (cs 0 Q) (cs 1 Q)) S)))
    (ad1 1 (mul (cs 0 P) S) (mul (cs 0 Q) C))

/-- The checks of the phase and of its cosine and sine; `Kp/2^50`, `Kr/2^50` the residuals. -/
def phOK (m m' : ℕ) (D : ℤ) (E : List ℤ) (Kp Kr : ℤ) (T C S : List ℤ) : Prop :=
  linOK m D E (15625 * Kp) (ad1 1 [-157464 * 1125899906842624] (mul [15625, 11664] (ad1 2 (T.map (3 * ·)) (0 :: deriv T)))) = true ∧
  linOK m' D E (1125899906842624 * Kr) (ad1 1 ((deriv C).map (1125899906842624 * ·)) (mul (deriv T) S)) = true ∧
  linOK m' D E (1125899906842624 * Kr) (ad1 (-1) ((deriv S).map (1125899906842624 * ·)) (mul (deriv T) C)) = true

theorem phOK_spec {m m' : ℕ} {D : ℤ} {E : List ℤ} {Kp Kr : ℤ} {T C S : List ℤ} (h : phOK m m' D E Kp Kr T C S) {ε₀ δ : ℝ}
    (c0 : |ev1 0 C / 2 ^ 50 - Real.cos (ev1 0 T / 2 ^ 50 + δ)| ≤ ε₀) (s0 : |ev1 0 S / 2 ^ 50 - Real.sin (ev1 0 T / 2 ^ 50 + δ)| ≤ ε₀)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25) :
    |ev1 (25 / 4 * q) C / 2 ^ 50 - Real.cos (phT q + δ)| ≤ 4 * (Kr / 2 ^ 50 + ε₀) + Kp / 2 ^ 50 / 3 ∧
      |ev1 (25 / 4 * q) S / 2 ^ 50 - Real.sin (phT q + δ)| ≤ 4 * (Kr / 2 ^ 50 + ε₀) + Kp / 2 ^ 50 / 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  have p50 : (0 : ℝ) < 2 ^ 50 := by positivity
  have pn := phase_near (f := fun q => ev1 (25 / 4 * q) T / 2 ^ 50) (f' := fun q => 25 / 4 * ev1 (25 / 4 * q) (deriv T) / 2 ^ 50) (ε := Kp / 2 ^ 50)
    (fun q => (((ev1_has T (25 / 4 * q)).comp q ((hasDerivAt_id q).const_mul (25 / 4 : ℝ))).div_const _).congr_deriv (by simp; ring))
    (q₀ := 4 / 25) (fun q a b => by
      have := linOK_spec h1 (b := 25 / 4 * q) (by positivity) (by linarith only [b])
      rw [ad1_ev, mul_ev1, ad1_ev, smul_ev] at this
      simp only [ev1] at this
      push_cast at this
      rw [abs_le] at this ⊢
      have e : (1 + S1 * q) * (3 * (ev1 (25 / 4 * q) T / 2 ^ 50) + 2 * q * (25 / 4 * ev1 (25 / 4 * q) (deriv T) / 2 ^ 50)) - (54 / 25) ^ 3 =
        (-157464 * 2 ^ 50 + 25 / 4 * q * 0 + 1 * ((15625 + 25 / 4 * q * (11664 + 25 / 4 * q * 0)) * (3 * ev1 (25 / 4 * q) T +
          2 * (0 + 25 / 4 * q * ev1 (25 / 4 * q) (deriv T))))) / (15625 * 2 ^ 50) := by rw [S1]; field_simp; ring
      rw [e, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor
      · linarith only [this.1]
      · linarith only [this.2]) hq hq1
  have two : ∀ {K : ℤ} {x y : ℝ}, |2 ^ 50 * x + y| ≤ ((2 ^ 50 * K : ℤ) : ℝ) → |x / 2 ^ 50 + y / 2 ^ 50 / 2 ^ 50| ≤ (K : ℝ) / 2 ^ 50 := fun {K x y} h => by
    push_cast at h
    rw [show x / 2 ^ 50 + y / 2 ^ 50 / 2 ^ 50 = (2 ^ 50 * x + y) / (2 ^ 50 * 2 ^ 50) by field_simp, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50 * 2 ^ 50), div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_); ring
  have r := rot_near (τ := fun b => ev1 b T / 2 ^ 50) (τ' := fun b => ev1 b (deriv T) / 2 ^ 50) (c := fun b => ev1 b C / 2 ^ 50)
    (c' := fun b => ev1 b (deriv C) / 2 ^ 50) (s := fun b => ev1 b S / 2 ^ 50) (s' := fun b => ev1 b (deriv S) / 2 ^ 50) (ε := Kr / 2 ^ 50)
    (fun b => (ev1_has T b).div_const _) (fun b => (ev1_has C b).div_const _) (fun b => (ev1_has S b).div_const _)
    (fun b x y => by
      have := linOK_spec h2 x y
      rw [ad1_ev, smul_ev, mul_ev1] at this
      have := two (K := Kr) (x := ev1 b (deriv C)) (y := ev1 b (deriv T) * ev1 b S) (by convert this using 2 <;> (push_cast; ring))
      convert this using 2; ring)
    (fun b x y => by
      have := linOK_spec h3 x y
      rw [ad1_ev, smul_ev, mul_ev1] at this
      have := two (K := Kr) (x := ev1 b (deriv S)) (y := -(ev1 b (deriv T) * ev1 b C)) (by convert this using 2 <;> (push_cast; ring))
      convert this using 2; ring) c0 s0 (b := 25 / 4 * q) (by positivity) (by linarith only [hq1])
  have cl : |Real.cos (ev1 (25 / 4 * q) T / 2 ^ 50 + δ) - Real.cos (phT q + δ)| ≤ Kp / 2 ^ 50 / 3 :=
    (Real.abs_cos_sub_cos_le _ _).trans (by rw [add_sub_add_right_eq_sub]; exact pn)
  have sl : |Real.sin (ev1 (25 / 4 * q) T / 2 ^ 50 + δ) - Real.sin (phT q + δ)| ≤ Kp / 2 ^ 50 / 3 :=
    (Real.abs_sin_sub_sin_le _ _).trans (by rw [add_sub_add_right_eq_sub]; exact pn)
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add r.1 cl), (abs_sub_le _ _ _).trans (add_le_add r.2 sl)⟩

/-- The check of the start of one function: `(L, M)` its first cell; `C`, `S` as `eF` takes them. -/
def edgeOK (m : ℕ) (D : ℤ) (E : List ℤ) (K K' L : ℤ) (P Q : List (List ℤ)) (C S : List ℤ) (M : List (List ℤ)) : Bool :=
  linOK m D E (1125899906842624 * K) (ad1 (-1125899906842624) (eFL P Q C S) (sumR M)) &&
  linOK m D E (91125000 * 1125899906842624 * K') (ad1 (-648 * 1125899906842624) ((eVL P Q C S).map (625 * ·)) (sumR (vM L M)))

/-- Bounds of `P`, `Q` and their derivatives at the edge. -/
def szOK (P Q : List (List ℤ)) : Bool :=
  decide (Mathri.Poly.l1 (cs 0 P) ≤ 2 ^ 50 ∧ 20 * Mathri.Poly.l1 (cs 0 Q) ≤ 2 ^ 50 ∧ 20 * Mathri.Poly.l1 (cs 1 P) ≤ 2 ^ 50 ∧
    10 * Mathri.Poly.l1 (cs 1 Q) ≤ 2 ^ 50)

theorem edgeOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {K K' : ℤ} {P Q : List (List ℤ)} {C S : List ℤ} {M : List (List ℤ)}
    (h : edgeOK m D E K K' 4707 P Q C S M = true) (hz : szOK P Q = true) {q c s ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 4 / 25)
    (hc : |ev1 (25 / 4 * q) C / 2 ^ 50 - c| ≤ ε) (hs : |ev1 (25 / 4 * q) S / 2 ^ 50 - s| ≤ ε) :
    |eF (polM (27 / 2) (157464 / 15625) 0 P) (polM (27 / 2) (157464 / 15625) 0 Q) (25 / 54 * q) c s - pT 4707 M q S1| ≤ 11 / 10 * ε + K / 2 ^ 50 ∧
      |eV (polM (27 / 2) (157464 / 15625) 0 P) (polM (27 / 2) (157464 / 15625) 0 Q) (25 / 54 * q) c s - pV 4707 M q S1| ≤ 4 * ε + K' / 2 ^ 50 := by
  rw [edgeOK, Bool.and_eq_true] at h
  have b0 : 0 ≤ 25 / 4 * q := by positivity
  have b1 : 25 / 4 * q ≤ 1 := by linarith only [hq1]
  have x := linOK_spec h.1 b0 b1
  have y := linOK_spec h.2 b0 b1
  have a1 : aS 4707 S1 = 1 := by rw [aS, S1]; push_cast; norm_num
  have ε0 := (abs_nonneg _).trans hc
  obtain ⟨z1, z2, z3, z4⟩ := of_decide_eq_true hz
  have l := fun (k : ℕ) (M : List (List ℤ)) => Mathri.Poly.ev_le_l1 (cs k M) (x := 25 / 4 * q) (abs_le.2 ⟨by linarith only [b0], b1⟩)
  simp only [← ev1_ev, cs_ev, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)] at l
  have p0 := l 0 P
  have q0 := l 0 Q
  have p1 := l 1 P
  have q1 := l 1 Q
  have z1 : (Mathri.Poly.l1 (cs 0 P) : ℝ) ≤ 2 ^ 50 := by exact_mod_cast z1
  have z2 : 20 * (Mathri.Poly.l1 (cs 0 Q) : ℝ) ≤ 2 ^ 50 := by exact_mod_cast z2
  have z3 : 20 * (Mathri.Poly.l1 (cs 1 P) : ℝ) ≤ 2 ^ 50 := by exact_mod_cast z3
  have z4 : 10 * (Mathri.Poly.l1 (cs 1 Q) : ℝ) ≤ 2 ^ 50 := by exact_mod_cast z4
  clear l hz
  simp only [ad1_ev, eFL, eVL, mul_ev1, smul_ev, cs_ev, sumR_ev, ev1] at x y
  rw [pT, pV, a1, eF, eV]
  generalize pe 0 (polM (27 / 2) (157464 / 15625) 0 P) (25 / 54 * q) (15625 / 157464) = P0 at *
  generalize pe 0 (polM (27 / 2) (157464 / 15625) 0 Q) (25 / 54 * q) (15625 / 157464) = Q0 at *
  generalize pe 1 (polM (27 / 2) (157464 / 15625) 0 P) (25 / 54 * q) (15625 / 157464) = P1 at *
  generalize pe 1 (polM (27 / 2) (157464 / 15625) 0 Q) (25 / 54 * q) (15625 / 157464) = Q1 at *
  generalize ev1 (25 / 4 * q) C = C at *
  generalize ev1 (25 / 4 * q) S = T at *
  generalize ev2 1 (25 / 4 * q) M = m1 at *
  generalize ev2 1 (25 / 4 * q) (vM 4707 M) = v1 at *
  have P0' : |P0| ≤ 1 := by linarith only [p0, z1]
  have Q0' : |Q0| ≤ 1 / 20 := by linarith only [q0, z2]
  have P1' : |P1| ≤ 1 / 20 := by linarith only [p1, z3]
  have Q1' : |Q1| ≤ 1 / 10 := by linarith only [q1, z4]
  clear p0 q0 p1 q1 z1 z2 z3 z4 h
  have mm : ∀ {a B d : ℝ}, |a| ≤ B → |d| ≤ ε → |a * d| ≤ B * ε := fun {a B d} ha hd => by
    rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  push_cast at x y
  constructor
  · have e : P0 * c - Q0 * s - m1 / 2 ^ 50 = -(P0 * (C / 2 ^ 50 - c)) + Q0 * (T / 2 ^ 50 - s) +
        (2 ^ 50 * P0 * C + -1 * (2 ^ 50 * Q0 * T) + -2 ^ 50 * m1) / 2 ^ 100 := by ring
    rw [e]
    have r : |(2 ^ 50 * P0 * C + -1 * (2 ^ 50 * Q0 * T) + -2 ^ 50 * m1) / 2 ^ 100| ≤ (K : ℝ) / 2 ^ 50 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100), div_le_iff₀ (by positivity)]
      refine (le_of_eq ?_).trans (x.trans (le_of_eq ?_))
      · congr 1; ring
      · ring
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    linarith only [mm P0' hc, mm Q0' hs, r, ε0]
  · have A' : |-(54 / 25 * (25 / 54 * q + 15625 / 157464))| ≤ 3 / 8 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith only [hq1]
    have B1 : |P0 / 2 + P1| ≤ 11 / 20 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_two]; linarith only [P0', P1']
    have B2 : |Q0 / 2 + Q1| ≤ 1 / 8 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_two]; linarith only [Q0', Q1']
    have e : -(54 / 25 * (25 / 54 * q + 15625 / 157464)) * ((P0 / 2 + P1) * c - (Q0 / 2 + Q1) * s) - 54 / 25 * (P0 * s + Q0 * c) -
        v1 / (140625 * 2 ^ 50) =
        -(-(54 / 25 * (25 / 54 * q + 15625 / 157464)) * ((P0 / 2 + P1) * (C / 2 ^ 50 - c) - (Q0 / 2 + Q1) * (T / 2 ^ 50 - s))) +
          54 / 25 * (P0 * (T / 2 ^ 50 - s) + Q0 * (C / 2 ^ 50 - c)) +
        (625 * ((-15625 + 25 / 4 * q * (-11664 + 25 / 4 * q * 0)) * ((2 ^ 50 * P0 + 2 * (2 ^ 50 * P1)) * C + -1 * ((2 ^ 50 * Q0 + 2 * (2 ^ 50 * Q1)) * T)) +
          -314928 * (2 ^ 50 * P0 * T + 1 * (2 ^ 50 * Q0 * C))) + -648 * 2 ^ 50 * v1) / (91125000 * 2 ^ 100) := by ring
    rw [e]
    have r : |(625 * ((-15625 + 25 / 4 * q * (-11664 + 25 / 4 * q * 0)) * ((2 ^ 50 * P0 + 2 * (2 ^ 50 * P1)) * C + -1 * ((2 ^ 50 * Q0 + 2 * (2 ^ 50 * Q1)) * T)) +
          -314928 * (2 ^ 50 * P0 * T + 1 * (2 ^ 50 * Q0 * C))) + -648 * 2 ^ 50 * v1) / (91125000 * 2 ^ 100)| ≤ (K' : ℝ) / 2 ^ 50 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 91125000 * 2 ^ 100), div_le_iff₀ (by positivity)]
      refine (le_of_eq ?_).trans (y.trans (le_of_eq ?_))
      · congr 1; ring
      · ring
    refine (abs_add_three _ _ _).trans ?_
    have t1 : |(P0 / 2 + P1) * (C / 2 ^ 50 - c) - (Q0 / 2 + Q1) * (T / 2 ^ 50 - s)| ≤ 27 / 40 * ε := by
      refine (abs_sub _ _).trans ?_; linarith only [mm B1 hc, mm B2 hs]
    have t2 : |P0 * (T / 2 ^ 50 - s) + Q0 * (C / 2 ^ 50 - c)| ≤ 21 / 20 * ε := by
      refine (abs_add_le _ _).trans ?_; linarith only [mm P0' hs, mm Q0' hc]
    rw [abs_neg, abs_mul, abs_mul (54 / 25 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 54 / 25)]
    have t3 := mul_le_mul A' t1 (abs_nonneg _) (by norm_num)
    linarith only [t2, t3, r, ε0]

end Mathri.Special.BesselN
