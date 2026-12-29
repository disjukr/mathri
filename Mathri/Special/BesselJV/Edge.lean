/-
The numbers of the right end of the transition region (`Mathri.Special.BesselJV.edge_jy`) as integer lists in `x = u/(343/2000)`,
`q = 3087/10000·x`: the phase with its cosine and sine (`phOK`), and the form against the polynomial of a cell (`edgeOK`), whose variable `b` has
`101871·x = 2500·(A + B·b)`.
-/
module

public import Mathri.Special.BesselJV.Cell
public import Mathri.Special.BesselN.EdgePol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding S1 phT eF eV phase_near sumR hdR sumR_ev hdR_ev joinOK join_of vM pT pV pR EB vM_ev pT_has pV_has edge_u edge_g edge_sq th_edge K0 K0_pos cs phOK phOK_spec eFL eVL edgeOK edgeOK_spec szOK stepOK step join xT fT vT xT_pos xT_sq xT_has
open Mathri.Poly (force force_eq mul deriv)

/-! ## The phase -/

/-- The checks of the phase and of its cosine and sine; `Kp/2^50`, `Kr/2^50` the residuals. -/
def phOK (Kp Kr : ℕ) (T C S : List ℤ) : Bool :=
  cOK (250000 * Kp) (ad1 1 [-1458000 * 2 ^ 50] (mul [250000, 250047] (ad1 2 (T.map (3 * ·)) (0 :: deriv T)))) &&
  (cOK (2 ^ 50 * Kr) (ad1 1 ((deriv C).map (2 ^ 50 * ·)) (mul (deriv T) S)) &&
  cOK (2 ^ 50 * Kr) (ad1 (-1) ((deriv S).map (2 ^ 50 * ·)) (mul (deriv T) C)))

theorem phOK_spec {Kp Kr : ℕ} {T C S : List ℤ} (h : phOK Kp Kr T C S = true) {ε₀ δ : ℝ}
    (c0 : |ev1 0 C / 2 ^ 50 - Real.cos (ev1 0 T / 2 ^ 50 + δ)| ≤ ε₀) (s0 : |ev1 0 S / 2 ^ 50 - Real.sin (ev1 0 T / 2 ^ 50 + δ)| ≤ ε₀)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 3087 / 10000) :
    |ev1 (10000 / 3087 * q) C / 2 ^ 50 - Real.cos (phT q + δ)| ≤ 4 * (Kr / 2 ^ 50 + ε₀) + Kp / 2 ^ 50 / 3 ∧
      |ev1 (10000 / 3087 * q) S / 2 ^ 50 - Real.sin (phT q + δ)| ≤ 4 * (Kr / 2 ^ 50 + ε₀) + Kp / 2 ^ 50 / 3 := by
  rw [phOK, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have pn := phase_near (f := fun q => ev1 (10000 / 3087 * q) T / 2 ^ 50) (f' := fun q => 10000 / 3087 * ev1 (10000 / 3087 * q) (deriv T) / 2 ^ 50)
    (ε := Kp / 2 ^ 50)
    (fun q => (((ev1_has T (10000 / 3087 * q)).comp q ((hasDerivAt_id q).const_mul (10000 / 3087 : ℝ))).div_const _).congr_deriv (by simp; ring))
    (q₀ := 3087 / 10000) (fun q a b => by
      have := cOK_spec h1 (b := 10000 / 3087 * q) (by positivity) (by linarith only [b])
      rw [ad1_ev, mul_ev1, ad1_ev, smul_ev] at this
      simp only [ev1] at this
      push_cast at this
      generalize ev1 (10000 / 3087 * q) T = t at *
      generalize ev1 (10000 / 3087 * q) (deriv T) = t' at *
      have e : (1 + S1 * q) * (3 * (t / 2 ^ 50) + 2 * q * (10000 / 3087 * t' / 2 ^ 50)) - (9 / 5) ^ 3 =
        (-1458000 * 2 ^ 50 + 10000 / 3087 * q * 0 + 1 * ((250000 + 10000 / 3087 * q * (250047 + 10000 / 3087 * q * 0)) * (3 * t +
          2 * (0 + 10000 / 3087 * q * t')))) / (250000 * 2 ^ 50) := by rw [S1]; field_simp; ring
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 250000 * 2 ^ 50), div_le_iff₀ (by positivity)]
      refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
      · congr 1; norm_num
      · field_simp) hq hq1
  have two : ∀ {K : ℕ} {x y : ℝ}, |2 ^ 50 * x + y| ≤ ((2 ^ 50 * K : ℕ) : ℝ) → |x / 2 ^ 50 + y / 2 ^ 50 / 2 ^ 50| ≤ (K : ℝ) / 2 ^ 50 := fun {K x y} h => by
    push_cast at h
    rw [show x / 2 ^ 50 + y / 2 ^ 50 / 2 ^ 50 = (2 ^ 50 * x + y) / (2 ^ 50 * 2 ^ 50) by field_simp, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50 * 2 ^ 50), div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_); ring
  have r := rot_near (τ := fun b => ev1 b T / 2 ^ 50) (τ' := fun b => ev1 b (deriv T) / 2 ^ 50) (c := fun b => ev1 b C / 2 ^ 50)
    (c' := fun b => ev1 b (deriv C) / 2 ^ 50) (s := fun b => ev1 b S / 2 ^ 50) (s' := fun b => ev1 b (deriv S) / 2 ^ 50) (ε := Kr / 2 ^ 50)
    (fun b => (ev1_has T b).div_const _) (fun b => (ev1_has C b).div_const _) (fun b => (ev1_has S b).div_const _)
    (fun b x y => by
      have := cOK_spec h2 x y
      rw [ad1_ev, smul_ev, mul_ev1] at this
      have := two (K := Kr) (x := ev1 b (deriv C)) (y := ev1 b (deriv T) * ev1 b S) (by convert this using 2; push_cast; ring)
      convert this using 2; ring)
    (fun b x y => by
      have := cOK_spec h3 x y
      rw [ad1_ev, smul_ev, mul_ev1] at this
      have := two (K := Kr) (x := ev1 b (deriv S)) (y := -(ev1 b (deriv T) * ev1 b C)) (by convert this using 2; push_cast; ring)
      convert this using 2; ring) c0 s0 (b := 10000 / 3087 * q) (by positivity) (by linarith only [hq1])
  have cl : |Real.cos (ev1 (10000 / 3087 * q) T / 2 ^ 50 + δ) - Real.cos (phT q + δ)| ≤ Kp / 2 ^ 50 / 3 :=
    (Real.abs_cos_sub_cos_le _ _).trans (by rw [add_sub_add_right_eq_sub]; exact pn)
  have sl : |Real.sin (ev1 (10000 / 3087 * q) T / 2 ^ 50 + δ) - Real.sin (phT q + δ)| ≤ Kp / 2 ^ 50 / 3 :=
    (Real.abs_sin_sub_sin_le _ _).trans (by rw [add_sub_add_right_eq_sub]; exact pn)
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add r.1 cl), (abs_sub_le _ _ _).trans (add_le_add r.2 sl)⟩

/-! ## The form at `g = 125/729` -/

/-- `729^n` times the value of a row at `625/729 = (125/729)/(1/5)`, for a row of `n` entries. -/
def hm : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: r => match hm r with
    | (v, d) => (Int.add (Int.mul (Int.mul c 729) d) (Int.mul 625 v), Int.mul 729 d)

theorem hm_ev : ∀ r : List ℤ, ((hm r).2 : ℝ) = 729 ^ r.length ∧ ((hm r).1 : ℝ) = 729 ^ r.length * ev1 (625 / 729) r
  | [] => by simp [hm, ev1]
  | c :: r => by
    obtain ⟨a, b⟩ := hm_ev r
    have e1 : (hm (c :: r)).1 = c * 729 * (hm r).2 + 625 * (hm r).1 := rfl
    have e2 : (hm (c :: r)).2 = 729 * (hm r).2 := rfl
    rw [e1, e2, List.length_cons, ev1]
    push_cast
    rw [a, b]
    constructor <;> ring

/-- `Σ_j (i + 3j)^k·M_ij·(g/g₀)^j`. -/
def cs (k : ℕ) (M : List (List ℤ)) : List ℤ := (matF (fun e => (e : ℤ) ^ k) 0 M).map fun r => (hm r).1

/-- The length of every row. -/
def lenOK (n : ℕ) (M : List (List ℤ)) : Bool := M.all fun r => Nat.beq r.length n

private theorem rowF_length (f : ℕ → ℤ) : ∀ (r : List ℤ) (e : ℕ), (rowF f e r).length = r.length
  | [], _ => rfl
  | _ :: r, e => by rw [rowF, List.length_cons, rowF_length f r, List.length_cons]

private theorem map_ev (x : ℝ) (f : ℕ → ℤ) {n : ℕ} : ∀ (M : List (List ℤ)) (e : ℕ), lenOK n M = true →
    ev1 x ((matF f e M).map fun r => (hm r).1) = 729 ^ n * ev2 x (625 / 729) (matF f e M)
  | [], _, _ => by simp [matF, ev1, ev2]
  | r :: M, e, h => by
    rw [lenOK, List.all_cons, Bool.and_eq_true] at h
    have ih := map_ev x f M (e + 1) h.2
    rw [matF, List.map_cons, ev1, ih, (hm_ev _).2, rowF_length, Nat.eq_of_beq_eq_true h.1, ev2]; ring

theorem cs_ev {n : ℕ} {M : List (List ℤ)} (h : lenOK n M = true) (k : ℕ) (q : ℝ) :
    ev1 (10000 / 3087 * q) (cs k M) = 729 ^ n * (2 ^ 50 * pe k (polM (2000 / 343) 5 0 M) (5 / 9 * q) (125 / 729)) := by
  rw [cs, map_ev _ _ _ _ h, polM_pe, pow_zero, one_mul]
  congr 2 <;> push_cast <;> ring

/-- `eF`, times `2^100·729^n`. -/
def eFL (P Q : List (List ℤ)) (C S : List ℤ) : List ℤ := ad1 (-1) (mul (cs 0 P) C) (mul (cs 0 Q) S)

/-- `14580000·eV`, times `2^100·729^n`. -/
def eVL (P Q : List (List ℤ)) (C S : List ℤ) : List ℤ :=
  ad1 (-26244000) (mul [-2250000, -2250423] (ad1 (-1) (mul (ad1 2 (cs 0 P) (cs 1 P)) C) (mul (ad1 2 (cs 0 Q) (cs 1 Q)) S)))
    (ad1 1 (mul (cs 0 P) S) (mul (cs 0 Q) C))

/-- `p` of `(A' + B'·b)/D'`, times `D'^length`. -/
def cmp (A' B' D' : ℤ) : List ℤ → List ℤ × ℤ
  | [] => ([], 1)
  | c :: p => match cmp A' B' D' p with
    | (r, d) => Mathri.Poly.forceZ (Int.mul D' d) fun e => force (ad1 1 [Int.mul c e] (ad1 1 (r.map (Int.mul A' ·)) (0 :: r.map (Int.mul B' ·)))) fun r => (r, e)

theorem cmp_ev {A' B' D' : ℤ} (hD : 0 < D') {b x : ℝ} (hx : D' * x = A' + B' * b) : ∀ p : List ℤ,
    ((cmp A' B' D' p).2 : ℝ) = D' ^ p.length ∧ ev1 b (cmp A' B' D' p).1 = D' ^ p.length * ev1 x p
  | [] => by simp [cmp, ev1]
  | c :: p => by
    obtain ⟨h, k⟩ := cmp_ev hD hx p
    have e2 : (cmp A' B' D' (c :: p)).2 = D' * (cmp A' B' D' p).2 := by simp only [cmp, Mathri.Poly.forceZ_eq, force_eq]; rfl
    have e1 : (cmp A' B' D' (c :: p)).1 = ad1 1 [c * (D' * (cmp A' B' D' p).2)] (ad1 1 ((cmp A' B' D' p).1.map (A' * ·)) (0 :: (cmp A' B' D' p).1.map (B' * ·))) := by
      simp only [cmp, Mathri.Poly.forceZ_eq, force_eq]; rfl
    rw [e1, e2, List.length_cons]
    simp only [ad1_ev, ev1, smul_ev, k]
    push_cast
    rw [h]
    constructor
    · ring
    · linear_combination -(D' : ℝ) ^ p.length * ev1 x p * hx

/-- The start of one function: `c`, `M` its first cell, `C`, `S` as `eF` takes them; `n` the length of the rows of `P` and `Q`. -/
def edgeOK (n : ℕ) (K K' : ℕ) (P Q : List (List ℤ)) (C S : List ℤ) (c : Cl) (M : List (List ℤ)) : Bool :=
  (decide (0 < c.W ∧ 0 < c.B ∧ c.L + c.W = 8) && (lenOK n P && lenOK n Q)) &&
  ((match cmp (2500 * c.A) (2500 * c.B) 101871 (eFL P Q C S) with
    | (r, d) => cOK (K * 729 ^ n * 2 ^ 46 * d.toNat) (ad1 (-(729 ^ n * 2 ^ 46 * d)) r (sumR M))) &&
   (match cmp (2500 * c.A) (2500 * c.B) 101871 (eVL P Q C S) with
    | (r, d) => cOK (K' * 729 ^ n * 2 ^ 46 * d.toNat) (ad1 (-(14580000 * 729 ^ n * 2 ^ 46 * d)) (r.map (10692 * c.W * ·)) (sumR (vM c M)))))

/-- Bounds of `P`, `Q` and their derivatives at the edge. -/
def szOK (n : ℕ) (P Q : List (List ℤ)) : Bool :=
  (cOK (729 ^ n * 2 ^ 51) (cs 0 P) && cOK (729 ^ n * 2 ^ 50) (cs 0 Q)) && (cOK (729 ^ n * 2 ^ 50) (cs 1 P) && cOK (729 ^ n * 2 ^ 50) (cs 1 Q))

private theorem sz {n k K : ℕ} {M : List (List ℤ)} (hn : lenOK n M = true) (h : cOK (729 ^ n * K) (cs k M) = true) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 10 / 33) : |pe k (polM (2000 / 343) 5 0 M) (5 / 9 * q) (125 / 729)| ≤ K / 2 ^ 50 := by
  have := cOK_spec h (b := 10000 / 3087 * q) (by positivity) (by linarith only [hq1])
  rw [cs_ev hn, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 729 ^ n), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)] at this
  push_cast at this
  rw [le_div_iff₀ (by positivity)]
  have := le_of_mul_le_mul_left this (by positivity)
  linarith only [this]

private theorem edge_fin {q W D₁ D₂ N K K' k s ε P0 Q0 P1 Q1 C T m1 v1 : ℝ} (hq : 0 < q) (hq1 : q ≤ 10 / 33) (hW : 0 < W) (D1 : 0 < D₁) (D2 : 0 < D₂)
    (N0 : 0 < N) (hc : |C / 2 ^ 50 - k| ≤ ε) (hs : |T / 2 ^ 50 - s| ≤ ε) (P0' : |P0| ≤ 2) (Q0' : |Q0| ≤ 1) (P1' : |P1| ≤ 1)
    (Q1' : |Q1| ≤ 1) (x : |D₁ * (N * (2 ^ 50 * P0) * C + ((-1 : ℤ) : ℝ) * (N * (2 ^ 50 * Q0) * T)) + -(N * 70368744177664 * D₁) * m1| ≤ K * N * 70368744177664 * D₁)
    (y : |10692 * W * (D₂ * ((((-2250000 : ℤ) : ℝ) + 10000 / 3087 * q * (((-2250423 : ℤ) : ℝ) + 10000 / 3087 * q * 0)) *
      ((N * (2 ^ 50 * P0) + ((2 : ℤ) : ℝ) * (N * (2 ^ 50 * P1))) * C + ((-1 : ℤ) : ℝ) * ((N * (2 ^ 50 * Q0) + ((2 : ℤ) : ℝ) * (N * (2 ^ 50 * Q1))) * T)) +
      ((-26244000 : ℤ) : ℝ) * (N * (2 ^ 50 * P0) * T + ((1 : ℤ) : ℝ) * (N * (2 ^ 50 * Q0) * C)))) + -(14580000 * N * 70368744177664 * D₂) * v1| ≤
      K' * N * 70368744177664 * D₂) :
    |P0 * k - Q0 * s - m1 / 2 ^ 54| ≤ 3 * ε + K / 2 ^ 54 ∧
      |-(9 / 5 * (5 / 9 * q + 125 / 729)) * ((P0 / 2 + P1) * k - (Q0 / 2 + Q1) * s) - 9 / 5 * (P0 * s + Q0 * k) - v1 / (10692 * W * 2 ^ 54)| ≤
        8 * ε + K' / (14580000 * 10692 * W * 2 ^ 54) := by
  have ε0 := (abs_nonneg _).trans hc
  have mm : ∀ {a B d : ℝ}, |a| ≤ B → |d| ≤ ε → |a * d| ≤ B * ε := fun {a B d} ha hd => by
    rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  push_cast at x y
  constructor
  · have r : |P0 * (C / 2 ^ 50) - Q0 * (T / 2 ^ 50) - m1 / 2 ^ 54| ≤ K / 2 ^ 54 := by
      have p : 0 < D₁ * N * 2 ^ 100 := by positivity
      refine le_of_mul_le_mul_left ?_ p
      rw [← abs_of_pos p, ← abs_mul, abs_of_pos p]
      refine (le_of_eq ?_).trans (x.trans (le_of_eq ?_))
      · congr 1; ring
      · ring
    rw [show P0 * k - Q0 * s - m1 / 2 ^ 54 = -(P0 * (C / 2 ^ 50 - k)) + Q0 * (T / 2 ^ 50 - s) +
      (P0 * (C / 2 ^ 50) - Q0 * (T / 2 ^ 50) - m1 / 2 ^ 54) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    linarith only [mm P0' hc, mm Q0' hs, r]
  · have r : |-(9 / 5 * (5 / 9 * q + 125 / 729)) * ((P0 / 2 + P1) * (C / 2 ^ 50) - (Q0 / 2 + Q1) * (T / 2 ^ 50)) -
        9 / 5 * (P0 * (T / 2 ^ 50) + Q0 * (C / 2 ^ 50)) - v1 / (10692 * W * 2 ^ 54)| ≤ K' / (14580000 * 10692 * W * 2 ^ 54) := by
      have p : 0 < D₂ * N * 2 ^ 100 * (14580000 * 10692 * W) := by positivity
      refine le_of_mul_le_mul_left ?_ p
      rw [← abs_of_pos p, ← abs_mul, abs_of_pos p]
      refine (le_of_eq ?_).trans (y.trans (le_of_eq ?_))
      · congr 1; field_simp; ring
      · field_simp; norm_num
    have A' : |-(9 / 5 * (5 / 9 * q + 125 / 729))| ≤ 31 / 50 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith only [hq1]
    have B1 : |P0 / 2 + P1| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_two]; linarith only [P0', P1']
    have B2 : |Q0 / 2 + Q1| ≤ 3 / 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_two]; linarith only [Q0', Q1']
    have t1 : |(P0 / 2 + P1) * (C / 2 ^ 50 - k) - (Q0 / 2 + Q1) * (T / 2 ^ 50 - s)| ≤ 7 / 2 * ε := by
      refine (abs_sub _ _).trans ?_; linarith only [mm B1 hc, mm B2 hs]
    have t2 : |P0 * (T / 2 ^ 50 - s) + Q0 * (C / 2 ^ 50 - k)| ≤ 3 * ε := by
      refine (abs_add_le _ _).trans ?_; linarith only [mm P0' hs, mm Q0' hc]
    have t3 := mul_le_mul A' t1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at t3
    rw [show -(9 / 5 * (5 / 9 * q + 125 / 729)) * ((P0 / 2 + P1) * k - (Q0 / 2 + Q1) * s) - 9 / 5 * (P0 * s + Q0 * k) - v1 / (10692 * W * 2 ^ 54) =
      -(-(9 / 5 * (5 / 9 * q + 125 / 729)) * ((P0 / 2 + P1) * (C / 2 ^ 50 - k) - (Q0 / 2 + Q1) * (T / 2 ^ 50 - s))) +
      9 / 5 * (P0 * (T / 2 ^ 50 - s) + Q0 * (C / 2 ^ 50 - k)) + (-(9 / 5 * (5 / 9 * q + 125 / 729)) * ((P0 / 2 + P1) * (C / 2 ^ 50) - (Q0 / 2 + Q1) * (T / 2 ^ 50)) -
        9 / 5 * (P0 * (T / 2 ^ 50) + Q0 * (C / 2 ^ 50)) - v1 / (10692 * W * 2 ^ 54)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_mul (9 / 5 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 9 / 5)]
    linarith only [t2, t3, r, ε0]

theorem edgeOK_spec {n K K' : ℕ} {P Q : List (List ℤ)} {C S : List ℤ} {c : Cl} {M : List (List ℤ)}
    (h : edgeOK n K K' P Q C S c M = true) (hz : szOK n P Q = true) {q k s ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 10 / 33)
    (hA : (c.A : ℝ) / 132 ≤ q) (hB : q ≤ (c.A + c.B) / 132)
    (hc : |ev1 (10000 / 3087 * q) C / 2 ^ 50 - k| ≤ ε) (hs : |ev1 (10000 / 3087 * q) S / 2 ^ 50 - s| ≤ ε) :
    |eF (polM (2000 / 343) 5 0 P) (polM (2000 / 343) 5 0 Q) (5 / 9 * q) k s - pT c M q S1| ≤ 3 * ε + K / 2 ^ 54 ∧
      |eV (polM (2000 / 343) 5 0 P) (polM (2000 / 343) 5 0 Q) (5 / 9 * q) k s - pV c M q S1| ≤ 8 * ε + K' / (14580000 * 10692 * c.W * 2 ^ 54) := by
  rw [edgeOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨W0, B0, L8⟩, lP, lQ⟩, x, y⟩ := h
  have wR : (0 : ℝ) < c.W := by exact_mod_cast W0
  have bR : (0 : ℝ) < c.B := by exact_mod_cast B0
  have L8' : (c.L : ℝ) + c.W = 8 := by exact_mod_cast L8
  have i : c.In q S1 := ⟨W0, B0, hA, hB, by rw [S1]; linarith only [L8', wR], by rw [S1, L8']; norm_num⟩
  obtain ⟨-, b0, b1⟩ := i.ab
  have a1 : aC c S1 = 1 := by rw [aC, S1, div_eq_one_iff_eq wR.ne']; linarith only [L8']
  have hx : ((101871 : ℤ) : ℝ) * (10000 / 3087 * q) = ((2500 * c.A : ℤ) : ℝ) + ((2500 * c.B : ℤ) : ℝ) * bC c q := by
    rw [bC]; push_cast; field_simp; ring
  obtain ⟨d1, v1⟩ := cmp_ev (by norm_num) hx (eFL P Q C S)
  obtain ⟨d2, v2⟩ := cmp_ev (by norm_num) hx (eVL P Q C S)
  have x := cOK_spec x b0 b1
  have y := cOK_spec y b0 b1
  have tn : ∀ {d : ℤ} {m : ℕ}, (d : ℝ) = ((101871 : ℤ) : ℝ) ^ m → ((d.toNat : ℕ) : ℝ) = 101871 ^ m := fun {d m} h => by
    have : (0 : ℤ) ≤ d := by have : (0 : ℝ) ≤ d := by rw [h]; positivity
                             exact_mod_cast this
    rw [show ((d.toNat : ℕ) : ℝ) = ((d.toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg this, h]; push_cast; rfl
  simp only [ad1_ev, smul_ev, v1, v2, sumR_ev] at x y
  push_cast at x y
  rw [tn d1, d1] at x
  rw [tn d2, d2] at y
  push_cast at x y
  have ε0 := (abs_nonneg _).trans hc
  simp only [szOK, Bool.and_eq_true] at hz
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
  have p0 := sz lP z1 hq hq1
  have q0 := sz lQ z2 hq hq1
  have p1 := sz lP z3 hq hq1
  have q1 := sz lQ z4 hq hq1
  have hD1 : 0 < (101871 : ℝ) ^ (eFL P Q C S).length := by positivity
  have hD2 : 0 < (101871 : ℝ) ^ (eVL P Q C S).length := by positivity
  generalize (101871 : ℝ) ^ (eFL P Q C S).length = D1 at x hD1
  generalize (101871 : ℝ) ^ (eVL P Q C S).length = D2 at y hD2
  rw [eFL, ad1_ev, mul_ev1, mul_ev1, cs_ev lP, cs_ev lQ] at x
  simp only [eVL, ad1_ev, mul_ev1, cs_ev lP, cs_ev lQ, ev1] at y
  rw [pT, pV, a1, eF, eV]
  generalize pe 0 (polM (2000 / 343) 5 0 P) (5 / 9 * q) (125 / 729) = P0 at *
  generalize pe 0 (polM (2000 / 343) 5 0 Q) (5 / 9 * q) (125 / 729) = Q0 at *
  generalize pe 1 (polM (2000 / 343) 5 0 P) (5 / 9 * q) (125 / 729) = P1 at *
  generalize pe 1 (polM (2000 / 343) 5 0 Q) (5 / 9 * q) (125 / 729) = Q1 at *
  have N0 : (0 : ℝ) < 729 ^ n := by positivity
  generalize (729 : ℝ) ^ n = N at *
  generalize ev1 (10000 / 3087 * q) C = C at *
  generalize ev1 (10000 / 3087 * q) S = T at *
  generalize ev2 1 (bC c q) M = m1 at *
  generalize ev2 1 (bC c q) (vM c M) = v1 at *
  push_cast at p0 q0 p1 q1
  have P0' : |P0| ≤ 2 := p0.trans (by norm_num)
  have Q0' : |Q0| ≤ 1 := q0.trans (by norm_num)
  have P1' : |P1| ≤ 1 := p1.trans (by norm_num)
  have Q1' : |Q1| ≤ 1 := q1.trans (by norm_num)
  exact edge_fin hq hq1 wR hD1 hD2 N0 hc hs P0' Q0' P1' Q1' x y

end Mathri.Special.BesselJV
