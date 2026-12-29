/-
The form below the transition from integer coefficients: `W = Σ M_ij·a^i·b^j/2^50` with `a = 16ω/p` and `b = N·s³·g - k`, `s = 5043/3200`, on the
cell `ω ≤ p/16`, `k ≤ N·s³·g ≤ k + 1`. The matrix `eM k M` is that of `E W` (`cell_has`); a certificate (`resE_ok`) bounds the residual.
-/
module

public import Mathri.Special.BesselN.EdgePol
public import Mathri.Special.BesselN.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv)

/-- The row `i` of `E W`. -/
def erM (k i : ℤ) (r : List ℤ) : List ℤ :=
  ad1 1 (r.map (-2 * i * ·)) (ad1 1 ((deriv r).map (3 * k * ·)) (0 :: (deriv r).map (3 * ·)))

/-- `E W`. -/
def eM (k : ℤ) : ℤ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | i, r :: M => erM k i r :: eM k (i + 1) M

theorem erM_ev (k i : ℤ) (b : ℝ) (r : List ℤ) : ev1 b (erM k i r) = -2 * i * ev1 b r + 3 * (k + b) * ev1 b (deriv r) := by
  rw [erM, ad1_ev, ad1_ev, ev1, smul_ev, smul_ev, smul_ev]; push_cast; ring

theorem eM_has {A B : ℝ → ℝ} {κ x : ℝ} {k : ℤ} (hA : HasDerivAt A (κ * (-2 * A x)) x) (hB : HasDerivAt B (κ * (3 * (k + B x))) x) :
    ∀ (M : List (List ℤ)) (i : ℤ), HasDerivAt (fun x => ev2 (A x) (B x) M) (κ * (ev2 (A x) (B x) (eM k i M) + 2 * i * ev2 (A x) (B x) M)) x
  | [], i => by simpa [ev2, eM] using hasDerivAt_const x (0 : ℝ)
  | r :: M, i => by
    have ih := eM_has hA hB M (i + 1)
    refine (((ev1_has r (B x)).comp x hB).add (hA.mul ih)).congr_deriv ?_
    rw [eM, ev2, ev2, erM_ev]; push_cast; ring

/-- `s³ = 5043³/3200³`. -/
noncomputable def s3 : ℝ := (5043 / 3200) ^ 3

noncomputable def aC (p : ℤ) (n x : ℝ) : ℝ := 16 / p * wE n x
noncomputable def bC (N k : ℤ) (n x : ℝ) : ℝ := N * s3 * gE n x - k

/-- The form on a cell. -/
noncomputable def wC (N k p : ℤ) (M : List (List ℤ)) (n x : ℝ) : ℝ := ev2 (aC p n x) (bC N k n x) M / 2 ^ 50

theorem wC_has {N k p : ℤ} (M : List (List ℤ)) {n x : ℝ} (hx : 0 < x) (h : x < n) :
    HasDerivAt (wC N k p M n) (kE n x * wC N k p (eM k 0 M) n x / x) x := by
  have a : HasDerivAt (aC p n) (kE n x / x * (-2 * aC p n x)) x := by
    refine ((wE_has hx h).const_mul (16 / p : ℝ)).congr_deriv ?_
    rw [aC]; ring
  have b : HasDerivAt (bC N k n) (kE n x / x * (3 * (k + bC N k n x))) x := by
    refine (((gE_has hx h).const_mul (N * s3 : ℝ)).sub_const (k : ℝ)).congr_deriv ?_
    rw [bC]; ring
  refine ((eM_has a b M 0).div_const (2 ^ 50)).congr_deriv ?_
  rw [wC]; push_cast; ring

/-- `64·3200³·(k + b)·R`, `R` the residual, for `σ = ±1`. -/
def rC (N k p σ : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (eM k 0 M) fun M₁ => force2 (eM k 0 M₁) fun M₂ =>
    force2 (mAB (64 * k) (-4 * p * k) 64 (-4 * p) M₂) fun A => force2 (mAB (192 * k) (-4 * p * k) 192 (-4 * p) M₁) fun B =>
    force2 (mAB (80 * k) (-p * k) 80 (-p) M) fun C => force2 (ad2 1 A B) fun S => force2 (ad2 1 S C) fun S =>
    force2 (S.map fun r => r.map (3200 ^ 3 * ·)) fun S => force2 (ad2 (-(128 * σ * N * 5043 ^ 3)) S M₁) fun R => R

def rcOK (m : ℕ) (D : ℤ) (E : List ℤ) (N k p σ K : ℤ) (M : List (List ℤ)) : Bool :=
  force2 (rC N k p σ M) fun R => nnOK m D E ((ad2 1 [[64 * 3200 ^ 3 * k * K, 64 * 3200 ^ 3 * K]] R).map (pad m)) &&
    nnOK m D E ((ad2 (-1) [[64 * 3200 ^ 3 * k * K, 64 * 3200 ^ 3 * K]] R).map (pad m))

theorem map2_ev (c : ℤ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map fun r => r.map (c * ·)) = c * ev2 a b M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, map2_ev c a b M, smul_ev, ev2]; ring

theorem rC_ev {N k p σ : ℤ} (hN : 0 < N) (hp : 0 < p) {M : List (List ℤ)} {n x : ℝ} (hg : 0 < gE n x) :
    ev2 (aC p n x) (bC N k n x) (rC N k p σ M) = 64 * 3200 ^ 3 * (k + bC N k n x) * (2 ^ 50 *
      resE σ (wE n x) (gE n x) (wC N k p M n x) (wC N k p (eM k 0 M) n x) (wC N k p (eM k 0 (eM k 0 M)) n x)) := by
  simp only [rC, force2_eq]
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have w : wE n x = p / 16 * aC p n x := by rw [aC]; field_simp
  have g : k + bC N k n x = N * s3 * gE n x := by rw [bC]; ring
  have t : (k + bC N k n x) * (2 * σ / gE n x) = 2 * σ * (N * s3) := by rw [g]; field_simp
  rw [ad2_ev, map2_ev, ad2_ev, ad2_ev, mAB_ev, mAB_ev, mAB_ev, resE, wC, wC, wC, w]
  rw [s3] at t
  push_cast
  linear_combination (64 * 3200 ^ 3 * ev2 (aC p n x) (bC N k n x) (eM k 0 M)) * t

/-- The cell. -/
structure InC (N k p : ℤ) (n x : ℝ) : Prop where
  a1 : 16 * wE n x ≤ p
  b0 : (k : ℝ) ≤ N * s3 * gE n x
  b1 : N * s3 * gE n x ≤ k + 1

theorem InC.a {N k p : ℤ} (hp : 0 < p) {n x : ℝ} (h : InC N k p n x) (hx : 0 < x) (hn : x < n) : 0 ≤ aC p n x ∧ aC p n x ≤ 1 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have w0 := wE_pos hx hn
  constructor
  · rw [aC]; positivity
  · rw [aC, div_mul_eq_mul_div, div_le_one p0]; exact h.a1

theorem resE_ok {m : ℕ} {D : ℤ} {E : List ℤ} {N k p σ K : ℤ} {M : List (List ℤ)} (h : rcOK m D E N k p σ K M = true) (hN : 0 < N) (hp : 0 < p)
    {n x : ℝ} (hx : 0 < x) (hn : x < n) (c : InC N k p n x) :
    |resE σ (wE n x) (gE n x) (wC N k p M n x) (wC N k p (eM k 0 M) n x) (wC N k p (eM k 0 (eM k 0 M)) n x)| ≤ K / 2 ^ 50 := by
  have g0 := gE_pos hx hn
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨a0, a1⟩ := c.a hp hx hn
  have s0 : 0 < s3 := by rw [s3]; positivity
  have kb : 0 < k + bC N k n x := by rw [bC]; have := mul_pos (mul_pos N0 s0) g0; linarith only [this]
  have b0 : 0 ≤ bC N k n x := sub_nonneg.2 c.b0
  have b1 : bC N k n x ≤ 1 := by rw [bC]; linarith only [c.b1]
  rw [rcOK, force2_eq, Bool.and_eq_true] at h
  have u := nnOK_spec h.1 a0 a1 b0 b1
  have v := nnOK_spec h.2 a0 a1 b0 b1
  rw [pad2_ev, ad2_ev, rC_ev hN hp g0] at u v
  simp only [ev2, ev1] at u v
  push_cast at u v
  rw [abs_le, div_eq_mul_inv]
  have c0 : 0 < 64 * 3200 ^ 3 * (k + bC N k n x) := by positivity
  generalize resE σ (wE n x) (gE n x) (wC N k p M n x) (wC N k p (eM k 0 M) n x) (wC N k p (eM k 0 (eM k 0 M)) n x) = R at *
  constructor
  · have : 0 ≤ 64 * 3200 ^ 3 * (k + bC N k n x) * (K + 2 ^ 50 * R) := by linarith only [u]
    linarith only [nonneg_of_mul_nonneg_right this c0]
  · have : 0 ≤ 64 * 3200 ^ 3 * (k + bC N k n x) * (K - 2 ^ 50 * R) := by linarith only [v]
    linarith only [nonneg_of_mul_nonneg_right this c0]

/-- Bounds of a form: `lo ≤ 2^50·W ≤ hi`. -/
def bdOK (m : ℕ) (D : ℤ) (E : List ℤ) (lo hi : ℤ) (M : List (List ℤ)) : Bool :=
  nnOK m D E ((ad2 1 [[-lo]] M).map (pad m)) && nnOK m D E ((ad2 (-1) [[hi]] M).map (pad m))

theorem bdOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {lo hi : ℤ} {M : List (List ℤ)} (h : bdOK m D E lo hi M = true) {N k p : ℤ} (hp : 0 < p)
    {n x : ℝ} (hx : 0 < x) (hn : x < n) (c : InC N k p n x) : (lo : ℝ) / 2 ^ 50 ≤ wC N k p M n x ∧ wC N k p M n x ≤ hi / 2 ^ 50 := by
  obtain ⟨a0, a1⟩ := c.a hp hx hn
  have b0 : 0 ≤ bC N k n x := sub_nonneg.2 c.b0
  have b1 : bC N k n x ≤ 1 := by rw [bC]; linarith only [c.b1]
  rw [bdOK, Bool.and_eq_true] at h
  have u := nnOK_spec h.1 a0 a1 b0 b1
  have v := nnOK_spec h.2 a0 a1 b0 b1
  rw [pad2_ev, ad2_ev] at u v
  simp only [ev2, ev1] at u v
  push_cast at u v
  rw [wC]
  constructor <;> refine div_le_div_of_nonneg_right ?_ (by positivity)
  · linarith only [u]
  · linarith only [v]

/-! ## The certificates from their strips

The denominator of the grid is odd: with 8, the numbers are multiples of high powers of two, and the kernel is about 30 times slower on them. -/

theorem nn2 {m : ℕ} {M : List (List ℤ)} (a : stripOK m 2 [1, 2] M 0 1 = true) (b : stripOK m 2 [1, 2] M 1 2 = true) : nnOK m 2 [1, 2] M = true := by
  rw [nnOK, cuts, cuts, cuts, a, b]; rfl

theorem nn4 {m : ℕ} {M : List (List ℤ)} (a : stripOK m 7 [1, 3, 6, 7] M 0 1 = true) (b : stripOK m 7 [1, 3, 6, 7] M 1 3 = true)
    (c : stripOK m 7 [1, 3, 6, 7] M 3 6 = true) (d : stripOK m 7 [1, 3, 6, 7] M 6 7 = true) : nnOK m 7 [1, 3, 6, 7] M = true := by
  rw [nnOK, cuts, cuts, cuts, cuts, cuts, a, b, c, d]; rfl

/-- A strip of `rcOK`, for `±`. The residual is evaluated first: the kernel would do it again at every use. -/
def rcS (m : ℕ) (N k p σ K τ : ℤ) (M : List (List ℤ)) (l h : ℤ) : Bool :=
  force2 (rC N k p σ M) fun R => stripOK m 7 [1, 3, 6, 7] ((ad2 τ [[64 * 3200 ^ 3 * k * K, 64 * 3200 ^ 3 * K]] R).map (pad m)) l h

theorem rcOK_of {m : ℕ} {N k p σ K : ℤ} {M : List (List ℤ)} (a₀ : rcS m N k p σ K 1 M 0 1 = true) (a₁ : rcS m N k p σ K 1 M 1 3 = true)
    (a₂ : rcS m N k p σ K 1 M 3 6 = true) (a₃ : rcS m N k p σ K 1 M 6 7 = true) (b₀ : rcS m N k p σ K (-1) M 0 1 = true)
    (b₁ : rcS m N k p σ K (-1) M 1 3 = true) (b₂ : rcS m N k p σ K (-1) M 3 6 = true) (b₃ : rcS m N k p σ K (-1) M 6 7 = true) :
    rcOK m 7 [1, 3, 6, 7] N k p σ K M = true := by
  rw [rcS, force2_eq] at a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  rw [rcOK, force2_eq, nn4 a₀ a₁ a₂ a₃, nn4 b₀ b₁ b₂ b₃]; rfl

theorem bdOK_of {m : ℕ} {D : ℤ} {E : List ℤ} {lo hi : ℤ} {M : List (List ℤ)} (h₁ : nnOK m D E ((ad2 1 [[-lo]] M).map (pad m)) = true)
    (h₂ : nnOK m D E ((ad2 (-1) [[hi]] M).map (pad m)) = true) : bdOK m D E lo hi M = true := by
  rw [bdOK, h₁, h₂]; rfl

end Mathri.Special.BesselN
