/-
`log Γ(c + h) - log Γ(c)` for a dyadic `c = a/2^t` against a polynomial `h·Σ W_j/2^100·h^j` with integer coefficients
(`lgTayOK`, `lgTayOK_spec`), an error relative to `|h|`: the coefficients are `ψ(c)` and those of the expansion of `ψ`
(`tayOK`), each divided by its power, and the difference of the derivatives is bounded.
`lgNear`: an integer next to `2^120·log Γ(c)`.
-/
module

public import Mathri.Special.Beta.F64.PsiTay
public import Mathri.Special.Digamma.Encl
public import Mathri.Special.Beta.Real
public import FloatLib.Numerics.Enclosure.Special.Gamma
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.Real Mathri.Poly FloatLib.Numerics
open Mathri.Special.Digamma (psi psi_eq psi_step reg_pos alt psiNear psiNear_spec)

theorem hasDerivAt_lG {x : ℝ} (hx : 0 < x) : HasDerivAt lG (psi x) x := by
  have h1 : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma fun m => by
    have := Nat.cast_nonneg (α := ℝ) m; intro h; linarith only [this, h, hx]
  exact h1.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'

/-- `Σ (j + k)·L_j·x^j`. -/
def evD (x : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, l :: L => k * l + x * evD x (k + 1) L

private theorem hasDerivAt_ev (x : ℝ) : ∀ (k : ℕ) (L : List ℤ),
    HasDerivAt (fun y => y ^ (k + 1) * ev L y) (x ^ k * evD x (k + 1) L) x
  | k, [] => by simpa [ev, evD] using hasDerivAt_const x (0 : ℝ)
  | k, l :: L => by
    have h1 := (hasDerivAt_pow (k + 1) x).mul_const (l : ℝ)
    have h2 := h1.add (hasDerivAt_ev x (k + 1) L)
    convert h2 using 1
    · funext y; simp only [ev, Pi.add_apply]; ring
    · simp only [evD]; push_cast; ring

/-- The coefficients of the derivative. -/
def dL : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, l :: L => (k : ℤ) * l :: dL (k + 1) L

theorem ev_dL (x : ℝ) : ∀ (k : ℕ) (L : List ℤ), ev (dL k L) x = evD x k L
  | _, [] => rfl
  | k, l :: L => by rw [dL, ev, evD, ev_dL x (k + 1) L]; push_cast; ring

/-- `W_j·(j + k) ≈ Z_j`. -/
def divOK : ℕ → List ℤ → List ℤ → Bool
  | _, [], [] => true
  | k, w :: W, z :: Z => decide (|(k : ℤ) * w - z| ≤ 64) && divOK (k + 1) W Z
  | _, _, _ => false

private theorem divOK_spec {x : ℝ} (hx : |x| ≤ 9 / 16) : ∀ {k : ℕ} {W Z : List ℤ}, divOK k W Z = true →
    |evD x k W - ev Z x| ≤ 160
  | _, [], [], _ => by simp [evD, ev]
  | k, w :: W, z :: Z, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have a1 : |(k : ℝ) * w - z| ≤ 64 := by exact_mod_cast of_decide_eq_true h1
    have a2 := divOK_spec hx h2
    rw [evD, ev, show (k : ℝ) * w + x * evD x (k + 1) W - (z + x * ev Z x) =
      (k * w - z) + x * (evD x (k + 1) W - ev Z x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hx a2 (abs_nonneg _) (by norm_num)
    linarith only [this, a1]

/-- The check: `y1 ≈ 2^120·ψ(c)`. -/
def lgTayOK (t a S b s : ℕ) (Z : List ℤ) (z y1 : ℤ) (W : List ℤ) : Bool :=
  tayOK t a S b s Z z && psiNear 120 t a 200 80 160 (2 ^ 10) y1 (2 ^ 13) &&
    match W with
    | [] => false
    | w :: W => decide (|w * 2 ^ 20 - y1| ≤ 2 ^ 20) && divOK 2 W (alt Z)

/-- What the check says about the sizes. -/
theorem lgTayOK_size {t a S b s : ℕ} {Z : List ℤ} {z y1 : ℤ} {W : List ℤ} (h : lgTayOK t a S b s Z z y1 W = true) :
    0 < (a : ℝ) / 2 ^ t ∧ (b : ℝ) / 2 ^ s ≤ (a : ℝ) / 2 ^ t / 2 ∧ (b : ℝ) / 2 ^ s ≤ 9 / 16 := by
  unfold lgTayOK at h
  obtain ⟨h12, -⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, -⟩ := Bool.and_eq_true_iff.1 h12
  have h1' := h1
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at h1'
  obtain ⟨⟨⟨-, ha⟩, b1, b2⟩, -⟩ := h1'
  have ha : 0 < a := by
    simp only [hzNear, forceN_eq, Bool.and_eq_true, Nat.ble_eq] at ha; exact ha.1.1.2
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have b1' : 2 * ((b : ℝ) * 2 ^ t) ≤ a * 2 ^ s := by exact_mod_cast b1
  have b2' : 16 * (b : ℝ) ≤ 9 * 2 ^ s := by exact_mod_cast b2
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [b1']
  · rw [div_le_div_iff₀ hs (by norm_num)]; linarith only [b2']

/-- **The expansion of `ψ`**. -/
theorem lgTayOK_psi {t a S b s : ℕ} {Z : List ℤ} {z y1 : ℤ} {W : List ℤ} (h : lgTayOK t a S b s Z z y1 W = true)
    {y : ℝ} (hy1 : |y| ≤ (b : ℝ) / 2 ^ s) : |psi ((a : ℝ) / 2 ^ t + y) - evD y 1 W / 2 ^ 100| ≤ 3 / 2 ^ 64 := by
  obtain ⟨-, -, hr2⟩ := lgTayOK_size h
  unfold lgTayOK at h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  have hp := psiNear_spec h2
  cases W with
  | nil => exact absurd h3 Bool.false_ne_true
  | cons w W =>
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h3
  have hw : |(w : ℝ) * 2 ^ 20 - y1| ≤ 2 ^ 20 := by exact_mod_cast of_decide_eq_true h3
  set c := (a : ℝ) / 2 ^ t
  have hy2 : |y| ≤ 9 / 16 := hy1.trans hr2
  have k1 := tayOK_spec h1 hy1
  have k2 := divOK_spec hy2 h4
  rw [evD]
  push_cast at hp
  rw [show (1 + 1 : ℕ) = 2 from rfl]
  push_cast
  have m1 := mul_le_mul_of_nonneg_right hy2 (show (0 : ℝ) ≤ 5 / 2 ^ 64 by positivity)
  have m2 := mul_le_mul hy2 k2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at m2
  rw [show psi (c + y) - (1 * (w : ℝ) + y * evD y 2 W) / 2 ^ 100 =
      (psi (c + y) - psi c - y * (ev (alt Z) y / 2 ^ 100)) + (psi c - y1 / 2 ^ 120) - ((w : ℝ) * 2 ^ 20 - y1) / 2 ^ 120 -
        y * (evD y 2 W - ev (alt Z) y) / 2 ^ 100 by ring]
  obtain ⟨p1, p2⟩ := abs_le.1 k1
  obtain ⟨p3, p4⟩ := abs_le.1 hp
  obtain ⟨p5, p6⟩ := abs_le.1 hw
  obtain ⟨p7, p8⟩ := abs_le.1 m2
  rw [abs_le]
  constructor <;> linarith only [p1, p2, p3, p4, p5, p6, p7, p8, m1]

/-- **The expansion of `log Γ`**. -/
theorem lgTayOK_spec {t a S b s : ℕ} {Z : List ℤ} {z y1 : ℤ} {W : List ℤ} (h : lgTayOK t a S b s Z z y1 W = true)
    {x : ℝ} (hx : |x| ≤ (b : ℝ) / 2 ^ s) :
    |lG ((a : ℝ) / 2 ^ t + x) - lG ((a : ℝ) / 2 ^ t) - x * (ev W x / 2 ^ 100)| ≤ |x| * (3 / 2 ^ 64) := by
  obtain ⟨hc, hrc, -⟩ := lgTayOK_size h
  have hr0 : 0 ≤ (b : ℝ) / 2 ^ s := (abs_nonneg x).trans hx
  have key : ∀ y ∈ Set.Icc (-((b : ℝ) / 2 ^ s)) ((b : ℝ) / 2 ^ s),
      ‖psi ((a : ℝ) / 2 ^ t + y) - y ^ 0 * evD y (0 + 1) W / 2 ^ 100‖ ≤ 3 / 2 ^ 64 := by
    intro y hy
    rw [Real.norm_eq_abs, pow_zero, one_mul]
    exact lgTayOK_psi h (abs_le.2 hy)
  set c := (a : ℝ) / 2 ^ t
  set r := (b : ℝ) / 2 ^ s
  have hd : ∀ y ∈ Set.Icc (-r) r, HasDerivWithinAt (fun y => lG (c + y) - y ^ (0 + 1) * ev W y / 2 ^ 100)
      (psi (c + y) - y ^ 0 * evD y (0 + 1) W / 2 ^ 100) (Set.Icc (-r) r) y := by
    intro y hy
    have d1 : HasDerivAt (fun y => lG (c + y)) (psi (c + y)) y := by
      have := (hasDerivAt_lG (x := c + y) (by linarith only [hy.1, hrc, hc])).comp_const_add c y
      exact this
    exact (d1.sub ((hasDerivAt_ev y 0 W).div_const _)).hasDerivWithinAt
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd key (convex_Icc _ _)
    (show (0 : ℝ) ∈ Set.Icc (-r) r from ⟨by linarith only [hr0], hr0⟩) (show x ∈ Set.Icc (-r) r from abs_le.1 hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at m
  rw [mul_comm |x|]
  refine le_of_eq_of_le ?_ m
  congr 1
  simp only [zero_add, pow_one, add_zero]
  ring

/-- `y ≈ 2^120·log Γ(a/2^t)`. -/
def lgNear (t a : ℕ) (y : ℤ) : Bool :=
  decide (0 < a) && let I := Enclosure.lgamma ((a : ℚ) / 2 ^ t) 100
    decide ((y : ℚ) / 2 ^ 120 - 1 / 2 ^ 80 ≤ I.lo) && decide (I.hi ≤ (y : ℚ) / 2 ^ 120 + 1 / 2 ^ 80)

theorem lgNear_spec {t a : ℕ} {y : ℤ} (h : lgNear t a y = true) :
    |lG ((a : ℝ) / 2 ^ t) - y / 2 ^ 120| ≤ 1 / 2 ^ 80 := by
  simp only [lgNear, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, h1, h2⟩ := h
  have h0 : (0 : ℚ) < (a : ℚ) / 2 ^ t := by positivity
  have hpole : ∀ m : ℕ, (a : ℚ) / 2 ^ t ≠ -(m : ℚ) := by
    intro m e; have : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith only [h0, e, this]
  obtain ⟨i1, i2⟩ := (Enclosure.lgamma_spec hpole 100).1
  have e : FloatLib.Numerics.lgamma (((a : ℚ) / 2 ^ t : ℚ) : ℝ) = lG ((a : ℝ) / 2 ^ t) := by
    push_cast; rfl
  rw [e] at i1 i2
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  rw [abs_le]; constructor <;> linarith only [i1, i2, h1', h2']

end Mathri.Special.Beta.F64
