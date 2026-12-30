/-
`|f| ≤ K` on a strip of `[0, 1]²` for polynomials with integer coefficients, `K` in the second variable alone (`absT`), in one pass: the
Bernstein coefficients of `f` against those of `K`. `Mathri.Special.BesselN.stripOK` would transform `K + f` and `K - f`.
-/
module

public import Mathri.Special.BesselN.Box
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly

/-- `|xᵢ| ≤ k·uᵢ`. -/
def leL (k : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: h, u :: U => decide (Int.ofNat x.natAbs ≤ Int.mul k u) && leL k h U
  | _, _ => false

theorem leL_hv {k : ℤ} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) : ∀ h U : List ℤ, leL k h U = true → |hv α β (castL h)| ≤ k * hv α β (castL U)
  | [], [], _ => by simp [castL, hv]
  | x :: h, u :: U, e => by
    rw [leL, Bool.and_eq_true, decide_eq_true_eq] at e
    have ih := leL_hv ha hb h U e.2
    have l : h.length = U.length := by
      have := e.2
      clear ih e
      induction h generalizing U with
      | nil => cases U with | nil => rfl | cons _ _ => exact absurd this Bool.false_ne_true
      | cons _ _ ih => cases U with
        | nil => exact absurd this Bool.false_ne_true
        | cons _ _ => rw [leL, Bool.and_eq_true] at this; rw [List.length_cons, List.length_cons, ih _ this.2]
    have c : |(x : ℝ)| ≤ k * u := by
      have h1 : |x| ≤ k * u := by rw [Int.abs_eq_natAbs]; exact e.1
      exact_mod_cast h1
    simp only [castL] at ih
    simp only [castL, List.map_cons, hv, List.length_map, l]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (pow_nonneg ha _)]
    have := mul_le_mul_of_nonneg_right c (pow_nonneg ha U.length)
    have := mul_le_mul_of_nonneg_left ih hb
    linarith only [this, ‹|(x : ℝ)| * α ^ U.length ≤ _›]
  | [], _ :: _, e => absurd e Bool.false_ne_true
  | _ :: _, [], e => absurd e Bool.false_ne_true

/-- `|cᵢ(a)| ≤ kᵢ` for the columns `C` on the cell `[l, h]/D`, `U` the coefficients of 1. -/
def colS (l h D : ℤ) (U : List ℤ) : List ℤ → List (List ℤ) → Bool
  | [], [] => true
  | k :: K, c :: C => bernF l h D c (fun p _ => leL k p U) && colS l h D U K C
  | _, _ => false

/-- The coefficients of 1, `n + 1` of them. -/
def oneL (l h D : ℤ) (n : ℕ) : List ℤ := (bern l h D (1 :: List.replicate n 0)).1

/-- `|f| ≤ K(b)` for `a` in `[l, h]/D` and `b` in `[l₂, h₂]/D`, in cells of `a` at the edges `E/D`: `m` is the length of the rows and of `K`. -/
def absT (m : ℕ) (D l h : ℤ) (E : List ℤ) (K : List ℤ) (M : List (List ℤ)) (l₂ h₂ : ℤ) : Bool :=
  force2 M fun M => M.all (fun r => decide (r.length = m)) && decide (K.length = m) && decide (0 < M.length) && decide (0 < D) && decide (l < h) && decide (l₂ < h₂) &&
    force2 (M.map fun r => bernF l₂ h₂ D r fun h _ => h) fun R => force2 (cols m R) fun C => force (bern l₂ h₂ D K).1 fun k =>
      cuts h (fun l₁ h₁ => force (oneL l₁ h₁ D (M.length - 1)) fun U => colS l₁ h₁ D U k C) l E

private theorem ev1_zero (x : ℝ) : ∀ n : ℕ, ev1 x (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, ev1, ev1_zero x n]; simp

private theorem col_le {l h D k : ℤ} (hD : 0 < D) (hlt : l < h) {x : ℝ} (h1 : (l : ℝ) ≤ D * x) (h2 : (D : ℝ) * x ≤ h) {n : ℕ} {p : List ℤ}
    (hp : p.length = n + 1) (e : leL k (bern l h D p).1 (oneL l h D n) = true) : |ev1 x p| ≤ k := by
  have b := (bern_hv (x := x) (lo := l) (hi := h) (D := D) rfl rfl p).2
  have u := (bern_hv (x := x) (lo := l) (hi := h) (D := D) rfl rfl (1 :: List.replicate n 0)).2
  have g := leL_hv (sub_nonneg.2 h2) (sub_nonneg.2 h1) _ _ e
  rw [ev1, ev1_zero, List.length_cons, List.length_replicate] at u
  rw [hp] at b
  rw [oneL] at g
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have w : 0 < ((h : ℝ) - l) * D := mul_pos (sub_pos.2 (by exact_mod_cast hlt)) D0
  generalize ((h : ℝ) - l) * D = W at *
  have q := mul_le_mul_of_nonneg_left g w.le
  rw [show W * |hv (h - D * x) (D * x - l) (castL (bern l h D p).1)| = W ^ (n + 1) * |ev1 x p| by
    rw [← abs_of_pos w, ← abs_mul, abs_of_pos w, b, abs_mul, abs_of_pos (pow_pos w _)]] at q
  refine le_of_mul_le_mul_left ?_ (pow_pos w (n + 1))
  push_cast at u
  linear_combination q + k * u

private theorem hv_abs {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (a : ℝ) {l h D : ℤ} (hD : 0 < D) (hlt : l < h) (h1 : (l : ℝ) ≤ D * a)
    (h2 : (D : ℝ) * a ≤ h) {n : ℕ} : ∀ (K : List ℤ) (C : List (List ℤ)), (∀ c ∈ C, c.length = n + 1) → colS l h D (oneL l h D n) K C = true →
    K.length = C.length ∧ |hv α β (C.map (ev1 a))| ≤ hv α β (castL K)
  | [], [], _, _ => by simp [castL, hv]
  | k :: K, c :: C, hc, e => by
    rw [colS, bernF_eq, Bool.and_eq_true] at e
    obtain ⟨l1, ih⟩ := hv_abs ha hb a hD hlt h1 h2 K C (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) e.2
    have q := col_le hD hlt h1 h2 (hc c List.mem_cons_self) e.1
    refine ⟨by rw [List.length_cons, List.length_cons, l1], ?_⟩
    simp only [castL] at ih
    simp only [castL, List.map_cons, hv, List.length_map, l1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (pow_nonneg ha _)]
    exact add_le_add (mul_le_mul_of_nonneg_right q (pow_nonneg ha _)) (mul_le_mul_of_nonneg_left ih hb)
  | [], _ :: _, _, e => absurd e Bool.false_ne_true
  | _ :: _, [], _, e => absurd e Bool.false_ne_true

private theorem cols_mem (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → ∀ c ∈ cols m M, c.length = M.length
  | [], _, c, hc => by rw [cols] at hc; rw [List.eq_of_mem_replicate hc]; rfl
  | r :: M, h, c, hc => by
    have ih := cols_mem m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [cols] at hc
    generalize cols m M = C at *
    clear h
    induction r generalizing C with
    | nil => simp at hc
    | cons x r ir => cases C with
      | nil => simp at hc
      | cons d C =>
        rw [List.zipWith_cons_cons, List.mem_cons] at hc
        rcases hc with rfl | hc
        · rw [List.length_cons, List.length_cons, ih d List.mem_cons_self]
        · exact ir C hc (fun c hc => ih c (List.mem_cons_of_mem _ hc))

private theorem sh_bern {lo hi D : ℤ} {a b : ℝ} (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    ((hi : ℝ) - lo) * D * sh a (hi - D * b) (D * b - lo) (M.map fun r => (bern lo hi D r).1) = (((hi : ℝ) - lo) * D) ^ m * ev2 a b M
  | [], _ => by simp [sh, ev2]
  | r :: M, h => by
    have ih := sh_bern (lo := lo) (hi := hi) (D := D) (a := a) (b := b) m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e := (bern_hv (x := b) (lo := lo) (hi := hi) (D := D) rfl rfl r).2
    rw [h r List.mem_cons_self] at e
    rw [List.map_cons, sh, ev2]
    linear_combination e + a * ih

/-- **`|f| ≤ K` on the strip.** -/
theorem absT_spec {m : ℕ} {D l u : ℤ} {E K : List ℤ} {l₂ h₂ : ℤ} {M : List (List ℤ)} (h : absT m D l u E K M l₂ h₂ = true)
    {a b : ℝ} (a0 : (l : ℝ) ≤ D * a) (a1 : (D : ℝ) * a ≤ u) (b1 : (l₂ : ℝ) ≤ D * b) (b2 : (D : ℝ) * b ≤ h₂) : |ev2 a b M| ≤ ev1 b K := by
  simp only [absT, force2_eq, force_eq, bernF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hM, hK⟩, hn⟩, hD⟩, wl⟩, w₂⟩, h⟩ := h
  have hM : ∀ r ∈ M, r.length = m := fun r hr => of_decide_eq_true (List.all_eq_true.1 hM r hr)
  obtain ⟨l₁, h₁, w₁, h, p1, p2⟩ := cuts_spec (y := D * a) E l h a0 a1 (.inr wl)
  set R := M.map fun r => (bern l₂ h₂ D r).1 with hR
  have hR' : ∀ r ∈ R, r.length = m := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    rw [(bern_length _ _ _ s).1, hM s hs]
  have e := sh_bern (lo := l₂) (hi := h₂) (D := D) (a := a) (b := b) m M hM
  have c := cols_hv a (h₂ - D * b) (D * b - l₂) m R hR'
  have g := (hv_abs (sub_nonneg.2 b2) (sub_nonneg.2 b1) a hD w₁ p1 p2 (n := M.length - 1) _ _ (fun c hc => by
    rw [cols_mem m R hR' c hc, hR, List.length_map]; omega) h).2
  rw [c] at g
  have k := (bern_hv (x := b) (lo := l₂) (hi := h₂) (D := D) rfl rfl K).2
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have w0 : (0 : ℝ) < ((h₂ : ℝ) - l₂) * D := mul_pos (sub_pos.2 (by exact_mod_cast w₂)) D0
  rw [hK] at k
  generalize ((h₂ : ℝ) - l₂) * D = W at *
  have q := mul_le_mul_of_nonneg_left g w0.le
  rw [← abs_of_pos w0, ← abs_mul, abs_of_pos w0, e, abs_mul, abs_of_pos (pow_pos w0 _), k] at q
  exact le_of_mul_le_mul_left q (pow_pos w0 m)

theorem ev1_const (b : ℝ) (K : ℤ) (n : ℕ) : ev1 b (K :: List.replicate n 0) = K := by rw [ev1, ev1_zero, mul_zero, add_zero]

end Mathri.Special.BesselN
