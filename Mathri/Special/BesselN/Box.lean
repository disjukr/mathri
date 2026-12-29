/-
A checker of `f a b ≥ 0` on `[0, 1]²` for a polynomial with integer coefficients (`nnOK`): on each cell of a grid its
Bernstein coefficients are nonnegative. Those of `Σ c_k·x^k` on `[lo/D, hi/D]`, with `α = hi - D·x`, `β = D·x - lo`, are the
coefficients of a form in `α` and `β`, by Horner's rule in `x·(hi - lo)·D = lo·α + hi·β` (`bern`).
-/
module

public import Mathri.Real.PolyBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (force force_eq)

/-- `Σ c_k·x^k`. -/
noncomputable def ev1 (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: p => c + x * ev1 x p

/-- `Σ M_ij·a^i·b^j`. -/
noncomputable def ev2 (a b : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | r :: M => ev1 b r + a * ev2 a b M

/-- A form in `α` and `β`. -/
noncomputable def hv (α β : ℝ) : List ℝ → ℝ
  | [] => 0
  | h :: t => h * α ^ t.length + β * hv α β t

theorem hv_nonneg {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) : ∀ l : List ℝ, (∀ h ∈ l, 0 ≤ h) → 0 ≤ hv α β l
  | [], _ => le_rfl
  | h :: t, H => by
    have := hv_nonneg ha hb t fun x hx => H x (List.mem_cons_of_mem _ hx)
    have := H h List.mem_cons_self
    rw [hv]; positivity

noncomputable def castL (l : List ℤ) : List ℝ := l.map fun c : ℤ => (c : ℝ)

/-- The form times `p·α + q·β`, plus `c·α^length`. -/
def mulL (p q : ℤ) : ℤ → List ℤ → List ℤ
  | c, [] => [c]
  | c, h :: t => Int.add c (Int.mul p h) :: mulL p q (Int.mul q h) t

theorem mulL_cons (p q c h : ℤ) (t : List ℤ) : mulL p q c (h :: t) = (c + p * h) :: mulL p q (q * h) t := rfl

@[simp] theorem mulL_length (p q : ℤ) : ∀ (l : List ℤ) (c : ℤ), (mulL p q c l).length = l.length + 1
  | [], _ => rfl
  | h :: t, c => by simp [mulL_cons, mulL_length p q t]

theorem mulL_hv (p q : ℤ) (α β : ℝ) : ∀ (l : List ℤ) (c : ℤ),
    hv α β (castL (mulL p q c l)) = c * α ^ l.length + (p * α + q * β) * hv α β (castL l)
  | [], c => by simp [mulL, castL, hv]
  | h :: t, c => by
    have := mulL_hv p q α β t (q * h)
    simp only [castL] at this
    simp only [mulL_cons, castL, List.map_cons, hv, List.length_map, mulL_length, this, List.length_cons]
    push_cast; ring

/-- `c·s + l`, of one length. -/
def axL (c : ℤ) (s l : List ℤ) : List ℤ := List.zipWith (fun x y => Int.add (Int.mul c x) y) s l

theorem axL_hv (c : ℤ) (α β : ℝ) : ∀ s l : List ℤ, s.length = l.length →
    hv α β (castL (axL c s l)) = c * hv α β (castL s) + hv α β (castL l)
  | [], [], _ => by simp [axL, castL, hv]
  | x :: s, y :: l, h => by
    have h : s.length = l.length := by simpa using h
    have := axL_hv c α β s l h
    simp only [castL, axL] at this
    simp only [axL, castL, List.zipWith_cons_cons, List.map_cons, hv, this, List.length_map, List.length_zipWith, h, min_self]
    rw [show (Int.add (Int.mul c x) y) = c * x + y from rfl]
    push_cast; ring

/-- The Bernstein coefficients, and the form `(D·(α + β))^length`. -/
def bern (lo hi D : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: p => (axL c (bern lo hi D p).2 (mulL lo hi 0 (bern lo hi D p).1), mulL D D 0 (bern lo hi D p).2)

theorem bern_length (lo hi D : ℤ) : ∀ p : List ℤ, (bern lo hi D p).1.length = p.length ∧ (bern lo hi D p).2.length = p.length + 1
  | [] => ⟨rfl, rfl⟩
  | c :: p => by
    obtain ⟨a, b⟩ := bern_length lo hi D p
    simp [bern, axL, a, b]

theorem bern_hv {lo hi D : ℤ} {x α β : ℝ} (ha : α = hi - D * x) (hb : β = D * x - lo) : ∀ p : List ℤ,
    hv α β (castL (bern lo hi D p).2) = (((hi : ℝ) - lo) * D) ^ p.length ∧
      ((hi : ℝ) - lo) * D * hv α β (castL (bern lo hi D p).1) = (((hi : ℝ) - lo) * D) ^ p.length * ev1 x p
  | [] => by simp [bern, castL, hv, ev1]
  | c :: p => by
    obtain ⟨a, b⟩ := bern_hv ha hb p
    obtain ⟨l1, l2⟩ := bern_length lo hi D p
    have e1 : (lo : ℝ) * α + hi * β = x * (((hi : ℝ) - lo) * D) := by rw [ha, hb]; ring
    have e2 : (D : ℝ) * α + D * β = ((hi : ℝ) - lo) * D := by rw [ha, hb]; ring
    simp only [bern]
    rw [mulL_hv, axL_hv _ _ _ _ _ (by rw [l2, mulL_length, l1]), mulL_hv, a, e1, e2]
    constructor
    · rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons, ev1]; push_cast
      linear_combination x * (((hi : ℝ) - lo) * D) * b

def nn (l : List ℤ) : Bool := l.all fun c => decide (0 ≤ c)

theorem nn_hv {l : List ℤ} (h : nn l = true) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) : 0 ≤ hv α β (castL l) := by
  refine hv_nonneg ha hb _ fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact_mod_cast of_decide_eq_true (List.all_eq_true.1 h c hc)

theorem bern_nonneg {lo hi D : ℤ} {x : ℝ} (hD : 0 < D) (hlt : lo < hi) (h1 : (lo : ℝ) ≤ D * x) (h2 : (D : ℝ) * x ≤ hi) {p : List ℤ}
    (h : nn (bern lo hi D p).1 = true) : 0 ≤ ev1 x p := by
  have b := (bern_hv (x := x) (lo := lo) (hi := hi) (D := D) rfl rfl p).2
  have n := nn_hv h (sub_nonneg.2 h2) (sub_nonneg.2 h1)
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have w0 : (0 : ℝ) < (hi : ℝ) - lo := sub_pos.2 (by exact_mod_cast hlt)
  have w : 0 < ((hi : ℝ) - lo) * D := by positivity
  refine nonneg_of_mul_nonneg_right ?_ (pow_pos w p.length)
  rw [← b]; positivity

/-! ## Two variables -/

/-- The columns of rows of `m` entries. -/
def cols (m : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate m []
  | r :: M => List.zipWith List.cons r (cols m M)

theorem cols_length (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → (cols m M).length = m
  | [], _ => by simp [cols]
  | r :: M, h => by
    rw [cols, List.length_zipWith, h r List.mem_cons_self, cols_length m M fun r hr => h r (List.mem_cons_of_mem _ hr), min_self]

private theorem hv_zip (a α β : ℝ) : ∀ (r : List ℤ) (C : List (List ℤ)), r.length = C.length →
    hv α β ((List.zipWith List.cons r C).map (ev1 a)) = hv α β (castL r) + a * hv α β (C.map (ev1 a))
  | [], [], _ => by simp [castL, hv]
  | c :: r, l :: C, h => by
    have h : r.length = C.length := by simpa using h
    have := hv_zip a α β r C h
    simp only [castL] at this
    simp only [castL, List.zipWith_cons_cons, List.map_cons, hv, this, List.length_map, List.length_zipWith, h, min_self, ev1]
    ring

private theorem hv_nil (a α β : ℝ) : ∀ m : ℕ, hv α β ((List.replicate m ([] : List ℤ)).map (ev1 a)) = 0
  | 0 => rfl
  | m + 1 => by rw [List.replicate_succ, List.map_cons, hv, hv_nil a α β m, ev1]; ring

/-- `Σ a^i·hv(row i)`. -/
noncomputable def sh (a α β : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | r :: M => hv α β (castL r) + a * sh a α β M

theorem cols_hv (a α β : ℝ) (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    hv α β ((cols m M).map (ev1 a)) = sh a α β M
  | [], _ => hv_nil a α β m
  | r :: M, h => by
    have hM := fun r hr => h r (List.mem_cons_of_mem _ hr)
    rw [cols, hv_zip _ _ _ _ _ (by rw [h r List.mem_cons_self, cols_length m M hM]), cols_hv a α β m M hM, sh]

/-- `bern` for the kernel: every list is evaluated once. -/
def bernF {α : Type} (lo hi D : ℤ) : List ℤ → (List ℤ → List ℤ → α) → α
  | [], k => k [] [1]
  | c :: p, k => bernF lo hi D p fun h s => force (axL c s (mulL lo hi 0 h)) fun h' => force (mulL D D 0 s) fun s' => k h' s'

theorem bernF_eq {α : Type} (lo hi D : ℤ) : ∀ (p : List ℤ) (k : List ℤ → List ℤ → α),
    bernF lo hi D p k = k (bern lo hi D p).1 (bern lo hi D p).2
  | [], _ => rfl
  | c :: p, k => by rw [bernF, bernF_eq lo hi D p]; simp only [force_eq, bern]

/-- `k M`, with the entries of `M` evaluated first. -/
def force2 {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], k => k []
  | r :: M, k => force r fun r => force2 M fun M => k (r :: M)

@[simp] theorem force2_eq {α : Type} : ∀ (M : List (List ℤ)) (k : List (List ℤ) → α), force2 M k = k M
  | [], _ => rfl
  | r :: M, k => by rw [force2, force_eq, force2_eq M]

/-- The cells of the edges `l, e₁, e₂, …`, which end at `D`. -/
def cuts (D : ℤ) (f : ℤ → ℤ → Bool) : ℤ → List ℤ → Bool
  | l, [] => decide (l = D)
  | l, e :: E => decide (l < e) && f l e && cuts D f e E

theorem cuts_spec {D : ℤ} {f : ℤ → ℤ → Bool} {y : ℝ} : ∀ (E : List ℤ) (l : ℤ), cuts D f l E = true → (l : ℝ) ≤ y → y ≤ D →
    ((l : ℝ) < y ∨ l < D) →
    ∃ l h : ℤ, l < h ∧ f l h = true ∧ (l : ℝ) ≤ y ∧ y ≤ h
  | [], l, h, h1, h2, h3 => by
    rw [cuts, decide_eq_true_eq] at h
    subst h
    exact absurd h3 (not_or.2 ⟨not_lt.2 h2, lt_irrefl _⟩)
  | e :: E, l, h, h1, h2, _ => by
    rw [cuts, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt y e with c | c
    · exact ⟨l, e, h.1.1, h.1.2, h1, c⟩
    · exact cuts_spec E e h.2 c.le h2 (.inl c)

/-- The strip `b` in `[l₂, h₂]/D`, cut in cells of `a` at the edges `E/D`. -/
def stripOK (m : ℕ) (D : ℤ) (E : List ℤ) (M : List (List ℤ)) (l₂ h₂ : ℤ) : Bool :=
  force2 M fun M => M.all (fun r => decide (r.length = m)) &&
    force2 (M.map fun r => bernF l₂ h₂ D r fun h _ => h) fun R => force2 (cols m R) fun C =>
      cuts D (fun l₁ h₁ => C.all fun c => bernF l₁ h₁ D c fun h _ => nn h) 0 E

private theorem sh_bern {lo hi D : ℤ} {a b : ℝ} (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    ((hi : ℝ) - lo) * D * sh a (hi - D * b) (D * b - lo) (M.map fun r => (bern lo hi D r).1) = (((hi : ℝ) - lo) * D) ^ m * ev2 a b M
  | [], _ => by simp [sh, ev2]
  | r :: M, h => by
    have ih := sh_bern (lo := lo) (hi := hi) (D := D) (a := a) (b := b) m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e := (bern_hv (x := b) (lo := lo) (hi := hi) (D := D) rfl rfl r).2
    rw [h r List.mem_cons_self] at e
    rw [List.map_cons, sh, ev2]
    linear_combination e + a * ih

theorem stripOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {l₂ h₂ : ℤ} {M : List (List ℤ)} (h : stripOK m D E M l₂ h₂ = true)
    (hD : 0 < D) (w₂ : l₂ < h₂) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b1 : (l₂ : ℝ) ≤ D * b) (b2 : (D : ℝ) * b ≤ h₂) :
    0 ≤ ev2 a b M := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  simp only [stripOK, force2_eq, bernF_eq, Bool.and_eq_true] at h
  have hM : ∀ r ∈ M, r.length = m := fun r hr => of_decide_eq_true (List.all_eq_true.1 h.1 r hr)
  obtain ⟨l₁, h₁, w₁, h, p1, p2⟩ := cuts_spec (y := D * a) E 0 h.2 (by push_cast; positivity)
    (by linarith only [mul_le_mul_of_nonneg_left a1 D0.le]) (.inr hD)
  have e := sh_bern (lo := l₂) (hi := h₂) (D := D) (a := a) (b := b) m M hM
  have c := cols_hv a (h₂ - D * b) (D * b - l₂) m (M.map fun r => (bern l₂ h₂ D r).1) (by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    rw [(bern_length _ _ _ s).1, hM s hs])
  have n : 0 ≤ sh a (h₂ - D * b) (D * b - l₂) (M.map fun r => (bern l₂ h₂ D r).1) := by
    rw [← c]
    refine hv_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 b1) _ fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact bern_nonneg hD w₁ p1 p2 (List.all_eq_true.1 h p hp)
  have w0 : (0 : ℝ) < (h₂ : ℝ) - l₂ := sub_pos.2 (by exact_mod_cast w₂)
  refine nonneg_of_mul_nonneg_right ?_ (pow_pos (mul_pos w0 D0) m)
  rw [← e]; positivity

/-- `f ≥ 0` on `[0, 1]²`, on the grid of the edges `E/D`. -/
def nnOK (m : ℕ) (D : ℤ) (E : List ℤ) (M : List (List ℤ)) : Bool := decide (0 < D) && cuts D (stripOK m D E M) 0 E

theorem nnOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {M : List (List ℤ)} (h : nnOK m D E M = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) : 0 ≤ ev2 a b M := by
  rw [nnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hD, h⟩ := h
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨l₂, h₂, w₂, h, q1, q2⟩ := cuts_spec (y := D * b) E 0 h (by push_cast; positivity)
    (by linarith only [mul_le_mul_of_nonneg_left b1 D0.le]) (.inr hD)
  exact stripOK_spec h hD w₂ a0 a1 q1 q2

end Mathri.Special.BesselN
