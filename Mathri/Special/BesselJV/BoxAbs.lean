/-
`|p| ≤ r` by one Bernstein conversion: with `s_j ≥ 0` the coefficients of the constant `1`, every coefficient `h_j` of `p` has `|h_j| ≤ r·s_j`.
In one variable (`absF_spec`) and on a strip in two (`bxOK_spec`); `Mathri.Special.BesselN.Box` bounds from one side.
-/
module

public import Mathri.Special.BesselN.Box
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN
open Mathri.Poly (force force_eq)

def le2 (r : ℕ) : List ℤ → List ℤ → Bool
  | h :: t, s :: u => Nat.ble h.natAbs (Nat.mul r s.natAbs) && le2 r t u
  | _, _ => true

private theorem le2_hv {r : ℕ} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) : ∀ h s : List ℤ, h.length = s.length → (∀ c ∈ s, 0 ≤ c) → le2 r h s = true →
    |hv α β (castL h)| ≤ r * hv α β (castL s)
  | [], [], _, _, _ => by simp [castL, hv]
  | c :: t, d :: u, l, n, h => by
    have l : t.length = u.length := by simpa using l
    rw [le2, Bool.and_eq_true] at h
    have ih := le2_hv ha hb t u l (fun c hc => n c (List.mem_cons_of_mem _ hc)) h.2
    have d0 : (0 : ℝ) ≤ d := by exact_mod_cast n d List.mem_cons_self
    have k : |(c : ℝ)| ≤ r * d := by
      have : (c.natAbs : ℝ) ≤ r * d.natAbs := by exact_mod_cast Nat.le_of_ble_eq_true h.1
      rwa [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, abs_of_nonneg d0] at this
    simp only [castL] at ih
    simp only [castL, List.map_cons, hv, List.length_map, l]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (by positivity : 0 ≤ α ^ u.length)]
    have a := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ α ^ u.length)
    have b := mul_le_mul_of_nonneg_left ih hb
    linarith only [a, b]

private theorem mulL_nn {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) : ∀ (l : List ℤ) (c : ℤ), 0 ≤ c → (∀ x ∈ l, 0 ≤ x) → ∀ x ∈ mulL p q c l, 0 ≤ x
  | [], c, hc, _, x, hx => by obtain rfl : x = c := by simpa [mulL] using hx
                              exact hc
  | h :: t, c, hc, hl, x, hx => by
    have h0 := hl h List.mem_cons_self
    rw [mulL_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · positivity
    · exact mulL_nn hp hq t (q * h) (mul_nonneg hq h0) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) x hx

private theorem bern_nn {lo hi D : ℤ} (hD : 0 ≤ D) : ∀ p : List ℤ, ∀ x ∈ (bern lo hi D p).2, 0 ≤ x
  | [], x, hx => by obtain rfl : x = 1 := by simpa [bern] using hx
                    exact zero_le_one
  | _ :: p, x, hx => mulL_nn hD hD _ 0 le_rfl (bern_nn hD p) x hx

/-- `|p| ≤ r` on `[lo, hi]/D`. -/
def absF (lo hi D : ℤ) (r : ℕ) : List ℤ → Bool
  | [] => true
  | c :: p => bernF lo hi D p fun h s => force (axL c s (mulL lo hi 0 h)) fun h' => le2 r h' s

theorem absF_spec {lo hi D : ℤ} {x : ℝ} {r : ℕ} (hD : 0 < D) (hlt : lo < hi) (h1 : (lo : ℝ) ≤ D * x) (h2 : (D : ℝ) * x ≤ hi) {p : List ℤ}
    (h : absF lo hi D r p = true) : |ev1 x p| ≤ r := by
  cases p with
  | nil => rw [ev1, abs_zero]; positivity
  | cons c p =>
    simp only [absF, bernF_eq, force_eq] at h
    have D0 : (0 : ℝ) < D := by exact_mod_cast hD
    have w0 : (0 : ℝ) < (hi : ℝ) - lo := sub_pos.2 (by exact_mod_cast hlt)
    have w : 0 < ((hi : ℝ) - lo) * D := by positivity
    have b := (bern_hv (x := x) (lo := lo) (hi := hi) (D := D) rfl rfl (c :: p)).2
    have s := (bern_hv (x := x) (lo := lo) (hi := hi) (D := D) rfl rfl p).1
    obtain ⟨l1, l2⟩ := bern_length lo hi D p
    have n := le2_hv (sub_nonneg.2 h2) (sub_nonneg.2 h1) _ _ (by rw [axL, List.length_zipWith, l2, mulL_length, l1, min_self]) (bern_nn hD.le p) h
    rw [s] at n
    simp only [bern] at b
    have m := mul_le_mul_of_nonneg_left n w.le
    rw [← abs_of_pos w, ← abs_mul, abs_of_pos w, b, abs_mul, abs_of_pos (pow_pos w _), List.length_cons, pow_succ] at m
    refine le_of_mul_le_mul_left (m.trans (le_of_eq (by ring))) (by positivity : 0 < (((hi : ℝ) - lo) * D) ^ p.length * (((hi : ℝ) - lo) * D))

/-! ## Two variables: the coefficients of `1` are computed once -/

/-- The coefficients of `1` in degrees `n-1, …, 0`. -/
def sL (D : ℤ) : ℕ → List (List ℤ)
  | 0 => []
  | n + 1 => match sL D n with
    | [] => [[1]]
    | s :: S => mulL D D 0 s :: s :: S

/-- The first part of `bern`, with `sL`. -/
def bernG {α : Type} (lo hi : ℤ) : List (List ℤ) → List ℤ → (List ℤ → α) → α
  | s :: S, c :: p, k => bernG lo hi S p fun h => force (axL c s (mulL lo hi 0 h)) k
  | _, _, k => k []

private theorem sL_eq (lo hi D : ℤ) (c : ℤ) : ∀ p : List ℤ, sL D (c :: p).length = (bern lo hi D p).2 :: sL D p.length
  | [] => rfl
  | d :: p => by
    have := sL_eq lo hi D d p
    rw [List.length_cons, sL, this]; rfl

theorem bernG_eq {α : Type} (lo hi D : ℤ) : ∀ (p : List ℤ) (k : List ℤ → α), bernG lo hi (sL D p.length) p k = k (bern lo hi D p).1
  | [], _ => rfl
  | c :: p, k => by rw [sL_eq lo hi, bernG, bernG_eq lo hi D p, force_eq, bern]

/-- `|p| ≤ r`, with `sL`. -/
def absG (lo hi : ℤ) (S : List (List ℤ)) (r : ℕ) (p : List ℤ) : Bool := bernG lo hi S p fun h => le2 r h (S.headD [])

private theorem absG_eq (lo hi D : ℤ) (r : ℕ) (p : List ℤ) : absG lo hi (sL D p.length) r p = absF lo hi D r p := by
  cases p with
  | nil => rfl
  | cons c p => rw [absG, bernG_eq, sL_eq lo hi, absF, bernF_eq, force_eq]; rfl

/-- Columns `C` against `r` times the coefficients `s` of one. -/
def le3 (lo hi : ℤ) (X : List (List ℤ)) (r : ℕ) : List (List ℤ) → List ℤ → Bool
  | c :: C, s :: S => absG lo hi X (Nat.mul r s.natAbs) c && le3 lo hi X r C S
  | _, _ => true

private theorem le3_hv {lo hi D : ℤ} {r : ℕ} {a α β : ℝ} (hD : 0 < D) (hlt : lo < hi) (h1 : (lo : ℝ) ≤ D * a) (h2 : (D : ℝ) * a ≤ hi) (ha : 0 ≤ α)
    (hb : 0 ≤ β) {n' : ℕ} : ∀ (C : List (List ℤ)) (s : List ℤ), C.length = s.length → (∀ c ∈ s, 0 ≤ c) → (∀ c ∈ C, c.length = n') → le3 lo hi (sL D n') r C s = true →
    |hv α β (C.map (ev1 a))| ≤ r * hv α β (castL s)
  | [], [], _, _, _, _ => by simp [castL, hv]
  | c :: t, d :: u, l, n, q, h => by
    have l : t.length = u.length := by simpa using l
    rw [le3, Bool.and_eq_true] at h
    have ih := le3_hv hD hlt h1 h2 ha hb t u l (fun c hc => n c (List.mem_cons_of_mem _ hc)) (fun c hc => q c (List.mem_cons_of_mem _ hc)) h.2
    have d0 : (0 : ℝ) ≤ d := by exact_mod_cast n d List.mem_cons_self
    have k : |ev1 a c| ≤ r * d := by
      have := h.1
      rw [← q c List.mem_cons_self, absG_eq] at this
      have := absF_spec hD hlt h1 h2 this
      rw [Nat.mul_eq, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg d0] at this
      exact this
    simp only [castL] at ih
    simp only [castL, List.map_cons, hv, List.length_map, l]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (by positivity : 0 ≤ α ^ u.length)]
    have a := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ α ^ u.length)
    have b := mul_le_mul_of_nonneg_left ih hb
    linarith only [a, b]

private theorem cols_len (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) → ∀ c ∈ cols m M, c.length = M.length
  | [], _, c, hc => by obtain ⟨-, rfl⟩ := List.mem_replicate.1 hc
                       rfl
  | r :: M, h, c, hc => by
    rw [cols, List.mem_iff_getElem] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    rw [List.getElem_zipWith, List.length_cons, List.length_cons, cols_len m M (fun r hr => h r (List.mem_cons_of_mem _ hr)) _ (List.getElem_mem _)]

/-- `|f| ≤ r` for `b` in `[l₂, h₂]/D` and `a` in the cells of the edges `E/D`; rows of `m + 1` entries. -/
def bxOK (m : ℕ) (D : ℤ) (E : List ℤ) (r : ℕ) (M : List (List ℤ)) (l₂ h₂ : ℤ) : Bool :=
  force2 M fun M => M.all (fun r => decide (r.length = m + 1)) &&
    force2 (sL D (m + 1)) fun Y => force2 (sL D M.length) fun X => force2 (M.map fun r => bernG l₂ h₂ Y r fun h => h) fun R =>
      force2 (cols (m + 1) R) fun C => cuts D (fun l₁ h₁ => le3 l₁ h₁ X r C (Y.headD [])) 0 E

private theorem sh_bern {lo hi D : ℤ} {a b : ℝ} (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    ((hi : ℝ) - lo) * D * sh a (hi - D * b) (D * b - lo) (M.map fun r => (bern lo hi D r).1) = (((hi : ℝ) - lo) * D) ^ m * ev2 a b M
  | [], _ => by simp [sh, ev2]
  | r :: M, h => by
    have ih := sh_bern (lo := lo) (hi := hi) (D := D) (a := a) (b := b) m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have e := (bern_hv (x := b) (lo := lo) (hi := hi) (D := D) rfl rfl r).2
    rw [h r List.mem_cons_self] at e
    rw [List.map_cons, sh, ev2]
    linear_combination e + a * ih

/-- One box. -/
theorem bx1_spec {m : ℕ} {D : ℤ} {r : ℕ} {l₁ h₁ l₂ h₂ : ℤ} {M : List (List ℤ)} (hD : 0 < D) (w₁ : l₁ < h₁) (w₂ : l₂ < h₂) {a b : ℝ}
    (p1 : (l₁ : ℝ) ≤ D * a) (p2 : (D : ℝ) * a ≤ h₁) (b1 : (l₂ : ℝ) ≤ D * b) (b2 : (D : ℝ) * b ≤ h₂) (hM : ∀ r ∈ M, r.length = m + 1)
    (h : le3 l₁ h₁ (sL D M.length) r (cols (m + 1) (M.map fun r => bernG l₂ h₂ (sL D (m + 1)) r fun h => h)) ((sL D (m + 1)).headD []) = true) :
    |ev2 a b M| ≤ r := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [List.map_congr_left (g := fun r => (bern l₂ h₂ D r).1) fun r hr => by rw [← hM r hr, bernG_eq]] at h
  have hY : (sL D (m + 1)).headD [] = (bern l₂ h₂ D (List.replicate m 0)).2 := by
    have := sL_eq l₂ h₂ D 0 (List.replicate m 0)
    rw [List.length_cons, List.length_replicate] at this
    rw [this]; rfl
  rw [hY] at h
  have e := sh_bern (lo := l₂) (hi := h₂) (D := D) (a := a) (b := b) (m + 1) M hM
  have hR : ∀ r ∈ M.map fun r => (bern l₂ h₂ D r).1, r.length = m + 1 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    rw [(bern_length _ _ _ s).1, hM s hs]
  have c := cols_hv a (h₂ - D * b) (D * b - l₂) (m + 1) (M.map fun r => (bern l₂ h₂ D r).1) hR
  have s := (bern_hv (x := b) (lo := l₂) (hi := h₂) (D := D) rfl rfl (List.replicate m 0)).1
  have n := le3_hv hD w₁ p1 p2 (sub_nonneg.2 b2) (sub_nonneg.2 b1) _ _
    (by rw [cols_length _ _ hR, (bern_length _ _ _ _).2, List.length_replicate]) (bern_nn hD.le _) (n' := M.length)
    (fun c hc => by rw [cols_len _ _ hR c hc, List.length_map]) h
  rw [c, s, List.length_replicate] at n
  have w0 : (0 : ℝ) < (h₂ : ℝ) - l₂ := sub_pos.2 (by exact_mod_cast w₂)
  have w : 0 < ((h₂ : ℝ) - l₂) * D := by positivity
  have t := mul_le_mul_of_nonneg_left n w.le
  rw [← abs_of_pos w, ← abs_mul, abs_of_pos w, e, abs_mul, abs_of_pos (pow_pos w _), pow_succ] at t
  exact le_of_mul_le_mul_left (t.trans (le_of_eq (by ring))) (by positivity : 0 < (((h₂ : ℝ) - l₂) * D) ^ m * (((h₂ : ℝ) - l₂) * D))

theorem bxOK_spec {m : ℕ} {D : ℤ} {E : List ℤ} {r : ℕ} {l₂ h₂ : ℤ} {M : List (List ℤ)} (h : bxOK m D E r M l₂ h₂ = true)
    (hD : 0 < D) (w₂ : l₂ < h₂) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b1 : (l₂ : ℝ) ≤ D * b) (b2 : (D : ℝ) * b ≤ h₂) :
    |ev2 a b M| ≤ r := by
  simp only [bxOK, force2_eq, Bool.and_eq_true] at h
  have hM : ∀ r ∈ M, r.length = m + 1 := fun r hr => of_decide_eq_true (List.all_eq_true.1 h.1 r hr)
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨l₁, h₁, w₁, h, p1, p2⟩ := cuts_spec (y := D * a) E 0 h.2 (by push_cast; positivity)
    (by linarith only [mul_le_mul_of_nonneg_left a1 D0.le]) (.inr hD)
  exact bx1_spec hD w₁ w₂ p1 p2 b1 b2 hM h

end Mathri.Special.BesselJV
