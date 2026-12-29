/-
The bound of a polynomial with integer coefficients on an interval `[(b - a)/2^s, (b + a)/2^s]`
(`supIv`): the substitution `h = (b + a·x)/2^s` by Horner's scheme (`comp`), then the check on `[-1, 1]` of
`Mathri.Real.PolyBound` (`supLe`).
-/
module

public import Mathri.Real.PolyBound

@[expose] public section

namespace Mathri.Poly

/-- `p((b + a·x)/2^s)·2^(s·(d - 1))` for `d` coefficients. -/
def comp (s : ℕ) (b a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => force (comp s b a p) fun q => add [Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul s p.length)))] (mulLin b a q)

theorem ev_comp (s : ℕ) (b a : ℤ) (x : ℝ) : ∀ p : List ℤ,
    2 ^ s * ev (comp s b a p) x = 2 ^ (s * p.length) * ev p ((b + a * x) / 2 ^ s)
  | [] => by simp [comp, ev]
  | c :: p => by
    have ih := ev_comp s b a x p
    have e : ((Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul s p.length))) : ℤ) : ℝ) = c * 2 ^ (s * p.length) := by
      have : Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul s p.length))) = c * ((2 ^ (s * p.length) : ℕ) : ℤ) := rfl
      rw [this]; push_cast; ring
    rw [comp, force_eq, ev_add, ev_mulLin]
    simp only [ev, mul_zero, add_zero, List.length_cons]
    rw [e, mul_add, show (2 : ℝ) ^ s * ((b + a * x) * ev (comp s b a p) x) = (b + a * x) * (2 ^ s * ev (comp s b a p) x) by
      ring, ih, mul_add s, pow_add, mul_one]
    field_simp

/-- Whether `|p| ≤ E` for `h` between `(b - a)/2^s` and `(b + a)/2^s`. -/
def supIv (s : ℕ) (b a : ℤ) (p : List ℤ) (E : ℕ) : Bool :=
  decide (0 < a) && force (comp s b a p) fun q => supLe q (Nat.mul E (Nat.pow 2 (Nat.mul s (Nat.pred p.length))))

theorem supIv_spec {s : ℕ} {b a : ℤ} {p : List ℤ} {E : ℕ} (h : supIv s b a p E = true) {t : ℝ}
    (h1 : (b - a : ℝ) / 2 ^ s ≤ t) (h2 : t ≤ (b + a : ℝ) / 2 ^ s) : |ev p t| ≤ E := by
  simp only [supIv, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha, h⟩ := h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_le_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2
  cases p with
  | nil => simp [ev]
  | cons c p =>
    have hx : |(t * 2 ^ s - b) / a| ≤ 1 := by
      rw [abs_div, abs_of_pos ha', div_le_one ha', abs_le]
      constructor <;> linarith only [h1, h2]
    have k := supLe_spec h hx
    have e := ev_comp s b a ((t * 2 ^ s - b) / a) (c :: p)
    rw [show (b + a * ((t * 2 ^ s - b) / a)) / 2 ^ s = t by field_simp; ring, List.length_cons, mul_add, pow_add,
      mul_one, mul_comm ((2 : ℝ) ^ (s * p.length)), mul_assoc] at e
    have e' := mul_left_cancel₀ hs.ne' e
    rw [e', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (s * p.length))] at k
    have e3 : ((Nat.mul E (Nat.pow 2 (Nat.mul s (Nat.pred (c :: p).length))) : ℕ) : ℝ) = 2 ^ (s * p.length) * E := by
      have : Nat.mul E (Nat.pow 2 (Nat.mul s (Nat.pred (c :: p).length))) = E * 2 ^ (s * p.length) := rfl
      rw [this]; push_cast; ring
    rw [e3] at k
    exact le_of_mul_le_mul_left k (by positivity)

end Mathri.Poly
