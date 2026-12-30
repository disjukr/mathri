/-
More operations on the truncated polynomials of `Mathri.Special.BesselN.Tay`: a polynomial in two variables from a table of the powers of the second
(`Ta.ev2`), a quotient from a guess of it (`TIn.div`), and a constant with an error (`TIn.near`).
-/
module

public import Mathri.Special.BesselN.Tay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (force forceN)

variable {P : ℕ} {S T : Ta} {y v w : ℝ}

/-- `T/2^P`. -/
def Ta.shr (P N : ℕ) (T : Ta) : Ta := ⟨cutL P N T.p, cutE P N T.p + T.e / 2 ^ P + 1⟩

theorem TIn.shr (N : ℕ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P T y v) : TIn P (T.shr P N) y (v / 2 ^ P) := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have c := cut_ev P N h0 h1 T.p
  have q : (T.e : ℝ) ≤ 2 ^ P * ((T.e / 2 ^ P : ℕ) : ℝ) + 2 ^ P := by
    have := (Nat.lt_div_mul_add (a := T.e) (b := 2 ^ P) (by positivity)).le
    rw [mul_comm (_ / _)] at this; exact_mod_cast this
  rw [TIn] at h ⊢
  have d : |2 ^ P * (v / 2 ^ P) - ev1 y T.p / 2 ^ P| ≤ ((T.e / 2 ^ P : ℕ) : ℝ) + 1 := by
    rw [show 2 ^ P * (v / 2 ^ P) - ev1 y T.p / 2 ^ P = (2 ^ P * v - ev1 y T.p) / 2 ^ P by field_simp, abs_div, abs_of_pos k0, div_le_iff₀ k0]
    linarith only [h, q]
  have t := abs_add_le (2 ^ P * (v / 2 ^ P) - ev1 y T.p / 2 ^ P) (ev1 y T.p / 2 ^ P - ev1 y (cutL P N T.p))
  rw [sub_add_sub_cancel] at t
  rw [Ta.shr]; push_cast; linarith only [t, d, c]

/-- `W, W·V, W·V², …`, `n` of them. -/
def Ta.pows (P N : ℕ) (V : Ta) : ℕ → Ta → List Ta
  | 0, _ => []
  | n + 1, W => W :: (Ta.mul P N W V).frc fun X => Ta.pows P N V n X

/-- `V` holds `w`, `w·v`, `w·v²`, …. -/
def PwIn (P : ℕ) (y v : ℝ) : ℝ → List Ta → Prop
  | _, [] => True
  | w, V :: L => TIn P V y w ∧ PwIn P y v (w * v) L

theorem pows_in (N : ℕ) (h0 : 0 ≤ y) (h1 : y ≤ 1) {V : Ta} (h : TIn P V y v) : ∀ (n : ℕ) (W : Ta) (w : ℝ), TIn P W y w → PwIn P y v w (Ta.pows P N V n W)
  | 0, _, _, _ => trivial
  | n + 1, W, w, hw => by
    rw [Ta.pows, Ta.frc_eq]; exact ⟨hw, pows_in N h0 h1 h n _ _ (hw.mul N h0 h1 h)⟩

theorem pows_len (P N : ℕ) (V : Ta) : ∀ (n : ℕ) (W : Ta), (Ta.pows P N V n W).length = n
  | 0, _ => rfl
  | n + 1, W => by rw [Ta.pows, Ta.frc_eq, List.length_cons, pows_len P N V n]

/-- `Σ cⱼ·Vⱼ`. -/
def Ta.lin : List Ta → List ℤ → Ta
  | V :: L, c :: r => (Ta.lin L r).frc fun X => (V.smul c).add X
  | _, _ => ⟨[], 0⟩

theorem lin_in : ∀ (L : List Ta) (r : List ℤ) (w : ℝ), PwIn P y v w L → r.length ≤ L.length → TIn P (Ta.lin L r) y (w * ev1 v r)
  | [], [], w, _, _ => by simp [TIn, Ta.lin, ev1]
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], w, _, _ => by simp [TIn, Ta.lin, ev1]
  | V :: L, c :: r, w, h, l => by
    have ih := lin_in L r (w * v) h.2 (by simpa using l)
    have := (h.1.smul c).add ih
    rw [Ta.lin, Ta.frc_eq, ev1, show w * (c + v * ev1 v r) = c * w + w * v * ev1 v r by ring]; exact this

/-- `M/2^P` at `U` and the powers `L`. -/
def Ta.ev2 (P N : ℕ) (U : Ta) (L : List Ta) : List (List ℤ) → Ta
  | [] => ⟨[], 0⟩
  | r :: M => (Ta.ev2 P N U L M).frc fun X => ((Ta.lin L r).shr P N).add (Ta.mul P N U X)

theorem ev2_in (N : ℕ) (h0 : 0 ≤ y) (h1 : y ≤ 1) {U : Ta} {u : ℝ} (hu : TIn P U y u) {L : List Ta} (hL : PwIn P y v 1 L) :
    ∀ M : List (List ℤ), M.all (fun r => Nat.ble r.length L.length) = true → TIn P (Ta.ev2 P N U L M) y (Mathri.Special.BesselN.ev2 u v M / 2 ^ P)
  | [], _ => by simp [TIn, Ta.ev2, Mathri.Special.BesselN.ev2, ev1]
  | r :: M, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := ev2_in N h0 h1 hu hL M h.2
    have a := (lin_in L r 1 hL (Nat.le_of_ble_eq_true h.1)).shr N h0 h1
    rw [one_mul] at a
    have := a.add (hu.mul N h0 h1 ih)
    rw [Ta.ev2, Ta.frc_eq, Mathri.Special.BesselN.ev2, add_div, mul_div_assoc]; exact this

/-- The check of `S/T ≈ G`: `d` bounds `S - TG`, `m` is under `T`. -/
def Ta.divOK (P N : ℕ) (S T : Ta) (G : List ℤ) (e d m : ℕ) : Bool :=
  (S.sub (Ta.mul P N T ⟨G, 0⟩)).leOK d && T.geOK m && decide (0 < m) && decide (d * 2 ^ P ≤ e * m)

theorem TIn.div {N e d m : ℕ} {G : List ℤ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P S y v) (k : TIn P T y w) (H : Ta.divOK P N S T G e d m = true) :
    TIn P ⟨G, e⟩ y (v / w) := by
  simp only [Ta.divOK, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hd, hm⟩, m0⟩, he⟩ := H
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have g : TIn P ⟨G, 0⟩ y (ev1 y G / 2 ^ P) := by rw [TIn, mul_div_cancel₀ _ k0.ne', sub_self]; simp
  have a := (h.sub (k.mul N h0 h1 g)).le h0 h1 hd
  have b := k.ge h0 h1 hm
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have w0 : 0 < w := (by positivity : (0 : ℝ) < (m : ℤ) / 2 ^ P).trans_le b
  have he : (d : ℝ) * 2 ^ P ≤ e * m := by exact_mod_cast he
  rw [Int.cast_natCast, div_le_iff₀ k0] at b
  rw [le_div_iff₀ k0] at a
  rw [TIn, show 2 ^ P * (v / w) - ev1 y G = 2 ^ P * (v - w * (ev1 y G / 2 ^ P)) / w by field_simp, abs_div, abs_of_pos w0, abs_mul, abs_of_pos k0,
    div_le_iff₀ w0]
  refine le_of_mul_le_mul_right ?_ k0
  have := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg e)
  have := mul_le_mul_of_nonneg_right a k0.le
  linarith only [‹(e : ℝ) * _ ≤ _›, this, he]

/-- `v` near `K/2^P`. -/
theorem TIn.near {K : ℤ} {e : ℕ} (y : ℝ) (h : |v - K / 2 ^ P| ≤ e / 2 ^ P) : TIn P ⟨[K], e⟩ y v := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  rw [le_div_iff₀ k0] at h
  rw [TIn]; simp only [ev1]
  rw [mul_zero, add_zero, show 2 ^ P * v - K = (v - K / 2 ^ P) * 2 ^ P by field_simp, abs_mul, abs_of_pos k0]; exact h

end Mathri.Special.BesselN
