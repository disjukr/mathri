/-
The errors of the form near `x = n` carried down in `t` from the edge, through a list of intervals (`Pc`): `chain` gives `(μ·tE)² + tV² ≤ s/2^124` on
each, `s` and `μ` those of the interval that holds `t` (`Cov`).
-/
module

public import Mathri.Special.BesselN.F64.TransErr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransChain

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr

/-- An interval `[l, h]`: the bound `i/2^124` at `h` becomes `s/2^124` on all of it. `[8s₀, 8(s₀ + s₁)]/2^100` holds it, with `|Q| ≤ m/2^100` and
`|Q'| ≤ m₁/2^100` there; `M` is over `1.1|Q| + .6|Q'|`, `κ`, `η`, `G` are the numbers of `Mathri.Special.BesselN.tStep`. -/
structure Pc where
  l : ℚ
  h : ℚ
  μ : ℚ
  κ : ℚ
  η : ℚ
  G : ℚ
  i : ℚ
  s : ℚ
  M : ℚ
  s₀ : ℤ
  s₁ : ℤ
  m : ℕ
  m₁ : ℕ

/-- The numbers fit. -/
def Pc.ok (p : Pc) : Bool :=
  decide (0 < p.η) && decide (0 ≤ p.κ) && decide (0 < p.μ) && decide (p.μ ≤ 4) && decide (p.l ≤ p.h) && decide (-(129 / 25) ≤ p.l) && decide (p.h ≤ 8) &&
    decide (p.μ ^ 2 - p.l + 1 / 800 ≤ p.κ * p.μ) && decide (p.h - p.μ ^ 2 + 1 / 800 ≤ p.κ * p.μ) && decide ((p.κ + p.η) * (p.h - p.l) < 8) &&
    decide (8 ^ 8 ≤ p.G * (8 - (p.κ + p.η) * (p.h - p.l)) ^ 8) && decide ((p.i + p.M ^ 2 / (p.η * (p.κ + p.η))) * p.G ≤ p.s) &&
    decide (0 < p.s₁) && decide (8 * p.s₀ / 2 ^ 100 ≤ p.l) && decide (p.h ≤ 8 * (p.s₀ + p.s₁) / 2 ^ 100) &&
    decide (11 / 10 * (p.m / 2 ^ 100) + 3 / 5 * (p.m₁ / 2 ^ 100) + 1 / 2 ^ 15 ≤ p.M)

/-- The bounds of the Airy function. -/
def Pc.air (a : List ℤ) (p : Pc) : Bool := aB 100 7 a p.s₀ p.s₁ p.m p.m₁

/-- The bound at the end of `p` as the start of `q`. -/
def carry (p q : Pc) : Bool := decide (q.μ ≤ p.μ) && decide (p.s ≤ q.i) || decide (p.μ ≤ q.μ) && decide (p.s * q.μ ^ 2 ≤ q.i * p.μ ^ 2)

/-- `q` goes on where `p` ends. -/
def Pc.next (p q : Pc) : Bool := decide (q.h = p.l) && carry p q

def links : List Pc → Bool
  | p :: q :: L => p.next q && links (q :: L)
  | _ => true

/-- One of the intervals holds `t`, with its bound. -/
def Cov (E V : ℝ → ℝ) (t : ℝ) : List Pc → Prop
  | [] => False
  | p :: L => ((p.l : ℝ) ≤ t ∧ t ≤ p.h ∧ TSt E V p.μ (p.s / 2 ^ 124) t) ∨ Cov E V t L

private theorem rho {μ r₀ r X M : ℝ} (m0 : 0 < μ) (m4 : μ ≤ 4) (h0 : |r₀| ≤ 1 / 2 ^ 80) (h1 : |r| ≤ X / 2 ^ 62 + 1 / 2 ^ 80) (hX : 0 ≤ X) (hM : X + 1 / 2 ^ 15 ≤ M) :
    (μ * r₀) ^ 2 + r ^ 2 ≤ (M / 2 ^ 62) ^ 2 := by
  have a : |μ * r₀| ≤ 1 / 2 ^ 78 := by
    rw [abs_mul, abs_of_pos m0]; exact (mul_le_mul m4 h0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  have c := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have d : X / 2 ^ 62 + 1 / 2 ^ 80 + 1 / 2 ^ 78 ≤ M / 2 ^ 62 := by norm_num at hM ⊢; linarith only [hM]
  have e := pow_le_pow_left₀ (by positivity) d 2
  rw [sq_abs] at b c
  refine (add_le_add b c).trans (le_trans ?_ e)
  have : 0 ≤ (X / 2 ^ 62 + 1 / 2 ^ 80) * (1 / 2 ^ 78) := by positivity
  linear_combination 2 * this

theorem piece {f₀ f₁ : ℝ → ℝ} (hf : Sol f₀ f₁) {a : List ℤ} (ha : Mathri.Poly.l1 (aR a) ≤ 2 ^ 20) {n : ℕ} (hn : 16 ≤ n) {p : Pc} (H : p.ok = true)
    (A : p.air a = true) (hh : (p.h : ℝ) ≤ 133 / 200 * θn n) {b : ℝ} (b0 : p.l ≤ b) (b1 : b ≤ p.h)
    (S : TSt (tE f₀ f₁ a n) (tV f₀ f₁ a n) p.μ (p.i / 2 ^ 124) b) : ∀ t : ℝ, p.l ≤ t → t ≤ p.h → TSt (tE f₀ f₁ a n) (tV f₀ f₁ a n) p.μ (p.s / 2 ^ 124) t := by
  simp only [Pc.ok, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩ := H
  have c1 := (Rat.cast_lt (K := ℝ)).2 c1
  have c2 := (Rat.cast_le (K := ℝ)).2 c2
  have c3 := (Rat.cast_lt (K := ℝ)).2 c3
  have c4 := (Rat.cast_le (K := ℝ)).2 c4
  have c6 := (Rat.cast_le (K := ℝ)).2 c6
  have c7 := (Rat.cast_le (K := ℝ)).2 c7
  have c8 := (Rat.cast_le (K := ℝ)).2 c8
  have c9 := (Rat.cast_le (K := ℝ)).2 c9
  have c10 := (Rat.cast_lt (K := ℝ)).2 c10
  have c11 := (Rat.cast_le (K := ℝ)).2 c11
  have c12 := (Rat.cast_le (K := ℝ)).2 c12
  have c14 := (Rat.cast_le (K := ℝ)).2 c14
  have c15 := (Rat.cast_le (K := ℝ)).2 c15
  have c16 := (Rat.cast_le (K := ℝ)).2 c16
  push_cast at c1 c2 c3 c4 c6 c7 c8 c9 c10 c11 c12 c14 c15 c16
  have X : ∀ t : ℝ, ∃ v r₀ r : ℝ, p.l ≤ t → t ≤ p.h → HasDerivAt (tE f₀ f₁ a n) (tV f₀ f₁ a n t + r₀) t ∧
      HasDerivAt (tV f₀ f₁ a n) (-(v * tE f₀ f₁ a n t) + r) t ∧ |v - t| ≤ 1 / 800 ∧ (p.μ * r₀) ^ 2 + r ^ 2 ≤ ((p.M : ℝ) / 2 ^ 62) ^ 2 := fun t => by
    by_cases ht : p.l ≤ t ∧ t ≤ p.h
    · obtain ⟨q0, q1⟩ := aB_ok A c13 (c14.trans ht.1) (ht.2.trans c15)
      obtain ⟨v, r₀, r, h1, h2, h3, h4, h5⟩ := ode hf ha hn (c6.trans ht.1) (ht.2.trans hh)
        (abs_le.2 ⟨by linarith only [c6, ht.1], ht.2.trans c7⟩) q0 q1
      exact ⟨v, r₀, r, fun _ _ => ⟨h1, h2, h3, rho c3 c4 h4 h5 (by positivity) c16⟩⟩
    · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose v r₀ r Y using X
  refine tStep c1 c2 c3 b0 b1 Y c8 c9 c10 c11 ?_ S
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right c12 (by positivity : (0 : ℝ) ≤ 2 ^ 124))
  rw [div_pow, ← pow_mul]; ring

theorem ok_le {p : Pc} (H : p.ok = true) : (p.l : ℝ) ≤ p.h := by
  simp only [Pc.ok, Bool.and_eq_true, decide_eq_true_eq] at H
  exact_mod_cast H.1.1.1.1.1.1.1.1.1.1.1.2

theorem ok_μ {p : Pc} (H : p.ok = true) : (0 : ℝ) < p.μ := by
  simp only [Pc.ok, Bool.and_eq_true, decide_eq_true_eq] at H
  exact_mod_cast H.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem carry_ok {p q : Pc} {E V : ℝ → ℝ} {t : ℝ} (k : carry p q = true) (m1 : (0 : ℝ) < p.μ) (m2 : (0 : ℝ) < q.μ) (S : TSt E V p.μ (p.s / 2 ^ 124) t) :
    TSt E V q.μ (q.i / 2 ^ 124) t := by
  simp only [carry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k
  refine S.up m1 m2.le ?_
  have w : (0 : ℝ) < 2 ^ 124 := by positivity
  rcases k with k | k
  · exact .inl ⟨by exact_mod_cast k.1, div_le_div_of_nonneg_right (by exact_mod_cast k.2) w.le⟩
  · refine .inr ⟨by exact_mod_cast k.1, ?_⟩
    have : (p.s : ℝ) * q.μ ^ 2 ≤ q.i * p.μ ^ 2 := by exact_mod_cast k.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this w.le

theorem chain {f₀ f₁ : ℝ → ℝ} (hf : Sol f₀ f₁) {a : List ℤ} (ha : Mathri.Poly.l1 (aR a) ≤ 2 ^ 20) {n : ℕ} (hn : 16 ≤ n) :
    ∀ (L : List Pc) (p : Pc), (p :: L).all Pc.ok = true → (p :: L).all (Pc.air a) = true → links (p :: L) = true → (p.h : ℝ) ≤ 133 / 200 * θn n →
      TSt (tE f₀ f₁ a n) (tV f₀ f₁ a n) p.μ (p.i / 2 ^ 124) p.h → ∀ t : ℝ, (((p :: L).getLast (List.cons_ne_nil _ _)).l : ℝ) ≤ t → t ≤ p.h →
      Cov (tE f₀ f₁ a n) (tV f₀ f₁ a n) t (p :: L)
  | [], p, H, A, _, hh, S, t, t0, t1 => by
    rw [List.all_cons, Bool.and_eq_true] at H A
    exact .inl ⟨t0, t1, piece hf ha hn H.1 A.1 hh (ok_le H.1) le_rfl S t t0 t1⟩
  | q :: L, p, H, A, K, hh, S, t, t0, t1 => by
    rw [List.all_cons, Bool.and_eq_true] at H A
    rw [links, Bool.and_eq_true] at K
    have P := piece hf ha hn H.1 A.1 hh (ok_le H.1) le_rfl S
    rcases le_total (p.l : ℝ) t with c | c
    · exact .inl ⟨c, t1, P t c t1⟩
    · have k := K.1
      rw [Pc.next, Bool.and_eq_true, decide_eq_true_eq] at k
      have ok2 := H.2
      rw [List.all_cons, Bool.and_eq_true] at ok2
      have e : (q.h : ℝ) = p.l := by exact_mod_cast k.1
      have lh := ok_le H.1
      refine .inr (chain hf ha hn L q H.2 A.2 K.2 (by rw [e]; exact lh.trans hh) ?_ t ?_ (by rw [e]; exact c))
      · rw [e]; exact carry_ok k.2 (ok_μ H.1) (ok_μ ok2.1) (P p.l le_rfl lh)
      · rw [List.getLast_cons (List.cons_ne_nil _ _)] at t0; exact t0

/-- The links of a list that goes up. -/
def linksUp : List Pc → Bool
  | p :: q :: L => decide (q.l = p.h) && carry p q && linksUp (q :: L)
  | _ => true

theorem chainUp {f₀ f₁ : ℝ → ℝ} (hf : Sol f₀ f₁) {a : List ℤ} (ha : Mathri.Poly.l1 (aR a) ≤ 2 ^ 20) {n : ℕ} (hn : 16 ≤ n) :
    ∀ (L : List Pc) (p : Pc), (p :: L).all Pc.ok = true → (p :: L).all (Pc.air a) = true → linksUp (p :: L) = true →
      (∀ q ∈ p :: L, (q.h : ℝ) ≤ 133 / 200 * θn n) → TSt (tE f₀ f₁ a n) (tV f₀ f₁ a n) p.μ (p.i / 2 ^ 124) p.l →
      ∀ t : ℝ, p.l ≤ t → t ≤ ((p :: L).getLast (List.cons_ne_nil _ _)).h → Cov (tE f₀ f₁ a n) (tV f₀ f₁ a n) t (p :: L)
  | [], p, H, A, _, hh, S, t, t0, t1 => by
    rw [List.all_cons, Bool.and_eq_true] at H A
    exact .inl ⟨t0, t1, piece hf ha hn H.1 A.1 (hh p List.mem_cons_self) le_rfl (ok_le H.1) S t t0 t1⟩
  | q :: L, p, H, A, K, hh, S, t, t0, t1 => by
    rw [List.all_cons, Bool.and_eq_true] at H A
    rw [linksUp, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at K
    have P := piece hf ha hn H.1 A.1 (hh p List.mem_cons_self) le_rfl (ok_le H.1) S
    rcases le_total t (p.h : ℝ) with c | c
    · exact .inl ⟨t0, c, P t t0 c⟩
    · have ok2 := H.2
      rw [List.all_cons, Bool.and_eq_true] at ok2
      have e : (q.l : ℝ) = p.h := by exact_mod_cast K.1.1
      refine .inr (chainUp hf ha hn L q H.2 A.2 K.2 (fun x hx => hh x (List.mem_cons_of_mem _ hx)) ?_ t (by rw [e]; exact c) ?_)
      · rw [e]; exact carry_ok K.1.2 (ok_μ H.1) (ok_μ ok2.1) (P p.h (ok_le H.1) le_rfl)
      · rw [List.getLast_cons (List.cons_ne_nil _ _)] at t1; exact t1

/-- The start of the list from the bounds at `r⁴`. -/
theorem start {E V : ℝ → ℝ} {p : Pc} {r : ℚ} (r0 : 0 < r) (h : p.h = r ^ 4) (k : p.μ ^ 2 / r ^ 2 + r ^ 2 ≤ p.i)
    (S : |(r : ℝ) * E ((r : ℝ) ^ 4)| ≤ 1 / 2 ^ 62 ∧ |V ((r : ℝ) ^ 4) / r| ≤ 1 / 2 ^ 62) : TSt E V p.μ (p.i / 2 ^ 124) p.h := by
  have r1 : (0 : ℝ) < r := by exact_mod_cast r0
  have h' : (p.h : ℝ) = (r : ℝ) ^ 4 := by exact_mod_cast h
  have k' : (p.μ : ℝ) ^ 2 / r ^ 2 + r ^ 2 ≤ p.i := by exact_mod_cast k
  rw [h', TSt]
  have a := pow_le_pow_left₀ (abs_nonneg _) S.1 2
  have b := pow_le_pow_left₀ (abs_nonneg _) S.2 2
  rw [sq_abs] at a b
  have c := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (p.μ : ℝ) ^ 2 / r ^ 2)
  have d := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (r : ℝ) ^ 2)
  have e := div_le_div_of_nonneg_right k' (by positivity : (0 : ℝ) ≤ 2 ^ 124)
  refine le_trans (le_of_eq ?_) ((add_le_add c d).trans (le_trans (le_of_eq ?_) e))
  · field_simp
  · ring

/-- `Cov` as an interval of the list. -/
theorem cov_mem {E V : ℝ → ℝ} {t : ℝ} : ∀ {L : List Pc}, Cov E V t L →
    ∃ p ∈ L, (p.l : ℝ) ≤ t ∧ t ≤ p.h ∧ (p.μ * E t) ^ 2 + V t ^ 2 ≤ p.s / 2 ^ 124
  | [], h => h.elim
  | p :: L, h => by
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q, m, h⟩ := cov_mem h
      exact ⟨q, List.mem_cons_of_mem _ m, h⟩

/-- `|E| ≤ e/2^62` from a bound of every interval. -/
theorem cov_abs {E V : ℝ → ℝ} {t : ℝ} {L : List Pc} {e : ℚ} (he : 0 ≤ e) (H : L.all Pc.ok = true) (K : (L.all fun p => decide (p.s ≤ (e * p.μ) ^ 2)) = true)
    (h : Cov E V t L) : |E t| ≤ e / 2 ^ 62 := by
  obtain ⟨p, m, -, -, b⟩ := cov_mem h
  have μ0 := ok_μ (List.all_eq_true.1 H p m)
  have k : (p.s : ℝ) ≤ (e * p.μ) ^ 2 := by exact_mod_cast of_decide_eq_true (List.all_eq_true.1 K p m)
  have e0 : (0 : ℝ) ≤ e := by exact_mod_cast he
  have a : (p.μ * E t) ^ 2 ≤ (p.μ * (e / 2 ^ 62)) ^ 2 := by
    have := div_le_div_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 124)
    refine (le_add_of_nonneg_right (sq_nonneg _)).trans (b.trans (this.trans (le_of_eq ?_)))
    rw [mul_pow, mul_pow, div_pow, ← pow_mul]; ring
  have c := abs_le_of_sq_le_sq a (by positivity)
  rw [abs_mul, abs_of_pos μ0] at c
  exact le_of_mul_le_mul_left c μ0

end Mathri.Special.BesselN.F64.TransChain
