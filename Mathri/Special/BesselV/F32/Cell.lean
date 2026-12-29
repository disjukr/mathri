/-
The kernel check of a cell of a table (`cellOK`): the polynomial `N` of the table in the place in the cell is within `e₁/e₂·Q` of a
polynomial `P` of the approximations of `Mathri.Special.BesselV`, on a rectangle of the coordinates of `P` and `Q` (`cellOK_spec`). All
are written in coordinates `w, z` of `[0, 1]²` (`cmp2`), and the boxes are on odd grids there.
-/
module

public import Mathri.Special.BesselV.Dv
public import Mathri.Special.BesselN.F32.TrnCell
import Mathri.Special.BesselV.Cover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.RiemannZeta

/-- `D^n·p(q/D)/D`, `n` the length of `p`. -/
def cmpD (q : List ℤ) (D : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => ax (c * D ^ p.length) [1] (mul1 q (cmpD q D p))

theorem cmpD_ev (q : List ℤ) {D : ℤ} (hD : (D : ℝ) ≠ 0) (x : ℝ) : ∀ p : List ℤ,
    D * ev1 x (cmpD q D p) = (D : ℝ) ^ p.length * ev1 (ev1 x q / D) p
  | [] => by simp [cmpD, ev1]
  | c :: p => by
    have ih := cmpD_ev q hD x p
    rw [cmpD, ax_ev, mul1_ev, mul_add, mul_left_comm (D : ℝ) (ev1 x q), ih, List.length_cons, pow_succ]
    simp only [ev1]
    push_cast
    field_simp
    ring

/-- The same in both variables: `a = qa(w, z)/A`, `b = qb(z)/B`; rows of `m`. -/
def cmp2 (qa : List (List ℤ)) (A : ℤ) (qb : List ℤ) (B : ℤ) (m : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => add2 [(cmpD qb B (pad m r)).map (A ^ M.length * ·)] (mul2 qa (cmp2 qa A qb B m M))

private theorem smul_ev1 (c : ℤ) (b : ℝ) : ∀ r : List ℤ, ev1 b (r.map (c * ·)) = c * ev1 b r
  | [] => by simp [ev1]
  | d :: r => by rw [List.map_cons, ev1, smul_ev1 c b r, ev1]; push_cast; ring

theorem cmp2_ev (qa : List (List ℤ)) {A B : ℤ} (hA : (A : ℝ) ≠ 0) (hB : (B : ℝ) ≠ 0) (qb : List ℤ) (m : ℕ) (w z : ℝ) :
    ∀ M : List (List ℤ), (M.all fun r => decide (r.length ≤ m)) = true →
    (A : ℝ) * B * ev2 w z (cmp2 qa A qb B m M) = (A : ℝ) ^ M.length * (B : ℝ) ^ m * ev2 (ev2 w z qa / A) (ev1 z qb / B) M
  | [], _ => by simp [cmp2, ev2]
  | r :: M, h => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := cmp2_ev qa hA hB qb m w z M h.2
    have e := cmpD_ev qb hB z (pad m r)
    rw [pad_ev, show (pad m r).length = m by simp only [pad, List.length_append, List.length_replicate]; omega] at e
    rw [cmp2, add2_ev, mul2_ev, List.length_cons, pow_succ]
    simp only [ev2]
    rw [smul_ev1, mul_zero, add_zero, mul_add, mul_left_comm ((A : ℝ) * B) (ev2 w z qa), ih]
    push_cast
    rw [show (A : ℝ) * B * (A ^ M.length * ev1 z (cmpD qb B (pad m r))) = A * A ^ M.length * (B * ev1 z (cmpD qb B (pad m r))) by ring, e]
    field_simp

/-- A cell: `a = (a₀ + a₁w)/A`, `b = (b₀ + b₁z)/B` in `P`, `(t₀ + t₁w)/T` and `qu(z)/U` in the table; `m`, `m'` the lengths of the rows. -/
structure Cel where
  a₀ : ℤ
  a₁ : ℤ
  A : ℤ
  b₀ : ℤ
  b₁ : ℤ
  B : ℤ
  t₀ : ℤ
  t₁ : ℤ
  T : ℤ
  qu : List ℤ
  U : ℤ

/-- `(e₁·Q - σe₂·P)/S + σe₂·N/2^120`, `σ = ±1`, in `w` and `z`, up to a factor. -/
def celM (c : Cel) (m m' : ℕ) (e₁ e₂ S σ : ℤ) (N P Q : List (List ℤ)) : List (List ℤ) :=
  force2 (ad2 (-(σ * e₂)) (Q.map fun r => r.map (e₁ * ·)) P) fun P =>
  ad2 (2 ^ 120 * c.A * c.B * c.T ^ N.length * c.U ^ m')
    ((cmp2 [[c.t₀], [c.t₁]] c.T c.qu c.U m' N).map fun r => r.map (σ * e₂ * (S * c.T * c.U * c.A ^ P.length * c.B ^ m) * ·))
    (cmp2 [[c.a₀], [c.a₁]] c.A [c.b₀, c.b₁] c.B m P)

/-- With `n` rows of `k`. -/
def shpM (n k : ℕ) (M : List (List ℤ)) : List (List ℤ) := (ad2 1 M (List.replicate n [])).map (cut k)

def cellOK (c : Cel) (n k m m' : ℕ) (e₁ e₂ S : ℤ) (L : List (ℤ × ℤ × List (ℤ × ℤ))) (N P Q : List (List ℤ)) : Bool :=
  decide (0 < c.A ∧ 0 < c.B ∧ 0 < c.T ∧ 0 < c.U ∧ 0 < S ∧ 0 < e₂) && (N.all fun r => decide (r.length ≤ m')) &&
    (P.all fun r => decide (r.length ≤ m)) && (Q.all fun r => decide (r.length ≤ m)) && fullOK 1 1 L &&
      colsOK n k L (shpM n k (celM c m m' e₁ e₂ S 1 N P Q)) && colsOK n k L (shpM n k (celM c m m' e₁ e₂ S (-1) N P Q))

private theorem shpM_ev (n k : ℕ) (a b : ℝ) (M : List (List ℤ)) : ev2 a b (shpM n k M) = ev2 a b M := by
  have := nrm_ev n 0 a b M
  rw [nrm, pad2_ev] at this
  rw [shpM, cut2_ev, this]

/-- The box of a point of the square. -/
private theorem box1 {C : List (ℤ × ℤ × List (ℤ × ℤ))} {n k : ℕ} {M : List (List ℤ)} (hC : fullOK 1 1 C = true) (h : colsOK n k C M = true)
    {w z : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) : 0 ≤ ev2 w z M := by
  simp only [fullOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨k1, k2, k3⟩, k4⟩, k5⟩ := hC
  obtain ⟨⟨l, A, L⟩, hc, ⟨r, B⟩, hq, ⟨u0, u1⟩, v0, v1⟩ := cover_spec (lb := fun _ _ => 0) k1 k2 k4 (by rw [Rat.cast_zero]; exact w0)
    (w1.trans (by exact_mod_cast k3)) (b := z) fun c hc _ _ _ => by
      have k := List.all_eq_true.1 k5 c hc
      simp only [decide_eq_true_eq] at k
      exact ⟨by rw [Rat.cast_zero]; exact z0, z1.trans (by exact_mod_cast k)⟩
  exact colsOK_spec h hc hq u0 u1 v0 v1

private theorem fac {e₂ S σ A B T U X Y P N K : ℝ} {a b t u : ℕ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T) (hU : 0 < U)
    (hK : 0 < K) (hS : 0 < S) (hX : T * U * X = T ^ t * U ^ u * N) (hY : A * B * Y = A ^ a * B ^ b * P)
    (h : 0 ≤ σ * e₂ * (S * T * U * A ^ a * B ^ b) * X + K * A * B * T ^ t * U ^ u * Y) : 0 ≤ P / S + σ * e₂ * (N / K) := by
  have e : σ * e₂ * (S * T * U * A ^ a * B ^ b) * X + K * A * B * T ^ t * U ^ u * Y =
      (P / S + σ * e₂ * (N / K)) * (A ^ a * B ^ b * (T ^ t * U ^ u) * (S * K)) := by
    have e1 : (P / S + σ * e₂ * (N / K)) * (S * K) = K * P + σ * e₂ * S * N := by field_simp
    linear_combination σ * e₂ * S * A ^ a * B ^ b * hX + K * T ^ t * U ^ u * hY - A ^ a * B ^ b * (T ^ t * U ^ u) * e1
  rw [e] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

private theorem len_ad1 (c : ℤ) {m : ℕ} : ∀ p q : List ℤ, p.length ≤ m → q.length ≤ m → (ad1 c p q).length ≤ m := by
  induction m with
  | zero => intro p q hp hq; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hp), List.length_eq_zero_iff.1 (Nat.le_zero.1 hq)]; simp [ad1]
  | succ m ih =>
    intro p q hp hq
    cases p with
    | nil => simpa [ad1] using hq
    | cons x p => cases q with
      | nil => simpa [ad1] using hp
      | cons y q =>
        rw [ad1, List.length_cons]
        exact Nat.succ_le_succ (ih p q (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

private theorem len_ad2 (c : ℤ) {m : ℕ} : ∀ P Q : List (List ℤ), (∀ r ∈ P, r.length ≤ m) → (∀ r ∈ Q, r.length ≤ m) → ∀ r ∈ ad2 c P Q, r.length ≤ m
  | [], Q, _, hQ => fun r hr => by
    rw [ad2] at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact len_ad1 c [] s (Nat.zero_le _) (hQ s hs)
  | p :: P, [], hP, _ => fun r hr => hP r (by simpa [ad2] using hr)
  | p :: P, q :: Q, hP, hQ => fun r hr => by
    rw [ad2] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact len_ad1 c p q (hP p List.mem_cons_self) (hQ q List.mem_cons_self)
    · exact len_ad2 c P Q (fun r h => hP r (List.mem_cons_of_mem _ h)) (fun r h => hQ r (List.mem_cons_of_mem _ h)) r hr

private theorem side {c : Cel} {n k m m' : ℕ} {e₁ e₂ S σ : ℤ} {L : List (ℤ × ℤ × List (ℤ × ℤ))} {N P Q : List (List ℤ)}
    (h0 : 0 < c.A ∧ 0 < c.B ∧ 0 < c.T ∧ 0 < c.U ∧ 0 < S ∧ 0 < e₂) (hN : (N.all fun r => decide (r.length ≤ m')) = true)
    (hP : (P.all fun r => decide (r.length ≤ m)) = true) (hQ : (Q.all fun r => decide (r.length ≤ m)) = true) (hL : fullOK 1 1 L = true)
    (h : colsOK n k L (shpM n k (celM c m m' e₁ e₂ S σ N P Q)) = true) {w z : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    0 ≤ (e₁ * ev2 ((c.a₀ + c.a₁ * w) / c.A) ((c.b₀ + c.b₁ * z) / c.B) Q - σ * e₂ * ev2 ((c.a₀ + c.a₁ * w) / c.A) ((c.b₀ + c.b₁ * z) / c.B) P) / S +
      σ * e₂ * (ev2 ((c.t₀ + c.t₁ * w) / c.T) (ev1 z c.qu / c.U) N / 1329227995784915872903807060280344576) := by
  obtain ⟨A0, B0, T0, U0, S0, e0⟩ := h0
  have A0' : (0 : ℝ) < c.A := by exact_mod_cast A0
  have B0' : (0 : ℝ) < c.B := by exact_mod_cast B0
  have T0' : (0 : ℝ) < c.T := by exact_mod_cast T0
  have U0' : (0 : ℝ) < c.U := by exact_mod_cast U0
  have S0' : (0 : ℝ) < S := by exact_mod_cast S0
  have p := box1 hL h w0 w1 z0 z1
  rw [shpM_ev, celM, force2_eq] at p
  have hR : ((ad2 (-(σ * e₂)) (Q.map fun r => r.map (e₁ * ·)) P).all fun r => decide (r.length ≤ m)) = true := by
    refine List.all_eq_true.2 fun r hr => decide_eq_true (len_ad2 _ _ _ (fun r hr => ?_) (fun r hr => of_decide_eq_true (List.all_eq_true.1 hP r hr)) r hr)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    rw [List.length_map]
    exact of_decide_eq_true (List.all_eq_true.1 hQ s hs)
  have eR : ∀ a b : ℝ, ev2 a b (ad2 (-(σ * e₂)) (Q.map fun r => r.map (e₁ * ·)) P) = e₁ * ev2 a b Q - σ * e₂ * ev2 a b P := fun a b => by
    rw [ad2_ev, zsm_ev]; push_cast; ring
  rw [← eR]
  generalize ad2 (-(σ * e₂)) (Q.map fun r => r.map (e₁ * ·)) P = R at *
  have hX := cmp2_ev [[c.t₀], [c.t₁]] T0'.ne' U0'.ne' c.qu m' w z N hN
  have hY := cmp2_ev [[c.a₀], [c.a₁]] A0'.ne' B0'.ne' [c.b₀, c.b₁] m w z R hR
  rw [show ev2 w z [[c.t₀], [c.t₁]] = c.t₀ + c.t₁ * w by simp only [ev2, ev1]; ring] at hX
  rw [show ev2 w z [[c.a₀], [c.a₁]] = c.a₀ + c.a₁ * w by simp only [ev2, ev1]; ring,
    show ev1 z [c.b₀, c.b₁] = c.b₀ + c.b₁ * z by simp only [ev1]; ring] at hY
  rw [ad2_ev, zsm_ev] at p
  push_cast at p
  exact fac A0' B0' T0' U0' (by norm_num) S0' hX hY p

theorem cellOK_spec {c : Cel} {n k m m' : ℕ} {e₁ e₂ S : ℤ} {L : List (ℤ × ℤ × List (ℤ × ℤ))} {N P Q : List (List ℤ)}
    (h : cellOK c n k m m' e₁ e₂ S L N P Q = true) {w z : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    |ev2 ((c.t₀ + c.t₁ * w) / c.T) (ev1 z c.qu / c.U) N / 2 ^ 120 - ev2 ((c.a₀ + c.a₁ * w) / c.A) ((c.b₀ + c.b₁ * z) / c.B) P / S| ≤
      e₁ / e₂ * (ev2 ((c.a₀ + c.a₁ * w) / c.A) ((c.b₀ + c.b₁ * z) / c.B) Q / S) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, hN⟩, hP⟩, hQ⟩, hL⟩, h1⟩, h2⟩ := h
  have p := side h0 hN hP hQ hL h1 w0 w1 z0 z1
  have q := side h0 hN hP hQ hL h2 w0 w1 z0 z1
  have e0' : (0 : ℝ) < e₂ := by exact_mod_cast h0.2.2.2.2.2
  rw [show (2 : ℝ) ^ 120 = 1329227995784915872903807060280344576 by norm_num]
  push_cast at p q
  rw [sub_div, mul_div_assoc, mul_div_assoc] at p q
  generalize ev2 _ _ N / 1329227995784915872903807060280344576 = x at *
  generalize ev2 _ _ P / (S : ℝ) = y at *
  generalize ev2 _ _ Q / (S : ℝ) = y' at *
  rw [div_mul_eq_mul_div, le_div_iff₀ e0', ← abs_of_pos e0', ← abs_mul]
  exact abs_le.2 ⟨by linarith only [p], by linarith only [q]⟩

end Mathri.Special.BesselV.F32
