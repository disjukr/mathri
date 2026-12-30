/-
The form below the transition from integer coefficients (`wQ`) on a cell `j ≤ c·ω ≤ j + 1`, `k ≤ N·g ≤ k + 1` (`InQ`): what the certificates of
`Mathri.Special.BesselN.ExpRes` give on it (`CellOK`), the solutions of the equation against it (`along_q`), and the steps of the state of the dominant
solution: along a cell (`q_step`) and from a cell to the next (`q_join`).
-/
module

public import Mathri.Special.BesselN.ExpRes
public import Mathri.Special.BesselN.ExpRel
import Mathri.Special.BesselN.ExpDom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Filter Topology Mathri.Special.BesselJ

/-- The form on a cell. -/
noncomputable def wQ (P : ℕ) (c j N k : ℤ) (M : List (List ℤ)) (n x : ℝ) : ℝ := ev2 (c * wE n x - j) (N * gE n x - k) M / 2 ^ P

theorem wQ_has {P : ℕ} {c j N k : ℤ} (M : List (List ℤ)) {n x : ℝ} (hx : 0 < x) (h : x < n) :
    HasDerivAt (wQ P c j N k M n) (kE n x * wQ P c j N k (eMQ j k M) n x / x) x := by
  have a : HasDerivAt (fun x => c * wE n x - j) (kE n x / x * (-2 * (j + (c * wE n x - j)))) x :=
    (((wE_has hx h).const_mul (c : ℝ)).sub_const (j : ℝ)).congr_deriv (by ring)
  have b : HasDerivAt (fun x => N * gE n x - k) (kE n x / x * (3 * (k + (N * gE n x - k)))) x :=
    (((gE_has hx h).const_mul (N : ℝ)).sub_const (k : ℝ)).congr_deriv (by ring)
  refine ((eMQ_has a b M).div_const (2 ^ P)).congr_deriv ?_
  rw [wQ]; ring

/-- The cell. -/
structure InQ (c j N k : ℤ) (n x : ℝ) : Prop where
  a0 : (j : ℝ) ≤ c * wE n x
  a1 : c * wE n x ≤ j + 1
  b0 : (k : ℝ) ≤ N * gE n x
  b1 : N * gE n x ≤ k + 1

theorem InQ.mul {c j N k : ℤ} {n x : ℝ} (h : InQ c j N k n x) {D : ℤ} (hD : 0 ≤ D) :
    (((0 : ℤ) : ℝ) ≤ D * (c * wE n x - j) ∧ D * (c * wE n x - j) ≤ (D : ℝ)) ∧ ((0 : ℤ) : ℝ) ≤ D * (N * gE n x - k) ∧ D * (N * gE n x - k) ≤ (D : ℝ) := by
  have D0 : (0 : ℝ) ≤ D := by exact_mod_cast hD
  push_cast
  exact ⟨⟨mul_nonneg D0 (sub_nonneg.2 h.a0), mul_le_of_le_one_right D0 (by linarith only [h.a1])⟩, mul_nonneg D0 (sub_nonneg.2 h.b0),
    mul_le_of_le_one_right D0 (by linarith only [h.b1])⟩

/-- `W` on the cell: its residual and its size. -/
structure CellOK (P : ℕ) (c j N k s K : ℤ) (M : List (List ℤ)) : Prop where
  res : ∀ n x : ℝ, 0 < x → x < n → InQ c j N k n x →
    |resE s (wE n x) (gE n x) (wQ P c j N k M n x) (wQ P c j N k (eMQ j k M) n x) (wQ P c j N k (eMQ j k (eMQ j k M)) n x)| ≤ K / 2 ^ P
  w : ∀ n x : ℝ, 0 < x → x < n → InQ c j N k n x → |wQ P c j N k M n x - 1| ≤ 1 / 32
  w₁ : ∀ n x : ℝ, 0 < x → x < n → InQ c j N k n x → |wQ P c j N k (eMQ j k M) n x| ≤ 1 / 8

theorem cell_of {P : ℕ} {c j N k s K D K₀ K₁ : ℤ} {M : List (List ℤ)} (hc : 0 < c) (hN : 0 < N) (hD : 0 < D) {L₀ L₁ L₂ : List ℤ}
    (h₀ : List.IsChain (fun l h => ∃ m E, resQ m D 0 D E c j N k s K M l h = true) (0 :: L₀)) (n₀ : L₀ ≠ []) (e₀ : (0 :: L₀).getLast (List.cons_ne_nil _ _) = D)
    (h₁ : List.IsChain (fun l h => ∃ m E, bdQ m D 0 D E (2 ^ P) K₀ M l h = true) (0 :: L₁)) (n₁ : L₁ ≠ []) (e₁ : (0 :: L₁).getLast (List.cons_ne_nil _ _) = D)
    (h₂ : List.IsChain (fun l h => ∃ m E, bdQ m D 0 D E 0 K₁ (eMQ j k M) l h = true) (0 :: L₂)) (n₂ : L₂ ≠ []) (e₂ : (0 :: L₂).getLast (List.cons_ne_nil _ _) = D)
    (k₀ : 32 * K₀ ≤ 2 ^ P) (k₁ : 8 * K₁ ≤ 2 ^ P) : CellOK P c j N k s K M := by
  have p0 : (0 : ℝ) < 2 ^ P := by positivity
  constructor <;> intro n x hx hn h <;> obtain ⟨⟨a0, a1⟩, b0, b1⟩ := h.mul hD.le
  · obtain ⟨l, u, ⟨m, E, H⟩, l0, u0⟩ := strips L₀ 0 h₀ b0 (by rw [e₀]; exact b1) n₀
    have q := resQ_spec H a0 a1 l0 u0
    rw [rQ_ev] at q
    have g0 := gE_pos hx hn
    have c0 : (0 : ℝ) < c := by exact_mod_cast hc
    have N0 : (0 : ℝ) < N := by exact_mod_cast hN
    have w : 0 < 4 * c * (N * gE n x) := by positivity
    rw [show (k : ℝ) + (N * gE n x - k) = N * gE n x by ring, show (j : ℝ) + (c * wE n x - j) = c * wE n x by ring] at q
    rw [le_div_iff₀ p0]
    refine le_of_mul_le_mul_left ?_ w
    rw [show ∀ r : ℝ, |r| * 2 ^ P = |r * 2 ^ P| from fun r => by rw [abs_mul, abs_of_pos p0]]
    refine le_trans (le_of_eq ?_) (q.trans (le_of_eq (by ring)))
    rw [← abs_of_pos w, ← abs_mul, resE, wQ, wQ, wQ]
    congr 1; field_simp; ring
  · obtain ⟨l, u, ⟨m, E, H⟩, l0, u0⟩ := strips L₁ 0 h₁ b0 (by rw [e₁]; exact b1) n₁
    have q := bdQ_spec H a0 a1 l0 u0
    have k₀ : (32 : ℝ) * K₀ ≤ 2 ^ P := by exact_mod_cast k₀
    rw [wQ, div_sub_one p0.ne', abs_div, abs_of_pos p0, div_le_iff₀ p0]
    push_cast at q; linarith only [q, k₀]
  · obtain ⟨l, u, ⟨m, E, H⟩, l0, u0⟩ := strips L₂ 0 h₂ b0 (by rw [e₂]; exact b1) n₂
    have q := bdQ_spec H a0 a1 l0 u0
    have k₁ : (8 : ℝ) * K₁ ≤ 2 ^ P := by exact_mod_cast k₁
    rw [wQ, abs_div, abs_of_pos p0, div_le_iff₀ p0]
    rw [Int.cast_zero, sub_zero] at q; linarith only [q, k₁]

theorem along_q {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {n : ℕ} {P : ℕ} {c j N k s K : ℤ} {M : List (List ℤ)} (h : CellOK P c j N k s K M) (hσ : s ^ 2 = 1)
    (C : ℝ) {I : ℝ → Prop} {e : ℝ} (he : e < n) (hI : ∀ x, I x → 0 < x) (hC : ∀ x, I x → x ≤ e → InQ c j N k n x) :
    Along s n e (K / 2 ^ P) (fun x => sN f₀ f₁ n x / C) (fun x => dN f₀ f₁ n x / C) (wQ P c j N k M n) (wQ P c j N k (eMQ j k M) n)
      (wQ P c j N k (eMQ j k (eMQ j k M)) n) I where
  l0 := hI
  en := he
  sq := by exact_mod_cast hσ
  hy := fun x a _ => ((sN_has hs (hI x a) n).div_const C).congr_deriv (by ring)
  hd := fun x a b => ((dN_has hs (hI x a) n).div_const C).congr_deriv (by rw [rE_sq (hI x a) (b.trans_lt he)]; ring)
  h1 := fun x a b => wQ_has M (hI x a) (b.trans_lt he)
  h2 := fun x a b => wQ_has _ (hI x a) (b.trans_lt he)
  hW := fun x a b => by linarith only [(abs_le.1 (h.w n x (hI x a) (b.trans_lt he) (hC x a b))).1]
  hR := fun x a b => h.res n x (hI x a) (b.trans_lt he) (hC x a b)

theorem wE_anti {n x e : ℝ} (hx : 0 < x) (h : x ≤ e) : wE n e ≤ wE n x := by
  rw [wE, wE]
  have := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le h 2) (sq_nonneg n)
  linarith only [this]

/-- Between two points of a cell. -/
theorem InQ.mid {c j N k : ℤ} {n l e x : ℝ} (hc : 0 < c) (hN : 0 < N) (hl : 0 < l) (he : e < n) (h : InQ c j N k n l) (h' : InQ c j N k n e) (a : l ≤ x)
    (b : x ≤ e) : InQ c j N k n x := by
  have c0 : (0 : ℝ) ≤ c := by exact_mod_cast hc.le
  have N0 : (0 : ℝ) ≤ N := by exact_mod_cast hN.le
  have x0 := hl.trans_le a
  exact ⟨h'.a0.trans (mul_le_mul_of_nonneg_left (wE_anti x0 b) c0), (mul_le_mul_of_nonneg_left (wE_anti hl a) c0).trans h.a1,
    h.b0.trans (mul_le_mul_of_nonneg_left (gE_mono hl a (b.trans_lt he)).1 N0), (mul_le_mul_of_nonneg_left (gE_mono x0 b he).1 N0).trans h'.b1⟩

section
variable {f₀ f₁ : ℝ → ℝ} {n P : ℕ} {c j N k K : ℤ} {M : List (List ℤ)} {C E ζ E' ζ' : ℝ}

/-- The state on a cell. -/
def Sq (f₀ f₁ : ℝ → ℝ) (C : ℝ) (P : ℕ) (c j N k : ℤ) (M : List (List ℤ)) (E ζ : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  St E ζ n (fun x => sN f₀ f₁ n x / C) (fun x => dN f₀ f₁ n x / C) (wQ P c j N k M n) (wQ P c j N k (eMQ j k M) n) x

theorem Sq.up {x : ℝ} (h : Sq f₀ f₁ C P c j N k M E ζ n x) (h1 : E ≤ E') (h2 : ζ ≤ ζ') : Sq f₀ f₁ C P c j N k M E' ζ' n x :=
  ⟨h.1.trans h1, h.2.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))⟩

theorem Sq.nonneg {x : ℝ} (h : Sq f₀ f₁ C P c j N k M E ζ n x) (hx : 0 < x) (hn : x < n) : 0 ≤ E ∧ 0 ≤ ζ :=
  ⟨(abs_nonneg _).trans h.1, nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.2) (mul_pos (pow_pos (aE_pos 1 hx hn) 2) (rE_pos hx hn))⟩

/-- Along a cell, `g ≤ 1/10`: what the quotient gains, the cross term loses. -/
theorem q_step (hs : Sol f₀ f₁) (h : CellOK P c j N k 1 K M) (hc : 0 < c) (hN : 0 < N) {l e : ℝ} (hl : 0 < l) (hle : l ≤ e) (he : e < n)
    (cl : InQ c j N k n l) (ce : InQ c j N k n e) (hg : gE n e ≤ 1 / 10) (S : Sq f₀ f₁ C P c j N k M E ζ n e) (E1 : E ≤ 1 / 100) (ζ1 : ζ ≤ 1 / 100)
    (K1 : (K : ℝ) / 2 ^ P ≤ 1 / 100) : ∃ E' ζ', Sq f₀ f₁ C P c j N k M E' ζ' n l ∧ E' + 57 / 100 * ζ' ≤ E + 57 / 100 * ζ + 1 / 25 * (K / 2 ^ P) ∧
      ζ' ≤ ζ + 1 / 125 * (K / 2 ^ P) := by
  have m := fun (x : ℝ) (a : l ≤ x) (b : x ≤ e) => InQ.mid hc hN hl he cl ce a b
  have A := along_q hs h (s := 1) (by norm_num) C (I := (l ≤ ·)) he (fun x a => hl.trans_le a) m
  have B := fun x (a : l ≤ x) (b : x ≤ e) => abs_le.1 (h.w n x (hl.trans_le a) (b.trans_lt he) (m x a b))
  have e0 := hl.trans_le hle
  have K0 : 0 ≤ (K : ℝ) / 2 ^ P := (abs_nonneg _).trans (h.res n e e0 he ce)
  obtain ⟨E0, ζ0⟩ := S.nonneg e0 he
  rw [Int.cast_one] at A
  set κ := (K : ℝ) / 2 ^ P
  have a1 : (1 + E + 57 / 100 * ζ) / (1 - 27 / 1000 * κ) ≤ 103 / 100 := by
    rw [div_le_iff₀ (by linarith only [K1])]; linarith only [E1, ζ1, K1]
  obtain ⟨ζ', z0, z1, q1, q2⟩ := dom_part A hle (m := 31 / 32) (M' := 33 / 32) (β := 7 / 5) (G := 1 / 10) (q := 27 / 1000 * κ) (ν := 57 / 100) (by norm_num) (by norm_num)
    hg (by norm_num) (fun t a b => by linarith only [(B t a b).1]) (fun t a b => by linarith only [(B t a b).2]) S.1 S.2 (by norm_num)
    (by norm_num; linarith only [K0]) (by linarith only [K1])
  have c1 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ 27 / 1000 * κ)
  have c2 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ κ * (33 / 32) / (7 / 5) * (1 / 10) ^ 2)
  rw [show (1 + E + 57 / 100 * ζ) / (1 - 27 / 1000 * κ) * κ * (33 / 32) / (7 / 5) * (1 / 10) ^ 2 =
      (1 + E + 57 / 100 * ζ) / (1 - 27 / 1000 * κ) * (κ * (33 / 32) / (7 / 5) * (1 / 10) ^ 2) by ring] at q2
  refine ⟨_, _, ⟨q1, q2⟩, ?_, ?_⟩
  · linarith only [c1, c2, K0]
  · linarith only [c2, K0, z1]

/-- From a cell to another at a point of both. -/
theorem q_join {j' k' K' : ℤ} {M' : List (List ℤ)} (h : CellOK P c j N k 1 K M) (h' : CellOK P c j' N k' 1 K' M') {x : ℝ} (hx : 0 < x) (hn : x < n)
    (i : InQ c j N k n x) (i' : InQ c j' N k' n x) (hg : gE n x ≤ 1 / 10) (S : Sq f₀ f₁ C P c j N k M E ζ n x) {d : ℝ}
    (d0 : |wQ P c j' N k' M' n x - wQ P c j N k M n x| ≤ d) (d1 : |wQ P c j' N k' (eMQ j' k' M') n x - wQ P c j N k (eMQ j k M) n x| ≤ d)
    (E1 : E ≤ 1 / 100) (ζ1 : ζ ≤ 1 / 100) (hE : E + 21 / 20 * d ≤ E') (hζ : ζ + 1 / 6 * d ≤ ζ') : Sq f₀ f₁ C P c j' N k' M' E' ζ' n x := by
  have a := abs_le.1 (h.w n x hx hn i)
  have b := abs_le.1 (h'.w n x hx hn i')
  have dd := (abs_nonneg _).trans d0
  have E0 : 0 ≤ E := (abs_nonneg _).trans S.1
  have e1 : (1 + E) * (d / (31 / 32)) ≤ 21 / 20 * d := by
    have := mul_le_mul_of_nonneg_right E1 dd
    rw [show (1 + E) * (d / (31 / 32)) = 32 / 31 * d + 32 / 31 * (E * d) by ring]; linarith only [this, dd]
  refine St.join S hx hn (m := 31 / 32) (M' := 33 / 32) (M₁ := 1 / 8) (κ₀ := d) (κ₁ := d) (G := 1 / 10) (by norm_num) (by linarith only [a.1]) (by linarith only [a.2])
    (by linarith only [b.1]) (h.w₁ n x hx hn i) d0 d1 hg (by linarith only [e1, hE]) (le_trans ?_ hζ)
  have z := mul_le_mul_of_nonneg_left ζ1 dd
  have y := mul_le_mul_of_nonneg_right E1 dd
  norm_num
  linarith only [z, y, dd]

end

/-! ## The borders -/

/-- The border at `ω = γ`. -/
theorem border_w {n l e γ : ℝ} (hle : l ≤ e) (h1 : γ ≤ wE n l) (h2 : wE n e ≤ γ) : ∃ x, l ≤ x ∧ x ≤ e ∧ wE n x = γ := by
  have c : ContinuousOn (wE n) (Set.Icc l e) := by unfold wE; fun_prop
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc' hle c ⟨h2, h1⟩
  exact ⟨x, hx.1, hx.2, h⟩

theorem join_g {P : ℕ} {c j N k κ : ℤ} {M M' : List (List ℤ)} (h : jnB κ (vb0 M) (vb1 M') = true) {n x : ℝ} (a0 : (j : ℝ) ≤ c * wE n x)
    (a1 : c * wE n x ≤ j + 1) (hg : N * gE n x = k + 1) : |wQ P c j N k M' n x - wQ P c j N (k + 1) M n x| ≤ κ / 2 ^ P := by
  have q := jnB_ok h (sub_nonneg.2 a0) (by linarith only [a1])
  rw [vb0_ev, vb1_ev, abs_sub_comm] at q
  rw [wQ, wQ, hg, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  rwa [show (k : ℝ) + 1 - k = 1 by ring, sub_self]

theorem join_w {P : ℕ} {c j N k κ : ℤ} {M M' : List (List ℤ)} (h : jnB κ (va0 M') (va1 M) = true) {n x : ℝ} (b0 : (k : ℝ) ≤ N * gE n x)
    (b1 : N * gE n x ≤ k + 1) (hw : c * wE n x = j + 1) : |wQ P c (j + 1) N k M' n x - wQ P c j N k M n x| ≤ κ / 2 ^ P := by
  have q := jnB_ok h (sub_nonneg.2 b0) (by linarith only [b1])
  rw [va0_ev, va1_ev] at q
  rw [wQ, wQ, hw, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  rwa [show (j : ℝ) + 1 - j = 1 by ring, sub_self]

end Mathri.Special.BesselN
