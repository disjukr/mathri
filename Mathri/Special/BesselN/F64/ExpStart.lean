/-
The two sides of the edge `t = -r⁴` for the two functions, on a cell of `r⁴/θ`: `Y` below it from the form near `x = n` (`one_y`), `J` above it from the
form below the transition (`one_j`).
-/
module

public import Mathri.Special.BesselN.F64.ExpEdge
public import Mathri.Special.BesselN.F64.ExpWalk
public import Mathri.Special.BesselN.F64.ExpLim
import Mathri.Special.BesselN.F64.TransCell
import Mathri.Special.BesselN.F64.Cert.TransZ
public import Mathri.Special.BesselN.F64.TransChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpStart

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
  Mathri.Special.BesselN.F64.TransChain Mathri.Special.BesselN.F64.ExpConst Mathri.Special.BesselN.F64.ExpEdge Mathri.Special.BesselN.F64.ExpWalk

/-- `Y` below the edge: its state against the form `W` there. -/
def AtY (W : ℕ → ℕ → List (List ℤ)) (n : ℕ) (r E ζ : ℝ) : Prop :=
  0 < xe n r ∧ xe n r < n ∧ gE n (xe n r) ≤ 1 / 10 ∧ ∃ j : ℕ, j ≤ 3 ∧ InQ 4 j 30 (2 : ℕ) n (xe n r) ∧
    Sq (yR 0) (yR 1) (1 / ((-1 : ℤ) : ℝ) * √(2 / Real.pi)) 100 4 j 30 (2 : ℕ) (W j 2) E ζ n (xe n r)

/-- The numbers of `Y`: `e₀/2^62` and `e₁/2^62` bound the errors above. -/
def numY (r : ℚ) (G : ℤ) (e₀ e₁ : ℚ) (K₁ K₂ Kv : ℕ) (E ζ : ℚ) : Bool :=
  let g : ℚ := (|G| + 2 ^ 10) / 2 ^ 100
  let U : ℚ := 32 / 31 * (r * g * (e₀ / 2 ^ 62) + K₁ / 2 ^ 100)
  decide (101 / 100 * U + 1 / 2 ^ 64 ≤ E) && decide (104 / 100 * (g * (101 / 100) / r * (e₁ / 2 ^ 62) + U * (Kv / 2 ^ 100) + K₂ / 2 ^ 100) ≤ ζ)

private theorem γ_le {x : ℝ} {m G : ℤ} (hm : |(m : ℝ)| = 1) (h : |Real.exp x - (G : ℝ) / 2 ^ 100| ≤ ((2 ^ 10 : ℕ) : ℝ) / 2 ^ 100) :
    |(m : ℝ) * Real.exp x| ≤ (((|G| + 2 ^ 10) / 2 ^ 100 : ℚ) : ℝ) := by
  rw [abs_mul, hm, one_mul]
  have a := abs_add_le (Real.exp x - (G : ℝ) / 2 ^ 100) ((G : ℝ) / 2 ^ 100)
  rw [sub_add_cancel, abs_div (G : ℝ), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100)] at a
  push_cast at h ⊢
  rw [add_div]; linarith only [a, h]

theorem one_y {W : ℕ → ℕ → List (List ℤ)} {K κ : ℤ} (g : Grid 100 W K κ) {n : ℕ} (hn : 16 ≤ n) {j n₂ n₃ R D : ℕ} (hj : j ≤ 3) {s₀ s₁ G : ℤ} {qS qL qw : Quo}
    {lo hi : Bool} {K₁ K₂ Kv : ℕ} (H : chkE ⟨4, j, 30, (2 : ℕ), W j 2⟩ n₂ n₃ R D s₀ s₁ qS qL qw aY (-1) 1 G lo hi K₁ K₂ Kv = true) (hR : 0 < R) (hD : 0 < D)
    (hr : ((R : ℝ) / D) ^ 6 ≤ 12) (hG : expK (-(2 / 3 * (R / D) ^ 6)) G (2 ^ 10) = true) (s0 : 0 < s₁) {e₀ e₁ E ζ : ℚ}
    (N : numY (R / D) G e₀ e₁ K₁ K₂ Kv E ζ = true) (h₀ : |tE (yR 0) (yR 1) aY n (-((R : ℝ) / D) ^ 4)| ≤ e₀ / 2 ^ 62)
    (h₁ : |tV (yR 0) (yR 1) aY n (-((R : ℝ) / D) ^ 4)| ≤ e₁ / 2 ^ 62)
    (hlo : lo = true ∨ (j : ℝ) ≤ 4 * wE n (xe n (R / D))) (hhi : hi = true ∨ 4 * wE n (xe n (R / D)) ≤ j + 1)
    (l : (s₀ : ℝ) / 2 ^ 100 ≤ -((R : ℝ) / D) ^ 4 / θn n) (u : -((R : ℝ) / D) ^ 4 / θn n ≤ ((s₀ + s₁ : ℤ) : ℝ) / 2 ^ 100)
    (z1 : -129 / 200 ≤ -((R : ℝ) / D) ^ 4 / θn n) : AtY W n (R / D) E ζ := by
  have hG := expK_ok hG
  have c := g.ok j 2 hj le_rfl
  have hq : ∀ (a0 : 30 * gE n (xe n (R / D)) ≤ (2 : ℕ) + 1) (b0 : ((2 : ℕ) : ℝ) ≤ 30 * gE n (xe n (R / D)))
      (c0 : lo = true → (j : ℝ) ≤ 4 * wE n (xe n (R / D))) (d0 : hi = true → 4 * wE n (xe n (R / D)) ≤ j + 1), InQ 4 j 30 (2 : ℕ) n (xe n (R / D)) :=
    fun a0 b0 c0 d0 => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact_mod_cast hlo.elim c0 id
      · exact_mod_cast hhi.elim d0 id
      · exact_mod_cast b0
      · exact_mod_cast a0
  obtain ⟨⟨a0, a1⟩, L⟩ := link (f₀ := yR 0) (f₁ := yR 1) hn H (by norm_num) (by norm_num) hR hD hr (by
    rw [show (-((1 : ℤ) : ℚ) * (2 / 3 * (R / D) ^ 6) : ℚ) = -(2 / 3 * (R / D) ^ 6) by push_cast; ring]; exact hG) s0
    (fun x0 x1 b0 b1 c0 d0 => by
      have := (abs_le.1 (c.w n _ x0 x1 (hq (by exact_mod_cast b1) (by exact_mod_cast b0) (by exact_mod_cast c0) (by exact_mod_cast d0)))).1
      change 0 < wQ 100 4 j 30 (2 : ℕ) (W j 2) n _
      linarith only [this]) l u z1
  have i := hq (by exact_mod_cast L.g.2) (by exact_mod_cast L.g.1) (by exact_mod_cast a0) (by exact_mod_cast a1)
  refine ⟨L.x0, L.xn, ?_, j, hj, i, ?_⟩
  · have := i.b1
    push_cast at this
    linarith only [this]
  have w := abs_le.1 (c.w n _ L.x0 L.xn i)
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have r0 : 0 < (R : ℝ) / D := by positivity
  have γ := γ_le (m := -1) (x := -((1 : ℤ) : ℝ) * (2 / 3 * ((R : ℝ) / D) ^ 6)) (by norm_num) (by push_cast at hG ⊢; simpa only [neg_mul, one_mul] using hG)
  simp only [numY, Bool.and_eq_true, decide_eq_true_eq] at N
  have N1 := (Rat.cast_le (K := ℝ)).2 N.1
  have N2 := (Rat.cast_le (K := ℝ)).2 N.2
  generalize hg : ((|G| + 2 ^ 10) / 2 ^ 100 : ℚ) = q at N1 N2 γ
  push_cast at N1 N2 γ
  have q0 := (abs_nonneg _).trans γ
  have e0 := (abs_nonneg _).trans h₀
  have e1 := (abs_nonneg _).trans h₁
  refine L.down r0 (by change _ ≤ wQ 100 4 j 30 (2 : ℕ) (W j 2) n _; linarith only [w.1]) (by change wQ 100 4 j 30 (2 : ℕ) (W j 2) n _ ≤ _; linarith only [w.2]) h₀ h₁
    (U := 32 / 31 * ((R : ℝ) / D * q * (e₀ / 2 ^ 62) + K₁ / 2 ^ 100)) ?_ N1 (le_trans ?_ N2)
  · push_cast
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left γ r0.le) e0
    linarith only [this]
  · push_cast
    have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right γ (by norm_num : (0 : ℝ) ≤ 101 / 100)) r0.le) e1
    linarith only [this]

/-- The errors of the form near `x = n` at `-r⁴` from a table of its intervals. -/
def tabY (L : List Pc) (r e₀ e₁ : ℚ) : Bool := L.all fun q => !(decide (q.l ≤ -r ^ 4) && decide (-r ^ 4 ≤ q.h)) || decide (q.s ≤ (e₀ * q.μ) ^ 2) && decide (q.s ≤ e₁ ^ 2)

theorem tabY_ok {E V : ℝ → ℝ} {L : List Pc} {r : ℚ} {R D : ℕ} {e₀ e₁ : ℚ} (hr : r = R / D) (H : tabY L r e₀ e₁ = true) (ok : L.all Pc.ok = true) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (h : ∃ q ∈ L, (q.l : ℝ) ≤ -((R : ℝ) / D) ^ 4 ∧ -((R : ℝ) / D) ^ 4 ≤ q.h ∧ TSt E V q.μ (q.s / 2 ^ 124) (-((R : ℝ) / D) ^ 4)) :
    |E (-((R : ℝ) / D) ^ 4)| ≤ e₀ / 2 ^ 62 ∧ |V (-((R : ℝ) / D) ^ 4)| ≤ e₁ / 2 ^ 62 := by
  obtain ⟨q, m, a, b, S⟩ := h
  have k := List.all_eq_true.1 H q m
  have a : q.l ≤ -r ^ 4 := by rw [hr]; exact (Rat.cast_le (K := ℝ)).1 (by push_cast; exact a)
  have b : -r ^ 4 ≤ q.h := by rw [hr]; exact (Rat.cast_le (K := ℝ)).1 (by push_cast; exact b)
  rw [decide_eq_true a, decide_eq_true b, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at k
  have k1 : (q.s : ℝ) ≤ (e₀ * q.μ) ^ 2 := by exact_mod_cast k.1
  have k2 : (q.s : ℝ) ≤ e₁ ^ 2 := by exact_mod_cast k.2
  have μ0 := ok_μ (List.all_eq_true.1 ok q m)
  have e0 : (0 : ℝ) ≤ e₀ := by exact_mod_cast he₀
  have e1 : (0 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have c := (div_le_div_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 2 ^ 124))
  have d := (div_le_div_of_nonneg_right k2 (by positivity : (0 : ℝ) ≤ 2 ^ 124))
  constructor
  · have := abs_le_of_sq_le_sq (((le_add_of_nonneg_right (sq_nonneg _)).trans S).trans (c.trans (le_of_eq (by rw [mul_pow, show (2 : ℝ) ^ 124 = (2 ^ 62) ^ 2 by norm_num, ← mul_pow, ← div_pow]))))
      (by positivity : (0 : ℝ) ≤ e₀ * q.μ / 2 ^ 62)
    rw [abs_mul, abs_of_pos μ0, show (e₀ : ℝ) * q.μ / 2 ^ 62 = q.μ * (e₀ / 2 ^ 62) by ring] at this
    exact le_of_mul_le_mul_left this μ0
  · exact abs_le_of_sq_le_sq (((le_add_of_nonneg_left (sq_nonneg _)).trans S).trans (d.trans (le_of_eq (by rw [show (2 : ℝ) ^ 124 = (2 ^ 62) ^ 2 by norm_num, ← div_pow]))))
      (by positivity)

/-- The numbers of `J`: the start `i/2^124` above from the errors below. -/
def numJ (r : ℚ) (G : ℤ) (K₁ K₂ Kv : ℕ) (K : ℤ) (δ μ i : ℚ) : Bool :=
  let g : ℚ := 2 * (G - 2 ^ 10) / 2 ^ 100
  let E : ℚ := 101 / 100 * (21 / 20 * (2 / 1 / 2 ^ 63 + δ + 4 / 100 * (K / 2 ^ 100))) + 1 / 2 ^ 64
  let A : ℚ := 33 / 32 * E + K₁ / 2 ^ 100
  let B : ℚ := 101 / 100 * r * (104 / 100 * (11 / 1000 * (K / 2 ^ 100)) + E * (Kv / 2 ^ 100) + K₂ / 2 ^ 100)
  decide (0 < g) && decide ((μ * (A / (r * g))) ^ 2 + (B / g) ^ 2 ≤ i / 2 ^ 124)

theorem one_j {M : List (List ℤ)} {K : ℤ} (c : CellOK 100 1 0 10 0 (-1) K M) {δ : ℚ} (hδ : (δ : ℝ) ≤ 1 / 1000)
    (hW : ∀ b : ℝ, 0 ≤ b → b ≤ 5 / 8 → |ev1 b (va1 M) / 2 ^ 100 * Real.exp (Mathri.Special.Beta.mu (b / 10)) - 1| ≤ (δ : ℝ)) (hK : (K : ℝ) / 2 ^ 100 ≤ 1 / 1000)
    {n : ℕ} (hn : 16 ≤ n) {n₂ n₃ R D : ℕ} {s₀ s₁ G : ℤ} {qS qL qw : Quo}
    {K₁ K₂ Kv : ℕ} (H : chkE ⟨1, 0, 10, 0, M⟩ n₂ n₃ R D s₀ s₁ qS qL qw aJ 2 (-1) G false false K₁ K₂ Kv = true) (hR : 0 < R) (hD : 0 < D)
    (hr : ((R : ℝ) / D) ^ 6 ≤ 12) (hG : expK (2 / 3 * (R / D) ^ 6) G (2 ^ 10) = true) (s0 : 0 < s₁) {μ i : ℚ} (hμ : 0 ≤ μ)
    (N : numJ (R / D) G K₁ K₂ Kv K δ μ i = true)
    (l : (s₀ : ℝ) / 2 ^ 100 ≤ -((R : ℝ) / D) ^ 4 / θn n) (u : -((R : ℝ) / D) ^ 4 / θn n ≤ ((s₀ + s₁ : ℤ) : ℝ) / 2 ^ 100)
    (z1 : -129 / 200 ≤ -((R : ℝ) / D) ^ 4 / θn n) : TSt (tE (jR 0) (jR 1) aJ n) (tV (jR 0) (jR 1) aJ n) μ (i / 2 ^ 124) (-((R : ℝ) / D) ^ 4) := by
  have hG := expK_ok hG
  have iq : ∀ x : ℝ, 0 < x → x < n → 10 * gE n x ≤ 1 → InQ 1 0 10 0 n x := fun x x0 xn b => by
    have a := wE_pos x0 xn; have d := wE_lt x0 xn; have e := gE_pos x0 xn
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith only [a, b, d, e]
  obtain ⟨-, L⟩ := link (f₀ := jR 0) (f₁ := jR 1) hn H (by norm_num) (by norm_num) hR hD hr (by
    rw [show (-((-1 : ℤ) : ℚ) * (2 / 3 * (R / D) ^ 6) : ℚ) = 2 / 3 * (R / D) ^ 6 by push_cast; ring]; exact hG) s0
    (fun x0 x1 b0 b1 _ _ => by
      have := (abs_le.1 (c.w n _ x0 x1 (iq _ x0 x1 (by push_cast at b1; linarith only [b1])))).1
      change 0 < wQ 100 1 0 10 0 M n _
      linarith only [this]) l u z1
  have g1 : 10 * gE n (xe n (R / D)) ≤ 1 := by have := L.g.2; push_cast at this; linarith only [this]
  have w := abs_le.1 (c.w n _ L.x0 L.xn (iq _ L.x0 L.xn g1))
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have r0 : 0 < (R : ℝ) / D := by positivity
  obtain ⟨J1, J2⟩ := ExpLim.j_near c hδ hW hK hn L.x0 L.xn (by linarith only [g1])
  have k : (1 / √(2 * Real.pi) : ℝ) = 1 / ((2 : ℤ) : ℝ) * √(2 / Real.pi) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
    have a := Real.sqrt_pos.2 Real.pi_pos
    have b := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    push_cast; field_simp; linarith only [b]
  rw [k] at J1 J2
  simp only [numJ, Bool.and_eq_true, decide_eq_true_eq] at N
  have N1 := (Rat.cast_lt (K := ℝ)).2 N.1
  have N2 := (Rat.cast_le (K := ℝ)).2 N.2
  push_cast at N1 N2
  have γ : 2 * ((G : ℝ) - 2 ^ 10) / 2 ^ 100 ≤ |((2 : ℤ) : ℝ) * Real.exp (-((-1 : ℤ) : ℝ) * (2 / 3 * ((R : ℝ) / D) ^ 6))| := by
    rw [abs_of_pos (by positivity)]
    push_cast at hG ⊢
    rw [neg_neg, one_mul]
    have := (abs_le.1 hG).1
    rw [mul_div_assoc, sub_div]; linarith only [this]
  have U := L.up r0 (by positivity) (by change _ ≤ wQ 100 1 0 10 0 M n _; linarith only [w.1]) (by change wQ 100 1 0 10 0 M n _ ≤ _; linarith only [w.2]) J1 J2
  obtain ⟨U1, U2⟩ := U
  generalize |((2 : ℤ) : ℝ) * Real.exp (-((-1 : ℤ) : ℝ) * (2 / 3 * ((R : ℝ) / D) ^ 6))| = γ' at *
  generalize 2 * ((G : ℝ) - 2 ^ 10) / 2 ^ 100 = g at *
  have a := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left γ r0.le) (abs_nonneg _)).trans U1
  have b := (mul_le_mul_of_nonneg_right γ (abs_nonneg _)).trans U2
  rw [mul_comm, ← le_div_iff₀ (by positivity)] at a b
  have μ0 : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
  have a := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a μ0) 2
  have b := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at b
  rw [mul_pow, sq_abs, ← mul_pow] at a
  exact (add_le_add a b).trans N2

/-! ## Where the edge is -/

theorem xe_in {n : ℕ} (hn : 16 ≤ n) {r : ℝ} (hr : 0 < r) (z1 : -129 / 200 ≤ -r ^ 4 / θn n) : 0 < xe n r ∧ xe n r < n := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  have s0 : -r ^ 4 / θn n < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 (pow_pos hr 4)) p
  have := rE_eq (T := TF) (by omega : 0 < n) p (θn_cube n) s0 (by norm_num) (Cert.TransZ.ok z1 (s0.le.trans (by norm_num)))
  exact ⟨this.1, this.2.1⟩

theorem w_nn {n : ℕ} (hn : 16 ≤ n) {r : ℝ} (hr : 0 < r) (z1 : -129 / 200 ≤ -r ^ 4 / θn n) : ((0 : ℕ) : ℝ) ≤ 4 * wE n (xe n r) := by
  obtain ⟨a, b⟩ := xe_in hn hr z1
  have := wE_pos a b
  push_cast; linarith only [this]

/-- Bounds of `-r⁴/θ` from those of `n`. -/
theorem sig_lo {n n₀ : ℕ} {r : ℝ} {s : ℤ} (hn : 16 ≤ n) (h0 : n₀ ≤ n) (hs : s < 0) (H : r ^ 12 ≤ (-s / 2 ^ 100 : ℝ) ^ 3 * (2 * (n₀ : ℝ) ^ 2)) : (s : ℝ) / 2 ^ 100 ≤ -r ^ 4 / θn n := by
  have s0 : (s : ℝ) < 0 := by exact_mod_cast hs
  have := TransCell.sig_le hn h0 (div_pos (neg_pos.2 s0) (by positivity : (0 : ℝ) < 2 ^ 100)) H
  rw [neg_div] at this ⊢
  linarith only [this]

theorem sig_hi {n n₁ : ℕ} {r : ℝ} {s : ℤ} (hn : 16 ≤ n) (h1 : n ≤ n₁) (r0 : 0 < r) (hs : s ≤ 0) (H : (-s / 2 ^ 100 : ℝ) ^ 3 * (2 * (n₁ : ℝ) ^ 2) ≤ r ^ 12) : -r ^ 4 / θn n ≤ (s : ℝ) / 2 ^ 100 := by
  have s0 : (s : ℝ) ≤ 0 := by exact_mod_cast hs
  have := TransCell.le_sig hn h1 r0 (div_nonneg (neg_nonneg.2 s0) (by positivity : (0 : ℝ) ≤ 2 ^ 100)) H
  rw [neg_div] at this ⊢
  linarith only [this]

theorem sig_zero {n : ℕ} (hn : 16 ≤ n) (r : ℝ) : -r ^ 4 / θn n ≤ ((0 : ℤ) : ℝ) / 2 ^ 100 := by
  have p : 0 < θn n := by linarith only [θn_ge hn]
  rw [Int.cast_zero, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) p.le

end Mathri.Special.BesselN.F64.ExpStart
