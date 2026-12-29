/-
A polynomial in the transition region (`Mathri.Special.BesselJV.Trans`) on a cell `S = (81/200)·(L + W·a)`, `q = (A + B·b)/132`, `a`, `b` in
`[0, 1]` (`Cl`): `pT = Σ M_ij·a^i·b^j/2^54`, `pV = 2z·∂pT/∂S` (the matrix `vM`), and the residual `2z·∂pV/∂S + S·pT` (`rM`). `run` carries a bound
of `(μ·E)² + V²` through the parts of a cell from the right to the left, its numbers checked by `runOK`; `join_of` passes to the next cell.
-/
module

public import Mathri.Special.BesselJV.Trans
public import Mathri.Special.BesselJV.BoxAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN
open Mathri.Poly (force force_eq)

/-- A cell. -/
structure Cl where
  L : ℤ
  W : ℤ
  A : ℤ
  B : ℤ

/-- `10692·W·2z·∂/∂S`. -/
def vM (c : Cl) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (dA M) fun D => force2 (mAB (2 * (26400 + 81 * (c.A * c.L))) (162 * (c.A * c.W)) (162 * (c.B * c.L)) (162 * (c.B * c.W)) D) fun R => R

/-- `200·(10692·W)²` times the residual. -/
def rM (c : Cl) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (vM c (vM c M)) fun D => ad2 200 (mAB (81 * (10692 * c.W) ^ 2 * c.L) (81 * (10692 * c.W) ^ 2 * c.W) 0 0 M) D

/-- `a` of `S`. -/
noncomputable def aC (c : Cl) (S : ℝ) : ℝ := (200 / 81 * S - c.L) / c.W

/-- `b` of `q`. -/
noncomputable def bC (c : Cl) (q : ℝ) : ℝ := (132 * q - c.A) / c.B

noncomputable def pT (c : Cl) (M : List (List ℤ)) (q S : ℝ) : ℝ := ev2 (aC c S) (bC c q) M / 2 ^ 54

noncomputable def pV (c : Cl) (M : List (List ℤ)) (q S : ℝ) : ℝ := ev2 (aC c S) (bC c q) (vM c M) / (10692 * c.W * 2 ^ 54)

noncomputable def pR (c : Cl) (M : List (List ℤ)) (q S : ℝ) : ℝ := ev2 (aC c S) (bC c q) (rM c M) / (200 * (10692 * c.W) ^ 2 * 2 ^ 54)

theorem aC_has {c : Cl} (hW : 0 < c.W) (S : ℝ) : HasDerivAt (aC c) (200 / (81 * c.W)) S := by
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  refine ((((hasDerivAt_id S).const_mul (200 / 81 : ℝ)).sub_const (c.L : ℝ)).div_const _).congr_deriv ?_
  field_simp

theorem vM_ev {c : Cl} (hW : 0 < c.W) (hB : 0 < c.B) (M : List (List ℤ)) (q S : ℝ) :
    ev2 (aC c S) (bC c q) (vM c M) = 10692 * c.W * (2 * (1 + q * S)) * (200 / (81 * c.W) * ev2 (aC c S) (bC c q) (dA M)) := by
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have b : (c.B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have e1 : (c.L : ℝ) + c.W * aC c S = 200 / 81 * S := by rw [aC]; field_simp; ring
  have e2 : (c.A : ℝ) + c.B * bC c q = 132 * q := by rw [bC]; field_simp; ring
  simp only [vM, force2_eq, mAB_ev]
  push_cast
  have : 2 * (26400 + 81 * ((c.A : ℝ) * c.L)) + 162 * (c.A * c.W) * aC c S + 162 * (c.B * c.L) * bC c q + 162 * (c.B * c.W) * (aC c S * bC c q) =
      26400 * (2 * (1 + q * S)) := by
    linear_combination 162 * (c.L + c.W * aC c S) * e2 + 21384 * q * e1
  rw [this]; field_simp; ring

theorem pT_has {c : Cl} (hW : 0 < c.W) (hB : 0 < c.B) (M : List (List ℤ)) {q S : ℝ} (hz : 0 < 1 + q * S) :
    HasDerivAt (pT c M q) (pV c M q S / (2 * (1 + q * S))) S := by
  refine (((dA_has (bC c q) M (aC c S)).comp S (aC_has hW S)).div_const _).congr_deriv ?_
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  rw [pV, vM_ev hW hB]
  have := hz.ne'
  field_simp

theorem pV_has {c : Cl} (hW : 0 < c.W) (hB : 0 < c.B) (M : List (List ℤ)) {q S : ℝ} (hz : 0 < 1 + q * S) :
    HasDerivAt (pV c M q) (-(S * pT c M q S) / (2 * (1 + q * S)) + pR c M q S / (2 * (1 + q * S))) S := by
  refine (((dA_has (bC c q) (vM c M) (aC c S)).comp S (aC_has hW S)).div_const _).congr_deriv ?_
  have w : (c.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have e1 : (c.L : ℝ) + c.W * aC c S = 200 / 81 * S := by rw [aC]; field_simp; ring
  have e : ev2 (aC c S) (bC c q) (rM c M) =
      200 * (10692 * c.W * (2 * (1 + q * S)) * (200 / (81 * c.W) * ev2 (aC c S) (bC c q) (dA (vM c M)))) +
        200 * (10692 * c.W) ^ 2 * S * ev2 (aC c S) (bC c q) M := by
    simp only [rM, force2_eq]
    rw [ad2_ev, vM_ev hW hB, mAB_ev]
    push_cast
    linear_combination 81 * (10692 * (c.W : ℝ)) ^ 2 * ev2 (aC c S) (bC c q) M * e1
  rw [pR, e, pT]
  have := hz.ne'
  clear e
  generalize 1 + q * S = z at *
  field_simp; ring

/-- A point of the cell. -/
structure Cl.In (c : Cl) (q S : ℝ) : Prop where
  W0 : 0 < c.W
  B0 : 0 < c.B
  q1 : (c.A : ℝ) / 132 ≤ q
  q2 : q ≤ (c.A + c.B) / 132
  s1 : 81 / 200 * (c.L : ℝ) ≤ S
  s2 : S ≤ 81 / 200 * (c.L + c.W)

theorem Cl.In.ab {c : Cl} {q S : ℝ} (h : c.In q S) : (0 ≤ aC c S ∧ aC c S ≤ 1) ∧ 0 ≤ bC c q ∧ bC c q ≤ 1 := by
  have w : (0 : ℝ) < c.W := by exact_mod_cast h.W0
  have b : (0 : ℝ) < c.B := by exact_mod_cast h.B0
  obtain ⟨-, -, q1, q2, s1, s2⟩ := h
  rw [aC, bC, div_le_one w, div_le_one b]
  exact ⟨⟨div_nonneg (by linarith only [s1]) w.le, by linarith only [s2]⟩, div_nonneg (by linarith only [q1]) b.le, by linarith only [q2]⟩

/-- `|p| ≤ r` from the four strips. -/
theorem strips {m r : ℕ} {M : List (List ℤ)} (h0 : bxOK m 15 [2, 7, 13, 15] r M 0 2 = true) (h1 : bxOK m 15 [2, 7, 13, 15] r M 2 7 = true)
    (h2 : bxOK m 15 [2, 7, 13, 15] r M 7 13 = true) (h3 : bxOK m 15 [2, 7, 13, 15] r M 13 15 = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) : |ev2 a b M| ≤ r := by
  rcases le_total (15 * b) 2 with h | h
  · exact bxOK_spec h0 (by norm_num) (by norm_num) a0 a1 (by push_cast; linarith only [b0]) (by push_cast; exact h)
  rcases le_total (15 * b) 7 with k | k
  · exact bxOK_spec h1 (by norm_num) (by norm_num) a0 a1 (by push_cast; exact h) (by push_cast; exact k)
  rcases le_total (15 * b) 13 with l | l
  · exact bxOK_spec h2 (by norm_num) (by norm_num) a0 a1 (by push_cast; exact k) (by push_cast; exact l)
  · exact bxOK_spec h3 (by norm_num) (by norm_num) a0 a1 (by push_cast; exact l) (by push_cast; linarith only [b1])

theorem pR_le {c : Cl} {M : List (List ℤ)} {r : ℕ} (h : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |ev2 a b (rM c M)| ≤ r) {q S : ℝ} (hi : c.In q S) :
    |pR c M q S| ≤ r / (200 * (10692 * c.W) ^ 2 * 2 ^ 54) := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hi.ab
  have w : (0 : ℝ) < c.W := by exact_mod_cast hi.W0
  have p : (0 : ℝ) < 200 * (10692 * c.W) ^ 2 * 2 ^ 54 := by positivity
  rw [pR, abs_div, abs_of_pos p]
  exact div_le_div_of_nonneg_right (h _ _ a0 a1 b0 b1) p.le

/-! ## The bound along a cell -/

/-- `(μ·E)² + V² ≤ H` for the errors at `S`. -/
def EB (c : Cl) (M : List (List ℤ)) (q : ℝ) (Φ V : ℝ → ℝ) (μ H S : ℝ) : Prop :=
  (μ * (Φ S - pT c M q S)) ^ 2 + (V S - pV c M q S) ^ 2 ≤ H

/-- A part of a cell from `l` to the right: `(μ, H)` on it, `ζ` bounds `z` from below, `κ` the rate. -/
structure St where
  l : ℚ
  μ : ℚ
  H : ℚ
  ζ : ℚ
  κ : ℚ
  η : ℚ
  t : ℚ

/-- `(μ₀, H₀)` at `h` becomes `(s.μ, s.H)` on `[s.l, h]`; `ρ` bounds the residual, `q` is in `[qA, qB]`. -/
def stepOK (qA qB ρ h μ₀ H₀ : ℚ) (s : St) : Bool :=
  decide (s.l ≤ h ∧ 0 < μ₀ ∧ 0 < s.μ ∧ 0 ≤ H₀ ∧ 0 ≤ ρ ∧ 0 < s.ζ ∧ s.ζ ≤ 1 + qA * s.l ∧ s.ζ ≤ 1 + qB * s.l ∧ 0 ≤ s.κ ∧ 0 < s.η ∧ 1 ≤ s.t ∧
    s.μ ^ 2 ≤ s.t * μ₀ ^ 2) &&
  (decide (s.μ ^ 2 - s.l ≤ s.κ * (2 * s.μ * s.ζ) ∧ h - s.μ ^ 2 ≤ s.κ * (2 * s.μ * s.ζ)) &&
  decide ((s.κ + s.η) * (h - s.l) < 32 ∧
    (1 / (1 - (s.κ + s.η) * (h - s.l) / 32)) ^ 32 * (s.t * H₀ + (ρ / (2 * s.ζ)) ^ 2 / (s.η * (s.κ + s.η))) ≤
      s.H + (ρ / (2 * s.ζ)) ^ 2 / (s.η * (s.κ + s.η))))

theorem step {qA qB ρ h μ₀ H₀ : ℚ} {s : St} (ok : stepOK qA qB ρ h μ₀ H₀ s = true) {c : Cl} (hW : 0 < c.W) (hB : 0 < c.B) {M : List (List ℤ)}
    {q : ℝ} {Φ V : ℝ → ℝ} (hs : TSol q Φ V) (hq : 0 ≤ q) (hA : (qA : ℝ) ≤ q) (hq1 : q ≤ qB) (hR : ∀ S : ℝ, (s.l : ℝ) ≤ S → S ≤ h → |pR c M q S| ≤ ρ)
    (h0 : EB c M q Φ V μ₀ H₀ h) {S : ℝ} (h1 : (s.l : ℝ) ≤ S) (h2 : S ≤ h) : EB c M q Φ V s.μ s.H S := by
  obtain ⟨l, μ, H, ζ, κ, η, t⟩ := s
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, m0, m1, H0, r0, z0, zA, zB, k0, e0, t1, mt⟩, ⟨k1, k2⟩, x32, ex⟩ := ok
  dsimp only at *
  have m0 : (0 : ℝ) < μ₀ := by exact_mod_cast m0
  have m1 : (0 : ℝ) < μ := by exact_mod_cast m1
  have H0 : (0 : ℝ) ≤ H₀ := by exact_mod_cast H0
  have r0 : (0 : ℝ) ≤ ρ := by exact_mod_cast r0
  have z0 : (0 : ℝ) < ζ := by exact_mod_cast z0
  have zA : (ζ : ℝ) ≤ 1 + qA * l := by exact_mod_cast zA
  have zB : (ζ : ℝ) ≤ 1 + qB * l := by exact_mod_cast zB
  have k0 : (0 : ℝ) ≤ κ := by exact_mod_cast k0
  have e0 : (0 : ℝ) < η := by exact_mod_cast e0
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast t1
  have mt : (μ : ℝ) ^ 2 ≤ t * μ₀ ^ 2 := by exact_mod_cast mt
  have k1 : (μ : ℝ) ^ 2 - l ≤ κ * (2 * μ * ζ) := by exact_mod_cast k1
  have k2 : (h : ℝ) - μ ^ 2 ≤ κ * (2 * μ * ζ) := by exact_mod_cast k2
  have x32 : ((κ : ℝ) + η) * (h - l) < 32 := by exact_mod_cast x32
  have ex : (1 / (1 - ((κ : ℝ) + η) * (h - l) / 32)) ^ 32 * (t * H₀ + (ρ / (2 * ζ)) ^ 2 / (η * (κ + η))) ≤
      H + (ρ / (2 * ζ)) ^ 2 / (η * (κ + η)) := by exact_mod_cast ex
  have hz : ∀ s : ℝ, (l : ℝ) ≤ s → (ζ : ℝ) ≤ 1 + q * s := fun s hs => by
    have p := mul_le_mul_of_nonneg_left hs hq
    rcases le_or_gt 0 (l : ℝ) with c | c
    · have := mul_le_mul_of_nonneg_right hA c; linarith only [this, zA, p]
    · have := mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 c.le)
      linarith only [this, zB, p]
  have g := gron (l := l) (h := h) (μ := μ) (κ := κ) (η := η) (ρ := ρ / (2 * ζ)) (E := fun S => Φ S - pT c M q S)
    (V := fun S => V S - pV c M q S) (r := fun S => -(pR c M q S / (2 * (1 + q * S)))) (z := fun S => 1 + q * S) k0 e0
    (fun s a _ => by
      have z := z0.trans_le (hz s a)
      exact ((hs s z).1.sub (pT_has hW hB M z)).congr_deriv (by ring))
    (fun s a _ => by
      have z := z0.trans_le (hz s a)
      exact ((hs s z).2.sub (pV_has hW hB M z)).congr_deriv (by ring))
    (fun s a _ => z0.trans_le (hz s a))
    (fun s a b => by
      have z := z0.trans_le (hz s a)
      rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + q * s))]
      exact div_le_div₀ r0 (hR s a b) (by positivity) (by linarith only [hz s a]))
    (fun s a b => by
      have p := mul_le_mul_of_nonneg_left (hz s a) (by positivity : 0 ≤ (κ : ℝ) * (2 * μ))
      rw [abs_le]
      constructor <;> linarith only [p, k1, k2, a, b]) h1 h2
  have hh : (μ * (Φ h - pT c M q h)) ^ 2 + (V h - pV c M q h) ^ 2 ≤ t * H₀ := by
    have a := mul_le_mul_of_nonneg_right mt (sq_nonneg (Φ h - pT c M q h))
    have b := mul_le_mul_of_nonneg_left h0 (zero_le_one.trans t1)
    have c := mul_nonneg (sub_nonneg.2 t1) (sq_nonneg (V h - pV c M q h))
    linarith only [a, b, c]
  have ek : Real.exp ((κ + η) * (h - S)) ≤ (1 / (1 - ((κ : ℝ) + η) * (h - l) / 32)) ^ 32 :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity))).trans (exp_ub x32)
  have := mul_le_mul ek (add_le_add_left hh ((ρ / (2 * ζ) : ℝ) ^ 2 / (η * (κ + η)))) (by positivity) ((Real.exp_pos _).le.trans ek)
  rw [EB]
  linarith only [g, this, ex]

/-- The parts of a cell from the right to the left; `dE` and `dV` bound both errors on all of it, the last part ends at `l`, with `(μ, H)`. -/
def runOK (qA qB ρ dE dV l μ H : ℚ) : ℚ → ℚ → ℚ → List St → Bool
  | h, μ₀, H₀, [] => decide (h = l ∧ μ₀ = μ ∧ H₀ = H)
  | h, μ₀, H₀, s :: r => stepOK qA qB ρ h μ₀ H₀ s && decide (s.H ≤ (s.μ * dE) ^ 2 ∧ s.H ≤ dV ^ 2) && runOK qA qB ρ dE dV l μ H s.l s.μ s.H r

theorem EB.le {c : Cl} {M : List (List ℤ)} {q S μ H dE dV : ℝ} {Φ V : ℝ → ℝ} (h : EB c M q Φ V μ H S) (m0 : 0 < μ) (e0 : 0 ≤ dE) (v0 : 0 ≤ dV)
    (h1 : H ≤ (μ * dE) ^ 2) (h2 : H ≤ dV ^ 2) : |Φ S - pT c M q S| ≤ dE ∧ |V S - pV c M q S| ≤ dV := by
  rw [EB] at h
  constructor
  · have := abs_le_of_sq_le_sq (by linarith only [h, h1, sq_nonneg (V S - pV c M q S)] : (μ * (Φ S - pT c M q S)) ^ 2 ≤ (μ * dE) ^ 2) (by positivity)
    rw [abs_mul, abs_of_pos m0] at this
    exact le_of_mul_le_mul_left this m0
  · exact abs_le_of_sq_le_sq (by linarith only [h, h2, sq_nonneg (μ * (Φ S - pT c M q S))]) v0

theorem run {qA qB ρ dE dV l μ H : ℚ} {c : Cl} (hW : 0 < c.W) (hB : 0 < c.B) {M : List (List ℤ)} {q : ℝ} {Φ V : ℝ → ℝ} (hs : TSol q Φ V)
    (hq : 0 ≤ q) (hA : (qA : ℝ) ≤ q) (hq1 : q ≤ qB) (e0 : 0 ≤ dE) (v0 : 0 ≤ dV) : ∀ (r : List St) (h μ₀ H₀ : ℚ),
    runOK qA qB ρ dE dV l μ H h μ₀ H₀ r = true → r ≠ [] → (∀ S : ℝ, (l : ℝ) ≤ S → S ≤ h → |pR c M q S| ≤ ρ) → EB c M q Φ V μ₀ H₀ h →
      EB c M q Φ V μ H l ∧ l ≤ h ∧ ∀ S : ℝ, (l : ℝ) ≤ S → S ≤ h → |Φ S - pT c M q S| ≤ dE ∧ |V S - pV c M q S| ≤ dV
  | [], _, _, _, _, h, _, _ => absurd rfl h
  | s :: r, h, μ₀, H₀, ok, _, hR, h0 => by
    rw [runOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨o1, o2, o3⟩, o4⟩ := ok
    have sl : s.l ≤ h := by
      simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at o1; exact o1.1.1
    have sm : (0 : ℝ) < s.μ := by
      simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at o1; exact_mod_cast o1.1.2.2.1
    have slR : (s.l : ℝ) ≤ h := by exact_mod_cast sl
    have T : l ≤ s.l → ∀ S : ℝ, (s.l : ℝ) ≤ S → S ≤ h → EB c M q Φ V s.μ s.H S := fun ls S h1 h2 =>
      step o1 hW hB hs hq hA hq1 (fun S a b => hR S ((by exact_mod_cast ls : (l : ℝ) ≤ s.l).trans a) b) h0 h1 h2
    have U : l ≤ s.l → ∀ S : ℝ, (s.l : ℝ) ≤ S → S ≤ h → |Φ S - pT c M q S| ≤ dE ∧ |V S - pV c M q S| ≤ dV := fun ls S h1 h2 =>
      (T ls S h1 h2).le sm (by exact_mod_cast e0) (by exact_mod_cast v0) (by exact_mod_cast o2) (by exact_mod_cast o3)
    cases r with
    | nil =>
      rw [runOK, decide_eq_true_eq] at o4
      obtain ⟨rfl, e2, e3⟩ := o4
      have := T le_rfl _ le_rfl slR
      rw [e2, e3] at this
      exact ⟨this, sl, U le_rfl⟩
    | cons s' r' =>
      have ls : l ≤ s.l := by
        have : ∀ (r : List St) (h μ₀ H₀ : ℚ), runOK qA qB ρ dE dV l μ H h μ₀ H₀ r = true → l ≤ h := by
          intro r
          induction r with
          | nil => intro h μ₀ H₀ k; rw [runOK, decide_eq_true_eq] at k; exact k.1.ge
          | cons s r ih =>
            intro h μ₀ H₀ k
            simp only [runOK, stepOK, Bool.and_eq_true, decide_eq_true_eq] at k
            exact (ih _ _ _ k.2).trans k.1.1.1.1
        exact this _ _ _ _ o4
      obtain ⟨i1, -, i3⟩ := run hW hB hs hq hA hq1 e0 v0 (s' :: r') s.l s.μ s.H o4 (List.cons_ne_nil _ _) (fun S a b => hR S a (b.trans slR))
        (T ls _ le_rfl slR)
      refine ⟨i1, ls.trans sl, fun S a b => ?_⟩
      rcases le_total S (s.l : ℝ) with k | k
      · exact i3 S a k
      · exact U ls S k b

/-- From one polynomial to another: they differ by at most `d` and `d'` at `S`. -/
theorem join {c c' : Cl} {M M' : List (List ℤ)} {q μ H H' S d d' τ : ℝ} {Φ V : ℝ → ℝ} (hτ : 0 < τ) (h : EB c M q Φ V μ H S)
    (h1 : |pT c M q S - pT c' M' q S| ≤ d) (h2 : |pV c M q S - pV c' M' q S| ≤ d')
    (hH : (1 + τ) * H + (1 + 1 / τ) * ((μ * d) ^ 2 + d' ^ 2) ≤ H') : EB c' M' q Φ V μ H' S := by
  rw [EB] at *
  have k : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + τ) * x ^ 2 + (1 + 1 / τ) * y ^ 2 := fun x y => by
    have : (1 + τ) * x ^ 2 + (1 + 1 / τ) * y ^ 2 - (x + y) ^ 2 = (τ * x - y) ^ 2 / τ := by field_simp; ring
    have : 0 ≤ (τ * x - y) ^ 2 / τ := by positivity
    linarith only [this, ‹(1 + τ) * x ^ 2 + (1 + 1 / τ) * y ^ 2 - (x + y) ^ 2 = (τ * x - y) ^ 2 / τ›]
  have a := k (μ * (Φ S - pT c M q S)) (μ * (pT c M q S - pT c' M' q S))
  have b := k (V S - pV c M q S) (pV c M q S - pV c' M' q S)
  have c1 : (μ * (pT c M q S - pT c' M' q S)) ^ 2 ≤ (μ * d) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [(abs_le.1 h1).1]) (abs_le.1 h1).2) (sq_nonneg _)
  have e : (pV c M q S - pV c' M' q S) ^ 2 ≤ d' ^ 2 := sq_le_sq' (by linarith only [(abs_le.1 h2).1]) (abs_le.1 h2).2
  have t : 0 ≤ 1 + 1 / τ := by positivity
  have c1 := mul_le_mul_of_nonneg_left c1 t
  have e := mul_le_mul_of_nonneg_left e t
  have g := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + τ)
  have r1 : μ * (Φ S - pT c' M' q S) = μ * (Φ S - pT c M q S) + μ * (pT c M q S - pT c' M' q S) := by ring
  have r2 : V S - pV c' M' q S = V S - pV c M q S + (pV c M q S - pV c' M' q S) := by ring
  rw [r1, r2]
  linarith only [a, b, c1, e, g, hH]

/-- A polynomial in one variable, as a column. -/
def col (p : List ℤ) : List (List ℤ) := p.map fun c => [c]

theorem col_ev (b : ℝ) : ∀ p : List ℤ, ev2 b 0 (col p) = ev1 b p
  | [] => rfl
  | c :: p => by
    have := col_ev b p
    rw [col] at this
    rw [col, List.map_cons, ev2, this]; simp [ev1]

/-- `|p| ≤ r` on `[0, 1]`. -/
def cOK (r : ℕ) (p : List ℤ) : Bool := bxOK 0 15 [2, 7, 13, 15] r (col p) 0 15

theorem cOK_spec {r : ℕ} {p : List ℤ} (h : cOK r p = true) {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) : |ev1 b p| ≤ r := by
  rw [← col_ev]
  exact bxOK_spec h (by norm_num) (by norm_num) b0 b1 (by norm_num) (by norm_num)

/-- The value at `a = 1`. -/
def sumR (M : List (List ℤ)) : List ℤ := M.foldr (fun r s => force (ad1 1 r s) fun x => x) []

theorem sumR_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (sumR M) = ev2 1 b M
  | [] => rfl
  | r :: M => by
    have := sumR_ev b M
    rw [sumR] at this
    rw [sumR, List.foldr_cons, force_eq, ad1_ev, this, ev2]; push_cast; ring

/-- The value at `a = 0`. -/
def hdR : List (List ℤ) → List ℤ
  | [] => []
  | r :: _ => r

theorem hdR_ev (b : ℝ) : ∀ M : List (List ℤ), ev1 b (hdR M) = ev2 0 b M
  | [] => rfl
  | r :: M => by rw [hdR, ev2]; ring

/-- From the cell `(c, M)` to `(c', M')` on its left. -/
def joinOK (K K' : ℕ) (c c' : Cl) (M M' : List (List ℤ)) : Bool :=
  decide (c.L = c'.L + c'.W ∧ c.A = c'.A ∧ c.B = c'.B ∧ 0 < c.W ∧ 0 < c'.W ∧ 0 < c.B) &&
    (cOK K (ad1 (-1) (hdR M) (sumR M')) && cOK K' (ad1 (-c.W) ((hdR (vM c M)).map (c'.W * ·)) (sumR (vM c' M'))))

theorem join_of {K K' : ℕ} {c c' : Cl} {M M' : List (List ℤ)} (h : joinOK K K' c c' M M' = true) {μ H H' τ l : ℚ} (hl : l = 81 / 200 * c.L)
    (ok : decide (0 < τ ∧ (1 + τ) * H + (1 + 1 / τ) * ((μ * (K / 2 ^ 54)) ^ 2 + (K' / (10692 * c.W * c'.W * 2 ^ 54)) ^ 2) ≤ H') = true)
    {q : ℝ} (q1 : (c.A : ℝ) / 132 ≤ q) (q2 : q ≤ (c.A + c.B) / 132) {Φ V : ℝ → ℝ} (hE : EB c M q Φ V μ H l) : EB c' M' q Φ V μ H' l := by
  obtain ⟨t0, ok⟩ := of_decide_eq_true ok
  rw [joinOK, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e1, e2, e3, w, w', B0⟩, x, y⟩ := h
  have wR : (0 : ℝ) < c.W := by exact_mod_cast w
  have wR' : (0 : ℝ) < c'.W := by exact_mod_cast w'
  have bb : bC c' q = bC c q := by rw [bC, bC, e2, e3]
  have hS : (l : ℝ) = 81 / 200 * c.L := by rw [hl]; push_cast; ring
  have i : c.In q l := ⟨w, B0, q1, q2, hS.ge, by rw [hS]; linarith only [wR]⟩
  obtain ⟨-, b0, b1⟩ := i.ab
  have a0 : aC c l = 0 := by rw [aC, hS]; ring
  have a1 : aC c' l = 1 := by
    rw [aC, hS, e1]; push_cast; field_simp; ring
  have x := cOK_spec x b0 b1
  have y := cOK_spec y b0 b1
  rw [ad1_ev, hdR_ev, sumR_ev] at x
  rw [ad1_ev, smul_ev, hdR_ev, sumR_ev] at y
  push_cast at x y
  refine join (τ := τ) (by exact_mod_cast t0) hE (d := K / 2 ^ 54) (d' := K' / (10692 * c.W * c'.W * 2 ^ 54)) ?_ ?_
    (by have := (Rat.cast_le (K := ℝ)).2 ok; push_cast at this; exact this)
  · rw [pT, pT, bb, a0, a1, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    convert x using 2; ring
  · rw [pV, pV, bb, a0, a1, show ∀ s t : ℝ, s / (10692 * c.W * 2 ^ 54) - t / (10692 * c'.W * 2 ^ 54) =
      (c'.W * s + -c.W * t) / (10692 * c.W * c'.W * 2 ^ 54) from fun s t => by field_simp; ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 10692 * c.W * c'.W * 2 ^ 54)]
    exact div_le_div_of_nonneg_right y (by positivity)

end Mathri.Special.BesselJV
