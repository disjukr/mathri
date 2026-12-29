/-
The form below the transition on a cell (`Ec`) `ω = (p/4000)·a`, `g = (A + B·b)/D`, `a`, `b` in `[0, 1]`: `W = Σ M_ij·a^i·b^j/(H·2^54)`, and `E W`
from the matrix `eN`. The residual over `K` is `resG` where `A > 0`, multiplied by `g`; in the cell from `g = 0` (`resZ`) `W = 1 + g·P`, whose
`E W` divides by `b`.
-/
module

public import Mathri.Special.BesselN.ExpFin
public import Mathri.Special.BesselJV.OscRes
public import Mathri.Special.BesselJV.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Mathri.Special.BesselN hiding along_of
open Mathri.Poly (deriv)

structure Ec where
  p : ℤ
  A : ℤ
  B : ℤ
  D : ℤ
  H : ℤ

/-- The row `i` of `B·E W`. -/
def erN (A B i : ℤ) (r : List ℤ) : List ℤ :=
  ad1 1 (r.map (-2 * i * B * ·)) (ad1 1 ((deriv r).map (3 * A * ·)) (0 :: (deriv r).map (3 * B * ·)))

/-- `B·E W`. -/
def eN (A B : ℤ) : ℤ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | i, r :: M => erN A B i r :: eN A B (i + 1) M

theorem eN_has {F G : ℝ → ℝ} {κ x : ℝ} {A B : ℤ} (hF : HasDerivAt F (κ * (-2 * B * F x)) x) (hG : HasDerivAt G (κ * (3 * (A + B * G x))) x) :
    ∀ (M : List (List ℤ)) (i : ℤ), HasDerivAt (fun x => ev2 (F x) (G x) M) (κ * (ev2 (F x) (G x) (eN A B i M) + 2 * i * B * ev2 (F x) (G x) M)) x
  | [], i => by simpa [ev2, eN] using hasDerivAt_const x (0 : ℝ)
  | r :: M, i => by
    have ih := eN_has hF hG M (i + 1)
    refine (((ev1_has r (G x)).comp x hG).add (hF.mul ih)).congr_deriv ?_
    rw [eN, ev2, ev2, erN, ad1_ev, ad1_ev, ev1, smul_ev, smul_ev, smul_ev]; push_cast; ring

/-- `a` and `b`. -/
noncomputable def ea (c : Ec) (n x : ℝ) : ℝ := 4000 / c.p * wE n x
noncomputable def eb (c : Ec) (n x : ℝ) : ℝ := (c.D * gE n x - c.A) / c.B

/-- `M` with the scale `s`. -/
noncomputable def eS (c : Ec) (s : ℝ) (M : List (List ℤ)) (n x : ℝ) : ℝ := ev2 (ea c n x) (eb c n x) M / (s * 2 ^ 54)

/-- `W`, `E W`, `E (E W)`. -/
noncomputable def eW (c : Ec) (M : List (List ℤ)) (n x : ℝ) : ℝ := eS c c.H M n x
noncomputable def eW₁ (c : Ec) (M : List (List ℤ)) (n x : ℝ) : ℝ := eS c (c.B * c.H) (eN c.A c.B 0 M) n x
noncomputable def eW₂ (c : Ec) (M : List (List ℤ)) (n x : ℝ) : ℝ := eS c (c.B * (c.B * c.H)) (eN c.A c.B 0 (eN c.A c.B 0 M)) n x

/-- A cell is well formed; `ω ≤ p/4000` on it for the orders `n ≥ 6`. -/
def Ec.ok (c : Ec) : Bool := decide (0 < c.p ∧ 0 ≤ c.A ∧ 0 < c.B ∧ 0 < c.D ∧ 0 < c.H ∧
  (4000 ≤ c.p ∨ (0 < c.A ∧ 4000 ^ 3 * c.D ^ 2 ≤ 36 * c.p ^ 3 * c.A ^ 2)))

theorem Ec.ok_spec {c : Ec} (h : c.ok = true) : (0 : ℝ) < c.p ∧ (0 : ℝ) ≤ c.A ∧ (0 : ℝ) < c.B ∧ (0 : ℝ) < c.D ∧ (0 : ℝ) < c.H := by
  rw [Ec.ok, decide_eq_true_eq] at h
  obtain ⟨a, b, c, d, e, -⟩ := h
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d, by exact_mod_cast e⟩

theorem eS_has {c : Ec} (hc : c.ok = true) (s : ℝ) (M : List (List ℤ)) {n x : ℝ} (hx : 0 < x) (h : x < n) :
    HasDerivAt (eS c s M n) (kE n x * eS c (c.B * s) (eN c.A c.B 0 M) n x / x) x := by
  obtain ⟨p, A, B, D, H⟩ := Ec.ok_spec hc
  have a : HasDerivAt (ea c n) (kE n x / (x * c.B) * (-2 * c.B * ea c n x)) x := by
    refine ((wE_has hx h).const_mul (4000 / c.p : ℝ)).congr_deriv ?_
    rw [ea]; field_simp
  have b : HasDerivAt (eb c n) (kE n x / (x * c.B) * (3 * (c.A + c.B * eb c n x))) x := by
    refine (((gE_has hx h).const_mul (c.D : ℝ)).sub_const (c.A : ℝ)).div_const _ |>.congr_deriv ?_
    rw [eb]; field_simp; ring
  refine ((eN_has a b M 0).div_const (s * 2 ^ 54)).congr_deriv ?_
  rw [eS]
  rcases eq_or_ne s 0 with rfl | s0
  · simp
  · push_cast; field_simp; ring

/-! ## A point of a cell -/

structure InE (c : Ec) (n x : ℝ) : Prop where
  a1 : 4000 * wE n x ≤ c.p
  b0 : (c.A : ℝ) / c.D ≤ gE n x
  b1 : gE n x ≤ (c.A + c.B) / c.D

theorem inE_of {c : Ec} (hc : c.ok = true) {n x : ℝ} (hn : 6 ≤ n) (hx : 0 < x) (h1 : x < n) (b0 : (c.A : ℝ) / c.D ≤ gE n x)
    (b1 : gE n x ≤ (c.A + c.B) / c.D) : InE c n x := by
  refine ⟨?_, b0, b1⟩
  obtain ⟨p0, A0, B0, D0, -⟩ := Ec.ok_spec hc
  rw [Ec.ok, decide_eq_true_eq] at hc
  obtain ⟨-, -, -, -, -, h | ⟨hk, h⟩⟩ := hc
  · have : (4000 : ℝ) ≤ c.p := by exact_mod_cast h
    linarith only [this, wE_lt hx h1]
  by_contra k
  have k := not_le.1 k
  have w0 := wE_pos hx h1; have g0 := gE_pos hx h1; have r0 := rE_pos hx h1
  have A0 : (0 : ℝ) < c.A := by exact_mod_cast hk
  have h : 4000 ^ 3 * (c.D : ℝ) ^ 2 ≤ 36 * c.p ^ 3 * c.A ^ 2 := by exact_mod_cast h
  have e : wE n x ^ 3 * gE n x ^ 2 * n ^ 2 = 1 := by
    have a : gE n x * rE n x ^ 3 = n ^ 2 := by rw [gE]; field_simp
    calc _ = (wE n x * gE n x * rE n x) ^ 3 := by rw [← a]; ring
      _ = 1 := by rw [wgr hx h1, one_pow]
  rw [div_le_iff₀ D0] at b0
  have a1 := pow_lt_pow_left₀ k p0.le (by norm_num : 3 ≠ 0)
  have a2 := pow_le_pow_left₀ A0.le b0 2
  have a3 := pow_le_pow_left₀ (by norm_num) hn 2
  have a4 := mul_lt_mul a1 a2 (by positivity) (by positivity)
  have a5 := mul_lt_mul_of_pos_right a4 (by positivity : (0 : ℝ) < n ^ 2)
  have a6 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ (c.p : ℝ) ^ 3 * c.A ^ 2)
  have a7 : (4000 * wE n x) ^ 3 * (gE n x * c.D) ^ 2 * n ^ 2 = 4000 ^ 3 * c.D ^ 2 := by linear_combination 4000 ^ 3 * (c.D : ℝ) ^ 2 * e
  rw [a7] at a5
  linarith only [a5, a6, h]

theorem InE.ab {c : Ec} (hc : c.ok = true) {n x : ℝ} (h : InE c n x) (hx : 0 < x) (hn : x < n) :
    (0 ≤ ea c n x ∧ ea c n x ≤ 1) ∧ 0 ≤ eb c n x ∧ eb c n x ≤ 1 := by
  obtain ⟨p0, A0, B0, D0, -⟩ := Ec.ok_spec hc
  have w0 := wE_pos hx hn
  obtain ⟨a, b, d⟩ := h
  rw [div_le_iff₀ D0] at b
  rw [le_div_iff₀ D0] at d
  rw [ea, eb, div_mul_eq_mul_div, div_le_one p0, div_le_one B0]
  exact ⟨⟨by positivity, a⟩, div_nonneg (by linarith only [b]) B0.le, by linarith only [d]⟩

/-! ## The residual -/

/-- The part of the residual without `σ`. -/
def rX (c : Ec) (M M₁ M₂ : List (List ℤ)) : List (List ℤ) :=
  force2 (mAB 16000 (-4 * c.p) 0 0 M₂) fun X => force2 (mAB (48000 * c.B) (-4 * c.p * c.B) 0 0 M₁) fun Y =>
    force2 (mAB (20000 * c.B ^ 2) (-c.p * c.B ^ 2) 0 0 M) fun Z => force2 (ad2 1 X Y) fun S => force2 (ad2 1 S Z) fun S => S

theorem rX_ev (c : Ec) (M M₁ M₂ : List (List ℤ)) (a b : ℝ) : ev2 a b (rX c M M₁ M₂) =
    (16000 - 4 * c.p * a) * ev2 a b M₂ + c.B * (48000 - 4 * c.p * a) * ev2 a b M₁ + c.B ^ 2 * (20000 - c.p * a) * ev2 a b M := by
  simp only [rX, force2_eq, ad2_ev, mAB_ev]; push_cast; ring

/-- `16000·B²·H·2^54·D·g` times the residual. -/
def resG (m : ℕ) (c : Ec) (σ : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (eN c.A c.B 0 M) fun M₁ => force2 (eN c.A c.B 0 M₁) fun M₂ => force2 (rX c M M₁ M₂) fun X =>
    force2 (mB c.A c.B X) fun X => force2 (ad2 (-(32000 * σ * c.D * c.B)) X M₁) fun R => R.map (pad m)

/-- `16000·B²·H·2^54` times the residual, in the cell from `g = 0`. -/
def resZ (m : ℕ) (c : Ec) (σ : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  force2 (eN c.A c.B 0 M) fun M₁ => force2 (eN c.A c.B 0 M₁) fun M₂ => force2 (rX c M M₁ M₂) fun X =>
    force2 (ad2 (-(32000 * σ * c.D)) X (M₁.map List.tail)) fun R => R.map (pad m)

/-- `E W` divides by `b`. -/
def hd0OK (c : Ec) (M : List (List ℤ)) : Bool := decide (c.A = 0) && (eN c.A c.B 0 M).all fun r => decide (r.headD 0 = 0)

private theorem tail_ev (a b : ℝ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.headD 0 = 0) → ev2 a b M = b * ev2 a b (M.map List.tail)
  | [], _ => by simp [ev2]
  | r :: M, h => by
    have ih := tail_ev a b M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h0 := h r List.mem_cons_self
    rw [List.map_cons, ev2, ev2, ih]
    cases r with
    | nil => simp [ev1]; ring
    | cons c r =>
      obtain rfl : c = 0 := h0
      rw [ev1, List.tail_cons]; push_cast; ring

private theorem res_id {c : Ec} (hc : c.ok = true) (σ : ℤ) (M : List (List ℤ)) {n x : ℝ} (hx : 0 < x) (hn : x < n) :
    16000 * c.B ^ 2 * c.H * 2 ^ 54 * resE σ (wE n x) (gE n x) (eW c M n x) (eW₁ c M n x) (eW₂ c M n x) =
      ev2 (ea c n x) (eb c n x) (rX c M (eN c.A c.B 0 M) (eN c.A c.B 0 (eN c.A c.B 0 M))) -
        32000 * σ * c.B / gE n x * ev2 (ea c n x) (eb c n x) (eN c.A c.B 0 M) := by
  obtain ⟨p0, A0, B0, D0, H0⟩ := Ec.ok_spec hc
  have g0 := gE_pos hx hn
  have w : wE n x = c.p / 4000 * ea c n x := by rw [ea]; field_simp
  rw [rX_ev, resE, eW, eW₁, eW₂, eS, eS, eS, w]
  field_simp; ring

theorem resG_le {m r : ℕ} {c : Ec} (hc : c.ok = true) (hA : 0 < c.A) {σ : ℤ} {M : List (List ℤ)} (h : Strip r (resG m c σ M) 0 15) {n x : ℝ}
    (hx : 0 < x) (hn : x < n) (i : InE c n x) :
    |resE σ (wE n x) (gE n x) (eW c M n x) (eW₁ c M n x) (eW₂ c M n x)| ≤ r / (16000 * c.B ^ 2 * c.H * 2 ^ 54 * c.A) := by
  obtain ⟨p0, -, B0, D0, H0⟩ := Ec.ok_spec hc
  have A0 : (0 : ℝ) < c.A := by exact_mod_cast hA
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := i.ab hc hx hn
  have g0 := gE_pos hx hn
  have gA := (div_le_iff₀ D0).1 i.b0
  have h := h _ (eb c n x) a0 a1 (by push_cast; linarith only [b0]) (by push_cast; linarith only [b1])
  simp only [resG, force2_eq, pad2_ev, ad2_ev, mB_ev] at h
  have g : (c.A : ℝ) + c.B * eb c n x = gE n x * c.D := by rw [eb]; field_simp; ring
  have e := res_id hc σ M hx hn
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  rw [g]
  have k : gE n x * c.D * ev2 (ea c n x) (eb c n x) (rX c M (eN c.A c.B 0 M) (eN c.A c.B 0 (eN c.A c.B 0 M))) +
      ((-(32000 * σ * c.D * c.B) : ℤ) : ℝ) * ev2 (ea c n x) (eb c n x) (eN c.A c.B 0 M) = gE n x * c.D * (16000 * c.B ^ 2 * c.H * 2 ^ 54 *
        resE σ (wE n x) (gE n x) (eW c M n x) (eW₁ c M n x) (eW₂ c M n x)) := by
    rw [e]; push_cast; field_simp; ring
  rw [k, abs_mul, abs_mul (16000 * (c.B : ℝ) ^ 2 * c.H * 2 ^ 54), abs_of_pos (by positivity : 0 < gE n x * c.D),
    abs_of_pos (by positivity : 0 < 16000 * (c.B : ℝ) ^ 2 * c.H * 2 ^ 54)]
  have := mul_le_mul_of_nonneg_right gA (by positivity : 0 ≤ 16000 * (c.B : ℝ) ^ 2 * c.H * 2 ^ 54 *
    |resE σ (wE n x) (gE n x) (eW c M n x) (eW₁ c M n x) (eW₂ c M n x)|)
  linarith only [this]

theorem resZ_le {m r : ℕ} {c : Ec} (hc : c.ok = true) {σ : ℤ} {M : List (List ℤ)} (h0 : hd0OK c M = true) (h : Strip r (resZ m c σ M) 0 15) {n x : ℝ}
    (hx : 0 < x) (hn : x < n) (i : InE c n x) :
    |resE σ (wE n x) (gE n x) (eW c M n x) (eW₁ c M n x) (eW₂ c M n x)| ≤ r / (16000 * c.B ^ 2 * c.H * 2 ^ 54) := by
  obtain ⟨p0, -, B0, D0, H0⟩ := Ec.ok_spec hc
  rw [hd0OK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨A0, h0⟩ := h0
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := i.ab hc hx hn
  have g0 := gE_pos hx hn
  have h := h _ (eb c n x) a0 a1 (by push_cast; linarith only [b0]) (by push_cast; linarith only [b1])
  simp only [resZ, force2_eq, pad2_ev, ad2_ev] at h
  have g : (c.B : ℝ) * eb c n x = gE n x * c.D := by rw [eb, A0]; push_cast; field_simp; ring
  have e := res_id hc σ M hx hn
  have t := tail_ev (ea c n x) (eb c n x) (eN c.A c.B 0 M) fun r hr => of_decide_eq_true (List.all_eq_true.1 h0 r hr)
  have t2 : 32000 * σ * c.B / gE n x * ev2 (ea c n x) (eb c n x) (eN c.A c.B 0 M) =
      32000 * σ * c.D * ev2 (ea c n x) (eb c n x) ((eN c.A c.B 0 M).map List.tail) := by
    rw [t, div_mul_eq_mul_div, div_eq_iff g0.ne']
    linear_combination 32000 * σ * ev2 (ea c n x) (eb c n x) ((eN c.A c.B 0 M).map List.tail) * g
  rw [t2] at e
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (by positivity : 0 < 16000 * (c.B : ℝ) ^ 2 * c.H * 2 ^ 54), ← abs_mul, e]
  convert h using 2; push_cast; ring

/-! ## Bounds of `W` and `E W` -/

/-- `|M - z| ≤ r` and `|E W| ≤ r₁`, in the scale of the matrices. -/
structure Sz (c : Ec) (M : List (List ℤ)) (z : ℤ) (r r₁ : ℕ) : Prop where
  w : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |ev2 a b M - z| ≤ r
  d : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |ev2 a b (eN c.A c.B 0 M)| ≤ r₁

theorem sz_of {m r r₁ : ℕ} {c : Ec} {M : List (List ℤ)} {z : ℤ} (h : bxOK m 1 [1] r ((ad2 1 [[-z]] M).map (pad (m + 1))) 0 1 = true)
    (h' : bxOK m 1 [1] r₁ ((eN c.A c.B 0 M).map (pad (m + 1))) 0 1 = true) : Sz c M z r r₁ := by
  constructor <;> intro a b a0 a1 b0 b1
  · have := bxOK_spec h (by norm_num) (by norm_num) a0 a1 (by push_cast; linarith only [b0]) (by push_cast; linarith only [b1])
    rw [pad2_ev, ad2_ev] at this
    simp only [ev2, ev1] at this
    push_cast at this
    convert this using 2; ring
  · have := bxOK_spec h' (by norm_num) (by norm_num) a0 a1 (by push_cast; linarith only [b0]) (by push_cast; linarith only [b1])
    rwa [pad2_ev] at this

theorem Sz.le {c : Ec} (hc : c.ok = true) {M : List (List ℤ)} {z : ℤ} {r r₁ : ℕ} (h : Sz c M z r r₁) {n x : ℝ} (hx : 0 < x) (hn : x < n) (i : InE c n x) :
    ((z - r) / (c.H * 2 ^ 54) ≤ eW c M n x ∧ eW c M n x ≤ (z + r) / (c.H * 2 ^ 54)) ∧ |eW₁ c M n x| ≤ r₁ / (c.B * c.H * 2 ^ 54) := by
  obtain ⟨p0, A0, B0, D0, H0⟩ := Ec.ok_spec hc
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := i.ab hc hx hn
  have a := abs_le.1 (h.w _ _ a0 a1 b0 b1)
  have b := h.d _ _ a0 a1 b0 b1
  rw [eW, eW₁, eS, eS, abs_div, abs_of_pos (by positivity : 0 < (c.B : ℝ) * c.H * 2 ^ 54)]
  exact ⟨⟨div_le_div_of_nonneg_right (by linarith only [a.1]) (by positivity), div_le_div_of_nonneg_right (by linarith only [a.2]) (by positivity)⟩,
    div_le_div_of_nonneg_right b (by positivity)⟩

/-! ## The cell as an `Along` -/

theorem along_of {n : ℝ} (hn : 6 ≤ n) {y d : ℝ → ℝ} (hy : ∀ x, 0 < x → HasDerivAt y (d x / x) x)
    (hd : ∀ x, 0 < x → HasDerivAt d ((n ^ 2 - x ^ 2) * y x / x) x) {c : Ec} (hc : c.ok = true) {σ : ℤ} (hσ : σ ^ 2 = 1) {M : List (List ℤ)}
    {z : ℤ} {r r₁ : ℕ} (hz : Sz c M z r r₁) (hr : (r : ℤ) < z) {K : ℝ}
    (hR : ∀ x, 0 < x → x < n → InE c n x → |resE σ (wE n x) (gE n x) (eW c M n x) (eW₁ c M n x) (eW₂ c M n x)| ≤ K)
    {I : ℝ → Prop} {e : ℝ} (he : e < n) (hI : ∀ x, I x → 0 < x)
    (hC : ∀ x, I x → x ≤ e → (c.A : ℝ) / c.D ≤ gE n x ∧ gE n x ≤ (c.A + c.B) / c.D) :
    Along σ n e K y d (eW c M n) (eW₁ c M n) (eW₂ c M n) I where
  l0 := hI
  en := he
  sq := by exact_mod_cast hσ
  hy := fun x a _ => hy x (hI x a)
  hd := fun x a b => (hd x (hI x a)).congr_deriv (by rw [rE_sq (hI x a) (b.trans_lt he)])
  h1 := fun x a b => eS_has hc _ M (hI x a) (b.trans_lt he)
  h2 := fun x a b => eS_has hc _ _ (hI x a) (b.trans_lt he)
  hW := fun x a b => by
    have xn := b.trans_lt he
    have i := inE_of hc hn (hI x a) xn (hC x a b).1 (hC x a b).2
    have := (hz.le hc (hI x a) xn i).1.1
    have l : (0 : ℝ) < z - r := by exact_mod_cast sub_pos.2 hr
    obtain ⟨-, -, -, -, H0⟩ := Ec.ok_spec hc
    exact lt_of_lt_of_le (by positivity) this
  hR := fun x a b => hR x (hI x a) (b.trans_lt he) (inE_of hc hn (hI x a) (b.trans_lt he) (hC x a b).1 (hC x a b).2)

/-! ## From a cell to the next -/

/-- `|M'/h' - M/h|` at the common edge, `b = 0` of `(c', M')`, `b = 1` of `(c, M)`; `p' ≤ p`. -/
def jeOK (K : ℕ) (c c' : Ec) (h h' : ℤ) (M M' : List (List ℤ)) : Bool :=
  decide (c'.p ≤ c.p ∧ c'.A * c.D = (c.A + c.B) * c'.D ∧ 0 < h ∧ 0 < h') &&
    cOK K (ad1 (-h') ((hd0 M').map (h * c.p ^ M.length * ·)) (scl c'.p c.p (rs1 M)))

theorem jeOK_spec {K : ℕ} {c c' : Ec} (hc : c.ok = true) (hc' : c'.ok = true) {h h' : ℤ} {M M' : List (List ℤ)} (k : jeOK K c c' h h' M M' = true)
    {n x : ℝ} (hx : 0 < x) (hn : x < n) (hg : gE n x = (c.A + c.B) / c.D) (hw : 4000 * wE n x ≤ c'.p) :
    |eS c' h' M' n x - eS c h M n x| ≤ K / (h * h' * c.p ^ M.length * 2 ^ 54) := by
  obtain ⟨p0, A0, B0, D0, -⟩ := Ec.ok_spec hc
  obtain ⟨p0', A0', B0', D0', -⟩ := Ec.ok_spec hc'
  rw [jeOK, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨-, eA, h0, h0'⟩, k⟩ := k
  have eA : (c'.A : ℝ) * c.D = (c.A + c.B) * c'.D := by exact_mod_cast eA
  have h0 : (0 : ℝ) < h := by exact_mod_cast h0
  have h0' : (0 : ℝ) < h' := by exact_mod_cast h0'
  have w0 := wE_pos hx hn
  have a1 : ea c' n x ≤ 1 := by rw [ea, div_mul_eq_mul_div, div_le_one p0']; exact hw
  have a0 : 0 ≤ ea c' n x := by rw [ea]; positivity
  have L := cOK_spec k a0 a1
  have e1 : eb c' n x = 0 := by rw [eb, hg]; field_simp; linear_combination -eA
  have e2 : eb c n x = 1 := by rw [eb, hg]; field_simp; ring
  have e3 : (c.p : ℝ) * ea c n x = c'.p * ea c' n x := by rw [ea, ea]; field_simp
  rw [ad1_ev, smul_ev, hd0_ev, scl_ev e3, rs1_ev, rs1, List.length_map] at L
  rw [eS, eS, e1, e2]
  have pp : 0 < (h : ℝ) * h' * c.p ^ M.length * 2 ^ 54 := by positivity
  rw [le_div_iff₀ pp, ← abs_of_pos pp, ← abs_mul]
  convert L using 2; push_cast; field_simp; ring

end Mathri.Special.BesselJV
