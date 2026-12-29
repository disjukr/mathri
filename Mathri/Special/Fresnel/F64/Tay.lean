/-
What the rows of the binary64 `fresnel_s` and `fresnel_c` are checked against (docs/fresnel.md): around `c = a/2^t`
Taylor polynomials of `S` and `C` with integer coefficients (`tayOK`, `tayOK_spec`). Their derivatives `A`, `B` nearly
satisfy the equations of `sin θ`, `cos θ`, `θ = πx²/2`:

    A' = πx·B,   B' = -πx·A,

so `A` and `B` stay near `sin θ` and `cos θ` as they are at `c` (`osc`); the values at `c` are those of
`Mathri.Special.Fresnel.frOK`.
-/
module

public import Mathri.Special.Fresnel.Encl
public import Mathri.Special.F64.TayRow
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open _root_.Real Mathri.Real Mathri.Special.F64 Mathri.Poly

/-- **Two functions that nearly satisfy the equations of `sin θ` and `cos θ`** along `[c, c + z]`. -/
theorem osc {A B A' B' : ℝ → ℝ} {c z ε δ : ℝ} (hA : ∀ w, HasDerivAt A (A' w) w) (hB : ∀ w, HasDerivAt B (B' w) w)
    (h1 : ∀ w, |w| ≤ |z| → |A' w - π * (c + w) * B w| ≤ ε) (h2 : ∀ w, |w| ≤ |z| → |B' w + π * (c + w) * A w| ≤ ε)
    (i1 : |A 0 - sin (π / 2 * c ^ 2)| ≤ δ) (i2 : |B 0 - cos (π / 2 * c ^ 2)| ≤ δ) :
    |A z - sin (π / 2 * (c + z) ^ 2)| ≤ 4 * δ + 4 * ε * |z| ∧ |B z - cos (π / 2 * (c + z) ^ 2)| ≤ 4 * δ + 4 * ε * |z| := by
  have two : ∀ {p q s t e : ℝ}, |p| ≤ e → |q| ≤ e → |s| ≤ 1 → |t| ≤ 1 → |p * s + q * t| ≤ 2 * e := by
    intro p q s t e hp hq hs ht
    have a := abs_add_le (p * s) (q * t)
    rw [abs_mul, abs_mul] at a
    have b := mul_le_mul hp hs (abs_nonneg _) ((abs_nonneg _).trans hp)
    have c := mul_le_mul hq ht (abs_nonneg _) ((abs_nonneg _).trans hq)
    linarith only [a, b, c]
  have ns : ∀ y : ℝ, |-sin y| ≤ 1 := fun y => by rw [abs_neg]; exact abs_sin_le_one y
  set θ : ℝ → ℝ := fun w => π / 2 * (c + w) ^ 2 with hθ
  have dθ : ∀ w, HasDerivAt θ (π * (c + w)) w := fun w => by
    refine ((((hasDerivAt_id w).const_add c).pow 2).const_mul (π / 2)).congr_deriv ?_
    simp; ring
  have dU : ∀ w, HasDerivAt (fun w => A w * cos (θ w) - B w * sin (θ w))
      ((A' w - π * (c + w) * B w) * cos (θ w) + (B' w + π * (c + w) * A w) * -sin (θ w)) w := fun w =>
    (((hA w).mul (dθ w).cos).sub ((hB w).mul (dθ w).sin)).congr_deriv (by ring)
  have dV : ∀ w, HasDerivAt (fun w => A w * sin (θ w) + B w * cos (θ w))
      ((A' w - π * (c + w) * B w) * sin (θ w) + (B' w + π * (c + w) * A w) * cos (θ w)) w := fun w =>
    (((hA w).mul (dθ w).sin).add ((hB w).mul (dθ w).cos)).congr_deriv (by ring)
  have mv : ∀ {f f' : ℝ → ℝ}, (∀ w, HasDerivAt f (f' w) w) → (∀ w, |w| ≤ |z| → |f' w| ≤ 2 * ε) → |f z - f 0| ≤ 2 * ε * |z| := by
    intro f f' hf hb
    have := (convex_Icc (-|z|) |z|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * ε) (fun w _ => (hf w).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs]; exact hb w (abs_le.2 hw)) (x := 0) (y := z) ⟨neg_nonpos.2 (abs_nonneg z), abs_nonneg z⟩
      (abs_le.1 le_rfl)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at this
  have mU := mv dU fun w hw => two (h1 w hw) (h2 w hw) (abs_cos_le_one _) (ns _)
  have mV := mv dV fun w hw => two (h1 w hw) (h2 w hw) (abs_sin_le_one _) (abs_cos_le_one _)
  have θ0 : θ 0 = π / 2 * c ^ 2 := by simp [hθ]
  have pz := sin_sq_add_cos_sq (π / 2 * c ^ 2)
  have U0 : |A 0 * cos (θ 0) - B 0 * sin (θ 0)| ≤ 2 * δ := by
    rw [θ0, show A 0 * cos (π / 2 * c ^ 2) - B 0 * sin (π / 2 * c ^ 2) = (A 0 - sin (π / 2 * c ^ 2)) * cos (π / 2 * c ^ 2) +
      (B 0 - cos (π / 2 * c ^ 2)) * -sin (π / 2 * c ^ 2) by ring]
    exact two i1 i2 (abs_cos_le_one _) (ns _)
  have V0 : |A 0 * sin (θ 0) + B 0 * cos (θ 0) - 1| ≤ 2 * δ := by
    rw [θ0, show A 0 * sin (π / 2 * c ^ 2) + B 0 * cos (π / 2 * c ^ 2) - 1 = (A 0 - sin (π / 2 * c ^ 2)) * sin (π / 2 * c ^ 2) +
      (B 0 - cos (π / 2 * c ^ 2)) * cos (π / 2 * c ^ 2) by linear_combination pz]
    exact two i1 i2 (abs_sin_le_one _) (abs_cos_le_one _)
  have Uz : |A z * cos (θ z) - B z * sin (θ z)| ≤ 2 * δ + 2 * ε * |z| := by
    have := abs_sub_abs_le_abs_sub (A z * cos (θ z) - B z * sin (θ z)) (A 0 * cos (θ 0) - B 0 * sin (θ 0))
    linarith only [this, mU, U0]
  have Vz : |A z * sin (θ z) + B z * cos (θ z) - 1| ≤ 2 * δ + 2 * ε * |z| := by
    have := abs_sub_le (A z * sin (θ z) + B z * cos (θ z)) (A 0 * sin (θ 0) + B 0 * cos (θ 0)) 1
    linarith only [this, mV, V0]
  have pq := sin_sq_add_cos_sq (θ z)
  constructor
  · have := two Uz Vz (abs_cos_le_one (θ z)) (abs_sin_le_one (θ z))
    rw [show A z - sin (π / 2 * (c + z) ^ 2) = (A z * cos (θ z) - B z * sin (θ z)) * cos (θ z) +
      (A z * sin (θ z) + B z * cos (θ z) - 1) * sin (θ z) by linear_combination (-A z) * pq]
    linarith only [this]
  · have := two Uz Vz (ns (θ z)) (abs_cos_le_one (θ z))
    rw [show B z - cos (π / 2 * (c + z) ^ 2) = (A z * cos (θ z) - B z * sin (θ z)) * -sin (θ z) +
      (A z * sin (θ z) + B z * cos (θ z) - 1) * cos (θ z) by linear_combination (-B z) * pq]
    linarith only [this]

/-! ## The check -/

/-- `π·2^100`, rounded. -/
def piZ : ℤ := 3982441812995697363688351113952

/-- What the check of the Taylor polynomials around `a/2^t` is given: `|z| ≤ 2^-q`, `m` terms of the series, in units of
`2^-F`, and `2^120` times `sin (πc²/2)` and `cos (πc²/2)`. -/
structure TayC where
  t : ℕ
  a : ℕ
  q : ℕ
  F : ℕ
  m : ℕ
  ys : ℤ
  yc : ℤ

/-- The center. -/
def TayC.c (D : TayC) : ℚ := D.a / 2 ^ D.t

/-- `2^(200+t)` times `A'(z) - σ·π(c + z)·B(z)`, `A = P'/2^100`, `B = Q'/2^100` for the polynomials `P`, `Q` with the
coefficients `0 :: S`, `0 :: S'`. -/
def resid (D : TayC) (σ : ℤ) (S S' : List ℤ) : List ℤ :=
  add (smul (2 ^ (100 + D.t)) (deriv (deriv (0 :: S))))
    (add (smul (-(σ * piZ * D.a)) (deriv (0 :: S'))) (0 :: smul (-(σ * piZ * 2 ^ D.t)) (deriv (0 :: S'))))

/-- The check of the Taylor polynomials of the rows `C` of `S` and `C'` of `C`. -/
def tayOK (D : TayC) (C C' : TayRow.RowC) : Bool :=
  decide (C'.s = C.s ∧ C'.u = C.u ∧ C'.v = C.v ∧ C'.b = C.b) && decide (1 ≤ D.q ∧ C.b * 2 ^ D.q ≤ 2 ^ C.s ∧ D.a ≤ 8 * 2 ^ D.t) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) &&
    Nat.ble (LogRow.ab D.q (deriv (0 :: C.S))) (2 ^ 101) && Nat.ble (LogRow.ab D.q (deriv (0 :: C'.S))) (2 ^ 101) &&
    Nat.ble (LogRow.ab D.q (resid D 1 C.S C'.S)) (2 ^ (130 + D.t)) &&
    Nat.ble (LogRow.ab D.q (resid D (-1) C'.S C.S)) (2 ^ (130 + D.t)) &&
    decide (|((deriv (0 :: C.S)).headD 0 : ℚ) / 2 ^ 100 - D.ys / 2 ^ 120| ≤ 1 / 2 ^ 90) &&
    decide (|((deriv (0 :: C'.S)).headD 0 : ℚ) / 2 ^ 100 - D.yc / 2 ^ 120| ≤ 1 / 2 ^ 90) &&
    frOK D.F D.m D.a D.t (C.y / 2 ^ 120) (C'.y / 2 ^ 120) (D.ys / 2 ^ 120) (D.yc / 2 ^ 120) (1 / 2 ^ 107)

private theorem piZ_near : |π - piZ / 2 ^ 100| ≤ 1 / 2 ^ 99 := by
  have a := piLo270_lt
  have b := lt_piHi270
  have c1 : (((piZ : ℚ) / 2 ^ 100 - 1 / 2 ^ 99 : ℚ) : ℝ) ≤ (piLo270 : ℝ) := Rat.cast_le.2 (by decide +kernel)
  have c2 : (piHi270 : ℝ) ≤ (((piZ : ℚ) / 2 ^ 100 + 1 / 2 ^ 99 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  push_cast at c1 c2
  rw [abs_le]; constructor <;> linarith only [a, b, c1, c2]

/-- A residual with `π` in the place of `piZ`. -/
private theorem resid_le {D : TayC} {S S' : List ℤ} {σ : ℤ} (hσ : |(σ : ℝ)| = 1) {w : ℝ} (hw : |w| ≤ 1 / 2 ^ D.q) (hw1 : |w| ≤ 1 / 2)
    (ha : D.a ≤ 8 * 2 ^ D.t) (hB : LogRow.ab D.q (deriv (0 :: S')) ≤ 2 ^ 101)
    (hR : LogRow.ab D.q (resid D σ S S') ≤ 2 ^ (130 + D.t)) :
    |ev (deriv (deriv (0 :: S))) w / 2 ^ 100 - σ * (π * ((D.c : ℝ) + w) * (ev (deriv (0 :: S')) w / 2 ^ 100))| ≤ 1 / 2 ^ 69 := by
  have k1 := (LogRow.ab_spec hw (resid D σ S S')).trans ((Nat.cast_le (α := ℝ)).2 hR)
  have k2 := (LogRow.ab_spec hw (deriv (0 :: S'))).trans ((Nat.cast_le (α := ℝ)).2 hB)
  have eR : ev (resid D σ S S') w / (2 ^ 200 * 2 ^ D.t) = ev (deriv (deriv (0 :: S))) w / 2 ^ 100 -
      σ * ((piZ / 2 ^ 100) * ((D.c : ℝ) + w) * (ev (deriv (0 :: S')) w / 2 ^ 100)) := by
    unfold resid TayC.c
    rw [ev_add, ev_add, ev_smul, ev_smul, ev, ev_smul]; push_cast
    rw [pow_add]; field_simp; ring
  have k3 : |ev (resid D σ S S') w / (2 ^ 200 * 2 ^ D.t)| ≤ 1 / 2 ^ 70 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200 * 2 ^ D.t), div_le_iff₀ (by positivity)]
    refine k1.trans (le_of_eq ?_)
    push_cast; rw [pow_add]; field_simp
  rw [eR] at k3
  have hc : |(D.c : ℝ) + w| ≤ 9 := by
    have c0 : (0 : ℝ) ≤ D.c := by unfold TayC.c; push_cast; positivity
    have c8 : (D.c : ℝ) ≤ 8 := by
      unfold TayC.c; push_cast; rw [div_le_iff₀ (by positivity)]; exact_mod_cast ha
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg c0]; linarith only [c8, hw1]
  have hb : |ev (deriv (0 :: S')) w / 2 ^ 100| ≤ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100), div_le_iff₀ (by positivity)]
    refine k2.trans ?_; push_cast; norm_num
  set b := ev (deriv (0 :: S')) w / 2 ^ 100
  set c := (D.c : ℝ) + w
  have k4 : |(π - piZ / 2 ^ 100) * c * b| ≤ 1 / 2 ^ 99 * 9 * 2 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul piZ_near hc (abs_nonneg _) (by positivity)) hb (abs_nonneg _) (by positivity)
  rw [show ev (deriv (deriv (0 :: S))) w / 2 ^ 100 - σ * (π * c * b) =
    (ev (deriv (deriv (0 :: S))) w / 2 ^ 100 - σ * (piZ / 2 ^ 100 * c * b)) - σ * ((π - piZ / 2 ^ 100) * c * b) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (σ : ℝ), hσ, one_mul]
  refine (add_le_add k3 k4).trans (by norm_num)

private theorem ev_zero (S : List ℤ) : ev S 0 = (S.headD 0 : ℤ) := by cases S <;> simp [ev]

/-- **The Taylor polynomials** of `S` and `C` around `c`. -/
theorem tayOK_spec {D : TayC} {C C' : TayRow.RowC} (h : tayOK D C C' = true) :
    TayRow.Tay fresnelS D.c C ∧ TayRow.Tay fresnelC D.c C' := by
  simp only [tayOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨es, eu, ev', -⟩, ⟨hq1, hq, ha⟩⟩, b1⟩, b2⟩, a1⟩, a2⟩, r1⟩, r2⟩, y1⟩, y2⟩, hf⟩ := h
  have a1 := Nat.le_of_ble_eq_true a1
  have a2 := Nat.le_of_ble_eq_true a2
  have r1 := Nat.le_of_ble_eq_true r1
  have r2 := Nat.le_of_ble_eq_true r2
  obtain ⟨f1, f2, f3, f4⟩ := frOK_spec hf
  have ec : (D.c : ℝ) = (D.a : ℝ) / 2 ^ D.t := by unfold TayC.c; push_cast; rfl
  rw [← ec] at f1 f2 f3 f4
  push_cast at f1 f2 f3 f4
  have y1' := (Rat.cast_le (K := ℝ)).2 y1
  have y2' := (Rat.cast_le (K := ℝ)).2 y2
  push_cast at y1' y2'
  have i1 : |ev (deriv (0 :: C.S)) 0 / 2 ^ 100 - sin (π / 2 * (D.c : ℝ) ^ 2)| ≤ 1 / 2 ^ 89 := by
    rw [ev_zero]
    have := abs_sub_le (((deriv (0 :: C.S)).headD 0 : ℤ) / 2 ^ 100 : ℝ) (D.ys / 2 ^ 120) (sin (π / 2 * (D.c : ℝ) ^ 2))
    rw [abs_sub_comm ((D.ys : ℝ) / 2 ^ 120)] at this
    norm_num at this y1' f3 ⊢; linarith only [this, y1', f3]
  have i2 : |ev (deriv (0 :: C'.S)) 0 / 2 ^ 100 - cos (π / 2 * (D.c : ℝ) ^ 2)| ≤ 1 / 2 ^ 89 := by
    rw [ev_zero]
    have := abs_sub_le (((deriv (0 :: C'.S)).headD 0 : ℤ) / 2 ^ 100 : ℝ) (D.yc / 2 ^ 120) (cos (π / 2 * (D.c : ℝ) ^ 2))
    rw [abs_sub_comm ((D.yc : ℝ) / 2 ^ 120)] at this
    norm_num at this y2' f4 ⊢; linarith only [this, y2', f4]
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have hq' : (C.b : ℝ) * 2 ^ D.q ≤ 2 ^ C.s := by exact_mod_cast hq
  have hr : (1 : ℝ) / 2 ^ D.q ≤ 1 / 2 := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [this]
  have key : ∀ z : ℝ, ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ z → z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s → ∀ w : ℝ, |w| ≤ |z| →
      |ev (deriv (0 :: C.S)) w / 2 ^ 100 - sin (π / 2 * ((D.c : ℝ) + w) ^ 2)| ≤ 4 / 2 ^ 64 ∧
      |ev (deriv (0 :: C'.S)) w / 2 ^ 100 - cos (π / 2 * ((D.c : ℝ) + w) ^ 2)| ≤ 4 / 2 ^ 64 := by
    intro z h1 h2 w hw
    have hz : |z| ≤ 1 / 2 ^ D.q := by
      refine le_trans (b := (C.b : ℝ) / 2 ^ C.s) ?_ (by rw [div_le_div_iff₀ hs (by positivity)]; linarith only [hq'])
      rw [abs_le, ← neg_div]
      exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans h1, h2.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
    have hw2 : |w| ≤ 1 / 2 := (hw.trans hz).trans hr
    obtain ⟨o1, o2⟩ := osc (A := fun w => ev (deriv (0 :: C.S)) w / 2 ^ 100) (B := fun w => ev (deriv (0 :: C'.S)) w / 2 ^ 100)
      (c := D.c) (z := w) (ε := 1 / 2 ^ 69) (δ := 1 / 2 ^ 89)
      (fun w => (hasDerivAt_ev _ w).div_const _) (fun w => (hasDerivAt_ev _ w).div_const _)
      (fun x hx => by
        have := resid_le (D := D) (S := C.S) (S' := C'.S) (σ := 1) (by norm_num) ((hx.trans hw).trans hz) (hx.trans hw2) ha a2 r1
        rwa [Int.cast_one, one_mul] at this)
      (fun x hx => by
        have := resid_le (D := D) (S := C'.S) (S' := C.S) (σ := -1) (by norm_num) ((hx.trans hw).trans hz) (hx.trans hw2) ha a1 r2
        rwa [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] at this) i1 i2
    have e : 4 * (1 / 2 ^ 89 : ℝ) + 4 * (1 / 2 ^ 69) * |w| ≤ 4 / 2 ^ 64 := by norm_num at hw2 ⊢; linarith only [hw2]
    exact ⟨o1.trans e, o2.trans e⟩
  -- from the derivatives to the functions
  have fin : ∀ (S : List ℤ) (f f' : ℝ → ℝ) (z : ℝ), (∀ x, HasDerivAt f (f' x) x) →
      (∀ w, |w| ≤ |z| → |ev (deriv (0 :: S)) w / 2 ^ 100 - f' ((D.c : ℝ) + w)| ≤ 4 / 2 ^ 64) →
      |f (D.c + z) - f D.c - z * (ev S z / 2 ^ 100)| ≤ |z| * (4 / 2 ^ 64) := by
    intro S f f' z hf' hb
    have d : ∀ w, HasDerivAt (fun w => f (D.c + w) - w * (ev S w / 2 ^ 100)) (f' (D.c + w) - ev (deriv (0 :: S)) w / 2 ^ 100) w := by
      intro w
      have d2 := (hasDerivAt_ev (0 :: S) w).div_const ((2 : ℝ) ^ 100)
      have e : (fun w => ev (0 :: S) w / 2 ^ 100) = fun w => w * (ev S w / 2 ^ 100) := by
        funext w; rw [ev]; push_cast; ring
      rw [e] at d2
      exact ((hf' _).comp_const_add (D.c : ℝ) w).sub d2
    have mv := (convex_Icc (-|z|) |z|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4 / 2 ^ 64) (fun w _ => (d w).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hb w (abs_le.2 hw))
      (x := 0) (y := z) ⟨neg_nonpos.2 (abs_nonneg z), abs_nonneg z⟩ (abs_le.1 le_rfl)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, add_zero, zero_mul, sub_zero] at mv
    rw [show f (D.c + z) - f D.c - z * (ev S z / 2 ^ 100) = f (D.c + z) - z * (ev S z / 2 ^ 100) - f D.c by ring]
    linarith only [mv]
  refine ⟨⟨f1, fun z h1 h2 => fin _ _ _ z hasDerivAt_S fun w hw => (key z h1 h2 w hw).1⟩, ⟨f2, fun z h1 h2 => ?_⟩⟩
  rw [es, eu, ev'] at h1 h2
  exact fin _ _ _ z hasDerivAt_C fun w hw => (key z h1 h2 w hw).2

end Mathri.Special.Fresnel.F64
