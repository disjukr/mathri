/-
`erfcx` on `[0, ∞)` by polynomials on eight intervals of `t = 1 - 6v`, `v = 1/(z + 3)`: `erfcx z = 2v·q(v)`. As
`erfcx' = 2z·erfcx - 2/√π`, a function `Y` with `|Y' - 2z·Y + 2/√π| ≤ δ·2/√π` on `[z, Z]` that is within `M` of `erfcx` at `Z`, relatively,
is within `max δ M` of it at `z` (`ecx_back`): the errors of the intervals do not add up, only the jumps between the polynomials do.
-/
module

public import Mathri.Special.GammaInc.Cheb
public import Mathri.Real.Erfcx
import Mathri.Special.Gelu.Real
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Filter Topology Cheb

private theorem back_side {Y Y' : ℝ → ℝ} {δ a b s : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (hd : ∀ z ∈ Icc a b, HasDerivAt Y (Y' z) z)
    (hr : ∀ z ∈ Icc a b, 0 ≤ s * (Y' z - 2 * z * Y z + 2 / √Real.pi) + δ * (2 / √Real.pi)) :
    s * (Y a - erfcx a) - δ * erfcx a ≤ Real.exp (a ^ 2 - b ^ 2) * (s * (Y b - erfcx b) - δ * erfcx b) := by
  set F : ℝ → ℝ := fun z => Real.exp (-z ^ 2) * (s * (Y z - erfcx z) - δ * erfcx z) with hF
  have hdF : ∀ z ∈ Icc a b, HasDerivAt F (Real.exp (-z ^ 2) * (s * (Y' z - 2 * z * Y z + 2 / √Real.pi) + δ * (2 / √Real.pi))) z :=
    fun z hz => by
      have e := (((hasDerivAt_id z).pow 2).neg).exp
      have g := (((hd z hz).sub (hasDerivAt_erfcx z)).const_mul s).sub ((hasDerivAt_erfcx z).const_mul δ)
      refine (e.mul g).congr_deriv ?_
      simp only [id, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]; ring
  have mono : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun z hz => (hdF z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hdF z (interior_subset hz)).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [(hdF z (interior_subset hz)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (hr z (interior_subset hz))
  have h := mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have e : ∀ z x : ℝ, Real.exp (a ^ 2) * (Real.exp (-z ^ 2) * x) = Real.exp (a ^ 2 - z ^ 2) * x := fun z x => by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (a ^ 2)).le
  rw [hF] at this
  dsimp only at this
  rwa [e, e, sub_self, Real.exp_zero, one_mul] at this

theorem ecx_decay {a b : ℝ} (hab : a ≤ b) : Real.exp (a ^ 2 - b ^ 2) * erfcx b ≤ erfcx a := by
  have h : erfc b ≤ erfc a := by unfold erfc; linarith only [strictMono_erf.monotone hab]
  rw [Mathri.Real.erfc_eq_exp_mul_erfcx, Mathri.Real.erfc_eq_exp_mul_erfcx] at h
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (a ^ 2)).le
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  rwa [sub_eq_add_neg]

theorem ecx_back {Y Y' : ℝ → ℝ} {δ M a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : ∀ z ∈ Icc a b, HasDerivAt Y (Y' z) z)
    (hr : ∀ z ∈ Icc a b, |Y' z - 2 * z * Y z + 2 / √Real.pi| ≤ δ * (2 / √Real.pi)) (hM : |Y b - erfcx b| ≤ M * erfcx b) (h : δ ≤ M) :
    |Y a - erfcx a| ≤ M * erfcx a := by
  have key : ∀ s : ℝ, (∀ z ∈ Icc a b, 0 ≤ s * (Y' z - 2 * z * Y z + 2 / √Real.pi) + δ * (2 / √Real.pi)) →
      s * (Y b - erfcx b) ≤ M * erfcx b → s * (Y a - erfcx a) ≤ M * erfcx a := fun s h1 h2 => by
    have k := back_side ha hab hd h1
    have d := mul_le_mul_of_nonneg_left (ecx_decay hab) (sub_nonneg.2 h)
    have := mul_le_mul_of_nonneg_left (by linarith only [h2] : s * (Y b - erfcx b) - δ * erfcx b ≤ (M - δ) * erfcx b)
      (Real.exp_pos (a ^ 2 - b ^ 2)).le
    linarith only [k, d, this]
  refine abs_le.2 ⟨?_, ?_⟩
  · have := key (-1) (fun z hz => by have := (abs_le.1 (hr z hz)).2; linarith only [this]) (by have := (abs_le.1 hM).1; linarith only [this])
    linarith only [this]
  · have := key 1 (fun z hz => by have := (abs_le.1 (hr z hz)).1; linarith only [this]) (by have := (abs_le.1 hM).2; linarith only [this])
    linarith only [this]

/-! ## The polynomials -/

/-- The polynomial of `erfcx` for `v = (A - 64u)/6120`. -/
noncomputable def ecY (A : Int) (q : ℕ) (p : Row) (z : ℝ) : ℝ := 2 / (z + 3) * (rv p ((A - 6120 / (z + 3)) / 64) / 2 ^ q)

/-- `64·6120²·2^q` times the residual of `v³q' + (v² - 6v + 2)q = 1/√π` (the derivative in `z`), `c ≈ 2^q/√π`. -/
def eres (A c : Int) (p : Row) : Row :=
  let V : Row := [A, -64]
  radd (rsc (-1) (rprod (rprod V (rprod V V)) (rder p)))
    (radd (rprod (rsc 64 (radd (rprod V V) (radd (rsc (-36720) V) [74908800]))) p) [-2397081600 * c])

theorem ecY_ode {A c : Int} {q R : ℕ} {p : Row} {d : ℝ} (H : rmag (rE (eres A c p)) ≤ R) (hc : |c / 2 ^ q - 1 / √Real.pi| ≤ d) {z : ℝ}
    (hz : 0 ≤ z) (hu : |(A - 6120 / (z + 3)) / 64| ≤ 2) : ∃ Y', HasDerivAt (ecY A q p) Y' z ∧
      |Y' - 2 * z * ecY A q p z + 2 / √Real.pi| ≤ 2 * (R / (2397081600 * 2 ^ q) + d) := by
  have w0 : 0 < z + 3 := by linarith only [hz]
  set u := (A - 6120 / (z + 3)) / 64 with hu'
  have du : HasDerivAt (fun z : ℝ => ((A : ℝ) - 6120 / (z + 3)) / 64) (6120 / (z + 3) ^ 2 / 64) z := by
    have := ((hasDerivAt_id z).add_const 3).inv w0.ne'
    refine (((this.const_mul 6120).const_sub (A : ℝ)).div_const 64).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [id]; ring
    · exact Eventually.of_forall fun y => by simp [div_eq_mul_inv]
  have dv : HasDerivAt (fun z : ℝ => 2 / (z + 3)) (-2 / (z + 3) ^ 2) z := by
    have := ((hasDerivAt_id z).add_const 3).inv w0.ne'
    refine (this.const_mul 2).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [id]; ring
    · exact Eventually.of_forall fun y => by simp [div_eq_mul_inv]
  have dp := ((hasDerivAt_rv p u).comp z du).div_const (2 ^ q)
  refine ⟨_, dv.mul dp, ?_⟩
  have b := (abs_rv_le hu (eres A c p)).trans (by exact_mod_cast H : _ ≤ (R : ℝ))
  simp only [eres, rv_radd, rv_rsc, rv_rprod, rv] at b
  push_cast at b
  have hV : 6120 / (z + 3) = A - 64 * u := by rw [hu']; ring
  have hz' : z = 6120 / (A - 64 * u) - 3 := by rw [← hV]; field_simp; ring
  have V0 : 0 < (A : ℝ) - 64 * u := by rw [← hV]; positivity
  have e : -2 / (z + 3) ^ 2 * (rv p u / 2 ^ q) + 2 / (z + 3) * (rv (rder p) u * (6120 / (z + 3) ^ 2 / 64) / 2 ^ q) - 2 * z * ecY A q p z +
      2 / √Real.pi = -2 * ((-1 * (((A + u * (-64 + u * 0)) * ((A + u * (-64 + u * 0)) * (A + u * (-64 + u * 0)))) * rv (rder p) u) +
        (64 * ((A + u * (-64 + u * 0)) * (A + u * (-64 + u * 0)) + (-36720 * (A + u * (-64 + u * 0)) + (74908800 + u * 0))) * rv p u +
          (-2397081600 * c + u * 0))) / (2397081600 * 2 ^ q) + (c / 2 ^ q - 1 / √Real.pi)) := by
    unfold ecY
    rw [← hu']
    generalize rv p u = P
    generalize rv (rder p) u = P'
    have w : z + 3 = 6120 / (A - 64 * u) := by rw [hz']; ring
    rw [w]
    have : 2 * z = 2 * (6120 / (A - 64 * u) - 3) := by rw [← hz']
    rw [this]
    have P0 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp; ring
  change |-2 / (z + 3) ^ 2 * (rv p u / 2 ^ q) + 2 / (z + 3) * (rv (rder p) u * (6120 / (z + 3) ^ 2 / 64) / 2 ^ q) - 2 * z * ecY A q p z +
      2 / √Real.pi| ≤ _
  rw [e, abs_mul, abs_neg, abs_two]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ hc)) zero_le_two
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2397081600 * 2 ^ q)]
  exact div_le_div_of_nonneg_right b (by positivity)

/-- `erfcx` within `m`, relatively, on the interval of `A`. -/
def EOn (A : Int) (q : ℕ) (p : Row) (m : ℝ) : Prop := ∀ z : ℝ, 0 ≤ z → |(A - 6120 / (z + 3)) / 64| ≤ 2 → |ecY A q p z - erfcx z| ≤ m * erfcx z

def okE (A c : Int) (q R : ℕ) (p : Row) : Bool := decide (rmag (rE (eres A c p)) ≤ R ∧ rmag (rE p) ≤ 2 ^ (q + 1))

private theorem sp : 1 / 2 ≤ 1 / √Real.pi := by
  have h : √Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 Real.pi_pos) h

private theorem scale {x m : ℝ} (h : 2 * x ≤ m) (x0 : 0 ≤ x) : 2 * x ≤ m * (2 / √Real.pi) := by
  have := mul_le_mul_of_nonneg_left sp (by linarith only [h, x0] : 0 ≤ 2 * m)
  have e : m * (2 / √Real.pi) = 2 * m * (1 / √Real.pi) := by ring
  rw [e]; linarith only [this, h]

theorem e_last {A c : Int} {q R : ℕ} {p : Row} {d m : ℝ} (hA : A ≤ 128) (H : okE A c q R p = true) (hc : |c / 2 ^ q - 1 / √Real.pi| ≤ d)
    (hm : 2 * (R / (2397081600 * 2 ^ q) + d) ≤ m) : EOn A q p m := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true H
  have hA' : (A : ℝ) ≤ 128 := by exact_mod_cast hA
  have d0 : 0 ≤ d := (abs_nonneg _).trans hc
  have R0 : (0 : ℝ) ≤ R / (2397081600 * 2 ^ q) := by positivity
  intro z hz hu
  have up : ∀ y : ℝ, z ≤ y → |((A : ℝ) - 6120 / (y + 3)) / 64| ≤ 2 := fun y hy => by
    have w0 : 0 < z + 3 := by linarith only [hz]
    have a := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6120) w0 (by linarith only [hy] : z + 3 ≤ y + 3)
    have b : 0 ≤ 6120 / (y + 3) := div_nonneg (by norm_num) (by linarith only [hy, w0])
    have := (abs_le.1 hu).1
    rw [abs_le]; constructor <;> linarith only [this, a, b, hA']
  have hB : ∀ y : ℝ, z ≤ y → |ecY A q p y| ≤ 2 := fun y hy => by
    have w0 : 3 ≤ y + 3 := by linarith only [hy, hz]
    unfold ecY
    have b := (abs_rv_le (up y hy) p).trans (by exact_mod_cast h2 : _ ≤ ((2 ^ (q + 1) : ℕ) : ℝ))
    have b' : |rv p (((A : ℝ) - 6120 / (y + 3)) / 64) / 2 ^ q| ≤ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q), div_le_iff₀ (by positivity)]
      refine b.trans (le_of_eq ?_); push_cast; ring
    have a : |2 / (y + 3)| ≤ 1 := by
      rw [abs_of_nonneg (by have : 0 < y + 3 := by linarith only [w0]
                            positivity), div_le_one (by linarith only [w0])]
      linarith only [w0]
    rw [abs_mul]
    exact (mul_le_mul a b' (abs_nonneg _) zero_le_one).trans (by norm_num)
  have ode := fun y (hy : z ≤ y) => ecY_ode h1 hc (hz.trans hy) (up y hy)
  have key : ∀ s : ℝ, |s| = 1 → ∀ b, z ≤ b → s * (ecY A q p z - erfcx z) - m * erfcx z ≤ Real.exp (z ^ 2 - b ^ 2) * 3 := fun s hs b hb => by
    have k := back_side (Y := ecY A q p) (Y' := fun y => if h : z ≤ y then (ode y h).choose else 0) (δ := m) (s := s) hz hb
      (fun y hy => by simp only [hy.1, dite_true]; exact (ode y hy.1).choose_spec.1) (fun y hy => by
        simp only [hy.1, dite_true]
        have b1 := (ode y hy.1).choose_spec.2.trans (scale hm (add_nonneg R0 d0))
        have b2 := (abs_le.1 (show |s * ((ode y hy.1).choose - 2 * y * ecY A q p y + 2 / √Real.pi)| ≤ m * (2 / √Real.pi) by
          rw [abs_mul, hs, one_mul]; exact b1)).1
        linarith only [b2])
    refine k.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have e0 := (erfcx_pos b).le
    have e1 : erfcx b ≤ 1 := by
      have := ecx_decay (hz.trans hb)
      have h1 := Mathri.Real.erfc_eq_exp_mul_erfcx b
      have h2 : erfcx b ≤ erfcx 0 := Gelu.erfcx_anti (mem_Ici.2 le_rfl) (mem_Ici.2 (hz.trans hb)) (hz.trans hb)
      have h3 : erfcx 0 = 1 := by simp [erfcx, erfc, erf_zero]
      rwa [h3] at h2
    have a : s * (ecY A q p b - erfcx b) ≤ 3 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs, one_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg e0]; linarith only [hB b hb, e1]
    have m0 : 0 ≤ m := le_trans (by positivity) hm
    linarith only [a, mul_nonneg m0 e0]
  have lim : Tendsto (fun b : ℝ => Real.exp (z ^ 2 - b ^ 2) * 3) atTop (𝓝 (0 * 3)) := by
    refine Tendsto.mul_const 3 (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_atBot_add_const_left atTop (z ^ 2) (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
  have fin : ∀ s : ℝ, |s| = 1 → s * (ecY A q p z - erfcx z) ≤ m * erfcx z := fun s hs => by
    have := ge_of_tendsto lim (eventually_atTop.2 ⟨z, key s hs⟩)
    linarith only [this]
  refine abs_le.2 ⟨?_, ?_⟩
  · have := fin (-1) (by norm_num); linarith only [this]
  · have := fin 1 (by norm_num); linarith only [this]

/-- The interval before one on which `erfcx` is known: they meet at `Z`. -/
theorem e_step {A c : Int} {q R : ℕ} {p p' : Row} {d m j Z : ℝ} (H : okE A c q R p = true) (hc : |c / 2 ^ q - 1 / √Real.pi| ≤ d)
    (hZ : 0 ≤ Z) (h2 : (A - 6120 / (Z + 3)) / 64 = 2) (N : EOn (A - 255) q p' m) (m1 : m ≤ 1)
    (J : |(rat 2 p : ℝ) - rv p' (-127 / 64)| ≤ j * rv p' (-127 / 64)) (j0 : 0 ≤ j) (hm : 2 * (R / (2397081600 * 2 ^ q) + d) ≤ m) :
    EOn A q p (m + 2 * j) := by
  obtain ⟨h1, -⟩ := of_decide_eq_true H
  have d0 : 0 ≤ d := (abs_nonneg _).trans hc
  have R0 : (0 : ℝ) ≤ R / (2397081600 * 2 ^ q) := by positivity
  intro z hz hu
  have w0 : 0 < z + 3 := by linarith only [hz]
  have W0 : 0 < Z + 3 := by linarith only [hZ]
  have hzZ : z ≤ Z := by
    have := (abs_le.1 hu).2
    have k : 6120 / (Z + 3) ≤ 6120 / (z + 3) := by linarith only [this, h2]
    have := (div_le_div_iff_of_pos_left (by norm_num) W0 w0).1 k
    linarith only [this]
  have rng : ∀ y ∈ Icc z Z, |((A : ℝ) - 6120 / (y + 3)) / 64| ≤ 2 := fun y hy => by
    have y0 : 0 < y + 3 := by linarith only [hy.1, w0]
    have a := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6120) w0 (by linarith only [hy.1] : z + 3 ≤ y + 3)
    have b := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6120) y0 (by linarith only [hy.2] : y + 3 ≤ Z + 3)
    have := (abs_le.1 hu).1
    rw [abs_le]; constructor <;> linarith only [this, a, b, h2]
  have ode := fun y (hy : y ∈ Icc z Z) => ecY_ode h1 hc (hz.trans hy.1) (rng y hy)
  have m0 : 0 ≤ m := le_trans (by positivity) hm
  have E0 := (erfcx_pos Z).le
  have hb : ((A : ℝ) - 255 - 6120 / (Z + 3)) / 64 = -127 / 64 := by linarith only [h2]
  have n := N Z hZ (by push_cast; rw [hb]; norm_num)
  have e1 : ecY (A - 255) q p' Z = 2 / (Z + 3) * (rv p' (-127 / 64) / 2 ^ q) := by
    unfold ecY; push_cast; rw [hb]
  have e2 : ecY A q p Z = 2 / (Z + 3) * (rat 2 p / 2 ^ q) := by
    unfold ecY; rw [h2, show (2 : ℝ) = ((2 : Int) : ℝ) by norm_num, rv_rat]
  have jump : |ecY A q p Z - ecY (A - 255) q p' Z| ≤ j * ecY (A - 255) q p' Z := by
    rw [e1, e2, show 2 / (Z + 3) * ((rat 2 p : ℝ) / 2 ^ q) - 2 / (Z + 3) * (rv p' (-127 / 64) / 2 ^ q) =
      2 / (Z + 3) / 2 ^ q * ((rat 2 p : ℝ) - rv p' (-127 / 64)) by ring, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left J (by positivity)).trans (le_of_eq ?_); ring
  have hi : ecY (A - 255) q p' Z ≤ 2 * erfcx Z := by
    have := (abs_le.1 n).2
    linarith only [this, mul_le_mul_of_nonneg_right m1 E0]
  have hM : |ecY A q p Z - erfcx Z| ≤ (m + 2 * j) * erfcx Z := by
    have := (abs_sub_le (ecY A q p Z) (ecY (A - 255) q p' Z) (erfcx Z)).trans (add_le_add jump n)
    linarith only [this, mul_le_mul_of_nonneg_left hi j0]
  exact ecx_back (Y := ecY A q p) (Y' := fun y => if h : y ∈ Icc z Z then (ode y h).choose else 0) (δ := m) hz hzZ
    (fun y hy => by simp only [hy, dite_true]; exact (ode y hy).choose_spec.1)
    (fun y hy => by simp only [hy, dite_true]; exact (ode y hy).choose_spec.2.trans (scale hm (add_nonneg R0 d0))) hM
    (by linarith only [j0])

/-- `b^n·p(a/b)` for `n` coefficients. -/
def rah (a b : Int) : Row → Int
  | [] => 0
  | x :: p => x * b ^ (p.length + 1) + a * rah a b p

theorem rah_eq {a b : Int} (hb : (b : ℝ) ≠ 0) : ∀ p : Row, (rah a b p : ℝ) = b ^ p.length * rv p (a / b)
  | [] => by simp [rah, rv]
  | x :: p => by simp only [rah, rv, List.length_cons]; push_cast; rw [rah_eq hb p, pow_succ]; field_simp

/-- The check of `J` in `e_step` with `j = 2^-k`. -/
def jumpOK (k : ℕ) (p p' : Row) : Bool := decide (|rat 2 p * 64 ^ p'.length - rah (-127) 64 p'| * 2 ^ k ≤ rah (-127) 64 p')

theorem jumpOK_spec {k : ℕ} {p p' : Row} (H : jumpOK k p p' = true) : |(rat 2 p : ℝ) - rv p' (-127 / 64)| ≤ 1 / 2 ^ k * rv p' (-127 / 64) := by
  have h : ((|rat 2 p * 64 ^ p'.length - rah (-127) 64 p'| * 2 ^ k : Int) : ℝ) ≤ rah (-127) 64 p' := by exact_mod_cast of_decide_eq_true H
  have e := rah_eq (a := -127) (b := 64) (by norm_num) p'
  push_cast at h e
  rw [e] at h
  have L : (0 : ℝ) < 64 ^ p'.length := by positivity
  rw [show (rat 2 p : ℝ) * 64 ^ p'.length - 64 ^ p'.length * rv p' (-127 / 64) = 64 ^ p'.length * ((rat 2 p : ℝ) - rv p' (-127 / 64)) by ring, abs_mul,
    abs_of_pos L, mul_assoc] at h
  have := le_of_mul_le_mul_left h L
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; exact this

end Mathri.Special.GammaInc
