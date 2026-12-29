/-
The Fresnel integrals `S(x)`, `C(x)` and `sin(πx²/2)`, `cos(πx²/2)` at a rational `0 < x ≤ 8` by computation (`frOK`,
`frOK_spec`): with `θ = p·x²`, `p` next to `π/2`, all four are series `∑ α j·θʲ/j!`, summed in fixed point by Horner's
scheme (`hz`) with a bound of its rounding errors (`he`).
-/
module

public import Mathri.Special.Fresnel.Real
public import Mathri.Real.PiBounds
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Fresnel

open _root_.Real Finset Mathri.Real

/-! ## The series -/

/-- `∑_{j < m} α (k + j)·θʲ·k!/(k + j)!`, nested. -/
noncomputable def hr (α : ℕ → ℝ) (θ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, k => α k + θ / (k + 1) * hr α θ m (k + 1)

theorem hr_sum (α : ℕ → ℝ) (θ : ℝ) : ∀ m k : ℕ, hr α θ m k = ∑ j ∈ range m, α (k + j) * (θ ^ j * (k.factorial / (k + j).factorial))
  | 0, _ => by simp [hr]
  | m + 1, k => by
    rw [hr, hr_sum α θ m (k + 1), sum_range_succ', mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = k + (j + 1) by ring, Nat.factorial_succ k]
      have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring
    · have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [add_zero, pow_zero, div_self h1]; ring

/-- `2^F·hr` in integers, `θ = n/d`, for the values `a` of `2^F·α`. -/
def hz (a : ℕ → ℤ) (n d : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | m + 1, k => Int.add (a k) (Int.ediv (Int.mul (hz a n d m (Nat.succ k)) (Int.ofNat n)) (Int.ofNat (Nat.mul d (Nat.succ k))))

/-- The error of `hz`. -/
def he (n d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, k => Nat.add 3 (Nat.div (Nat.mul (he n d m (Nat.succ k)) n) (Nat.mul d (Nat.succ k)))

theorem hz_near {F : ℕ} {a : ℕ → ℤ} {α : ℕ → ℝ} (ha : ∀ k, |(a k : ℝ) - 2 ^ F * α k| ≤ 1) {n d : ℕ} (hd : 0 < d) :
    ∀ m k : ℕ, |(hz a n d m k : ℝ) - 2 ^ F * hr α ((n : ℝ) / d) m k| ≤ he n d m k
  | 0, _ => by simp [hz, hr, he]
  | m + 1, k => by
    have ih := hz_near ha hd (n := n) m (k + 1)
    have hD : 0 < d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
    have e1 : hz a n d (m + 1) k = a k + hz a n d m (k + 1) * (n : ℤ) / ((d * (k + 1) : ℕ) : ℤ) := rfl
    have e2 : he n d (m + 1) k = 3 + he n d m (k + 1) * n / (d * (k + 1)) := rfl
    set H := hz a n d m (k + 1)
    set E := he n d m (k + 1)
    set R := hr α ((n : ℝ) / d) m (k + 1)
    have hD' : (0 : ℝ) < ((d * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hD
    have hD1 : ((d * (k + 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
    have f1 : ((H * (n : ℤ) / ((d * (k + 1) : ℕ) : ℤ) : ℤ) : ℝ) ≤ (H : ℝ) * n / ((d * (k + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hD']
      have := Int.ediv_mul_le (H * (n : ℤ)) hD1
      exact_mod_cast this
    have f2 : (H : ℝ) * n / ((d * (k + 1) : ℕ) : ℝ) ≤ ((H * (n : ℤ) / ((d * (k + 1) : ℕ) : ℤ) : ℤ) : ℝ) + 1 := by
      rw [div_le_iff₀ hD']
      have := (Int.lt_ediv_add_one_mul_self (H * (n : ℤ)) (b := ((d * (k + 1) : ℕ) : ℤ)) (by exact_mod_cast hD)).le
      exact_mod_cast this
    have g : (E : ℝ) * n / ((d * (k + 1) : ℕ) : ℝ) ≤ ((E * n / (d * (k + 1)) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hD', add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := E * n) hD).le
    have h3 : |(H : ℝ) * n / ((d * (k + 1) : ℕ) : ℝ) - 2 ^ F * ((n : ℝ) / d / (k + 1) * R)| ≤ (E : ℝ) * n / ((d * (k + 1) : ℕ) : ℝ) := by
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [show (H : ℝ) * n / ((d * (k + 1) : ℕ) : ℝ) - 2 ^ F * ((n : ℝ) / d / (k + 1) * R) =
        (H - 2 ^ F * R) * (n / ((d * (k + 1) : ℕ) : ℝ)) by push_cast; field_simp, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / ((d * (k + 1) : ℕ) : ℝ)), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
    have h0 := ha k
    rw [e1, e2, hr]
    push_cast at f1 f2 g h3 ⊢
    rw [abs_le] at h0 h3 ⊢
    constructor <;> linarith only [h0.1, h0.2, h3.1, h3.2, f1, f2, g]

/-! ## The four functions -/

/-- `cos`, `sin` (`s`) by the powers of `θ`: the signs of `θʲ/j!`. -/
def sg (s : Bool) (j : ℕ) : ℤ :=
  match s, j % 4 with
  | false, 0 => 1 | false, 2 => -1 | true, 1 => 1 | true, 3 => -1 | _, _ => 0

/-- `cos` or `sin`. -/
noncomputable def cs (s : Bool) (θ : ℝ) : ℝ := if s then sin θ else cos θ

/-- The partial sums. -/
noncomputable def ps (s : Bool) (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range n, (sg s j : ℝ) * (θ ^ j / j.factorial)

private theorem sg_abs (s : Bool) (j : ℕ) : |(sg s j : ℝ)| ≤ 1 := by
  have : |sg s j| ≤ 1 := by
    unfold sg
    have h : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize j % 4 = r at h
    interval_cases r <;> cases s <;> decide
  exact_mod_cast this

/-- `sg` one further: the derivative of `sin` is `cos`, that of `cos` is `-sin`. -/
private theorem sg_succ (s : Bool) (j : ℕ) : sg s (j + 1) = (if s then 1 else -1) * sg (!s) j := by
  unfold sg
  have h : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod]
  generalize j % 4 = r at h
  interval_cases r <;> cases s <;> decide

private theorem ps_deriv (s : Bool) (n : ℕ) (θ : ℝ) : HasDerivAt (ps s (n + 1)) ((if s then 1 else -1) * ps (!s) n θ) θ := by
  have h := HasDerivAt.fun_sum (u := range (n + 1)) (A := fun j (θ : ℝ) => (sg s j : ℝ) * (θ ^ j / j.factorial))
    (A' := fun j => (sg s j : ℝ) * (j * θ ^ (j - 1) / j.factorial)) (x := θ)
    fun j _ => ((hasDerivAt_pow j θ).div_const _).const_mul _
  refine h.congr_deriv ?_
  rw [sum_range_succ', ps, mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [sg_succ, Nat.factorial_succ, Nat.add_sub_cancel]
  have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  cases s <;> push_cast <;> field_simp

private theorem cs_deriv (s : Bool) (θ : ℝ) : HasDerivAt (cs s) ((if s then 1 else -1) * cs (!s) θ) θ := by
  cases s
  · exact (hasDerivAt_cos θ).congr_deriv (by simp [cs])
  · exact (hasDerivAt_sin θ).congr_deriv (by simp [cs])

/-- A function that is `0` at `0` and whose derivative is at most `K` on `[0, x]`. -/
private theorem from_zero {f d : ℝ → ℝ} {x K : ℝ} (hx : 0 ≤ x) (h0 : f 0 = 0) (hf : ∀ t, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Set.Icc 0 x, |d t| ≤ K) : |f x| ≤ K * x := by
  have := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hd t ht) (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx)
  rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at this

/-- Taylor's formula. -/
theorem taylor (n : ℕ) : ∀ (s : Bool) {θ : ℝ}, 0 ≤ θ → |cs s θ - ps s n θ| ≤ θ ^ n / n.factorial := by
  induction n with
  | zero =>
    intro s θ _
    have : ps s 0 θ = 0 := by simp [ps]
    rw [this, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    cases s
    · exact abs_cos_le_one θ
    · exact abs_sin_le_one θ
  | succ n ih =>
    intro s θ hθ
    -- compare with `θ^(n+1)/(n+1)!` by monotony
    have hd : ∀ t, HasDerivAt (fun t => cs s t - ps s (n + 1) t) ((if s then 1 else -1) * (cs (!s) t - ps (!s) n t)) t := fun t =>
      ((cs_deriv s t).sub (ps_deriv s n t)).congr_deriv (by ring)
    have hb : ∀ t, HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n + 1).factorial : ℝ)) (t ^ n / n.factorial) t := fun t => by
      refine ((hasDerivAt_pow (n + 1) t).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    have z0 : cs s 0 - ps s (n + 1) 0 = 0 := by
      have : ps s (n + 1) 0 = sg s 0 := by
        rw [ps, sum_range_succ']; simp
      rw [this]; cases s <;> simp [cs, sg]
    have hle : ∀ t : ℝ, 0 ≤ t → |(if s then 1 else -1) * (cs (!s) t - ps (!s) n t)| ≤ t ^ n / n.factorial := fun t ht => by
      rw [abs_mul, show |(if s then (1 : ℝ) else -1)| = 1 by cases s <;> simp, one_mul]; exact ih _ ht
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => cs s t - ps s (n + 1) t)
      (f' := fun t => (if s then 1 else -1) * (cs (!s) t - ps (!s) n t)) (a := 0) (b := θ)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (B := fun t : ℝ => t ^ (n + 1) / ((n + 1).factorial : ℝ)) (B' := fun t => t ^ n / n.factorial)
      (by simp [z0]) hb (fun t ht => by rw [Real.norm_eq_abs]; exact hle t ht.1)
      (Set.right_mem_Icc.2 hθ)
    rwa [Real.norm_eq_abs] at this

/-- The partial sums of the integrals, over `x`. -/
noncomputable def pi' (s : Bool) (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range n, (sg s j : ℝ) / (2 * j + 1) * (θ ^ j / j.factorial)

private theorem pi_deriv (s : Bool) (n : ℕ) (p x : ℝ) : HasDerivAt (fun x => x * pi' s n (p * x ^ 2)) (ps s n (p * x ^ 2)) x := by
  have e : (fun x => x * pi' s n (p * x ^ 2)) = fun x => ∑ j ∈ range n, (sg s j : ℝ) / (2 * j + 1) * (p ^ j / j.factorial) * x ^ (2 * j + 1) := by
    funext y; rw [pi', mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, pow_succ]; ring
  rw [e]
  refine (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (2 * j + 1) x).const_mul _).congr_deriv ?_
  rw [ps]
  refine sum_congr rfl fun j _ => ?_
  have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, mul_pow, ← pow_mul]; push_cast; field_simp

theorem fresnel_zero' (s : Bool) : fresnel (!s) 0 = 0 := fresnel_zero _

private theorem fr_deriv (s : Bool) (x : ℝ) : HasDerivAt (fresnel (!s)) (cs s (π / 2 * x ^ 2)) x := by
  cases s
  · exact hasDerivAt_C x
  · exact hasDerivAt_S x

private theorem cs_lip (s : Bool) (a b : ℝ) : |cs s a - cs s b| ≤ |a - b| := by
  cases s
  · exact abs_cos_sub_cos_le a b
  · exact abs_sin_sub_sin_le a b

/-- `S` (`s`) or `C`, and `sin` or `cos`, by the partial sums at `p` near `π/2`. -/
theorem fr_near (s : Bool) (n : ℕ) {p x δ : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hδ : |π / 2 - p| ≤ δ) :
    |fresnel (!s) x - x * pi' s n (p * x ^ 2)| ≤ ((p * x ^ 2) ^ n / n.factorial + δ * x ^ 2) * x ∧
      |cs s (π / 2 * x ^ 2) - ps s n (p * x ^ 2)| ≤ (p * x ^ 2) ^ n / n.factorial + δ * x ^ 2 := by
  have key : ∀ t ∈ Set.Icc 0 x, |cs s (π / 2 * t ^ 2) - ps s n (p * t ^ 2)| ≤ (p * x ^ 2) ^ n / n.factorial + δ * x ^ 2 := by
    intro t ⟨h0, h1⟩
    have t2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h1 2
    have a := cs_lip s (π / 2 * t ^ 2) (p * t ^ 2)
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg t)] at a
    have b := taylor n s (θ := p * t ^ 2) (by positivity)
    have c : (p * t ^ 2) ^ n / n.factorial ≤ (p * x ^ 2) ^ n / n.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left t2 hp) n) (by positivity)
    have d : |π / 2 - p| * t ^ 2 ≤ δ * x ^ 2 := mul_le_mul hδ t2 (sq_nonneg t) ((abs_nonneg _).trans hδ)
    have := abs_sub_le (cs s (π / 2 * t ^ 2)) (cs s (p * t ^ 2)) (ps s n (p * t ^ 2))
    linarith only [this, a, b, c, d]
  refine ⟨from_zero (f := fun x => fresnel (!s) x - x * pi' s n (p * x ^ 2)) hx ?_
    (fun t => (fr_deriv s t).sub (pi_deriv s n p t)) key, key x ⟨hx, le_rfl⟩⟩
  simp only [fresnel_zero', zero_mul, sub_zero]

/-! ## The check -/

/-- The integers of the series: `2^F/(2k + 1)` or `2^F`, with the signs. -/
def aI (F : ℕ) (s : Bool) (k : ℕ) : ℤ := Int.mul (sg s k) (Int.ofNat (Nat.div (Nat.pow 2 F) (Nat.succ (Nat.mul 2 k))))
def aT (F : ℕ) (s : Bool) (k : ℕ) : ℤ := Int.mul (sg s k) (Int.ofNat (Nat.pow 2 F))

private theorem aI_near (F : ℕ) (s : Bool) (k : ℕ) : |(aI F s k : ℝ) - 2 ^ F * ((sg s k : ℝ) / (2 * k + 1))| ≤ 1 := by
  have e : aI F s k = sg s k * ((2 ^ F / (2 * k + 1) : ℕ) : ℤ) := rfl
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  have h1 : ((2 ^ F / (2 * k + 1) : ℕ) : ℝ) * (2 * k + 1) ≤ 2 ^ F := by exact_mod_cast Nat.div_mul_le_self (2 ^ F) (2 * k + 1)
  have h2 : (2 : ℝ) ^ F ≤ ((2 ^ F / (2 * k + 1) : ℕ) : ℝ) * (2 * k + 1) + (2 * k + 1) := by
    exact_mod_cast (Nat.lt_div_mul_add (a := 2 ^ F) (Nat.succ_pos (2 * k))).le
  rw [e]
  set q := 2 ^ F / (2 * k + 1)
  have h3 : |(q : ℝ) - 2 ^ F / (2 * k + 1)| ≤ 1 := by
    have a : (q : ℝ) ≤ 2 ^ F / (2 * k + 1) := by rw [le_div_iff₀ hk]; exact h1
    have b : (2 : ℝ) ^ F / (2 * k + 1) ≤ q + 1 := by rw [div_le_iff₀ hk]; linarith only [h2]
    rw [abs_le]; constructor <;> linarith only [a, b]
  push_cast
  rw [show (sg s k : ℝ) * (q : ℝ) - 2 ^ F * ((sg s k : ℝ) / (2 * k + 1)) = sg s k * ((q : ℝ) - 2 ^ F / (2 * k + 1)) by ring, abs_mul]
  exact (mul_le_mul (sg_abs s k) h3 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem aT_near (F : ℕ) (s : Bool) (k : ℕ) : |(aT F s k : ℝ) - 2 ^ F * (sg s k : ℝ)| ≤ 1 := by
  have e : aT F s k = sg s k * ((2 ^ F : ℕ) : ℤ) := rfl
  rw [e]; push_cast; rw [mul_comm, sub_self, abs_zero]; norm_num

/-- The numerator and the denominator of `θ = p·x²`, `x = X/2^t`. -/
def thN (X : ℕ) : ℕ := Nat.mul 5960033515794699457007369302470326069713197094148381572444522923916310846933979465 (Nat.mul X X)
def thD (t : ℕ) : ℕ := Nat.pow 2 (Nat.add 271 (Nat.mul 2 t))

/-- `S(x)`, `C(x)`, `sin(πx²/2)`, `cos(πx²/2)` are within `e` of `yS`, `yC`, `ys`, `yc`, `x = X/2^t`: `m` terms in units of `2^-F`. -/
def frOK (F m X t : ℕ) (yS yC ys yc e : ℚ) : Bool :=
  decide (X ≤ 8 * 2 ^ t) && Nat.ble (Nat.mul (Nat.pow (thN X) m) (Nat.pow 2 140)) (Nat.mul (Nat.pow (thD t) m) m.factorial) &&
    (fun E : ℚ => decide (|(X : ℚ) / 2 ^ t * (hz (aI F true) (thN X) (thD t) m 0 / 2 ^ F) - yS| + 8 * E ≤ e) &&
      decide (|(X : ℚ) / 2 ^ t * (hz (aI F false) (thN X) (thD t) m 0 / 2 ^ F) - yC| + 8 * E ≤ e) &&
      decide (|(hz (aT F true) (thN X) (thD t) m 0 : ℚ) / 2 ^ F - ys| + E ≤ e) &&
      decide (|(hz (aT F false) (thN X) (thD t) m 0 : ℚ) / 2 ^ F - yc| + E ≤ e))
      ((he (thN X) (thD t) m 0 : ℚ) / 2 ^ F + 1 / 2 ^ 139)

theorem frOK_spec {F m X t : ℕ} {yS yC ys yc e : ℚ} (h : frOK F m X t yS yC ys yc e = true) :
    |fresnelS ((X : ℝ) / 2 ^ t) - yS| ≤ e ∧ |fresnelC ((X : ℝ) / 2 ^ t) - yC| ≤ e ∧
      |sin (π / 2 * ((X : ℝ) / 2 ^ t) ^ 2) - ys| ≤ e ∧ |cos (π / 2 * ((X : ℝ) / 2 ^ t) ^ 2) - yc| ≤ e := by
  simp only [frOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hX, hT⟩, ⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
  have hT := Nat.le_of_ble_eq_true hT
  have ht : (0 : ℝ) < 2 ^ t := by positivity
  set x := (X : ℝ) / 2 ^ t with hx
  have x0 : 0 ≤ x := by positivity
  have x8 : x ≤ 8 := by rw [hx, div_le_iff₀ ht]; exact_mod_cast hX
  set p : ℝ := (piLo270 : ℝ) / 2 with hp
  have p0 : 0 ≤ p := by
    have : (0 : ℝ) ≤ piLo270 := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ piLo270)
    positivity
  have hδ : |π / 2 - p| ≤ 1 / 2 ^ 268 := by
    have a := piLo270_lt
    have b := lt_piHi270
    set_option exponentiation.threshold 300 in
    have c : ((piHi270 - piLo270 : ℚ) : ℝ) ≤ ((1 / 2 ^ 268 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
    push_cast at c
    rw [abs_le]; constructor <;> linarith only [a, b, c, hp]
  have hD : 0 < thD t := by unfold thD; exact Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have eθ : ((thN X : ℕ) : ℝ) / ((thD t : ℕ) : ℝ) = p * x ^ 2 := by
    have e1 : thN X = 5960033515794699457007369302470326069713197094148381572444522923916310846933979465 * (X * X) := rfl
    have e2 : thD t = 2 ^ (271 + 2 * t) := rfl
    rw [e1, e2, hp, hx, piLo270, pow_add, pow_mul']
    set_option exponentiation.threshold 300 in
    (push_cast; field_simp; norm_num)
  have tr : (p * x ^ 2) ^ m / m.factorial ≤ 1 / 2 ^ 140 := by
    have hD' : (0 : ℝ) < thD t := by exact_mod_cast hD
    have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [← eθ, div_pow, div_div, div_le_div_iff₀ (mul_pos (pow_pos hD' m) hm) (by positivity), one_mul]
    exact_mod_cast hT
  have small : (p * x ^ 2) ^ m / m.factorial + 1 / 2 ^ 268 * x ^ 2 ≤ 1 / 2 ^ 139 := by
    have := pow_le_pow_left₀ x0 x8 2
    have s2 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / 2 ^ 268 by positivity)
    have s3 : (1 : ℝ) / 2 ^ 268 * 8 ^ 2 ≤ 1 / 2 ^ 140 := by
      rw [show (268 : ℕ) = 128 + 140 from rfl, pow_add]; norm_num
    have s4 : (1 : ℝ) / 2 ^ 139 = 1 / 2 ^ 140 + 1 / 2 ^ 140 := by norm_num
    rw [s4]; exact add_le_add tr (s2.trans s3)
  -- the four sums
  have sumI : ∀ s : Bool, |(hz (aI F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F - pi' s m (p * x ^ 2)| ≤ he (thN X) (thD t) m 0 / 2 ^ F := fun s => by
    have a := hz_near (aI_near F s) hD (n := thN X) m 0
    rw [eθ, hr_sum] at a
    have e : ∑ j ∈ range m, (sg s (0 + j) : ℝ) / (2 * ((0 + j : ℕ) : ℝ) + 1) * ((p * x ^ 2) ^ j * (((0 : ℕ).factorial : ℝ) / (0 + j).factorial)) =
        pi' s m (p * x ^ 2) := sum_congr rfl fun j _ => by rw [zero_add, Nat.factorial_zero, Nat.cast_one]; ring
    rw [e] at a
    rw [show (hz (aI F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F - pi' s m (p * x ^ 2) =
      ((hz (aI F s) (thN X) (thD t) m 0 : ℝ) - 2 ^ F * pi' s m (p * x ^ 2)) / 2 ^ F by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ F)]
    exact div_le_div_of_nonneg_right a (by positivity)
  have sumT : ∀ s : Bool, |(hz (aT F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F - ps s m (p * x ^ 2)| ≤ he (thN X) (thD t) m 0 / 2 ^ F := fun s => by
    have a := hz_near (aT_near F s) hD (n := thN X) m 0
    rw [eθ, hr_sum] at a
    have e : ∑ j ∈ range m, (sg s (0 + j) : ℝ) * ((p * x ^ 2) ^ j * (((0 : ℕ).factorial : ℝ) / (0 + j).factorial)) =
        ps s m (p * x ^ 2) := sum_congr rfl fun j _ => by rw [zero_add, Nat.factorial_zero, Nat.cast_one]; ring
    rw [e] at a
    rw [show (hz (aT F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F - ps s m (p * x ^ 2) =
      ((hz (aT F s) (thN X) (thD t) m 0 : ℝ) - 2 ^ F * ps s m (p * x ^ 2)) / 2 ^ F by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ F)]
    exact div_le_div_of_nonneg_right a (by positivity)
  have hE0 : (0 : ℝ) ≤ he (thN X) (thD t) m 0 / 2 ^ F := by positivity
  have I : ∀ (s : Bool) (y : ℚ), |(X : ℚ) / 2 ^ t * (hz (aI F s) (thN X) (thD t) m 0 / 2 ^ F) - y| +
      8 * ((he (thN X) (thD t) m 0 : ℚ) / 2 ^ F + 1 / 2 ^ 139) ≤ e → |fresnel (!s) x - y| ≤ e := fun s y hy => by
    have hy := (Rat.cast_le (K := ℝ)).2 hy
    push_cast at hy
    rw [← hx] at hy
    have a := (fr_near s m x0 p0 hδ).1
    have b := sumI s
    have a' := a.trans (mul_le_mul small x8 x0 (by positivity))
    have b' : |x * pi' s m (p * x ^ 2) - x * ((hz (aI F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F)| ≤ 8 * (he (thN X) (thD t) m 0 / 2 ^ F) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg x0, abs_sub_comm]; exact mul_le_mul x8 b (abs_nonneg _) (by norm_num)
    have t1 := abs_sub_le (fresnel (!s) x) (x * pi' s m (p * x ^ 2)) (x * ((hz (aI F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F))
    have t2 := abs_sub_le (fresnel (!s) x) (x * ((hz (aI F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F)) y
    linarith only [t1, t2, a', b', hy]
  have T : ∀ (s : Bool) (y : ℚ), |(hz (aT F s) (thN X) (thD t) m 0 : ℚ) / 2 ^ F - y| +
      ((he (thN X) (thD t) m 0 : ℚ) / 2 ^ F + 1 / 2 ^ 139) ≤ e → |cs s (π / 2 * x ^ 2) - y| ≤ e := fun s y hy => by
    have hy := (Rat.cast_le (K := ℝ)).2 hy
    push_cast at hy
    have a := (fr_near s m x0 p0 hδ).2.trans small
    have b := sumT s
    rw [abs_sub_comm] at b
    have t1 := abs_sub_le (cs s (π / 2 * x ^ 2)) (ps s m (p * x ^ 2)) ((hz (aT F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F)
    have t2 := abs_sub_le (cs s (π / 2 * x ^ 2)) ((hz (aT F s) (thN X) (thD t) m 0 : ℝ) / 2 ^ F) y
    linarith only [t1, t2, a, b, hy]
  exact ⟨I true yS c1, I false yC c2, T true ys c3, T false yc c4⟩

end Mathri.Special.Fresnel
