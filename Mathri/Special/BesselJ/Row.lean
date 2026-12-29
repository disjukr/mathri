/-
A polynomial `f + z·W(z)` with binary64 coefficients against a solution of Bessel's equation near `c = a/2^j`, by the kernel
(`cellOK`): the Taylor polynomial comes from balls of the values at `c` by the recurrence of the equation (`tayL`), its distance
from the function by `Mathri.Special.BesselJ.near`, and the error is compared with a lower bound of the function, for a row
with a zero next to `c` with a lower bound of the quotient by `z` (`lowOK`).
-/
module

public import Mathri.Special.BesselJ.Center
public import Mathri.Special.BesselJ.Near
public import Mathri.Special.Real.PolyIv

@[expose] public section

namespace Mathri.Special.BesselJ

open Mathri.Poly Mathri.Special.Ball Set

/-! ## The Taylor polynomial -/

/-- The coefficients after `t_k`, `t_{k+1}`, `s = t_{k-1}`. -/
def tayGo (a M : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → List ℤ
  | 0, _, _, _, _ => []
  | n + 1, k, s, t, u =>
      forceZ (-((M * (((k + 1) * (k + 1) : ℕ) * u + s) + a * t) / (a * ((k + 1) * (k + 2) : ℕ)))) fun v =>
        v :: tayGo a M n (k + 1) t u v

/-- `p` with `p(0) = t`, `p'(0) = u`. -/
def tayL (a j n : ℕ) (t u : ℤ) : List ℤ := t :: u :: tayGo a (2 ^ j : ℕ) n 0 0 t u

/-- `2^j·((c + z)·p'' + p' + (c + z)·p)`. -/
def resP (a j : ℕ) (p : List ℤ) : List ℤ :=
  force (Poly.deriv p) fun p1 => add (mulLin a (2 ^ j : ℕ) (add (Poly.deriv p1) p)) (smul (2 ^ j : ℕ) p1)

theorem ev_resP (a j : ℕ) (p : List ℤ) (z : ℝ) : ev (resP a j p) z =
    2 ^ j * ((a / 2 ^ j + z) * ev (Poly.deriv (Poly.deriv p)) z + ev (Poly.deriv p) z + (a / 2 ^ j + z) * ev p z) := by
  simp only [resP, force_eq, ev_add, ev_mulLin, ev_smul]; push_cast; field_simp; ring

/-! ## A lower bound -/

/-- `|Q| ≥ m` from the interval that ends at `u/2^s` on, by pieces `(b, a, M)`. -/
def lowOK (s : ℕ) (Q : List ℤ) (m : ℕ) (hi : ℤ) : List (ℤ × ℤ × ℤ) → ℤ → Bool
  | [], u => decide (hi ≤ u)
  | (b, a, M) :: l, u => decide (b - a ≤ u) && decide (m ≤ M.natAbs) && supIv s b a (add Q [-M]) (M.natAbs - m) &&
      lowOK s Q m hi l (b + a)

theorem lowOK_spec {s : ℕ} {Q : List ℤ} {m : ℕ} {hi : ℤ} {t : ℝ} (ht : t ≤ hi / 2 ^ s) :
    ∀ (l : List (ℤ × ℤ × ℤ)) (u : ℤ), lowOK s Q m hi l u = true → (u : ℝ) / 2 ^ s < t → (m : ℝ) ≤ |ev Q t|
  | [], u, h, h1 => by
    have hs : (0 : ℝ) < 2 ^ s := by positivity
    simp only [lowOK, decide_eq_true_eq] at h
    have : (hi : ℝ) ≤ u := by exact_mod_cast h
    exact absurd (h1.trans_le ht) (not_lt.2 (div_le_div_of_nonneg_right this hs.le))
  | (b, a, M) :: l, u, h, h1 => by
    have hs : (0 : ℝ) < 2 ^ s := by positivity
    simp only [lowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
    by_cases h6 : t ≤ (b + a : ℝ) / 2 ^ s
    · have h2' : (b : ℝ) - a ≤ u := by exact_mod_cast h2
      have k := supIv_spec h4 ((div_le_div_of_nonneg_right h2' hs.le).trans h1.le) h6
      rw [ev_add, Nat.cast_sub h3, Nat.cast_natAbs, Int.cast_abs] at k
      simp only [ev, mul_zero, add_zero, Int.cast_neg] at k
      have := abs_sub_abs_le_abs_sub (M : ℝ) (M + (ev Q t - M))
      rw [show (M : ℝ) - (M + (ev Q t - M)) = -(ev Q t + -M) by ring, abs_neg, show (M : ℝ) + (ev Q t - M) = ev Q t by ring] at this
      linarith only [this, k]
    · exact lowOK_spec ht l (b + a) h5 (by push_cast; exact not_le.1 h6)

/-! ## The errors together -/

/-- The error and the bounds, in units of `2^-K`: `V` the computed value, `G` the function, `T` the quotient of the Taylor
polynomial and `W` that of the row. -/
theorem errs {V G g f z T W E B L d r : ℝ} (h1 : |G - g - z * T| ≤ |z| * B) (h2 : |V - (f + z * W)| ≤ |z| * L + d)
    (h3 : |T - W| ≤ E) (h4 : |f - g| ≤ r) : |V - G| ≤ r + d + |z| * (E + B + L) := by
  have e : V - G = (V - (f + z * W)) + (f - g) - z * (T - W) - (G - g - z * T) := by ring
  have h5 : |z * (T - W)| ≤ |z| * E := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg z)
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) h1).trans ?_)
  have := (abs_add_le (V - (f + z * W)) (f - g)).trans (add_le_add h2 h4)
  linarith only [this, h5]

theorem rel_reg {V G g z T B S e q w m r : ℝ} (h : |V - G| ≤ e + |z| * S) (h1 : |G - g - z * T| ≤ |z| * B)
    (hz : |z| ≤ w) (hz1 : |z| ≤ 1) (hg : |g - q| ≤ r) (hm : m ≤ |q + z * T|) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hc : (e + w * S) * 2 ^ 26 + r + B ≤ m) : |V - G| ≤ 1 / 2 ^ 26 * |G| := by
  have h2 : |q + z * T| ≤ |G| + r + B := by
    rw [show q + z * T = G - (G - g - z * T) - (g - q) by ring]
    have := abs_sub (G - (G - g - z * T)) (g - q)
    have k := abs_sub G (G - g - z * T)
    have := mul_le_of_le_one_left hB hz1
    linarith only [‹|G - (G - g - z * T) - (g - q)| ≤ _›, k, this, h1, hg]
  have h3 := mul_le_mul_of_nonneg_right hz hS
  have h4 : |V - G| * 2 ^ 26 ≤ |G| := by linarith only [h, h3, h2, hm, hc]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact h4

theorem rel_zero {V G g z T B S e m r k : ℝ} (h : |V - G| ≤ e + |z| * S) (h1 : |G - g - z * T| ≤ |z| * B)
    (hk : 1 ≤ |z| * k) (hg : |g| ≤ r) (hm : m ≤ |T|) (he : 0 ≤ e)
    (hc : (e * k + S) * 2 ^ 26 + B + r * k ≤ m) : |V - G| ≤ 1 / 2 ^ 26 * |G| := by
  have z0 := abs_nonneg z
  have r0 := (abs_nonneg g).trans hg
  have h2 : |z| * m ≤ |G| + r + |z| * B := by
    refine (mul_le_mul_of_nonneg_left hm z0).trans ?_
    rw [← abs_mul, show z * T = G - (G - g - z * T) - g by ring]
    have a := abs_sub (G - (G - g - z * T)) g
    have b := abs_sub G (G - g - z * T)
    linarith only [a, b, h1, hg]
  have h3 := mul_le_mul_of_nonneg_left hk he
  have h4 := mul_le_mul_of_nonneg_left hk r0
  have h5 := mul_le_mul_of_nonneg_left hc z0
  have h6 : |V - G| * 2 ^ 26 ≤ |G| := by linarith only [h, h2, h3, h4, h5]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact h6

/-- The sizes that `rel_reg` and `rel_zero` leave. -/
theorem low_reg {G g z T B S e q w m r : ℝ} (h1 : |G - g - z * T| ≤ |z| * B) (hz1 : |z| ≤ 1) (hg : |g - q| ≤ r)
    (hm : m ≤ |q + z * T|) (hB : 0 ≤ B) (he : 0 ≤ e) (hc : (e + w * S) * 2 ^ 26 + r + B ≤ m) : w * S * 2 ^ 26 ≤ |G| := by
  have a := abs_sub (G - (G - g - z * T)) (g - q)
  have b := abs_sub G (G - g - z * T)
  rw [show G - (G - g - z * T) - (g - q) = q + z * T by ring] at a
  have := mul_le_of_le_one_left hB hz1
  linarith only [a, b, this, h1, hg, hm, he, hc]

theorem low_zero {G g z T B S e m r k : ℝ} (h1 : |G - g - z * T| ≤ |z| * B)
    (hk : 1 ≤ |z| * k) (k0 : 0 < k) (hg : |g| ≤ r) (hm : m ≤ |T|) (he : 0 ≤ e)
    (hc : (e * k + S) * 2 ^ 26 + B + r * k ≤ m) : |z| * S * 2 ^ 26 ≤ |G| := by
  have z0 := abs_nonneg z
  have r0 := (abs_nonneg g).trans hg
  have h2 : |z| * m ≤ |G| + r + |z| * B := by
    refine (mul_le_mul_of_nonneg_left hm z0).trans ?_
    rw [← abs_mul, show z * T = G - (G - g - z * T) - g by ring]
    have a := abs_sub (G - (G - g - z * T)) g
    have b := abs_sub G (G - g - z * T)
    linarith only [a, b, h1, hg]
  have h4 := mul_le_mul_of_nonneg_left hk r0
  have h5 := mul_le_mul_of_nonneg_left hc z0
  have h6 : 0 ≤ |z| * (e * k) := mul_nonneg z0 (mul_nonneg he k0.le)
  linarith only [h2, h4, h5, h6]

/-! ## The check -/

/-- What the generator gives for a row: `c = a/2^j`, the ends `lo/2^g`, `hi/2^g`, the window `[b - w, b + w]/2^s` of `z`, the
terms `n`, the bounds `R` of the residual and `E` of the difference of the coefficients, the pieces with their lower bound `m`,
and whether `c` is next to a zero, then no argument is nearer than `2^-μ`. -/
structure Cell where
  a : ℕ
  j : ℕ
  lo : ℕ
  hi : ℕ
  g : ℕ
  s : ℕ
  b : ℤ
  w : ℤ
  n : ℕ
  R : ℕ
  E : ℕ
  m : ℕ
  l : List (ℤ × ℤ × ℤ)
  z : Bool
  μ : ℕ

/-- The polynomial of `f₀` or of `f₁ = -f₀'`. -/
def polF (o : Bool) (p : List ℤ) : List ℤ := if o then smul (-1) (Poly.deriv p) else p

/-- The check, with the balls `F₀`, `F₁` of the values at `c`, the value `f` and the coefficients `P` of the row, all in
units of `2^-K`. -/
def cellOK (K : ℕ) (o : Bool) (F₀ F₁ : B) (f : ℤ) (P : List ℤ) (C : Cell) : Bool :=
  force (tayL C.a C.j C.n F₀.m (-F₁.m)) fun p => force (polF o p) fun q =>
    forceN (max F₀.r F₁.r) fun r => forceN (63 * r + 44 * (C.R / 2 ^ C.j + 1)) fun B =>
    forceN ((f - q.headD 0).natAbs + r) fun d => forceN (d + f.natAbs / 2 ^ 51 + 3) fun e =>
    forceN (C.E + B + (l1 P + 2 ^ K) / 2 ^ 44 + 1) fun S =>
    decide (2 ^ C.g ≤ 2 * C.lo) && decide (C.lo * 2 ^ C.j ≤ C.a * 2 ^ C.g) && decide (C.a * 2 ^ C.g ≤ C.hi * 2 ^ C.j) &&
    decide (C.hi * 2 ^ C.j ≤ C.a * 2 ^ C.g + 2 ^ C.j * 2 ^ C.g) && decide (C.a * 2 ^ C.g ≤ C.lo * 2 ^ C.j + 2 ^ C.j * 2 ^ C.g) &&
    decide ((C.b - C.w) * 2 ^ (C.j + C.g) < ((C.lo * 2 ^ C.j : ℕ) - (C.a * 2 ^ C.g : ℕ) : ℤ) * 2 ^ C.s) &&
    decide (((C.hi * 2 ^ C.j : ℕ) - (C.a * 2 ^ C.g : ℕ) : ℤ) * 2 ^ C.s ≤ (C.b + C.w) * 2 ^ (C.j + C.g)) &&
    supIv C.s C.b C.w (resP C.a C.j p) C.R && supIv C.s C.b C.w (add q.tail (smul (-1) P)) C.E &&
    (if C.z then
      lowOK C.s q.tail C.m (C.b + C.w) C.l (C.b - C.w) &&
        decide ((e * 2 ^ C.μ + S) * 2 ^ 26 + B + (f.natAbs + d) * 2 ^ C.μ ≤ C.m)
    else
      lowOK C.s q C.m (C.b + C.w) C.l (C.b - C.w) &&
        decide ((e * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * S) * 2 ^ 26 + (r + B) * 2 ^ C.s ≤ C.m * 2 ^ C.s))

/-- `|z| ≤ 1`. -/
theorem cell_z {a j lo hi g : ℕ} (h3 : lo * 2 ^ j ≤ a * 2 ^ g) (h4 : a * 2 ^ g ≤ hi * 2 ^ j)
    (h1 : hi * 2 ^ j ≤ a * 2 ^ g + 2 ^ j * 2 ^ g) (h2 : a * 2 ^ g ≤ lo * 2 ^ j + 2 ^ j * 2 ^ g) :
    -1 ≤ (lo : ℝ) / 2 ^ g - a / 2 ^ j ∧ (lo : ℝ) / 2 ^ g - a / 2 ^ j ≤ 0 ∧ (hi : ℝ) / 2 ^ g - a / 2 ^ j ≤ 1 ∧
      0 ≤ (hi : ℝ) / 2 ^ g - a / 2 ^ j := by
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hg : (0 : ℝ) < 2 ^ g := by positivity
  have h1' : (hi : ℝ) * 2 ^ j ≤ a * 2 ^ g + 2 ^ j * 2 ^ g := by exact_mod_cast h1
  have h2' : (a : ℝ) * 2 ^ g ≤ lo * 2 ^ j + 2 ^ j * 2 ^ g := by exact_mod_cast h2
  have h3' : (lo : ℝ) * 2 ^ j ≤ a * 2 ^ g := by exact_mod_cast h3
  have h4' : (a : ℝ) * 2 ^ g ≤ hi * 2 ^ j := by exact_mod_cast h4
  have e : ∀ u : ℝ, u / 2 ^ g - a / 2 ^ j = (u * 2 ^ j - a * 2 ^ g) / (2 ^ j * 2 ^ g) := fun u => by field_simp
  have hp := mul_pos hj hg
  rw [e, e, le_div_iff₀ hp, div_le_iff₀ hp, div_le_iff₀ hp, le_div_iff₀ hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1', h2', h3', h4']

/-- The window. -/
theorem cell_w {a j g s u : ℕ} {t : ℤ} :
    ((t * 2 ^ (j + g) < ((u * 2 ^ j : ℕ) - (a * 2 ^ g : ℕ) : ℤ) * 2 ^ s) → (t : ℝ) / 2 ^ s < (u : ℝ) / 2 ^ g - a / 2 ^ j) ∧
    ((((u * 2 ^ j : ℕ) - (a * 2 ^ g : ℕ) : ℤ) * 2 ^ s ≤ t * 2 ^ (j + g)) → (u : ℝ) / 2 ^ g - a / 2 ^ j ≤ (t : ℝ) / 2 ^ s) := by
  have e : (u : ℝ) / 2 ^ g - a / 2 ^ j = (u * 2 ^ j - a * 2 ^ g) / 2 ^ (j + g) := by rw [pow_add]; field_simp
  constructor <;> intro h
  · have h' := (Int.cast_lt (R := ℝ)).2 h
    push_cast at h'
    rw [e, div_lt_div_iff₀ (by positivity) (by positivity)]; exact h'
  · have h' := (Int.cast_le (R := ℝ)).2 h
    push_cast at h'
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]; exact h'

/-- A number `n/2^24` is not near `c = a/2^j`. -/
theorem cell_grid {a j μ : ℕ} (hj : 24 ≤ j) (h1 : 2 ^ j ≤ a % 2 ^ (j - 24) * 2 ^ μ)
    (h2 : 2 ^ j ≤ (2 ^ (j - 24) - a % 2 ^ (j - 24)) * 2 ^ μ) {x : ℝ} {n : ℤ} (hn : 2 ^ 24 * x = n) :
    1 ≤ |x - a / 2 ^ j| * 2 ^ μ := by
  set M := 2 ^ (j - 24) with hM
  have hMj : 2 ^ j = M * 2 ^ 24 := by rw [hM, ← pow_add]; congr 1; omega
  have hr : a % M < M := Nat.mod_lt _ (by positivity)
  have hdm := Nat.div_add_mod a M
  set q := a / M
  set t := a % M
  -- `2^j·(x - c) = (n - q)·M - t`
  have key : (2 : ℝ) ^ j * (x - a / 2 ^ j) = ((n - q) * M - t : ℤ) := by
    have e1 : (2 : ℝ) ^ j * (x - a / 2 ^ j) = 2 ^ j * x - a := by field_simp
    have e2 : (2 : ℝ) ^ j = M * 2 ^ 24 := by exact_mod_cast hMj
    have e3 : (a : ℝ) = M * q + t := by exact_mod_cast hdm.symm
    rw [e1, e2, mul_assoc, hn, e3]; push_cast; ring
  have h3 : ((min t (M - t) : ℕ) : ℤ) ≤ |(n - q) * M - t| := by
    have hM0 : (0 : ℤ) < M := by positivity
    have ht : (t : ℤ) ≤ M := by exact_mod_cast hr.le
    have hmt : ((M - t : ℕ) : ℤ) = M - t := by push_cast [hr.le]; ring
    rcases le_or_gt (n - q) 0 with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h hM0.le
      have m1 : ((min t (M - t) : ℕ) : ℤ) ≤ t := by exact_mod_cast min_le_left _ _
      have := neg_le_abs ((n - q) * M - t : ℤ)
      linarith only [m1, this, ‹(n - q) * (M : ℤ) ≤ 0›]
    · have h' : (1 : ℤ) ≤ n - q := h
      have := mul_le_mul_of_nonneg_right h' hM0.le
      have m1 : ((min t (M - t) : ℕ) : ℤ) ≤ (M - t : ℕ) := by exact_mod_cast min_le_right _ _
      have := le_abs_self ((n - q) * M - t : ℤ)
      linarith only [m1, this, ‹1 * (M : ℤ) ≤ (n - q) * M›, hmt]
  have h4 : 2 ^ j ≤ min t (M - t) * 2 ^ μ := by
    rcases min_choice t (M - t) with h | h <;> rw [h]
    · exact h1
    · exact h2
  have h5 : (2 : ℝ) ^ j ≤ ((min t (M - t) : ℕ) : ℝ) * 2 ^ μ := by exact_mod_cast h4
  have h6 : ((min t (M - t) : ℕ) : ℝ) ≤ |(2 : ℝ) ^ j * (x - a / 2 ^ j)| := by rw [key]; exact_mod_cast h3
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at h6
  have h7 := h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 2 ^ μ))
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ j)
  linarith only [h7]

/-- The function of a row. -/
def fnR (o : Bool) (f₀ f₁ : ℝ → ℝ) : ℝ → ℝ := if o then f₁ else f₀

/-- `near`, for `polF`, with a bound of the residual on the window. -/
theorem near_pol {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {K : ℕ} (o : Bool) {F₀ F₁ : B} {a j n R s : ℕ} {b w : ℤ} {z₀ z₁ : ℝ}
    (h0 : -1 ≤ z₀) (h0' : z₀ ≤ 0) (h1 : z₁ ≤ 1) (h1' : 0 ≤ z₁) (hc : 1 / 2 ≤ (a : ℝ) / 2 ^ j + z₀)
    (i0 : In K F₀ (f₀ (a / 2 ^ j))) (i1 : In K F₁ (f₁ (a / 2 ^ j)))
    (hR : ∀ t : ℝ, ((b : ℝ) - w) / 2 ^ s ≤ t → t ≤ ((b : ℝ) + w) / 2 ^ s → |ev (resP a j (tayL a j n F₀.m (-F₁.m))) t| ≤ R) (w0 : ((b : ℝ) - w) / 2 ^ s ≤ z₀) (w1 : z₁ ≤ ((b : ℝ) + w) / 2 ^ s)
    {z : ℝ} (hz : z ∈ Icc z₀ z₁) : let q := polF o (tayL a j n F₀.m (-F₁.m))
    |2 ^ K * fnR o f₀ f₁ (a / 2 ^ j + z) - 2 ^ K * fnR o f₀ f₁ (a / 2 ^ j) - z * ev q.tail z| ≤
        |z| * ((63 * max F₀.r F₁.r + 44 * (R / 2 ^ j + 1) : ℕ) : ℝ) ∧
      |2 ^ K * fnR o f₀ f₁ (a / 2 ^ j) - q.headD 0| ≤ ((max F₀.r F₁.r : ℕ) : ℝ) := by
  intro q
  set p := tayL a j n F₀.m (-F₁.m) with hp
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  set r := max F₀.r F₁.r with hr
  have r0 : (F₀.r : ℝ) ≤ r := by exact_mod_cast le_max_left _ _
  have r1 : (F₁.r : ℝ) ≤ r := by exact_mod_cast le_max_right _ _
  have p0 : ev p 0 = F₀.m := by simp [hp, tayL, ev]
  have p1 : ev (Poly.deriv p) 0 = -F₁.m := by simp [hp, tayL, Poly.deriv, derivFrom, ev]
  have hR' : ((R : ℝ) / 2 ^ j) ≤ ((R / 2 ^ j + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hj]
    have := Nat.lt_div_mul_add (a := R) (b := 2 ^ j) (by positivity)
    have h' : R ≤ (R / 2 ^ j + 1) * 2 ^ j := by rw [Nat.add_mul, one_mul]; exact this.le
    exact_mod_cast h'
  have sc : ∀ {u e : ℝ}, |2 ^ K * u| ≤ e → |u| ≤ e / 2 ^ K := fun {u e} h => by
    rw [abs_mul, abs_of_pos hK] at h; rw [le_div_iff₀ hK, mul_comm]; exact h
  obtain ⟨n0, n1⟩ := near hs h0 h0' h1 h1' hc (p := fun z => ev p z / 2 ^ K) (p' := fun z => ev (Poly.deriv p) z / 2 ^ K)
    (p'' := fun z => ev (Poly.deriv (Poly.deriv p)) z / 2 ^ K) (fun z => (hasDerivAt_ev p z).div_const _)
    (fun z => (hasDerivAt_ev _ z).div_const _) (δ := r / 2 ^ K) (ε := ((R / 2 ^ j + 1 : ℕ) : ℝ) / 2 ^ K) (by positivity)
    (fun t ht => sc (by
      have k := hR t (w0.trans ht.1) (ht.2.trans w1)
      rw [ev_resP, abs_mul, abs_of_pos hj, ← le_div_iff₀' hj] at k
      refine le_trans (le_of_eq ?_) (k.trans hR')
      congr 1; field_simp))
    (sc (by
      rw [p0, mul_sub, mul_div_cancel₀ _ hK.ne']; exact (show |2 ^ K * f₀ (a / 2 ^ j) - F₀.m| ≤ _ from i0).trans r0))
    (sc (by
      rw [p1, mul_add, mul_div_cancel₀ _ hK.ne', ← sub_eq_add_neg]
      exact (show |2 ^ K * f₁ (a / 2 ^ j) - F₁.m| ≤ _ from i1).trans r1)) z hz
  have z0 := abs_nonneg z
  have R0 : (0 : ℝ) ≤ ((R / 2 ^ j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have rr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have tl : ∀ q : List ℤ, ev q z - q.headD 0 = z * ev q.tail z := fun q => by cases q <;> simp [ev]
  have hd : ∀ q : List ℤ, ev q 0 = q.headD 0 := fun q => by cases q <;> simp [ev]
  have up : ∀ {u e : ℝ}, |u| ≤ |z| * e → |2 ^ K * u| ≤ |z| * (2 ^ K * e) := fun {u e} h => by
    rw [abs_mul, abs_of_pos hK, mul_left_comm]; exact mul_le_mul_of_nonneg_left h hK.le
  cases o with
  | false =>
    refine ⟨?_, ?_⟩
    · have k := up n0
      rw [show 2 ^ K * (f₀ (a / 2 ^ j + z) - f₀ (a / 2 ^ j) - (ev p z / 2 ^ K - ev p 0 / 2 ^ K)) =
        2 ^ K * f₀ (a / 2 ^ j + z) - 2 ^ K * f₀ (a / 2 ^ j) - (ev p z - ev p 0) by field_simp, hd, tl] at k
      refine (show |2 ^ K * f₀ (a / 2 ^ j + z) - 2 ^ K * f₀ (a / 2 ^ j) - z * ev p.tail z| ≤ _ from k).trans
        (mul_le_mul_of_nonneg_left ?_ z0)
      rw [show 2 ^ K * (21 * (r / 2 ^ K) + 14 * (((R / 2 ^ j + 1 : ℕ) : ℝ) / 2 ^ K)) = 21 * (r : ℝ) + 14 * ((R / 2 ^ j + 1 : ℕ) : ℝ) by
        field_simp]
      push_cast at R0 ⊢; linarith only [R0, rr]
    · have : ((p.headD 0 : ℤ) : ℝ) = F₀.m := by rw [← hd, p0]
      show |2 ^ K * f₀ (a / 2 ^ j) - ((p.headD 0 : ℤ) : ℝ)| ≤ _
      rw [this]; exact (show |2 ^ K * f₀ (a / 2 ^ j) - F₀.m| ≤ _ from i0).trans r0
  | true =>
    have e : ∀ t, ev (smul (-1) (Poly.deriv p)) t = -ev (Poly.deriv p) t := fun t => by rw [ev_smul]; push_cast; ring
    refine ⟨?_, ?_⟩
    · have k := up n1
      rw [show 2 ^ K * (f₁ (a / 2 ^ j + z) - f₁ (a / 2 ^ j) + (ev (Poly.deriv p) z / 2 ^ K - ev (Poly.deriv p) 0 / 2 ^ K)) =
        2 ^ K * f₁ (a / 2 ^ j + z) - 2 ^ K * f₁ (a / 2 ^ j) - (-ev (Poly.deriv p) z - -ev (Poly.deriv p) 0) by field_simp; ring,
        ← e, ← e, hd, tl] at k
      refine (show |2 ^ K * f₁ (a / 2 ^ j + z) - 2 ^ K * f₁ (a / 2 ^ j) - z * ev (smul (-1) (Poly.deriv p)).tail z| ≤ _ from k).trans
        (mul_le_mul_of_nonneg_left (le_of_eq ?_) z0)
      push_cast; field_simp
    · have : (((smul (-1) (Poly.deriv p)).headD 0 : ℤ) : ℝ) = F₁.m := by rw [← hd, e, p1, neg_neg]
      show |2 ^ K * f₁ (a / 2 ^ j) - (((smul (-1) (Poly.deriv p)).headD 0 : ℤ) : ℝ)| ≤ _
      rw [this]; exact (show |2 ^ K * f₁ (a / 2 ^ j) - F₁.m| ≤ _ from i1).trans r1

/-- For a row with a zero next to `c`: no multiple of `2^-24` is nearer to `c` than `2^-μ`. -/
def gridOK (C : Cell) : Bool :=
  !C.z || (decide (24 ≤ C.j) && decide (2 ^ C.j ≤ C.a % 2 ^ (C.j - 24) * 2 ^ C.μ) &&
    decide (2 ^ C.j ≤ (2 ^ (C.j - 24) - C.a % 2 ^ (C.j - 24)) * 2 ^ C.μ))

/-- What an argument is from `c` at least. -/
theorem gridOK_spec {C : Cell} (h : gridOK C = true) {x : ℝ} (hn : ∃ n : ℤ, 2 ^ 24 * x = n) (hz : C.z = true) :
    1 ≤ |x - C.a / 2 ^ C.j| * 2 ^ C.μ := by
  simp only [gridOK, hz, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨b2, b3⟩, b4⟩ := h
  obtain ⟨n, hn⟩ := hn
  exact cell_grid b2 b3 b4 hn

/-- A lower bound of the function at the distance `z` of the center is `lowC C z·(E·2^26/2^K)`. -/
noncomputable def lowC (C : Cell) (z : ℝ) : ℝ := if C.z then |z| else (C.b.natAbs + C.w.natAbs : ℕ) / 2 ^ C.s

/-- **A row**: a value `v` within the rounding errors of `f + z·P(z)`, against the function. -/
theorem cell_spec {K : ℕ} (hK : K ≤ 190) {o : Bool} {F₀ F₁ : B} {f : ℤ} {P : List ℤ} {C : Cell}
    (h : cellOK K o F₀ F₁ f P C = true) {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) (i0 : In K F₀ (f₀ (C.a / 2 ^ C.j)))
    (i1 : In K F₁ (f₁ (C.a / 2 ^ C.j))) {x v : ℝ} (hx : (C.lo : ℝ) / 2 ^ C.g ≤ x) (hx' : x ≤ (C.hi : ℝ) / 2 ^ C.g)
    (hn : C.z = true → 1 ≤ |x - C.a / 2 ^ C.j| * 2 ^ C.μ) : |x - C.a / 2 ^ C.j| ≤ 1 ∧ lowC C (x - C.a / 2 ^ C.j) * (C.E * 2 ^ 26 / 2 ^ K) ≤ |fnR o f₀ f₁ x| ∧
      (|v - (f / 2 ^ K + (x - C.a / 2 ^ C.j) * (ev P (x - C.a / 2 ^ C.j) / 2 ^ K))| ≤
        |x - C.a / 2 ^ C.j| * ((l1 P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ) / 2 ^ K| / 2 ^ 51 + 1 / 2 ^ 190 →
      |v - fnR o f₀ f₁ x| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ x|) := by
  simp only [cellOK, force_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  obtain ⟨z1, z2, z3, z4⟩ := cell_z a1 a2 a3 a4
  have e1 := cell_w.1 a5
  have e2 := cell_w.2 a6
  push_cast at e1 e2
  set c := (C.a : ℝ) / 2 ^ C.j with hc
  set z := x - c with hz
  have hz0 : (C.lo : ℝ) / 2 ^ C.g - c ≤ z := by rw [hz]; linarith only [hx]
  have hz1 : z ≤ (C.hi : ℝ) / 2 ^ C.g - c := by rw [hz]; linarith only [hx']
  have hzz : |z| ≤ 1 := abs_le.2 ⟨z1.trans hz0, hz1.trans z3⟩
  refine ⟨hzz, ?_⟩
  have hlo : 1 / 2 ≤ c + ((C.lo : ℝ) / 2 ^ C.g - c) := by
    have h0 : (2 : ℝ) ^ C.g ≤ 2 * C.lo := by exact_mod_cast a0
    rw [add_sub_cancel, div_le_div_iff₀ two_pos (by positivity)]; linarith only [h0]
  obtain ⟨n1, n2⟩ := near_pol hs (K := K) o z1 z2 z3 z4 hlo i0 i1 (fun _ => supIv_spec a7) e1.le e2 (z := z) ⟨hz0, hz1⟩
  rw [show c + z = x by rw [hz]; ring] at n1
  set q := polF o (tayL C.a C.j C.n F₀.m (-F₁.m))
  have k8 := supIv_spec a8 (e1.le.trans hz0) (hz1.trans e2)
  rw [ev_add, ev_smul, show ev q.tail z + ((-1 : ℤ) : ℝ) * ev P z = ev q.tail z - ev P z by push_cast; ring] at k8
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  set G := 2 ^ K * fnR o f₀ f₁ x with hG
  set g := 2 ^ K * fnR o f₀ f₁ c
  set r := max F₀.r F₁.r
  set B := 63 * r + 44 * (C.R / 2 ^ C.j + 1)
  set d := (f - q.headD 0).natAbs + r with hd
  -- the errors in units of `2^-K`
  have q1 : (|v - (f / 2 ^ K + z * (ev P z / 2 ^ K))| ≤
        |z| * ((l1 P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ) / 2 ^ K| / 2 ^ 51 + 1 / 2 ^ 190) → |2 ^ K * v - (f + z * ev P z)| ≤ |z| * (((l1 P + 2 ^ K) / 2 ^ 44 + 1 : ℕ) : ℝ) + ((f.natAbs / 2 ^ 51 + 2 : ℕ) : ℝ) := by
    intro hv
    have u1 := mul_le_mul_of_nonneg_left hv hK0.le
    rw [← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, show (2 : ℝ) ^ K * (v - (f / 2 ^ K + z * (ev P z / 2 ^ K))) =
      2 ^ K * v - (f + z * ev P z) by field_simp] at u1
    have u2 : (2 : ℝ) ^ K * (1 / 2 ^ 190) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hK
    have u3 : ∀ m n : ℕ, (m : ℝ) / 2 ^ n ≤ ((m / 2 ^ n + 1 : ℕ) : ℝ) := fun m n => by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := m) (b := 2 ^ n) (by positivity)
      have h' : m ≤ (m / 2 ^ n + 1) * 2 ^ n := by rw [Nat.add_mul, one_mul]; exact this.le
      exact_mod_cast h'
    have u4 := mul_le_mul_of_nonneg_left (u3 (l1 P + 2 ^ K) 44) (abs_nonneg z)
    have u5 := u3 f.natAbs 51
    rw [Nat.cast_natAbs, Int.cast_abs] at u5
    refine u1.trans ?_
    rw [abs_div, abs_of_pos hK0]
    have u6 : (2 : ℝ) ^ K * (|z| * ((l1 P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ)| / 2 ^ K / 2 ^ 51 + 1 / 2 ^ 190) =
        |z| * (((l1 P + 2 ^ K : ℕ) : ℝ) / 2 ^ 44) + |(f : ℝ)| / 2 ^ 51 + 2 ^ K * (1 / 2 ^ 190) := by
      push_cast; field_simp
    rw [u6]
    rw [Nat.cast_add _ 1, Nat.cast_one] at u5
    rw [Nat.cast_add _ 2, Nat.cast_ofNat]
    linarith only [u2, u4, u5]
  have q2 : |(f : ℝ) - g| ≤ d := by
    rw [show (f : ℝ) - g = (f - (q.headD 0 : ℤ)) - (g - (q.headD 0 : ℤ)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [hd, Nat.cast_add, Nat.cast_natAbs]
    push_cast at n2 ⊢
    exact add_le_add le_rfl n2
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have done : |2 ^ K * v - G| ≤ 1 / 2 ^ 26 * |G| → |v - fnR o f₀ f₁ x| ≤ 1 / 2 ^ 26 * |fnR o f₀ f₁ x| := fun h => by
    rw [hG, ← mul_sub, abs_mul, abs_mul, abs_of_pos hK0, mul_left_comm] at h
    exact le_of_mul_le_mul_left h hK0
  set S := C.E + B + (l1 P + 2 ^ K) / 2 ^ 44 + 1 with hS
  have q4 : (|v - (f / 2 ^ K + z * (ev P z / 2 ^ K))| ≤
      |z| * ((l1 P / 2 ^ K + 1) / 2 ^ 44) + |(f : ℝ) / 2 ^ K| / 2 ^ 51 + 1 / 2 ^ 190) →
      |2 ^ K * v - G| ≤ ((d + f.natAbs / 2 ^ 51 + 3 : ℕ) : ℝ) + |z| * (S : ℕ) := by
    intro hv
    refine (errs n1 (q1 hv) k8 q2).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg z)))
    · rw [← Nat.cast_add]; exact_mod_cast (by omega : d + (f.natAbs / 2 ^ 51 + 2) ≤ d + f.natAbs / 2 ^ 51 + 3)
    · rw [hS, ← Nat.cast_add, ← Nat.cast_add]; congr 1
  have S0 : (0 : ℝ) ≤ (S : ℕ) := Nat.cast_nonneg _
  have S1 : (C.E : ℝ) ≤ (S : ℕ) := by exact_mod_cast (by rw [hS, Nat.add_assoc, Nat.add_assoc]; exact Nat.le_add_right _ _ : C.E ≤ S)
  have low : ∀ t : ℝ, 0 ≤ t → t * (S : ℕ) * 2 ^ 26 ≤ |G| → t * (C.E * 2 ^ 26 / 2 ^ K) ≤ |fnR o f₀ f₁ x| := fun t t0 h => by
    rw [hG, abs_mul, abs_of_pos hK0] at h
    have := mul_le_mul_of_nonneg_left S1 t0
    refine le_of_mul_le_mul_left ?_ hK0
    rw [show (2 : ℝ) ^ K * (t * (C.E * 2 ^ 26 / 2 ^ K)) = t * C.E * 2 ^ 26 by field_simp]
    linarith only [this, h]
  set e := d + f.natAbs / 2 ^ 51 + 3
  have ht : z ≤ ((C.b + C.w : ℤ) : ℝ) / 2 ^ C.s := by push_cast; exact hz1.trans e2
  have ht' : ((C.b - C.w : ℤ) : ℝ) / 2 ^ C.s < z := by push_cast; exact e1.trans_le hz0
  clear_value S e B d
  cases hCz : C.z with
  | true =>
    simp only [hCz, ite_true, Bool.and_eq_true, decide_eq_true_eq] at a9
    obtain ⟨b1, b5⟩ := a9
    have k1 := hn hCz
    have b5' : (((e * 2 ^ C.μ + S) * 2 ^ 26 + B + (f.natAbs + d) * 2 ^ C.μ : ℕ) : ℝ) ≤ C.m := by exact_mod_cast b5
    have g1 : |g| ≤ ((f.natAbs + d : ℕ) : ℝ) := by
      rw [show g = f - (f - g) by ring]
      refine (abs_sub _ _).trans ?_
      rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; exact add_le_add le_rfl q2
    have g2 : (((e : ℕ) : ℝ) * 2 ^ C.μ + (S : ℕ)) * 2 ^ 26 + B + ((f.natAbs + d : ℕ) : ℝ) * 2 ^ C.μ ≤ C.m := by
      push_cast at b5' ⊢; norm_num at b5' ⊢; exact b5'
    have g3 := lowOK_spec ht _ _ b1 ht'
    refine ⟨?_, fun hv => done (rel_zero (q4 hv) n1 k1 g1 g3 (Nat.cast_nonneg _) g2)⟩
    rw [lowC, ite_eq_left hCz]
    exact low _ (abs_nonneg z) (low_zero n1 k1 (by positivity) g1 g3 (Nat.cast_nonneg _) g2)
  | false =>
    simp only [hCz, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at a9
    obtain ⟨b1, b2⟩ := a9
    have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
    have b2' : ((((e * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * S) * 2 ^ 26 + (r + B) * 2 ^ C.s : ℕ)) : ℝ) ≤ (C.m * 2 ^ C.s : ℕ) := by
      exact_mod_cast b2
    set w := ((C.b.natAbs + C.w.natAbs : ℕ) : ℝ) / 2 ^ C.s with hw
    have g1 : |z| ≤ w := by
      rw [le_div_iff₀ hs0, ← abs_of_pos hs0, ← abs_mul, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs,
        Int.cast_abs]
      rw [le_div_iff₀ hs0] at ht
      rw [div_lt_iff₀ hs0] at ht'
      push_cast at ht ht'
      rw [abs_le]
      constructor <;> linarith only [ht, ht', neg_abs_le (C.b : ℝ), le_abs_self (C.b : ℝ), neg_abs_le (C.w : ℝ), le_abs_self (C.w : ℝ)]
    have g2 : (C.m : ℝ) ≤ |((q.headD 0 : ℤ) : ℝ) + z * ev q.tail z| := by
      have k := lowOK_spec ht _ _ b1 ht'
      have : ev q z = (q.headD 0 : ℤ) + z * ev q.tail z := by cases q <;> simp [ev]
      rwa [this] at k
    have g3 : (((e : ℕ) : ℝ) + w * (S : ℕ)) * 2 ^ 26 + r + B ≤ C.m := by
      refine le_of_mul_le_mul_right ?_ hs0
      rw [hw]
      push_cast at b2' ⊢
      refine le_trans (le_of_eq ?_) b2'
      field_simp; ring
    refine ⟨?_, fun hv => done (rel_reg (q4 hv) n1 g1 hzz n2 g2 B0 S0 g3)⟩
    rw [lowC, ite_eq_right (by rw [hCz]; decide)]
    exact low w (by positivity) (low_reg n1 hzz n2 g2 B0 (Nat.cast_nonneg _) g3)

end Mathri.Special.BesselJ
