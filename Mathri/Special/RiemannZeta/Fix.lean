/-
Fixed-point models of functions on `[-1, 1]`: an integer polynomial `p` and an error `e` in units of
`2^-K` (`IMod`), with `|2^K·f x - p x| ≤ e` for `|x| ≤ 1` (`IOk`). The kernel computes them with integer
arithmetic alone (`Mathri.Poly`), each step rounding the coefficients down and counting the loss:

* `iadd`, `iscale a b` (by the rational `a/b`), `imul`, `itake` (drops the high coefficients), `ilin`
  (multiplies by `b + a·x`);
* `iexp K L n`: `e^(-x·l)` for a real `|l| ≤ 3` within `2^-K` of `L/2^K`, from `n` terms of the series.
-/
module

public import Mathri.Real.PolyBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly

/-- An integer polynomial and an error, in units of `2^-K`. -/
structure IMod where
  p : List ℤ
  e : ℕ

/-- `T` is a model of `f` on `[-1, 1]` in units of `2^-K`. -/
def IOk (K : ℕ) (f : ℝ → ℝ) (T : IMod) : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → |2 ^ K * f x - ev T.p x| ≤ T.e

variable {K : ℕ} {f g : ℝ → ℝ} {A B : IMod}

theorem IOk.congr (h : IOk K f A) (e : ∀ x : ℝ, |x| ≤ 1 → f x = g x) : IOk K g A := fun x hx => by
  rw [← e x hx]; exact h x hx

theorem IOk.mono (h : IOk K f A) {e : ℕ} (he : A.e ≤ e) : IOk K f ⟨A.p, e⟩ := fun x hx =>
  (h x hx).trans (by exact_mod_cast he)

/-- Evaluates the model before the rest of the computation. -/
def iforce {α : Type} (T : IMod) (k : IMod → α) : α := force T.p fun p => forceN T.e fun e => k ⟨p, e⟩

@[simp] theorem iforce_eq {α : Type} (T : IMod) (k : IMod → α) : iforce T k = k T := by
  simp [iforce]

def iadd (A B : IMod) : IMod := ⟨add A.p B.p, A.e + B.e⟩

theorem iadd_ok (hA : IOk K f A) (hB : IOk K g B) : IOk K (fun x => f x + g x) (iadd A B) := by
  intro x hx
  have h1 := hA x hx
  have h2 := hB x hx
  simp only [iadd, ev_add]; push_cast
  rw [show 2 ^ K * (f x + g x) - (ev A.p x + ev B.p x) = (2 ^ K * f x - ev A.p x) +
    (2 ^ K * g x - ev B.p x) by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The coefficients divided by `d`, rounded down. -/
def idiv (d : ℕ) (p : List ℤ) : List ℤ := p.map (· / (d : ℤ))

theorem idiv_err {d : ℕ} (hd : 0 < d) : ∀ (p : List ℤ) {x : ℝ}, |x| ≤ 1 →
    |ev p x / d - ev (idiv d p) x| ≤ p.length
  | [], x, _ => by simp [idiv, ev]
  | a :: p, x, hx => by
    have h := idiv_err hd p hx
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : |(a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
      have hm := Int.emod_add_mul_ediv a d
      have h0 := Int.emod_nonneg a (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos a (by exact_mod_cast hd : (0 : ℤ) < d)
      have hm' : (a : ℝ) = ((a % (d : ℤ) : ℤ) : ℝ) + d * ((a / (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm.symm
      have h0' : (0 : ℝ) ≤ ((a % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
      have h2' : ((a % (d : ℤ) : ℤ) : ℝ) ≤ d := by exact_mod_cast h2.le
      have e : (a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ) = ((a % (d : ℤ) : ℤ) : ℝ) / d := by
        rw [eq_div_iff hdR.ne']
        generalize ((a % (d : ℤ) : ℤ) : ℝ) = r at *
        generalize ((a / (d : ℤ) : ℤ) : ℝ) = q at *
        rw [hm']; field_simp; ring
      rw [e, abs_of_nonneg (div_nonneg h0' hdR.le), div_le_one hdR]; exact h2'
    simp only [idiv, List.map_cons, ev, List.length_cons] at h ⊢
    push_cast at h1 ⊢
    have e : ((a : ℝ) + x * ev p x) / d - (((a / (d : ℤ) : ℤ) : ℝ) + x * ev (p.map (· / (d : ℤ))) x) =
        ((a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ)) + x * (ev p x / d - ev (p.map (· / (d : ℤ))) x) := by ring
    rw [e]
    have h3 : |x * (ev p x / d - ev (p.map (· / (d : ℤ))) x)| ≤ p.length := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h
    have := (abs_add_le _ _).trans (add_le_add h1 h3)
    linarith only [this]

theorem nat_div_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb).le.trans (by rw [mul_comm])

/-- The model times `a/b`. -/
def iscale (a : ℤ) (b : ℕ) (A : IMod) : IMod :=
  ⟨idiv b (smul a A.p), a.natAbs * A.e / b + 1 + A.p.length⟩

theorem iscale_ok (a : ℤ) {b : ℕ} (hb : 0 < b) (hA : IOk K f A) :
    IOk K (fun x => (a : ℝ) / b * f x) (iscale a b A) := by
  intro x hx
  have h1 := hA x hx
  have h2 := idiv_err hb (smul a A.p) hx
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [ev_smul, smul, List.length_map] at h2
  simp only [iscale]
  have h3 := nat_div_le (a.natAbs * A.e) b hb
  have h4 : |(a : ℝ) / b * (2 ^ K * f x - ev A.p x)| ≤ ((a.natAbs * A.e : ℕ) : ℝ) / b := by
    rw [abs_mul, abs_div, abs_of_pos hbR]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hbR.le
  have e : 2 ^ K * ((a : ℝ) / b * f x) - ev (idiv b (smul a A.p)) x =
      (a : ℝ) / b * (2 ^ K * f x - ev A.p x) + ((a : ℝ) * ev A.p x / b - ev (idiv b (smul a A.p)) x) := by
    ring
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add (h4.trans h3) h2)).trans (le_of_eq ?_)
  push_cast; ring

/-- The product. -/
def imul (K : ℕ) (A B : IMod) : IMod :=
  ⟨idiv (2 ^ K) (mul A.p B.p), (A.e * (l1 B.p + B.e) + l1 A.p * B.e) / 2 ^ K + 1 + (mul A.p B.p).length⟩

theorem imul_ok (hA : IOk K f A) (hB : IOk K g B) : IOk K (fun x => f x * g x) (imul K A B) := by
  intro x hx
  have ha := hA x hx
  have hb := hB x hx
  have pa := ev_le_l1 A.p hx
  have pb := ev_le_l1 B.p hx
  have h2 := idiv_err (d := 2 ^ K) (by positivity) (mul A.p B.p) hx
  rw [ev_mul] at h2
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have h3 := nat_div_le (A.e * (l1 B.p + B.e) + l1 A.p * B.e) (2 ^ K) (by positivity)
  simp only [imul]
  set a := 2 ^ K * f x
  set b := 2 ^ K * g x
  have hbb : |b| ≤ l1 B.p + B.e := by
    have := abs_sub_abs_le_abs_sub b (ev B.p x); linarith only [this, hb, pb]
  have h4 : |a * b - ev A.p x * ev B.p x| ≤ A.e * (l1 B.p + B.e) + l1 A.p * B.e := by
    have e : a * b - ev A.p x * ev B.p x = (a - ev A.p x) * b + ev A.p x * (b - ev B.p x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha hbb (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_mul]; exact mul_le_mul pa hb (abs_nonneg _) (Nat.cast_nonneg _)
  have h5 : |a * b / 2 ^ K - ev A.p x * ev B.p x / 2 ^ K| ≤
      ((A.e * (l1 B.p + B.e) + l1 A.p * B.e : ℕ) : ℝ) / 2 ^ K := by
    rw [← sub_div, abs_div, abs_of_pos hK]
    push_cast
    exact div_le_div_of_nonneg_right h4 hK.le
  have e : 2 ^ K * (f x * g x) = a * b / 2 ^ K := by
    simp only [a, b]; field_simp
  rw [e]
  push_cast at h2 h3 h5 ⊢
  have := abs_sub_le (a * b / 2 ^ K) (ev A.p x * ev B.p x / 2 ^ K) (ev (idiv (2 ^ K) (mul A.p B.p)) x)
  linarith only [this, h2, h3, h5]

/-- The first `D` coefficients. -/
def itake (D : ℕ) (A : IMod) : IMod := ⟨A.p.take D, A.e + l1 (A.p.drop D)⟩

private theorem ev_take_drop : ∀ (D : ℕ) (p : List ℤ) (x : ℝ),
    ev p x = ev (p.take D) x + x ^ D * ev (p.drop D) x
  | 0, p, x => by simp [ev]
  | D + 1, [], x => by simp [ev]
  | D + 1, a :: p, x => by
    simp only [List.take_succ_cons, List.drop_succ_cons, ev]
    rw [ev_take_drop D p x]; ring

theorem itake_ok (D : ℕ) (hA : IOk K f A) : IOk K f (itake D A) := by
  intro x hx
  have h := hA x hx
  have h2 := ev_le_l1 (A.p.drop D) hx
  have h3 : |x ^ D * ev (A.p.drop D) x| ≤ l1 (A.p.drop D) := by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans h2
  simp only [itake]; push_cast
  rw [ev_take_drop D] at h
  have e : 2 ^ K * f x - ev (A.p.take D) x =
      (2 ^ K * f x - (ev (A.p.take D) x + x ^ D * ev (A.p.drop D) x)) + x ^ D * ev (A.p.drop D) x := by ring
  rw [e]; exact (abs_add_le _ _).trans (add_le_add h h3)

/-- The model times `b + a·x`. -/
def ilin (b a : ℤ) (A : IMod) : IMod := ⟨mulLin b a A.p, (b.natAbs + a.natAbs) * A.e⟩

theorem ilin_ok (b a : ℤ) (hA : IOk K f A) : IOk K (fun x => (b + a * x) * f x) (ilin b a A) := by
  intro x hx
  have h := hA x hx
  simp only [ilin, ev_mulLin]
  have e : 2 ^ K * ((b + a * x) * f x) - (b + a * x) * ev A.p x = (b + a * x) * (2 ^ K * f x - ev A.p x) := by
    ring
  have h1 : |(b : ℝ) + a * x| ≤ b.natAbs + a.natAbs := by
    refine (abs_add_le _ _).trans (add_le_add (by rw [Nat.cast_natAbs, Int.cast_abs]) ?_)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  rw [e, abs_mul]; push_cast
  exact mul_le_mul h1 h (abs_nonneg _) (by positivity)

/-- A constant within one unit of `c/2^K`. -/
theorem iconst_ok {v : ℝ} {c : ℤ} {e : ℕ} (h : |2 ^ K * v - c| ≤ e) : IOk K (fun _ => v) ⟨[c], e⟩ := by
  intro x _; simpa [ev] using h

/-- `Σ_{i<n} (-l)^(k+i)/(k+i)!·x^i` from the `k`-th coefficient `c`, its error `e`, and `l` within a unit of
`L/2^K`. -/
def expGo (K : ℕ) (L : ℤ) : ℕ → ℕ → ℤ → ℕ → IMod
  | 0, _, _, _ => ⟨[], 0⟩
  | n + 1, k, c, e => forceZ c fun c => forceN e fun e =>
    let r := expGo K L n (k + 1) (-(c * L) / (((k + 1) * 2 ^ K : ℕ) : ℤ))
      ((e * (L.natAbs + 1) + c.natAbs) / ((k + 1) * 2 ^ K) + 2)
    ⟨c :: r.p, e + r.e⟩

/-- The exact coefficient. -/
noncomputable def ec (y : ℝ) (k : ℕ) : ℝ := (-y) ^ k / k.factorial

theorem expGo_ok {K : ℕ} {L : ℤ} {l : ℝ} (hl : |2 ^ K * l - L| ≤ 1) : ∀ (n k : ℕ) (c : ℤ) (e : ℕ),
    |2 ^ K * ec l k - c| ≤ e →
    IOk K (fun x => ∑ i ∈ Finset.range n, ec l (k + i) * x ^ i) (expGo K L n k c e)
  | 0, k, c, e, _ => fun x _ => by simp [expGo, ev]
  | n + 1, k, c, e, hc => by
    have hK : (0 : ℝ) < 2 ^ K := by positivity
    have hd : (0 : ℝ) < (((k + 1) * 2 ^ K : ℕ) : ℝ) := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrec : ec l (k + 1) = ec l k * -l / (k + 1) := by
      unfold ec; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
    have hdiv : |((-(c * L) / (((k + 1) * 2 ^ K : ℕ) : ℤ) : ℤ) : ℝ) - (-(c * L) : ℤ) / (((k + 1) * 2 ^ K : ℕ) : ℝ)|
        ≤ 1 := by
      have := idiv_err (d := (k + 1) * 2 ^ K) (by positivity) [-(c * L)] (x := 0) (by simp)
      simp only [idiv, ev, List.map_cons, List.map_nil, zero_mul, add_zero, List.length_singleton, Nat.cast_one] at this
      rw [abs_sub_comm]; exact this
    have hla : |2 ^ K * l| ≤ L.natAbs + 1 := by
      have := abs_sub_abs_le_abs_sub (2 ^ K * l) L
      rw [Nat.cast_natAbs, Int.cast_abs]; linarith only [this, hl]
    have hstep : |2 ^ K * ec l (k + 1) - (-(c * L) : ℤ) / (((k + 1) * 2 ^ K : ℕ) : ℝ)| ≤
        ((e * (L.natAbs + 1) + c.natAbs : ℕ) : ℝ) / (((k + 1) * 2 ^ K : ℕ) : ℝ) := by
      have e1 : 2 ^ K * ec l (k + 1) - (-(c * L) : ℤ) / (((k + 1) * 2 ^ K : ℕ) : ℝ) =
          -((2 ^ K * ec l k - c) * (2 ^ K * l) + c * (2 ^ K * l - L)) / (((k + 1) * 2 ^ K : ℕ) : ℝ) := by
        rw [hrec]; push_cast; field_simp; ring
      rw [e1, abs_div, abs_neg, abs_of_pos hd]
      refine div_le_div_of_nonneg_right ?_ hd.le
      push_cast
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul hc hla (abs_nonneg _) (Nat.cast_nonneg _)
      · rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hl
    have hq := nat_div_le (e * (L.natAbs + 1) + c.natAbs) ((k + 1) * 2 ^ K) (by positivity)
    have hnext := expGo_ok hl n (k + 1) (-(c * L) / (((k + 1) * 2 ^ K : ℕ) : ℤ))
      ((e * (L.natAbs + 1) + c.natAbs) / ((k + 1) * 2 ^ K) + 2) (by
        have h3 := abs_sub_le (2 ^ K * ec l (k + 1)) ((-(c * L) : ℤ) / (((k + 1) * 2 ^ K : ℕ) : ℝ))
          ((-(c * L) / (((k + 1) * 2 ^ K : ℕ) : ℤ) : ℤ) : ℝ)
        rw [abs_sub_comm] at hdiv
        have h4 := hstep.trans hq
        push_cast at h3 h4 hdiv ⊢
        linarith only [h3, h4, hdiv])
    intro x hx
    have h5 := hnext x hx
    dsimp only at h5
    simp only [expGo, forceZ_eq, forceN_eq, ev]
    rw [Finset.sum_range_succ']
    have e2 : ∑ i ∈ Finset.range n, ec l (k + (i + 1)) * x ^ (i + 1) =
        x * ∑ i ∈ Finset.range n, ec l (k + 1 + i) * x ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by ring, pow_succ]; ring
    rw [e2, pow_zero, mul_one, add_zero]
    generalize ∑ i ∈ Finset.range n, ec l (k + 1 + i) * x ^ i = S at *
    generalize expGo K L n (k + 1) (-(c * L) / (((k + 1) * 2 ^ K : ℕ) : ℤ))
      ((e * (L.natAbs + 1) + c.natAbs) / ((k + 1) * 2 ^ K) + 2) = T at *
    have e3 : 2 ^ K * (x * S + ec l k) - ((c : ℝ) + x * ev T.p x) =
        (2 ^ K * ec l k - c) + x * (2 ^ K * S - ev T.p x) := by ring
    rw [e3]; push_cast
    refine (abs_add_le _ _).trans (add_le_add hc ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h5

theorem exp_rem {t : ℝ} {n : ℕ} (h3 : |t| ≤ 3) (hn : 5 ≤ n) :
    |Real.exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)| ≤ |t| ^ n / n.factorial * 2 := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Complex.exp_bound' (x := (t : ℂ)) (n := n) (by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]; push_cast
    linarith only [h3, h5])
  rw [← Complex.ofReal_exp] at h
  have e : ((∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range n, (t : ℂ) ^ k / (k.factorial : ℂ) := by push_cast; rfl
  rw [← e, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at h
  simpa only [Real.norm_eq_abs] using h

/-- The model of `e^(-x·l)`, `|l| ≤ 3`, with `n` coefficients. -/
def iexp (K : ℕ) (L : ℤ) (n : ℕ) : IMod :=
  let r := expGo K L n 0 (2 ^ K) 0
  ⟨r.p, r.e + (2 ^ K * 3 ^ n * 2 / n.factorial + 1)⟩

theorem iexp_ok {K : ℕ} {L : ℤ} {l : ℝ} (hl : |2 ^ K * l - L| ≤ 1) (h3 : |l| ≤ 3) {n : ℕ} (hn : 5 ≤ n) :
    IOk K (fun x => Real.exp (-(x * l))) (iexp K L n) := by
  intro x hx
  have h1 := expGo_ok hl n 0 (2 ^ K) 0 (by simp [ec]) x hx
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hxl : |-(x * l)| ≤ 3 := by
    rw [abs_neg, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h3
  have e0 : ∑ i ∈ Finset.range n, ec l (0 + i) * x ^ i = ∑ i ∈ Finset.range n, (-(x * l)) ^ i / i.factorial :=
    Finset.sum_congr rfl fun i _ => by unfold ec; rw [zero_add, neg_mul_eq_mul_neg, mul_pow]; ring
  have hf : (0 : ℝ) < n.factorial := by positivity
  have h4 : |Real.exp (-(x * l)) - ∑ i ∈ Finset.range n, (-(x * l)) ^ i / i.factorial| ≤
      3 ^ n / n.factorial * 2 :=
    (exp_rem hxl hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxl n) hf.le) (by norm_num))
  have h5 := nat_div_le (2 ^ K * 3 ^ n * 2) n.factorial (Nat.factorial_pos n)
  dsimp only at h1
  rw [e0] at h1
  simp only [iexp]
  set S := ∑ i ∈ Finset.range n, (-(x * l)) ^ i / (i.factorial : ℝ)
  have h6 : |2 ^ K * (Real.exp (-(x * l)) - S)| ≤ ((2 ^ K * 3 ^ n * 2 : ℕ) : ℝ) / n.factorial := by
    rw [abs_mul, abs_of_pos hK]
    refine (mul_le_mul_of_nonneg_left h4 hK.le).trans (le_of_eq (by push_cast; ring))
  have e3 : 2 ^ K * Real.exp (-(x * l)) - ev (expGo K L n 0 (2 ^ K) 0).p x =
      2 ^ K * (Real.exp (-(x * l)) - S) + (2 ^ K * S - ev (expGo K L n 0 (2 ^ K) 0).p x) := by ring
  rw [e3]
  have := (abs_add_le _ _).trans (add_le_add (h6.trans h5) h1)
  push_cast at this ⊢
  linarith only [this]

end Mathri.Special.RiemannZeta
