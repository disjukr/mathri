/-
Fixed-point models that know the value at 0 and the divided difference apart (`DOk`): the list `a :: p`
with the error `e`, in units of `2^-K`, is a model of `f` where `f x = f 0 + x·g x`, `a` is within `e` of
`f 0` and `p` within `e` of `g`. Where `f 0 = 0` is known, `p` is a model of `f x / x`, which no model of
`f` alone gives: so the trivial zeros of the zeta function and the removable singularity of
`(N^(1-s) - 1)/(s - 1)` are divided out.

The operations: sums (`iadd`), rational factors (`iscale`), factors `b + a·x` (`dlin`), fewer
coefficients (`itake`), and `e^(-x·l)` (`dexp`).
-/
module

public import Mathri.Special.RiemannZeta.Fix

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly

/-- `T` is a model of `f` on `[-1, 1]`, of its value at 0 and of its divided difference. -/
def DOk (K : ℕ) (f : ℝ → ℝ) (T : IMod) : Prop :=
  ∃ g : ℝ → ℝ, (∀ x : ℝ, |x| ≤ 1 → f x = f 0 + x * g x) ∧ |2 ^ K * f 0 - T.p.headD 0| ≤ T.e ∧
    IOk K g ⟨T.p.tail, T.e⟩

variable {K : ℕ} {f g : ℝ → ℝ} {A B : IMod}

theorem DOk.congr (h : DOk K f A) (e : ∀ x : ℝ, |x| ≤ 1 → f x = g x) : DOk K g A := by
  obtain ⟨q, h1, h2, h3⟩ := h
  have e0 := e 0 (by simp)
  exact ⟨q, fun x hx => by rw [← e x hx, ← e0]; exact h1 x hx, by rw [← e0]; exact h2, h3⟩

theorem ev_head_tail (p : List ℤ) (x : ℝ) : ev p x = p.headD 0 + x * ev p.tail x := by
  cases p <;> simp [ev]

theorem DOk.iok (h : DOk K f A) : IOk K f ⟨A.p, 2 * A.e⟩ := by
  obtain ⟨q, h1, h2, h3⟩ := h
  intro x hx
  have h4 := h3 x hx
  dsimp only at h4 ⊢
  rw [h1 x hx, ev_head_tail]
  have e : 2 ^ K * (f 0 + x * q x) - ((A.p.headD 0 : ℤ) + x * ev A.p.tail x) =
      (2 ^ K * f 0 - (A.p.headD 0 : ℤ)) + x * (2 ^ K * q x - ev A.p.tail x) := by ring
  rw [e]; push_cast
  refine (abs_add_le _ _).trans ?_
  have h5 : |x * (2 ^ K * q x - ev A.p.tail x)| ≤ A.e := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h4
  linarith only [h2, h5]

theorem headD_add (p q : List ℤ) : (add p q).headD 0 = p.headD 0 + q.headD 0 := by
  cases p <;> cases q <;> simp [add]

theorem tail_add (p q : List ℤ) : (add p q).tail = add p.tail q.tail := by
  rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩ <;> rcases q with _ | ⟨c, _ | ⟨d, q⟩⟩ <;> simp [add]

theorem dadd_ok (hA : DOk K f A) (hB : DOk K g B) : DOk K (fun x => f x + g x) (iadd A B) := by
  obtain ⟨q, a1, a2, a3⟩ := hA
  obtain ⟨r, b1, b2, b3⟩ := hB
  refine ⟨fun x => q x + r x, fun x hx => by dsimp only; rw [a1 x hx, b1 x hx]; ring, ?_, ?_⟩
  · simp only [iadd, headD_add]; push_cast
    have e : 2 ^ K * (f 0 + g 0) - ((A.p.headD 0 : ℤ) + (B.p.headD 0 : ℤ) : ℝ) =
      (2 ^ K * f 0 - (A.p.headD 0 : ℤ)) + (2 ^ K * g 0 - (B.p.headD 0 : ℤ)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add a2 b2)
  · have := iadd_ok a3 b3
    simpa only [iadd, tail_add] using this

theorem dscale_ok (a : ℤ) {b : ℕ} (hb : 0 < b) (hA : DOk K f A) :
    DOk K (fun x => (a : ℝ) / b * f x) (iscale a b A) := by
  obtain ⟨q, a1, a2, a3⟩ := hA
  have hl : ∀ p : List ℤ, p.tail.length ≤ p.length := fun p => by rw [List.length_tail]; omega
  refine ⟨fun x => (a : ℝ) / b * q x, fun x hx => by dsimp only; rw [a1 x hx]; ring, ?_, ?_⟩
  · have h0 : IOk K (fun _ => f 0) ⟨[A.p.headD 0], A.e⟩ := iconst_ok a2
    rcases hp : A.p with _ | ⟨y, p⟩
    · rw [hp] at a2
      have h1 := iscale_ok (A := ⟨[], A.e⟩) a hb (f := fun _ => f 0) (fun x _ => by simpa [ev] using a2) 0 (by simp)
      simpa [iscale, idiv, smul, hp, ev] using h1
    · have h1 := iscale_ok a hb h0 0 (by simp)
      simp only [iscale, hp, idiv, smul, List.map_cons, List.map_nil, List.headD_cons, ev, zero_mul, add_zero,
        List.length_cons, List.length_nil] at h1 ⊢
      push_cast at h1 ⊢
      have : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
      linarith only [h1, this]
  · have h1 := iscale_ok a hb a3
    have e : (iscale a b A).p.tail = (iscale a b ⟨A.p.tail, A.e⟩).p := by
      simp [iscale, idiv, smul, List.map_tail]
    rw [e]
    refine h1.mono ?_
    simp only [iscale]
    have := hl A.p
    omega

theorem ditake_ok (D : ℕ) (hA : DOk K f A) : DOk K f (itake (D + 1) A) := by
  obtain ⟨q, a1, a2, a3⟩ := hA
  have h := itake_ok D a3
  refine ⟨q, a1, ?_, ?_⟩
  · have e : (itake (D + 1) A).p.headD 0 = A.p.headD 0 := by
      rcases hp : A.p with _ | ⟨y, p⟩ <;> simp [itake, hp]
    rw [e]; refine a2.trans ?_
    simp only [itake]; push_cast
    linarith only [(Nat.cast_nonneg (l1 (A.p.drop (D + 1))) : (0 : ℝ) ≤ _)]
  · have e : (itake (D + 1) A).p.tail = (itake D ⟨A.p.tail, A.e⟩).p ∧
        (itake (D + 1) A).e = (itake D ⟨A.p.tail, A.e⟩).e := by
      rcases hp : A.p with _ | ⟨y, p⟩ <;> simp [itake, hp]
    rw [e.1, e.2]; exact h

/-- The model times `b + a·x`. -/
def dlin (b a : ℤ) (A : IMod) : IMod := ⟨mulLin b a A.p, (b.natAbs + 2 * a.natAbs) * A.e⟩

private theorem cast_natAbs' (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem dlin_ok (b a : ℤ) (hA : DOk K f A) : DOk K (fun x => (b + a * x) * f x) (dlin b a A) := by
  obtain ⟨q, a1, a2, a3⟩ := hA
  have hh : ((mulLin b a A.p).headD 0 : ℝ) = b * (A.p.headD 0 : ℤ) := by
    rw [mulLin, headD_add]
    rcases hp : A.p with _ | ⟨y, p⟩ <;> simp [smul]
  have ht : ∀ x : ℝ, ev (mulLin b a A.p).tail x = a * (A.p.headD 0 : ℤ) + (b + a * x) * ev A.p.tail x := by
    intro x
    rcases hp : A.p with _ | ⟨y, p⟩
    · simp [mulLin, smul, add, ev]
    · simp only [mulLin, tail_add, smul, List.map_cons, List.tail_cons, List.headD_cons]
      rw [ev_add, ← smul, ← smul, ev, ev_smul, ev_smul]; push_cast; ring
  refine ⟨fun x => a * f 0 + (b + a * x) * q x, fun x hx => by dsimp only; rw [a1 x hx]; ring, ?_, ?_⟩
  · simp only [dlin]; rw [hh]; push_cast
    have e : 2 ^ K * ((b + a * 0) * f 0) - b * ((A.p.headD 0 : ℤ) : ℝ) =
      b * (2 ^ K * f 0 - ((A.p.headD 0 : ℤ) : ℝ)) := by ring
    rw [e, abs_mul, cast_natAbs', cast_natAbs']
    have := mul_le_mul_of_nonneg_left a2 (abs_nonneg (b : ℝ))
    have h2 : 0 ≤ |(a : ℝ)| * A.e := by positivity
    linarith only [this, h2]
  · intro x hx
    have h1 := a3 x hx
    dsimp only at h1
    simp only [dlin]; rw [ht]; push_cast; rw [cast_natAbs', cast_natAbs']
    have e : 2 ^ K * (a * f 0 + (b + a * x) * q x) -
        (a * ((A.p.headD 0 : ℤ) : ℝ) + (b + a * x) * ev A.p.tail x) =
      a * (2 ^ K * f 0 - ((A.p.headD 0 : ℤ) : ℝ)) + (b + a * x) * (2 ^ K * q x - ev A.p.tail x) := by ring
    have h3 : |(b : ℝ) + a * x| ≤ |(b : ℝ)| + |(a : ℝ)| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 := mul_le_mul_of_nonneg_left a2 (abs_nonneg (a : ℝ))
    have h5 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
    linarith only [h4, h5]

/-- **The model of `e^(-x·l)`.** -/
theorem dexp_ok {L : ℤ} {l : ℝ} (hl : |2 ^ K * l - L| ≤ 1) (h3 : |l| ≤ 3) {n : ℕ} (hn : 5 ≤ n + 1) :
    DOk K (fun x => Real.exp (-(x * l))) (iexp K L (n + 1)) := by
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hc1 : |2 ^ K * ec l 1 - ((-(2 ^ K * L) / (((0 + 1) * 2 ^ K : ℕ) : ℤ) : ℤ) : ℝ)| ≤
      (((0 * (L.natAbs + 1) + (2 ^ K : ℤ).natAbs) / ((0 + 1) * 2 ^ K) + 2 : ℕ) : ℝ) := by
    have e1 : (-(2 ^ K * L) / (((0 + 1) * 2 ^ K : ℕ) : ℤ) : ℤ) = -L := by
      push_cast
      rw [one_mul, ← mul_neg, Int.mul_ediv_cancel_left _ (by positivity)]
    have e2 : (2 : ℝ) ≤ (((0 * (L.natAbs + 1) + (2 ^ K : ℤ).natAbs) / ((0 + 1) * 2 ^ K) + 2 : ℕ) : ℝ) := by
      push_cast; linarith only [(Nat.cast_nonneg ((0 * (L.natAbs + 1) + (2 ^ K : ℤ).natAbs) / ((0 + 1) * 2 ^ K)) : (0 : ℝ) ≤ _)]
    rw [e1]
    have e3 : 2 ^ K * ec l 1 - ((-L : ℤ) : ℝ) = -(2 ^ K * l - L) := by simp [ec]; ring
    rw [e3, abs_neg]
    exact hl.trans ((by norm_num : (1 : ℝ) ≤ 2).trans e2)
  have h1 := expGo_ok hl n 1 _ _ hc1
  refine ⟨fun x => if x = 0 then ec l 1 else (Real.exp (-(x * l)) - 1) / x, ?_, ?_, ?_⟩
  · intro x _
    by_cases h0 : x = 0
    · simp [h0]
    · simp only [h0, ite_false, zero_mul, neg_zero, Real.exp_zero]; field_simp; ring
  · simp only [iexp, expGo, forceZ_eq, forceN_eq, List.headD_cons, zero_mul, neg_zero, Real.exp_zero, mul_one]
    push_cast; rw [sub_self, abs_zero]; positivity
  · intro x hx
    have h2 := h1 x hx
    dsimp only at h2 ⊢
    have ep : (iexp K L (n + 1)).p.tail = (expGo K L n 1 (-(2 ^ K * L) / (((0 + 1) * 2 ^ K : ℕ) : ℤ))
        ((0 * (L.natAbs + 1) + (2 ^ K : ℤ).natAbs) / ((0 + 1) * 2 ^ K) + 2)).p := by
      simp only [iexp, expGo, forceZ_eq, forceN_eq, List.tail_cons, zero_add]
    have ee : (iexp K L (n + 1)).e = (expGo K L n 1 (-(2 ^ K * L) / (((0 + 1) * 2 ^ K : ℕ) : ℤ))
        ((0 * (L.natAbs + 1) + (2 ^ K : ℤ).natAbs) / ((0 + 1) * 2 ^ K) + 2)).e +
        (2 ^ K * 3 ^ (n + 1) * 2 / (n + 1).factorial + 1) := by
      simp only [iexp, expGo, forceZ_eq, forceN_eq, zero_add]
    rw [ep, ee]
    set T := expGo K L n 1 (-(2 ^ K * L) / (((0 + 1) * 2 ^ K : ℕ) : ℤ))
        ((0 * (L.natAbs + 1) + (2 ^ K : ℤ).natAbs) / ((0 + 1) * 2 ^ K) + 2)
    set S := ∑ i ∈ Finset.range n, ec l (1 + i) * x ^ i with hS
    set q := (if x = 0 then ec l 1 else (Real.exp (-(x * l)) - 1) / x) with hq
    have hxl : |-(x * l)| ≤ 3 := by
      rw [abs_neg, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h3
    have hf : (0 : ℝ) < (n + 1).factorial := by positivity
    have h4 : |q - S| ≤ 3 ^ (n + 1) / (n + 1).factorial * 2 := by
      by_cases h0 : x = 0
      · have e : S = ec l 1 := by
          rw [hS, h0]
          rcases n with _ | m
          · omega
          · rw [Finset.sum_range_succ']; simp
        rw [hq, ite_eq_left h0, e, sub_self, abs_zero]; positivity
      · have h5 := exp_rem (t := -(x * l)) hxl hn
        have e : Real.exp (-(x * l)) - ∑ k ∈ Finset.range (n + 1), (-(x * l)) ^ k / (k.factorial : ℝ) =
            x * (q - S) := by
          rw [hq, ite_eq_right h0, Finset.sum_range_succ', mul_sub, mul_div_cancel₀ _ h0, hS, Finset.mul_sum]
          have : ∀ i ∈ Finset.range n, (-(x * l)) ^ (i + 1) / ((i + 1).factorial : ℝ) = x * (ec l (1 + i) * x ^ i) := by
            intro i _
            unfold ec; rw [add_comm 1 i, neg_mul_eq_mul_neg, mul_pow, pow_succ x]; ring
          rw [Finset.sum_congr rfl this]; simp; ring
        rw [e, abs_mul, abs_neg, abs_mul, mul_pow] at h5
        have hx0 : 0 < |x| := abs_pos.2 h0
        have h6 : |x| ^ (n + 1) * |l| ^ (n + 1) ≤ |x| * 3 ^ (n + 1) := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) h3 _) (by positivity) hx0.le
          rw [pow_succ]; exact mul_le_of_le_one_left hx0.le (pow_le_one₀ hx0.le hx)
        have h7 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h6 hf.le) (zero_le_two (α := ℝ))
        refine le_of_mul_le_mul_left ((h5.trans h7).trans (le_of_eq (by ring))) hx0
    have h8 := nat_div_le (2 ^ K * 3 ^ (n + 1) * 2) (n + 1).factorial (Nat.factorial_pos _)
    have h9 : |2 ^ K * (q - S)| ≤ ((2 ^ K * 3 ^ (n + 1) * 2 : ℕ) : ℝ) / (n + 1).factorial := by
      rw [abs_mul, abs_of_pos hK]
      exact (mul_le_mul_of_nonneg_left h4 hK.le).trans (le_of_eq (by push_cast; ring))
    have e3 : 2 ^ K * q - ev T.p x = 2 ^ K * (q - S) + (2 ^ K * S - ev T.p x) := by ring
    rw [e3]
    have := (abs_add_le _ _).trans (add_le_add (h9.trans h8) h2)
    push_cast at this ⊢
    linarith only [this]

end Mathri.Special.RiemannZeta
