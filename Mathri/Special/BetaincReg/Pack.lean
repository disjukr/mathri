/-
Integer polynomials in `u`, `v`, `s` as single integers, for the kernel: the value at `u = 2^B`, `v = 2^(B·D)`,
`s = 2^(B·D·E)`, with a bound of the sum of the magnitudes of the coefficients and of the degrees in `u` and `v` (`Pk`, `IsP`).
Sums and products are single operations on integers. Once the coefficients are below `2^(B-1)` and the degrees below `D` and
`E`, the digits of the value in base `2^B` are the coefficients, and one `&&&` tells that none is negative (`nnP`): then the
polynomial is nonnegative for `u, v, s ≥ 0` (`nnP_spec`).
-/
module

public import Mathri.Real.PolyBound
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Poly Finset

/-- A term `c·u^i·v^j·s^k`. -/
structure Tm where
  c : ℤ
  i : ℕ
  j : ℕ
  k : ℕ

/-- The value at `(u, v, s)`. -/
noncomputable def tv (u v s : ℝ) (t : Tm) : ℝ := t.c * (u ^ t.i * v ^ t.j * s ^ t.k)
noncomputable def lv (u v s : ℝ) (l : List Tm) : ℝ := (l.map (tv u v s)).sum
def lm (l : List Tm) : ℕ := (l.map fun t => t.c.natAbs).sum

/-- A value, a bound of the magnitudes and the degrees in `u` and `v`. -/
structure Pk where
  z : ℤ
  m : ℕ
  d : ℕ
  e : ℕ

/-- `P` packs `f`. -/
def IsP (B D E : ℕ) (f : ℝ → ℝ → ℝ → ℝ) (P : Pk) : Prop :=
  f (2 ^ B) (2 ^ (B * D)) (2 ^ (B * (D * E))) = P.z ∧
    ∃ l : List Tm, (∀ u v s, lv u v s l = f u v s) ∧ lm l ≤ P.m ∧ ∀ t ∈ l, t.i ≤ P.d ∧ t.j ≤ P.e

def forceP {α : Type} (P : Pk) (k : Pk → α) : α :=
  match P with
  | ⟨z, m, d, e⟩ => forceZ z fun z => forceN m fun m => forceN d fun d => forceN e fun e => k ⟨z, m, d, e⟩

@[simp] theorem forceP_eq {α : Type} (P : Pk) (k : Pk → α) : forceP P k = k P := by simp [forceP]

def cP (c : ℤ) : Pk := ⟨c, c.natAbs, 0, 0⟩
def uP (B : ℕ) : Pk := ⟨(2 ^ B : ℕ), 1, 1, 0⟩
def vP (B D : ℕ) : Pk := ⟨(2 ^ (B * D) : ℕ), 1, 0, 1⟩
def sP (B D E : ℕ) : Pk := ⟨(2 ^ (B * (D * E)) : ℕ), 1, 0, 0⟩
def addP (P Q : Pk) : Pk :=
  forceP P fun P => forceP Q fun Q => forceP ⟨Int.add P.z Q.z, P.m + Q.m, max P.d Q.d, max P.e Q.e⟩ id
def mulP (P Q : Pk) : Pk :=
  forceP P fun P => forceP Q fun Q => forceP ⟨Int.mul P.z Q.z, P.m * Q.m, P.d + Q.d, P.e + Q.e⟩ id
def smulP (c : ℤ) (P : Pk) : Pk :=
  forceZ c fun c => forceP P fun P => forceP ⟨Int.mul c P.z, c.natAbs * P.m, P.d, P.e⟩ id

section
variable {B D E : ℕ} {f g : ℝ → ℝ → ℝ → ℝ} {P Q : Pk}

theorem IsP.congr (h : IsP B D E f P) (e : ∀ u v s, f u v s = g u v s) : IsP B D E g P := by
  obtain rfl : f = g := by funext u v s; exact e u v s
  exact h

theorem cP_ok (c : ℤ) : IsP B D E (fun _ _ _ => c) (cP c) :=
  ⟨rfl, [⟨c, 0, 0, 0⟩], by simp [lv, tv], by simp [lm, cP], by simp [cP]⟩

theorem uP_ok : IsP B D E (fun u _ _ => u) (uP B) :=
  ⟨by simp [uP], [⟨1, 1, 0, 0⟩], by simp [lv, tv], by simp [lm, uP], by simp [uP]⟩

theorem vP_ok : IsP B D E (fun _ v _ => v) (vP B D) :=
  ⟨by simp [vP], [⟨1, 0, 1, 0⟩], by simp [lv, tv], by simp [lm, vP], by simp [vP]⟩

theorem sP_ok : IsP B D E (fun _ _ s => s) (sP B D E) :=
  ⟨by simp [sP], [⟨1, 0, 0, 1⟩], by simp [lv, tv], by simp [lm, sP], by simp [sP]⟩

theorem addP_ok (hP : IsP B D E f P) (hQ : IsP B D E g Q) : IsP B D E (fun u v s => f u v s + g u v s) (addP P Q) := by
  obtain ⟨h1, l, h2, h3, h4⟩ := hP
  obtain ⟨k1, m, k2, k3, k4⟩ := hQ
  simp only [addP, forceP_eq, id, Int.add_def]
  refine ⟨by simp only [h1, k1]; push_cast; rfl, l ++ m, fun u v s => ?_, ?_, fun t ht => ?_⟩
  · show _ = f u v s + g u v s
    rw [← h2, ← k2, lv, List.map_append, List.sum_append]; rfl
  · rw [lm, List.map_append, List.sum_append]; exact Nat.add_le_add h3 k3
  · rcases List.mem_append.1 ht with ht | ht
    · exact ⟨(h4 t ht).1.trans (le_max_left _ _), (h4 t ht).2.trans (le_max_left _ _)⟩
    · exact ⟨(k4 t ht).1.trans (le_max_right _ _), (k4 t ht).2.trans (le_max_right _ _)⟩

/-- The product of two terms. -/
def tmul (a b : Tm) : Tm := ⟨a.c * b.c, a.i + b.i, a.j + b.j, a.k + b.k⟩

private theorem lv_mul1 (u v s : ℝ) (a : Tm) : ∀ m : List Tm, lv u v s (m.map (tmul a)) = tv u v s a * lv u v s m
  | [] => by simp [lv]
  | b :: m => by
    have h := lv_mul1 u v s a m
    simp only [lv, List.map_cons, List.sum_cons] at h ⊢
    rw [h]; simp only [tv, tmul]; push_cast; ring

private theorem lm_mul1 (a : Tm) : ∀ m : List Tm, lm (m.map (tmul a)) = a.c.natAbs * lm m
  | [] => by simp [lm]
  | b :: m => by
    have h := lm_mul1 a m
    simp only [lm, List.map_cons, List.sum_cons] at h ⊢
    rw [h]; simp only [tmul, Int.natAbs_mul]; ring

private theorem mul_list : ∀ l m : List Tm, ∃ r : List Tm, (∀ u v s, lv u v s r = lv u v s l * lv u v s m) ∧ lm r = lm l * lm m ∧
    ∀ t ∈ r, ∃ a ∈ l, ∃ b ∈ m, t = tmul a b
  | [], m => ⟨[], by simp [lv], by simp [lm], by simp⟩
  | a :: l, m => by
    obtain ⟨r, h1, h2, h3⟩ := mul_list l m
    refine ⟨m.map (tmul a) ++ r, fun u v s => ?_, ?_, fun t ht => ?_⟩
    · have e : ∀ x y : List Tm, lv u v s (x ++ y) = lv u v s x + lv u v s y := by simp [lv]
      rw [e, lv_mul1, h1, show lv u v s (a :: l) = tv u v s a + lv u v s l by simp [lv]]; ring
    · have e : ∀ x y : List Tm, lm (x ++ y) = lm x + lm y := by simp [lm]
      rw [e, lm_mul1, h2, show lm (a :: l) = a.c.natAbs + lm l by simp [lm]]; ring
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
        exact ⟨a, by simp, b, hb, rfl⟩
      · obtain ⟨a', ha, b, hb, e⟩ := h3 t ht
        exact ⟨a', by simp [ha], b, hb, e⟩

theorem mulP_ok (hP : IsP B D E f P) (hQ : IsP B D E g Q) : IsP B D E (fun u v s => f u v s * g u v s) (mulP P Q) := by
  obtain ⟨h1, l, h2, h3, h4⟩ := hP
  obtain ⟨k1, m, k2, k3, k4⟩ := hQ
  obtain ⟨r, r1, r2, r3⟩ := mul_list l m
  simp only [mulP, forceP_eq, id, Int.mul_def]
  refine ⟨by simp only [h1, k1]; push_cast; rfl, r, fun u v s => ?_, ?_, fun t ht => ?_⟩
  · rw [r1, h2, k2]
  · rw [r2]; exact Nat.mul_le_mul h3 k3
  · obtain ⟨a, ha, b, hb, rfl⟩ := r3 t ht
    exact ⟨Nat.add_le_add (h4 a ha).1 (k4 b hb).1, Nat.add_le_add (h4 a ha).2 (k4 b hb).2⟩

theorem smulP_ok (c : ℤ) (hP : IsP B D E f P) : IsP B D E (fun u v s => c * f u v s) (smulP c P) := by
  have h := mulP_ok (cP_ok (B := B) (D := D) (E := E) c) hP
  simpa [mulP, smulP, cP] using h
end

/-! The digits. -/

/-- `Σ_(t<T) 2^(B-1)·2^(B·t)`. -/
def mask (B T : ℕ) : ℕ := 2 ^ (B - 1) * ((2 ^ (B * T) - 1) / (2 ^ B - 1))

/-- Whether `P` has degrees below `D` and `E`, small coefficients, at most `T` digits, and none negative. -/
def nnP (B D E T : ℕ) (P : Pk) : Bool := forceP P fun P =>
  Nat.blt P.d D && Nat.blt P.e E && Nat.blt P.m (2 ^ (B - 1)) &&
    match P.z with
    | .negSucc _ => false
    | .ofNat N => forceN (B * T) fun K => Nat.blt N (2 ^ K) && Nat.beq (Nat.land N (mask B T)) 0

private theorem mask_succ {B : ℕ} (hB : 0 < B) (T : ℕ) : mask B (T + 1) = 2 ^ B * mask B T + 2 ^ (B - 1) := by
  have h1 : 2 ≤ 2 ^ B := by simpa using Nat.pow_le_pow_right (n := 2) two_pos hB
  have h2 : 2 ^ (B * (T + 1)) - 1 = 2 ^ B * (2 ^ (B * T) - 1) + (2 ^ B - 1) := by
    have : 1 ≤ 2 ^ (B * T) := Nat.one_le_two_pow
    rw [Nat.mul_succ, pow_add, Nat.mul_sub, mul_one, mul_comm (2 ^ (B * T))]
    have := Nat.mul_le_mul_left (2 ^ B) this
    omega
  have h3 : 2 ^ B - 1 ∣ 2 ^ (B * T) - 1 := by rw [pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (2 ^ B) 1 T
  obtain ⟨q, hq⟩ := h3
  have h4 : 0 < 2 ^ B - 1 := by omega
  unfold mask
  rw [h2, hq, Nat.mul_div_cancel_left _ h4, show 2 ^ B * ((2 ^ B - 1) * q) + (2 ^ B - 1) = (2 ^ B - 1) * (2 ^ B * q + 1) by ring,
    Nat.mul_div_cancel_left _ h4]
  ring

private theorem digit_step {B : ℕ} (hB : 0 < B) {T N : ℕ} (h : Nat.land N (mask B (T + 1)) = 0) :
    N % 2 ^ B < 2 ^ (B - 1) ∧ Nat.land (N / 2 ^ B) (mask B T) = 0 := by
  have hb : 2 ^ (B - 1) < 2 ^ B := Nat.pow_lt_pow_right one_lt_two (by omega)
  have key : ∀ i, (N.testBit i && (if i < B then (2 ^ (B - 1)).testBit i else (mask B T).testBit (i - B))) = false := by
    intro i
    have := congrArg (fun z => Nat.testBit z i) h
    rw [mask_succ hB] at this
    rw [← Nat.testBit_two_pow_mul_add _ hb]
    simpa [Nat.land_eq, Nat.testBit_and] using this
  constructor
  · have k := key (B - 1)
    rw [ite_eq_left (by omega), Nat.testBit_two_pow_self, Bool.and_true] at k
    have e : 2 ^ B = 2 ^ (B - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [Nat.testBit_eq_decide_div_mod_eq] at k
    have k' : N / 2 ^ (B - 1) % 2 = 0 := by simpa using k
    rw [e, Nat.mod_mul, k']
    simpa using Nat.mod_lt N (Nat.two_pow_pos (B - 1))
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have k := key (i + B)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel] at k
    simpa [Nat.land_eq, Nat.testBit_and, Nat.testBit_div_two_pow] using k

private theorem digits_nonneg {B : ℕ} (hB : 0 < B) : ∀ (n T N : ℕ) (c : ℕ → ℤ), (∀ e, (c e).natAbs < 2 ^ (B - 1)) → N < 2 ^ (B * T) →
    Nat.land N (mask B T) = 0 → ∑ e ∈ range n, c e * 2 ^ (B * e) = N → ∀ e < n, 0 ≤ c e
  | 0, _, _, _, _, _, _, _, e, he => absurd he (by omega)
  | n + 1, T, N, c, hc, hN, hl, hs, e, he => by
    have hP : (0 : ℤ) < 2 ^ B := by positivity
    have hh : (2 : ℤ) ^ B = 2 * 2 ^ (B - 1) := by rw [← pow_succ']; congr 1; omega
    rw [sum_range_succ'] at hs
    set S := ∑ e ∈ range n, c (e + 1) * 2 ^ (B * e) with hS
    have e1 : ∑ e ∈ range n, c (e + 1) * 2 ^ (B * (e + 1)) = 2 ^ B * S := by
      rw [hS, mul_sum]; refine sum_congr rfl fun e _ => ?_
      rw [Nat.mul_succ, pow_add]; ring
    rw [e1, mul_zero, pow_zero, mul_one] at hs
    -- the lowest digit
    obtain ⟨g1, g2, T', g3⟩ : N % 2 ^ B < 2 ^ (B - 1) ∧ True ∧ ∃ T', N / 2 ^ B < 2 ^ (B * T') ∧ Nat.land (N / 2 ^ B) (mask B T') = 0 := by
      cases T with
      | zero =>
        obtain rfl : N = 0 := by simpa using hN
        exact ⟨by simp, trivial, 0, by simp, by simp [Nat.land_eq]⟩
      | succ T =>
        obtain ⟨a1, a2⟩ := digit_step hB hl
        refine ⟨a1, trivial, T, ?_, a2⟩
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B), ← pow_add]; exact hN
    have c0 := hc 0
    have dm := Nat.div_add_mod N (2 ^ B)
    set q := N / 2 ^ B
    set r := N % 2 ^ B
    have dm' : (N : ℤ) = 2 ^ B * q + r := by exact_mod_cast dm.symm
    have g1' : (r : ℤ) < 2 ^ (B - 1) := by exact_mod_cast g1
    have c0' : |c 0| < 2 ^ (B - 1) := by rw [Int.abs_eq_natAbs]; exact_mod_cast c0
    have r0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have hSq : S = q := by
      have a1 : 2 ^ B * (S - q) = r - c 0 := by linarith only [hs, dm']
      have a2 := abs_lt.1 c0'
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : 2 ^ B * (S - q) ≤ 2 ^ B * (-1) := mul_le_mul_of_nonneg_left (by omega) hP.le
        linarith only [this, a1, a2.2, r0, hh, hP]
      · have : 2 ^ B * 1 ≤ 2 ^ B * (S - q) := mul_le_mul_of_nonneg_left (by omega) hP.le
        linarith only [this, a1, a2.1, g1', hh]
    cases e with
    | zero => rw [hSq] at hs; linarith only [hs, dm', r0]
    | succ e => exact digits_nonneg hB n T' q (fun e => c (e + 1)) (fun e => hc _) g3.1 g3.2 (by rw [← hSq]) e (by omega)

/-- The place of a term, the weight of a place, the coefficient at a place. -/
private def ix (D E : ℕ) (t : Tm) : ℕ := t.i + D * (t.j + E * t.k)
private noncomputable def wt (D E : ℕ) (u v s : ℝ) (e : ℕ) : ℝ := u ^ (e % D) * v ^ (e / D % E) * s ^ (e / D / E)
private def co (D E : ℕ) (l : List Tm) (e : ℕ) : ℤ := (l.map fun t => if ix D E t = e then t.c else 0).sum

private theorem co_le (D E : ℕ) (e : ℕ) : ∀ l : List Tm, (co D E l e).natAbs ≤ lm l
  | [] => by simp [co]
  | t :: l => by
    have h := co_le D E e l
    simp only [co, lm, List.map_cons, List.sum_cons] at h ⊢
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ h)
    split_ifs <;> simp

private theorem wt_ix {D E : ℕ} (u v s : ℝ) {t : Tm} (hi : t.i < D) (hj : t.j < E) : wt D E u v s (ix D E t) = u ^ t.i * v ^ t.j * s ^ t.k := by
  have h1 : ix D E t % D = t.i := by rw [ix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have h2 : ix D E t / D = t.j + E * t.k := by rw [ix, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  rw [wt, h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]

private theorem lv_co {D E : ℕ} (u v s : ℝ) (n : ℕ) : ∀ l : List Tm, (∀ t ∈ l, t.i < D ∧ t.j < E ∧ ix D E t < n) →
    lv u v s l = ∑ e ∈ range n, co D E l e * wt D E u v s e
  | [], _ => by simp [lv, co]
  | t :: l, h => by
    have ih := lv_co u v s n l fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
    simp only [lv, co, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast
    simp only [add_mul, sum_add_distrib]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 h3), wt_ix u v s h1 h2, tv]

theorem nnP_spec {B D E T : ℕ} {f : ℝ → ℝ → ℝ → ℝ} {P : Pk} (hP : IsP B D E f P) (h : nnP B D E T P = true) (hB : 0 < B) {u v s : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) : 0 ≤ f u v s := by
  obtain ⟨h1, l, h2, h3, h4⟩ := hP
  unfold nnP at h
  simp only [forceP_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
  have a1 := Nat.le_of_ble_eq_true a1
  have a2 := Nat.le_of_ble_eq_true a2
  have a3 := Nat.le_of_ble_eq_true a3
  split at a4
  · simp at a4
  next N hN =>
  simp only [forceN_eq, Bool.and_eq_true] at a4
  obtain ⟨a4, a5⟩ := a4
  have a4 := Nat.le_of_ble_eq_true a4
  have a5 := Nat.eq_of_beq_eq_true a5
  have hl : ∀ t ∈ l, t.i < D ∧ t.j < E := fun t ht => ⟨by have := (h4 t ht).1; omega, by have := (h4 t ht).2; omega⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ t ∈ l, ix D E t < n := ⟨(l.map (ix D E)).sum + 1, fun t ht =>
    Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem ht))⟩
  have hl' := fun t ht => (⟨(hl t ht).1, (hl t ht).2, hn t ht⟩ : t.i < D ∧ t.j < E ∧ ix D E t < n)
  have hw : ∀ e, wt D E (2 ^ B) (2 ^ (B * D)) (2 ^ (B * (D * E))) e = 2 ^ (B * e) := by
    intro e
    rw [wt, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    have e1 := Nat.div_add_mod e D
    have e2 := Nat.div_add_mod (e / D) E
    calc B * (e % D) + B * D * (e / D % E) + B * (D * E) * (e / D / E) = B * (D * (E * (e / D / E) + e / D % E) + e % D) := by ring
      _ = B * e := by rw [e2, e1]
  have hv1 : ∑ e ∈ range n, co D E l e * 2 ^ (B * e) = (N : ℤ) := by
    have := lv_co (2 ^ B) (2 ^ (B * D)) (2 ^ (B * (D * E))) n l hl'
    rw [h2, h1, hN] at this
    simp only [hw] at this
    exact_mod_cast this.symm
  have key := digits_nonneg hB n _ N (co D E l) (fun e => lt_of_le_of_lt ((co_le D E e l).trans h3) a3) a4 a5 hv1
  rw [← h2, lv_co u v s n l hl']
  refine sum_nonneg fun e he => mul_nonneg (by exact_mod_cast key e (mem_range.1 he)) ?_
  unfold wt; positivity

end Mathri.Special.BetaincReg
