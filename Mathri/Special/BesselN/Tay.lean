/-
Truncated polynomials with an error, in one variable `y ∈ [0, 1]`: `TIn P T y v` says that `2^P·v` is within `T.e` of the polynomial `T.p` at `y`.
The operations round the coefficients to integers and drop those from the degree `N` on; the error takes in both.
-/
module

public import Mathri.Special.BesselN.BoxAbs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (force force_eq forceN forceN_eq l1 ev_le_l1 ev_add ev_smul ev_mul)

private theorem e1 (y : ℝ) : ∀ p : List ℤ, ev1 y p = Mathri.Poly.ev p y
  | [] => rfl
  | c :: p => by rw [ev1, Mathri.Poly.ev, e1 y p]

theorem nrm_spec {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (p : List ℤ) : |ev1 y p| ≤ l1 p := by
  rw [e1]; exact ev_le_l1 p (by rw [abs_of_nonneg h0]; exact h1)

/-- A polynomial and its error. -/
structure Ta where
  p : List ℤ
  e : ℕ

def TIn (P : ℕ) (T : Ta) (y v : ℝ) : Prop := |2 ^ P * v - ev1 y T.p| ≤ T.e

theorem adL_ev (y : ℝ) (p q : List ℤ) : ev1 y (Mathri.Poly.add p q) = ev1 y p + ev1 y q := by simp only [e1, ev_add]

theorem smL_ev (c : ℤ) (y : ℝ) (p : List ℤ) : ev1 y (Mathri.Poly.smul c p) = c * ev1 y p := by simp only [e1, ev_smul]

theorem muL_ev (y : ℝ) (p q : List ℤ) : ev1 y (Mathri.Poly.mul p q) = ev1 y p * ev1 y q := by simp only [e1, ev_mul]

/-- The first `N` coefficients over `2^P`, rounded. -/
def cutL (P : ℕ) (N : ℕ) (p : List ℤ) : List ℤ := (p.take N).map (Int.shiftRight · P)

theorem split_ev (y : ℝ) : ∀ (N : ℕ) (p : List ℤ), ev1 y p = ev1 y (p.take N) + y ^ N * ev1 y (p.drop N)
  | 0, p => by simp [ev1]
  | N + 1, [] => by simp [ev1]
  | N + 1, c :: p => by rw [List.take_succ_cons, List.drop_succ_cons, ev1, ev1, split_ev y N p]; ring

theorem shr_ev (P : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∀ p : List ℤ,
    |ev1 y p - 2 ^ P * ev1 y (p.map (Int.shiftRight · P))| ≤ 2 ^ P * p.length
  | [] => by simp [ev1]
  | c :: p => by
    have ih := shr_ev P h0 h1 p
    have e : c.shiftRight P = c / 2 ^ P := by
      have := Int.shiftRight_eq_div_pow c P
      exact_mod_cast this
    have k0 : (0 : ℤ) < 2 ^ P := by positivity
    have a1 : (0 : ℝ) ≤ (c : ℝ) - 2 ^ P * ((c / 2 ^ P : ℤ) : ℝ) := by
      have := Int.emod_nonneg c k0.ne'; rw [Int.emod_def] at this; exact_mod_cast this
    have a2 : (c : ℝ) - 2 ^ P * ((c / 2 ^ P : ℤ) : ℝ) ≤ 2 ^ P := by
      have := (Int.emod_lt_of_pos c k0).le; rw [Int.emod_def] at this; exact_mod_cast this
    rw [List.map_cons, ev1, ev1, e, List.length_cons]
    rw [show (c : ℝ) + y * ev1 y p - 2 ^ P * (((c / 2 ^ P : ℤ) : ℝ) + y * ev1 y (p.map (Int.shiftRight · P))) =
      ((c : ℝ) - 2 ^ P * ((c / 2 ^ P : ℤ) : ℝ)) + y * (ev1 y p - 2 ^ P * ev1 y (p.map (Int.shiftRight · P))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg a1, abs_mul, abs_of_nonneg h0]
    have := (mul_le_of_le_one_left (abs_nonneg _) h1).trans ih
    push_cast; linarith only [this, a2]

/-- The error of `cutL`, in units of the result. -/
def cutE (P N : ℕ) (p : List ℤ) : ℕ := l1 (p.drop N) / 2 ^ P + N + 1

theorem cut_ev (P N : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (p : List ℤ) : |ev1 y p / 2 ^ P - ev1 y (cutL P N p)| ≤ cutE P N p := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have a := shr_ev P h0 h1 (p.take N)
  have b := nrm_spec h0 h1 (p.drop N)
  have c := split_ev y N p
  have l : ((p.take N).length : ℝ) ≤ N := by exact_mod_cast List.length_take_le N p
  have d : |y ^ N * ev1 y (p.drop N)| ≤ l1 (p.drop N) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 N)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)).trans b
  have q : (l1 (p.drop N) : ℝ) ≤ 2 ^ P * ((l1 (p.drop N) / 2 ^ P : ℕ) : ℝ) + 2 ^ P := by
    have := (Nat.lt_div_mul_add (a := l1 (p.drop N)) (b := 2 ^ P) (by positivity)).le
    rw [mul_comm] at this; exact_mod_cast this
  rw [show ev1 y p / 2 ^ P - ev1 y (cutL P N p) = (ev1 y p - 2 ^ P * ev1 y (cutL P N p)) / 2 ^ P by field_simp, abs_div, abs_of_pos k0,
    div_le_iff₀ k0, cutE, c, cutL]
  have t := abs_add_le (ev1 y (p.take N) - 2 ^ P * ev1 y ((p.take N).map (Int.shiftRight · P))) (y ^ N * ev1 y (p.drop N))
  rw [show ev1 y (p.take N) - 2 ^ P * ev1 y ((p.take N).map (Int.shiftRight · P)) + y ^ N * ev1 y (p.drop N) =
    ev1 y (p.take N) + y ^ N * ev1 y (p.drop N) - 2 ^ P * ev1 y ((p.take N).map (Int.shiftRight · P)) by ring] at t
  have m := mul_le_mul_of_nonneg_left l k0.le
  push_cast; linarith only [t, a, d, q, m]

namespace Ta

def add (S T : Ta) : Ta := ⟨Mathri.Poly.add S.p T.p, Nat.add S.e T.e⟩
def smul (c : ℤ) (T : Ta) : Ta := ⟨Mathri.Poly.smul c T.p, Nat.mul c.natAbs T.e⟩
def sub (S T : Ta) : Ta := add S (smul (-1) T)

/-- The product, `N` coefficients. -/
def mul (P N : ℕ) (S T : Ta) : Ta :=
  force (Mathri.Poly.mul S.p T.p) fun r => ⟨cutL P N r, cutE P N r + (Nat.mul (l1 S.p) T.e + Nat.mul (l1 T.p) S.e + Nat.mul S.e T.e) / 2 ^ P + 1⟩

/-- `T/c`. -/
def con (P : ℕ) (a : ℤ) (b : ℕ) : Ta := ⟨[Int.ediv (a * 2 ^ P) b], 1⟩

end Ta

variable {P : ℕ} {S T : Ta} {y v w : ℝ}

theorem TIn.add (h : TIn P S y v) (k : TIn P T y w) : TIn P (S.add T) y (v + w) := by
  rw [TIn, Ta.add, adL_ev, show Nat.add S.e T.e = S.e + T.e from rfl, Nat.cast_add,
    show 2 ^ P * (v + w) - (ev1 y S.p + ev1 y T.p) = (2 ^ P * v - ev1 y S.p) + (2 ^ P * w - ev1 y T.p) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem TIn.smul (c : ℤ) (h : TIn P T y v) : TIn P (T.smul c) y (c * v) := by
  rw [TIn, Ta.smul, smL_ev, show Nat.mul c.natAbs T.e = c.natAbs * T.e from rfl, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs,
    show 2 ^ P * (c * v) - c * ev1 y T.p = c * (2 ^ P * v - ev1 y T.p) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem TIn.sub (h : TIn P S y v) (k : TIn P T y w) : TIn P (S.sub T) y (v - w) := by
  have := h.add (k.smul (-1))
  rwa [show v + ((-1 : ℤ) : ℝ) * w = v - w by push_cast; ring] at this

theorem TIn.con (P : ℕ) (a : ℤ) {b : ℕ} (hb : 0 < b) (y : ℝ) : TIn P (Ta.con P a b) y (a / b) := by
  have b0 : (0 : ℤ) < b := by exact_mod_cast hb
  have b0' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := Int.emod_nonneg (a * 2 ^ P) b0.ne'
  have h2 := (Int.emod_lt_of_pos (a * 2 ^ P) b0).le
  rw [Int.emod_def] at h1 h2
  have h1 : (0 : ℝ) ≤ a * 2 ^ P - b * ((a * 2 ^ P / (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
  have h2 : (a : ℝ) * 2 ^ P - b * ((a * 2 ^ P / (b : ℤ) : ℤ) : ℝ) ≤ b := by exact_mod_cast h2
  rw [TIn, Ta.con]; simp only [ev1]
  rw [show Int.ediv (a * 2 ^ P) b = a * 2 ^ P / (b : ℤ) from rfl, mul_zero, add_zero, Nat.cast_one,
    show 2 ^ P * ((a : ℝ) / b) - ((a * 2 ^ P / (b : ℤ) : ℤ) : ℝ) = (a * 2 ^ P - b * ((a * 2 ^ P / (b : ℤ) : ℤ) : ℝ)) / b by field_simp,
    abs_of_nonneg (div_nonneg h1 b0'.le), div_le_one b0']
  exact h2

theorem TIn.mul (N : ℕ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P S y v) (k : TIn P T y w) : TIn P (Ta.mul P N S T) y (v * w) := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have c := cut_ev P N h0 h1 (Mathri.Poly.mul S.p T.p)
  have a := nrm_spec h0 h1 S.p
  have b := nrm_spec h0 h1 T.p
  rw [muL_ev] at c
  rw [TIn] at h k ⊢
  rw [Ta.mul, force_eq]
  simp only [Nat.mul_eq]
  have q : ((l1 S.p * T.e + l1 T.p * S.e + S.e * T.e : ℕ) : ℝ) ≤ 2 ^ P * (((l1 S.p * T.e + l1 T.p * S.e + S.e * T.e) / 2 ^ P : ℕ) : ℝ) + 2 ^ P := by
    have := (Nat.lt_div_mul_add (a := l1 S.p * T.e + l1 T.p * S.e + S.e * T.e) (b := 2 ^ P) (by positivity)).le
    rw [mul_comm (_ / _)] at this; exact_mod_cast this
  set s := ev1 y S.p
  set t := ev1 y T.p
  have e : 2 ^ P * (v * w) - s * t / 2 ^ P = (s * (2 ^ P * w - t) + t * (2 ^ P * v - s) + (2 ^ P * v - s) * (2 ^ P * w - t)) / 2 ^ P := by
    field_simp; ring
  have d : |2 ^ P * (v * w) - s * t / 2 ^ P| ≤ ((l1 S.p * T.e + l1 T.p * S.e + S.e * T.e : ℕ) : ℝ) / 2 ^ P := by
    rw [e, abs_div, abs_of_pos k0]
    refine div_le_div_of_nonneg_right ?_ k0.le
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;> rw [abs_mul]
    · exact mul_le_mul a k (abs_nonneg _) (Nat.cast_nonneg _)
    · exact mul_le_mul b h (abs_nonneg _) (Nat.cast_nonneg _)
    · exact mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)
  have q' := div_le_div_of_nonneg_right q k0.le
  rw [add_div, div_self k0.ne', mul_div_cancel_left₀ _ k0.ne'] at q'
  have t1 := abs_add_le (2 ^ P * (v * w) - s * t / 2 ^ P) (s * t / 2 ^ P - ev1 y (cutL P N (Mathri.Poly.mul S.p T.p)))
  rw [sub_add_sub_cancel] at t1
  push_cast; push_cast at d; push_cast at q'
  linarith only [t1, d, q', c]

/-- `|v| ≤ K/2^P`. -/
def Ta.leOK (T : Ta) (K : ℕ) : Bool := decide (l1 T.p + T.e ≤ K)

theorem TIn.le {K : ℕ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P T y v) (e : T.leOK K = true) : |v| ≤ K / 2 ^ P := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have e := (Nat.cast_le (α := ℝ)).2 (of_decide_eq_true e)
  have a := nrm_spec h0 h1 T.p
  rw [TIn] at h
  rw [le_div_iff₀ k0, show |v| * 2 ^ P = |2 ^ P * v| by rw [abs_mul, abs_of_pos k0, mul_comm]]
  have t := abs_add_le (2 ^ P * v - ev1 y T.p) (ev1 y T.p)
  rw [sub_add_cancel] at t
  push_cast at e; linarith only [t, a, e, h]

/-- A polynomial with the coefficients `cᵢ/2^P` at `v`. -/
def Ta.ev (P N : ℕ) (T : Ta) : List ℤ → Ta
  | [] => ⟨[], 0⟩
  | c :: p => force (Ta.ev P N T p).p fun q => forceN (Ta.ev P N T p).e fun e => Ta.add ⟨[c], 0⟩ (Ta.mul P N T ⟨q, e⟩)

theorem TIn.ev (N : ℕ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P T y v) : ∀ p : List ℤ, TIn P (Ta.ev P N T p) y (ev1 v p / 2 ^ P)
  | [] => by simp [TIn, Ta.ev, ev1]
  | c :: p => by
    have ih := TIn.ev N h0 h1 h p
    have k0 : (2 : ℝ) ^ P ≠ 0 := by positivity
    rw [Ta.ev, force_eq, forceN_eq, ev1, add_div, mul_div_assoc]
    refine TIn.add ?_ (h.mul N h0 h1 ih)
    rw [TIn]; simp only [ev1]
    rw [mul_div_cancel₀ _ k0]; simp

/-- `K/2^P ≤ v`. -/
def Ta.geOK (T : Ta) (K : ℤ) : Bool := decide (K + (l1 T.p.tail + T.e : ℕ) ≤ T.p.headD 0)

theorem TIn.ge {K : ℤ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P T y v) (e : T.geOK K = true) : K / 2 ^ P ≤ v := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have e := (Int.cast_le (R := ℝ)).2 (of_decide_eq_true e)
  have a := nrm_spec h0 h1 T.p.tail
  have b : ev1 y T.p = T.p.headD 0 + y * ev1 y T.p.tail := by cases T.p <;> simp [ev1]
  have c : |y * ev1 y T.p.tail| ≤ l1 T.p.tail := by
    rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans a
  rw [TIn, b] at h
  rw [div_le_iff₀ k0]
  push_cast at e
  linarith only [e, (abs_le.1 h).1, (abs_le.1 c).1]

/-- The point `(s₀ + s₁·y)/2^P`. -/
theorem TIn.pt (P : ℕ) (s₀ s₁ : ℤ) (y : ℝ) : TIn P ⟨[s₀, s₁], 0⟩ y ((s₀ + s₁ * y) / 2 ^ P) := by
  have k0 : (2 : ℝ) ^ P ≠ 0 := by positivity
  rw [TIn]; simp only [ev1]
  rw [mul_div_cancel₀ _ k0, show (s₀ : ℝ) + s₁ * y - (s₀ + y * (s₁ + y * 0)) = 0 by ring]; simp

/-- `k T`, with `T` evaluated first. -/
def Ta.frc {α : Type} (T : Ta) (k : Ta → α) : α := force T.p fun p => forceN T.e fun e => k ⟨p, e⟩

@[simp] theorem Ta.frc_eq {α : Type} (T : Ta) (k : Ta → α) : T.frc k = k T := by rw [Ta.frc, force_eq, forceN_eq]

/-- The polynomial `p/2^P`. -/
noncomputable def zf (P : ℕ) (p : List ℤ) (σ : ℝ) : ℝ := ev1 σ p / 2 ^ P

end Mathri.Special.BesselN
