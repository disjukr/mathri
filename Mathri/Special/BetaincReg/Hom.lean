/-
Inequalities between polynomials in three variables on a box, for the kernel: each variable is `(l + h·t)/(q + g·t)`, `t ≥ 0`
(from `l/q` on, up to `h/g` excluded), and a polynomial times powers of the denominators is one in the `t`s, packed
(`Mathri.Special.BetaincReg.Pack`): `HP`, `IsH`. Where that has no negative coefficient, the polynomial is nonnegative on the
box (`hnn_spec`).
-/
module

public import Mathri.Special.BetaincReg.Pack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg

open Mathri.Poly

/-- `(l + h·t)/(q + g·t)`. -/
structure Iv where
  l : ℤ
  h : ℤ
  q : ℤ
  g : ℤ

noncomputable def Iv.n (I : Iv) (t : ℝ) : ℝ := I.l + I.h * t
noncomputable def Iv.d (I : Iv) (t : ℝ) : ℝ := I.q + I.g * t
noncomputable def Iv.v (I : Iv) (t : ℝ) : ℝ := I.n t / I.d t

/-- `x` is in the interval. -/
def Iv.In (I : Iv) (x : ℝ) : Prop := ∃ t, 0 ≤ t ∧ 0 < I.d t ∧ I.v t = x

theorem Iv.in_up {I : Iv} (hq : 0 < I.q) (hg : 0 < I.g) {x : ℝ} (h1 : (I.l : ℝ) ≤ x * I.q) (h2 : x * I.g < I.h) : I.In x := by
  have q0 : (0 : ℝ) < I.q := by exact_mod_cast hq
  have g0 : (0 : ℝ) < I.g := by exact_mod_cast hg
  have hd : 0 < I.h - x * I.g := by linarith only [h2]
  have ht : 0 ≤ (x * I.q - I.l) / (I.h - x * I.g) := div_nonneg (by linarith only [h1]) hd.le
  have h0 : 0 < I.d ((x * I.q - I.l) / (I.h - x * I.g)) := by unfold Iv.d; positivity
  refine ⟨_, ht, h0, ?_⟩
  rw [Iv.v, div_eq_iff h0.ne', Iv.n, Iv.d]
  have := hd.ne'
  field_simp; ring

theorem Iv.in_down {I : Iv} (hq : 0 < I.q) (hg : 0 < I.g) {x : ℝ} (h1 : x * I.q ≤ I.l) (h2 : (I.h : ℝ) < x * I.g) : I.In x := by
  have q0 : (0 : ℝ) < I.q := by exact_mod_cast hq
  have g0 : (0 : ℝ) < I.g := by exact_mod_cast hg
  have hd : 0 < x * I.g - I.h := by linarith only [h2]
  have ht : 0 ≤ (I.l - x * I.q) / (x * I.g - I.h) := div_nonneg (by linarith only [h1]) hd.le
  have h0 : 0 < I.d ((I.l - x * I.q) / (x * I.g - I.h)) := by unfold Iv.d; positivity
  refine ⟨_, ht, h0, ?_⟩
  rw [Iv.v, div_eq_iff h0.ne', Iv.n, Iv.d]
  have := hd.ne'
  field_simp; ring

/-- A point. -/
theorem Iv.in_pt (l : ℤ) {q : ℤ} (hq : 0 < q) : (⟨l, 0, q, 0⟩ : Iv).In (l / q) :=
  ⟨0, le_rfl, by simp [Iv.d]; exact_mod_cast hq, by simp [Iv.v, Iv.n, Iv.d]⟩

structure Bx where
  B : ℕ
  D : ℕ
  E : ℕ
  X : Iv
  Y : Iv
  Z : Iv

/-- A packed polynomial, times the denominators to these powers. -/
structure HP where
  P : Pk
  i : ℕ
  j : ℕ
  k : ℕ

def forceH {α : Type} (H : HP) (k : HP → α) : α :=
  match H with
  | ⟨P, a, b, c⟩ => forceP P fun P => forceN a fun a => forceN b fun b => forceN c fun c => k ⟨P, a, b, c⟩

@[simp] theorem forceH_eq {α : Type} (H : HP) (k : HP → α) : forceH H k = k H := by simp [forceH]

def IsH (b : Bx) (f : ℝ → ℝ → ℝ → ℝ) (H : HP) : Prop :=
  ∃ F, IsP b.B b.D b.E F H.P ∧ ∀ u v s, 0 < b.X.d u → 0 < b.Y.d v → 0 < b.Z.d s →
    F u v s = f (b.X.v u) (b.Y.v v) (b.Z.v s) * (b.X.d u ^ H.i * b.Y.d v ^ H.j * b.Z.d s ^ H.k)

/-- `x^n·P`. -/
def pwP (x P : Pk) : ℕ → Pk
  | 0 => P
  | n + 1 => forceP (pwP x P n) fun q => mulP x q

def lnP (l h : ℤ) (t : Pk) : Pk := addP (cP l) (smulP h t)

def hc (z : ℤ) : HP := ⟨cP z, 0, 0, 0⟩
def hx (b : Bx) : HP := ⟨lnP b.X.l b.X.h (uP b.B), 1, 0, 0⟩
def hy (b : Bx) : HP := ⟨lnP b.Y.l b.Y.h (vP b.B b.D), 0, 1, 0⟩
def hz (b : Bx) : HP := ⟨lnP b.Z.l b.Z.h (sP b.B b.D b.E), 0, 0, 1⟩

def hmul (G H : HP) : HP := forceH G fun G => forceH H fun H => forceH ⟨mulP G.P H.P, G.i + H.i, G.j + H.j, G.k + H.k⟩ id

def hsm (z : ℤ) (H : HP) : HP := forceH H fun H => forceH ⟨smulP z H.P, H.i, H.j, H.k⟩ id

/-- `H` with the denominators to the powers `i`, `j`, `k`, where those are larger. -/
def hup (b : Bx) (H : HP) (i j k : ℕ) : HP := forceH H fun H =>
  ⟨pwP (lnP b.Z.q b.Z.g (sP b.B b.D b.E)) (pwP (lnP b.Y.q b.Y.g (vP b.B b.D)) (pwP (lnP b.X.q b.X.g (uP b.B)) H.P (i - H.i)) (j - H.j))
    (k - H.k), H.i + (i - H.i), H.j + (j - H.j), H.k + (k - H.k)⟩

def hadd (b : Bx) (G H : HP) : HP := forceH G fun G => forceH H fun H =>
  forceH ⟨addP (hup b G H.i H.j H.k).P (hup b H G.i G.j G.k).P, G.i + (H.i - G.i), G.j + (H.j - G.j), G.k + (H.k - G.k)⟩ id

section
variable {b : Bx} {f g : ℝ → ℝ → ℝ → ℝ} {G H : HP}

theorem IsH.congr (h : IsH b f H) (e : ∀ x y z, f x y z = g x y z) : IsH b g H := by
  obtain rfl : f = g := by funext x y z; exact e x y z
  exact h

theorem hc_ok (z : ℤ) : IsH b (fun _ _ _ => z) (hc z) := ⟨_, cP_ok z, fun u v s _ _ _ => by simp [hc]⟩

private theorem lnP_ok {B D E : ℕ} {F : ℝ → ℝ → ℝ → ℝ} {P : Pk} (h : IsP B D E F P) (l k : ℤ) :
    IsP B D E (fun u v s => l + k * F u v s) (lnP l k P) := addP_ok (cP_ok l) (smulP_ok k h)

theorem hx_ok : IsH b (fun x _ _ => x) (hx b) :=
  ⟨_, lnP_ok uP_ok _ _, fun u v s h _ _ => by simp only [hx, pow_one, pow_zero, mul_one]; rw [Iv.v, div_mul_cancel₀ _ h.ne']; rfl⟩
theorem hy_ok : IsH b (fun _ y _ => y) (hy b) :=
  ⟨_, lnP_ok vP_ok _ _, fun u v s _ h _ => by simp only [hy, pow_one, pow_zero, mul_one, one_mul]; rw [Iv.v, div_mul_cancel₀ _ h.ne']; rfl⟩
theorem hz_ok : IsH b (fun _ _ z => z) (hz b) :=
  ⟨_, lnP_ok sP_ok _ _, fun u v s _ _ h => by simp only [hz, pow_one, pow_zero, one_mul]; rw [Iv.v, div_mul_cancel₀ _ h.ne']; rfl⟩

theorem hmul_ok (hG : IsH b f G) (hH : IsH b g H) : IsH b (fun x y z => f x y z * g x y z) (hmul G H) := by
  obtain ⟨F1, a1, a2⟩ := hG
  obtain ⟨F2, b1, b2⟩ := hH
  simp only [hmul, forceH_eq, id]
  exact ⟨_, mulP_ok a1 b1, fun u v s h1 h2 h3 => by simp only [a2 u v s h1 h2 h3, b2 u v s h1 h2 h3, pow_add]; ring⟩

theorem hsm_ok (c : ℤ) (hH : IsH b g H) : IsH b (fun x y z => c * g x y z) (hsm c H) := by
  obtain ⟨F2, b1, b2⟩ := hH
  simp only [hsm, forceH_eq, id]
  exact ⟨_, smulP_ok c b1, fun u v s h1 h2 h3 => by simp only [b2 u v s h1 h2 h3]; ring⟩

private theorem pwP_ok {B D E : ℕ} {F X : ℝ → ℝ → ℝ → ℝ} {P x : Pk} (h : IsP B D E F P) (hx : IsP B D E X x) :
    ∀ n, IsP B D E (fun u v s => X u v s ^ n * F u v s) (pwP x P n)
  | 0 => h.congr fun u v s => by rw [pow_zero, one_mul]
  | n + 1 => by rw [pwP, forceP_eq]; exact (mulP_ok hx (pwP_ok h hx n)).congr fun u v s => by rw [pow_succ]; ring

theorem hup_ok (hH : IsH b g H) (i j k : ℕ) : IsH b g (hup b H i j k) := by
  obtain ⟨F2, b1, b2⟩ := hH
  simp only [hup, forceH_eq]
  exact ⟨_, pwP_ok (pwP_ok (pwP_ok b1 (lnP_ok uP_ok _ _) _) (lnP_ok vP_ok _ _) _) (lnP_ok sP_ok _ _) _, fun u v s h1 h2 h3 => by
    simp only [b2 u v s h1 h2 h3, pow_add, Iv.d]; ring⟩

theorem hadd_ok (hG : IsH b f G) (hH : IsH b g H) : IsH b (fun x y z => f x y z + g x y z) (hadd b G H) := by
  obtain ⟨F1, a1, a2⟩ := hup_ok hG H.i H.j H.k
  obtain ⟨F2, b1, b2⟩ := hup_ok hH G.i G.j G.k
  simp only [hadd, forceH_eq, id]
  refine ⟨_, addP_ok a1 b1, fun u v s h1 h2 h3 => ?_⟩
  have e : ∀ m n : ℕ, m + (n - m) = n + (m - n) := fun m n => by omega
  simp only [a2 u v s h1 h2 h3, b2 u v s h1 h2 h3, hup, forceH_eq]
  rw [e H.i, e H.j, e H.k]; ring

/-- No negative coefficient, in `T` digits. -/
def hnn (b : Bx) (T : ℕ) (H : HP) : Bool := forceH H fun H => nnP b.B b.D b.E T H.P

theorem hnn_spec {T : ℕ} (hH : IsH b f H) (h : hnn b T H = true) (hB : 0 < b.B) {x y z : ℝ} (hx : b.X.In x) (hy : b.Y.In y)
    (hz : b.Z.In z) : 0 ≤ f x y z := by
  obtain ⟨F, a1, a2⟩ := hH
  obtain ⟨u, u0, u1, rfl⟩ := hx
  obtain ⟨v, v0, v1, rfl⟩ := hy
  obtain ⟨s, s0, s1, rfl⟩ := hz
  rw [hnn, forceH_eq] at h
  have := nnP_spec a1 h hB u0 v0 s0
  rw [a2 u v s u1 v1 s1] at this
  exact nonneg_of_mul_nonneg_left this (by positivity)
end

end Mathri.Special.BetaincReg
