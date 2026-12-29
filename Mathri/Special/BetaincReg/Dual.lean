/-
Polynomials on a box (`Mathri.Special.BetaincReg.Hom`) with their derivatives in the first variable: `DH`, `IsD`. The
computations are written once over an algebra `Alg`, for the real numbers (`Alg.re`) and for the kernel (`Alg.du`).
-/
module

public import Mathri.Special.BetaincReg.Hom
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- A value and a derivative. -/
structure DH where
  v : HP
  d : HP

def forceD {α : Type} (H : DH) (k : DH → α) : α :=
  match H with
  | ⟨a, b⟩ => forceH a fun a => forceH b fun b => k ⟨a, b⟩

@[simp] theorem forceD_eq {α : Type} (H : DH) (k : DH → α) : forceD H k = k H := by simp [forceD]

/-- `D` packs `f` and its derivative in `x`. -/
def IsD (b : Bx) (f : ℝ → ℝ → ℝ → ℝ) (D : DH) : Prop :=
  ∃ f', IsH b f D.v ∧ IsH b f' D.d ∧ ∀ x y z, HasDerivAt (fun x => f x y z) (f' x y z) x

/-- The operations of a computation, with `fo` to evaluate a value first. -/
structure Alg (α : Type) where
  c : ℤ → α
  sm : ℤ → α → α
  add : α → α → α
  mul : α → α → α
  fo : ∀ {β : Type}, α → (α → β) → β

noncomputable def Alg.re : Alg ℝ := ⟨fun z => z, fun z x => z * x, (· + ·), (· * ·), fun a k => k a⟩

def dadd (b : Bx) (G H : DH) : DH := ⟨hadd b G.v H.v, hadd b G.d H.d⟩
def dmul (b : Bx) (G H : DH) : DH := ⟨hmul G.v H.v, hadd b (hmul G.d H.v) (hmul G.v H.d)⟩
def dsm (z : ℤ) (H : DH) : DH := ⟨hsm z H.v, hsm z H.d⟩

def Alg.du (b : Bx) : Alg DH :=
  ⟨fun z => ⟨hc z, hc 0⟩, fun z H => forceD H fun H => forceD (dsm z H) id,
    fun G H => forceD G fun G => forceD H fun H => forceD (dadd b G H) id,
    fun G H => forceD G fun G => forceD H fun H => forceD (dmul b G H) id, forceD⟩

/-- The variables. -/
def dx (b : Bx) : DH := ⟨hx b, hc 1⟩
def dy (b : Bx) : DH := ⟨hy b, hc 0⟩
def dz (b : Bx) : DH := ⟨hz b, hc 0⟩

section
variable {b : Bx} {f g : ℝ → ℝ → ℝ → ℝ} {G H : DH}

theorem IsD.congr (h : IsD b f H) (e : ∀ x y z, f x y z = g x y z) : IsD b g H := by
  obtain rfl : f = g := by funext x y z; exact e x y z
  exact h

theorem dx_ok : IsD b (fun x _ _ => x) (dx b) := ⟨_, hx_ok, hc_ok 1, fun x y z => by rw [Int.cast_one]; exact hasDerivAt_id' x⟩
theorem dy_ok : IsD b (fun _ y _ => y) (dy b) := ⟨_, hy_ok, hc_ok 0, fun x y z => by simpa using hasDerivAt_const x y⟩
theorem dz_ok : IsD b (fun _ _ z => z) (dz b) := ⟨_, hz_ok, hc_ok 0, fun x y z => by simpa using hasDerivAt_const x z⟩

theorem du_c (z : ℤ) : IsD b (fun _ _ _ => Alg.re.c z) ((Alg.du b).c z) :=
  ⟨_, hc_ok z, hc_ok 0, fun x _ _ => by simpa [Alg.re] using hasDerivAt_const x (z : ℝ)⟩

theorem du_sm (z : ℤ) (hH : IsD b f H) : IsD b (fun x y t => Alg.re.sm z (f x y t)) ((Alg.du b).sm z H) := by
  obtain ⟨f', h1, h2, h3⟩ := hH
  simp only [Alg.du, forceD_eq, id]
  exact ⟨_, hsm_ok z h1, hsm_ok z h2, fun x y t => (h3 x y t).const_mul (z : ℝ)⟩

theorem du_add (hG : IsD b f G) (hH : IsD b g H) : IsD b (fun x y t => Alg.re.add (f x y t) (g x y t)) ((Alg.du b).add G H) := by
  obtain ⟨f', h1, h2, h3⟩ := hG
  obtain ⟨g', k1, k2, k3⟩ := hH
  simp only [Alg.du, forceD_eq, id]
  exact ⟨_, hadd_ok h1 k1, hadd_ok h2 k2, fun x y t => (h3 x y t).add (k3 x y t)⟩

theorem du_mul (hG : IsD b f G) (hH : IsD b g H) : IsD b (fun x y t => Alg.re.mul (f x y t) (g x y t)) ((Alg.du b).mul G H) := by
  obtain ⟨f', h1, h2, h3⟩ := hG
  obtain ⟨g', k1, k2, k3⟩ := hH
  simp only [Alg.du, forceD_eq, id]
  exact ⟨_, hmul_ok h1 k1, hadd_ok (hmul_ok h2 k1) (hmul_ok h1 k2), fun x y t => (h3 x y t).mul (k3 x y t)⟩

theorem du_fo {β : Type} (H : DH) (k : DH → β) : (Alg.du b).fo H k = k H := forceD_eq H k
end

/-! Tables. -/

/-- `Σ_k (F l_k)·x^k`. -/
def tab {α β : Type} (A : Alg α) (x : α) (F : β → α) : List β → α
  | [] => A.c 0
  | [a] => F a
  | a :: l => A.fo (tab A x F l) fun q => A.add (F a) (A.mul x q)

theorem tab_ok {b : Bx} {β : Type} {x : ℝ → ℝ → ℝ → ℝ} {X : DH} (hX : IsD b x X) {F : β → DH} {r : β → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a, IsD b (r a) (F a)) :
    ∀ l : List β, IsD b (fun u v s => tab Alg.re (x u v s) (fun a => r a u v s) l) (tab (Alg.du b) X F l)
  | [] => du_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tab, du_fo]
    · exact du_add (h a) (du_mul hX (tab_ok hX h (c :: l)))
    · simp

/-- A table in one, two and three variables. -/
def t1 {α : Type} (A : Alg α) (x : α) (l : List ℤ) : α := tab A x A.c l
def t2 {α : Type} (A : Alg α) (x y : α) (l : List (List ℤ)) : α := tab A x (t1 A y) l
def t3 {α : Type} (A : Alg α) (x y z : α) (l : List (List (List ℤ))) : α := tab A x (t2 A y z) l

section
variable {b : Bx} {f g h : ℝ → ℝ → ℝ → ℝ} {F G H : DH}

theorem t1_ok (hf : IsD b f F) (l : List ℤ) : IsD b (fun u v s => t1 Alg.re (f u v s) l) (t1 (Alg.du b) F l) :=
  tab_ok hf (r := fun a _ _ _ => Alg.re.c a) du_c l

theorem t2_ok (hf : IsD b f F) (hg : IsD b g G) (l : List (List ℤ)) :
    IsD b (fun u v s => t2 Alg.re (f u v s) (g u v s) l) (t2 (Alg.du b) F G l) :=
  tab_ok hf (r := fun a u v s => t1 Alg.re (g u v s) a) (t1_ok hg) l

theorem t3_ok (hf : IsD b f F) (hg : IsD b g G) (hh : IsD b h H) (l : List (List (List ℤ))) :
    IsD b (fun u v s => t3 Alg.re (f u v s) (g u v s) (h u v s) l) (t3 (Alg.du b) F G H l) :=
  tab_ok hf (r := fun a u v s => t2 Alg.re (g u v s) (h u v s) a) (t2_ok hg hh) l
end

/-- What a check of a value proves. -/
theorem dnn_spec {b : Bx} {f : ℝ → ℝ → ℝ → ℝ} {H : DH} {T : ℕ} (hH : IsD b f H) (h : hnn b T H.v = true) (hB : 0 < b.B) {x y z : ℝ}
    (hx : b.X.In x) (hy : b.Y.In y) (hz : b.Z.In z) : 0 ≤ f x y z := by
  obtain ⟨f', h1, -, -⟩ := hH
  exact hnn_spec h1 h hB hx hy hz

end Mathri.Special.BetaincReg
