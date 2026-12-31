/-
The rational of the program against a polynomial with certified error. The program evaluates `N(x, v)/D(x, v)` with `x = (C0·s + C1)/2^h` and
`v = (E0·a + E1)/2^h`, `s` the variable of the path. On a piece `s = (tm + th·z)/q0`, `a = (am + ah·w)/q1`, `|w|, |z| ≤ 2`, and the polynomial is
`Q(w, z)/2^k`. The square of `(w, z)` is halved (`Cut`) until lower bounds of `D` and `Q` and an upper bound of the difference are enough.
-/
module

public import Mathri.Special.GammaIncInv.LowCell
public import Mathri.Real.PolyBound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb Set
open Mathri.Poly (forceN forceZ forceN_eq forceZ_eq)

/-- An argument `(A + B·y)/M`. -/
structure Aff where
  M : Int
  A : Int
  B : Int

/-- `V.M^J·c·r(V)`, the power of `w` outside. -/
def vrow (V : Aff) : ℕ → Int → Row → Poly
  | _, _, [] => []
  | 0, _, _ :: _ => []
  | J + 1, c, a :: r => padd [[c * a * V.M ^ (J + 1)]] (pt V.A V.B (vrow V J c r))

/-- `V.M^J·X.M^(rows)·p(X(z), V(w))`. -/
def subst (J : ℕ) (X V : Aff) : Poly → Poly
  | [] => []
  | r :: p => padd (vrow V J (X.M ^ (p.length + 1)) r) (pz X.A X.B (subst J X V p))

/-- `V.M^J·r(V(w))`. -/
def rowN (V : Aff) (w : Int) : ℕ → Row → Int
  | _, [] => 0
  | 0, _ :: _ => 0
  | J + 1, a :: r => a * V.M ^ (J + 1) + (V.A + V.B * w) * rowN V w J r

/-- The value of `subst J X V p` at `w`, `z`. -/
def polN (J : ℕ) (X V : Aff) (z w : Int) : Poly → Int
  | [] => 0
  | r :: p => X.M ^ (p.length + 1) * rowN V w J r + (X.A + X.B * z) * polN J X V z w p

/-- Bounds of the sums of the magnitudes of the coefficients. -/
def rowB (V : Aff) : ℕ → Row → ℕ
  | _, [] => 0
  | 0, _ :: _ => 0
  | J + 1, a :: r => a.natAbs * V.M.natAbs ^ (J + 1) + (V.A.natAbs + V.B.natAbs) * rowB V J r
def polB (J : ℕ) (X V : Aff) : Poly → ℕ
  | [] => 0
  | r :: p => X.M.natAbs ^ (p.length + 1) * rowB V J r + (X.A.natAbs + X.B.natAbs) * polB J X V p

/-- How to halve a square. -/
inductive Cut where
  | leaf : Cut
  | cw : Cut → Cut → Cut
  | cz : Cut → Cut → Cut

/-- `f` at the leaves: the box `w = (w0 + w')/2^ew`, `z = (z0 + z')/2^ez`. -/
def Cut.all (f : Int → ℕ → Int → ℕ → Bool) : Cut → Int → ℕ → Int → ℕ → Bool
  | leaf, w0, ew, z0, ez => f w0 ew z0 ez
  | cw l r, w0, ew, z0, ez => forceN (ew + 1) fun ew => (forceZ (2 * w0 - 2) fun w0 => l.all f w0 ew z0 ez) &&
      forceZ (2 * w0 + 2) fun w0 => r.all f w0 ew z0 ez
  | cz l r, w0, ew, z0, ez => forceN (ez + 1) fun ez => (forceZ (2 * z0 - 2) fun z0 => l.all f w0 ew z0 ez) &&
      forceZ (2 * z0 + 2) fun z0 => r.all f w0 ew z0 ez

/-- A rational of the program: coefficients in units of `2^-s`; both lists have as many rows, of at most `J` entries. -/
structure RatP where
  C0 : Int
  C1 : Int
  E0 : Int
  E1 : Int
  h : ℕ
  s : ℕ
  J : ℕ
  N : Poly
  D : Poly

/-- A piece: `s = (tm + th·z)/q0`, `a = (am + ah·w)/q1`, the polynomial `Qt(z, w)/2^k`, the power of `z` outside, rows of `K` entries. -/
structure PieceP where
  tm : Int
  th : Int
  q0 : ℕ
  am : Int
  ah : Int
  q1 : ℕ
  k : ℕ
  K : ℕ
  Qt : Poly

namespace RatP

/-- `(c·s + d)/2^h` for `s = (m + r·y)/q`, `y = (y0 + y')/2^e`. -/
def aff (c d m r : Int) (h q : ℕ) (y0 : Int) (e : ℕ) : Aff := ⟨2 ^ h * q * 2 ^ e, c * (m * 2 ^ e + r * y0) + d * q * 2 ^ e, c * r⟩

/-- `V` with its numbers evaluated. -/
def _root_.Mathri.Special.GammaIncInv.Aff.force {α : Type} (V : Aff) (k : Aff → α) : α := forceZ V.M fun m => forceZ V.A fun a => forceZ V.B fun b => k ⟨m, a, b⟩

theorem _root_.Mathri.Special.GammaIncInv.Aff.force_eq {α : Type} (V : Aff) (k : Aff → α) : V.force k = k V := by simp only [Aff.force, forceZ_eq]

/-- Below `subst J X V p` on `|w|, |z| ≤ 2`, from its value at one point. -/
def lowB (J : ℕ) (X V : Aff) (p : Poly) (b m : ℕ) : Int :=
  forceZ (polN J X V (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) p) fun n => plow (pE (unpack (2 ^ b) (2 ^ ((b + 1) * m - 1)) J m n))

/-- On one box: `N/D` within `g/2^32` relatively of the polynomial, and `D ≥ 2^-14`. `K·n - d·q` is one integer, from the values at a point
where its coefficients are digits (`Pack.lean`); `K·n` less its bound is one of `d·q` from below. -/
def box (F : RatP) (P : PieceP) (g : ℕ) (w0 : Int) (ew : ℕ) (z0 : Int) (ez : ℕ) : Bool :=
  (aff F.C0 F.C1 P.tm P.th F.h P.q0 z0 ez).force fun X =>
  (aff F.E0 F.E1 P.am P.ah F.h P.q1 w0 ew).force fun V =>
  (Aff.mk (2 ^ ez) z0 1).force fun Z => (Aff.mk (2 ^ ew) w0 1).force fun W =>
  forceN ((2 ^ ew) ^ P.K * (2 ^ ez) ^ P.Qt.length * 2 ^ P.k) fun K =>
  forceN (Nat.log2 (K * polB F.J X V F.N + polB F.J X V F.D * polB P.K Z W P.Qt) + 1) fun b =>
  forceN (F.D.length + P.Qt.length) fun m =>
  forceZ (2 ^ (b + 1)) fun z => forceZ (2 ^ ((b + 1) * m)) fun w =>
  forceZ (polN F.J X V z w F.N) fun n => forceZ (polN F.J X V z w F.D) fun d => forceZ (polN P.K Z W z w P.Qt) fun q =>
  forceN (Nat.log2 (polB F.J X V F.N + polB F.J X V F.D) + 1) fun b' =>
  forceZ (lowB F.J X V F.D b' F.D.length) fun l => forceZ (lowB F.J X V F.N b' F.D.length) fun r =>
  forceN (pmag (pE (unpack (2 ^ b) (2 ^ ((b + 1) * m - 1)) (F.J + P.K) m (K * n - d * q)))) fun e =>
  (decide (0 < F.D.length) && decide (K * polB F.J X V F.N + polB F.J X V F.D * polB P.K Z W P.Qt < 2 ^ b) && decide (polB F.J X V F.N < 2 ^ b') &&
    decide (polB F.J X V F.D < 2 ^ b')) &&
  (decide (0 < l) && decide (0 < r) && decide (V.M ^ F.J * X.M ^ F.D.length * 2 ^ F.s ≤ 2 ^ 14 * l) &&
  decide (((2 ^ 32 + g) * e : ℤ) ≤ g * (K * r)))

/-- On the part `z = (z0 + z')/2^ez` of the piece. -/
def cmpAt (F : RatP) (P : PieceP) (g : ℕ) (z0 : Int) (ez : ℕ) (c : Cut) : Bool :=
  (decide (0 < P.q0) && decide (0 < P.q1) && decide (F.N.length = F.D.length)) &&
  (F.N.all (fun r => decide (r.length ≤ F.J)) && F.D.all (fun r => decide (r.length ≤ F.J)) && P.Qt.all (fun r => decide (r.length ≤ P.K))) &&
  c.all (F.box P g) 0 0 z0 ez

/-- On the whole piece. -/
def cmp (F : RatP) (P : PieceP) (g : ℕ) (c : Cut) : Bool := F.cmpAt P g 0 0 c

end RatP

noncomputable section

def Aff.at (V : Aff) (y : ℝ) : ℝ := (V.A + V.B * y) / V.M

theorem ev_vrow {V : Aff} (hV : (V.M : ℝ) ≠ 0) (w z : ℝ) : ∀ (J : ℕ) (c : Int) (r : Row), r.length ≤ J →
    ev (vrow V J c r) w z = V.M ^ J * c * rv r (V.at w)
  | J, c, [], _ => by simp [vrow, ev, rv]
  | 0, c, a :: r, h => by simp at h
  | J + 1, c, a :: r, h => by
    simp only [vrow, ev_padd, ev_pt, ev, rv, ev_vrow hV w z J c r (by simpa using h), Aff.at]; push_cast; rw [pow_succ]; field_simp; ring

theorem ev_subst {J : ℕ} {X V : Aff} (hX : (X.M : ℝ) ≠ 0) (hV : (V.M : ℝ) ≠ 0) (w z : ℝ) : ∀ p : Poly,
    p.all (fun r => decide (r.length ≤ J)) = true → ev (subst J X V p) w z = V.M ^ J * X.M ^ p.length * ev p (X.at z) (V.at w)
  | [], _ => by simp [subst, ev]
  | r :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [subst, ev, ev_padd, ev_pz, ev_vrow hV w z J _ r h.1, ev_subst hX hV w z p h.2, List.length_cons]
    have : X.A + X.B * z = X.at z * X.M := by rw [Aff.at, div_mul_cancel₀ _ hX]
    rw [this]; push_cast; rw [pow_succ]; ring

theorem rowN_cast {V : Aff} (hV : (V.M : ℝ) ≠ 0) (w : Int) : ∀ (J : ℕ) (r : Row), r.length ≤ J → (rowN V w J r : ℝ) = V.M ^ J * rv r (V.at w)
  | J, [], _ => by simp [rowN, rv]
  | 0, a :: r, h => by simp at h
  | J + 1, a :: r, h => by
    have : V.A + V.B * (w : ℝ) = V.at w * V.M := by rw [Aff.at, div_mul_cancel₀ _ hV]
    simp only [rowN, rv]; push_cast
    rw [rowN_cast hV w J r (by simpa using h), this, pow_succ]; ring

theorem polN_eq {J : ℕ} {X V : Aff} (hX : (X.M : ℝ) ≠ 0) (hV : (V.M : ℝ) ≠ 0) (z w : Int) {p : Poly}
    (h : p.all (fun r => decide (r.length ≤ J)) = true) : polN J X V z w p = pack z w (subst J X V p) := by
  have key : ∀ p : Poly, p.all (fun r => decide (r.length ≤ J)) = true → (polN J X V z w p : ℝ) = V.M ^ J * X.M ^ p.length * ev p (X.at z) (V.at w) := by
    intro p
    induction p with
    | nil => intro _; simp [polN, ev]
    | cons r p ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have : X.A + X.B * (z : ℝ) = X.at z * X.M := by rw [Aff.at, div_mul_cancel₀ _ hX]
      simp only [polN, ev, List.length_cons]; push_cast
      rw [rowN_cast hV w J r h.1, ih h.2, this, pow_succ]; ring
  have k := pack_cast z w (subst J X V p)
  rw [ev_subst hX hV _ _ p h, ← key p h] at k
  exact_mod_cast k.symm

theorem PB_vrow (V : Aff) : ∀ (J : ℕ) (c : Int) (r : Row), r.length ≤ J → PB r.length 1 (c.natAbs * rowB V J r) (vrow V J c r)
  | J, c, [], _ => by simp [vrow, PB, pn]
  | 0, c, a :: r, h => by simp at h
  | J + 1, c, a :: r, h => by
    have h1 : PB 1 1 (c * a * V.M ^ (J + 1)).natAbs [[c * a * V.M ^ (J + 1)]] := by simp [PB, pn, rn]
    have h2 := (PB_vrow V J c r (by simpa using h)).pt V.A V.B
    refine (h1.add h2).mono (by simp) (by simp) ?_
    simp only [rowB, Int.natAbs_mul, Int.natAbs_pow]; apply le_of_eq; ring

theorem PB_pz {n m B : ℕ} (a b : Int) {p : Poly} (h : PB n m B p) : PB n (m + 1) ((a.natAbs + b.natAbs) * B) (pz a b p) :=
  h.map (fun r hr => by simp only [length_radd, length_rsc, List.length_cons]; omega) fun r => by
    refine (rn_radd _ _).trans ?_
    simp only [rn, rn_rsc, Int.natAbs_zero, zero_add]; rw [Nat.add_mul]

theorem PB_subst (J : ℕ) (X V : Aff) : ∀ p : Poly, p.all (fun r => decide (r.length ≤ J)) = true → PB J p.length (polB J X V p) (subst J X V p)
  | [], _ => by simp [subst, PB, pn]
  | r :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ((PB_vrow V J (X.M ^ (p.length + 1)) r h.1).add (PB_pz X.A X.B (PB_subst J X V p h.2))).mono (max_le h.1 le_rfl) (by simp) ?_
    simp only [polB, Int.natAbs_pow]; exact le_rfl

theorem unpack_ev {b m n B : ℕ} (m0 : 0 < m) {p : Poly} (hp : PB n m B p) (hB : B < 2 ^ b) (w z : ℝ) :
    ev (unpack (2 ^ b) (2 ^ ((b + 1) * m - 1)) n m (pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) p)) w z = ev p w z := by
  have e1 : (2 : Int) * 2 ^ b = 2 ^ (b + 1) := by ring
  have e2 : (2 : Int) * 2 ^ ((b + 1) * m - 1) = 2 ^ ((b + 1) * m) := by
    rw [← pow_succ']; congr 1
    have : 0 < (b + 1) * m := by positivity
    omega
  have k := ev_unpack (h := 2 ^ b) (H := 2 ^ ((b + 1) * m - 1)) (m := m) (by positivity) (by rw [e1, e2, ← pow_mul]) w z n p
    (hp.small (by exact_mod_cast hB))
  rwa [e1, e2] at k

theorem lowB_le {J b m : ℕ} {X V : Aff} (hX : (X.M : ℝ) ≠ 0) (hV : (V.M : ℝ) ≠ 0) {p : Poly}
    (h : p.all (fun r => decide (r.length ≤ J)) = true) (m0 : 0 < m) (hm : p.length ≤ m) (hB : polB J X V p < 2 ^ b) {w z : ℝ}
    (hw : |w| ≤ 2) (hz : |z| ≤ 2) : (RatP.lowB J X V p b m : ℝ) ≤ ev (subst J X V p) w z := by
  rw [RatP.lowB, forceZ_eq, polN_eq hX hV _ _ h, ← unpack_ev m0 ((PB_subst J X V p h).mono le_rfl hm le_rfl) hB w z]
  exact plow_le hw hz _

theorem half {y : ℝ} (hy : |y| ≤ 2) : (∃ y', |y'| ≤ 2 ∧ y = -1 + y' / 2) ∨ ∃ y', |y'| ≤ 2 ∧ y = 1 + y' / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases le_total y 0 with h | h
  · exact Or.inl ⟨2 * (y + 1), abs_le.2 ⟨by linarith only [h1], by linarith only [h]⟩, by ring⟩
  · exact Or.inr ⟨2 * (y - 1), abs_le.2 ⟨by linarith only [h], by linarith only [h2]⟩, by ring⟩

theorem Cut.all_spec {f : Int → ℕ → Int → ℕ → Bool} {G : ℝ → ℝ → Prop}
    (hf : ∀ w0 ew z0 ez, f w0 ew z0 ez = true → ∀ w z : ℝ, |w| ≤ 2 → |z| ≤ 2 → G ((w0 + w) / 2 ^ ew) ((z0 + z) / 2 ^ ez)) :
    ∀ (c : Cut) (w0 : Int) (ew : ℕ) (z0 : Int) (ez : ℕ), c.all f w0 ew z0 ez = true → ∀ w z : ℝ, |w| ≤ 2 → |z| ≤ 2 →
      G ((w0 + w) / 2 ^ ew) ((z0 + z) / 2 ^ ez)
  | leaf, w0, ew, z0, ez, h, w, z, hw, hz => hf w0 ew z0 ez h w z hw hz
  | .cw l r, w0, ew, z0, ez, h, w, z, hw, hz => by
    simp only [Cut.all, forceN_eq, forceZ_eq, Bool.and_eq_true] at h
    rcases half hw with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · have := Cut.all_spec hf l _ _ _ _ h.1 y z hy hz
      convert this using 1; rw [e]; push_cast; rw [pow_succ]; field_simp; ring
    · have := Cut.all_spec hf r _ _ _ _ h.2 y z hy hz
      convert this using 1; rw [e]; push_cast; rw [pow_succ]; field_simp; ring
  | .cz l r, w0, ew, z0, ez, h, w, z, hw, hz => by
    simp only [Cut.all, forceN_eq, forceZ_eq, Bool.and_eq_true] at h
    rcases half hz with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · have := Cut.all_spec hf l _ _ _ _ h.1 w y hw hy
      convert this using 1; rw [e]; push_cast; rw [pow_succ]; field_simp; ring
    · have := Cut.all_spec hf r _ _ _ _ h.2 w y hw hy
      convert this using 1; rw [e]; push_cast; rw [pow_succ]; field_simp; ring

namespace RatP

/-- The numerator and the denominator at the exact `x`, `v`. -/
def num (F : RatP) (x v : ℝ) : ℝ := ev F.N x v / 2 ^ F.s
def den (F : RatP) (x v : ℝ) : ℝ := ev F.D x v / 2 ^ F.s
def argx (F : RatP) (s : ℝ) : ℝ := (F.C0 * s + F.C1) / 2 ^ F.h
def argv (F : RatP) (a : ℝ) : ℝ := (F.E0 * a + F.E1) / 2 ^ F.h

/-- `N/D` within `g/2^32` relatively of `R`, and `D ≥ 2^-14`. -/
def Good (F : RatP) (g : ℕ) (s a R : ℝ) : Prop :=
  1 / 2 ^ 14 ≤ F.den (F.argx s) (F.argv a) ∧ 0 < R ∧ |F.num (F.argx s) (F.argv a) / F.den (F.argx s) (F.argv a) - R| ≤ g / 2 ^ 32 * R

theorem aff_at (c d m r : Int) (h : ℕ) {q : ℕ} (hq : 0 < q) (y0 : Int) (e : ℕ) (y : ℝ) :
    (0 : ℝ) < (aff c d m r h q y0 e).M ∧ (aff c d m r h q y0 e).at y = (c * ((m + r * ((y0 + y) / 2 ^ e)) / q) + d) / 2 ^ h := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · simp only [aff]; push_cast; positivity
  · simp only [aff, Aff.at]; push_cast; field_simp; ring

theorem of_cmpAt {F : RatP} {P : PieceP} {g : ℕ} {z1 : Int} {e1 : ℕ} {c : Cut} (h : F.cmpAt P g z1 e1 c = true) {w z : ℝ} (hw : |w| ≤ 2)
    (hz : |z| ≤ 2) : F.Good g ((P.tm + P.th * ((z1 + z) / 2 ^ e1)) / P.q0) ((P.am + P.ah * w) / P.q1) (ev P.Qt ((z1 + z) / 2 ^ e1) w / 2 ^ P.k) := by
  simp only [cmpAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq0, hq1⟩, h2⟩, ⟨h3, h4⟩, h0⟩, hc⟩ := h
  have key := Cut.all_spec (G := fun w z => F.Good g ((P.tm + P.th * z) / P.q0) ((P.am + P.ah * w) / P.q1) (ev P.Qt z w / 2 ^ P.k)) ?_ c 0 0 z1 e1 hc w z hw hz
  · simpa using key
  clear hc hw hz w z
  intro w0 ew z0 ez hb w z hw hz
  simp only [box, Aff.force_eq, forceN_eq, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨X0, eX⟩ := aff_at F.C0 F.C1 P.tm P.th F.h hq0 z0 ez z
  obtain ⟨V0, eV⟩ := aff_at F.E0 F.E1 P.am P.ah F.h hq1 w0 ew w
  set X := aff F.C0 F.C1 P.tm P.th F.h P.q0 z0 ez
  set V := aff F.E0 F.E1 P.am P.ah F.h P.q1 w0 ew
  set Z : Aff := ⟨2 ^ ez, z0, 1⟩ with hZ
  set W : Aff := ⟨2 ^ ew, w0, 1⟩ with hW
  have Z0 : (0 : ℝ) < Z.M := by rw [hZ]; push_cast; positivity
  have W0 : (0 : ℝ) < W.M := by rw [hW]; push_cast; positivity
  set K : ℕ := (2 ^ ew) ^ P.K * (2 ^ ez) ^ P.Qt.length * 2 ^ P.k with hK
  set b := Nat.log2 (K * polB F.J X V F.N + polB F.J X V F.D * polB P.K Z W P.Qt) + 1
  set m := F.D.length + P.Qt.length with hm
  set b' := Nat.log2 (polB F.J X V F.N + polB F.J X V F.D) + 1
  obtain ⟨⟨⟨⟨m0, b1⟩, b2⟩, b3⟩, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := hb
  have ex : F.argx ((P.tm + P.th * ((z0 + z) / 2 ^ ez)) / P.q0) = X.at z := eX.symm
  have ev' : F.argv ((P.am + P.ah * ((w0 + w) / 2 ^ ew)) / P.q1) = V.at w := eV.symm
  have pN := PB_subst F.J X V F.N h3
  have pD := PB_subst F.J X V F.D h4
  have pQ := PB_subst P.K Z W P.Qt h0
  rw [polN_eq X0.ne' V0.ne' _ _ h3, polN_eq X0.ne' V0.ne' _ _ h4, polN_eq Z0.ne' W0.ne' _ _ h0] at h8
  have en := ev_subst (J := F.J) X0.ne' V0.ne' w z F.N h3
  have ed := ev_subst (J := F.J) X0.ne' V0.ne' w z F.D h4
  have eq := ev_subst (J := P.K) Z0.ne' W0.ne' w z P.Qt h0
  set np := subst F.J X V F.N
  set dp := subst F.J X V F.D
  set qp := subst P.K Z W P.Qt
  have pE' : PB (F.J + P.K) m (K * polB F.J X V F.N + polB F.J X V F.D * polB P.K Z W P.Qt)
      (padd (pmap (rsc K) np) (pmap (rsc (-1)) (pprod dp qp))) := by
    refine ((pN.sc K).add ((pD.prod pQ).sc (-1))).mono (by omega) (by omega) ?_
    simp
  have pk : (K : Int) * pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) np - pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) dp * pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) qp =
      pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) (padd (pmap (rsc K) np) (pmap (rsc (-1)) (pprod dp qp))) := by
    have : ∀ x y : Int, (x : ℝ) = y → x = y := fun x y h => by exact_mod_cast h
    apply this
    push_cast
    simp only [pack_cast, ev_padd, ev_sc, ev_pprod]; push_cast; ring
  rw [pk] at h8
  have l1 := lowB_le X0.ne' V0.ne' h4 m0 le_rfl b3 hw hz
  have r1 := lowB_le X0.ne' V0.ne' h3 m0 h2.le b2 hw hz
  have m1 := abs_ev_le hw hz (unpack (2 ^ b) (2 ^ ((b + 1) * m - 1)) (F.J + P.K) m
    (pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) (padd (pmap (rsc K) np) (pmap (rsc (-1)) (pprod dp qp)))))
  rw [unpack_ev (by omega) pE' b1, ev_padd, ev_sc, ev_sc, ev_pprod] at m1
  generalize lowB F.J X V F.D b' F.D.length = l at *
  generalize lowB F.J X V F.N b' F.D.length = r at *
  generalize pmag (pE (unpack (2 ^ b) (2 ^ ((b + 1) * m - 1)) (F.J + P.K) m
    (pack (2 ^ (b + 1)) (2 ^ ((b + 1) * m)) (padd (pmap (rsc K) np) (pmap (rsc (-1)) (pprod dp qp)))))) = e at *
  have h5' : (0 : ℝ) < l := by exact_mod_cast h5
  have h6' : (0 : ℝ) < r := by exact_mod_cast h6
  have h7' : (V.M ^ F.J * X.M ^ F.D.length * 2 ^ F.s : ℝ) ≤ 2 ^ 14 * l := by exact_mod_cast h7
  have h8' : ((2 ^ 32 + g) * e : ℝ) ≤ g * (K * r) := by exact_mod_cast h8
  have K00 : (0 : ℝ) < K := by rw [hK]; positivity
  have hKr : (K : ℝ) = (2 ^ ew) ^ P.K * (2 ^ ez) ^ P.Qt.length * 2 ^ P.k := by rw [hK]; push_cast; ring
  simp only [hZ, hW, Aff.at] at eq
  push_cast at m1 eq
  rw [h2] at en
  rw [show ((z0 : ℝ) + 1 * z) = z0 + z by ring, show ((w0 : ℝ) + 1 * w) = w0 + w by ring] at eq
  simp only [Good]
  rw [ex, ev', num, den]
  clear pk pE' pN pD pQ b1 b2 b3 h5 h6 h7 h8
  generalize ev np w z = n at *
  generalize ev dp w z = d at *
  generalize ev qp w z = q at *
  generalize ev P.Qt ((z0 + z) / 2 ^ ez) ((w0 + w) / 2 ^ ew) = q' at *
  set H : ℝ := V.M ^ F.J * X.M ^ F.D.length with hH
  set H' : ℝ := (2 ^ ew) ^ P.K * (2 ^ ez) ^ P.Qt.length with hH'
  have K0 : 0 < H := by positivity
  have K1 : 0 < H' := by positivity
  generalize ev F.N (X.at z) (V.at w) = N' at *
  generalize ev F.D (X.at z) (V.at w) = D' at *
  have d0 : 0 < d := h5'.trans_le l1
  -- `d·q` from below
  have Kn := mul_le_mul_of_nonneg_left r1 K00.le
  have Kr : 0 < (K : ℝ) * r := mul_pos K00 h6'
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have eK : (e : ℝ) < K * r := by
    by_contra hc
    have hc := not_lt.1 hc
    have k1 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith only [h8', k1, hc, Kr]
  have dq : K * r - e ≤ d * q := by linarith only [m3, Kn]
  have q1 : 0 < q := (mul_pos_iff_of_pos_left d0).1 (by linarith only [dq, eK])
  have D0 : 0 < D' := (mul_pos_iff_of_pos_left K0).1 (ed ▸ d0)
  have Q0 : 0 < q' := (mul_pos_iff_of_pos_left K1).1 (eq ▸ q1)
  refine ⟨?_, by positivity, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    refine le_of_mul_le_mul_left ?_ K0
    linarith only [h7', l1, ed]
  · have e3 : N' / 2 ^ F.s / (D' / 2 ^ F.s) - q' / 2 ^ P.k = (K * n + -1 * (d * q)) / (d * H' * 2 ^ P.k) := by
      rw [en, ed, eq, hKr]; field_simp; ring
    rw [e3, abs_div, abs_of_pos (by positivity : 0 < d * H' * 2 ^ P.k), div_le_iff₀ (by positivity)]
    have k1 := mul_le_mul_of_nonneg_left dq (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    have e4 : g / 2 ^ 32 * (q' / 2 ^ P.k) * (d * H' * 2 ^ P.k) = g * (d * q) / 2 ^ 32 := by rw [eq]; field_simp
    rw [e4, le_div_iff₀ (by positivity)]
    linarith only [k1, m1, h8']

theorem of_cmp {F : RatP} {P : PieceP} {g : ℕ} {c : Cut} (h : F.cmp P g c = true) {w z : ℝ} (hw : |w| ≤ 2) (hz : |z| ≤ 2) :
    F.Good g ((P.tm + P.th * z) / P.q0) ((P.am + P.ah * w) / P.q1) (ev P.Qt z w / 2 ^ P.k) := by
  simpa using of_cmpAt h hw hz

end RatP

end

end Mathri.Special.GammaIncInv
