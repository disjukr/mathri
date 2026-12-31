/-
Polynomial expressions in the variables of `Cheb.lean` with bounds of their values on `|w|, |z| ≤ 2`, checked by the kernel: an expression
is evaluated once, at a power of two (`Pack.lean`), and its coefficients are the digits of the value. `Ex.hi` bounds the magnitude, `Ex.lo` is a
lower bound.
-/
module

public import Mathri.Special.GammaIncInv.LowCell
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc.Cheb

inductive Ex where
  | poly : Poly → Ex
  | cst : Int → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex

namespace Ex

/-- The length of the longest row. -/
def rows : Poly → ℕ
  | [] => 0
  | r :: p => max r.length (rows p)

/-- The number of rows, their length, and the sum of the magnitudes of the coefficients, at most. -/
def dn : Ex → ℕ
  | poly q => q.length
  | cst _ => 1
  | add a b => max a.dn b.dn
  | mul a b => a.dn + b.dn

def dm : Ex → ℕ
  | poly q => rows q
  | cst _ => 1
  | add a b => max a.dm b.dm
  | mul a b => a.dm + b.dm

def nb : Ex → ℕ
  | poly q => pn q
  | cst k => k.natAbs
  | add a b => a.nb + b.nb
  | mul a b => a.nb * b.nb

/-- The value at `z = X`, `w = Y`. -/
def at' (X Y : Int) : Ex → Int
  | poly q => pack X Y q
  | cst k => k
  | add a b => a.at' X Y + b.at' X Y
  | mul a b => a.at' X Y * b.at' X Y

noncomputable def ev : Ex → ℝ → ℝ → ℝ
  | poly q, w, z => GammaInc.Cheb.ev q w z
  | cst k, _, _ => k
  | add a b, w, z => a.ev w z + b.ev w z
  | mul a b, w, z => a.ev w z * b.ev w z

/-- The polynomial, for the proof. -/
def pol : Ex → Poly
  | poly q => q
  | cst k => [[k]]
  | add a b => padd a.pol b.pol
  | mul a b => pprod a.pol b.pol

theorem ev_pol (w z : ℝ) : ∀ e : Ex, GammaInc.Cheb.ev e.pol w z = e.ev w z
  | poly _ => rfl
  | cst k => by simp [pol, ev, GammaInc.Cheb.ev, rv]
  | add a b => by simp only [pol, ev, ev_padd, ev_pol w z a, ev_pol w z b]
  | mul a b => by simp only [pol, ev, ev_pprod, ev_pol w z a, ev_pol w z b]

theorem at'_cast (X Y : Int) : ∀ e : Ex, ((e.at' X Y : Int) : ℝ) = e.ev Y X
  | poly q => pack_cast X Y q
  | cst k => rfl
  | add a b => by simp only [at', ev]; push_cast; rw [at'_cast X Y a, at'_cast X Y b]
  | mul a b => by simp only [at', ev]; push_cast; rw [at'_cast X Y a, at'_cast X Y b]

theorem at'_pol (X Y : Int) (e : Ex) : pack X Y e.pol = e.at' X Y := by
  have h : ((pack X Y e.pol : Int) : ℝ) = (e.at' X Y : Int) := by rw [pack_cast, at'_cast, ev_pol]
  exact_mod_cast h

theorem le_rows : ∀ {q : Poly} {r : Row}, r ∈ q → r.length ≤ rows q
  | s :: q, r, h => by
    simp only [rows]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (le_rows h).trans (Nat.le_max_right _ _)

theorem PB_pol : ∀ e : Ex, PB e.dn e.dm e.nb e.pol
  | poly q => ⟨le_rfl, fun _ h => le_rows h, le_rfl⟩
  | cst k => ⟨by simp [pol, dn], by simp [pol, dm], by simp [pol, nb, pn, rn]⟩
  | add a b => (PB_pol a).add (PB_pol b)
  | mul a b => (PB_pol a).prod (PB_pol b)

/-- The polynomial by the digits of a value in base `2^(b+1)`. -/
def dig (e : Ex) : Poly :=
  let b := Nat.log2 e.nb + 1
  let m := e.dm + 1
  unpack (2 ^ b) (2 ^ ((b + 1) * m - 1)) e.dn m (e.at' (2 ^ (b + 1)) (2 ^ ((b + 1) * m)))

theorem ev_dig (e : Ex) (w z : ℝ) : GammaInc.Cheb.ev e.dig w z = e.ev w z := by
  set b := Nat.log2 e.nb + 1 with hb
  set m := e.dm + 1 with hm
  have e1 : (2 : Int) * 2 ^ b = 2 ^ (b + 1) := by ring
  have e2 : (2 : Int) * 2 ^ ((b + 1) * m - 1) = 2 ^ ((b + 1) * m) := by
    rw [← pow_succ']; congr 1
  have hB : e.nb < 2 ^ b := Nat.lt_log2_self
  have k := ev_unpack (h := 2 ^ b) (H := 2 ^ ((b + 1) * m - 1)) (m := m) (by positivity) (by rw [e1, e2, ← pow_mul]) w z
    e.dn e.pol (((PB_pol e).mono le_rfl (Nat.le_succ _) le_rfl).small (by exact_mod_cast hB))
  rw [e1, e2, at'_pol, ev_pol] at k
  exact k

def hi (e : Ex) : ℕ := pmag (pE e.dig)
def lo (e : Ex) : Int := plow (pE e.dig)

section
variable {w z : ℝ}

theorem abs_le (hw : |w| ≤ 2) (hz : |z| ≤ 2) (e : Ex) : |e.ev w z| ≤ e.hi := by
  rw [← ev_dig]; exact abs_ev_le hw hz _

theorem lo_le (hw : |w| ≤ 2) (hz : |z| ≤ 2) (e : Ex) : (e.lo : ℝ) ≤ e.ev w z := by
  rw [← ev_dig]; exact plow_le hw hz _

end

/-- The derivative in `z`. -/
def dz (e : Ex) : Ex := poly (pmap rder e.dig)

theorem hasDerivAt_z (e : Ex) (w z : ℝ) : HasDerivAt (e.ev w) (e.dz.ev w z) z := by
  have h := hasDerivAt_ev w e.dig z
  have k : GammaInc.Cheb.ev e.dig w = e.ev w := funext fun z => ev_dig e w z
  rwa [k] at h

/-- The restriction to an integer `z`, as a polynomial in `z` (which stands for `w`). -/
def at_z (k : Int) (e : Ex) : Ex := poly [pat k e.dig]

theorem ev_at_z (k : Int) (e : Ex) (v w : ℝ) : (e.at_z k).ev v w = e.ev w k := by
  simp only [at_z, ev, GammaInc.Cheb.ev, rv_pat, ev_dig, mul_zero, add_zero]

end Ex

end Mathri.Special.GammaIncInv
