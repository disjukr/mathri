/-
`supP` in parts: a theorem for each interval. In one theorem the kernel's time grows like the square of their number
(66 intervals of a polynomial of degree 100 took a quarter of an hour, one of them a second), and separate theorems are
checked in parallel. A certificate has `r_i : supC s i p E = true` for `i < n`, joined by
`supP.snoc (… (supP.snoc supP.nil r_0) …) r_{n-1}`.
-/
module

public import Mathri.Special.Real.CompFast

@[expose] public section

namespace Mathri.Poly

/-- `supP` on the `i`-th interval alone, the polynomial evaluated first. -/
def supC (s i : ℕ) (p : List ℤ) (E : ℕ) : Bool := force p fun r => supL s (2 * i + 1 : ℕ) 1 r E

theorem supP.nil {s : ℕ} {p : List ℤ} {E : ℕ} : supP s 0 p E = true := rfl

theorem supP.snoc {s n : ℕ} {p : List ℤ} {E : ℕ} (h : supP s n p E = true) (h' : supC s n p E = true) :
    supP s (n + 1) p E = true := by
  unfold supC at h'; rw [force_eq] at h'
  unfold supP at h ⊢
  rw [List.range_succ, List.all_append, h, List.all_cons, h', List.all_nil]; rfl

end Mathri.Poly
