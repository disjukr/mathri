/-
The polynomial of a row of the kernel `Mathri.Erf.rowKerF` against a Taylor polynomial (`rowTayOK`,
`rowTayOK_spec`): `h·(c1 + h·k0 + …)` is within `|h|·E/2^160` of `h·Σ S_j/2^100·h^j` for `h` between
`(b - a)/2^s` and `(b + a)/2^s`. The words' values are multiples of `2^-160`, so the difference of the two is an
integer polynomial, bounded by `Mathri.Poly.supIv`.
-/
module

public import Mathri.Erf.F64.Row.Cell
public import Mathri.Special.Real.PolyIv

@[expose] public section

namespace Mathri.Special.F64

open Mathri.Real Mathri.F64 Mathri.Atan Mathri.Poly Mathri.Erf

/-- `2^160` times a value. -/
def z160 (q : ℚ) : ℚ := q * 2 ^ 160

/-- The coefficients in multiples of `2^-160`. -/
def rowInt (ws : List ℕ) : List ℤ := (rowPoly ws).tail.map fun q => (z160 q).num

/-- The check. -/
def rowTayOK (ws : List ℕ) (S : List ℤ) (s : ℕ) (b a : ℤ) (E : ℕ) : Bool :=
  rowFin ws && (rowPoly ws).tail.all (fun q => Nat.beq (z160 q).den 1) &&
    force (add (rowInt ws) (smul (-2 ^ 60) S)) fun D => supIv s b a D E

private theorem pv_int (x : ℝ) : ∀ l : List ℚ, l.all (fun q => Nat.beq (z160 q).den 1) = true →
    ev (l.map fun q => (z160 q).num) x = 2 ^ 160 * pv l x
  | [], _ => by simp [ev]
  | q :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have hd : (z160 q).den = 1 := Nat.eq_of_beq_eq_true h.1
    have e : (((z160 q).num : ℤ) : ℝ) = q * 2 ^ 160 := by
      have : ((z160 q).num : ℚ) = z160 q := by
        conv_rhs => rw [← Rat.num_div_den (z160 q), hd]
        simp
      have := congrArg (Rat.cast (K := ℝ)) this
      rw [Rat.cast_intCast] at this
      rw [this]; unfold z160; push_cast; ring
    rw [List.map_cons, ev, e, pv_int x l h.2, pv_cons]; ring

theorem rowTayOK_spec {ws : List ℕ} {S : List ℤ} {s : ℕ} {b a : ℤ} {E : ℕ}
    (h : rowTayOK ws S s b a E = true) {t : ℝ} (h1 : (b - a : ℝ) / 2 ^ s ≤ t) (h2 : t ≤ (b + a : ℝ) / 2 ^ s) :
    |pv (rowPoly ws) t - t * (ev S t / 2 ^ 100)| ≤ |t| * (E / 2 ^ 160) := by
  simp only [rowTayOK, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨-, hd⟩, hs⟩ := h
  have k := supIv_spec hs h1 h2
  rw [ev_add, ev_smul, rowInt, pv_int t _ hd] at k
  have e : pv (rowPoly ws) t - t * (ev S t / 2 ^ 100) =
      t * ((2 ^ 160 * pv (rowPoly ws).tail t + ((-2 ^ 60 : ℤ) : ℝ) * ev S t) / 2 ^ 160) := by
    have : pv (rowPoly ws) t = t * pv (rowPoly ws).tail t := by
      unfold rowPoly; rw [List.tail_cons, pv_cons, Rat.cast_zero, zero_add]
    rw [this]; push_cast; ring
  rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k (by positivity)) (abs_nonneg t)

end Mathri.Special.F64
