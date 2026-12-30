/-
The error of the form near `x = n` in the terms of the promise: against `|Q| + 8|Q'|`, from the lower edge `t = -81/16` to the edge with the
oscillating region, for every order `n ≥ 16` (`rel_j`, `rel_y`), and that of its
derivative.
-/
module

public import Mathri.Special.BesselN.F64.Trans
import Mathri.Special.BesselN.F64.Exp
import Mathri.Special.BesselN.F64.Cert.RelJ
import Mathri.Special.BesselN.F64.Cert.RelJd
import Mathri.Special.BesselN.F64.Cert.RelY

@[expose] public section

namespace Mathri.Special.BesselN.F64.Rel

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
  Mathri.Special.BesselN.F64.TransChain Mathri.Special.BesselN.F64.TransRel Mathri.Special.BesselN.F64.Cert

private theorem of_mem {E V : ℝ → ℝ} {a : List ℤ} {ρ : ℚ} {T : List Pc} (H : ∀ p ∈ T, ∃ m L, rel a ρ p m L = true) (K : T.all Pc.ok = true)
    (ρ0 : 0 ≤ ρ) {t : ℝ} (h : ∃ q ∈ T, (q.l : ℝ) ≤ t ∧ t ≤ q.h ∧ TSt E V q.μ (q.s / 2 ^ 124) t) :
    |E t| ≤ ρ / 2 ^ 53 * (|aQ 100 a t| + 8 * |aQ₁ 100 a t|) ∧ |V t| ≤ 4 * (ρ / 2 ^ 53 * (|aQ 100 a t| + 8 * |aQ₁ 100 a t|)) := by
  obtain ⟨q, m, t0, t1, S⟩ := h
  obtain ⟨_, _, r⟩ := H q m
  exact rel_ok r (List.all_eq_true.1 K q m) ρ0 t0 t1 S

theorem rel_j {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((-81 / 16 : ℚ) : ℝ) ≤ t) (t1 : t ≤ Trans.top n) :
    |tE (jR 0) (jR 1) aJ n t| ≤ ((9 / 100 : ℚ) : ℝ) / 2 ^ 53 * (|aQ 100 aJ t| + 8 * |aQ₁ 100 aJ t|) ∧
      |tV (jR 0) (jR 1) aJ n t| ≤ 4 * (((9 / 100 : ℚ) : ℝ) / 2 ^ 53 * (|aQ 100 aJ t| + 8 * |aQ₁ 100 aJ t|)) := by
  rcases le_total t ((0 : ℚ) : ℝ) with h | h
  · exact of_mem RelJd.ok ChainJd.ok (by norm_num) (Exp.trans_jd hn t0 h)
  · exact of_mem RelJ.ok ChainJ.ok (by norm_num) (Trans.trans_j hn h t1)

theorem rel_y {n : ℕ} (hn : 16 ≤ n) {t : ℝ} (t0 : ((-81 / 16 : ℚ) : ℝ) ≤ t) (t1 : t ≤ Trans.top n) :
    |tE (yR 0) (yR 1) aY n t| ≤ ((11 / 200 : ℚ) : ℝ) / 2 ^ 53 * (|aQ 100 aY t| + 8 * |aQ₁ 100 aY t|) ∧
      |tV (yR 0) (yR 1) aY n t| ≤ 4 * (((11 / 200 : ℚ) : ℝ) / 2 ^ 53 * (|aQ 100 aY t| + 8 * |aQ₁ 100 aY t|)) :=
  of_mem RelY.ok ChainY.ok (by norm_num) (Trans.trans_y hn t0 t1)

end Mathri.Special.BesselN.F64.Rel
