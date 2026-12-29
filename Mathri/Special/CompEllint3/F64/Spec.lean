/-
**`mathri_comp_ellint_3_p0` keeps its promise** (`pi3F_spec`).
-/
module

public import Mathri.Special.CompEllint3.F64.Fn
import Mathri.Special.CompEllint3.F64.PairOk
import Mathri.Special.CompEllint3.F64.Final
import Mathri.Special.CompEllint3.F64.Tests
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.Special.F64.DqDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm)

set_option exponentiation.threshold 2000

/-- **`mathri_comp_ellint_3_p0` is within an ulp.** -/
theorem pi3F_spec (b : Bool) : Spec64 (pi3F b) 0 := by
  have nanU : ofW wNaN = d64 wNaN64 := rfl
  have ends : ∀ k n : Binary64, ¬((Fin64 k ∧ |val k| < 1) ∧ Fin64 n) ∨ (Fin64 n ∧ val n = 1) → pi3F b k n = endF k n := fun k n h => by
    unfold pi3F
    by_cases c : (wBelow - aw k ||| (wMaxF - aw n)) &&& wSgn = 0#64
    · have c' := (pi3_cond k n).1 c
      have h' := h.resolve_left (not_not.2 c')
      rw [ite_eq_left c, ite_eq_left ((bw_one h'.1).2 h'.2)]
    · rw [ite_eq_right c]
  have one := dq_one_ok
  have kU : ∀ {k : Binary64}, Fin64 k → |val k| ≤ 1 → ¬ wUnit.toNat < (aw k).toNat := fun fk h g => absurd ((aw_one fk).1.1 g) (not_lt.2 h)
  have nI : ∀ {n : Binary64}, Fin64 n → ¬ wInf.toNat < (aw n).toNat ∧ aw n ≠ wInf := fun {n} fn => by
    have a := (aw_fin n).2 fn
    have e : wInf.toNat = wMaxF.toNat + 1 := by decide
    exact ⟨by omega, fun h => by rw [h] at a; omega⟩
  -- the finite ends
  have fe : ∀ k n : Binary64, Fin64 k → |val k| ≤ 1 → Fin64 n → endF k n = if n < d64 0x3ff0000000000000 then ofW wInf
      else if bw n = wUnit then ofW wInf else ofW 0xfff0000000000000#64 := fun k n fk k1 fn => by
    unfold endF
    rw [ite_eq_right (kU fk k1), ite_eq_right (nI fn).1, ite_eq_right (nI fn).2]
  have lt1 : ∀ {n : Binary64}, Fin64 n → (n < d64 0x3ff0000000000000 ↔ val n < 1) := fun fn => by rw [lt_iff fn one.1, one.2]
  have aI : aw inf64 = wInf ∧ aw ninf64 = wInf := by constructor <;> decide +kernel
  have nf : ¬Fin64 inf64 ∧ ¬Fin64 ninf64 := by
    constructor <;> rw [← aw_fin] <;> [rw [aI.1]; rw [aI.2]] <;> decide
  refine ⟨fun k n fk fn k1 n1 => ?_, fun k n fk k1 fn n1 => ?_, fun k n fk k1 fn n1 => ?_, fun k n fk k1 fn n1 => ?_, fun k fk k1 => ?_, fun k fk k1 => ?_,
    fun k n fk k1 fn => ?_, fun k n h => ?_⟩
  · -- the integral
    obtain ⟨fa, va, -⟩ := abs_ok fk
    have w := (pi3_cond k n).2 ⟨⟨fk, k1⟩, fn⟩
    have o : ¬ bw n = wUnit := fun h => n1 ((bw_one fn).1 h)
    unfold pi3F
    rw [ite_eq_left w, ite_eq_right o]
    by_cases t : (if d64 0x3ff0000000000000 < n then aw k else wTiny).toNat < wTiny.toNat
    · rw [ite_eq_left t]
      obtain ⟨t1, t2⟩ : (aw k).toNat < wTiny.toNat ∧ d64 0x3ff0000000000000 < n := by
        by_cases q : d64 0x3ff0000000000000 < n
        · rw [ite_eq_left q] at t; exact ⟨t, q⟩
        · rw [ite_eq_right q] at t; exact absurd t (lt_irrefl _)
      rw [lt_iff one.1 fn, one.2] at t2
      have z := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
      have T := pi_tiny rfl ((tiny_word fk).1 t1) t2
      refine .inl ⟨z.1, ?_⟩
      have z2 : val (ofW wSgn) = 0 := z.2.trans (by norm_num)
      rw [z2, zero_sub, abs_neg, zpow_zero, one_mul]
      refine T.trans (le_trans (le_of_eq ?_) (ulp64_ge_min _))
      rw [zpow_neg, one_div]; rfl
    · rw [ite_eq_right t]
      have hp : 1 < val n → 1 / 2 ^ 537 ≤ val (ofW (aw k)) := fun g => by
        rw [va]
        by_contra c
        refine t ?_
        rw [ite_eq_left ((lt_iff one.1 fn).2 (by rw [one.2]; exact g))]
        exact (tiny_word fk).2 (not_le.1 c)
      have R := final_ok (compS_ok2 b) fa (by rw [va]; exact abs_nonneg _) (by rwa [va]) fn n1 hp
      rw [va, sq_abs] at R
      refine .inl ⟨R.1, ?_⟩
      rw [zpow_zero, one_mul]; exact R.2
  · rw [ends k n (.inr ⟨fn, n1⟩), fe k n fk k1 fn, ite_eq_right (by rw [lt1 fn, n1]; exact lt_irrefl _), ite_eq_left ((bw_one fn).2 n1)]; rfl
  · rw [ends k n (.inl fun h => h.1.2.ne k1), fe k n fk k1.le fn, ite_eq_left ((lt1 fn).2 n1)]; rfl
  · rw [ends k n (.inl fun h => h.1.2.ne k1), fe k n fk k1.le fn, ite_eq_right (by rw [lt1 fn]; exact n1.asymm), ite_eq_right (fun h => n1.ne' ((bw_one fn).1 h))]; rfl
  · rw [ends k _ (.inl fun h => nf.2 h.2)]
    unfold endF
    rw [ite_eq_right (kU fk k1.le), aI.2, ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (fun h => k1.ne ((aw_one fk).2.1 h))]
    decide +kernel
  · rw [ends k _ (.inl fun h => nf.1 h.2)]
    unfold endF
    rw [ite_eq_right (kU fk k1.le), aI.1, ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (fun h => k1.ne ((aw_one fk).2.1 h))]
    decide +kernel
  · rw [ends k n (.inl fun h => fn h.2)]
    unfold endF
    rw [ite_eq_right (kU fk k1.le)]
    by_cases q : wInf.toNat < (aw n).toNat
    · rw [ite_eq_left q, nanU]; exact sp64_isNaN_nan
    · have a : ¬ (aw n).toNat ≤ wMaxF.toNat := fun h => fn ((aw_fin n).1 h)
      have e : wInf.toNat = wMaxF.toNat + 1 := by decide
      rw [ite_eq_right q, ite_eq_left (BitVec.eq_of_toNat_eq (by omega)), ite_eq_left ((aw_one fk).2.2 k1), nanU]; exact sp64_isNaN_nan
  · rw [ends k n (.inl fun g => h.elim (fun h => h ⟨g.1.1, g.1.2.le⟩) fun h => sp64_nan_not_fin h g.2)]
    unfold endF
    by_cases q : wUnit.toNat < (aw k).toNat
    · rw [ite_eq_left q, nanU]; exact sp64_isNaN_nan
    · have fk : Fin64 k := (aw_fin k).1 ((not_lt.1 q).trans (by decide))
      have k1 : |val k| ≤ 1 := not_lt.1 fun g => q ((aw_one fk).1.2 g)
      have hn := sp64_nan_word (h.resolve_left (not_not.2 ⟨fk, k1⟩))
      rw [ite_eq_right q, ite_eq_left (by rw [aw_toNat, show wInf.toNat = 0x7ff0000000000000 by decide]; omega), nanU]; exact sp64_isNaN_nan

end Mathri.Special.CompEllint3.F64
