/-
The rows of `x·f(x)` and `x·g(x)` in `w = 1/x` (`fgOK`, `fgRows_of`): the kernel's pair within `2^-64` for `2^-59 ≤ w ≤ 1/8`.
-/
module

public import Mathri.Special.Si.F64.FG
public import Mathri.Special.F64.LogCell
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Si.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Poly Mathri.Special.F64.LogRow FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `geomOK` for smaller numbers. -/
private theorem geom_tiny {wc w0 w1 : ℕ} {C : RowCert} (h : geomOK wc w0 w1 C = true) {x : Binary64} (fx : Fin64 x)
    (hx : 1 / 2 ^ 59 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (x - SL.word wc) ∧ (C.a : ℝ) / 2 ^ C.t + val (x - SL.word wc) = val x ∧
      ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val (x - SL.word wc) ∧ val (x - SL.word wc) ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s ∧
      ∃ k : ℤ, val (x - SL.word wc) * 2 ^ 112 = k := by
  simp only [geomOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hc⟩, ht⟩, hS⟩, h60⟩, u1⟩, u2⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq hf)
  replace fc : Fin64 (SL.word wc) := fc
  replace vc : val (SL.word wc) = dq wc := vc
  have hcR : (dq wc : ℝ) = (C.a : ℝ) / 2 ^ C.t := by rw [hc]; push_cast; rfl
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  have h60' := (Rat.cast_le (K := ℝ)).2 h60
  push_cast at u1' u2' h60'
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) hx
  have key : Fin64 (x - SL.word wc) ∧ val (x - SL.word wc) = val x - val (SL.word wc) := by
    rcases hS with h | ⟨s1, s2⟩
    · have hv : val (SL.word wc) = 0 := by rw [vc, h, Rat.cast_zero]
      refine sub_ex fx fc (by rw [hv, sub_zero]; exact onGrid_val fx) ?_
      rw [hv, sub_zero, abs_of_pos hx0]; linarith only [h1, h60']
    · have s1' := (Rat.cast_le (K := ℝ)).2 s1
      have s2' := (Rat.cast_le (K := ℝ)).2 s2
      push_cast at s1' s2'
      exact sub_sterb fx fc (by rw [vc]; linarith only [h1, s1']) (by rw [vc]; linarith only [h0, s2'])
        (by linarith only [h1, h60'])
  obtain ⟨fz, vz⟩ := key
  rw [vc] at vz
  refine ⟨fz, by rw [vz, hcR]; ring, by rw [vz]; linarith only [u1', h0], by rw [vz]; linarith only [u2', h1], ?_⟩
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) (-59) (by
    rw [abs_of_pos hx0]; refine le_trans (le_of_eq ?_) hx; norm_num)
  refine ⟨m * 2 - C.a * 2 ^ (112 - C.t), ?_⟩
  have e : (2 : ℝ) ^ 112 = 2 ^ (112 - C.t) * 2 ^ C.t := by rw [← pow_add, Nat.sub_add_cancel ht]
  rw [vz, hcR, sub_mul, hm]
  push_cast
  congr 1
  · norm_num; ring
  · rw [e]; field_simp

/-- The check of a row. -/
def fgOK (D : Ser) (ws : List ℕ) (wc w0 w1 : ℕ) (C : RowCert) : Bool :=
  rowOK D ws C && geomOK wc w0 w1 C && decide (C.E ≤ 2 ^ 36) && decide (C.Lm ≤ 2 ^ 242)

/-- What the rows give, from the row `j` on, with the centers `k/128`. -/
def FGRows (T : List (BitVec 64)) (j : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ (b : Bool) (k : ℕ), k < 17 → ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 59 ≤ val x → |val x - k / 2 ^ 7| ≤ 1 / 2 ^ 8 →
    Fin64 (dirP b T (rowS (j + k)) x).1 ∧ Fin64 (dirP b T (rowS (j + k)) x).2 ∧
      |val (dirP b T (rowS (j + k)) x).1 + val (dirP b T (rowS (j + k)) x).2 - h (val x)| ≤ 1 / 2 ^ 64 ∧
      |val (dirP b T (rowS (j + k)) x).2| ≤ 1 / 2 ^ 14

theorem fgRows_of {T : List (BitVec 64)} {j : ℕ} {h : ℝ → ℝ} {D : Ser} (hF : LogFn h D)
    (H : ∀ k < 17, ∃ w0 w1 C, fgOK D (rowW T (rowS (j + k)) (rowS (j + k))) (rwAt T (rowS (j + k)) 12) w0 w1 C = true ∧
      dq w0 ≤ max 0 ((k : ℚ) / 2 ^ 7 - 1 / 2 ^ 8) ∧ k / 2 ^ 7 + 1 / 2 ^ 8 ≤ dq w1) : FGRows T j h := by
  intro b k hk x fx hx hd
  obtain ⟨w0, w1, C, hC, q0, q1⟩ := H k hk
  simp only [fgOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨hr, hg⟩, hE⟩, hL⟩ := hC
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) hx
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have q0' := (Rat.cast_le (K := ℝ)).2 q0
  have q1' := (Rat.cast_le (K := ℝ)).2 q1
  push_cast at q0' q1'
  obtain ⟨fz, vz, z1, z2, hz⟩ := geom_tiny hg fx hx
    (q0'.trans (max_le x0.le (by linarith only [d1]))) (le_trans (by linarith only [d2]) q1')
  obtain ⟨k1, k2, k3, k4, -⟩ := rowOK_spec hF b hr fz hz (by rw [vz]; exact x0) z1 z2
  rw [vz] at k3
  have hE' : (C.E : ℝ) ≤ 2 ^ 36 := by exact_mod_cast hE
  have hL' : (C.Lm : ℝ) ≤ 2 ^ 242 := by exact_mod_cast hL
  refine ⟨k1, k2, k3.trans ?_, k4.trans ?_⟩
  · exact (div_le_div_of_nonneg_right hE' (by positivity)).trans (by norm_num)
  · exact (div_le_div_of_nonneg_right hL' (by positivity)).trans (by norm_num)

end Mathri.Special.Si.F64
