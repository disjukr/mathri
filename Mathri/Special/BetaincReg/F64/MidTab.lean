/-
**The program's table of `F(n, b, t)`** as a pair (`mdPr`), against the tables of `Mathri.Special.BetaincReg.F64.MidOK`: `mdPr_near`. The
arguments are doubles and pairs within a few units of real `N`, `T`.
-/
module

public import Mathri.Special.BetaincReg.F64.MidCell
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.Special.BetaincReg.F64.Cert.MidPB0
import Mathri.Special.BetaincReg.F64.Cert.MidPB1
import Mathri.Special.BetaincReg.F64.Cert.MidPC0
import Mathri.Special.BetaincReg.F64.Cert.MidPC1
import Mathri.Special.BetaincReg.F64.Cert.MidPD0
import Mathri.Special.BetaincReg.F64.Cert.MidPD1
import Mathri.Special.BetaincReg.F64.Cert.MidPE0
import Mathri.Special.BetaincReg.F64.Cert.MidPE1
import Mathri.Special.BetaincReg.F64.Cert.MidPF0
import Mathri.Special.BetaincReg.F64.Cert.MidPF1
import Mathri.Special.BetaincReg.F64.Cert.MidL0
import Mathri.Special.BetaincReg.F64.Cert.MidL1
import Mathri.Special.BetaincReg.F64.Cert.MidL2
import Mathri.Special.BetaincReg.F64.Cert.MidL3
import Mathri.Special.BetaincReg.F64.Cert.MidL4
import Mathri.Special.BetaincReg.F64.Cert.MidL5
import Mathri.Special.BetaincReg.F64.Cert.MidL6
import Mathri.Special.BetaincReg.F64.Cert.MidL7
import Mathri.Special.BetaincReg.F64.Cert.MidR0T
import Mathri.Special.BetaincReg.F64.Cert.MidR0F
import Mathri.Special.BetaincReg.F64.Cert.MidR1T
import Mathri.Special.BetaincReg.F64.Cert.MidR1F
import Mathri.Special.BetaincReg.F64.Cert.MidR2T
import Mathri.Special.BetaincReg.F64.Cert.MidR2F
import Mathri.Special.BetaincReg.F64.Cert.MidR3T
import Mathri.Special.BetaincReg.F64.Cert.MidR3F
import Mathri.Special.BetaincReg.F64.Cert.MidR4T
import Mathri.Special.BetaincReg.F64.Cert.MidR4F
import Mathri.Special.BetaincReg.F64.Cert.MidR5T
import Mathri.Special.BetaincReg.F64.Cert.MidR5F
import Mathri.Special.BetaincReg.F64.Cert.MidR6T
import Mathri.Special.BetaincReg.F64.Cert.MidR6F
import Mathri.Special.BetaincReg.F64.Cert.MidR7T
import Mathri.Special.BetaincReg.F64.Cert.MidR7F
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {B n : Binary64} {t : Pair} {N T : ℝ}

/-- The bound of `mid_cell`, for every `T`. -/
private theorem prog (b : Bool) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (fn : Fin64 n) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225)
    (hn : |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60) (ht : Da (1 / 2 ^ 88) t T) (T0 : 1 / 8 ≤ T) (T1 : T ≤ 6668 / 10000) :
    Da ((if T ≤ 8 / 15 then 26 / 10 else 435 / 100) / 2 ^ 53 * mdP T (val B) N) (mdPr b B n t) (mdP T (val B) N) ∧
      458 / 1000 ≤ mdP T (val B) N ∧ mdP T (val B) N ≤ 8 := by
  have inY : (⟨1, 0, 1, 1⟩ : Iv).In (val B) := Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [B1]) (by push_cast; linarith only [B0])
  have T1' : T ≤ 667 / 1000 := by linarith only [T1]
  have go : ∀ {l h s e sl lo : ℕ}, lBox sl lo 493 ⟨800, 29, 17, ⟨l, h, 1000, 1000⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩ = true →
      mdE true (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true → mdE false (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true → s ≤ 1100 ∧ sl ≤ 100 ∧ 460 ≤ lo →
      (l : ℝ) / 1000 + 1 / 10000 ≤ T → T ≤ h / 1000 - 1 / 10000 → |4 * T - 101 / 64| ≤ s / 1000 - 1 / 10000 →
      (e : ℝ) / 128 + sl / 100 * (sg T / 4) ≤ (if T ≤ 8 / 15 then 26 / 10 else 435 / 100) * (lo / 1000 - 1 / 500) →
      Da ((if T ≤ 8 / 15 then 26 / 10 else 435 / 100) / 2 ^ 53 * mdP T (val B) N) (mdPr b B n t) (mdP T (val B) N) ∧
        458 / 1000 ≤ mdP T (val B) N ∧ mdP T (val B) N ≤ 8 :=
    fun {l h s e sl lo} hL h1 h2 hs a1 a2 a3 a4 => by
      have hR : mdE b (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true := by cases b <;> assumption
      obtain ⟨r1, r2, r3⟩ := mid_cell hL inY hR hs.1 hs.2.1 fB B0 B1 fn N0 N1 hn ht T0 T1' a1 a2 a3 a4 (by split_ifs <;> norm_num)
      have lo' : (460 : ℝ) ≤ lo := by exact_mod_cast hs.2.2
      exact ⟨r1, by linarith only [r2, lo'], r3⟩
  have ab : ∀ {c : ℝ}, 101 / 64 - 4 * T ≤ c → 4 * T - 101 / 64 ≤ c → |4 * T - 101 / 64| ≤ c := fun h1 h2 => abs_le.2 ⟨by linarith only [h1], h2⟩
  rcases le_total T (3 / 20) with c | c
  · refine go kL0 kR0T kR0F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [T0, c]
    rw [sg, ite_eq_left (by linarith only [c]), ite_eq_left (by linarith only [c])]; norm_num
  rcases le_total T (1 / 5) with d | d
  · refine go kL1 kR1T kR1F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [c, d]
    rw [sg, ite_eq_left (by linarith only [d] : T ≤ 8 / 15)]; split_ifs <;> norm_num
  have s2 : sg T = 11 / 10 := by rw [sg, ite_eq_right (not_lt.2 d)]
  rcases le_total T (8 / 25) with c | c
  · refine go kL2 kR2T kR2F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [c, d]
    rw [s2, ite_eq_left (by linarith only [c])]; norm_num
  rcases le_total T (43 / 100) with d | d
  · refine go kL3 kR3T kR3F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [c, d]
    rw [s2, ite_eq_left (by linarith only [d])]; norm_num
  rcases le_or_gt T (8 / 15) with c | c
  · refine go kL4 kR4T kR4F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [c, d]
    rw [s2, ite_eq_left c]; norm_num
  have nc := not_le.2 c
  rcases le_total T (3 / 5) with d | d
  · refine go kL5 kR5T kR5F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [c, d]
    rw [s2, ite_eq_right nc]; norm_num
  rcases le_total T (16 / 25) with e | e
  · refine go kL6 kR6T kR6F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [e, d]
    rw [s2, ite_eq_right nc]; norm_num
  · refine go kL7 kR7T kR7F (by norm_num) ?_ ?_ (ab ?_ ?_) ?_ <;> push_cast <;> try linarith only [e, T1]
    rw [s2, ite_eq_right nc]; norm_num

/-- **The program's table**: within `4.76 u`, and `3.61 u` for `T ≤ 8/15`, of one of the tables of `mid_near` that hold at `T`. -/
theorem mdPr_near (b : Bool) (fB : Fin64 B) (B0 : 0 < val B) (B1 : val B ≤ 1) (fn : Fin64 n) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225)
    (hn : |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60) (ht : Da (1 / 2 ^ 88) t T) (T0 : 1 / 8 ≤ T) (T1 : T ≤ 6668 / 10000) :
    ∃ P t0 t1, MNear P t0 t1 ∧ t0 ≤ T ∧ T ≤ t1 ∧ 45 / 100 ≤ mR P N (val B) T ∧ mR P N (val B) T ≤ 9 ∧
      Da ((if T ≤ 8 / 15 then 361 / 100 else 476 / 100) / 2 ^ 53 * mR P N (val B) T) (mdPr b B n t) (mR P N (val B) T) := by
  obtain ⟨p1, p2, p3⟩ := prog b fB B0 B1 fn N0 N1 hn ht T0 T1
  have fin : ∀ {P : List (List (List ℤ))} {K : ℕ} {δ : ℝ}, 0 ≤ δ → 1 ≤ δ / 2 ^ 53 * K → δ ≤ (if T ≤ 8 / 15 then 1 else 4 / 10) →
      |mR P N (val B) T - mdP T (val B) N| * K ≤ mR P N (val B) T → 45 / 100 ≤ mR P N (val B) T ∧ mR P N (val B) T ≤ 9 ∧
        Da ((if T ≤ 8 / 15 then 361 / 100 else 476 / 100) / 2 ^ 53 * mR P N (val B) T) (mdPr b B n t) (mR P N (val B) T) := fun δ0 hK hδ h => by
    have := mid_fin p1 p2 p3 (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) δ0 hK hδ (by split_ifs <;> norm_num) h
    refine ⟨this.1, this.2.1, this.2.2.mono (mul_le_mul_of_nonneg_right ?_ (by linarith only [this.1]))⟩
    split_ifs <;> norm_num
  obtain ⟨-, mB', mC', mD', mE'⟩ := mid_near
  have hK : (1 : ℝ) ≤ 1 / 2 ^ 53 * ((9007199254740992 : ℕ) : ℝ) := by norm_num
  have hE : (1 : ℝ) ≤ 4 / 10 / 2 ^ 53 * ((22517998136852480 : ℕ) : ℝ) := by norm_num
  have dE : (4 / 10 : ℝ) ≤ (if T ≤ 8 / 15 then 1 else 4 / 10) := by split_ifs <;> norm_num
  rcases lt_or_ge T (1 / 5) with c | c
  · exact ⟨_, _, _, mB', T0, c.le, fin zero_le_one hK (le_of_eq (ite_eq_left (by linarith only [c])).symm) (mid_appr B0 B1 N0 N1 kPB0 kPB1 (by norm_num) (by norm_num)
        (by norm_num) (by push_cast; linarith only [T0]) (by push_cast; linarith only [c]))⟩
  rcases lt_or_ge T (5 / 14) with d | d
  · exact ⟨_, _, _, mC', c, d.le, fin zero_le_one hK (le_of_eq (ite_eq_left (by linarith only [d])).symm) (mid_appr B0 B1 N0 N1 kPC0 kPC1 (by norm_num) (by norm_num)
        (by norm_num) (by push_cast; linarith only [c]) (by push_cast; linarith only [d]))⟩
  rcases lt_or_ge T (1 / 2) with c | c
  · exact ⟨_, _, _, mD', d, c.le, fin zero_le_one hK (le_of_eq (ite_eq_left (by linarith only [c])).symm) (mid_appr B0 B1 N0 N1 kPD0 kPD1 (by norm_num) (by norm_num)
        (by norm_num) (by push_cast; linarith only [d]) (by push_cast; linarith only [c]))⟩
  rcases lt_or_ge T (3 / 5) with d | d
  · exact ⟨_, _, _, mE', c, by linarith only [T1], fin (by norm_num) hE dE (mid_appr B0 B1 N0 N1 kPE0 kPE1 (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; linarith only [c]) (by push_cast; linarith only [d]))⟩
  · exact ⟨_, _, _, mE', c, by linarith only [T1], fin (by norm_num) hE dE (mid_appr B0 B1 N0 N1 kPF0 kPF1 (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; linarith only [d]) (by push_cast; linarith only [T1]))⟩

end Mathri.Special.BetaincReg.F64
