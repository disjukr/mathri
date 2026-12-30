/-
**The program's table for `t > 8/15` and `b ≥ 3/4`** (`mdPr_hi`): the function is at least 0.79 there, 0.94 for `b ≥ 19/20`, and not only the 0.46 it is
near `b = 0`, so that the same absolute errors are smaller relative ones. `I_x(A, b)` can be more than 1/2 there, and the program returns `1 - I`.
-/
module

public import Mathri.Special.BetaincReg.F64.MidCell
import Mathri.Special.BetaincReg.F64.Cert.MidPE0
import Mathri.Special.BetaincReg.F64.Cert.MidPE1
import Mathri.Special.BetaincReg.F64.Cert.MidPF0
import Mathri.Special.BetaincReg.F64.Cert.MidPF1
import Mathri.Special.BetaincReg.F64.Cert.MidH5
import Mathri.Special.BetaincReg.F64.Cert.MidH6
import Mathri.Special.BetaincReg.F64.Cert.MidH7
import Mathri.Special.BetaincReg.F64.Cert.MidT5
import Mathri.Special.BetaincReg.F64.Cert.MidT6
import Mathri.Special.BetaincReg.F64.Cert.MidT7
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

/-- The relative error in `2^-53`, that of the last table included. -/
noncomputable def hiE (B : ℝ) : ℝ := if 19 / 20 ≤ B then 251 / 100 else 291 / 100

private theorem prog (b : Bool) (fB : Fin64 B) (B0 : 3 / 4 ≤ val B) (B1 : val B ≤ 1) (fn : Fin64 n) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225)
    (hn : |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60) (ht : Da (1 / 2 ^ 88) t T) (T0 : 8 / 15 < T) (T1 : T ≤ 6668 / 10000) :
    Da ((hiE (val B) - 41 / 100) / 2 ^ 53 * mdP T (val B) N) (mdPr b B n t) (mdP T (val B) N) ∧ 458 / 1000 ≤ mdP T (val B) N ∧ mdP T (val B) N ≤ 8 := by
  have T1' : T ≤ 667 / 1000 := by linarith only [T1]
  have go : ∀ {l h s e sl : ℕ}, lBox sl 795 493 ⟨800, 29, 17, ⟨l, h, 1000, 1000⟩, ⟨1, 749, 1, 1000⟩, ⟨0, 0, 1, 0⟩⟩ = true →
      lBox sl 950 493 ⟨800, 29, 17, ⟨l, h, 1000, 1000⟩, ⟨1, 949, 1, 1000⟩, ⟨0, 0, 1, 0⟩⟩ = true →
      mdE true (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true → mdE false (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true → s ≤ 1100 ∧ sl ≤ 100 →
      (l : ℝ) / 1000 + 1 / 10000 ≤ T → T ≤ h / 1000 - 1 / 10000 → |4 * T - 101 / 64| ≤ s / 1000 - 1 / 10000 →
      (e : ℝ) / 128 + sl / 100 * (sg T / 4) ≤ 1982 / 1000 →
      Da ((hiE (val B) - 41 / 100) / 2 ^ 53 * mdP T (val B) N) (mdPr b B n t) (mdP T (val B) N) ∧ 458 / 1000 ≤ mdP T (val B) N ∧ mdP T (val B) N ≤ 8 :=
    fun {l h s e sl} hL hL' h1 h2 hs a1 a2 a3 a4 => by
      have hR : mdE b (s * 2 ^ 256 / 1000) (e * 2 ^ 196) = true := by cases b <;> assumption
      unfold hiE
      split_ifs with c
      · have inY : (⟨1, 949, 1, 1000⟩ : Iv).In (val B) := Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [B1]) (by push_cast; linarith only [c])
        obtain ⟨r1, r2, r3⟩ := mid_cell hL' inY hR hs.1 hs.2 fB (by linarith only [B0]) B1 fn N0 N1 hn ht (by linarith only [T0]) T1' a1 a2 a3
          (κ := 251 / 100 - 41 / 100) (a4.trans (by norm_num)) (by norm_num)
        exact ⟨r1, le_trans (by norm_num) r2, r3⟩
      · have inY : (⟨1, 749, 1, 1000⟩ : Iv).In (val B) := Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [B1]) (by push_cast; linarith only [B0])
        obtain ⟨r1, r2, r3⟩ := mid_cell hL inY hR hs.1 hs.2 fB (by linarith only [B0]) B1 fn N0 N1 hn ht (by linarith only [T0]) T1' a1 a2 a3
          (κ := 291 / 100 - 41 / 100) (a4.trans (by norm_num)) (by norm_num)
        exact ⟨r1, le_trans (by norm_num) r2, r3⟩
  have ab : ∀ {c : ℝ}, 101 / 64 - 4 * T ≤ c → 4 * T - 101 / 64 ≤ c → |4 * T - 101 / 64| ≤ c := fun h1 h2 => abs_le.2 ⟨by linarith only [h1], h2⟩
  have s2 : sg T = 11 / 10 := by unfold sg; exact ite_eq_right (not_lt.2 (by linarith only [T0]))
  rcases le_total T (3 / 5) with d | d
  · refine go kH5 kT5 kR5T kR5F (by norm_num) ?_ ?_ (ab ?_ ?_) (by rw [s2]; norm_num) <;> push_cast <;> linarith only [T0, d]
  rcases le_total T (16 / 25) with e | e
  · refine go kH6 kT6 kR6T kR6F (by norm_num) ?_ ?_ (ab ?_ ?_) (by rw [s2]; norm_num) <;> push_cast <;> linarith only [e, d]
  · refine go kH7 kT7 kR7T kR7F (by norm_num) ?_ ?_ (ab ?_ ?_) (by rw [s2]; norm_num) <;> push_cast <;> linarith only [e, T1]

/-- **The program's table** within `2.91 u` for `b ≥ 3/4` and `2.51 u` for `b ≥ 19/20`, `T > 8/15`. -/
theorem mdPr_hi (b : Bool) (fB : Fin64 B) (B0 : 3 / 4 ≤ val B) (B1 : val B ≤ 1) (fn : Fin64 n) (N0 : 0 ≤ N) (N1 : N ≤ 4 / 225)
    (hn : |val n - N| ≤ 9 / 8 / 2 ^ 51 * N + 1 / 2 ^ 60) (ht : Da (1 / 2 ^ 88) t T) (T0 : 8 / 15 < T) (T1 : T ≤ 6668 / 10000) :
    ∃ P t0 t1, MNear P t0 t1 ∧ t0 ≤ T ∧ T ≤ t1 ∧ 45 / 100 ≤ mR P N (val B) T ∧ mR P N (val B) T ≤ 9 ∧
      Da (hiE (val B) / 2 ^ 53 * mR P N (val B) T) (mdPr b B n t) (mR P N (val B) T) := by
  obtain ⟨p1, p2, p3⟩ := prog b fB B0 B1 fn N0 N1 hn ht T0 T1
  have Bp : 0 < val B := by linarith only [B0]
  have b1 : 0 ≤ hiE (val B) - 41 / 100 ∧ hiE (val B) - 41 / 100 ≤ 5 := by unfold hiE; split_ifs <;> norm_num
  have fin : ∀ {P : List (List (List ℤ))}, |mR P N (val B) T - mdP T (val B) N| * (22517998136852480 : ℕ) ≤ mR P N (val B) T →
      45 / 100 ≤ mR P N (val B) T ∧ mR P N (val B) T ≤ 9 ∧ Da (hiE (val B) / 2 ^ 53 * mR P N (val B) T) (mdPr b B n t) (mR P N (val B) T) := fun h => by
    have := mid_fin (δ := 4 / 10) (δ' := 4 / 10) p1 p2 p3 b1.1 b1.2 (by norm_num) (by norm_num) le_rfl (by norm_num) h
    rwa [show hiE (val B) - 41 / 100 + 4 / 10 + 1 / 100 = hiE (val B) by ring] at this
  obtain ⟨-, -, -, -, mE'⟩ := mid_near
  have c : 1 / 2 ≤ T := by linarith only [T0]
  rcases lt_or_ge T (3 / 5) with d | d
  · exact ⟨_, _, _, mE', c, by linarith only [T1], fin (mid_appr Bp B1 N0 N1 kPE0 kPE1 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [c])
        (by push_cast; linarith only [d]))⟩
  · exact ⟨_, _, _, mE', c, by linarith only [T1], fin (mid_appr Bp B1 N0 N1 kPF0 kPF1 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [d])
        (by push_cast; linarith only [T1]))⟩

end Mathri.Special.BetaincReg.F64
