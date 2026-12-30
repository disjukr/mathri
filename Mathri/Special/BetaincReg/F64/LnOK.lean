/-
The table of the small form is within `2^-54` of `smL` for `A ≥ 8` and `0 < B ≤ 1` (`ln_near`).
-/
module

public import Mathri.Special.BetaincReg.F64.Ln
public import Mathri.Special.BetaincReg.F64.SmallReal
import Mathri.Special.BetaincReg.F64.GamSerSum
import Mathri.Special.BetaincReg.UniSpec
import Mathri.Special.BetaincReg.F64.Cert.GamS0
import Mathri.Special.BetaincReg.F64.Cert.Ln1
import Mathri.Special.BetaincReg.F64.Cert.Ln2
import Mathri.Special.BetaincReg.F64.Cert.Ln3
import Mathri.Special.BetaincReg.F64.Cert.LnG1
import Mathri.Special.BetaincReg.F64.Cert.LnG2
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

private theorem in_z : (⟨0, 0, 1, 0⟩ : Iv).In 0 := by simpa using Iv.in_pt 0 (q := 1) one_pos

/-- The table against the logarithms. -/
private theorem tab_ln {B n : ℝ} (B0 : 0 < B) (B1 : B ≤ 1) (n0 : 0 ≤ n) (n1 : n * 56 < 1) :
    |lnQ B n - lnI / 2 ^ 100 * (lnS B n - Real.log (Real.Gamma (1 + B)) / B)| ≤ 15 / 2 ^ 58 + 1 / 2 ^ 59 := by
  have hn : (⟨0, 1, 1, 56⟩ : Iv).In n := Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [n0]) (by push_cast; exact n1)
  have hI : (0 : ℝ) ≤ lnI / 2 ^ 100 ∧ (lnI : ℝ) / 2 ^ 100 ≤ 2 := by norm_num [lnI]
  have fin : ∀ V : ℝ, |lnQ B n - lnI / 2 ^ 100 * (lnS B n - V)| ≤ 15 / 2 ^ 58 → |Real.log (Real.Gamma (1 + B)) / B - V| ≤ 1 / 2 ^ 60 →
      |lnQ B n - lnI / 2 ^ 100 * (lnS B n - Real.log (Real.Gamma (1 + B)) / B)| ≤ 15 / 2 ^ 58 + 1 / 2 ^ 59 := fun V h1 h2 => by
    have h3 : |(lnI : ℝ) / 2 ^ 100 * (Real.log (Real.Gamma (1 + B)) / B - V)| ≤ 2 * (1 / 2 ^ 60) := by
      rw [abs_mul, abs_of_nonneg hI.1]; exact mul_le_mul hI.2 h2 (abs_nonneg _) (by norm_num)
    have := abs_add_le (lnQ B n - lnI / 2 ^ 100 * (lnS B n - V)) (lnI / 2 ^ 100 * (Real.log (Real.Gamma (1 + B)) / B - V))
    rw [show lnQ B n - lnI / 2 ^ 100 * (lnS B n - V) + lnI / 2 ^ 100 * (Real.log (Real.Gamma (1 + B)) / B - V) =
      lnQ B n - lnI / 2 ^ 100 * (lnS B n - Real.log (Real.Gamma (1 + B)) / B) by ring] at this
    linarith only [this, h1, h3, (by norm_num : 2 * (1 / 2 ^ 60 : ℝ) = 1 / 2 ^ 59)]
  rcases lt_or_ge B (1 / 2) with h | h
  · refine fin _ (lnBox1_spec cLn1 (by norm_num) (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [B0]) (by push_cast; linarith only [h])) hn in_z) ?_
    have g := lgE_spec one_pos (by norm_num) cLnG1 (h := B) (by rw [abs_of_pos B0]; exact h.le)
    push_cast at g
    rw [Real.Gamma_one, Real.log_one, sub_zero, abs_of_pos B0] at g
    rw [show Real.log (Real.Gamma (1 + B)) / B - t1 Alg.re B lnG1 / 2 ^ 100 = (Real.log (Real.Gamma (1 + B)) - B * t1 Alg.re B lnG1 / 2 ^ 100) / B by
      field_simp, abs_div, abs_of_pos B0, div_le_iff₀ B0]
    exact g.trans (mul_le_mul_of_nonneg_right (by norm_num) B0.le)
  · have g := lgE_spec two_pos (by norm_num) cLnG2 (h := B - 1) (abs_le.2 ⟨by linarith only [h], by linarith only [B1]⟩)
    push_cast at g
    rw [Real.Gamma_two, Real.log_one, sub_zero, show 2 + (B - 1) = 1 + B by ring] at g
    have a : |B - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [h], by linarith only [B1]⟩
    refine fin ((B - 1) * t1 Alg.re (B - 1) lnG2 / 2 ^ 100 / B) ?_ ?_
    · rcases lt_or_ge B (4 / 5) with k | k
      · exact lnBox2_spec cLn2 (by norm_num) (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [h]) (by push_cast; linarith only [k])) hn in_z B0
      · exact lnBox2_spec cLn3 (by norm_num) (Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [B1]) (by push_cast; linarith only [k])) hn in_z B0
    · rw [← sub_div, abs_div, abs_of_pos B0, div_le_iff₀ B0]
      have := mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61)
      have q := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61)
      linarith only [g, this, q, mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 61) B0.le, (by norm_num : (1 : ℝ) / 2 ^ 60 = 2 * (1 / 2 ^ 61))]

/-- `1/log 2`. -/
private theorem lnI_near : |1 / Real.log 2 - lnI / 2 ^ 100| ≤ 1 / 2 ^ 98 := by
  have h := Mathri.Real.ln2_mem
  have L0 := Mathri.Real.log2_pos
  unfold Mathri.Real.ln2Lo Mathri.Real.ln2Hi at h
  push_cast at h
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ L0, div_le_iff₀ L0]
  unfold lnI
  push_cast
  constructor <;> linarith only [h.1, h.2]

private def nsum (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

private theorem tab_abs {β : Type} {x : ℝ} (hx : |x| ≤ 1) {F : β → ℝ} {m : β → ℕ} (h : ∀ a, |F a| ≤ m a) :
    ∀ l : List β, |tab Alg.re x F l| ≤ (l.map m).sum
  | [] => by simp [tab, re_c]
  | [a] => by simpa [tab] using h a
  | a :: c :: l => by
    have i := tab_abs hx h (c :: l)
    rw [tab, re_fo, re_add, re_mul, List.map_cons, List.sum_cons]
    push_cast at i ⊢
    refine (abs_add_le _ _).trans (add_le_add (h a) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans i
    simp

private theorem t1_abs {x : ℝ} (hx : |x| ≤ 1) (l : List ℤ) : |t1 Alg.re x l| ≤ nsum l :=
  tab_abs hx (m := Int.natAbs) (fun a => by rw [re_c, Nat.cast_natAbs, Int.cast_abs]) l

/-- A crude bound of what the table is compared with. -/
private theorem v_abs {B n : ℝ} (B0 : 0 < B) (B1 : B ≤ 1) (n0 : 0 ≤ n) (n1 : n ≤ 1) :
    |lnS B n - Real.log (Real.Gamma (1 + B)) / B| ≤ 2 ^ 32 := by
  have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
  have B2 : |B ^ 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ B0.le B1
  have a : |lnS B n| ≤ 2 ^ 31 := by
    have h := tab_abs (x := n) (by rwa [abs_of_nonneg n0]) (m := nsum) (t1_abs B2) gsT
    have k : ((gsT.map nsum).sum : ℝ) ≤ 2 ^ 31 * gsD := by exact_mod_cast (by decide +kernel : (gsT.map nsum).sum ≤ 2 ^ 31 * gsD)
    rw [lnS, abs_div, abs_of_pos D0, div_le_iff₀ D0, abs_mul, abs_of_nonneg n0]
    exact (mul_le_of_le_one_left (abs_nonneg _) n1).trans (h.trans k)
  have b : |Real.log (Real.Gamma (1 + B))| ≤ 2 ^ 10 * B := by
    have t : ∀ h (l : List ℤ), |h| ≤ 1 / 2 → nsum l ≤ 2 ^ 109 → |Real.log (Real.Gamma (1 + B)) - h * t1 Alg.re h l / 2 ^ 100| ≤ (1 / 2 ^ 61 : ℚ) * |h| →
        |Real.log (Real.Gamma (1 + B))| ≤ 2 ^ 10 * |h| := fun h l h1 h2 h3 => by
      have k := (t1_abs (h1.trans (by norm_num)) l).trans (by exact_mod_cast h2 : ((nsum l : ℕ) : ℝ) ≤ 2 ^ 109)
      have k2 := mul_le_mul_of_nonneg_left k (abs_nonneg h)
      have e : |h * t1 Alg.re h l / 2 ^ 100| ≤ 2 ^ 9 * |h| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 100), div_le_iff₀ (by norm_num)]; linarith only [k2]
      have := abs_add_le (Real.log (Real.Gamma (1 + B)) - h * t1 Alg.re h l / 2 ^ 100) (h * t1 Alg.re h l / 2 ^ 100)
      rw [sub_add_cancel] at this
      push_cast at h3
      linarith only [this, h3, e, abs_nonneg h]
    rcases lt_or_ge B (1 / 2) with h | h
    · have g := lgE_spec one_pos (by norm_num) cLnG1 (h := B) (by rw [abs_of_pos B0]; exact h.le)
      push_cast at g
      rw [Real.Gamma_one, Real.log_one, sub_zero] at g
      have := t B lnG1 (by rw [abs_of_pos B0]; exact h.le) (by decide +kernel) (by push_cast; exact g)
      rwa [abs_of_pos B0] at this
    · have a : |B - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [h], by linarith only [B1]⟩
      have g := lgE_spec two_pos (by norm_num) cLnG2 (h := B - 1) a
      push_cast at g
      rw [Real.Gamma_two, Real.log_one, sub_zero, show 2 + (B - 1) = 1 + B by ring] at g
      have := t (B - 1) lnG2 a (by decide +kernel) (by push_cast; exact g)
      linarith only [this, a, h]
  have b' : |Real.log (Real.Gamma (1 + B)) / B| ≤ 2 ^ 10 := by rwa [abs_div, abs_of_pos B0, div_le_iff₀ B0]
  have := abs_sub (lnS B n) (Real.log (Real.Gamma (1 + B)) / B)
  linarith only [this, a, b']

/-- **The table of `L`.** -/
theorem ln_near {A B : ℝ} (hA : 8 ≤ A) (B0 : 0 < B) (B1 : B ≤ 1) : |lnQ B (1 / (A + (B - 1) / 2) ^ 2) - smL A B| ≤ 1 / 2 ^ 54 := by
  obtain ⟨l, hl⟩ : ∃ l, l = A + (B - 1) / 2 := ⟨_, rfl⟩
  have l1 : 15 / 2 ≤ l := by linarith only [hl, hA, B0]
  have l0 : 0 < l := by linarith only [l1]
  have n1 : 1 / l ^ 2 * 56 < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    have := mul_le_mul l1 l1 (by norm_num) l0.le
    linarith only [this]
  have hq : A = l + (1 - B) / 2 := by rw [hl]; ring
  have hp : B + A = l + (1 + B) / 2 := by rw [hl]; ring
  have f := gs_near (C := 2 ^ 34) (X := 2 / 15) B0 (fun x h0 h1 => by
    have := gsBox_spec cGamS0 (by norm_num) (x := x) (w := B ^ 2) (z := 0)
      (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [h0]) (by push_cast; linarith only [h1]))
      (Iv.in_up (by norm_num) (by norm_num) (by push_cast; positivity) (by push_cast; linarith only [pow_le_one₀ (n := 2) B0.le B1]))
      in_z h0 (by have := mul_nonneg (by linarith only [pow_le_one₀ (n := 2) B0.le B1] : 0 ≤ (1 - B ^ 2) / 4) (sq_nonneg x); linarith only [this, h0])
    have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
    rwa [Nat.cast_mul, mul_div_cancel_left₀ _ D0.ne', Nat.cast_pow, Nat.cast_ofNat] at this) l0
    (by rw [div_le_div_iff₀ l0 (by norm_num)]; linarith only [l1]) (by rw [← hq]; linarith only [hA])
  have f1 : |gsF B l / B| ≤ 1 / 2 ^ 64 := by
    rw [abs_div, abs_of_pos B0, div_le_iff₀ B0]
    refine f.trans ?_
    rw [mul_div_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ B0.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) l1 34
    rw [one_mul]; exact le_trans (by norm_num) this
  have L0 := Mathri.Real.log2_pos
  have e : smL A B = 1 / Real.log 2 * (lnS B (1 / l ^ 2) - Real.log (Real.Gamma (1 + B)) / B + gsF B l / B) := by
    have : lnS B (1 / l ^ 2) = gsV (B ^ 2) (1 / l) := by rw [lnS, gsV, one_div_pow]
    rw [smL, this, gsF, hp, ← hl, show Real.Gamma A = Real.Gamma (l + (1 - B) / 2) by rw [← hq]]
    have := L0.ne'
    have := B0.ne'
    field_simp
    ring
  have t := tab_ln B0 B1 (by positivity) n1
  have v := v_abs B0 B1 (n := 1 / l ^ 2) (by positivity) (by linarith only [n1, (by positivity : 0 ≤ 1 / l ^ 2)])
  rw [← hl, e]
  generalize lnS B (1 / l ^ 2) - Real.log (Real.Gamma (1 + B)) / B = V at *
  generalize gsF B l / B = G at *
  generalize lnQ B (1 / l ^ 2) = Q at *
  have i := lnI_near
  obtain ⟨I, hI⟩ : ∃ I, I = 1 / Real.log 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = lnI / 2 ^ 100 := ⟨_, rfl⟩
  have I2 : |I| ≤ 2 := by
    rw [hI, abs_of_pos (by positivity), div_le_iff₀ L0]; linarith only [Mathri.Real.log2_gt]
  rw [← hI, ← hc] at i
  rw [← hc] at t
  rw [← hI]
  have p1 : |(I - c) * V| ≤ 1 / 2 ^ 98 * 2 ^ 32 := by rw [abs_mul]; exact mul_le_mul i v (abs_nonneg _) (by norm_num)
  have p2 : |I * G| ≤ 2 * (1 / 2 ^ 64) := by rw [abs_mul]; exact mul_le_mul I2 f1 (abs_nonneg _) (by norm_num)
  rw [abs_le] at *
  norm_num at t p1 p2 ⊢
  constructor <;> linarith only [t.1, t.2, p1.1, p1.2, p2.1, p2.2]

end Mathri.Special.BetaincReg.F64
