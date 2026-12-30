/-
The formulas below the transition for `J` and `Y` alike (`form_ok`): the value as `±cam·√(1/r)·e^(±η)·P`, the series of the program against `P`, the
derivative, and the budget of `Mathri.Special.BesselN.F64.ExpBudget`.
-/
module

public import Mathri.Special.BesselN.F64.ExpPick
public import Mathri.Special.BesselN.F64.ExpReal
public import Mathri.Special.BesselN.F64.ExpRed
public import Mathri.Special.BesselN.Order
import Mathri.Special.BesselN.F64.Exp
import Mathri.Special.BesselN.ExpRelJ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselN.F64.ExpFit Mathri.F64 FloatLib.Floats
open Border (Ph)

/-- The sign of the value and of the exponent. -/
def sgV (y : Bool) : ℝ := if y then -1 else 1
/-- The largest `η` that is not far. -/
def etL (y : Bool) : ℝ := if y then 725 else 760

/-- The size of the formula. -/
noncomputable def ampE (y : Bool) (n x : ℝ) : ℝ := cam y * aE (-sgV y) n x

/-- What the certificates give. -/
structure Certs : Prop where
  J : ∀ k, k < 6 → ExpFit.CellOK (jT k) ExpData.wJ k
  Y : ∀ j m, j ≤ 3 → m ≤ 2 → ∀ k, k < 6 → ExpFit.CellOK (yT k j m) (ExpData.wY j m) k

/-- The size of the value. -/
theorem form_sz (y : Bool) {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (h : n ^ 6 * 510 < Ph n x) (R : Rg n x) :
    9 / 10 * ampE y n x ≤ sgV y * (if y then yR else jR) n x ∧ sgV y * (if y then yR else jR) n x ≤ 11 / 10 * ampE y n x := by
  have key : ∀ {f C a W δ : ℝ}, 0 < C * a → δ ≤ 1 / 100 → |W - 1| ≤ 1 / 32 → |f - C * (a * W)| ≤ δ * |C * (a * W)| → 9 / 10 * (C * a) ≤ f ∧ f ≤ 11 / 10 * (C * a) := by
    intro f C a W δ p d w v
    have w := abs_le.1 w
    rw [← mul_assoc, abs_of_pos (mul_pos p (by linarith only [w.1]))] at v
    have q1 := mul_le_mul_of_nonneg_left w.1 p.le
    have q2 := mul_le_mul_of_nonneg_left w.2 p.le
    have q3 := mul_le_mul_of_nonneg_right d (mul_pos p (by linarith only [w.1] : 0 < W)).le
    have v := abs_le.1 v
    constructor
    · linarith only [v.1, q1, q2, q3, p]
    · linarith only [v.2, q1, q2, q3, p]
  cases y with
  | false =>
    obtain ⟨p, v⟩ := Exp.exp_j hn x0 R.xn R.g
    rw [sN_jR n x0] at v
    have k := key (mul_pos (by positivity) (aE_pos (-1) x0 R.xn)) (by norm_num) p v
    simpa only [sgV, ampE, cam, Bool.false_eq_true, ite_false, one_mul] using k
  | true =>
    obtain ⟨-, -, j, m, -, -, -, p, v⟩ := Exp.exp_y hn x0 (Border.below hn x0 R.xn h).1
    rw [sN_yR n x0] at v
    have k := key (f := -yR n x) (C := √(2 / Real.pi)) (mul_pos (by positivity) (aE_pos 1 x0 R.xn)) (δ := 201 / 100 / 2 ^ 53) (by norm_num) p (by
      rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add, ← neg_mul, ← abs_neg (√(2 / Real.pi) * _), ← neg_mul]; exact v)
    simpa only [sgV, ampE, cam, ite_true, neg_neg, neg_one_mul] using k

theorem form_ok (C : Certs) (b y : Bool) {n : ℕ} (hn : 16 ≤ n) {x : ℝ} (x0 : 0 < x) (h : n ^ 6 * 510 < Ph n x) (R : Rg n x) {gv wv uv : Binary64}
    (hg : Rl gv (gE n x) (1005 / 100)) (hw : Rl wv (wE n x) (502 / 100)) (hu : Rl uv (1 / rE n x) (201 / 100)) :
    cellN gv uv < 6 ∧ Fin64 (serV b y (cellN gv uv) gv wv) ∧ ∃ P e δ κ : ℝ, |P - 1| ≤ 1 / 32 ∧ 0 ≤ e ∧ e ≤ 4 ∧ 0 ≤ δ ∧ δ ≤ 3 ∧ 9 / 10 ≤ κ ∧
      |1 + val (serV b y (cellN gv uv) gv wv) - P| ≤ (e + 5 / 16 * rE n x) / 2 ^ 53 ∧
      |(if y then yR else jR) n x - sgV y * (ampE y n x * P)| ≤ δ / 2 ^ 53 * (ampE y n x * P) ∧
      κ * rE n x * |(if y then yR else jR) n x| ≤ |x * deriv ((if y then yR else jR) n) x| ∧
      (etaE n x ≤ etL y → 3841 / 1000 + 10324 / 10000 * e + 3227 / 10000 * rE n x + 10001 / 10000 * zE (etaE n x) (rE n x) + 10001 / 10000 * δ ≤
        9899 / 10000 * (κ * rE n x)) := by
  have pp : ∀ {P : ℝ}, |P - 1| ≤ 1 / 32 → 0 < P := fun h => by linarith only [(abs_le.1 h).1]
  cases y with
  | false =>
    obtain ⟨k, f, s⟩ := formJ b x0 R.xn R.g R.r₁ R.r₂ hg hw hu C.J
    obtain ⟨p, v⟩ := Exp.exp_j hn x0 R.xn R.g
    refine ⟨k, f, _, 28 / 100, 1 / 32, 1, p, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, s, ?_, ?_, fun e => budJ R.r0 (e.trans (le_of_eq rfl))⟩
    · have a := aE_pos (-1) x0 R.xn
      have e : sgV false * (ampE false n x * wQ 100 1 0 10 0 ExpData.wJ n x) = 1 / √(2 * Real.pi) * (aE (-1) n x * wQ 100 1 0 10 0 ExpData.wJ n x) := by
        simp only [sgV, ampE, cam, Bool.false_eq_true, ite_false]; ring
      have q := mul_pos (mul_pos (by positivity : 0 < 1 / √(2 * Real.pi)) a) (pp p)
      rw [e, show ampE false n x * wQ 100 1 0 10 0 ExpData.wJ n x = |1 / √(2 * Real.pi) * (aE (-1) n x * wQ 100 1 0 10 0 ExpData.wJ n x)| by
        rw [abs_of_pos (by linarith only [q]), ← e]; simp only [sgV, Bool.false_eq_true, ite_false, one_mul]]
      rw [sN_jR n x0] at v; exact v
    · have d := (Mathri.Special.BesselN.exp_j hn x0 R.xn (by rw [s3]; linarith only [R.g])).2.1
      rw [dN_jR n x0, ← deriv_jR n x0.ne'] at d
      simpa only [one_mul, Bool.false_eq_true, ite_false] using d
  | true =>
    have hx := (Border.below hn x0 R.xn h).1
    obtain ⟨-, -, j, m, hj, hm, Q, p, v⟩ := Exp.exp_y hn x0 hx
    obtain ⟨k, f, e, he, s⟩ := formY b x0 R.xn R.g R.r₁ R.r₂ hg hw hu Q (C.Y j m hj hm)
    refine ⟨k, f, _, max e 0, 201 / 100, 93 / 100, p, le_max_right _ _, max_le (he.elim (fun h => h.trans (by norm_num)) And.right) (by norm_num), by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, fun q => budY R.r0 (q.trans (le_of_eq rfl)) R.ηs ?_⟩
    · refine s.trans ?_
      have := le_max_left e 0
      gcongr
    · have a := aE_pos 1 x0 R.xn
      have e : sgV true * (ampE true n x * wQ 100 4 j 30 m (ExpData.wY j m) n x) = -√(2 / Real.pi) * (aE 1 n x * wQ 100 4 j 30 m (ExpData.wY j m) n x) := by
        simp only [sgV, ampE, cam, ite_true, neg_neg]; ring
      have q := mul_pos (mul_pos (by positivity : 0 < √(2 / Real.pi)) a) (pp p)
      rw [e, show ampE true n x * wQ 100 4 j 30 m (ExpData.wY j m) n x = |-√(2 / Real.pi) * (aE 1 n x * wQ 100 4 j 30 m (ExpData.wY j m) n x)| by
        rw [← e, sgV, ite_eq_left rfl, neg_one_mul, abs_neg, abs_of_pos]; simp only [ampE, cam, sgV, ite_true, neg_neg]; exact q]
      rw [sN_yR n x0] at v; exact v
    · have d := Exp.exp_yd hn x0 hx
      rw [dN_yR n x0, ← deriv_yR n x0, sN_yR n x0] at d
      exact d
    · rcases he with he | ⟨h1, he⟩
      · exact .inl (max_le he (by norm_num))
      · exact .inr ⟨h1, max_le he (by norm_num)⟩

end Mathri.Special.BesselN.F64
