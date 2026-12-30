/-
`log(1 - Y)` of a pair `0 < Y ≤ 2^-20` with a relative error, for the binary64 `betainc_reg`: `ln1m` within `k + 2^30` units of `2^-100` (`ln1m_spec`),
from one Fast2Sum, and `lg1m` in base 2 (`lg1m_spec`). The constants `log 2` and `1/log 2` as pairs (`ln2P_ok`, `iln2P_ok`) turn one base into the other.
-/
module

public import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.F64.Exact
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

set_option exponentiation.threshold 2000

variable {k : ℝ} {p : Pair} {X Y : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ## The constants -/

/-- `log 2`. -/
def ln2P : Pair := (d64 0x3fe62e42fefa39ef, d64 0x3c7abc9e3b39803f)

/-- `1/log 2`. -/
def iln2P : Pair := (d64 0x3ff71547652b82fe, d64 0x3c7777d0ffda0d24)

theorem ln2P_ok : Dw (1 / 16) ln2P (Real.log 2) ∧ Nm ln2P := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3fe62e42fefa39ef) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3c7abc9e3b39803f) (q := 7525737178955839 / 324518553658426726783156020576256) (by decide +kernel)
  have n : Nm ln2P := by
    show |val (d64 _)| ≤ |val (d64 _)| / 2 ^ 53
    rw [v1, v2]; norm_num [abs_of_pos]
  refine ⟨⟨f1, f2, Nm.sh n, ?_⟩, n⟩
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  rw [abs_of_pos Mathri.Real.log2_pos]
  show |val (d64 _) + val (d64 _) - _| ≤ _
  rw [v1, v2, abs_le]
  push_cast
  constructor <;> linarith only [l1, l2]

theorem iln2P_ok : Dw (1 / 16) iln2P (1 / Real.log 2) ∧ Nm iln2P := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff71547652b82fe) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3c7777d0ffda0d24) (q := 1651415998432073 / 81129638414606681695789005144064) (by decide +kernel)
  have n : Nm iln2P := by
    show |val (d64 _)| ≤ |val (d64 _)| / 2 ^ 53
    rw [v1, v2]; norm_num [abs_of_pos]
  refine ⟨⟨f1, f2, Nm.sh n, ?_⟩, n⟩
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1
  unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  have L0 := Mathri.Real.log2_pos
  rw [abs_of_pos (show 0 < 1 / Real.log 2 by positivity)]
  show |val (d64 _) + val (d64 _) - _| ≤ _
  rw [v1, v2, mul_one_div, le_div_iff₀ L0, ← abs_of_pos L0, ← abs_mul, abs_of_pos L0, sub_mul, div_mul_cancel₀ _ L0.ne', abs_le]
  push_cast
  constructor <;> linarith only [l1, l2]

/-- To base 2. -/
theorem Dw.to2 (b : Bool) (hp : Dw k p X) (hk : k ≤ 2 ^ 40) (rX : Rg X) (rX' : Rg (X / Real.log 2)) :
    Dw (k + 3) (pMul b p iln2P) (X / Real.log 2) ∧ Nm (pMul b p iln2P) := by
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have L2 := Mathri.Real.log2_gt
  have r : Rg (1 / Real.log 2) := by
    constructor
    · rw [abs_of_pos (by positivity)]
      exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 1) (one_div_le_one_div_of_le L0 (by linarith only [L1]))
    · rw [abs_of_pos (by positivity), div_le_iff₀ L0]
      linarith only [L2, (by norm_num : (2 : ℝ) ≤ 2 ^ 890)]
  rw [div_eq_mul_one_div] at rX' ⊢
  obtain ⟨h, n⟩ := Dw.mul b hp iln2P_ok.1 hk (by norm_num) rX r rX'
  exact ⟨Dw.mono h (by linarith only []), n⟩

/-- To the natural base. -/
theorem Dw.toE (b : Bool) (hp : Dw k p X) (hk : k ≤ 2 ^ 40) (rX : Rg X) (rX' : Rg (X * Real.log 2)) :
    Dw (k + 3) (pMul b p ln2P) (X * Real.log 2) ∧ Nm (pMul b p ln2P) := by
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have L2 := Mathri.Real.log2_gt
  have r : Rg (Real.log 2) := by
    constructor <;> rw [abs_of_pos L0]
    · exact le_trans (by norm_num) L2.le
    · exact le_trans (by linarith only [L1]) (one_le_pow₀ (by norm_num))
  obtain ⟨h, n⟩ := Dw.mul b hp ln2P_ok.1 hk (by norm_num) rX r rX'
  exact ⟨Dw.mono h (by linarith only []), n⟩

/-! ## The series -/

/-- `log(1 - Y)`. -/
def ln1m (b : Bool) (p : Pair) : Pair :=
  let g := pFm b p.1 (pFm b p.1 (d64 0x3fd0000000000000) (d64 0x3fd5555555555555)) (d64 0x3fe0000000000000)
  pNeg (pF2 p.1 (p.2 + p.1 * p.1 * g))

/-- `ln1m`. -/
def ln1mB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "log(1 - y) = -(y + y^2 (1/2 + y/3 + y^2/4)), y = yh + yl at most 2^-20.") <|
  .let_ "g" (pFmIR b (v# 1) (pFmIR b (v# 1) (.f64 0x3fd0000000000000) (.f64 0x3fd5555555555555)) (.f64 0x3fe0000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pF2C (v# 2) (.add64 (v# 1) (.mul64 (.mul64 (v# 2) (v# 2)) (v# 0)))) <|
  .tcons (.neg64 (v# 1)) (.tcons (.neg64 (v# 0)) .tnil)

@[inherit_doc ln1mB]
def ln1mC {Γ : List Ty} (b : Bool) (yh yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["yh", "yl"]) (nm b "dw_log1m") .hot (ln1mB b) (.tcons yh (.tcons yl .tnil))

theorem ln1mB_eval (b : Bool) (yh yl : Binary64) : (ln1mB b).evalP rwPool (.cons yl (.cons yh .nil)) = tP (ln1m b (yh, yl)) := by
  ir_eval [ln1mB, pF2C_eval]

theorem ln1mC_eval {Γ : List Ty} (b : Bool) (yh yl : Exp Γ .f64) (ρ : Env Γ) :
    (ln1mC b yh yl).evalP rwPool ρ = tP (ln1m b (yh.evalP rwPool ρ, yl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (ln1mB_eval b _ _)

/-- The first terms of the logarithm. -/
private theorem log_series (h0 : 0 < Y) (h1 : Y ≤ 1 / 2 ^ 20 + 1 / 2 ^ 60) :
    |-(Y + Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4))) - Real.log (1 - Y)| ≤ 1 / 2 ^ 79 * Y := by
  have h := Real.abs_log_sub_add_sum_range_le (x := Y) (by rw [abs_of_pos h0]; linarith only [h1]) 4
  rw [abs_of_pos h0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  push_cast at h
  rw [show -(Y + Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4))) - Real.log (1 - Y) =
    -(0 + Y ^ (0 + 1) / (0 + 1) + Y ^ (1 + 1) / (1 + 1) + Y ^ (2 + 1) / (2 + 1) + Y ^ (3 + 1) / (3 + 1) + Real.log (1 - Y)) by ring, abs_neg]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith only [h1])]
  have h2 : Y ^ 4 ≤ (1 / 2 ^ 20 + 1 / 2 ^ 60) ^ 4 := pow_le_pow_left₀ h0.le h1 4
  have h3 := mul_le_mul_of_nonneg_right h2 h0.le
  have h4 := mul_le_mul_of_nonneg_left h1 h0.le
  rw [show Y ^ (4 + 1) = Y ^ 4 * Y by ring]
  linarith only [h3, h4, h0]

/-- **`log(1 - Y)`** of a normalized pair. -/
theorem ln1m_spec (b : Bool) (hp : Dw k p Y) (hn : Nm p) (hk : k ≤ 2 ^ 40) (k0 : 0 ≤ k) (rY : Rg Y) (h0 : 0 < Y) (h1 : Y ≤ 1 / 2 ^ 20 + 1 / 2 ^ 60) :
    Dw (k + 3 * 2 ^ 28) (ln1m b p) (Real.log (1 - Y)) ∧ Nm (ln1m b p) := by
  have err := hp.err
  have ky := small_k hk Y
  rw [abs_of_pos h0] at err ky
  have tY := rY.tiny
  rw [abs_of_pos h0] at tY
  have n : |val p.2| ≤ |val p.1| / 2 ^ 53 := hn
  have hd := (Dw.head hp hk).2.2
  rw [abs_of_pos h0] at hd
  have x0 : 0 < val p.1 := by linarith only [(abs_le.1 hd).1, h0]
  rw [abs_of_pos x0] at n
  -- the head against the value
  obtain ⟨y, hy⟩ : ∃ y, y = val p.1 := ⟨_, rfl⟩
  have d1 : |y - Y| ≤ 33 / 32 / 2 ^ 53 * Y := by
    have h := T err ((abs_neg _).trans_le n)
    rw [show val p.1 + val p.2 - Y + -val p.2 = y - Y by rw [hy]; ring] at h
    linarith only [h, ky, (abs_le.1 hd).2, h0]
  rw [← hy] at n x0
  have d1' := abs_le.1 d1
  have y1 : y ≤ 33 / 32 / 2 ^ 20 := by linarith only [d1'.2, h1]
  have y2 : y ≤ (1 + 1 / 2 ^ 50) * Y := by linarith only [d1'.2, h0]
  have ya : |y| = y := abs_of_pos x0
  -- the polynomial
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x3fd5555555555555) (q := 6004799503160661 / 18014398509481984) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at v4 v3 v2
  obtain ⟨g1, e1⟩ := pFm_wide (M := 3 / 8) b hp.fh f4 f3 (by
    rw [v4, ← hy, abs_mul, ya, abs_of_pos (by norm_num)]; linarith only [y1]) (by rw [v3]; norm_num [abs_of_pos]) (by norm_num)
  rw [v4, v3, ← hy] at e1
  set c := pFm b p.1 (d64 0x3fd0000000000000) (d64 0x3fd5555555555555) with hc
  have e1' : |val c - (1 / 3 + y / 4)| ≤ 1 / 2 ^ 51 := by
    have a := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]
  have c1 : |val c| ≤ 3 / 8 := by
    have a := abs_le.1 e1'
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, y1, x0]
  have c2 : |y * val c| ≤ 1 / 2 ^ 20 := by
    rw [abs_mul, ya]
    have := mul_le_mul y1 c1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨g2, e2⟩ := pFm_wide (M := 1 / 2) b hp.fh g1 f2 (by rw [← hy]; linarith only [c2]) (by rw [v2]; norm_num [abs_of_pos]) (by norm_num)
  rw [v2, ← hy] at e2
  set g := pFm b p.1 c (d64 0x3fe0000000000000) with hg
  obtain ⟨G, hG⟩ : ∃ G, G = 1 / 2 + y * (1 / 3 + y / 4) := ⟨_, rfl⟩
  have e3 : |val g - G| ≤ 9 / 4 / 2 ^ 53 := by
    have a : |y * (val c - (1 / 3 + y / 4))| ≤ 33 / 32 / 2 ^ 20 * (1 / 2 ^ 51) := by
      rw [abs_mul, ya]; exact mul_le_mul y1 e1' (abs_nonneg _) (by norm_num)
    have h := T e2 a
    rw [show val g - (y * val c + 1 / 2) + y * (val c - (1 / 3 + y / 4)) = val g - G by rw [hG]; ring] at h
    linarith only [h, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60)]
  have G1 : |G| ≤ 5 / 8 := by
    have : y * (1 / 3 + y / 4) ≤ 33 / 32 / 2 ^ 20 * 1 := mul_le_mul y1 (by linarith only [y1]) (by positivity) (by norm_num)
    have h : 0 ≤ y * (1 / 3 + y / 4) := by positivity
    rw [hG, abs_of_pos (by linarith only [h])]; linarith only [this]
  -- the square and the product
  have q1 : y * y ≤ 33 / 32 / 2 ^ 20 * y := mul_le_mul_of_nonneg_right y1 x0.le
  have q0 : 0 < y * y := mul_pos x0 x0
  obtain ⟨g3, -, e4⟩ := op_mul hp.fh hp.fh (by rw [← hy, abs_of_pos q0]; linarith only [q1, y1, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)])
  rw [← hy, abs_of_pos q0] at e4
  have t1 : |val (p.1 * p.1)| ≤ 17 / 16 / 2 ^ 20 * y := by
    have h := T e4 (show |y * y| ≤ y * y by rw [abs_of_pos q0])
    rw [sub_add_cancel] at h
    linarith only [h, q1, tY, d1'.1, h0]
  have a1 : |val (p.1 * p.1) * val g - y * y * G| ≤ 49 / 16 / 2 ^ 73 * y := by
    have h2 : |val (p.1 * p.1) * (val g - G)| ≤ 17 / 16 / 2 ^ 20 * y * (9 / 4 / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul t1 e3 (abs_nonneg _) (by positivity)
    have h3 : |(val (p.1 * p.1) - y * y) * G| ≤ (1 / 2 ^ 53 * (y * y) + 1 / 2 ^ 1000) * (5 / 8) := by
      rw [abs_mul]; exact mul_le_mul e4 G1 (abs_nonneg _) (by positivity)
    have h := T h2 h3
    rw [show val (p.1 * p.1) * (val g - G) + (val (p.1 * p.1) - y * y) * G = val (p.1 * p.1) * val g - y * y * G by ring] at h
    refine h.trans ?_
    linarith only [q1, tY, d1'.1, h0]
  have a2 : |y * y * G| ≤ 11 / 16 / 2 ^ 20 * y := by
    rw [abs_mul, abs_of_pos q0]
    have := mul_le_mul q1 G1 (abs_nonneg _) (by positivity)
    linarith only [this, x0]
  have a3 := T a1 a2
  rw [sub_add_cancel] at a3
  obtain ⟨g4, -, e5⟩ := op_mul g3 g2 (a3.trans (by linarith only [y1, x0, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)]))
  have a4 := T e5 a3
  rw [sub_add_cancel] at a4
  have a5 := T n a4
  obtain ⟨g5, -, -, e6⟩ := add_rel hp.fl g4 (a5.trans (by linarith only [a3, tY, d1'.1, h1, y1, x0, h0, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)]))
  have a6 := T e6 a5
  rw [sub_add_cancel] at a6
  obtain ⟨s1, s2, s3, s4, -⟩ := f2_ord hp.fh g5 (by rw [← hy, ya]; linarith only [y1, (by norm_num : (1 : ℝ) ≤ 2 ^ 995)])
    (by rw [← hy, ya]; linarith only [a6, a5, a3, tY, d1'.1, x0, h0])
  set q := pF2 p.1 (p.2 + p.1 * p.1 * g) with hq
  have nq : Nm q := s4
  -- the value
  have L : |Real.log (1 - Y)| = -Real.log (1 - Y) ∧ Y ≤ -Real.log (1 - Y) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - Y by linarith only [h1])
    exact ⟨abs_of_neg (by linarith only [this, h0]), by linarith only [this]⟩
  have b1 : |y * y * G - Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4))| ≤ 5 / 4 / 2 ^ 73 * Y := by
    have e : y * y * G - Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4)) =
        (y - Y) * ((y + Y) / 2 + (y * y + y * Y + Y * Y) / 3 + (y + Y) * (y * y + Y * Y) / 4) := by rw [hG]; ring
    have YY : Y * Y ≤ (1 / 2 ^ 20 + 1 / 2 ^ 60) * Y := mul_le_mul_of_nonneg_right h1 h0.le
    have yY : y * Y ≤ 33 / 32 / 2 ^ 20 * Y := mul_le_mul_of_nonneg_right y1 h0.le
    have yy : y * y + Y * Y ≤ 1 / 2 ^ 10 := by linarith only [q1, YY, y1, h1]
    have m1 : (y + Y) * (y * y + Y * Y) ≤ (y + Y) * (1 / 2 ^ 10) := mul_le_mul_of_nonneg_left yy (by linarith only [x0, h0])
    have w0 : 0 ≤ (y + Y) / 2 + (y * y + y * Y + Y * Y) / 3 + (y + Y) * (y * y + Y * Y) / 4 := by positivity
    have w1 : (y + Y) / 2 + (y * y + y * Y + Y * Y) / 3 + (y + Y) * (y * y + Y * Y) / 4 ≤ 9 / 8 / 2 ^ 20 := by
      linarith only [m1, q1, YY, yY, y1, h1, x0, h0]
    rw [e, abs_mul, abs_of_nonneg w0]
    have := mul_le_mul d1 w1 w0 (by positivity)
    linarith only [this, h0]
  have fin := T (T (T (T e6 e5) a1) (T err b1)) ((abs_neg _).trans_le (log_series h0 h1))
  have qv : |val q.1 + val q.2 - -Real.log (1 - Y)| ≤ (k + 3 * 2 ^ 28) / 2 ^ 100 * |Real.log (1 - Y)| := by
    rw [s3]
    refine le_trans (le_of_eq ?_) (fin.trans ?_)
    · rw [← hy]; congr 1; ring
    · rw [L.1]
      have k1 : k / 2 ^ 100 * Y ≤ k / 2 ^ 100 * -Real.log (1 - Y) := mul_le_mul_of_nonneg_left L.2 (by positivity)
      rw [show (k + 3 * 2 ^ 28) / 2 ^ 100 * -Real.log (1 - Y) = k / 2 ^ 100 * -Real.log (1 - Y) + 3 / 2 ^ 72 * -Real.log (1 - Y) by ring]
      linarith only [k1, L.2, a3, a4, a5, tY, y2, h0]
  have hr : Dw (k + 3 * 2 ^ 28) q (-Real.log (1 - Y)) := ⟨s1, s2, Nm.sh nq, by rw [abs_neg]; exact qv⟩
  have := Dw.neg hr
  rw [neg_neg] at this
  exact ⟨this, Nm.neg hr nq⟩

/-- `log2(1 - Y)`. -/
def lg1m (b : Bool) (p : Pair) : Pair := pMul b (ln1m b p) iln2P

/-- `lg1m`. -/
def lg1mC {Γ : List Ty} (b : Bool) (yh yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (ln1mC b yh yl) <|
  pMulC b (v# 1) (v# 0) (.f64 0x3ff71547652b82fe) (.f64 0x3c7777d0ffda0d24)

theorem lg1mC_eval {Γ : List Ty} (b : Bool) (yh yl : Exp Γ .f64) (ρ : Env Γ) :
    (lg1mC b yh yl).evalP rwPool ρ = tP (lg1m b (yh.evalP rwPool ρ, yl.evalP rwPool ρ)) := by
  ir_eval [lg1mC, ln1mC_eval, pMulC_eval]

/-- **`log2(1 - Y)`** of a normalized pair. -/
theorem lg1m_spec (b : Bool) (hp : Dw k p Y) (hn : Nm p) (hk : k ≤ 2 ^ 39) (k0 : 0 ≤ k) (h : 1 / 2 ^ 889 ≤ Y) (h1 : Y ≤ 1 / 2 ^ 20 + 1 / 2 ^ 60) :
    Dw (k + 3 * 2 ^ 28 + 3) (lg1m b p) (Real.logb 2 (1 - Y)) ∧ Nm (lg1m b p) := by
  have h0 : 0 < Y := lt_of_lt_of_le (by positivity) h
  have rY : Rg Y := by
    constructor <;> rw [abs_of_pos h0]
    · exact le_trans (by norm_num) h
    · exact h1.trans (by norm_num)
  obtain ⟨g, n⟩ := ln1m_spec b hp hn (hk.trans (by norm_num)) k0 rY h0 h1
  have p1 : 0 < 1 - Y := by linarith only [h1]
  have l1 := Real.log_le_sub_one_of_pos p1
  have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 p1)
  rw [Real.log_inv, inv_eq_one_div, div_sub_one p1.ne', le_div_iff₀ p1] at l2
  have l3 : -Real.log (1 - Y) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - Y by linarith only [h1]) (show 0 ≤ -Real.log (1 - Y) by linarith only [l1, h0])
    linarith only [this, l2, h1]
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have L2 := Mathri.Real.log2_gt
  have a : |Real.log (1 - Y)| = -Real.log (1 - Y) := abs_of_neg (by linarith only [l1, h0])
  have B : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 889 := by norm_num
  refine Dw.to2 b g (by norm_num at hk ⊢; linarith only [hk]) ⟨by rw [a]; linarith only [l1, h, B], by rw [a]; exact l3.trans (by norm_num)⟩ ⟨?_, ?_⟩
  · rw [abs_div, a, abs_of_pos L0, le_div_iff₀ L0]
    have : (1 : ℝ) / 2 ^ 890 * Real.log 2 ≤ 1 / 2 ^ 890 * 1 := mul_le_mul_of_nonneg_left (by linarith only [L1]) (by positivity)
    linarith only [this, l1, h, B]
  · rw [abs_div, a, abs_of_pos L0, div_le_iff₀ L0]
    linarith only [l3, L2, (by norm_num : (2 : ℝ) ≤ 2 ^ 890)]

end Mathri.Special.BetaincReg.F64
