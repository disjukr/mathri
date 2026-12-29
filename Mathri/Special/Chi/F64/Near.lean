/-
The binary64 `chi` for `0 < x < 1/4` (docs/chi.md):

    Chi(x) = γ + log x + x²·q(x²),  q(z) = 1/4 + z/96 + z²/4320 + …

(`nearF`, `near_spec`), with the pair of `Mathri.Special.F64.lnPair` for the logarithm.
-/
module

public import Mathri.Special.Expint.F64.Near
public import Mathri.Special.Shi.F64.Real
import Mathri.Special.Expint.F64.Cert.Ser
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.Real.ListPoly
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Chi.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.Expint Mathri.Special.Shi.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wGh)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `γₗ + x²·q(x²)`: the coefficients are `1/(2k·(2k)!)`, rounded, from `k = 1` on. -/
def tOps : List SL.Op := sl% [x] {
  z := x * x;
  z2 := z * z;
  z4 := z2 * z2;
  p0 := fma(z, 0x3f85555555555555, 0x3fd0000000000000);
  p1 := fma(z, 0x3eca01a01a01a01a, 0x3f2e573ac901e574);
  p2 := fma(z, 0x3de7e9213ff67620, 0x3e5d96e5f25a9894);
  b0 := fma(z2, p1, p0);
  q := fma(z4, p2, b0);
  t := fma(z, q, 0xbc56cb90701fbfab); }

/-- The same without FMA. -/
def tOpsN : List SL.Op := sl% [x] {
  z := x * x;
  z2 := z * z;
  z4 := z2 * z2;
  m0 := z * 0x3f85555555555555;
  p0 := m0 + 0x3fd0000000000000;
  m1 := z * 0x3eca01a01a01a01a;
  p1 := m1 + 0x3f2e573ac901e574;
  m2 := z * 0x3de7e9213ff67620;
  p2 := m2 + 0x3e5d96e5f25a9894;
  n0 := z2 * p1;
  b0 := n0 + p0;
  n1 := z4 * p2;
  q := n1 + b0;
  o := z * q;
  t := o + 0xbc56cb90701fbfab; }

/-- `t`. -/
def tF (b : Bool) (x : Binary64) : Binary64 :=
  (SL.run (if b then tOps else tOpsN) [x]).getD 0 (SL.word 0)

/-- `t`, on `[x, …]`. -/
def tIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if b then SL.compile (Γ := Γ) tOps 1 (SL.varIR (SL.after tOps 1) 0)
  else SL.compile (Γ := Γ) tOpsN 1 (SL.varIR (SL.after tOpsN 1) 0)

theorem tIR_eval (b : Bool) {Γ : List Ty} (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (tIR b).evalP pool (.cons x ρ) = tF b x := by
  cases b
  · exact (SL.compile_eval pool tOpsN 1 _ (Γ := Γ) (.cons x ρ)).trans (SL.varIR_run pool tOpsN 1 0 _)
  · exact (SL.compile_eval pool tOps 1 _ (Γ := Γ) (.cons x ρ)).trans (SL.varIR_run pool tOps 1 0 _)

/-- The polynomial of the words. -/
noncomputable def qW (x : ℝ) : ℝ :=
  x * x * (x * x) * (x * x * (x * x)) * (x * x * wv 0x3de7e9213ff67620 + wv 0x3e5d96e5f25a9894) +
    (x * x * (x * x) * (x * x * wv 0x3eca01a01a01a01a + wv 0x3f2e573ac901e574) + (x * x * wv 0x3f85555555555555 + wv 0x3fd0000000000000))

private theorem ideal (x : Binary64) (X : ℝ) :
    (SL.irun tOps [x] [X]).getD 0 0 = X * X * qW X + wv 0xbc56cb90701fbfab := rfl

private theorem idealN (x : Binary64) (X : ℝ) :
    (SL.irun tOpsN [x] [X]).getD 0 0 = X * X * qW X + wv 0xbc56cb90701fbfab := rfl

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2

/-- `∫₀ˣ (cosh t - 1)/t dt`. -/
noncomputable def cinR (x : ℝ) : ℝ := (binR x + binR (-x)) / 2

/-- Its series. -/
private theorem cin_near {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    |cinR x - ∑ k ∈ Finset.range 6, x ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial)| ≤ 1 / 2 ^ 63 := by
  have he : ((1 / 4 : ℝ)) ^ 13 / (13 + 1).factorial * Real.exp (1 / 4) ≤ 1 / 2 ^ 61 := by
    have h1 : Real.exp (1 / 4) ≤ 3 / 2 := by
      have h2 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hc
      have := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (n := 4) (by norm_num)
      rw [h2] at this
      have h3 := Real.exp_one_lt_d9
      norm_num at this h3; linarith only [this, h3]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have k1 := abs_bin_sub_le (n := 13) (.inl rfl) he h0 hx
  have k2 := abs_bin_sub_le (n := 13) (.inr rfl) he h0 hx
  rw [one_mul] at k1
  rw [neg_one_mul] at k2
  have e : cinR x - ∑ k ∈ Finset.range 6, x ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial) =
      ((binR x - ∑ k ∈ Finset.range 13, (binC k : ℝ) * x ^ (k + 1)) + (binR (-x) - ∑ k ∈ Finset.range 13, (binC k : ℝ) * (-x) ^ (k + 1))) / 2 := by
    unfold cinR
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, binC, Nat.factorial]
    push_cast; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_add_le (binR x - ∑ k ∈ Finset.range 13, (binC k : ℝ) * x ^ (k + 1)) (binR (-x) - ∑ k ∈ Finset.range 13, (binC k : ℝ) * (-x) ^ (k + 1))
  linarith only [this, k1, k2, hx]

/-- `x²·q(x²)` against it. -/
private theorem q_near {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 4) : |x * x * qW x - cinR x| ≤ 1 / 2 ^ 61 := by
  have hs := cin_near h0 hx
  have hx' : |x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; rw [abs_of_nonneg h0]; exact hx
  have h := Mathri.Real.abs_pv_le hx' [0, 0, 1 / 4 - 1 / 4, 0, 6004799503160661 / 576460752303423488 - 1 / 96, 0, 2135039823346013 / 9223372036854775808 - 1 / 4320, 0, 3660068268593165 / 1180591620717411303424 - 1 / 322560, 0, 2082172170577445 / 75557863725914323419136 - 1 / 36288000, 0, 210320421270449 / 1208925819614629174706176 - 1 / 5748019200, 0]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 62 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  rw [show x * x * qW x - cinR x = (x * x * qW x - ∑ k ∈ Finset.range 6, x ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial)) -
    (cinR x - ∑ k ∈ Finset.range 6, x ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial)) by ring]
  refine (abs_sub _ _).trans ?_
  have h3 : |x * x * qW x - ∑ k ∈ Finset.range 6, x ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial)| ≤ 1 / 2 ^ 62 := by
    unfold qW
    rw [wv_of (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel),
    wv_of (w := 0x3f85555555555555) (q := 6004799503160661 / 576460752303423488) (by decide +kernel),
    wv_of (w := 0x3f2e573ac901e574) (q := 2135039823346013 / 9223372036854775808) (by decide +kernel),
    wv_of (w := 0x3eca01a01a01a01a) (q := 3660068268593165 / 1180591620717411303424) (by decide +kernel),
    wv_of (w := 0x3e5d96e5f25a9894) (q := 2082172170577445 / 75557863725914323419136) (by decide +kernel),
    wv_of (w := 0x3de7e9213ff67620) (q := 210320421270449 / 1208925819614629174706176) (by decide +kernel)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast at h2 ⊢
    refine le_of_eq_of_le ?_ h2
    congr 1; ring
  norm_num at h3 hs ⊢; linarith only [h3, hs]

/-- `x²·q(x²)` is small. -/
private theorem cin_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 4) : |cinR x| ≤ 1 / 60 := by
  have hs := abs_le_of_sub (cin_near h0 hx)
  have h1 : |∑ k ∈ Finset.range 6, x ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2).factorial)| ≤ 3 / 188 := by
    have hx' : |x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; rw [abs_of_nonneg h0]; exact hx
    have h := Mathri.Real.abs_pv_le hx' [0, 0, 1 / 4, 0, 1 / 96, 0, 1 / 4320, 0, 1 / 322560, 0, 1 / 36288000, 0, 1 / 5748019200, 0]
    have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (3 / 188 : ℚ) by decide +kernel))
    simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast at h2 ⊢
    refine le_of_eq_of_le ?_ h2
    congr 1; ring
  norm_num at hs h1 ⊢; linarith only [hs, h1]

/-- The series below the normal numbers. -/
theorem cin_tiny {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 2 ^ 100) : |cinR x| ≤ 1 / 2 ^ 90 := by
  have e1 := Real.exp_one_lt_d9
  have h1 : x ≤ 1 := hx.trans (by norm_num)
  have k1 := abs_bin_sub_le (n := 0) (σ := 1) (.inl rfl) (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) h0 h1
  have k2 := abs_bin_sub_le (n := 0) (σ := -1) (.inr rfl) (X := 1) (ε := 2.72) (by norm_num; linarith only [e1]) h0 h1
  rw [Finset.sum_range_zero, sub_zero, one_mul] at k1
  rw [Finset.sum_range_zero, sub_zero, neg_one_mul] at k2
  unfold cinR
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_add_le (binR x) (binR (-x))
  norm_num at hx k1 k2 ⊢; linarith only [this, k1, k2, hx]

/-! ## Its rounding errors -/

/-- `ρ = 1`. -/
def nCfg : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem nCfg_ok : nCfg.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold nCfg; push_cast; norm_num, .inr (by simp [nCfg])⟩

/-- The bounds of `x`. -/
def avX : SL.AV := ⟨2 ^ 254, 0, 0, 0, 1074⟩

/-- The check: the error of `t` is below `15/2^60`. -/
def tOK (ops : List SL.Op) : Bool :=
  match SL.absRun nCfg ops [avX] with
  | some (t :: _) => decide (t.p = 0 ∧ t.e ≤ 15 * 2 ^ 196)
  | _ => false

private theorem tOK_all : tOK tOps = true ∧ tOK tOpsN = true := by decide +kernel

private theorem t_run {ops : List SL.Op} (h : tOK ops = true) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 4) :
    Fin64 ((SL.run ops [x]).getD 0 (SL.word 0)) ∧
      |val ((SL.run ops [x]).getD 0 (SL.word 0)) - (SL.irun ops [x] [val x]).getD 0 0| ≤ 15 / 2 ^ 60 := by
  unfold tOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i t rs hr
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  have gx : avX.Good 1 x (val x) := by
    refine ⟨fx, ?_, by simp [avX, mul_nonneg (abs_nonneg _) SL.S_pos.le], by simp [avX], fun h => absurd h (lt_irrefl _)⟩
    rw [SL.S_eq, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
    unfold avX; push_cast; norm_num at this ⊢; linarith only [this]
  have g := SL.absRun_last nCfg_ok (as := [avX]) (xs := [x]) (Xs := [val x]) ⟨gx, trivial⟩ hr
  refine ⟨g.1, ?_⟩
  have := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at this
  have he' : (t.e : ℝ) ≤ 15 * 2 ^ 196 := by exact_mod_cast he
  have h2 := this.trans he'
  rw [← le_div_iff₀ (by positivity)] at h2
  exact h2.trans (le_of_eq (by norm_num))

private theorem gl_val : wv 0xbc56cb90701fbfab = -6416270704492459 / 1298074214633706907132624082305024 := by
  rw [wv_of (w := 0xbc56cb90701fbfab) (q := -6416270704492459 / 1298074214633706907132624082305024) (by decide +kernel)]
  push_cast; ring

/-- `t`. -/
private theorem tF_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (hx : val x ≤ 1 / 4) :
    Fin64 (tF b x) ∧ |val (tF b x) - (cinR (val x) + wv 0xbc56cb90701fbfab)| ≤ 31 / 2 ^ 61 := by
  have q := q_near h0 hx
  have hx' : |val x| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact hx
  have key : ∀ t : ℝ, |t - (val x * val x * qW (val x) + wv 0xbc56cb90701fbfab)| ≤ 15 / 2 ^ 60 →
      |t - (cinR (val x) + wv 0xbc56cb90701fbfab)| ≤ 31 / 2 ^ 61 := by
    intro t ht
    rw [show t - (cinR (val x) + wv 0xbc56cb90701fbfab) = (t - (val x * val x * qW (val x) + wv 0xbc56cb90701fbfab)) +
      (val x * val x * qW (val x) - cinR (val x)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ht, q]
  cases b
  · obtain ⟨f, e⟩ := t_run tOK_all.2 fx hx'
    rw [idealN] at e; exact ⟨f, key _ e⟩
  · obtain ⟨f, e⟩ := t_run tOK_all.1 fx hx'
    rw [ideal] at e; exact ⟨f, key _ e⟩

/-! ## The sum -/

/-- `Chi(x)`. -/
def nearF (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  pairSum (lnPair b W x).1 (lnPair b W x).2 (d64 wGh) (tF b x)

/-- `nearF`, on `[x, …]`. -/
def nearIR (b : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Chi(x) = gamma + log(x) + x^2*(1/4 + x^2/96 + ...).") <|
  .let_ "t" (tIR b) <|
  .let_ "la" (v# 1) <|
  .unpack (names := ["rh", "d"]) (lnPairIR b W) <|
  -- [d, rh, la, t, x, …]
  .let_ "g" (.f64 wGh) <|
  pairSumIR (.succ (.succ .zero)) (.succ .zero) .zero (.succ (.succ (.succ (.succ .zero))))

theorem nearIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (nearIR b W).evalP pool (.cons x ρ) = nearF b W x := by
  simp only [nearIR, nearF, Exp.evalP, tIR_eval, lnPairIR_eval, pairSumIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- The constant. -/
private theorem c_near : |5199096506725913 / 9007199254740992 + wv 0xbc56cb90701fbfab + cR| ≤ 1 / 2 ^ 100 := by
  have h := Mathri.Special.Expint.F64.Cert.Ser.hC
  rw [gl_val]
  have k : |(5199096506725913 / 9007199254740992 + -6416270704492459 / 1298074214633706907132624082305024 : ℚ) + Mathri.Special.Expint.F64.Cert.Ser.C / 2 ^ 384| ≤
      1 / 2 ^ 101 := by decide +kernel
  have k := (Rat.cast_le (K := ℝ)).2 k
  push_cast at k h
  have := abs_add_le (5199096506725913 / 9007199254740992 + -6416270704492459 / 1298074214633706907132624082305024 + (Mathri.Special.Expint.F64.Cert.Ser.C : ℝ) / 2 ^ 384)
    (cR - (Mathri.Special.Expint.F64.Cert.Ser.C : ℝ) / 2 ^ 384)
  rw [show ∀ g c d : ℝ, g + c + (d - c) = g + d from fun g c d => by ring] at this
  refine this.trans ?_
  norm_num at h k ⊢; linarith only [h, k]

/-- The logarithm below `1/4`. -/
private theorem log_neg {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 4) : Real.log a ≤ -(1386 / 1000) := by
  have := Real.log_le_log h0 h1
  rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at this
  have h2 := Mathri.Real.log2_gt
  push_cast at this; linarith only [this, h2]

private theorem log_small {a : Binary64} (h0 : 2 ^ (-1022 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 4) : |Real.log (val a)| ≤ 710 := by
  have p : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
  have h := Real.log_le_log p h0
  rw [Real.log_zpow] at h
  have h2 := log_neg (p.trans_le h0) h1
  have h3 := Mathri.Real.log2_lt
  rw [abs_of_nonpos (by linarith only [h2])]
  push_cast at h; linarith only [h, h3]

/-- The last rounding, of a value `v` below `0`, `L = |log a|`. -/
private theorem last {L v w : ℝ} (h1 : L * (38 / 100) ≤ |v|) (h2 : 1 / 2 ≤ |v|) (h : |w - v| ≤ L / 2 ^ 60 + 1 / 2 ^ 55 * (7 / 8)) :
    |Model.roundAt fmt w - v| ≤ ulp v := by
  have hu := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  refine faithful (h.trans ?_)
  norm_num at hu h1 ⊢; linarith only [hu, h1, h2]

/-- **`Chi` near `0`.** -/
theorem near_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≤ 1 / 4) :
    Fin64 (nearF b W x) ∧ |val (nearF b W x) - chiR (val x)| ≤ ulp (chiR (val x)) := by
  have a0 : 0 < val x := (two_zpow_pos _).trans_le h0
  have hv0 : chiR (val x) = cinR (val x) + Real.log (val x) - cR := by
    rw [chiR_eq_hyp a0, hypR_eq _ a0]; unfold cinR; push_cast; ring
  rw [hv0]
  have l1 := log_neg a0 h1
  have l2 := log_small h0 h1
  have hL : |Real.log (val x)| = -Real.log (val x) := abs_of_nonpos (by linarith only [l1])
  rw [hL] at l2
  obtain ⟨g1, g2, p, pd⟩ := lnPair_spec b hI fx h0 (by rw [hL]; norm_num at l1 ⊢; linarith only [l1])
  rw [hL] at p pd
  obtain ⟨ft, et⟩ := tF_spec b fx a0.le h1
  have c0 := cin_le a0.le h1
  have c1 := (le_abs_self _).trans c0
  obtain ⟨fg, vg⟩ := of_decodes (w := wGh) (q := 5199096506725913 / 9007199254740992) (by decide +kernel)
  have vg : val (d64 wGh) = 5199096506725913 / 9007199254740992 := by rw [show d64 wGh = ExecFloat.Binary.ofNatBits wGh from rfl, vg]; push_cast; ring
  have hgl : |wv 0xbc56cb90701fbfab| ≤ 1 / 2 ^ 55 := by rw [gl_val, abs_of_nonpos (by norm_num)]; norm_num
  have ht : |val (tF b x)| ≤ 1 / 50 := by
    have t1 := abs_le_of_sub et
    have t2 := abs_add_le (cinR (val x)) (wv 0xbc56cb90701fbfab)
    norm_num at t1 t2 hgl ⊢; linarith only [t1, t2, hgl, c0]
  have hh : |val (lnPair b W x).1| ≤ 711 := by
    have t1 := abs_le_of_sub p
    have t2 := abs_sub (val (lnPair b W x).1 + val (lnPair b W x).2) (val (lnPair b W x).2)
    rw [add_sub_cancel_right] at t2
    rw [hL] at t1
    norm_num at t1 t2 pd ⊢; linarith only [t1, t2, pd, l2]
  have vg1 : |val (d64 wGh)| ≤ 1 := by rw [vg, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨f, w, vw, ew⟩ := pairSum_spec g1 g2 fg ft (by norm_num at hh vg1 ⊢; linarith only [hh, vg1])
    (by norm_num at pd ht ⊢; linarith only [pd, l2, ht])
  have hSS := abs_add_le (val (lnPair b W x).1) (val (d64 wGh))
  refine ⟨f, ?_⟩
  unfold nearF
  rw [vw]
  set ℓ := Real.log (val x)
  set t := val (tF b x)
  set rh := val (lnPair b W x).1
  set d := val (lnPair b W x).2
  have cn := c_near
  generalize wv 0xbc56cb90701fbfab = gl at *
  rw [← vg] at cn
  have cn1 := abs_le.1 cn
  have hv : |cinR (val x) + ℓ - cR| = -(cinR (val x) + ℓ - cR) ∧ -ℓ * (38 / 100) ≤ -(cinR (val x) + ℓ - cR) ∧ 1 / 2 ≤ -(cinR (val x) + ℓ - cR) := by
    have b2 := abs_le.1 hgl
    rw [vg] at cn1
    have k : -ℓ * (38 / 100) ≤ -(cinR (val x) + ℓ - cR) ∧ 1 / 2 ≤ -(cinR (val x) + ℓ - cR) := by
      norm_num at cn1 b2 ⊢; constructor <;> linarith only [cn1.1, cn1.2, c1, b2.1, b2.2, l1]
    exact ⟨abs_of_nonpos (by linarith only [k.2]), k⟩
  refine last (L := -ℓ) (by rw [hv.1]; exact hv.2.1) (by rw [hv.1]; exact hv.2.2) ?_
  rw [show w - (cinR (val x) + ℓ - cR) = (w - (rh + d + val (d64 wGh) + t)) + (rh + d - ℓ) + (t - (cinR (val x) + gl)) +
    (val (d64 wGh) + gl + cR) by ring]
  have t1 := abs_add_le ((w - (rh + d + val (d64 wGh) + t)) + (rh + d - ℓ) + (t - (cinR (val x) + gl))) (val (d64 wGh) + gl + cR)
  have t2 := abs_add_le ((w - (rh + d + val (d64 wGh) + t)) + (rh + d - ℓ)) (t - (cinR (val x) + gl))
  have t3 := abs_add_le (w - (rh + d + val (d64 wGh) + t)) (rh + d - ℓ)
  norm_num at t1 t2 t3 cn et p ew pd ht hSS hh vg1 ⊢
  linarith only [t1, t2, t3, cn, et, p, ew, pd, ht, hSS, hh, vg1, l1]

end Mathri.Special.Chi.F64
