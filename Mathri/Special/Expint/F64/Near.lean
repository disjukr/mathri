/-
The binary64 `expint` for `0 < |x| < 1/4` (docs/expint.md):

    Ei(x) = γ + log|x| + x + x²·q(x),  q(x) = 1/4 + x/18 + x²/96 + …

(`nearF`, `near_spec`), with the pair of `Mathri.Special.F64.lnPair` for the logarithm; `E₁(x)` is `-Ei(-x)`. A
subnormal `x` is scaled by `2^54` first (`subF`, `sub_spec`).
-/
module

public import Mathri.Special.Expint.Real
public import Mathri.Special.F64.LnPair
public import Mathri.Special.F64.PairSum
public import Mathri.Erf.F64.Row.Ker
import Mathri.Special.Expint.F64.Cert.Ser
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.Real.ListPoly
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `γₗ + x²·q(x)`: the coefficients are `1/(k·k!)`, rounded, from `k = 2` on. -/
def tOps : List SL.Op := sl% [x] {
  x2 := x * x;
  x4 := x2 * x2;
  p0 := fma(x, 0x3fac71c71c71c71c, 0x3fd0000000000000);
  p1 := fma(x, 0x3f5b4e81b4e81b4f, 0x3f85555555555555);
  p2 := fma(x, 0x3efdb8b6f9266dd5, 0x3f2e573ac901e574);
  p3 := fma(x, 0x3e948c5892f7cd83, 0x3eca01a01a01a01a);
  p4 := fma(x, 0x3e2390327a26bdbd, 0x3e5d96e5f25a9894);
  b0 := fma(x2, p1, p0);
  b1 := fma(x2, p3, p2);
  b2 := fma(x2, 0x3de7e9213ff67620, p4);
  c1 := fma(x4, b2, b1);
  q := fma(x4, c1, b0);
  t := fma(x2, q, 0xbc56cb90701fbfab); }

/-- The same without FMA. -/
def tOpsN : List SL.Op := sl% [x] {
  x2 := x * x;
  x4 := x2 * x2;
  m0 := x * 0x3fac71c71c71c71c;
  p0 := m0 + 0x3fd0000000000000;
  m1 := x * 0x3f5b4e81b4e81b4f;
  p1 := m1 + 0x3f85555555555555;
  m2 := x * 0x3efdb8b6f9266dd5;
  p2 := m2 + 0x3f2e573ac901e574;
  m3 := x * 0x3e948c5892f7cd83;
  p3 := m3 + 0x3eca01a01a01a01a;
  m4 := x * 0x3e2390327a26bdbd;
  p4 := m4 + 0x3e5d96e5f25a9894;
  n0 := x2 * p1;
  b0 := n0 + p0;
  n1 := x2 * p3;
  b1 := n1 + p2;
  n2 := x2 * 0x3de7e9213ff67620;
  b2 := n2 + p4;
  o1 := x4 * b2;
  c1 := o1 + b1;
  o2 := x4 * c1;
  q := o2 + b0;
  o3 := x2 * q;
  t := o3 + 0xbc56cb90701fbfab; }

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
  x * x * (x * x) * (x * x * (x * x) * (x * x * wv 0x3de7e9213ff67620 + (x * wv 0x3e2390327a26bdbd + wv 0x3e5d96e5f25a9894)) +
    (x * x * (x * wv 0x3e948c5892f7cd83 + wv 0x3eca01a01a01a01a) + (x * wv 0x3efdb8b6f9266dd5 + wv 0x3f2e573ac901e574))) +
  (x * x * (x * wv 0x3f5b4e81b4e81b4f + wv 0x3f85555555555555) + (x * wv 0x3fac71c71c71c71c + wv 0x3fd0000000000000))

private theorem ideal (x : Binary64) (X : ℝ) :
    (SL.irun tOps [x] [X]).getD 0 0 = X * X * qW X + wv 0xbc56cb90701fbfab := rfl

private theorem idealN (x : Binary64) (X : ℝ) :
    (SL.irun tOpsN [x] [X]).getD 0 0 = X * X * qW X + wv 0xbc56cb90701fbfab := rfl

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2

/-- The series of `∫₀ˣ (e^t - 1)/t dt`. -/
private theorem bin_near {x : ℝ} (hx : |x| ≤ 1 / 4) :
    |binR x - ∑ k ∈ Finset.range 13, (binC k : ℝ) * x ^ (k + 1)| ≤ 1 / 2 ^ 63 := by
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
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have := abs_bin_sub_le (n := 13) (.inl rfl) he h0 hx
    rw [one_mul] at this
    exact this.trans (by linarith only [hx])
  · rw [abs_of_nonpos h0] at hx
    have := abs_bin_sub_le (n := 13) (.inr rfl) he (neg_nonneg.2 h0) hx
    rw [neg_one_mul, neg_neg] at this
    exact this.trans (by linarith only [hx])

/-- `x + x²·q(x)` against it. -/
private theorem q_near {x : ℝ} (hx : |x| ≤ 1 / 4) : |x + x * x * qW x - binR x| ≤ 1 / 2 ^ 61 := by
  have hs := bin_near hx
  have hx' : |x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hx
  have h := Mathri.Real.abs_pv_le hx' [0, 0, 1 / 4 - 1 / 4, 2001599834386887 / 36028797018963968 - 1 / 18, 6004799503160661 / 576460752303423488 - 1 / 96, 7686143364045647 / 4611686018427387904 - 1 / 600, 2135039823346013 / 9223372036854775808 - 1 / 4320, 8365870328212949 / 295147905179352825856 - 1 / 35280, 3660068268593165 / 1180591620717411303424 - 1 / 322560, 5783811584937347 / 18889465931478580854784 - 1 / 3265920, 2082172170577445 / 75557863725914323419136 - 1 / 36288000, 5506571029626301 / 2417851639229258349412352 - 1 / 439084800, 210320421270449 / 1208925819614629174706176 - 1 / 5748019200, -(1 / 80951270400)]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (3 / 2 ^ 63 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  rw [show x + x * x * qW x - binR x = (x + x * x * qW x - ∑ k ∈ Finset.range 13, (binC k : ℝ) * x ^ (k + 1)) -
    (binR x - ∑ k ∈ Finset.range 13, (binC k : ℝ) * x ^ (k + 1)) by ring]
  refine (abs_sub _ _).trans ?_
  have h3 : |x + x * x * qW x - ∑ k ∈ Finset.range 13, (binC k : ℝ) * x ^ (k + 1)| ≤ 3 / 2 ^ 63 := by
    unfold qW
    rw [wv_of (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel),
    wv_of (w := 0x3fac71c71c71c71c) (q := 2001599834386887 / 36028797018963968) (by decide +kernel),
    wv_of (w := 0x3f85555555555555) (q := 6004799503160661 / 576460752303423488) (by decide +kernel),
    wv_of (w := 0x3f5b4e81b4e81b4f) (q := 7686143364045647 / 4611686018427387904) (by decide +kernel),
    wv_of (w := 0x3f2e573ac901e574) (q := 2135039823346013 / 9223372036854775808) (by decide +kernel),
    wv_of (w := 0x3efdb8b6f9266dd5) (q := 8365870328212949 / 295147905179352825856) (by decide +kernel),
    wv_of (w := 0x3eca01a01a01a01a) (q := 3660068268593165 / 1180591620717411303424) (by decide +kernel),
    wv_of (w := 0x3e948c5892f7cd83) (q := 5783811584937347 / 18889465931478580854784) (by decide +kernel),
    wv_of (w := 0x3e5d96e5f25a9894) (q := 2082172170577445 / 75557863725914323419136) (by decide +kernel),
    wv_of (w := 0x3e2390327a26bdbd) (q := 5506571029626301 / 2417851639229258349412352) (by decide +kernel),
    wv_of (w := 0x3de7e9213ff67620) (q := 210320421270449 / 1208925819614629174706176) (by decide +kernel)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, binC, Nat.factorial]
    push_cast at h2 ⊢
    refine le_of_eq_of_le ?_ h2
    congr 1; ring
  linarith only [h3, hs]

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
private theorem tF_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 1 / 4) :
    Fin64 (tF b x) ∧ |val x + val (tF b x) - (binR (val x) + wv 0xbc56cb90701fbfab)| ≤ 31 / 2 ^ 61 := by
  have q := q_near hx
  have key : ∀ t : ℝ, |t - (val x * val x * qW (val x) + wv 0xbc56cb90701fbfab)| ≤ 15 / 2 ^ 60 →
      |val x + t - (binR (val x) + wv 0xbc56cb90701fbfab)| ≤ 31 / 2 ^ 61 := by
    intro t ht
    rw [show val x + t - (binR (val x) + wv 0xbc56cb90701fbfab) = (t - (val x * val x * qW (val x) + wv 0xbc56cb90701fbfab)) +
      (val x + val x * val x * qW (val x) - binR (val x)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ht, q]
  cases b
  · obtain ⟨f, e⟩ := t_run tOK_all.2 fx hx
    rw [idealN] at e; exact ⟨f, key _ e⟩
  · obtain ⟨f, e⟩ := t_run tOK_all.1 fx hx
    rw [ideal] at e; exact ⟨f, key _ e⟩

/-! ## The sum -/

/-- `γ`, and `γ - 54·log 2`, as pairs. -/
def wGh : ℕ := 0x3fe2788cfc6fb619
def wSh : ℕ := 0xc0426d2653316209
def wSl : ℕ := 0xbcec52f8893451fa

/-- `γ + log a + x + x²·q(x)`, `a = |x|`. -/
def nearF (b : Bool) (W : L64Words) (a x : Binary64) : Binary64 :=
  pairSum (lnPair b W a).1 (lnPair b W a).2 (t2s (d64 wGh) x).1 ((t2s (d64 wGh) x).2 + tF b x)

/-- `γ + log a`, `a` subnormal. -/
def subF (b : Bool) (W : L64Words) (a : Binary64) : Binary64 :=
  pairSum (lnPair b W (a * d64 0x4350000000000000)).1 (lnPair b W (a * d64 0x4350000000000000)).2 (d64 wSh) (d64 wSl)

/-- `nearF`, on `[x, a, …]`. -/
def nearIR (b : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Ei(x) = gamma + log|x| + x + x^2*(1/4 + x/18 + ...); S2 + e = gamma + x exactly.") <|
  .let_ "t" (tIR b) <|
  .let_ "la" (v# 2) <|
  .unpack (names := ["rh", "d"]) (lnPairIR b W) <|
  -- [d, rh, la, t, x, a, …]
  .let_ "g" (.f64 wGh) <|
  .let_ "S2" (.add64 (v# 0) (v# 5)) <|
  .let_ "B" (.sub64 (v# 0) (v# 1)) <|
  .let_ "e" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 7) (v# 0))) <|
  -- [e, B, S2, g, d, rh, la, t, x, a, …]
  .let_ "L2" (.add64 (v# 0) (v# 7)) <|
  pairSumIR (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) (.succ (.succ (.succ (.succ (.succ .zero)))))
    (.succ (.succ (.succ .zero))) .zero

/-- `subF`, on `[a, …]`. -/
def subIR (b : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "A subnormal x: gamma + log|x| = log(2^54*|x|) + (gamma - 54*log(2)).") <|
  .let_ "la" (.mul64 (v# 0) (.f64 0x4350000000000000)) <|
  .unpack (names := ["rh", "d"]) (lnPairIR b W) <|
  .let_ "gh" (.f64 wSh) <| .let_ "gl" (.f64 wSl) <|
  -- [gl, gh, d, rh, …]
  pairSumIR (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero

theorem nearIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) {Γ : List Ty} (a x : Binary64) (ρ : Env Γ) :
    (nearIR b W).evalP pool (.cons x (.cons a ρ)) = nearF b W a x := by
  simp only [nearIR, nearF, t2s, Exp.evalP, tIR_eval, lnPairIR_eval, pairSumIR_eval, Env.pushT, List.reverseAux, Env.get]

theorem subIR_eval (b : Bool) (W : L64Words) (pool : ℕ → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (subIR b W).evalP pool (.cons a ρ) = subF b W a := by
  simp only [subIR, subF, Exp.evalP, lnPairIR_eval, pairSumIR_eval, Env.pushT, List.reverseAux, Env.get]

/-- The constant. -/
private theorem c_near : |5199096506725913 / 9007199254740992 + wv 0xbc56cb90701fbfab + cR| ≤ 1 / 2 ^ 100 := by
  have h := Cert.Ser.hC
  rw [gl_val]
  have k : |(5199096506725913 / 9007199254740992 + -6416270704492459 / 1298074214633706907132624082305024 : ℚ) + Cert.Ser.C / 2 ^ 384| ≤
      1 / 2 ^ 101 := by decide +kernel
  have k := (Rat.cast_le (K := ℝ)).2 k
  push_cast at k h
  have := abs_add_le (5199096506725913 / 9007199254740992 + -6416270704492459 / 1298074214633706907132624082305024 + (Cert.Ser.C : ℝ) / 2 ^ 384)
    (cR - (Cert.Ser.C : ℝ) / 2 ^ 384)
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

/-- **`Ei` near `0`.** -/
theorem near_spec (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x)
    (h0 : 2 ^ (-1022 : ℤ) ≤ val a) (h1 : val a ≤ 1 / 4) (hx : |val x| = val a) :
    Fin64 (nearF b W a x) ∧ |val (nearF b W a x) - (binR (val x) + Real.log (val a) - cR)| ≤ ulp (binR (val x) + Real.log (val a) - cR) := by
  have a0 : 0 < val a := (two_zpow_pos _).trans_le h0
  have l1 := log_neg a0 h1
  have l2 := log_small h0 h1
  have hL : |Real.log (val a)| = -Real.log (val a) := abs_of_nonpos (by linarith only [l1])
  rw [hL] at l2
  obtain ⟨g1, g2, p, pd⟩ := lnPair_spec b hI fa h0 (by rw [hL]; norm_num at l1 ⊢; linarith only [l1])
  rw [hL] at p pd
  have hx4 : |val x| ≤ 1 / 4 := by rw [hx]; exact h1
  obtain ⟨ft, et⟩ := tF_spec b fx hx4
  obtain ⟨fg, vg⟩ := of_decodes (w := wGh) (q := 5199096506725913 / 9007199254740992) (by decide +kernel)
  have vg : val (d64 wGh) = 5199096506725913 / 9007199254740992 := by rw [show d64 wGh = ExecFloat.Binary.ofNatBits wGh from rfl, vg]; push_cast; ring
  have big : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  obtain ⟨fS, fE, vS, vE⟩ := t2s_spec fg fx (by rw [vg]; refine le_trans ?_ big; norm_num) (hx4.trans ((by norm_num : (1 : ℝ) / 4 ≤ 1).trans big))
  have eS := rn_err (val (d64 wGh) + val x)
  rw [← vS] at eS
  obtain ⟨x1, x2⟩ := abs_le.1 hx4
  have hgx : |val (d64 wGh) + val x| ≤ 7 / 8 := by rw [vg, abs_le]; constructor <;> linarith only [x1, x2]
  have hE : |val (t2s (d64 wGh) x).2| ≤ 1 / 2 ^ 53 := by
    rw [show val (t2s (d64 wGh) x).2 = -(val (t2s (d64 wGh) x).1 - (val (d64 wGh) + val x)) by linarith only [vE], abs_neg]
    norm_num at eS hgx ⊢; linarith only [eS, hgx]
  have hbin : |binR (val x) - val x| ≤ 1 / 50 := by
    have := bin_near hx4
    have e2 : |∑ k ∈ Finset.range 13, (binC k : ℝ) * val x ^ (k + 1) - val x| ≤ 9 / 500 := by
      have hx' : |val x| ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hx4
      have h := Mathri.Real.abs_pv_le hx' [0, 0, 1 / 4, 1 / 18, 1 / 96, 1 / 600, 1 / 4320, 1 / 35280, 1 / 322560, 1 / 3265920, 1 / 36288000, 1 / 439084800, 1 / 5748019200, 1 / 80951270400]
      have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (9 / 500 : ℚ) by decide +kernel))
      simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, binC, Nat.factorial]
      push_cast at h2 ⊢
      refine le_of_eq_of_le ?_ h2
      congr 1; ring
    have t := abs_add_le (binR (val x) - ∑ k ∈ Finset.range 13, (binC k : ℝ) * val x ^ (k + 1)) (∑ k ∈ Finset.range 13, (binC k : ℝ) * val x ^ (k + 1) - val x)
    rw [sub_add_sub_cancel] at t
    norm_num at t this e2 ⊢; linarith only [t, this, e2]
  have hgl : |wv 0xbc56cb90701fbfab| ≤ 1 / 2 ^ 55 := by rw [gl_val, abs_of_nonpos (by norm_num)]; norm_num
  have ht : |val (tF b x)| ≤ 1 / 40 := by
    have t1 := abs_add_le (val x + val (tF b x) - (binR (val x) + wv 0xbc56cb90701fbfab)) (binR (val x) - val x + wv 0xbc56cb90701fbfab)
    have t2 := abs_add_le (binR (val x) - val x) (wv 0xbc56cb90701fbfab)
    rw [show val x + val (tF b x) - (binR (val x) + wv 0xbc56cb90701fbfab) + (binR (val x) - val x + wv 0xbc56cb90701fbfab) = val (tF b x) by ring] at t1
    norm_num at t1 t2 et hbin hgl ⊢; linarith only [t1, t2, et, hbin, hgl]
  have hEt := abs_add_le (val (t2s (d64 wGh) x).2) (val (tF b x))
  obtain ⟨fL, vL⟩ := add_ok fE ft (by norm_num at hEt hE ht ⊢; linarith only [hEt, hE, ht])
  have eL := rn_err (val (t2s (d64 wGh) x).2 + val (tF b x))
  rw [← vL] at eL
  have hL2 := abs_le_of_sub eL
  have hS := abs_le_of_sub eS
  have hh : |val (lnPair b W a).1| ≤ 711 := by
    have t1 := abs_le_of_sub p
    have t2 := abs_sub (val (lnPair b W a).1 + val (lnPair b W a).2) (val (lnPair b W a).2)
    rw [add_sub_cancel_right] at t2
    rw [hL] at t1
    norm_num at t1 t2 pd ⊢; linarith only [t1, t2, pd, l2]
  obtain ⟨f, w, vw, ew⟩ := pairSum_spec g1 g2 fS fL (by norm_num at hh hS hgx ⊢; linarith only [hh, hS, hgx])
    (by norm_num at pd hL2 hEt hE ht ⊢; linarith only [pd, l2, hL2, hEt, hE, ht])
  have hSS := abs_add_le (val (lnPair b W a).1) (val (t2s (d64 wGh) x).1)
  refine ⟨f, ?_⟩
  unfold nearF
  rw [vw]
  set ℓ := Real.log (val a)
  set S := val (t2s (d64 wGh) x).1
  set E := val (t2s (d64 wGh) x).2
  set t := val (tF b x)
  set L2 := val ((t2s (d64 wGh) x).2 + tF b x)
  set rh := val (lnPair b W a).1
  set d := val (lnPair b W a).2
  have cn := c_near
  generalize wv 0xbc56cb90701fbfab = gl at *
  rw [← vg] at cn
  have cn1 := abs_le.1 cn
  have hv : |binR (val x) + ℓ - cR| = -(binR (val x) + ℓ - cR) ∧ -ℓ * (38 / 100) ≤ -(binR (val x) + ℓ - cR) ∧ 1 / 2 ≤ -(binR (val x) + ℓ - cR) := by
    have b1 := abs_le.1 hbin
    have b2 := abs_le.1 hgl
    rw [vg] at cn1
    have k : -ℓ * (38 / 100) ≤ -(binR (val x) + ℓ - cR) ∧ 1 / 2 ≤ -(binR (val x) + ℓ - cR) := by
      norm_num at cn1 b2 ⊢; constructor <;> linarith only [cn1.1, cn1.2, b1.2, b2.2, x2, l1]
    exact ⟨abs_of_nonpos (by linarith only [k.2]), k⟩
  refine last (L := -ℓ) (by rw [hv.1]; exact hv.2.1) (by rw [hv.1]; exact hv.2.2) ?_
  rw [show w - (binR (val x) + ℓ - cR) = (w - (rh + d + S + L2)) + (rh + d - ℓ) + (L2 - (E + t)) + (val x + t - (binR (val x) + gl)) +
    (val (d64 wGh) + gl + cR) by linarith only [vE]]
  have t1 := abs_add_le ((w - (rh + d + S + L2)) + (rh + d - ℓ) + (L2 - (E + t)) + (val x + t - (binR (val x) + gl)))
    (val (d64 wGh) + gl + cR)
  have t2 := abs_add_le ((w - (rh + d + S + L2)) + (rh + d - ℓ) + (L2 - (E + t))) (val x + t - (binR (val x) + gl))
  have t3 := abs_add_le ((w - (rh + d + S + L2)) + (rh + d - ℓ)) (L2 - (E + t))
  have t4 := abs_add_le (w - (rh + d + S + L2)) (rh + d - ℓ)
  norm_num at t1 t2 t3 t4 cn et eL p ew pd hL2 hEt hE ht hSS hh hS hgx ⊢
  linarith only [t1, t2, t3, t4, cn, et, eL, p, ew, pd, hL2, hEt, hE, ht, hSS, hh, hS, hgx, l1]

end Mathri.Special.Expint.F64
