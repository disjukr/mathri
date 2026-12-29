/-
The asymptotic series of the binary64 `trigamma`, `16 ≤ a ≤ 2^60`, with FMA (`b`) or without:

    ψ₁(a) = 1/a + 1/(2a²) + 1/(6a³) - 1/(30a⁵) + …  =  q + t,   t = q²·(1/2 + q·P(q²)) + q·e,

`q = RN(1/a)`, `e = 1 - q·a` (`bigF`, `bigF_spec`). `Mathri.IR.SL` bounds the rounding errors of `t`, relative to `1/a`, by
computation.
-/
module

public import Mathri.Special.Trigamma.Ser
public import Mathri.Special.F64.InvPair
public import Mathri.IR.SL.Sound
public import Mathri.Erf.F64.Row.Ker
import Mathri.F64.Exact
import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.Trigamma.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `t`: the coefficients are the Bernoulli numbers `B_2, …, B_16`, rounded. -/
def serOps : List SL.Op := sl% [q, e] {
  w := q * q;
  w2 := w * w;
  w4 := w2 * w2;
  a3 := fma(w, 0xc01c5e5e5e5e5e5e, 0x3ff2aaaaaaaaaaab);
  a2 := fma(w, 0xbfd0330330330330, 0x3fb364d9364d9365);
  a1 := fma(w, 0xbfa1111111111111, 0x3f98618618618618);
  a0 := fma(w, 0xbfa1111111111111, 0x3fc5555555555555);
  b1 := fma(w2, a3, a2);
  b0 := fma(w2, a1, a0);
  p := fma(w4, b1, b0);
  h := fma(q, p, 0x3fe0000000000000);
  qe := q * e;
  t := fma(w, h, qe); }

/-- The same without FMA. -/
def serOpsN : List SL.Op := sl% [q, e] {
  w := q * q;
  w2 := w * w;
  w4 := w2 * w2;
  m3 := w * 0xc01c5e5e5e5e5e5e;
  a3 := m3 + 0x3ff2aaaaaaaaaaab;
  m2 := w * 0xbfd0330330330330;
  a2 := m2 + 0x3fb364d9364d9365;
  m1 := w * 0xbfa1111111111111;
  a1 := m1 + 0x3f98618618618618;
  m0 := w * 0xbfa1111111111111;
  a0 := m0 + 0x3fc5555555555555;
  n1 := w2 * a3;
  b1 := n1 + a2;
  n0 := w2 * a1;
  b0 := n0 + a0;
  n4 := w4 * b1;
  p := n4 + b0;
  qp := q * p;
  h := qp + 0x3fe0000000000000;
  qe := q * e;
  wh := w * h;
  t := wh + qe; }

/-- `t`. -/
def serF (b : Bool) (e q : Binary64) : Binary64 := (SL.run (if b then serOps else serOpsN) [e, q]).getD 0 (SL.word 0)

/-- `ψ₁(a)`. -/
def bigF (b : Bool) (a : Binary64) : Binary64 :=
  let q := d64 w1P / a
  q + serF b (resP b q a) q

/-- `t`, on `[e, q, …]`. -/
def serIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  if b then SL.compile (Γ := Γ) serOps 2 (SL.varIR (SL.after serOps 2) 0)
  else SL.compile (Γ := Γ) serOpsN 2 (SL.varIR (SL.after serOpsN 2) 0)

theorem serIR_eval (b : Bool) {Γ : List Ty} (pool : ℕ → Binary32) (e q : Binary64) (ρ : Env Γ) :
    (serIR b).evalP pool (.cons e (.cons q ρ)) = serF b e q := by
  cases b
  · exact (SL.compile_eval pool serOpsN 2 _ (Γ := Γ) (.cons e (.cons q ρ))).trans (SL.varIR_run pool serOpsN 2 0 _)
  · exact (SL.compile_eval pool serOps 2 _ (Γ := Γ) (.cons e (.cons q ρ))).trans (SL.varIR_run pool serOps 2 0 _)

/-- `bigF`. -/
def bigIR (b : Bool) {Γ : List Ty} (a : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "x >= 16: with q = 1/x, psi1(x) = q + q^2/2 + q^3*(1/6 - q^2/30 + q^4/42 - ...); e = 1 - q*x.") <|
  .let_ "q" (.div64 (.f64 w1P) (.var a)) <|
  .let_ "e" (resPIR b a) <|
  .let_ "t" (serIR b) <|
  .add64 (v# 2) (v# 0)

theorem bigIR_eval (b : Bool) {Γ : List Ty} (a : Var Γ .f64) (ρ : Env Γ) :
    (bigIR b a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = bigF b (ρ.get a) := by
  simp only [bigIR, bigF, Exp.evalP, resPIR_eval, serIR_eval, Env.get]

/-- The polynomial of the words. -/
noncomputable def serW (w : ℝ) : ℝ :=
  w * w * (w * w) * (w * w * (w * wv 0xc01c5e5e5e5e5e5e + wv 0x3ff2aaaaaaaaaaab) + (w * wv 0xbfd0330330330330 + wv 0x3fb364d9364d9365)) +
  (w * w * (w * wv 0xbfa1111111111111 + wv 0x3f98618618618618) + (w * wv 0xbfa1111111111111 + wv 0x3fc5555555555555))

private theorem ser_ideal (e q : Binary64) (E Q : ℝ) :
    (SL.irun serOps [e, q] [E, Q]).getD 0 0 = Q * Q * (Q * serW (Q * Q) + wv 0x3fe0000000000000) + Q * E := rfl

private theorem serN_ideal (e q : Binary64) (E Q : ℝ) :
    (SL.irun serOpsN [e, q] [E, Q]).getD 0 0 = Q * Q * (Q * serW (Q * Q) + wv 0x3fe0000000000000) + Q * E := rfl

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2

private theorem serW_near {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 256) : |serW w - serR w| ≤ 1 / 2 ^ 54 := by
  unfold serW serR
  rw [wv_of (w := 0x3fc5555555555555) (q := 6004799503160661/36028797018963968) (by decide +kernel),
    wv_of (w := 0xbfa1111111111111) (q := -4803839602528529/144115188075855872) (by decide +kernel),
    wv_of (w := 0x3f98618618618618) (q := 857828500451523/36028797018963968) (by decide +kernel),
    wv_of (w := 0x3fb364d9364d9365) (q := 5458908639236965/72057594037927936) (by decide +kernel),
    wv_of (w := 0xbfd0330330330330) (q := -284980525871155/1125899906842624) (by decide +kernel),
    wv_of (w := 0x3ff2aaaaaaaaaaab) (q := 5254199565265579/4503599627370496) (by decide +kernel),
    wv_of (w := 0xc01c5e5e5e5e5e5e) (q := -3992529375538991/562949953421312) (by decide +kernel)]
  have hw : |w| ≤ ((1 / 256 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [6004799503160661/36028797018963968 - 1/6,
    -4803839602528529/144115188075855872 + 1/30,
    857828500451523/36028797018963968 - 1/42,
    -4803839602528529/144115188075855872 + 1/30,
    5458908639236965/72057594037927936 - 5/66,
    -284980525871155/1125899906842624 + 691/2730,
    5254199565265579/4503599627370496 - 7/6,
    -3992529375538991/562949953421312 + 3617/510]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 54 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2 ⊢
  refine le_of_eq_of_le ?_ h2
  congr 1; ring

/-- `ρ = 1/a`, from `2^-60` to `1/16`. -/
def cfgB : SL.Cfg := ⟨2 ^ 252, 60⟩

/-- The bounds of `q ≈ 1/a` and of `e`. -/
def avQ : SL.AV := ⟨2 ^ 256, 0, 2 ^ 203 + 2 ^ 116, 1, 1074⟩
def avE : SL.AV := ⟨9 * 2 ^ 200, 0, 2 ^ 155, 0, 1074⟩

/-- The check: the error of `t` is below `2^-55/a`. -/
def serOK (ops : List SL.Op) : Bool :=
  match SL.absRun cfgB ops [avE, avQ] with
  | some (t :: _) => decide (t.p = 1 ∧ t.e ≤ 2 ^ 201)
  | _ => false

private theorem serOK_all : serOK serOps = true ∧ serOK serOpsN = true := by decide +kernel

private theorem ser_run {ops : List SL.Op} (h : serOK ops = true) {e q : Binary64} {E Q : ℝ} (hc : cfgB.Ok Q)
    (gq : avQ.Good Q q Q) (ge : avE.Good Q e E) :
    Fin64 ((SL.run ops [e, q]).getD 0 (SL.word 0)) ∧
      |val ((SL.run ops [e, q]).getD 0 (SL.word 0)) - (SL.irun ops [e, q] [E, Q]).getD 0 0| ≤ Q / 2 ^ 55 := by
  unfold serOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i t rs hr
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  have g := SL.absRun_last hc (as := [avE, avQ]) (xs := [e, q]) (Xs := [E, Q]) ⟨ge, gq, trivial⟩ hr
  refine ⟨g.1, ?_⟩
  have := g.2.e
  rw [hp, pow_one, SL.S_eq] at this
  have he' : (t.e : ℝ) ≤ 2 ^ 201 := by exact_mod_cast he
  have h2 := this.trans (mul_le_mul_of_nonneg_right he' hc.nonneg)
  rw [← le_div_iff₀ (by positivity)] at h2
  exact h2.trans (le_of_eq (by rw [show (2 : ℝ) ^ 256 = 2 ^ 201 * 2 ^ 55 by norm_num]; field_simp))

/-- **The asymptotic series**: within an ulp of `ψ₁(a)`. -/
theorem bigF_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 16 ≤ val a) (h1 : val a ≤ 2 ^ 60) :
    Fin64 (bigF b a) ∧ |val (bigF b a) - psi1 (val a)| ≤ ulp (psi1 (val a)) := by
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨fq, eq, fe, ee, E1⟩ := resP_spec b fa (by linarith only [h0]) h1
  unfold bigF
  dsimp only
  set q := d64 w1P / a
  set e := resP b q a
  have hQa : 1 / val a * val a = 1 := by field_simp
  have hs := psi1_ser a0
  have Q0 : 0 < 1 / val a := by positivity
  have Q1 : 1 / val a ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h0
  have Q2 : 1 / 2 ^ 60 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  set Q := 1 / val a
  set E := 1 - val q * val a
  have hQE : val q + Q * E = Q := by
    rw [show Q * E = Q - val q * (Q * val a) by ring, hQa]; ring
  have hc : cfgB.Ok Q := by
    refine ⟨Q0.le, by linarith only [Q1], ?_, .inr ?_⟩
    · rw [SL.S_eq]; unfold cfgB; push_cast; linarith only [Q1]
    · unfold cfgB; rw [div_le_iff₀ (by positivity)] at Q2; exact Q2
  have gq : avQ.Good Q q Q := by
    refine ⟨fq, ?_, by simp [avQ, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
    · rw [SL.S_eq, abs_of_pos Q0]; unfold avQ; push_cast; linarith only
    · rw [SL.S_eq]; unfold avQ; push_cast; rw [pow_one]
      have := mul_le_mul_of_nonneg_right eq (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      linarith only [this, Q2]
  have ge : avE.Good Q e E := by
    refine ⟨fe, ?_, by simp [avE, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
    · rw [SL.S_eq]; unfold avE; push_cast; rw [pow_zero, mul_one]
      have := mul_le_mul_of_nonneg_right E1 (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      linarith only [this]
    · rw [SL.S_eq]; unfold avE; push_cast; rw [pow_zero, mul_one]
      have := mul_le_mul_of_nonneg_right ee (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      linarith only [this]
  have key : Fin64 (serF b e q) ∧ |val (serF b e q) - (Q * Q * (Q * serW (Q * Q) + 1 / 2) + Q * E)| ≤ Q / 2 ^ 55 := by
    have eh : wv 0x3fe0000000000000 = 1 / 2 := by
      rw [wv_of (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)]; norm_num
    cases b
    · obtain ⟨f, r⟩ := ser_run serOK_all.2 hc gq ge
      rw [serN_ideal, eh] at r; exact ⟨f, r⟩
    · obtain ⟨f, r⟩ := ser_run serOK_all.1 hc gq ge
      rw [ser_ideal, eh] at r; exact ⟨f, r⟩
  obtain ⟨ft, et⟩ := key
  set t := serF b e q
  -- against the series
  have W0 : 0 ≤ Q * Q := mul_nonneg Q0.le Q0.le
  have W1 : Q * Q ≤ 1 / 256 := (mul_le_mul Q1 Q1 Q0.le (by norm_num)).trans (by norm_num)
  have hW := serW_near W0 W1
  have c1 : |Q * (Q * Q) * serW (Q * Q) - Q * (Q * Q) * serR (Q * Q)| ≤ Q / 2 ^ 62 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg Q0.le W0)]
    have := mul_le_mul (mul_le_mul_of_nonneg_left W1 Q0.le) hW (abs_nonneg _) (by positivity)
    linarith only [this]
  have c2 : 15 * Q ^ 17 ≤ Q / 2 ^ 60 := by
    have h16 : Q ^ 16 ≤ 1 / 2 ^ 64 := (pow_le_pow_left₀ Q0.le Q1 16).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left h16 Q0.le
    rw [pow_succ Q 16]; linarith only [this, Q0]
  have hs' := abs_le.1 (hs.trans c2)
  have c1' := abs_le.1 c1
  have et' := abs_le.1 et
  have hd : |val q + val t - psi1 (val a)| ≤ Q / 2 ^ 55 * (17 / 16) := by
    have e1 : Q * Q * (Q * serW (Q * Q) + 1 / 2) = Q * (Q * Q) * serW (Q * Q) + Q * Q / 2 := by ring
    rw [abs_le]
    constructor <;> linarith only [hs'.1, hs'.2, c1'.1, c1'.2, et'.1, et'.2, hQE, e1, Q0]
  -- `ψ₁ ≥ Q`
  have hr : |serR (Q * Q)| ≤ 1 := by
    have hw : |Q * Q| ≤ ((1 / 256 : ℚ) : ℝ) := by rw [abs_of_nonneg W0]; push_cast; exact W1
    have h := Mathri.Real.abs_pv_le hw [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510]
    have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 : ℚ) by decide +kernel))
    simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
    push_cast at h2
    refine le_of_eq_of_le ?_ h2
    unfold serR; congr 1; ring
  have hr' := abs_le.1 hr
  have hV : Q ≤ psi1 (val a) := by
    have m0 := mul_nonneg Q0.le W0
    have m1 := mul_le_mul_of_nonneg_left hr'.1 m0
    have m2 := mul_le_mul_of_nonneg_right Q1 W0
    have m3 : 15 * Q ^ 17 ≤ Q * Q / 1024 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Q0.le Q1 15) W0
      rw [show Q ^ 17 = Q * Q * Q ^ 15 by ring]
      norm_num at this ⊢; linarith only [this, W0]
    linarith only [(abs_le.1 (hs.trans m3)).1, m0, m1, m2, W0]
  have hV0 : 0 < psi1 (val a) := lt_of_lt_of_le Q0 hV
  have hVu : psi1 (val a) ≤ 1 := by
    have m0 := mul_nonneg Q0.le W0
    have m1 := mul_le_mul_of_nonneg_left hr'.2 m0
    have m2 := mul_le_mul_of_nonneg_right Q1 W0
    linarith only [hs'.1, hs'.2, m0, m1, m2, Q1, W1]
  have hb := abs_le_of_sub hd
  rw [abs_of_pos hV0] at hb
  obtain ⟨f, v⟩ := add_ok fq ft (by linarith only [hb, hVu, Q1])
  refine ⟨f, ?_⟩
  rw [v]
  have hu := ulp_ge (psi1 (val a))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos hV0] at hu
  exact faithful (by linarith only [hd, hu, hV, Q0])

end Mathri.Special.Trigamma.F64
