/-
The asymptotic series of the binary64 `digamma`, `a ≥ 15`, with FMA (`b`) or without: `ψ(a)` for `a > 0`, or `ψ(1 + a)` (`n`), as

    rh + (d + t),  rh + d ≈ log a (`Mathri.Special.F64.lnPair`),  q = 1/a,  t = ∓q/2 - q²·(1/12 - q²/120 + … )

(`asyF`, `asy_spec`). `Mathri.IR.SL` bounds the rounding errors of `t` by computation.
-/
module

public import Mathri.Special.Digamma.Real
public import Mathri.Special.F64.LnPair
public import Mathri.Erf.F64.Row.Ker
import Mathri.Asinh.F64.Kernel
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.F64 Mathri.IR Mathri.Log2 Mathri.Special.F64 Mathri.Erf FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `t` from `hq = ∓q/2` and `q`: the coefficients are `B_2k/2k`, rounded. -/
def serOps : List SL.Op := sl% [q, hq] {
  w := q * q;
  w2 := w * w;
  w4 := w2 * w2;
  a3 := fma(w, 0xbfdc5e5e5e5e5e5e, 0x3fb5555555555555);
  a2 := fma(w, 0xbf95995995995996, 0x3f7f07c1f07c1f08);
  a1 := fma(w, 0xbf71111111111111, 0x3f70410410410410);
  a0 := fma(w, 0xbf81111111111111, 0x3fb5555555555555);
  b1 := fma(w2, a3, a2);
  b0 := fma(w2, a1, a0);
  p := fma(w4, b1, b0);
  t := fma(-w, p, hq); }

/-- The same without FMA. -/
def serOpsN : List SL.Op := sl% [q, hq] {
  w := q * q;
  w2 := w * w;
  w4 := w2 * w2;
  m3 := w * 0xbfdc5e5e5e5e5e5e;
  a3 := m3 + 0x3fb5555555555555;
  m2 := w * 0xbf95995995995996;
  a2 := m2 + 0x3f7f07c1f07c1f08;
  m1 := w * 0xbf71111111111111;
  a1 := m1 + 0x3f70410410410410;
  m0 := w * 0xbf81111111111111;
  a0 := m0 + 0x3fb5555555555555;
  n1 := w2 * a3;
  b1 := n1 + a2;
  n0 := w2 * a1;
  b0 := n0 + a0;
  n4 := w4 * b1;
  p := n4 + b0;
  mt := w * p;
  t := hq - mt; }

/-- `t`. -/
def serF (b : Bool) (hq q : Binary64) : Binary64 :=
  (SL.run (if b then serOps else serOpsN) [hq, q]).getD 0 (SL.word 0)

/-- The polynomial of the words. -/
noncomputable def serW (w : ℝ) : ℝ :=
  w * w * (w * w) * (w * w * (w * wv 0xbfdc5e5e5e5e5e5e + wv 0x3fb5555555555555) +
    (w * wv 0xbf95995995995996 + wv 0x3f7f07c1f07c1f08)) +
  (w * w * (w * wv 0xbf71111111111111 + wv 0x3f70410410410410) + (w * wv 0xbf81111111111111 + wv 0x3fb5555555555555))

private theorem ser_ideal (hq q : Binary64) (H Q : ℝ) :
    (SL.irun serOps [hq, q] [H, Q]).getD 0 0 = -(Q * Q) * serW (Q * Q) + H := rfl

private theorem serN_ideal (hq q : Binary64) (H Q : ℝ) :
    (SL.irun serOpsN [hq, q] [H, Q]).getD 0 0 = H - Q * Q * serW (Q * Q) := rfl

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2

private theorem serW_near {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 225) : |w * serW w - w * serR w| ≤ 1 / 2 ^ 64 := by
  unfold serW serR
  rw [wv_of (w := 0xbfdc5e5e5e5e5e5e) (q := -3992529375538991/9007199254740992) (by decide +kernel),
    wv_of (w := 0x3fb5555555555555) (q := 6004799503160661/72057594037927936) (by decide +kernel),
    wv_of (w := 0xbf95995995995996) (q := -3039792275958987/144115188075855872) (by decide +kernel),
    wv_of (w := 0x3f7f07c1f07c1f08) (q := 1091781727847393/144115188075855872) (by decide +kernel),
    wv_of (w := 0xbf71111111111111) (q := -4803839602528529/1152921504606846976) (by decide +kernel),
    wv_of (w := 0x3f70410410410410) (q := 285942833483841/72057594037927936) (by decide +kernel),
    wv_of (w := 0xbf81111111111111) (q := -4803839602528529/576460752303423488) (by decide +kernel)]
  have hw : |w| ≤ ((1 / 225 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [0, 6004799503160661/72057594037927936 - 1 / 12,
    -4803839602528529/576460752303423488 + 1 / 120, 285942833483841/72057594037927936 - 1 / 252,
    -4803839602528529/1152921504606846976 + 1 / 240, 1091781727847393/144115188075855872 - 1 / 132,
    -3039792275958987/144115188075855872 + 691 / 32760, 6004799503160661/72057594037927936 - 1 / 12,
    -3992529375538991/9007199254740992 + 3617 / 8160]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 64 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2 ⊢
  rw [show ∀ x y : ℝ, w * x - w * y = w * (x - y) from fun x y => by ring]
  refine le_of_eq_of_le ?_ h2
  congr 1; ring

/-- `ρ = 1`. -/
def cfg1 : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem cfg1_ok : cfg1.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg1; push_cast; norm_num, .inr (by simp [cfg1])⟩

/-- The bounds of `q ≈ 1/a` and `q/2`. -/
def avQ : SL.AV := ⟨2 ^ 256 / 15 + 1, 0, 2 ^ 203 / 15 + 2 ^ 57, 0, 1074⟩
def avH : SL.AV := ⟨2 ^ 256 / 30 + 1, 0, 2 ^ 203 / 30 + 2 ^ 59, 0, 1074⟩

/-- The check: the error of `t` is below `2^-56.8`. -/
def serOK (ops : List SL.Op) : Bool :=
  match SL.absRun cfg1 ops [avH, avQ] with
  | some (t :: _) => decide (t.p = 0 ∧ t.e ≤ 147 * 2 ^ 192)
  | _ => false

private theorem serOK_all : serOK serOps = true ∧ serOK serOpsN = true := by decide +kernel

private theorem ser_run {ops : List SL.Op} (h : serOK ops = true) {hq q : Binary64} {H Q : ℝ}
    (gq : avQ.Good 1 q Q) (gh : avH.Good 1 hq H) :
    Fin64 ((SL.run ops [hq, q]).getD 0 (SL.word 0)) ∧
      |val ((SL.run ops [hq, q]).getD 0 (SL.word 0)) - (SL.irun ops [hq, q] [H, Q]).getD 0 0| ≤ 147 / 2 ^ 64 := by
  unfold serOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i t rs hr
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  have g := SL.absRun_last cfg1_ok (as := [avH, avQ]) (xs := [hq, q]) (Xs := [H, Q]) ⟨gh, gq, trivial⟩ hr
  refine ⟨g.1, ?_⟩
  have := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at this
  have he' : (t.e : ℝ) ≤ 147 * 2 ^ 192 := by exact_mod_cast he
  have h2 := this.trans he'
  rw [← le_div_iff₀ (by positivity)] at h2
  exact h2.trans (le_of_eq (by norm_num))

/-- **The series**: `t` against `σ/(2a) - Q²·serR(Q²)`, `Q = 1/a`, `σ = ±1`. -/
theorem serF_spec (b : Bool) {q hq : Binary64} {Q σ : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1 / 15) (hσ : |σ| = 1)
    (fq : Fin64 q) (eq : |val q - Q| ≤ Q / 2 ^ 53 + 1 / 2 ^ 200) (fh : Fin64 hq) (eh : |val hq - σ * Q / 2| ≤ Q / 2 ^ 54 + 1 / 2 ^ 198) :
    Fin64 (serF b hq q) ∧ |val (serF b hq q) - (σ * Q / 2 - Q * Q * serR (Q * Q))| ≤ 148 / 2 ^ 64 := by
  have n1 : (2 : ℝ) ^ 256 / 15 ≤ ((2 ^ 256 / 15 + 1 : ℕ) : ℝ) := by norm_num
  have n2 : (2 : ℝ) ^ 203 / 15 + 2 ^ 56 ≤ ((2 ^ 203 / 15 + 2 ^ 57 : ℕ) : ℝ) := by norm_num
  have n3 : (2 : ℝ) ^ 256 / 30 ≤ ((2 ^ 256 / 30 + 1 : ℕ) : ℝ) := by norm_num
  have n4 : (2 : ℝ) ^ 203 / 30 + 2 ^ 58 ≤ ((2 ^ 203 / 30 + 2 ^ 59 : ℕ) : ℝ) := by norm_num
  have gq : avQ.Good 1 q Q := by
    refine ⟨fq, ?_, by simp [avQ, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
    · rw [SL.S_eq, one_pow, mul_one, abs_of_nonneg h0]
      refine le_trans ?_ n1
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 256 by positivity); linarith only [this]
    · rw [SL.S_eq, one_pow, mul_one]
      refine le_trans ?_ n2
      have := mul_le_mul_of_nonneg_right eq (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      norm_num at this h1 ⊢; linarith only [this, h1]
  have gh : avH.Good 1 hq (σ * Q / 2) := by
    refine ⟨fh, ?_, by simp [avH, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
    · rw [SL.S_eq, one_pow, mul_one, abs_div, abs_mul, hσ, abs_of_nonneg h0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine le_trans ?_ n3
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 256 by positivity); linarith only [this]
    · rw [SL.S_eq, one_pow, mul_one]
      refine le_trans ?_ n4
      have := mul_le_mul_of_nonneg_right eh (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      norm_num at this h1 ⊢; linarith only [this, h1]
  have hw0 : 0 ≤ Q * Q := mul_nonneg h0 h0
  have hw1 : Q * Q ≤ 1 / 225 := (mul_le_mul h1 h1 h0 (by norm_num)).trans (by norm_num)
  have hW := serW_near hw0 hw1
  have key : ∀ t : ℝ, |t - (σ * Q / 2 - Q * Q * serW (Q * Q))| ≤ 147 / 2 ^ 64 →
      |t - (σ * Q / 2 - Q * Q * serR (Q * Q))| ≤ 148 / 2 ^ 64 := by
    intro t ht
    rw [show t - (σ * Q / 2 - Q * Q * serR (Q * Q)) = (t - (σ * Q / 2 - Q * Q * serW (Q * Q))) -
      (Q * Q * serW (Q * Q) - Q * Q * serR (Q * Q)) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [ht, hW]
  cases b
  · obtain ⟨f, e⟩ := ser_run serOK_all.2 gq gh
    rw [serN_ideal] at e
    exact ⟨f, key _ e⟩
  · obtain ⟨f, e⟩ := ser_run serOK_all.1 gq gh
    rw [ser_ideal, show -(Q * Q) * serW (Q * Q) + σ * Q / 2 = σ * Q / 2 - Q * Q * serW (Q * Q) by ring] at e
    exact ⟨f, key _ e⟩

/-! ## The pair -/

/-- The words of `1`, `1/2` and `-1/2`. -/
def wOne : ℕ := 0x3ff0000000000000
def wHalf : ℕ := 0x3fe0000000000000
def wNHalf : ℕ := 0xbfe0000000000000

/-- `(rh, d + t)` of `ψ(1 + a)` (`n`) or `ψ(a)`. -/
def asyF (b n : Bool) (W : L64Words) (a : Binary64) : Binary64 × Binary64 :=
  let q := d64 wOne / a
  let r := lnPair b W a
  (r.1, r.2 + serF b (q * d64 (if n then wHalf else wNHalf)) q)

private theorem half_spec (n : Bool) : ∃ σ : ℝ, σ = (if n then 1 else -1) ∧ |σ| = 1 ∧
    Fin64 (d64 (if n then wHalf else wNHalf)) ∧ val (d64 (if n then wHalf else wNHalf)) = σ / 2 := by
  cases n
  · obtain ⟨f, v⟩ := of_decodes (w := wNHalf) (q := -1 / 2) (by decide +kernel)
    exact ⟨-1, rfl, by norm_num, f, by push_cast at v; exact v⟩
  · obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
    exact ⟨1, rfl, by norm_num, f, by push_cast at v; exact v⟩

/-- `t`, on `[hq, q, …]`. -/
def serIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  if b then SL.compile (Γ := Γ) serOps 2 (SL.varIR (SL.after serOps 2) 0)
  else SL.compile (Γ := Γ) serOpsN 2 (SL.varIR (SL.after serOpsN 2) 0)

theorem serIR_eval (b : Bool) {Γ : List Ty} (pool : ℕ → Binary32) (hq q : Binary64) (ρ : Env Γ) :
    (serIR b).evalP pool (.cons hq (.cons q ρ)) = serF b hq q := by
  cases b
  · exact (SL.compile_eval pool serOpsN 2 _ (Γ := Γ) (.cons hq (.cons q ρ))).trans (SL.varIR_run pool serOpsN 2 0 _)
  · exact (SL.compile_eval pool serOps 2 _ (Γ := Γ) (.cons hq (.cons q ρ))).trans (SL.varIR_run pool serOps 2 0 _)

/-- The pair, on `[h, a, …]`, `h = 1/2` for `n` and `-1/2` otherwise. -/
def asyIR (b : Bool) (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "q = 1/a: psi(a) or psi(1 + a) = log(a) -+ q/2 - q^2*(1/12 - q^2/120 + q^4/252 - ...).") <|
  .let_ "q" (.div64 (.f64 wOne) (v# 1)) <|
  .let_ "hq" (.mul64 (v# 0) (v# 1)) <|
  .let_ "t" (serIR b) <|
  .let_ "la" (v# 4) <|
  .unpack (names := ["rh", "d"]) (lnPairIR b W) <|
  .tcons (v# 1) (.tcons (.add64 (v# 0) (v# 3)) .tnil)

theorem asyIR_eval (b n : Bool) (W : L64Words) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (asyIR b W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (d64 (if n then wHalf else wNHalf)) (.cons a ρ)) =
      ((asyF b n W a).1, (asyF b n W a).2, ()) := by
  simp only [asyIR, Exp.evalP, Env.get, serIR_eval, lnPairIR_eval, Env.pushT, List.reverseAux]
  rfl

/-- The value the pair stands for, against `ψ`. -/
theorem asy_psi (n : Bool) {a : ℝ} (ha : 15 ≤ a) :
    |psi (if n then 1 + a else a) - (Real.log a + (if n then 1 else -1) * (1 / a) / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a)))| ≤
      1 / 2 ^ 62 := by
  have h := psi_big ha
  cases n
  · simp only [Bool.false_eq_true, ite_false]
    rwa [show Real.log a + -1 * (1 / a) / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a)) =
      Real.log a - 1 / a / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a)) by ring]
  · simp only [ite_true]
    rw [add_comm (1 : ℝ) a, psi_step (reg_pos (by linarith only [ha]))]
    rwa [show psi a + 1 / a - (Real.log a + 1 * (1 / a) / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a))) =
      psi a - (Real.log a - 1 / a / 2 - 1 / a * (1 / a) * serR (1 / a * (1 / a))) by ring]

private theorem asy_half {x y Q s : ℝ} (h1 : |x - s| ≤ Q / 2 ^ 54 + 1 / 2 ^ 201) (h2 : |y - x| ≤ 1 / 2 ^ 199) :
    |y - s| ≤ Q / 2 ^ 54 + 1 / 2 ^ 198 := by
  have := abs_add_le (y - x) (x - s)
  rw [sub_add_sub_cancel] at this
  linarith only [this, h1, h2]

theorem serR_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 225) : |w * serR w| ≤ 1 / 2500 := by
  have hw : |w| ≤ ((1 / 225 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [0, 1 / 12, -1 / 120, 1 / 252, -1 / 240, 1 / 132, -691 / 32760, 1 / 12, -3617 / 8160]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2500 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2
  refine le_of_eq_of_le ?_ h2
  unfold serR; congr 1; ring

theorem log_max {a : Binary64} (fa : Fin64 a) (ha : 15 ≤ val a) : Real.log (val a) ≤ 1074 := by
  have := Mathri.Asinh.abs_logb2_normal fa (le_trans (by norm_num) (show (1 : ℝ) ≤ val a by linarith only [ha]))
  have h2 : |Real.log (val a)| = |Real.logb 2 (val a)| * Real.log 2 := by
    rw [Mathri.Real.log_eq_logb2, abs_mul, abs_of_pos Mathri.Real.log2_pos]
  have h3 := le_abs_self (Real.log (val a))
  nlinarith only [this, h2, h3, Mathri.Real.log2_lt, Mathri.Real.log2_pos, abs_nonneg (Real.logb 2 (val a))]

/-- **The pair** against `ψ`, `ℓ = log a`. -/
theorem asy_spec (b n : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {a : Binary64} (fa : Fin64 a) (ha : 15 ≤ val a) :
    Fin64 (asyF b n W a).1 ∧ Fin64 (asyF b n W a).2 ∧
      |val (asyF b n W a).1 + val (asyF b n W a).2 - psi (if n then 1 + val a else val a)| ≤
        Real.log (val a) / 2 ^ 61 * (9 / 8) + 222 / 2 ^ 64 ∧
      |val (asyF b n W a).2| ≤ Real.log (val a) / 2 ^ 11 * (129 / 128) + 7 / 200 ∧ |val (asyF b n W a).1| ≤ 2 * Real.log (val a) := by
  have ha0 : 0 < val a := by linarith only [ha]
  have hℓ : 2 ≤ Real.log (val a) := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith only [this, Real.exp_pos 1, ha]
  have hℓ1 := log_max fa ha
  obtain ⟨g1, g2, p, pd⟩ := lnPair_spec b hI fa (le_trans (by norm_num) (show (1 : ℝ) ≤ val a by linarith only [ha]))
    (by rw [abs_of_pos (by linarith only [hℓ])]; exact le_trans (by norm_num) hℓ)
  rw [abs_of_pos (show 0 < Real.log (val a) by linarith only [hℓ])] at p pd
  obtain ⟨o1, o2⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at o2
  have hQ0 : 0 < 1 / val a := by positivity
  have hQ1 : 1 / val a ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) ha
  obtain ⟨fq, vq⟩ := div_ok (x := d64 wOne) o1 fa ha0.ne' (by
    rw [show val (d64 wOne) = 1 from o2, abs_of_pos hQ0]; linarith only [hQ1])
  rw [show val (d64 wOne) = 1 from o2] at vq
  have eq := rn_err (1 / val a)
  rw [← vq, abs_of_pos hQ0] at eq
  obtain ⟨σ, eσ, hσ, fσ, vσ⟩ := half_spec n
  have hqσ : |val (d64 wOne / a) * val (d64 (if n then wHalf else wNHalf))| = |val (d64 wOne / a)| / 2 := by
    rw [vσ, abs_mul, abs_div, hσ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hq1 := abs_le_of_sub eq
  rw [abs_of_pos hQ0] at hq1
  obtain ⟨fh, vh⟩ := mul_ok fq fσ (by rw [hqσ]; linarith only [hq1, hQ1])
  have eh : |val (d64 wOne / a * d64 (if n then wHalf else wNHalf)) -
      val (d64 wOne / a) * val (d64 (if n then wHalf else wNHalf))| ≤ 1 / 2 ^ 199 := by
    rcases le_or_gt ((2 : ℝ) ^ (-1000 : ℤ)) |val (d64 wOne / a)| with hb | hb
    · rw [vh, roundAt_of_onGrid ?_, sub_self, abs_zero]
      · positivity
      rw [vσ, eσ]
      have := onGrid_half (onGrid_val fq) hb
      cases n
      · simp only [Bool.false_eq_true, ite_false]
        rw [show ∀ x : ℝ, x * (-1 / 2) = -(x / 2) from fun x => by ring]; exact onGrid_neg this
      · simp only [ite_true]
        rw [show ∀ x : ℝ, x * (1 / 2) = x / 2 from fun x => by ring]; exact this
    · have := rn_err (val (d64 wOne / a) * val (d64 (if n then wHalf else wNHalf)))
      rw [← vh, hqσ] at this
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 200 := by norm_num
      linarith only [this, hb, h2]
  have hqh : |val (d64 wOne / a) * val (d64 (if n then wHalf else wNHalf)) - σ * (1 / val a) / 2| ≤
      1 / val a / 2 ^ 54 + 1 / 2 ^ 201 := by
    rw [vσ, show val (d64 wOne / a) * (σ / 2) - σ * (1 / val a) / 2 = σ / 2 * (val (d64 wOne / a) - 1 / val a) by ring,
      abs_mul, abs_div, hσ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [eq]
  have es := asy_half hqh eh
  obtain ⟨ft, et⟩ := serF_spec b hQ0.le hQ1 hσ fq eq fh es
  unfold asyF
  dsimp only
  set q := d64 wOne / a
  set hq := q * d64 (if n then wHalf else wNHalf)
  set t := serF b hq q
  have hP := asy_psi n ha
  rw [← eσ] at hP
  set A := psi (if n then 1 + val a else val a)
  set ℓ := Real.log (val a)
  set Y := 1 / val a * (1 / val a) * serR (1 / val a * (1 / val a))
  have hY : |Y| ≤ 1 / 2500 := by
    have hw0 : 0 ≤ 1 / val a * (1 / val a) := by positivity
    have hw1 : 1 / val a * (1 / val a) ≤ 1 / 225 := (mul_le_mul hQ1 hQ1 hQ0.le (by norm_num)).trans (by norm_num)
    exact serR_le hw0 hw1
  have hσQ : |σ * (1 / val a) / 2| ≤ 1 / 30 := by
    rw [abs_div, abs_mul, hσ, abs_of_pos hQ0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hQ1]
  have ht : |val t| ≤ 34 / 1000 := by
    have := abs_le_of_sub et
    have h2 := abs_sub (σ * (1 / val a) / 2) Y
    linarith only [this, h2, hσQ, hY]
  have hdt := abs_add_le (val (lnPair b W a).2) (val t)
  obtain ⟨fl, vl⟩ := add_ok g2 ft (by linarith only [hdt, pd, ht, hℓ1])
  have el := rn_err (val (lnPair b W a).2 + val t)
  rw [← vl] at el
  refine ⟨g1, fl, ?_, ?_, ?_⟩
  · rw [show val (lnPair b W a).1 + val ((lnPair b W a).2 + t) - A =
      (val (lnPair b W a).1 + val (lnPair b W a).2 - ℓ) + (val ((lnPair b W a).2 + t) - (val (lnPair b W a).2 + val t)) +
        (val t - (σ * (1 / val a) / 2 - Y)) - (A - (ℓ + σ * (1 / val a) / 2 - Y)) by ring]
    have t1 := abs_sub ((val (lnPair b W a).1 + val (lnPair b W a).2 - ℓ) +
      (val ((lnPair b W a).2 + t) - (val (lnPair b W a).2 + val t)) + (val t - (σ * (1 / val a) / 2 - Y))) (A - (ℓ + σ * (1 / val a) / 2 - Y))
    have t2 := abs_add_le ((val (lnPair b W a).1 + val (lnPair b W a).2 - ℓ) +
      (val ((lnPair b W a).2 + t) - (val (lnPair b W a).2 + val t))) (val t - (σ * (1 / val a) / 2 - Y))
    have t3 := abs_add_le (val (lnPair b W a).1 + val (lnPair b W a).2 - ℓ) (val ((lnPair b W a).2 + t) - (val (lnPair b W a).2 + val t))
    linarith only [t1, t2, t3, p, el, hdt, pd, ht, et, hP, hℓ]
  · have := abs_le_of_sub el
    linarith only [this, hdt, pd, ht, hℓ, hℓ1]
  · have t1 := abs_le_of_sub p
    have t2 := abs_sub (val (lnPair b W a).1 + val (lnPair b W a).2) (val (lnPair b W a).2)
    rw [add_sub_cancel_right] at t2
    rw [abs_of_pos (show 0 < ℓ by linarith only [hℓ])] at t1
    linarith only [t1, t2, pd, hℓ]

/-- `ψ` by the leading terms. -/
theorem asy_val (n : Bool) {a : ℝ} (ha : 15 ≤ a) : |psi (if n then 1 + a else a) - Real.log a| ≤ 7 / 200 := by
  have h := asy_psi n ha
  have hQ0 : 0 < 1 / a := by positivity
  have hQ1 : 1 / a ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) ha
  have hY := serR_le (w := 1 / a * (1 / a)) (by positivity) ((mul_le_mul hQ1 hQ1 hQ0.le (by norm_num)).trans (by norm_num))
  generalize 1 / a * (1 / a) * serR (1 / a * (1 / a)) = Y at *
  rw [abs_le] at h hY ⊢
  cases n
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    constructor <;> linarith only [h.1, h.2, hY.1, hY.2, hQ0, hQ1]
  · simp only [ite_true] at h ⊢
    constructor <;> linarith only [h.1, h.2, hY.1, hY.2, hQ0, hQ1]

end Mathri.Special.Digamma.F64
