/-
The two series of the binary64 `beta` and `lbeta` (docs/beta64.md), with FMA (`b`) or without: `serF` for
`(log(1 + ρ) - ρ + ρ²/2)/ρ³`, `ρ ≤ 3/128` (`serF_spec`), and `muF` for Stirling's corrections by `q ≈ 1/x`, `x ≥ 16`
(`muF_spec`). `Mathri.IR.SL` bounds the rounding errors by computation.
-/
module

public import Mathri.Special.Beta.F64.Real
public import Mathri.Erf.F64.Row.Ker
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.Real.ListPoly
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.F64 Mathri.IR Mathri.Erf FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The series of the logarithm. -/
def serOps : List SL.Op := sl% [r] {
  r2 := r * r;
  r4 := r2 * r2;
  c0 := fma(r, 0xbfd0000000000000, 0x3fd5555555555555);
  c1 := fma(r, 0xbfc5555555555555, 0x3fc999999999999a);
  c2 := fma(r, 0xbfc0000000000000, 0x3fc2492492492492);
  c3 := fma(r, 0xbfb999999999999a, 0x3fbc71c71c71c71c);
  c4 := fma(r, 0xbfb5555555555555, 0x3fb745d1745d1746);
  d0 := fma(r2, c1, c0);
  d1 := fma(r2, c3, c2);
  d2 := fma(r4, c4, d1);
  f := fma(r4, d2, d0); }

/-- The same without FMA. -/
def serOpsN : List SL.Op := sl% [r] {
  r2 := r * r;
  r4 := r2 * r2;
  m0 := r * 0xbfd0000000000000;
  c0 := m0 + 0x3fd5555555555555;
  m1 := r * 0xbfc5555555555555;
  c1 := m1 + 0x3fc999999999999a;
  m2 := r * 0xbfc0000000000000;
  c2 := m2 + 0x3fc2492492492492;
  m3 := r * 0xbfb999999999999a;
  c3 := m3 + 0x3fbc71c71c71c71c;
  m4 := r * 0xbfb5555555555555;
  c4 := m4 + 0x3fb745d1745d1746;
  m5 := r2 * c1;
  d0 := m5 + c0;
  m6 := r2 * c3;
  d1 := m6 + c2;
  m7 := r4 * c4;
  d2 := m7 + d1;
  m8 := r4 * d2;
  f := m8 + d0; }

/-- Stirling's corrections. -/
def muOps : List SL.Op := sl% [q] {
  w := q * q;
  w2 := w * w;
  w4 := w2 * w2;
  c0 := fma(w, 0xbf66c16c16c16c17, 0x3fb5555555555555);
  c1 := fma(w, 0xbf43813813813814, 0x3f4a01a01a01a01a);
  c2 := fma(w, 0xbf5f6ab0d9993c7d, 0x3f4b951e2b18ff23);
  c3 := fma(w, 0xbf9e4286cb0f5398, 0x3f7a41a41a41a41a);
  d0 := fma(w2, c1, c0);
  d1 := fma(w2, c3, c2);
  p := fma(w4, d1, d0);
  t := q * p; }

/-- The same without FMA. -/
def muOpsN : List SL.Op := sl% [q] {
  w := q * q;
  w2 := w * w;
  w4 := w2 * w2;
  m0 := w * 0xbf66c16c16c16c17;
  c0 := m0 + 0x3fb5555555555555;
  m1 := w * 0xbf43813813813814;
  c1 := m1 + 0x3f4a01a01a01a01a;
  m2 := w * 0xbf5f6ab0d9993c7d;
  c2 := m2 + 0x3f4b951e2b18ff23;
  m3 := w * 0xbf9e4286cb0f5398;
  c3 := m3 + 0x3f7a41a41a41a41a;
  m4 := w2 * c1;
  d0 := m4 + c0;
  m5 := w2 * c3;
  d1 := m5 + c2;
  m6 := w4 * d1;
  p := m6 + d0;
  t := q * p; }

/-- `serL ρ`. -/
def serF (b : Bool) (r : Binary64) : Binary64 := (SL.run (if b then serOps else serOpsN) [r]).getD 0 (SL.word 0)

/-- `mu q`. -/
def muF (b : Bool) (q : Binary64) : Binary64 := (SL.run (if b then muOps else muOpsN) [q]).getD 0 (SL.word 0)

private noncomputable def serW (r : ℝ) : ℝ :=
  r * r * (r * r) * (r * r * (r * r) * (r * wv 0xbfb5555555555555 + wv 0x3fb745d1745d1746) + (r * r * (r * wv 0xbfb999999999999a + wv 0x3fbc71c71c71c71c) + (r * wv 0xbfc0000000000000 + wv 0x3fc2492492492492))) +
    (r * r * (r * wv 0xbfc5555555555555 + wv 0x3fc999999999999a) + (r * wv 0xbfd0000000000000 + wv 0x3fd5555555555555))

private noncomputable def muW (w : ℝ) : ℝ :=
  w * w * (w * w) * (w * w * (w * wv 0xbf9e4286cb0f5398 + wv 0x3f7a41a41a41a41a) + (w * wv 0xbf5f6ab0d9993c7d + wv 0x3f4b951e2b18ff23)) +
    (w * w * (w * wv 0xbf43813813813814 + wv 0x3f4a01a01a01a01a) + (w * wv 0xbf66c16c16c16c17 + wv 0x3fb5555555555555))

private theorem ser_ideal (r : Binary64) (R : ℝ) : (SL.irun serOps [r] [R]).getD 0 0 = serW R := rfl
private theorem serN_ideal (r : Binary64) (R : ℝ) : (SL.irun serOpsN [r] [R]).getD 0 0 = serW R := rfl
private theorem mu_ideal (r : Binary64) (R : ℝ) : (SL.irun muOps [r] [R]).getD 0 0 = R * muW (R * R) := rfl
private theorem muN_ideal (r : Binary64) (R : ℝ) : (SL.irun muOpsN [r] [R]).getD 0 0 = R * muW (R * R) := rfl

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2

private theorem serW_near {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 128) : |serW r - serL r| ≤ 23 / 2 ^ 60 := by
  unfold serW serL
  rw [wv_of (w := 0x3fd5555555555555) (q := 6004799503160661/18014398509481984) (by decide +kernel),
    wv_of (w := 0xbfd0000000000000) (q := -1/4) (by decide +kernel),
    wv_of (w := 0x3fc999999999999a) (q := 3602879701896397/18014398509481984) (by decide +kernel),
    wv_of (w := 0xbfc5555555555555) (q := -6004799503160661/36028797018963968) (by decide +kernel),
    wv_of (w := 0x3fc2492492492492) (q := 2573485501354569/18014398509481984) (by decide +kernel),
    wv_of (w := 0xbfc0000000000000) (q := -1/8) (by decide +kernel),
    wv_of (w := 0x3fbc71c71c71c71c) (q := 2001599834386887/18014398509481984) (by decide +kernel),
    wv_of (w := 0xbfb999999999999a) (q := -3602879701896397/36028797018963968) (by decide +kernel),
    wv_of (w := 0x3fb745d1745d1746) (q := 3275345183542179/36028797018963968) (by decide +kernel),
    wv_of (w := 0xbfb5555555555555) (q := -6004799503160661/72057594037927936) (by decide +kernel)]
  have hw : |r| ≤ ((3 / 128 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [6004799503160661/18014398509481984 - 1/3, -1/4 + 1/4, 3602879701896397/18014398509481984 - 1/5, -6004799503160661/36028797018963968 + 1/6, 2573485501354569/18014398509481984 - 1/7, -1/8 + 1/8, 2001599834386887/18014398509481984 - 1/9, -3602879701896397/36028797018963968 + 1/10, 3275345183542179/36028797018963968 - 1/11, -6004799503160661/72057594037927936 + 1/12]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (23 / 2 ^ 60 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2 ⊢
  refine le_of_eq_of_le ?_ h2
  congr 1; ring

private theorem muW_near {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 16) : |q * muW (q * q) - mu q| ≤ 1 / 2 ^ 61 := by
  unfold muW mu
  rw [wv_of (w := 0x3fb5555555555555) (q := 6004799503160661/72057594037927936) (by decide +kernel),
    wv_of (w := 0xbf66c16c16c16c17) (q := -6405119470038039/2305843009213693952) (by decide +kernel),
    wv_of (w := 0x3f4a01a01a01a01a) (q := 3660068268593165/4611686018427387904) (by decide +kernel),
    wv_of (w := 0xbf43813813813814) (q := -1372525600722437/2305843009213693952) (by decide +kernel),
    wv_of (w := 0x3f4b951e2b18ff23) (q := 7763781175803683/9223372036854775808) (by decide +kernel),
    wv_of (w := 0xbf5f6ab0d9993c7d) (q := -8843032075517053/4611686018427387904) (by decide +kernel),
    wv_of (w := 0x3f7a41a41a41a41a) (q := 3695261232714253/576460752303423488) (by decide +kernel),
    wv_of (w := 0xbf9e4286cb0f5398) (q := -1064674500143731/36028797018963968) (by decide +kernel)]
  have hw : |q * q| ≤ ((1 / 256 : ℚ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith only [h0, h1]
  have h := Mathri.Real.abs_pv_le hw [6004799503160661/72057594037927936 - 1/12, -6405119470038039/2305843009213693952 + 1/360, 3660068268593165/4611686018427387904 - 1/1260, -1372525600722437/2305843009213693952 + 1/1680, 7763781175803683/9223372036854775808 - 1/1188, -8843032075517053/4611686018427387904 + 691/360360, 3695261232714253/576460752303423488 - 1/156, -1064674500143731/36028797018963968 + 3617/122400]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 57 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2 ⊢
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  have h4 : |q| = q := abs_of_nonneg h0
  rw [← h4, ← abs_mul] at h3
  refine le_of_eq_of_le ?_ (h3.trans (by norm_num))
  congr 1
  rw [h4]; ring

/-- `ρ = 1`. -/
private def cfg1 : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem cfg1_ok : cfg1.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg1; push_cast; norm_num, .inr (by simp [cfg1])⟩

private def avR : SL.AV := ⟨3 * 2 ^ 249, 0, 0, 0, 1074⟩
private def avQ : SL.AV := ⟨2 ^ 252, 0, 2 ^ 199 + 2 ^ 57, 0, 1074⟩

/-- The check: the error is at most `E/2^256`. -/
private def runOK (ops : List SL.Op) (a : SL.AV) (E : ℕ) : Bool :=
  match SL.absRun cfg1 ops [a] with
  | some (t :: _) => decide (t.p = 0 ∧ t.e ≤ E)
  | _ => false

private theorem ok_all : runOK serOps avR (97 * 2 ^ 196) = true ∧ runOK serOpsN avR (97 * 2 ^ 196) = true ∧
    runOK muOps avQ (171 * 2 ^ 190) = true ∧ runOK muOpsN avQ (171 * 2 ^ 190) = true := by decide +kernel

private theorem run_spec {ops : List SL.Op} {a : SL.AV} {E : ℕ} (h : runOK ops a E = true) {q : Binary64} {Q : ℝ} (g : a.Good 1 q Q) :
    Fin64 ((SL.run ops [q]).getD 0 (SL.word 0)) ∧
      |val ((SL.run ops [q]).getD 0 (SL.word 0)) - (SL.irun ops [q] [Q]).getD 0 0| ≤ (E : ℝ) / 2 ^ 256 := by
  unfold runOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i t rs hr
  obtain ⟨hp, he⟩ := of_decide_eq_true h
  have g := SL.absRun_last cfg1_ok (as := [a]) (xs := [q]) (Xs := [Q]) ⟨g, trivial⟩ hr
  refine ⟨g.1, ?_⟩
  have := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at this
  have he' : (t.e : ℝ) ≤ E := by exact_mod_cast he
  rw [le_div_iff₀ (by positivity)]
  exact this.trans he'

/-- **The series of the logarithm**. -/
theorem serF_spec (b : Bool) {r : Binary64} (fr : Fin64 r) (h0 : 0 ≤ val r) (h1 : val r ≤ 3 / 128) :
    Fin64 (serF b r) ∧ |val (serF b r) - serL (val r)| ≤ 120 / 2 ^ 60 := by
  have g : avR.Good 1 r (val r) := by
    refine ⟨fr, ?_, by simp [avR, mul_nonneg (abs_nonneg _) SL.S_pos.le], by simp [avR], fun h => absurd h (lt_irrefl _)⟩
    rw [SL.S_eq, one_pow, mul_one, abs_of_nonneg h0]
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
    unfold avR; push_cast; linarith only [this]
  have n := serW_near h0 h1
  have key : ∀ {E : ℕ} {x : ℝ}, (E : ℝ) / 2 ^ 256 + 23 / 2 ^ 60 ≤ 120 / 2 ^ 60 → |x - serW (val r)| ≤ (E : ℝ) / 2 ^ 256 →
      |x - serL (val r)| ≤ 120 / 2 ^ 60 := fun {E x} e h => by
    have := abs_add_le (x - serW (val r)) (serW (val r) - serL (val r))
    rw [sub_add_sub_cancel] at this; linarith only [this, h, e, n]
  cases b
  · obtain ⟨f, e⟩ := run_spec ok_all.2.1 g
    rw [serN_ideal] at e
    exact ⟨f, key (by norm_num) e⟩
  · obtain ⟨f, e⟩ := run_spec ok_all.1 g
    rw [ser_ideal] at e
    exact ⟨f, key (by norm_num) e⟩

/-- **Stirling's corrections**. -/
theorem muF_spec (b : Bool) {q : Binary64} {Q : ℝ} (fq : Fin64 q) (h0 : 0 ≤ Q) (h1 : Q ≤ 1 / 16)
    (e : |val q - Q| ≤ Q / 2 ^ 53 + 1 / 2 ^ 200) : Fin64 (muF b q) ∧ |val (muF b q) - mu Q| ≤ 13 / 2 ^ 62 := by
  have g : avQ.Good 1 q Q := by
    refine ⟨fq, ?_, by simp [avQ, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
    · rw [SL.S_eq, one_pow, mul_one, abs_of_nonneg h0]
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      unfold avQ; push_cast; linarith only [this]
    · rw [SL.S_eq, one_pow, mul_one]
      have := mul_le_mul_of_nonneg_right e (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      unfold avQ; push_cast; norm_num at this h1 ⊢; linarith only [this, h1]
  have n := muW_near h0 h1
  have key : ∀ {E : ℕ} {x : ℝ}, (E : ℝ) / 2 ^ 256 + 1 / 2 ^ 61 ≤ 13 / 2 ^ 62 → |x - Q * muW (Q * Q)| ≤ (E : ℝ) / 2 ^ 256 →
      |x - mu Q| ≤ 13 / 2 ^ 62 := fun {E x} e h => by
    have := abs_add_le (x - Q * muW (Q * Q)) (Q * muW (Q * Q) - mu Q)
    rw [sub_add_sub_cancel] at this; linarith only [this, h, e, n]
  cases b
  · obtain ⟨f, e⟩ := run_spec ok_all.2.2.2 g
    rw [muN_ideal] at e
    exact ⟨f, key (by norm_num) e⟩
  · obtain ⟨f, e⟩ := run_spec ok_all.2.2.1 g
    rw [mu_ideal] at e
    exact ⟨f, key (by norm_num) e⟩

/-- The corrections move little. -/
theorem mu_move {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 16) (hy : 0 ≤ y) (hy1 : y ≤ 1 / 16) : |mu x - mu y| ≤ |x - y| / 11 := by
  have hd : ∀ q ∈ Set.Icc (0 : ℝ) (1 / 16), HasDerivWithinAt mu (1 / 12 + q * q * (-3 / 360 + q * q * (5 / 1260 + q * q * (-7 / 1680 +
      q * q * (9 / 1188 + q * q * (-7601 / 360360 + q * q * (13 / 156 + q * q * (-54255 / 122400)))))))) (Set.Icc (0 : ℝ) (1 / 16)) q := by
    intro q _
    refine HasDerivAt.hasDerivWithinAt ?_
    have e : mu = fun q => 1 / 12 * q ^ 1 + -1 / 360 * q ^ 3 + 1 / 1260 * q ^ 5 + -1 / 1680 * q ^ 7 + 1 / 1188 * q ^ 9 +
        -691 / 360360 * q ^ 11 + 1 / 156 * q ^ 13 + -3617 / 122400 * q ^ 15 := by
      funext q; unfold mu; ring
    rw [e]
    have P : ∀ (c : ℝ) (n : ℕ), HasDerivAt (fun q => c * q ^ n) (c * (n * q ^ (n - 1))) q := fun c n => (hasDerivAt_pow n q).const_mul c
    have h := (((((((P (1 / 12) 1).add (P (-1 / 360) 3)).add (P (1 / 1260) 5)).add (P (-1 / 1680) 7)).add (P (1 / 1188) 9)).add
      (P (-691 / 360360) 11)).add (P (1 / 156) 13)).add (P (-3617 / 122400) 15)
    refine h.congr_deriv ?_
    push_cast; ring
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / 11) hd (fun q hq => by
      rw [Real.norm_eq_abs]
      have hw : |q * q| ≤ ((1 / 256 : ℚ) : ℝ) := by
        rw [abs_of_nonneg (mul_self_nonneg q)]; push_cast; nlinarith only [hq.1, hq.2]
      have h := Mathri.Real.abs_pv_le hw [1 / 12, -3 / 360, 5 / 1260, -7 / 1680, 9 / 1188, -7601 / 360360, 13 / 156, -54255 / 122400]
      have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 11 : ℚ) by decide +kernel))
      simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
      push_cast at h2
      refine le_of_eq_of_le ?_ h2
      congr 1; ring)
    (convex_Icc _ _) ⟨hy, hy1⟩ ⟨hx, hx1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at m
  linarith only [m]

/-! ## The programs -/

/-- `serF` on `[ρ, …]`. -/
def serFIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if b then SL.compile (Γ := Γ) serOps 1 (SL.varIR (SL.after serOps 1) 0)
  else SL.compile (Γ := Γ) serOpsN 1 (SL.varIR (SL.after serOpsN 1) 0)

/-- `muF` on `[q, …]`. -/
def muFIR (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if b then SL.compile (Γ := Γ) muOps 1 (SL.varIR (SL.after muOps 1) 0)
  else SL.compile (Γ := Γ) muOpsN 1 (SL.varIR (SL.after muOpsN 1) 0)

theorem serFIR_eval (b : Bool) {Γ : List Ty} (pool : ℕ → Binary32) (r : Binary64) (ρ : Env Γ) :
    (serFIR b).evalP pool (.cons r ρ) = serF b r := by
  cases b
  · exact (SL.compile_eval pool serOpsN 1 _ (Γ := Γ) (.cons r ρ)).trans (SL.varIR_run pool serOpsN 1 0 _)
  · exact (SL.compile_eval pool serOps 1 _ (Γ := Γ) (.cons r ρ)).trans (SL.varIR_run pool serOps 1 0 _)

theorem muFIR_eval (b : Bool) {Γ : List Ty} (pool : ℕ → Binary32) (r : Binary64) (ρ : Env Γ) :
    (muFIR b).evalP pool (.cons r ρ) = muF b r := by
  cases b
  · exact (SL.compile_eval pool muOpsN 1 _ (Γ := Γ) (.cons r ρ)).trans (SL.varIR_run pool muOpsN 1 0 _)
  · exact (SL.compile_eval pool muOps 1 _ (Γ := Γ) (.cons r ρ)).trans (SL.varIR_run pool muOps 1 0 _)

end Mathri.Special.Beta.F64
