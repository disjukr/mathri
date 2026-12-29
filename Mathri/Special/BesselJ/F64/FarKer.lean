/-
The sine at `kπ/128 + r` for the binary64 Bessel functions of large arguments: `r = z + l` with a low part that need not be small
next to `z` (`|l| ≤ 2^-56`), and `k` no multiple of 128. One program with FMA and one without (`farKer`), their rounding errors by
`Mathri.IR.SL` (`farKer_spec`).
-/
module

public import Mathri.Sin.F64.Table
public import Mathri.Special.F64.SLRun
public import Mathri.Special.F64.PairSum
import Mathri.Sin.F64.Fn
import Mathri.Special.BesselJ.F64.Taylor
import Mathri.F64.Exact
import Mathri.Special.F64.PairIv
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `sin(kπ/128 + z + l)` from the pairs of the sine and the cosine of `kπ/128`: `s`, then `t`. -/
def kOps : List SL.Op := sl% [sh, sl, ch, cl, l, z] {
  w := z * z;
  a2 := fma(w, 0xbf2a01a01a01a01a, 0x3f81111111111111);
  a1 := fma(w, a2, 0xbfc5555555555555);
  zw := z * w;
  ps := zw * a1;
  c2 := fma(w, 0xbf56c16c16c16c17, 0x3fa5555555555555);
  c1 := fma(w, c2, 0xbfe0000000000000);
  pc := w * c1;
  (p, pe) := ch * z;
  (s, se) := sh + p;
  b1 := sl + se;
  b2 := fma(cl, z, pe);
  b3 := b1 + b2;
  b4 := fma(sh, pc, b3);
  b5 := l + ps;
  t := fma(ch, b5, b4); }

/-- `kOps` without FMA. -/
def kOpsN : List SL.Op := sl% [sh, sl, ch, cl, l, z] {
  w := z * z;
  n2 := w * 0xbf2a01a01a01a01a;
  a2 := n2 + 0x3f81111111111111;
  n1 := w * a2;
  a1 := n1 + 0xbfc5555555555555;
  zw := z * w;
  ps := zw * a1;
  m2 := w * 0xbf56c16c16c16c17;
  c2 := m2 + 0x3fa5555555555555;
  m1 := w * c2;
  c1 := m1 + 0xbfe0000000000000;
  pc := w * c1;
  (p, pe) := dk(ch, z);
  (s, se) := sh + p;
  b1 := sl + se;
  m3 := cl * z;
  b2 := m3 + pe;
  b3 := b1 + b2;
  m4 := sh * pc;
  b4 := m4 + b3;
  b5 := l + ps;
  m5 := ch * b5;
  t := m5 + b4; }

/-- `kOps` and `kOpsN` with the product `ch·z` and its error among the inputs: what the check runs on. -/
def kTops (b : Bool) : List SL.Op := if b then sl% [sh, sl, ch, cl, l, z, p, pe] {
  w := z * z;
  a2 := fma(w, 0xbf2a01a01a01a01a, 0x3f81111111111111);
  a1 := fma(w, a2, 0xbfc5555555555555);
  zw := z * w;
  ps := zw * a1;
  c2 := fma(w, 0xbf56c16c16c16c17, 0x3fa5555555555555);
  c1 := fma(w, c2, 0xbfe0000000000000);
  pc := w * c1;
  (s, se) := sh + p;
  b1 := sl + se;
  b2 := fma(cl, z, pe);
  b3 := b1 + b2;
  b4 := fma(sh, pc, b3);
  b5 := l + ps;
  t := fma(ch, b5, b4); }
  else sl% [sh, sl, ch, cl, l, z, p, pe] {
  w := z * z;
  n2 := w * 0xbf2a01a01a01a01a;
  a2 := n2 + 0x3f81111111111111;
  n1 := w * a2;
  a1 := n1 + 0xbfc5555555555555;
  zw := z * w;
  ps := zw * a1;
  m2 := w * 0xbf56c16c16c16c17;
  c2 := m2 + 0x3fa5555555555555;
  m1 := w * c2;
  c1 := m1 + 0xbfe0000000000000;
  pc := w * c1;
  (s, se) := sh + p;
  b1 := sl + se;
  m3 := cl * z;
  b2 := m3 + pe;
  b3 := b1 + b2;
  m4 := sh * pc;
  b4 := m4 + b3;
  b5 := l + ps;
  m5 := ch * b5;
  t := m5 + b4; }

/-- Where `s` is among the values. -/
def kIx (b : Bool) : ℕ := if b then 7 else 10

theorem k_run (b : Bool) (sh sl ch cl z l : Binary64) :
    let R := SL.run (if b then kOps else kOpsN) [z, l, cl, ch, sl, sh]
    let T := SL.run (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh]
    R.getD (kIx b) (SL.word 0) = T.getD (kIx b) (SL.word 0) ∧ R.getD 0 (SL.word 0) = T.getD 0 (SL.word 0) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, kIx, kOpsN, kTops, mulE, SL.run, SL.Op.eval, SL.Arg.get, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, and_self]
  · simp only [ite_true, kIx, kOps, kTops, mulE, SL.run, SL.Op.eval, SL.Arg.get, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, and_self]

/-- `s` and `t`. -/
def farKer (b : Bool) (sh sl ch cl z l : Binary64) : Binary64 × Binary64 :=
  let r := SL.run (if b then kOps else kOpsN) [z, l, cl, ch, sl, sh]
  (r.getD (kIx b) (SL.word 0), r.getD 0 (SL.word 0))

/-- The bounds of the inputs: the product and its error; `|z| ≤ 1/48`; `|l| ≤ 2^-56`; the table, its sine at most `2^(j - 256)`. -/
def kAV (j : ℕ) : List SL.AV :=
  [⟨2 ^ 206, 0, 1, 0, 1074⟩, ⟨2 ^ 256 / 48 + 2 ^ 206, 0, 0, 0, 1074⟩, ⟨2 ^ 256 / 48 + 1, 0, 0, 0, 1074⟩, ⟨2 ^ 200, 0, 0, 0, 1074⟩, ⟨2 ^ 204, 0, 0, 0, 1074⟩, ⟨2 ^ 256, 0, 0, 0, 60⟩, ⟨2 ^ (j - 52), 0, 0, 0, 1074⟩,
    ⟨2 ^ j, 2 ^ 256 / 42, 0, 0, 58⟩]

set_option maxRecDepth 100000 in
theorem kOK : ∀ b, outOK (kTops b) (kAV 256) (kIx b) (2 ^ 193) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- For a sine of at most `1/32`. -/
theorem kOK5 : ∀ b, outOK (kTops b) (kAV 251) (kIx b) (2 ^ 189) = true := by decide +kernel

/-- The value `0` is at most `L·2^-256`. -/
def lowOK (ops : List SL.Op) (as : List SL.AV) (L : ℕ) : Bool :=
  match SL.absRun oneCfg ops as with
  | some (a :: _) => decide (a.p = 0 ∧ a.m + a.e ≤ L)
  | _ => false

theorem low_spec {ops : List SL.Op} {as : List SL.AV} {L : ℕ} (h : lowOK ops as L = true) {xs : List Binary64} {Xs : List ℝ}
    (hg : SL.Goods 1 as xs Xs) : |val ((SL.run ops xs).getD 0 (SL.word 0))| ≤ L / 2 ^ 256 := by
  unfold lowOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i a rs hr
  obtain ⟨hp, hm⟩ := of_decide_eq_true h
  obtain ⟨-, H⟩ := SL.goods_get (SL.absRun_good oneCfg_ok ops hg hr) (i := 0) rfl
  have a1 := H.e
  have a2 := H.m
  rw [one_pow, mul_one, SL.S_eq] at a1 a2
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [le_div_iff₀ S0]
  have t := abs_add_le (val ((SL.run ops xs).getD 0 (SL.word 0)) - (SL.irun ops xs Xs).getD 0 0) ((SL.irun ops xs Xs).getD 0 0)
  rw [sub_add_cancel] at t
  have t := mul_le_mul_of_nonneg_right t S0.le
  have hm' : (a.m : ℝ) + a.e ≤ L := by exact_mod_cast hm
  linarith only [a1, a2, t, hm']

set_option maxRecDepth 100000 in
theorem kLow : ∀ b, lowOK (kTops b) (kAV 256) (2 ^ 244) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kLow5 : ∀ b, lowOK (kTops b) (kAV 252) (2 ^ 241) = true := by decide +kernel

private theorem k_ideal (b : Bool) (xs : List Binary64) (E P Z L CL CH SL' SH : ℝ) :
    let R := SL.irun (kTops b) xs [E, P, Z, L, CL, CH, SL', SH]
    R.getD (kIx b) 0 + R.getD 0 0 = SH + SL' + (P + E) + CL * Z +
      SH * (Z * Z * (Z * Z * (Z * Z * val (SL.word 0xbf56c16c16c16c17) + val (SL.word 0x3fa5555555555555)) + val (SL.word 0xbfe0000000000000))) +
      CH * (L + Z * (Z * Z) * (Z * Z * (Z * Z * val (SL.word 0xbf2a01a01a01a01a) + val (SL.word 0x3f81111111111111)) +
        val (SL.word 0xbfc5555555555555))) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, kIx, kTops, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    ring
  · simp only [ite_true, kIx, kTops, SL.irun, SL.Op.ideal, SL.Arg.ideal, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

/-! ## Against the sine -/

private theorem cos_l (z l : ℝ) : |Real.cos (z + l) - Real.cos z| ≤ |z| * |l| + |l| ^ 2 / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := l)
  have h2 := Real.cos_le_one l
  have e : |Real.cos l - 1| ≤ |l| ^ 2 / 2 := by rw [sq_abs, abs_le]; constructor <;> linarith only [h1, h2, sq_nonneg l]
  rw [Real.cos_add, show Real.cos z * Real.cos l - Real.sin z * Real.sin l - Real.cos z = Real.cos z * (Real.cos l - 1) - Real.sin z * Real.sin l by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (Real.abs_cos_le_one z) e (abs_nonneg _) zero_le_one
  have b := mul_le_mul (Real.abs_sin_le_abs (x := z)) (Real.abs_sin_le_abs (x := l)) (abs_nonneg _) (abs_nonneg _)
  linarith only [a, b]

theorem sin_l {z l : ℝ} (hl : |l| ≤ 1) : |Real.sin (z + l) - Real.sin z - l| ≤ |l| * (|z| ^ 2 / 2 + |l|) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := z)
  have h2 := Real.cos_le_one z
  have h3 := Real.one_sub_sq_div_two_le_cos (x := l)
  have h4 := Real.cos_le_one l
  have ez : |Real.cos z - 1| ≤ |z| ^ 2 / 2 := by rw [sq_abs, abs_le]; constructor <;> linarith only [h1, h2, sq_nonneg z]
  have el : |Real.cos l - 1| ≤ |l| ^ 2 / 2 := by rw [sq_abs, abs_le]; constructor <;> linarith only [h3, h4, sq_nonneg l]
  have l0 := abs_nonneg l
  have es : |Real.sin l - l| ≤ |l| ^ 2 / 2 := by
    have b := Real.sin_bound hl
    have c : |l - l ^ 3 / 6 - l| = |l| ^ 3 / 6 := by
      rw [show l - l ^ 3 / 6 - l = -(l ^ 3 / 6) by ring, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have d := abs_add_le (Real.sin l - (l - l ^ 3 / 6)) (l - l ^ 3 / 6 - l)
    rw [show Real.sin l - (l - l ^ 3 / 6) + (l - l ^ 3 / 6 - l) = Real.sin l - l by ring, c] at d
    have q3 : |l| ^ 3 ≤ |l| ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hl
    have q4 : |l| ^ 5 ≤ |l| ^ 2 := by rw [show |l| ^ 5 = |l| ^ 2 * |l| ^ 3 by ring]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ l0 hl)
    linarith only [b, d, q3, q4, sq_nonneg |l|]
  rw [Real.sin_add, show Real.sin z * Real.cos l + Real.cos z * Real.sin l - Real.sin z - l =
    Real.sin z * (Real.cos l - 1) + (Real.cos z - 1) * Real.sin l + (Real.sin l - l) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (Real.abs_sin_le_one z) el (abs_nonneg _) zero_le_one
  have b := mul_le_mul ez (Real.abs_sin_le_abs (x := l)) (abs_nonneg _) (by positivity)
  linarith only [a, b, es]

private theorem abs8 {a b c d e f g h A B C D E F G H : ℝ} (h1 : |a| ≤ A) (h2 : |b| ≤ B) (h3 : |c| ≤ C) (h4 : |d| ≤ D) (h5 : |e| ≤ E)
    (h6 : |f| ≤ F) (h7 : |g| ≤ G) (h8 : |h| ≤ H) : |a - b - c - d - e - f - g - h| ≤ A + B + C + D + E + F + G + H := by
  rw [abs_le] at *
  constructor
  · linarith only [h1.1, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2]
  · linarith only [h1.2, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1]

/-- The program without rounding errors, `P` and `Q` its polynomials. -/
private theorem ker_real {S C sh sl ch cl z l P Q : ℝ} (hC : |C| ≤ 1) (h1 : |sh + sl - S| ≤ 1 / 2 ^ 100 * |S|)
    (h2 : |ch + cl - C| ≤ 1 / 2 ^ 100) (h3 : |sl| ≤ 1 / 2 ^ 52 * |sh|) (h4 : |cl| ≤ 1 / 2 ^ 52) (hz : |z| ≤ 1 / 48) (hl : |l| ≤ 1 / 2 ^ 56)
    (hP : |Real.cos z - 1 - P| ≤ 1 / 2 ^ 48 * (z * z)) (hQ : |Real.sin z - z - Q| ≤ 1 / 2 ^ 51 * (|z| * (z * z))) :
    |sh + sl + (ch + cl) * z + sh * P + ch * (l + Q) - (S * Real.cos (z + l) + C * Real.sin (z + l))| ≤ 3 / 2 ^ 60 * |S| + 1 / 2 ^ 66 := by
  have z0 := abs_nonneg z
  have S0 := abs_nonneg S
  have l1 : |l| ≤ 1 := hl.trans (by norm_num)
  have zz : z * z ≤ 1 / 2304 := by rw [← abs_mul_abs_self z]; exact (mul_le_mul hz hz z0 (by norm_num)).trans (by norm_num)
  have zz0 := mul_self_nonneg z
  -- the parts of the table
  have q1 : |sh| ≤ 2 * |S| := by
    have a := abs_sub_abs_le_abs_sub sh (S - sl)
    have b := abs_sub S sl
    rw [show sh - (S - sl) = sh + sl - S by ring] at a
    have := abs_nonneg sh
    linarith only [a, b, h1, h3, S0, this]
  have e1 : |S - sh| ≤ 1 / 2 ^ 50 * |S| := by
    have a := abs_sub sl (sh + sl - S)
    rw [show sl - (sh + sl - S) = S - sh by ring] at a
    linarith only [a, h1, h3, q1, S0]
  have e2 : |C - ch| ≤ 1 / 2 ^ 50 := by
    have a := abs_sub cl (ch + cl - C)
    rw [show cl - (ch + cl - C) = C - ch by ring] at a
    linarith only [a, h2, h4]
  -- the polynomials
  have p1 : |P| ≤ 1 / 2 ^ 11 := by
    have a := Real.one_sub_sq_div_two_le_cos (x := z)
    have b := Real.cos_le_one z
    rw [abs_le] at hP ⊢; constructor <;> linarith only [hP.1, hP.2, a, b, zz, zz0]
  have t0 : |z| * (z * z) ≤ 1 / 110592 := (mul_le_mul hz zz zz0 (by norm_num)).trans (by norm_num)
  have p2 : |Q| ≤ 1 / 2 ^ 19 := by
    have a := Real.sin_bound (hz.trans (by norm_num))
    have c : |z - z ^ 3 / 6 - z| = |z| * (z * z) / 6 := by
      rw [show z - z ^ 3 / 6 - z = -(z * (z * z) / 6) by ring, abs_neg, abs_div, abs_mul, abs_of_nonneg zz0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have d := abs_add_le (Real.sin z - (z - z ^ 3 / 6)) (z - z ^ 3 / 6 - z)
    rw [show Real.sin z - (z - z ^ 3 / 6) + (z - z ^ 3 / 6 - z) = Real.sin z - z by ring, c] at d
    have b := abs_sub (Real.sin z - z) (Real.sin z - z - Q)
    rw [sub_sub_cancel] at b
    have f := pow_le_pow_left₀ z0 hz 5
    norm_num at f hQ ⊢
    linarith only [a, b, d, f, hQ, t0]
  -- the terms
  have r1 : |(C - (ch + cl)) * z| ≤ 1 / 48 / 2 ^ 100 := by
    rw [abs_mul, abs_sub_comm]; exact (mul_le_mul h2 hz z0 (by norm_num)).trans (by norm_num)
  have r2 : |S * (Real.cos z - 1 - P)| ≤ |S| * (1 / 2304 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP.trans (by linarith only [zz])) S0
  have r3 : |S * (Real.cos (z + l) - Real.cos z)| ≤ |S| * (1 / 48 / 2 ^ 56 + 1 / 2 ^ 64) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((cos_l z l).trans ?_) S0
    have a := mul_le_mul hz hl (abs_nonneg l) (by norm_num)
    have b := pow_le_pow_left₀ (abs_nonneg l) hl 2
    norm_num at a b ⊢; linarith only [a, b]
  have r4 : |(S - sh) * P| ≤ |S| * (1 / 2 ^ 61) := by
    rw [abs_mul]; exact (mul_le_mul e1 p1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have r5 : |C * (Real.sin z - z - Q)| ≤ 1 / 110592 / 2 ^ 51 := by
    rw [abs_mul]; exact (mul_le_mul hC (hQ.trans (mul_le_mul_of_nonneg_left t0 (by positivity))) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have r6 : |C * (Real.sin (z + l) - Real.sin z - l)| ≤ 1 / 2 ^ 68 := by
    rw [abs_mul]
    refine (mul_le_mul hC (sin_l l1) (abs_nonneg _) zero_le_one).trans ?_
    have a : |z| ^ 2 / 2 + |l| ≤ 1 / 2 ^ 12 := by rw [sq_abs, pow_two]; norm_num at hl ⊢; linarith only [zz, hl]
    rw [one_mul]
    exact (mul_le_mul hl a (by positivity) (by positivity)).trans (by norm_num)
  have r7 : |(C - ch) * (l + Q)| ≤ 1 / 2 ^ 68 := by
    rw [abs_mul]
    have a := abs_add_le l Q
    exact (mul_le_mul e2 (a.trans (show |l| + |Q| ≤ 1 / 2 ^ 18 by norm_num at hl p2 ⊢; linarith only [hl, p2])) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [show sh + sl + (ch + cl) * z + sh * P + ch * (l + Q) - (S * Real.cos (z + l) + C * Real.sin (z + l)) =
    (sh + sl - S) - (C - (ch + cl)) * z - S * (Real.cos z - 1 - P) - S * (Real.cos (z + l) - Real.cos z) - (S - sh) * P -
      C * (Real.sin z - z - Q) - C * (Real.sin (z + l) - Real.sin z - l) - (C - ch) * (l + Q) by ring]
  refine (abs8 h1 r1 r2 r3 r4 r5 r6 r7).trans ?_
  norm_num
  linarith only [S0]

/-- What `farKer` needs of the pairs of `S` and `C`. -/
structure TabOK (sh sl ch cl : Binary64) (S C : ℝ) : Prop where
  f1 : Fin64 sh
  f2 : Fin64 sl
  f3 : Fin64 ch
  f4 : Fin64 cl
  s : SinOK (val sh) (val sl) S
  c : CosOK (val ch) (val cl) C
  s' : |val sh + val sl - S| ≤ 1 / 2 ^ 100 * |S|
  c' : |val ch + val cl - C| ≤ 1 / 2 ^ 100

private theorem mult {x : Binary64} (fx : Fin64 x) {g : ℕ} (h : val x = 0 ∨ 2 ^ 52 ≤ |val x| * 2 ^ g) : ∃ k : ℤ, val x * 2 ^ g = k := by
  rcases h with h | h
  · exact ⟨0, by rw [h, zero_mul, Int.cast_zero]⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (52 - g) (by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ p]; exact h)
  refine ⟨n, ?_⟩
  rw [hn, show (52 - (g : ℤ) - 52) = -(g : ℤ) by ring, zpow_neg, zpow_natCast]; field_simp

/-- **The kernel**, for `S = sin(kπ/128)`, `k` no multiple of 128; the rounding errors are at most `2^-63`, and `2^-67` where `|sh| ≤ 1/32`. -/
theorem farKer_spec (b : Bool) {sh sl ch cl z l : Binary64} {θ : ℝ} (T : TabOK sh sl ch cl (Real.sin θ) (Real.cos θ)) (hS : 1 / 41 ≤ |Real.sin θ|)
    (fz : Fin64 z) (fl : Fin64 l) (hz : |val z| ≤ 1 / 48) (hl : |val l| ≤ 1 / 2 ^ 56) :
    Fin64 (farKer b sh sl ch cl z l).1 ∧ Fin64 (farKer b sh sl ch cl z l).2 ∧
      ∀ j B : ℕ, (j = 256 ∧ B = 2 ^ 193 ∨ j = 251 ∧ B = 2 ^ 189 ∧ |val sh| ≤ 1 / 32) →
      |val (farKer b sh sl ch cl z l).1 + val (farKer b sh sl ch cl z l).2 - Real.sin (θ + (val z + val l))| ≤
        3 / 2 ^ 60 * |Real.sin θ| + 1 / 2 ^ 66 + B / 2 ^ 256 ∧
        |val (farKer b sh sl ch cl z l).2| ≤ 1 / 2 ^ 12 ∧ (|val sh| ≤ 1 / 16 → |val (farKer b sh sl ch cl z l).2| ≤ 1 / 2 ^ 15) := by
  obtain ⟨f1, f2, f3, f4, ⟨s1, s2, s3, s4⟩, ⟨c1, c2, c3, c4⟩, s5, c5⟩ := T
  have s3 : 1 / 42 ≤ |val sh| := by
    have a := abs_sub_abs_le_abs_sub (Real.sin θ) (val sh)
    have b := abs_sub (val sl) (val sh + val sl - Real.sin θ)
    rw [show val sl - (val sh + val sl - Real.sin θ) = Real.sin θ - val sh by ring] at b
    have := Real.abs_sin_le_one θ
    norm_num at s2 s5 hS ⊢
    linarith only [a, b, s1, s2, s5, hS, this]
  -- the product
  have hchz : |val ch * val z| ≤ 1 / 48 := by
    rw [abs_mul]; exact (mul_le_mul c1 hz (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨fm, em⟩ := mulE_err300 b f3 fz (c1.trans (by norm_num)) (hz.trans (by norm_num)) (hchz.trans (by norm_num))
  obtain ⟨fp, vp⟩ := mul_ok f3 fz (hchz.trans (by norm_num))
  have ep := round_err (val ch * val z)
  rw [← vp, show u = 1 / 2 ^ 53 by norm_num [u], show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl] at ep
  have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 200 := by norm_num
  have mpE : |val ch * val z - val (ch * z)| ≤ 1 / 2 ^ 51 := by rw [abs_sub_comm]; norm_num at hη ep hchz ⊢; linarith only [ep, hchz, hη]
  have mp : |val (ch * z)| ≤ 1 / 48 + 1 / 2 ^ 51 := by
    have := abs_sub (val ch * val z) (val ch * val z - val (ch * z))
    rw [sub_sub_cancel] at this; linarith only [this, hchz, mpE]
  have e0 : ∀ x : ℝ, |x - x| * 2 ^ 256 ≤ ((0 : ℕ) : ℝ) := fun x => by simp
  have l0 : ∀ x : ℝ, ((0 : ℕ) : ℝ) ≤ |x| * 2 ^ 256 := fun x => by rw [Nat.cast_zero]; positivity
  have S0 : (0 : ℝ) ≤ 2 ^ 256 := by positivity
  have G : ∀ j : ℕ, |val sh| ≤ 2 ^ j / 2 ^ 256 → 52 ≤ j → SL.Goods 1 (kAV j) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh] [val ch * val z - val (ch * z), val (ch * z), val z, val l, val cl, val ch, val sl, val sh] := by
    intro j hj j5
    refine ⟨good_of fm ?_ (l0 _) ?_ fun h => absurd h (lt_irrefl _), good_of fp ?_ (l0 _) (e0 _) fun h => absurd h (lt_irrefl _),
      good_of fz ?_ (l0 _) (e0 _) fun h => absurd h (lt_irrefl _), good_of fl ?_ (l0 _) (e0 _) fun h => absurd h (lt_irrefl _),
      good_of f4 ?_ (l0 _) (e0 _) fun h => absurd h (lt_irrefl _), good_of f3 ?_ (l0 _) (e0 _) fun _ => mult f3 (c3.imp id fun h => ?_),
      good_of f2 ?_ (l0 _) (e0 _) fun h => absurd h (lt_irrefl _), good_of f1 ?_ ?_ (e0 _) fun _ => mult f1 (.inr ?_), trivial⟩
    · refine (mul_le_mul_of_nonneg_right mpE S0).trans ?_; norm_num
    · refine (mul_le_mul_of_nonneg_right em S0).trans ?_; norm_num
    · refine (mul_le_mul_of_nonneg_right mp S0).trans ?_; norm_num
    · refine (mul_le_mul_of_nonneg_right hz S0).trans ?_; norm_num
    · refine (mul_le_mul_of_nonneg_right hl S0).trans ?_; norm_num
    · refine (mul_le_mul_of_nonneg_right c2 S0).trans ?_; norm_num
    · refine (mul_le_mul_of_nonneg_right c1 S0).trans ?_; norm_num
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity)); norm_num
    · refine (mul_le_mul_of_nonneg_right (s2.trans (mul_le_mul_of_nonneg_left hj (by positivity))) S0).trans (le_of_eq ?_)
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ _ (by norm_num) j5]; field_simp
    · refine (mul_le_mul_of_nonneg_right hj S0).trans (le_of_eq ?_)
      rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right s3 S0); norm_num
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right s3 (by positivity)); norm_num
  have I := k_ideal b [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh] (val ch * val z - val (ch * z)) (val (ch * z)) (val z) (val l) (val cl) (val ch) (val sl) (val sh)
  simp only [] at I
  obtain ⟨⟨-, vS1⟩, ⟨-, vS2⟩, ⟨-, vS3⟩, ⟨-, vC2⟩, ⟨-, vC3⟩⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨-, vMH⟩⟩ := d1PHF_consts
  rw [show SL.word 0xbf56c16c16c16c17 = ExecFloat.Binary.ofNatBits wC3 from rfl, vC3, show SL.word 0x3fa5555555555555 = ExecFloat.Binary.ofNatBits wC2 from rfl,
    vC2, show SL.word 0xbfe0000000000000 = ExecFloat.Binary.ofNatBits wNH from rfl, vMH,
    show SL.word 0xbf2a01a01a01a01a = ExecFloat.Binary.ofNatBits wS3 from rfl, vS3, show SL.word 0x3f81111111111111 = ExecFloat.Binary.ofNatBits wS2 from rfl, vS2,
    show SL.word 0xbfc5555555555555 = ExecFloat.Binary.ofNatBits wS1 from rfl, vS1] at I
  have R := ker_real (S := Real.sin θ) (C := Real.cos θ) (sh := val sh) (sl := val sl) (ch := val ch) (cl := val cl) (z := val z) (l := val l)
    (P := val z * val z * (-1 / 2 + val z * val z * ((d1C2 : ℝ) + val z * val z * (d1C3 : ℝ))))
    (Q := val z * (val z * val z) * ((d1S1 : ℝ) + val z * val z * ((d1S2 : ℝ) + val z * val z * (d1S3 : ℝ))))
    (Real.abs_cos_le_one _) s5 c5 s2 c2 hz hl (cos48 hz) (sin48 hz)
  rw [← Real.sin_add] at R
  have K0 := out_spec (kOK b) (G 256 (s1.trans (by norm_num)) (by norm_num))
  obtain ⟨r1, r2⟩ := k_run b sh sl ch cl z l
  refine ⟨by unfold farKer; simp only []; rw [r1]; exact K0.2.1, by unfold farKer; simp only []; rw [r2]; exact K0.1, fun j B hj => ?_⟩
  have K : |val ((SL.run (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh]).getD 0 (SL.word 0)) -
        (SL.irun (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh] [val ch * val z - val (ch * z), val (ch * z), val z, val l, val cl, val ch, val sl, val sh]).getD 0 0| ≤ B / 2 ^ 256 ∧
      val ((SL.run (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh]).getD (kIx b) (SL.word 0)) =
        (SL.irun (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh] [val ch * val z - val (ch * z), val (ch * z), val z, val l, val cl, val ch, val sl, val sh]).getD (kIx b) 0 := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩
    · exact ⟨K0.2.2.1, K0.2.2.2.resolve_left (by cases b <;> simp [kIx])⟩
    · have K1 := out_spec (kOK5 b) (G 251 (h.trans (by norm_num)) (by norm_num))
      exact ⟨K1.2.2.1, K1.2.2.2.resolve_left (by cases b <;> simp [kIx])⟩
  obtain ⟨o3, o4⟩ := K
  have o5 : |val ((SL.run (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh]).getD 0 (SL.word 0))| ≤ 1 / 2 ^ 12 := (low_spec (kLow b) (G 256 (s1.trans (by norm_num)) (by norm_num))).trans (by norm_num)
  have o6 : |val sh| ≤ 1 / 16 → |val ((SL.run (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh]).getD 0 (SL.word 0))| ≤ 1 / 2 ^ 15 := fun h =>
    (low_spec (kLow5 b) (G 252 (h.trans (by norm_num)) (by norm_num))).trans (by norm_num)
  clear K0 G
  unfold farKer
  simp only []
  rw [r1, r2]
  generalize SL.run (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh] = r at o3 o4 o5 o6 ⊢
  generalize SL.irun (kTops b) [mulE b ch z (ch * z), ch * z, z, l, cl, ch, sl, sh] [val ch * val z - val (ch * z), val (ch * z), val z, val l, val cl, val ch, val sl, val sh] = i at o3 o4 I
  refine ⟨?_, o5, o6⟩
  show |val (r.getD (kIx b) (SL.word 0)) + val (r.getD 0 (SL.word 0)) - _| ≤ _
  rw [o4]
  have t := abs_add_le (val (r.getD 0 (SL.word 0)) - i.getD 0 0) (i.getD (kIx b) 0 + i.getD 0 0 - Real.sin (θ + (val z + val l)))
  rw [show val (r.getD 0 (SL.word 0)) - i.getD 0 0 + (i.getD (kIx b) 0 + i.getD 0 0 - Real.sin (θ + (val z + val l))) =
    i.getD (kIx b) 0 + val (r.getD 0 (SL.word 0)) - Real.sin (θ + (val z + val l)) by ring] at t
  refine t.trans ((add_le_add o3 (le_of_eq_of_le ?_ R)).trans (le_of_eq (add_comm _ _)))
  rw [I]; congr 1; push_cast; ring

end Mathri.Special.BesselJ.F64
