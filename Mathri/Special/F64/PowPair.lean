/-
`2^K·X^y` as a pair of doubles `T + W`, `|W| ≤ 0.0016·T`, for sums of powers: the kernel of `mathri_pow_p0`
(`Mathri.Pow.F64.CR.FastKer`) up to its last rounding, from the logarithm `(r, s0, ll)` of `X`
(`Mathri.Pow.F64.Fs.InL`). The power of two `K` is a shift of the word of the table index, so that a sum is
free of subnormal terms, and a power below `2^t` is replaced by `0`.

`pw_spec`: `T + W` is within `2^-55 - 2^-62` relatively of the power, for every `|y| ≤ 2048`.
-/
module

public import Mathri.Pow.F64.CR.FastEnds
public import Mathri.Pow.F64.CR.FastRow
public import Mathri.Pow.F64.SelP0Ker
import Mathri.Special.F64.PowIdx
public import Mathri.Pow.F64.SelP0Spec
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.DdRed
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.TwoProd
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.F64.PowPair

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddExpOK tabAt)
open Mathri.Pow.F64.Sel (Z TabZ z_mul z_log z_tl one_val64 v_shift)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The word of `v`, with the shift `up = 256·K` of the index. -/
def upV (v : Binary64) (up : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + up).toNat

/-- `(T, W, th)`: `th` is next to `y·log2 X`, and `T = W = 0` for `th < thr`. -/
def pw (nf : Bool) (E : List (BitVec 64)) (up : BitVec 64) (thr y r s0 ll : Binary64) :
    Binary64 × Binary64 × Binary64 :=
  let th := y * fsSh r s0
  let v := fsV nf y (fsM nf r s0)
  let T := if th < thr then d64 0 else fsT (fsExp E) (upV v up)
  let q := fsq0 nf (th - (v - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)) (fsTt (fsExp E) (upV v up))
  (T, T * q, th)

/-- `pw`, a function of `(up, thr, y, r, s0, ll)`. -/
def pwIR (nf : Bool) (E : List (BitVec 64)) :
    Exp [.f64, .f64, .f64, .f64, .f64, .u64] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "2^K X^y as T + W, K = up/256, from log2 X = s0 + ll + log2(1 + r); both are 0 where th, next to") <|
  .note (.rem "y*log2 X, is below thr.") <|
  .unpack (names := ["th", "tl", "v"]) (fkPIR nf) <|
  .note (.rem "2^(th + tl) = T*(1 + q): T from the table, q a polynomial in the rest re") <|
  -- [v, tl, th, ll, s0, r, y, thr, up]
  .let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44))) <|
  .let_ "re" (.add64 (v# 0) (v# 2)) <|
  .let_ "e2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "b" (.iadd (.bits64 (v# 3)) (v# 11)) <|
  .let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1) <|
  .let_ "Tj" (.ofBits64 (.iadd (.shl (v# 1) 44) (.table "" (fsExp E) (.trunc (v# 0))))) <|
  .let_ "q" (fsq0IR nf (v# 5) (v# 4) (v# 3) (v# 7)
    (.ofBits64 (.table "" (fsExp E) (.trunc (.iadd (v# 1) (.word 1#64)))))) <|
  .let_ "z" (.f64 0) <|
  .let_ "T" (.ite (.lt64 (v# 10) (v# 15)) (v# 0) (v# 2)) <|
  .tcons (v# 0) (.tcons (.mul64 (v# 0) (v# 2)) (.tcons (v# 11) .tnil))

private theorem upV_word (v : Binary64) (up : BitVec 64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (upV v up)) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + up := by
  rw [upV, toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem pwIR_eval (nf : Bool) (E : List (BitVec 64)) (up : BitVec 64) (thr y r s0 ll : Binary64) :
    (pwIR nf E).evalP P0 (.cons ll (.cons s0 (.cons r (.cons y (.cons thr (.cons up .nil)))))) =
      ((pw nf E up thr y r s0 ll).1, (pw nf E up thr y r s0 ll).2.1, (pw nf E up thr y r s0 ll).2.2, ()) := by
  have hT : ∀ v, fsT (fsExp E) (upV v up) = ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + up) <<< 44) + (fsExp E).getD
        ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + up &&& 255#64) <<< 1).setWidth 32).toNat %
          (fsExp E).length) 0).toNat := fun v => by unfold fsT; rw [upV_word]
  have hTt : ∀ v, fsTt (fsExp E) (upV v up) = tabAt (fsExp E)
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + up &&& 255#64) <<< 1) + 1#64) := fun v => by
    unfold fsTt; rw [upV_word]
  unfold pw
  simp only [hT, hTt]
  simp only [pwIR, fkPIR, fsLoIR, fsq0IR, maIR_eval, pdTPIR_eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    decide_eq_true_eq]
  rfl

/-! ## Finite values -/

private theorem rn (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 :=
  weaken_η (roundAt_err z)

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 900) : |z| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

/-- `ma` near `a·b + c`. -/
private theorem ma_err (nf : Bool) {a b c : Binary64} {M : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (h1 : |val a * val b| ≤ M) (h2 : |val c| ≤ M) (hM : M ≤ 2 ^ 800) :
    Fin64 (ma nf a b c) ∧ |val (ma nf a b c) - (val a * val b + val c)| ≤ M / 2 ^ 51 + 1 / 2 ^ 198 := by
  have M0 := (abs_nonneg _).trans h2
  have s := (abs_add_le (val a * val b) (val c)).trans (add_le_add h1 h2)
  have B : (2 : ℝ) ^ 800 * 4 ≤ 2 ^ 900 := by norm_num
  cases nf
  · have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (big (by linarith only [s, hM, B, M0]))
    have e := rn (val a * val b + val c)
    rw [← fma_val f] at e
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    linarith only [e, s, M0]
  · have f1 : Fin64 (a * b) := mul_fin fa fb (big (by linarith only [h1, hM, B, M0]))
    have e1 := rn (val a * val b)
    rw [← mul_val f1] at e1
    have s1 := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
    have s2 := abs_add_le (val (a * b)) (val c)
    have f : Fin64 (a * b + c) := add_fin f1 fc (big (by
      linarith only [s1, s2, e1, h1, h2, hM, B, M0, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 2 ^ 800)]))
    have e2 := rn (val (a * b) + val c)
    rw [← add_val f] at e2
    have t := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (val a * val b + val c)
    rw [show val (a * b) + val c - (val a * val b + val c) = val (a * b) - val a * val b by ring] at t
    refine ⟨f, ?_⟩
    change |val (a * b + c) - _| ≤ _
    linarith only [t, e1, e2, s1, s2, h1, h2, M0]

/-- `ma`, coarsely. -/
private theorem ma_bd (nf : Bool) {a b c : Binary64} {A B C D : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (hD : A * B + C + 1 / 2 ^ 190 ≤ D) (hM : D ≤ 2 ^ 800) :
    Fin64 (ma nf a b c) ∧ |val (ma nf a b c)| ≤ 101 / 100 * D := by
  have h1 : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have C0 := (abs_nonneg _).trans hc
  have P0 := (abs_nonneg _).trans h1
  have e0 : (0 : ℝ) < 1 / 2 ^ 190 := by positivity
  obtain ⟨f, e⟩ := ma_err nf (M := D) fa fb fc (by linarith only [h1, hD, C0, e0]) (by linarith only [hc, hD, P0, e0]) hM
  refine ⟨f, ?_⟩
  have t := abs_sub_abs_le_abs_sub (val (ma nf a b c)) (val a * val b + val c)
  have u := abs_add_le (val a * val b) (val c)
  linarith only [t, u, e, h1, hc, hD, P0, C0, (by norm_num : (1 : ℝ) / 2 ^ 198 ≤ 1 / 200 * (1 / 2 ^ 190))]

/-- The error of the product `y·sh`. -/
private theorem pd_ok (nf : Bool) {y sh : Binary64} (fy : Fin64 y) (fs : Fin64 sh) (y1 : 1 / 2 ^ 70 ≤ |val y|)
    (y2 : |val y| ≤ 2048) (s1 : 1 / 2 ^ 62 ≤ |val sh|) (s2 : |val sh| ≤ 1101) :
    Fin64 (y * sh) ∧ |val (y * sh) - val y * val sh| ≤ 1 / 2 ^ 31 ∧ Fin64 (pdTP nf y sh (y * sh)) ∧
      |val (pdTP nf y sh (y * sh))| ≤ 1 / 2 ^ 30 := by
  have m : |val y * val sh| ≤ 2048 * 1101 := by
    rw [abs_mul]; exact mul_le_mul y2 s2 (abs_nonneg _) (by norm_num)
  have f : Fin64 (y * sh) := mul_fin fy fs (big (m.trans (by norm_num)))
  have e := rn (val y * val sh)
  rw [← mul_val f] at e
  have e' : |val (y * sh) - val y * val sh| ≤ 1 / 2 ^ 31 := by linarith only [e, m]
  refine ⟨f, e', ?_⟩
  have z : ∀ {k : ℕ}, k ≤ 400 → (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ k := fun {k} hk => by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  cases nf
  · have g : Fin64 (ExecFloat.Binary.fma y sh (-(y * sh))) := fma_fin fy fs (neg_fin f) (big (by
      rw [val_neg f, ← sub_eq_add_neg, abs_sub_comm]; exact e'.trans (by norm_num)))
    refine ⟨g, ?_⟩
    change |val (ExecFloat.Binary.fma y sh (-(y * sh)))| ≤ _
    have r := rn (val y * val sh + val (-(y * sh)))
    rw [← fma_val g] at r
    rw [val_neg f, ← sub_eq_add_neg] at r
    rw [abs_sub_comm] at e'
    have t := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma y sh (-(y * sh)))) (val y * val sh - val (y * sh))
    linarith only [t, r, e', (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 40)]
  · obtain ⟨-, g, v⟩ := dkP_spec fy fs ((z (k := 70) (by norm_num)).trans y1) (y2.trans (by norm_num))
      ((z (k := 62) (by norm_num)).trans s1) (s2.trans (by norm_num)) (m.trans (by norm_num))
    refine ⟨g, ?_⟩
    change |val (dkP y sh (y * sh))| ≤ _
    rw [v, abs_sub_comm]; exact e'.trans (by norm_num)

/-! ## The logarithm -/

/-- `log(1 + r)` against `r`. -/
private theorem log_near {r : ℝ} (hr : |r| ≤ 3 / 1024) : |Real.log (1 + r) - r| ≤ 51 / 100 * r ^ 2 := by
  have h1 : |-r| < 1 := by rw [abs_neg]; exact hr.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le h1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg] at h
  norm_num at h
  have d : |r| ^ 3 / (1 - |r|) ≤ 1 / 100 * r ^ 2 := by
    rw [div_le_iff₀ (by linarith only [hr]), show |r| ^ 3 = |r| * r ^ 2 by rw [← sq_abs r]; ring]
    have c : |r| ≤ 1 / 100 * (1 - |r|) := by linarith only [hr]
    refine (mul_le_mul_of_nonneg_right c (sq_nonneg r)).trans (le_of_eq ?_); ring
  have e := h.trans d
  obtain ⟨a, b⟩ := abs_le.1 e
  have s := sq_nonneg r
  rw [abs_le]; constructor <;> nlinarith only [a, b, s]

/-- **`sh` against the logarithm.** -/
theorem sh_near {L : ℝ} {r s0 ll : Binary64} (I : InL L r s0 ll) (fs : Fin64 (fsSh r s0)) :
    |val (fsSh r s0) - L| ≤ 64 / 10 ^ 7 := by
  have c1h : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
    have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hr := I.hr
  have fp : Fin64 (r * d64 wC1h) := mul_fin I.fr c1h.1 (by
    rw [abs_mul, c1h.2]
    have : |val r| * |(3248660424278399 / 2251799813685248 : ℝ)| ≤ 3 / 1024 * 2 :=
      mul_le_mul hr (by norm_num) (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  have vp := mul_val fp
  have vs : val (fsSh r s0) = Model.roundAt fmt (val s0 + val (r * d64 wC1h)) := add_val fs
  have ep := rn (val r * val (d64 wC1h))
  rw [← vp, c1h.2] at ep
  have es := rn (val s0 + val (r * d64 wC1h))
  rw [← vs] at es
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have l0 : (0 : ℝ) < Real.log 2 := by linarith only [l1]
  have cl : |3248660424278399 / 2251799813685248 * Real.log 2 - 1| ≤ 3 / 1000000 := by
    rw [abs_le]; constructor <;> linarith only [l1, l2]
  have lg := log_near hr
  have r2 : val r ^ 2 ≤ (3 / 1024) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  -- both cases of `InL`
  obtain ⟨s1, t1, e1⟩ : |val s0| ≤ 1100 ∧ |val ll| ≤ 1 / 2 ^ 41 ∧
      |val s0 + val ll + Real.logb 2 (1 + val r) - L| ≤ 1 / 2 ^ 60 := by
    rcases I.cs with ⟨s00, -, l00, eL⟩ | ⟨-, -, s1, t1, e1⟩
    · refine ⟨by rw [s00, abs_zero]; norm_num, l00.trans ?_, ?_⟩
      · linarith only [hr]
      · rw [s00, zero_add]; linarith only [eL, hr, r2]
    · exact ⟨s1, t1, by linarith only [e1, r2]⟩
  have G : Real.logb 2 (1 + val r) = Real.log (1 + val r) / Real.log 2 := rfl
  rw [G] at e1
  generalize Real.log (1 + val r) = g at *
  generalize val (r * d64 wC1h) = P at *
  generalize val (fsSh r s0) = S at *
  have rc : |val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1)| ≤ |val r| * (3 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left cl (abs_nonneg _)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)] at ep
  have P0 : |P| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub P (val r * (3248660424278399 / 2251799813685248))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)] at this
    linarith only [this, ep, hr, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100)]
  have a : |g / Real.log 2 - val r * (3248660424278399 / 2251799813685248)| ≤ 634 / 100000000 := by
    have e : g / Real.log 2 - val r * (3248660424278399 / 2251799813685248) =
        ((g - val r) - val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1)) / Real.log 2 := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos l0, div_le_iff₀ l0]
    have t := abs_sub (g - val r) (val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1))
    linarith only [t, lg, rc, r2, hr, l1]
  have t2 := abs_add_le (val s0) P
  obtain ⟨u1, u2⟩ := abs_le.1 es
  obtain ⟨u3, u4⟩ := abs_le.1 ep
  obtain ⟨u5, u6⟩ := abs_le.1 a
  obtain ⟨u7, u8⟩ := abs_le.1 t1
  obtain ⟨u9, u10⟩ := abs_le.1 e1
  have n : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
  rw [abs_le]
  constructor <;> linarith only [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, t2, s1, P0, hr, n]

/-- **`tl`** is below `1/64` for every `|y| ≤ 2048`. -/
private theorem tl_ok (nf : Bool) {L : ℝ} {y r s0 ll : Binary64} (H : InL L r s0 ll) (fy : Fin64 y)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2048) :
    Fin64 (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)) ∧ |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| < 1 / 64 := by
  obtain ⟨fs, fl, -, s1, s2, -, l2, -⟩ := fsLog_spec nf H
  have n := sh_near H fs
  have r2 : val r ^ 2 ≤ (3 / 1024) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) H.hr 2
  have cl : cL nf ≤ 5 := by unfold cL; split_ifs <;> norm_num
  have l : |val (fsLo nf r s0 ll)| ≤ 641 / 10 ^ 8 := by
    have t := abs_sub (val (fsSh r s0) + val (fsLo nf r s0 ll) - L) (val (fsSh r s0) - L)
    rw [show val (fsSh r s0) + val (fsLo nf r s0 ll) - L - (val (fsSh r s0) - L) = val (fsLo nf r s0 ll) by ring] at t
    have c := mul_le_mul (div_le_div_of_nonneg_right cl (by positivity : (0 : ℝ) ≤ 2 ^ 53)) r2 (sq_nonneg _) (by norm_num)
    linarith only [t, c, n, l2, s2]
  obtain ⟨-, -, fp, p⟩ := pd_ok nf fy fs y1 y2 s1 s2
  obtain ⟨f, e⟩ := ma_bd nf (D := 1314 / 100000) fy fl fp y2 l p (by norm_num) (by norm_num)
  exact ⟨f, e.trans_lt (by norm_num)⟩

/-- `th` against `X`. -/
theorem th_near {L X : ℝ} {y r s0 ll : Binary64} (nf : Bool) (H : InL L r s0 ll) (fy : Fin64 y)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2048) (hX : |X - val y * L| ≤ 1 / 2 ^ 90) :
    Fin64 (y * fsSh r s0) ∧ |val (y * fsSh r s0) - X| ≤ 1 / 70 := by
  obtain ⟨fs, -, -, s1, s2, -⟩ := fsLog_spec nf H
  have n := sh_near H fs
  obtain ⟨f, e, -⟩ := pd_ok nf fy fs y1 y2 s1 s2
  refine ⟨f, ?_⟩
  have m : |val y * (val (fsSh r s0) - L)| ≤ 2048 * (64 / 10 ^ 7) := by
    rw [abs_mul]; exact mul_le_mul y2 n (abs_nonneg _) (by norm_num)
  rw [show val (y * fsSh r s0) - X = (val (y * fsSh r s0) - val y * val (fsSh r s0)) + val y * (val (fsSh r s0) - L) -
    (X - val y * L) by ring]
  have t1 := abs_sub ((val (y * fsSh r s0) - val y * val (fsSh r s0)) + val y * (val (fsSh r s0) - L)) (X - val y * L)
  have t2 := abs_add_le (val (y * fsSh r s0) - val y * val (fsSh r s0)) (val y * (val (fsSh r s0) - L))
  linarith only [t1, t2, m, e, hX]

/-! ## Where the power is dropped -/

private theorem low8 (a : BitVec 64) : 0x8000000000000#64 + (a &&& 255#64) &&& 255#64 = a &&& 255#64 := by
  have h : ∀ n : ℕ, n &&& 255 = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_and, show (255#64).toNat = 255 from rfl,
    show (0x8000000000000#64).toNat = 2251799813685248 from rfl, h, h]
  omega

/-- The tail entries of the table are finite, for any word. -/
private theorem tt_ok {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (v : Binary64) :
    Fin64 (fsTt (fsExp E) v) ∧ |val (fsTt (fsExp E) v)| ≤ 1 / 2 ^ 53 := by
  obtain ⟨w, hw⟩ : ∃ w : BitVec 64, w = 0x8000000000000#64 + (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 255#64) :=
    ⟨_, rfl⟩
  have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 255#64).toNat < 256 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have e : fsTt (fsExp E) v = fsTt (fsExp E) (ExecFloat.Binary.ofNatBits w.toNat) := by
    unfold fsTt
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq, hw]
    generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) = a
    rw [low8]
  rw [e]
  have h := fsT_spec hE hE' (v := ExecFloat.Binary.ofNatBits w.toNat)
    (n := ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 255#64).toNat : ℤ)) (by rw [abs_le]; constructor <;> omega) (by
      rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), hw, BitVec.toNat_add]
      generalize (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 255#64).toNat = k at hn ⊢
      have : (0x8000000000000#64).toNat = 2251799813685248 := rfl
      rw [this]
      omega)
  exact ⟨h.2.1, h.2.2.2.2.1⟩

private theorem cs2 {w : ℕ} (h : ∃ q : ℚ, decodes w q = true ∧ |q| ≤ 2) : Fin64 (d64 w) ∧ |val (d64 w)| ≤ 2 := by
  obtain ⟨q, a, b⟩ := h
  obtain ⟨f, v⟩ := of_decodes a
  exact ⟨f, by rw [show val (d64 w) = q from v]; exact_mod_cast b⟩

private theorem ks : ∀ w ∈ [wLN, wE2, wE3, wE4, wE5], Fin64 (d64 w) ∧ |val (d64 w)| ≤ 2 := by
  intro w hw
  refine cs2 ⟨(ExecFloat.Binary.toRat? (d64 w)).getD 0, ?_⟩
  revert w; decide +kernel

/-- `q`, from bounds of `rr`, `re` and `re²`. -/
private theorem q_gen (nf : Bool) {rr tl Tt : Binary64} {A B C D X1 X4 X5 X : ℝ} (f1 : Fin64 rr) (f2 : Fin64 tl)
    (f3 : Fin64 Tt) (f4 : Fin64 (rr + tl)) (f5 : Fin64 ((rr + tl) * (rr + tl))) (h1 : |val rr| ≤ A) (h2 : |val tl| ≤ B)
    (h3 : |val Tt| ≤ C) (h4 : |val (rr + tl)| ≤ 2 ^ 42) (h5 : |val ((rr + tl) * (rr + tl))| ≤ D)
    (c1 : B * 2 + C + 1 / 2 ^ 190 ≤ X1) (c4 : D * (101 / 100 * 2 ^ 44) + 101 / 100 * 2 ^ 44 + 1 / 2 ^ 190 ≤ X4)
    (c5 : D * (101 / 100 * X4) + 101 / 100 * X1 + 1 / 2 ^ 190 ≤ X5) (c6 : A * 2 + 101 / 100 * X5 + 1 / 2 ^ 190 ≤ X)
    (b1 : X1 ≤ 2 ^ 800) (b4 : X4 ≤ 2 ^ 800) (b5 : X5 ≤ 2 ^ 800) (b6 : X ≤ 2 ^ 800) :
    Fin64 (fsq0 nf rr tl Tt) ∧ |val (fsq0 nf rr tl Tt)| ≤ 101 / 100 * X := by
  have L := ks wLN (by simp)
  have E2 := ks wE2 (by simp)
  have E3 := ks wE3 (by simp)
  have E4 := ks wE4 (by simp)
  have E5 := ks wE5 (by simp)
  unfold fsq0 fsQe
  obtain ⟨g1, x1⟩ := ma_bd nf f2 L.1 f3 h2 L.2 h3 c1 b1
  obtain ⟨g2, x2⟩ := ma_bd nf (D := 2 ^ 44) f4 E5.1 E4.1 h4 E5.2 E4.2 (by norm_num) (by norm_num)
  obtain ⟨g3, x3⟩ := ma_bd nf (D := 2 ^ 44) f4 E3.1 E2.1 h4 E3.2 E2.2 (by norm_num) (by norm_num)
  obtain ⟨g4, x4⟩ := ma_bd nf f5 g2 g3 h5 x2 x3 c4 b4
  obtain ⟨g5, x5⟩ := ma_bd nf f5 g4 g1 h5 x4 x1 c5 b5
  exact ma_bd nf f1 L.1 g5 h1 L.2 x5 c6 b6

/-- `q` is finite, whatever the power. -/
private theorem q_fin (nf : Bool) {rr tl Tt : Binary64} (f1 : Fin64 rr) (f2 : Fin64 tl) (f3 : Fin64 Tt)
    (h1 : |val rr| ≤ 2 ^ 40) (h2 : |val tl| ≤ 1) (h3 : |val Tt| ≤ 1) : Fin64 (fsq0 nf rr tl Tt) := by
  have s0 : |val rr + val tl| ≤ 2 ^ 41 := (abs_add_le _ _).trans (by norm_num at h1 ⊢; linarith only [h1, h2])
  have fe : Fin64 (rr + tl) := add_fin f1 f2 (big (s0.trans (by norm_num)))
  have re : |val (rr + tl)| ≤ 2 ^ 42 := by
    have e := rn (val rr + val tl)
    rw [← add_val fe] at e
    have := abs_sub_abs_le_abs_sub (val (rr + tl)) (val rr + val tl)
    norm_num at s0 e ⊢; linarith only [this, e, s0]
  have m2 : |val (rr + tl) * val (rr + tl)| ≤ 2 ^ 42 * 2 ^ 42 := by
    rw [abs_mul]; exact mul_le_mul re re (abs_nonneg _) (by norm_num)
  have f4 : Fin64 ((rr + tl) * (rr + tl)) := mul_fin fe fe (big (m2.trans (by norm_num)))
  have e2 : |val ((rr + tl) * (rr + tl))| ≤ 2 ^ 85 := by
    have e := rn (val (rr + tl) * val (rr + tl))
    rw [← mul_val f4] at e
    have := abs_sub_abs_le_abs_sub (val ((rr + tl) * (rr + tl))) (val (rr + tl) * val (rr + tl))
    have c : (2 : ℝ) ^ 42 * 2 ^ 42 * 2 + 1 / 2 ^ 200 ≤ 2 ^ 85 + 1 := by norm_num
    have c' : (2 : ℝ) ^ 42 * 2 ^ 42 * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 ≤ 2 ^ 85 := by norm_num
    have m3 := mul_le_mul_of_nonneg_right m2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 9007199254740992)
    linarith only [this, e, m3, c']
  exact (q_gen nf (X1 := 4) (X4 := 2 ^ 131) (X5 := 2 ^ 218) (X := 2 ^ 220) f1 f2 f3 fe f4 h1 h2 h3 re e2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- `q` is next to `0` for the power `1`. -/
private theorem q_zero (nf : Bool) {rr tl Tt : Binary64} (f1 : Z rr) (f2 : Z tl) (f3 : Z Tt) :
    Fin64 (fsq0 nf rr tl Tt) ∧ |val (fsq0 nf rr tl Tt)| ≤ 1 / 2 ^ 180 := by
  have r0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  have fe : Fin64 (rr + tl) := add_fin f1.1 f2.1 (by rw [f1.2, f2.2, add_zero, abs_zero]; positivity)
  have re : val (rr + tl) = 0 := by rw [add_val fe, f1.2, f2.2, add_zero, r0]
  have e2 := z_mul fe fe (.inl re)
  have z : ∀ {a : Binary64} {B : ℝ}, val a = 0 → 0 ≤ B → |val a| ≤ B := fun h hB => by rw [h, abs_zero]; exact hB
  obtain ⟨f, e⟩ := q_gen nf (A := 0) (B := 0) (C := 0) (D := 0) (X1 := 1 / 2 ^ 190) (X4 := 2 ^ 45) (X5 := 3 / 2 ^ 190)
    (X := 5 / 2 ^ 190) f1.1 f2.1 f3.1 fe e2.1 (z f1.2 le_rfl) (z f2.2 le_rfl) (z f3.2 le_rfl) (z re (by norm_num))
    (z e2.2 le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨f, e.trans (by norm_num)⟩

/-! ## The promise -/

/-- `(T, W, th)` stands for `2^(X + K)`, or for a power below `2^(t + 1/70)` that is dropped. -/
structure Pw (X K t : ℝ) (P : Binary64 × Binary64 × Binary64) : Prop where
  fT : Fin64 P.1
  fW : Fin64 P.2.1
  fth : Fin64 P.2.2
  near : |val P.2.2 - X| ≤ 1 / 70
  cs : (val P.2.2 < t ∧ val P.1 = 0 ∧ val P.2.1 = 0) ∨
    (t ≤ val P.2.2 ∧ (2 : ℝ) ^ (-882 : ℤ) ≤ val P.1 ∧ val P.1 ≤ 2 ^ (1022 : ℤ) ∧ |val P.2.1| ≤ 16 / 10000 * val P.1 ∧
      |(2 : ℝ) ^ (X + K) - (val P.1 + val P.2.1)| ≤ val P.1 * (1 / 2 ^ 55 - 1 / 2 ^ 62))

private theorem kE_small (nf : Bool) {t : ℝ} (ht : t ≤ 1 / 64) :
    kE nf t + 7 / 2 ^ 62 + 1 / 2 ^ 88 ≤ 1 / 2 ^ 55 - 1 / 2 ^ 61 := by
  unfold kE; split_ifs <;> linarith only [ht]

/-- The index of the shifted table entry. -/
private theorem idx {v : Binary64} {up : BitVec 64} {n k : ℤ} (hup : (up = 0#64 ∧ k = 0) ∨ (up = 0x10000#64 ∧ k = 256))
    (hn : |n + 256 * k| ≤ 261376)
    (h : (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    (ExecFloat.Binary.toNatBits (upV v up) : ℤ) % 4503599627370496 = 2251799813685248 + (n + 256 * k) := by
  have hv := toNatBits_lt64 v
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  rw [upV, toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases hup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (0#64).toNat = 0 from rfl]; omega
  · rw [show (0x10000#64).toNat = 65536 from rfl]; omega

/-- **The pair of a power**, for a logarithm `L ≠ 0`. -/
theorem pw_spec (nf : Bool) {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {y r s0 ll thr : Binary64} {up : BitVec 64} {L X t : ℝ} {k : ℤ} (H : InL L r s0 ll) (fy : Fin64 y)
    (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2048) (hX : |X - val y * L| ≤ 1 / 2 ^ 90)
    (hup : (up = 0#64 ∧ k = 0) ∨ (up = 0x10000#64 ∧ k = 256)) (ft : Fin64 thr) (vt : val thr = t)
    (t1 : -1155 ≤ t) (t2 : -880 ≤ t + k) (hi : X + k ≤ 900) : Pw X k t (pw nf E up thr y r s0 ll) := by
  obtain ⟨fth, near⟩ := th_near nf H fy y1 y2 hX
  obtain ⟨ftl, tl1⟩ := tl_ok nf H fy y1 y2
  obtain ⟨fs, fl, fm, s1, s2, l1, -, -, m1⟩ := fsLog_spec nf H
  have near' := near
  obtain ⟨near1, near2⟩ := abs_le.1 near'
  unfold pw
  by_cases c : y * fsSh r s0 < thr
  · -- dropped
    simp only [c, ite_true]
    have lt := (lt_iff fth ft).1 c
    have mb : |val (fsM nf r s0)| ≤ 1200 := by
      have a1 := abs_sub_abs_le_abs_sub (val (fsM nf r s0)) (val (fsSh r s0) + val (fsLo nf r s0 ll))
      have a2 := abs_add_le (val (fsSh r s0)) (val (fsLo nf r s0 ll))
      linarith only [a1, a2, m1, l1, s2]
    have ym : |val y * val (fsM nf r s0)| ≤ 2048 * 1200 := by
      rw [abs_mul]; exact mul_le_mul y2 mb (abs_nonneg _) (by norm_num)
    obtain ⟨fS, vS⟩ := wSH_spec
    obtain ⟨fv, ev⟩ := ma_err nf (M := 2 ^ 45) fy fm fS (ym.trans (by norm_num)) (by rw [vS]; norm_num) (by norm_num)
    change Fin64 (fsV nf y (fsM nf r s0)) at fv
    change |val (fsV nf y (fsM nf r s0)) - _| ≤ _ at ev
    generalize fsV nf y (fsM nf r s0) = v at *
    have d : |val v - val (d64 wSH44)| ≤ 2 ^ 23 := by
      have := abs_add_le (val v - (val y * val (fsM nf r s0) + val (d64 wSH44))) (val y * val (fsM nf r s0))
      rw [show val v - (val y * val (fsM nf r s0) + val (d64 wSH44)) + val y * val (fsM nf r s0) =
        val v - val (d64 wSH44) by ring] at this
      linarith only [this, ev, ym, (by norm_num : (2 : ℝ) ^ 45 / 2 ^ 51 + 1 / 2 ^ 198 + 2048 * 1200 ≤ 2 ^ 23)]
    have f1 : Fin64 (v - d64 wSH44) := sub_fin fv fS (big (d.trans (by norm_num)))
    have d1 : |val (v - d64 wSH44)| ≤ 2 ^ 24 := by
      have e := rn (val v - val (d64 wSH44))
      rw [← sub_val f1] at e
      have := abs_sub_abs_le_abs_sub (val (v - d64 wSH44)) (val v - val (d64 wSH44))
      norm_num at d ⊢; linarith only [this, e, d]
    have thb : |val (y * fsSh r s0)| ≤ 2 ^ 24 := by
      have m : |val y * val (fsSh r s0)| ≤ 2048 * 1101 := by
        rw [abs_mul]; exact mul_le_mul y2 s2 (abs_nonneg _) (by norm_num)
      obtain ⟨-, e, -⟩ := pd_ok nf fy fs y1 y2 s1 s2
      have := abs_sub_abs_le_abs_sub (val (y * fsSh r s0)) (val y * val (fsSh r s0))
      linarith only [this, e, m, (by norm_num : (2048 : ℝ) * 1101 + 1 / 2 ^ 31 ≤ 2 ^ 24)]
    have d2 : |val (y * fsSh r s0) - val (v - d64 wSH44)| ≤ 2 ^ 25 := (abs_sub _ _).trans (by
      norm_num at d1 thb ⊢; linarith only [d1, thb])
    have f2 : Fin64 (y * fsSh r s0 - (v - d64 wSH44)) := sub_fin fth f1 (big (d2.trans (by norm_num)))
    have d3 : |val (y * fsSh r s0 - (v - d64 wSH44))| ≤ 2 ^ 40 := by
      have e := rn (val (y * fsSh r s0) - val (v - d64 wSH44))
      rw [← sub_val f2] at e
      have := abs_sub_abs_le_abs_sub (val (y * fsSh r s0 - (v - d64 wSH44))) (val (y * fsSh r s0) - val (v - d64 wSH44))
      norm_num at d2 ⊢; linarith only [this, e, d2]
    obtain ⟨fT, vT⟩ := tt_ok hE hE' (upV v up)
    have fq := q_fin nf f2 ftl fT d3 (tl1.le.trans (by norm_num)) (vT.trans (by norm_num))
    have z : Z (d64 0) := by
      have := of_decodes (w := 0) (q := 0) (by decide +kernel)
      exact ⟨this.1, by rw [show val (d64 0) = ((0 : ℚ) : ℝ) from this.2]; norm_num⟩
    have w := z_mul z.1 fq (.inl z.2)
    exact ⟨z.1, w.1, fth, near, .inl ⟨vt ▸ lt, z.2, w.2⟩⟩
  · simp only [c, ite_false]
    have ge : t ≤ val (y * fsSh r s0) := by
      rw [← vt]; exact not_lt.1 fun h => c ((lt_iff fth ft).2 h)
    have k0 : (0 : ℝ) ≤ k := by rcases hup with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    have a1 : |val (y * fsSh r s0)| < 1160 := by
      rw [abs_lt]; constructor <;> linarith only [ge, t1, near2, hi, k0]
    obtain ⟨n, c4, fr, ftl', er, c3, m1⟩ := idx_wide nf H fy y1 (y2.trans (by norm_num)) hX a1 tl1 fth
    obtain ⟨x1, x2⟩ := abs_le.1 c3
    obtain ⟨z1, z2⟩ := abs_lt.1 tl1
    have hn : |n + 256 * k| ≤ 261376 := by
      have g1 : (n : ℝ) + 256 * k ≤ 261376 := by linarith only [x1, z2, near2, hi]
      have g2 : (-261376 : ℝ) ≤ n + 256 * k := by linarith only [x2, z1, ge, t2]
      rw [abs_le]
      exact ⟨by exact_mod_cast g2, by exact_mod_cast g1⟩
    obtain ⟨fT, fTt, T0, T1, T2, T3⟩ := fsT_spec hE hE' hn (idx hup hn c4)
    rw [show ((n + 256 * k : ℤ) : ℝ) / 256 = n / 256 + k by push_cast; ring] at T3
    obtain ⟨fq, q1, q2⟩ := fsq0_spec nf fr ftl' fTt er c3 tl1.le T2 m1
    have cl : cM nf / 2 ^ 53 * |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| ≤
        811 / 100 / 2 ^ 53 * |val (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))| := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (abs_nonneg _)
      unfold cM; split_ifs <;> norm_num
    have hV := (fk_up T0 T3 tl1 c3 (m1.trans (by linarith only [cl])) q2).trans
      (mul_le_mul_of_nonneg_left (kE_small nf tl1.le) T0.le)
    generalize fsT (fsExp E) (upV (fsV nf y (fsM nf r s0)) up) = T at *
    generalize fsq0 nf (y * fsSh r s0 - (fsV nf y (fsM nf r s0) - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))
      (fsTt (fsExp E) (upV (fsV nf y (fsM nf r s0)) up)) = q at *
    clear T3 T2 fTt cl er c3 q2 c4 fr ftl' m1
    -- the product `T·q`
    have aT : |val T * val q| ≤ val T * (15 / 10000) := by
      rw [abs_mul, abs_of_pos T0]; exact mul_le_mul_of_nonneg_left q1 T0.le
    have fW : Fin64 (T * q) := mul_fin fT fq (aT.trans ((mul_le_mul_of_nonneg_right T1 (by norm_num)).trans (by
      exact (mul_le_of_le_one_right (two_zpow_pos _).le (by norm_num)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))))
    have low : (2 : ℝ) ^ (-882 : ℤ) ≤ val T := by
      have h1 : (2 : ℝ) ^ (-881 : ℤ) ≤ (2 : ℝ) ^ (X + k) := by
        rw [← Real.rpow_intCast]
        exact Mathri.Real.two_rpow_le (by push_cast; linarith only [ge, near2, t2])
      have h2 : (2 : ℝ) ^ (-881 : ℤ) = 2 * 2 ^ (-882 : ℤ) := by
        rw [show (-881 : ℤ) = 1 + -882 by norm_num, zpow_add₀ (by norm_num), zpow_one]
      have h3 := (abs_le.1 hV).2
      have h4 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) q1) T0.le
      linarith only [h1, h2, h3, h4, T0]
    have e : |val (T * q) - val T * val q| ≤ 1 / 2 ^ 53 * |val T * val q| + 1 / 2 ^ 100 * val T := by
      rw [mul_val fW]
      have r := roundAt_err (val T * val q)
      rw [show u = 1 / 2 ^ 53 by norm_num] at r
      have h : η ≤ 1 / 2 ^ 100 * val T := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
        rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [r, h]
    refine ⟨fT, fW, fth, near, .inr ⟨ge, low, T1, ?_, ?_⟩⟩
    · have := abs_sub_abs_le_abs_sub (val (T * q)) (val T * val q)
      linarith only [this, e, aT, T0]
    · have := abs_sub_le ((2 : ℝ) ^ (X + k)) (val T * (1 + val q)) (val T + val (T * q))
      rw [show val T * (1 + val q) - (val T + val (T * q)) = -(val (T * q) - val T * val q) by ring, abs_neg] at this
      linarith only [this, hV, e, aT, T0]

/-- **The power `1`**, from a logarithm of zeros. -/
theorem pw_one (nf : Bool) {E : List (BitVec 64)} (hZ : TabZ E) {y r s0 ll thr : Binary64} {t : ℝ} (hr : Z r)
    (hs : Z s0) (hl : Z ll) (fy : Fin64 y) (y2 : |val y| ≤ 2048) (ft : Fin64 thr) (vt : val thr = t) (t0 : t ≤ 0) :
    Pw 0 0 t (pw nf E 0#64 thr y r s0 ll) := by
  obtain ⟨zs, zl, zm⟩ := z_log nf hr hs hl
  have th := z_mul fy zs.1 (.inr zs.2)
  have fp : Fin64 (pdTP nf y (fsSh r s0) (y * fsSh r s0)) ∧ |val (pdTP nf y (fsSh r s0) (y * fsSh r s0))| ≤ 1 := by
    have h := pdTP_spec nf fy zs.1 (y2.trans (by norm_num)) (by rw [zs.2, abs_zero]; norm_num)
      (by rw [zs.2, mul_zero, abs_zero]; norm_num)
    refine ⟨h.2.1, ?_⟩
    have e := h.2.2
    rw [th.2, zs.2, mul_zero, sub_zero, sub_zero] at e
    exact e.trans (by norm_num)
  have ftl : Fin64 (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)) :=
    (ma_bd nf (D := 2) fy zl.1 fp.1 y2 (by rw [zl.2, abs_zero]) fp.2 (by norm_num) (by norm_num)).1
  have tl := z_tl nf fy zs.1 zl.1 (.inr ⟨zs.2, zl.2⟩) ftl
  have v := v_shift nf fy zm.1 (by rw [zm.2, mul_zero, abs_zero]; positivity)
  have fS := wSH_spec.1
  have d0 : Z (d64 wSH44 - d64 wSH44) := by
    have f : Fin64 (d64 wSH44 - d64 wSH44) := sub_fin fS fS (by rw [sub_self, abs_zero]; positivity)
    exact ⟨f, by rw [sub_val f, sub_self]; exact roundAt_of_onGrid onGrid_zero⟩
  have rr : Z (y * fsSh r s0 - (d64 wSH44 - d64 wSH44)) := by
    have f : Fin64 (y * fsSh r s0 - (d64 wSH44 - d64 wSH44)) := sub_fin th.1 d0.1 (by
      rw [th.2, d0.2, sub_zero, abs_zero]; positivity)
    exact ⟨f, by rw [sub_val f, th.2, d0.2, sub_zero]; exact roundAt_of_onGrid onGrid_zero⟩
  have u : upV (d64 wSH44) 0#64 = d64 wSH44 := by
    rw [upV, BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    exact ExecFloat.Binary.ofNatBits_toNatBits _
  have z0 : Z (d64 0) := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [show val (d64 0) = ((0 : ℚ) : ℝ) from this.2]; norm_num⟩
  have c : ¬ y * fsSh r s0 < thr := fun h => by
    have := (lt_iff th.1 ft).1 h
    rw [th.2, vt] at this; linarith only [this, t0]
  unfold pw
  simp only [c, ite_false, v, u, hZ.1, hZ.2]
  obtain ⟨fq, q1⟩ := q_zero nf rr tl z0
  generalize fsq0 nf (y * fsSh r s0 - (d64 wSH44 - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll)) (d64 0) = q at *
  obtain ⟨f1, v1⟩ := one_val64
  have m : |val (d64 0x3ff0000000000000) * val q| ≤ 1 / 2 ^ 180 := by rw [v1, one_mul]; exact q1
  have fW : Fin64 (d64 0x3ff0000000000000 * q) := mul_fin f1 fq (m.trans (by norm_num))
  have w : |val (d64 0x3ff0000000000000 * q)| ≤ 1 / 2 ^ 170 := by
    have e := rn (val (d64 0x3ff0000000000000) * val q)
    rw [← mul_val fW] at e
    have := abs_sub_abs_le_abs_sub (val (d64 0x3ff0000000000000 * q)) (val (d64 0x3ff0000000000000) * val q)
    exact le_trans (by linarith only [this, e, m]) (by norm_num :
      (1 : ℝ) / 2 ^ 180 * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 170)
  refine ⟨f1, fW, th.1, by rw [th.2]; norm_num, .inr ⟨by rw [th.2]; exact t0, ?_, ?_, ?_, ?_⟩⟩
  · rw [v1, ← zpow_zero (2 : ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [v1]; norm_num
  · rw [v1]; exact w.trans (by norm_num)
  · rw [v1, add_zero, Real.rpow_zero, show (1 : ℝ) - (1 + val (d64 0x3ff0000000000000 * q)) =
      -val (d64 0x3ff0000000000000 * q) by ring, abs_neg]
    exact w.trans (by norm_num)

end Mathri.Special.F64.PowPair
