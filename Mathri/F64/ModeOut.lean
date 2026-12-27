/-
The two ways a program of every rounding mode ends, from a double-double `h + l` close to its value `y`:

* `fixDD` (`Mathri.F64.ModeDD`): a faithful result, for an error below `2^-54`;
* `zivDD`: with `lb = h + (l - e·h)` and `ub = h + (l + e·h)`, `y` rounded in the mode if they are equal,
  and NaN, undecided, if not (`zivDD_spec`): a fast path of `Mathri.AltDir64`.
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

set_option exponentiation.threshold 2000

/-- `y` rounded in the mode `m` from `h + l`, `E` the relative width of the test; or NaN. -/
def zivDD (m : Mode) (E h l : Binary64) : Binary64 :=
  let lb := ExecFloat.Binary.add h (ExecFloat.Binary.fma h (-E) l m) m
  let ub := ExecFloat.Binary.add h (ExecFloat.Binary.fma h E l m) m
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)
    then lb else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- A real away from zero and from overflow, rounded in the mode `m`, as `IsRound`. -/
theorem isRound_mid {m : Mode} {y : ℝ} {z : Binary64} (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt y m) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |y|) (h2 : |y| ≤ 2 ^ (900 : ℤ)) :
    IsRound m y z := by
  have g1 : OnGrid ((2 : ℝ) ^ (-900 : ℤ)) := by simpa using onGrid_of_int 1 (-900) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (900 : ℤ)) := by simpa using onGrid_of_int 1 900 (by norm_num) (by norm_num)
  have p1 := two_zpow_pos (-900)
  have p2 : (2 : ℝ) ^ (900 : ℤ) ≤ maxR := by
    rw [maxR, posMax_eq]
    calc (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  have key : |Model.roundAt fmt y m| ≤ maxR ∧ Model.roundAt fmt y m ≠ 0 := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1 h2
      obtain ⟨a, b⟩ := roundAtM_between m g1 g2 h1 h2
      exact ⟨by rw [abs_of_pos (p1.trans_le a)]; exact b.trans p2, (p1.trans_le a).ne'⟩
    · rw [abs_of_nonpos h] at h1 h2
      obtain ⟨a, b⟩ := roundAtM_between m (onGrid_neg g2) (onGrid_neg g1)
        (by linarith only [h2] : -(2 : ℝ) ^ (900 : ℤ) ≤ y) (by linarith only [h1])
      have hn : Model.roundAt fmt y m < 0 := by linarith only [b, p1]
      exact ⟨by rw [abs_of_neg hn]; linarith only [a, p2], hn.ne⟩
  unfold IsRound
  rw [ite_eq_left key.1]
  exact ⟨fz, vz, fun h => absurd h key.2⟩

/-- **The rounding test in any mode**: for `h + l` within `B·|y|` of `y` and `B` with the test's own
roundings below its width `e`, NaN or `y` rounded in the mode `m`. -/
theorem zivDD_spec (m : Mode) {E h l : Binary64} {y e B : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fE : Fin64 E) (hE : val E = e) (he1 : e ≤ 1 / 2 ^ 54) (hB0 : 0 ≤ B)
    (hBe : B + 34 / 2 ^ 69 ≤ 999 / 1000 * e)
    (hy : |val h + val l - y| ≤ B * |y|) (hl : |val l| ≤ 1 / 4000 * |y|)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |y|) (h2 : |y| ≤ 2 ^ (900 : ℤ)) :
    zivDD m E h l = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m y (zivDD m E h l) := by
  unfold zivDD
  dsimp only
  split_ifs with hc
  swap
  · exact .inl rfl
  right
  have he0 : 0 ≤ e := by linarith only [hB0, hBe]
  have hy0 : 0 < |y| := (two_zpow_pos _).trans_le h1
  have hBy : B * |y| ≤ 1 / 2 ^ 54 * |y| :=
    mul_le_mul_of_nonneg_right (by linarith only [hB0, hBe, he1, he0]) hy0.le
  have big : 8 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ 1 / 2 ^ 80 * |y| := by
    have : 2 * η ≤ 1 / 2 ^ 80 * 2 ^ (-900 : ℤ) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have h2' := h2
  generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
  have hHlo : 9997 / 10000 * |y| ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub y (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, hy, hBy, hl, hy0]
  have hHhi : |val h| ≤ 10003 / 10000 * |y| := by
    have a := abs_le_of_sub hy
    have b : |val h| ≤ |val h + val l| + |val l| := by
      have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
    linarith only [a, b, hBy, hl, hy0]
  have hHe : |val h * e| ≤ 1 / 2 ^ 53 * |y| := by
    rw [abs_mul, abs_of_nonneg he0]
    have := mul_le_mul hHhi he1 he0 (by positivity : (0 : ℝ) ≤ 10003 / 10000 * |y|)
    linarith only [this, hy0]
  -- the two ends
  have key : ∀ {F : Binary64} {f : ℝ}, Fin64 F → val F = f → |val h * f| ≤ 1 / 2 ^ 53 * |y| →
      Fin64 (ExecFloat.Binary.add h (ExecFloat.Binary.fma h F l m) m) ∧ ∃ d : ℝ,
        val (ExecFloat.Binary.add h (ExecFloat.Binary.fma h F l m) m) = Model.roundAt fmt (val h + d) m ∧
        |d - (val h * f + val l)| ≤ 33 / 2 ^ 69 * |y| := by
    intro F f fF vF hf
    have m1 : |val h * f + val l| ≤ 1 / 3999 * |y| :=
      (abs_add_le _ _).trans (by linarith only [hf, hl, hy0])
    obtain ⟨g, v⟩ := fmaM_val m fh fF fl (by rw [vF]; linarith only [m1, h2, big, hy0])
    have ev := roundAtM_err m (val h * f + val l)
    rw [vF] at v
    rw [← v, u_eq] at ev
    have ev' : |val (ExecFloat.Binary.fma h F l m) - (val h * f + val l)| ≤ 33 / 2 ^ 69 * |y| := by
      linarith only [ev, m1, hη, hy0]
    have b := abs_le_of_sub ev'
    obtain ⟨g2, v2⟩ := addM_spec m fh g (by
      refine (abs_add_le _ _).trans ?_; linarith only [b, m1, hHhi, h2, big, hy0])
    exact ⟨g2, _, v2, ev'⟩
  obtain ⟨f1, d1, v1, r1⟩ := key (neg_fin fE) (by rw [val_neg fE, hE]) (by rw [mul_neg, abs_neg]; exact hHe)
  obtain ⟨f2, d2, v2, r2⟩ := key fE hE hHe
  have heq : val (ExecFloat.Binary.add h (ExecFloat.Binary.fma h (-E) l m) m) =
      val (ExecFloat.Binary.add h (ExecFloat.Binary.fma h E l m) m) := by
    have h1 := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.fma h (-E) l m) m),
      h1, ExecFloat.Binary.ofNatBits_toNatBits]
  refine isRound_mid f1 ?_ h1 h2'
  rw [v1, v2] at heq
  rw [v1]
  rw [abs_le] at r1 r2 hy
  have hBy2 : (B + 34 / 2 ^ 69) * |y| ≤ 999 / 1000 * e * |y| := mul_le_mul_of_nonneg_right hBe hy0.le
  have heH : 999 / 1000 * e * |y| ≤ e * |val h| := by
    have := mul_le_mul_of_nonneg_left hHlo he0
    linarith only [this, mul_nonneg he0 hy0.le]
  rcases lt_trichotomy (val h) 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at heH
    rw [heq]
    exact (roundAtM_squeeze m (by linarith only [r2, heH, hBy2, hy, hy0])
      (by linarith only [r1, heH, hBy2, hy, hy0]) heq.symm).symm
  · rw [h0, abs_zero] at hHlo; linarith only [hHlo, hy0]
  · rw [abs_of_pos hp] at heH
    exact (roundAtM_squeeze m (by linarith only [r1, heH, hBy2, hy, hy0])
      (by linarith only [r2, heH, hBy2, hy, hy0]) heq).symm

/-! ## The programs, in the context `[l, h, …]` -/

section

variable {Γ : List Ty}

/-- `fixDD`. -/
def fixDDIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "y + 2*e with e the error of y = h + l: within an ulp of the result in every \
      rounding mode.") <|
    .let_ "y" (.add64 (v# 1) (v# 0))
  (.let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.add64 (v# 1) (.add64 (v# 0) (v# 0))))

theorem fixDDIR_evalM (m : Mode) (pool : Nat → Binary32) (h l : Binary64) (ρ : Env Γ) :
    fixDDIR.evalM m pool (.cons l (.cons h ρ)) = fixDD m h l := rfl

/-- `zivDD`, `wE` the word of `E`. -/
def zivDDIR (wE : Nat) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If they \
      differ, return NaN (undecided).") <|
    .let_ "lb" (.add64 (v# 1) (.fma64 (v# 1) (.neg64 (.f64 wE)) (v# 0)))
  (.let_ "ub" (.add64 (v# 2) (.fma64 (v# 2) (.f64 wE) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64))))

theorem zivDDIR_evalM (m : Mode) (pool : Nat → Binary32) (wE : Nat) (h l : Binary64) (ρ : Env Γ) :
    (zivDDIR wE).evalM m pool (.cons l (.cons h ρ)) =
      zivDD m (ExecFloat.Binary.ofNatBits wE) h l := by
  simp only [zivDDIR, Exp.evalM, Env.get, zivDD, decide_eq_true_eq]

end

end Mathri.F64
