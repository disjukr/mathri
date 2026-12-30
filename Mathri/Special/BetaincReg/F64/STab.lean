/-
**The program's `S`** for `-3/20 ≤ w ≤ 0`: within `4.54 u` of the table of `Mathri.Special.BetaincReg.F64.UniOK` (`spF_ok`), `2 u` from the words
(`sp_near`) and the rest from the rounding.
-/
module

public import Mathri.Special.BetaincReg.F64.SFn
public import Mathri.Special.BetaincReg.F64.UniCheck
public import Mathri.Special.BetaincReg.F64.UniData
import Mathri.Special.BetaincReg.F64.SProgOK
import Mathri.Special.BetaincReg.F64.Cert.SW
import Mathri.Special.BetaincReg.F64.Cert.SP0
import Mathri.Special.BetaincReg.F64.Cert.SP1
import Mathri.Special.BetaincReg.F64.Cert.SN0
import Mathri.Special.BetaincReg.F64.Cert.SN1
import Mathri.Special.BetaincReg.F64.Cert.SN2
import Mathri.Special.BetaincReg.F64.Cert.SRT
import Mathri.Special.BetaincReg.F64.Cert.SRF
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem sp_near {c m w : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 16) (m0 : -1 < m) (m1 : m < 1) (w0 : -(3 / 20) < w) (w1 : w ≤ 0) :
    |sT sA c w m - spR (32 * c - 1) m (13 * w / 2)| ≤ 1 / 2 ^ 52 := by
  have hw : (⟨0, -3, 1, 20⟩ : Iv).In w := Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [w1]) (by push_cast; linarith only [w0])
  have hp : 0 ≤ m → (⟨0, 1, 1, 1⟩ : Iv).In m := fun h =>
    Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [h]) (by push_cast; linarith only [m1])
  have hn : m ≤ 0 → (⟨0, -1, 1, 1⟩ : Iv).In m := fun h =>
    Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [h]) (by push_cast; linarith only [m0])
  have lo : c ≤ 1 / 32 → (⟨1, 0, 32, 1⟩ : Iv).In c := fun h =>
    Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [h]) (by push_cast; linarith only [c0])
  have hi : 1 / 32 < c → (⟨1, 1, 16, 32⟩ : Iv).In c := fun h =>
    Iv.in_down (by norm_num) (by norm_num) (by push_cast; linarith only [c1]) (by push_cast; linarith only [h])
  rcases le_or_gt 0 m with h | h <;> rcases le_or_gt c (1 / 32) with k | k
  · exact sTBox_spec kSW kSP0 (by norm_num) hw (hp h) (lo k)
  · exact sTBox_spec kSW kSP1 (by norm_num) hw (hp h) (hi k)
  · rcases lt_or_ge m (-1 / 2) with g | g
    · exact sTBox_spec kSW kSN2 (by norm_num) hw
        (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [m0]) (by push_cast; linarith only [g])) (lo k)
    · exact sTBox_spec kSW kSN1 (by norm_num) hw
        (Iv.in_up (by norm_num) (by norm_num) (by push_cast; linarith only [g]) (by push_cast; linarith only [h])) (lo k)
  · exact sTBox_spec kSW kSN0 (by norm_num) hw (hn h.le) (hi k)

variable {b : Bool} {x y z C M W : Binary64} {X Y Z : ℝ}

theorem muA_good {a c v : SL.AV} (h : muA a c = some v) (g1 : a.Good 1 x X) (g2 : c.Good 1 y Y) : v.Good 1 (x * y) (X * Y) := by
  obtain ⟨rs, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, rfl⟩ : ∃ t, rs = v :: t := by
    cases rs with
    | nil => simp at h2
    | cons a t => exact ⟨t, by simp at h2; rw [h2]⟩
  have g : SL.Goods 1 [a, c] [x, y] [X, Y] := ⟨g1, g2, trivial⟩
  simpa [SL.run, SL.irun, SL.Op.eval, SL.Op.ideal, SL.Arg.get, SL.Arg.ideal] using SL.absRun_last cfg_ok g h1

theorem scA_good {a q v : SL.AV} {p : Bool × List (BitVec 64)} (h : spcA b a q p = some v) (g1 : a.Good 1 W Z) (g2 : q.Good 1 (W * W) (Z * Z)) :
    v.Good 1 (scF b W p) (scR Z p) := by
  obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have gc := hA_good (b := b) g2 (fun w _ hw => cA_good w _ hw) p.2 h1
  unfold scF scR
  split_ifs at h2 ⊢ with t
  · rw [mul_comm Z]; exact muA_good h2 gc g1
  · obtain rfl := Option.some.inj h2; exact gc

/-- **The program's `S`.** -/
theorem spF_ok (b : Bool) {c m w : ℝ} (c0 : 0 < c) (c1 : c ≤ 1 / 16) (m0 : -1 < m) (m1 : m < 1) (w0 : -(3 / 20) < w) (w1 : w ≤ 0)
    (fC : Fin64 C) (fM : Fin64 M) (fW : Fin64 W) (eC : |val C - (32 * c - 1)| ≤ 5005 / 1000 / 2 ^ 53) (eM : |val M - m| ≤ 3015 / 1000 / 2 ^ 53)
    (eW : |val W - 13 * w / 2| ≤ 605 / 100 / 2 ^ 53) :
    Fin64 (spF b C M W) ∧ |val (spF b C M W) - sT sA c w m| ≤ 455 / 100 / 2 ^ 53 ∧ |val (spF b C M W)| ≤ 366 / 1000 := by
  have hR : spE b (501 * 2 ^ 203 / 100) (302 * 2 ^ 203 / 100) (61 * 2 ^ 203 / 10) (365 * 2 ^ 256 / 1000) (255 * 2 ^ 203 / 100) = true := by
    cases b
    · exact kSRF
    · exact kSRT
  obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 hR
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  obtain ⟨⟨rp, rm⟩, re⟩ := h2
  obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.1 h1
  have g1 : (avB (2 ^ 256) (501 * 2 ^ 203 / 100)).Good 1 C (32 * c - 1) :=
    avB_good fC (abs_le.2 (by constructor <;> norm_num <;> linarith only [c0, c1])) (eC.trans (by norm_num))
  have g2 : (avB (2 ^ 256) (302 * 2 ^ 203 / 100)).Good 1 M m := avB_good fM (abs_le.2 (by constructor <;> norm_num <;> linarith only [m0, m1])) (eM.trans (by norm_num))
  have k : |13 * w / 2| ≤ 39 / 40 := abs_le.2 ⟨by linarith only [w0], by linarith only [w1]⟩
  have g3 : (avB (39 * 2 ^ 256 / 40 + 1) (61 * 2 ^ 203 / 10)).Good 1 W (13 * w / 2) := avB_good fW (k.trans (by norm_num)) (eW.trans (by norm_num))
  have gQ := muA_good hQ g3 g3
  have g := hA_good (b := b) g1 (fun l _ hl => hA_good (b := b) g2 (fun p _ hp => scA_good hp g3 gQ) l hl) spT h
  have m' := g.2.m
  have e' := g.2.e
  rw [rp, pow_zero, mul_one, SL.S_eq] at m' e'
  change |spR (32 * c - 1) m (13 * w / 2)| * _ ≤ _ at m'
  change |val (spF b C M W) - spR (32 * c - 1) m (13 * w / 2)| * _ ≤ _ at e'
  have rm' : (r.m : ℝ) ≤ 365 * 2 ^ 256 / 1000 := (Nat.cast_le.2 rm).trans (Nat.cast_div_le.trans (by norm_num))
  have re' : (r.e : ℝ) ≤ 255 * 2 ^ 203 / 100 := (Nat.cast_le.2 re).trans (Nat.cast_div_le.trans (by norm_num))
  have n := sp_near c0 c1 m0 m1 w0 w1
  generalize spR (32 * c - 1) m (13 * w / 2) = s at *
  have u1 : |s| ≤ 365 / 1000 := by
    refine le_of_mul_le_mul_right (m'.trans (rm'.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < 2 ^ 256); ring
  have u2 : |val (spF b C M W) - s| ≤ 255 / 100 / 2 ^ 53 := by
    refine le_of_mul_le_mul_right (e'.trans (re'.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  refine ⟨g.1, ?_, ?_⟩
  · have t := abs_sub_le (val (spF b C M W)) s (sT sA c w m)
    rw [abs_sub_comm s] at t
    refine t.trans ((add_le_add u2 n).trans ?_); norm_num
  · have t := abs_add_le (val (spF b C M W) - s) s
    rw [sub_add_cancel] at t
    refine t.trans ((add_le_add u2 u1).trans ?_); norm_num

end Mathri.Special.BetaincReg.F64
