/-
The exponent at `x = a·2^k`, where the difference `d` is zero: each part is then exactly zero.
-/
module

public import Mathri.Special.GammaInc.LogKer
public import Mathri.Special.GammaInc.SumKer
public import Mathri.Special.GammaInc.Quot
import Mathri.Special.GammaInc.ExpReal
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `r - log(1 + r)`. -/
def zPair (b : Bool) (y l : Binary64) : Binary64 × Binary64 :=
  if b then ((SL.run gkF [y, l]).getD 3 (SL.word 0), (SL.run gkF [y, l]).getD 0 (SL.word 0))
  else ((SL.run gkN [y, l]).getD 5 (SL.word 0), (SL.run gkN [y, l]).getD 0 (SL.word 0))

private theorem ok1' : SL.Cfg.Ok ⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 0⟩ (1 : ℝ) := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; norm_num, .inr (by norm_num)⟩

private theorem zg {x : Binary64} (f : Fin64 x) (h : val x = 0) : SL.AV.Good 1 ⟨0, 0, 0, 0, 0⟩ x 0 :=
  av_good f (by simp) (by simp) (by simp [h]) fun _ => ⟨0, by simp [h]⟩

/-- A value whose bounds are zero. -/
private theorem out0 {x : Binary64} {X : ℝ} {l : ℝ} (h : Fin64 x ∧ |X| ≤ ((0 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ∧ l ≤ |X| ∧ |val x - X| ≤ ((0 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0) :
    Fin64 x ∧ val x = 0 := by
  obtain ⟨f, a, -, c⟩ := h
  rw [Nat.cast_zero, zero_div, zero_mul] at a c
  have e := abs_eq_zero.1 (le_antisymm a (abs_nonneg _))
  rw [e, sub_zero] at c
  exact ⟨f, abs_eq_zero.1 (le_antisymm c (abs_nonneg _))⟩

private theorem resid_zero (b : Bool) {h a n : Binary64} (fh : Fin64 h) (fa : Fin64 a) (fn : Fin64 n) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 498) (h0 : val h = 0)
    (n0 : val n = 0) : Fin64 (resid b h a n) ∧ val (resid b h a n) = 0 := by
  have g : SL.Goods 1 [⟨0, 0, 0, 0, 0⟩, ⟨94758184344525691842589080106353915726128296943157752144717531617800961467674370503593652882607817257720198406807316479868870852301929589321550737002025216015896910157522577243058183937475491017166931103132108688408987234729984, 0, 0, 0, 52⟩, ⟨0, 0, 0, 0, 0⟩] [h, a, n] [0, val a, 0] :=
    ⟨zg fh h0, av_good fa (by rw [abs_of_pos (by linarith only [h1])]; push_cast; linarith only [h2]) (by simp) (by simp)
      fun _ => grid_of_ge (onGrid_val fa) (j := 0) (by rw [abs_of_pos (by linarith only [h1])]; simpa using h1), zg fn n0, trivial⟩
  cases b
  · have k := out0 (SL.chk_spec ok1' g (os := [.dek2 (.v 0) (.v 1), .sub (.v 4) (.v 1), .sub (.v 0) (.v 1)]) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))
    simp only [SL.run, SL.Op.eval, SL.Arg.get, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ] at k
    simp only [resid, mulE, Bool.false_eq_true, ite_false]
    exact k
  · have k := out0 (SL.chk_spec ok1' g (os := [.fma (.n 0) (.v 1) (.v 2)]) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))
    simp only [resid, ite_true]
    exact k

private theorem mul0 {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val x = 0) : Fin64 (x * y) ∧ val (x * y) = 0 := by
  obtain ⟨f, v⟩ := mul_ok fx fy (by rw [h, zero_mul, abs_zero]; positivity)
  exact ⟨f, by rw [v, h, zero_mul]; exact roundAt_of_onGrid onGrid_zero⟩

/-- A quotient of zero. -/
theorem quot_zero (b : Bool) {n m a ia : Binary64} (fn : Fin64 n) (fm : Fin64 m) (fa : Fin64 a) (fi : Fin64 ia) (h1 : 1 ≤ val a) (h2 : val a ≤ 2 ^ 498)
    (n0 : val n = 0) (m0 : val m = 0) : (Fin64 (quot b n a ia).1 ∧ val (quot b n a ia).1 = 0) ∧ (Fin64 (quot b n a ia).2 ∧ val (quot b n a ia).2 = 0) ∧
      (Fin64 (quot2 b n m a ia).1 ∧ val (quot2 b n m a ia).1 = 0) ∧ Fin64 (quot2 b n m a ia).2 ∧ val (quot2 b n m a ia).2 = 0 := by
  have a := mul0 fn fi n0
  have r := resid_zero b a.1 fa fn h1 h2 a.2 n0
  obtain ⟨f3, v3⟩ := add_ok r.1 fm (by rw [r.2, m0, add_zero, abs_zero]; positivity)
  rw [r.2, m0, add_zero, roundAt_of_onGrid onGrid_zero] at v3
  exact ⟨a, mul0 r.1 fi r.2, a, mul0 f3 fi v3⟩

private theorem zPair_zero (b : Bool) {y l : Binary64} (h1 : Fin64 y ∧ val y = 0) (h2 : Fin64 l ∧ val l = 0) :
    (Fin64 (zPair b y l).1 ∧ val (zPair b y l).1 = 0) ∧ Fin64 (zPair b y l).2 ∧ val (zPair b y l).2 = 0 := by
  have g : SL.Goods 1 [⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩] [y, l] [0, 0] := ⟨zg h1.1 h1.2, zg h2.1 h2.2, trivial⟩
  cases b
  · exact ⟨out0 (SL.chk_spec ok1' g (os := gkN) (i := 5) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel)), out0 (SL.chk_spec ok1' g (os := gkN) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))⟩
  · exact ⟨out0 (SL.chk_spec ok1' g (os := gkF) (i := 3) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel)), out0 (SL.chk_spec ok1' g (os := gkF) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))⟩

private theorem rPair_zero (b : Bool) {iv ci dh dl : Binary64} (f1 : Fin64 iv) (f2 : Fin64 ci) (f3 : Fin64 dh) (f4 : Fin64 dl) (h1 : val iv = 1)
    (h2 : val ci = 0) (h3 : val dh = 0) (h4 : val dl = 0) :
    (Fin64 (rPair b iv ci dh dl).1 ∧ val (rPair b iv ci dh dl).1 = 0) ∧ Fin64 (rPair b iv ci dh dl).2 ∧ val (rPair b iv ci dh dl).2 = 0 := by
  have g : SL.Goods 1 [⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩] [iv, ci, dh, dl] [1, 0, 0, 0] :=
    ⟨av_good f1 (by norm_num) (by norm_num) (by simp [h1]) fun _ => ⟨1, by simp [h1]⟩, zg f2 h2, zg f3 h3, zg f4 h4, trivial⟩
  cases b
  · exact ⟨out0 (SL.chkT_spec ok1' g (os := skAN) (i := 8) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel)), out0 (SL.chkT_spec ok1' g (os := skAN) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))⟩
  · exact ⟨out0 (SL.chkT_spec ok1' g (os := skAF) (i := 7) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel)), out0 (SL.chkT_spec ok1' g (os := skAF) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))⟩

/-- `r` and the last pair for `d = 0`. -/
theorem z_zero (b : Bool) {iv ci dh dl : Binary64} (f1 : Fin64 iv) (f2 : Fin64 ci) (f3 : Fin64 dh) (f4 : Fin64 dl) (h1 : val iv = 1) (h2 : val ci = 0)
    (h3 : val dh = 0) (h4 : val dl = 0) :
    let r := rPair b iv ci dh dl
    let z := zPair b r.1 r.2
    (Fin64 z.1 ∧ val z.1 = 0) ∧ Fin64 z.2 ∧ val z.2 = 0 :=
  have R := rPair_zero b f1 f2 f3 f4 h1 h2 h3 h4
  zPair_zero b R.1 R.2

/-- The sum of zeros. -/
theorem s_zero (b : Bool) {fh fl Kh Kl t1 t2 ci dh dl zh zl : Binary64} (h1 : Fin64 fh ∧ val fh = 0) (h2 : Fin64 fl ∧ val fl = 0) (h3 : Fin64 Kh ∧ val Kh = 0)
    (h4 : Fin64 Kl ∧ val Kl = 0) (h5 : Fin64 t1 ∧ val t1 = 0) (h6 : Fin64 t2 ∧ val t2 = 0) (h7 : Fin64 ci ∧ val ci = 0) (h8 : Fin64 dh ∧ val dh = 0)
    (h9 : Fin64 dl ∧ val dl = 0) (h10 : Fin64 zh ∧ val zh = 0) (h11 : Fin64 zl ∧ val zl = 0) :
    (Fin64 (sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl).1 ∧ val (sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl).1 = 0) ∧
      Fin64 (sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl).2 ∧ val (sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl).2 = 0 := by
  have g : SL.Goods 1 [⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩]
      [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
    ⟨zg h1.1 h1.2, zg h2.1 h2.2, zg h3.1 h3.2, zg h4.1 h4.2, zg h5.1 h5.2, zg h6.1 h6.2, zg h7.1 h7.2, zg h8.1 h8.2, zg h9.1 h9.2, zg h10.1 h10.2,
      zg h11.1 h11.2, trivial⟩
  cases b
  · exact ⟨out0 (SL.chkT_spec ok1' g (os := skCN) (i := 13) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel)),
      out0 (SL.chkT_spec ok1' g (os := skCN) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))⟩
  · exact ⟨out0 (SL.chkT_spec ok1' g (os := skCF) (i := 13) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel)),
      out0 (SL.chkT_spec ok1' g (os := skCF) (i := 0) (p := 0) (m := 0) (l := 0) (e := 0) (by decide +kernel))⟩

end Mathri.Special.GammaInc
