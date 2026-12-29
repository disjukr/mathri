/-
Two kernels of the exponent `E/a = x/a - 1 - log(x/a)`, as straight-line programs with TwoSum (`Two`), with and without FMA:
- `skA`: `r = iv·(1 + d) - 1 = -ci + iv·d` as a pair;
- `skC`: `E/a = e - k·log 2 + (ci + log iv) + ci·d + (r - log(1+r))` as a pair, from pairs. `x/a` may be as large as `2^500`: one check for
  each power of `2^8` (`skC_large`).
-/
module

public import Mathri.Special.GammaInc.SumSL
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The programs, with FMA (`true`) and without -/

/-- `r = -ci + iv·(dh + dl)`. -/
def rPair (b : Bool) (iv ci dh dl : Binary64) : Binary64 × Binary64 :=
  if b then ((SL.run (SL.flat skAF) [iv, ci, dh, dl]).getD 7 (SL.word 0), (SL.run (SL.flat skAF) [iv, ci, dh, dl]).getD 0 (SL.word 0))
  else ((SL.run (SL.flat skAN) [iv, ci, dh, dl]).getD 8 (SL.word 0), (SL.run (SL.flat skAN) [iv, ci, dh, dl]).getD 0 (SL.word 0))

/-- `fh + fl - Kh - Kl + t1 + t2 + ci·(dh + dl) + zh + zl`. -/
def sPair (b : Bool) (fh fl Kh Kl t1 t2 ci dh dl zh zl : Binary64) : Binary64 × Binary64 :=
  if b then ((SL.run (SL.flat skCF) [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl]).getD 13 (SL.word 0),
    (SL.run (SL.flat skCF) [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl]).getD 0 (SL.word 0))
  else ((SL.run (SL.flat skCN) [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl]).getD 13 (SL.word 0),
    (SL.run (SL.flat skCN) [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl]).getD 0 (SL.word 0))

theorem rPair_hi (b : Bool) (iv ci dh dl : Binary64) : (rPair b iv ci dh dl).1 = -ci + iv * dh := by
  cases b
  · exact skAN_hi iv ci dh dl
  · exact skAF_hi iv ci dh dl

/-- An input with an error, for the exponent `p`. -/
theorem av_good {ρ : ℝ} {x : Binary64} {X : ℝ} {m l e p g : ℕ} (f : Fin64 x) (hm : |X| * 2 ^ 256 ≤ m * ρ ^ p) (hl : l * ρ ^ p ≤ |X| * 2 ^ 256)
    (he : |val x - X| * 2 ^ 256 ≤ e * ρ ^ p) (hg : g < 1074 → ∃ k : ℤ, val x * 2 ^ g = k) : SL.AV.Good ρ ⟨m, l, e, p, g⟩ x X :=
  ⟨f, by simpa only [SL.S_eq] using hm, by simpa only [SL.S_eq] using hl, by simpa only [SL.S_eq] using he, hg⟩

private theorem zero_good {ρ : ℝ} {x : Binary64} (f : Fin64 x) (h : val x = 0) : SL.AV.Good ρ ⟨0, 0, 0, 0, 0⟩ x 0 :=
  av_good f (by simp) (by simp) (by simp [h]) fun _ => ⟨0, by simp [h]⟩

private theorem no_g {x : Binary64} : 1074 < 1074 → ∃ k : ℤ, val x * 2 ^ 1074 = k := fun h => absurd h (lt_irrefl _)

/-- Two values of a run from the bounds of their ideals, the first one exact. -/
private theorem two_out {hi lo : Binary64} {H L T ρ : ℝ} {m l m' e p : ℕ} (hs : H + L = T)
    (h1 : Fin64 hi ∧ |H| ≤ (m : ℝ) / 2 ^ 256 * ρ ^ p ∧ (l : ℝ) / 2 ^ 256 * ρ ^ p ≤ |H| ∧ |val hi - H| ≤ ((0 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ p)
    (h2 : Fin64 lo ∧ |L| ≤ (m' : ℝ) / 2 ^ 256 * ρ ^ p ∧ ((0 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ p ≤ |L| ∧ |val lo - L| ≤ (e : ℝ) / 2 ^ 256 * ρ ^ p) :
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (m : ℝ) / 2 ^ 256 * ρ ^ p ∧ (l : ℝ) / 2 ^ 256 * ρ ^ p ≤ |val hi| ∧
      |T - val hi| ≤ (m' : ℝ) / 2 ^ 256 * ρ ^ p ∧ |val lo - (T - val hi)| ≤ (e : ℝ) / 2 ^ 256 * ρ ^ p := by
  obtain ⟨f1, a1, b1, c1⟩ := h1
  obtain ⟨f2, a2, -, c2⟩ := h2
  have q : val hi = H := by
    rw [Nat.cast_zero, zero_div, zero_mul] at c1
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm c1 (abs_nonneg _)))
  have t : T - val hi = L := by rw [q, ← hs]; ring
  rw [t, q]
  exact ⟨f1, f2, a1, b1, a2, c2⟩

/-- `r` outside the central cell. -/
theorem rPair_other (b : Bool) {iv ci dh dl : Binary64} {dl' : ℝ} (f1 : Fin64 iv) (f2 : Fin64 ci) (f3 : Fin64 dh) (f4 : Fin64 dl)
    (h1 : |val iv| ≤ 2) (h2 : |val ci| ≤ 1 / 2) (h3 : |val dh| ≤ 1 / 2) (g1 : ∃ k : ℤ, val iv * 2 ^ 9 = k) (g2 : ∃ k : ℤ, val ci * 2 ^ 9 = k)
    (g3 : ∃ k : ℤ, val dh * 2 ^ 61 = k) (h4 : |dl'| ≤ 9 / 2 ^ 56) (h5 : |val dl - dl'| ≤ 1 / 2 ^ 103) :
    Fin64 (rPair b iv ci dh dl).1 ∧ Fin64 (rPair b iv ci dh dl).2 ∧
      |val (rPair b iv ci dh dl).2 - (-val ci + val iv * (val dh + dl') - val (rPair b iv ci dh dl).1)| ≤ 3 / 2 ^ 102 := by
  have ok : SL.Cfg.Ok ⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 0⟩ (1 : ℝ) := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; norm_num, .inr (by norm_num)⟩
  have g : SL.Goods 1 [⟨231584178474632390847141970017375815706539969331281128078915168015826259279872, 0, 0, 0, 9⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 9⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 61⟩, ⟨14462442398330912479877658831070463422699826944045135517712384, 0, 11417981541647679048466287755595961091061972992, 0, 1074⟩]
      [iv, ci, dh, dl] [val iv, val ci, val dh, dl'] :=
    ⟨av_good f1 (by push_cast; linarith only [h1]) (by simp) (by simp) fun _ => g1,
      av_good f2 (by push_cast; linarith only [h2]) (by simp) (by simp) fun _ => g2,
      av_good f3 (by push_cast; linarith only [h3]) (by simp) (by simp) fun _ => g3,
      av_good f4 (by push_cast; linarith only [h4]) (by simp) (by push_cast; linarith only [h5]) no_g, trivial⟩
  cases b
  · obtain ⟨a, c, -, -, -, e⟩ := two_out (idAN [iv, ci, dh, dl] _ _ _ _) (SL.chkT_spec ok g cANh) (SL.chkT_spec ok g cANl)
    exact ⟨a, c, e.trans (by norm_num)⟩
  · obtain ⟨a, c, -, -, -, e⟩ := two_out (idAF [iv, ci, dh, dl] _ _ _ _) (SL.chkT_spec ok g cAFh) (SL.chkT_spec ok g cAFl)
    exact ⟨a, c, e.trans (by norm_num)⟩

/-- `r = d` in the central cell, `iv = 1`. -/
theorem rPair_centre (b : Bool) {iv ci dh dl : Binary64} {dl' ρ : ℝ} (f1 : Fin64 iv) (f2 : Fin64 ci) (f3 : Fin64 dh) (f4 : Fin64 dl)
    (h1 : val iv = 1) (h2 : val ci = 0) (h3 : |val dh| = ρ) (r1 : 1 / 2 ^ 60 ≤ ρ) (r2 : ρ ≤ 1 / 100) (h4 : |dl'| ≤ 9 / 2 ^ 55 * ρ)
    (h5 : |val dl - dl'| ≤ 1 / 2 ^ 102 * ρ) :
    Fin64 (rPair b iv ci dh dl).1 ∧ Fin64 (rPair b iv ci dh dl).2 ∧ |val (rPair b iv ci dh dl).1| ≤ (1 + 1 / 2 ^ 50) * ρ ∧
      (1 - 1 / 2 ^ 50) * ρ ≤ |val (rPair b iv ci dh dl).1| ∧ |val dh + dl' - val (rPair b iv ci dh dl).1| ≤ 1 / 2 ^ 50 * ρ ∧
      |val (rPair b iv ci dh dl).2 - (val dh + dl' - val (rPair b iv ci dh dl).1)| ≤ 1 / 2 ^ 100 * ρ := by
  have r0 : 0 ≤ ρ := le_trans (by positivity) r1
  have ok : SL.Cfg.Ok ⟨1157920892373161954235709850086879078532699846656405640394575840079131296400, 60⟩ ρ := ⟨r0, by linarith only [r2], by rw [SL.S_eq]; push_cast; linarith only [r2],
    .inr (by rw [div_le_iff₀ (by positivity)] at r1; exact r1)⟩
  have g : SL.Goods ρ [⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 1, 1074⟩, ⟨28924884796661824959755317662140926845399653888090271035424768, 0, 22835963083295358096932575511191922182123945984, 1, 1074⟩]
      [iv, ci, dh, dl] [1, 0, val dh, dl'] :=
    ⟨av_good f1 (by norm_num) (by norm_num) (by simp [h1]) fun _ => ⟨1, by simp [h1]⟩, zero_good f2 h2,
      av_good f3 (by rw [h3, pow_one]; push_cast; linarith only []) (by rw [h3, pow_one]; push_cast; linarith only []) (by simp) no_g,
      av_good f4 (by rw [pow_one]; push_cast; linarith only [h4]) (by simp) (by rw [pow_one]; push_cast; linarith only [h5]) no_g, trivial⟩
  have fin : ∀ {hi lo : Binary64} {T : ℝ}, T = -0 + 1 * (val dh + dl') → Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ ((115792089237316298267605817584065542538843894500047125460449186106654588928000 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 1 ∧
      ((115792089237316092579536152433310273167696074831234002618465981909171670351872 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 1 ≤ |val hi| ∧ |T - val hi| ≤ ((102844034832575377634685573909834406561420991602098741459288064 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 1 ∧
      |val lo - (T - val hi)| ≤ ((91343852333181432387730302044767688728495783936 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 1 →
      Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ (1 + 1 / 2 ^ 50) * ρ ∧ (1 - 1 / 2 ^ 50) * ρ ≤ |val hi| ∧ |val dh + dl' - val hi| ≤ 1 / 2 ^ 50 * ρ ∧
        |val lo - (val dh + dl' - val hi)| ≤ 1 / 2 ^ 100 * ρ := by
    rintro hi lo T rfl ⟨a, c, d1, d2, d3, d4⟩
    rw [pow_one, neg_zero, zero_add, one_mul] at *
    exact ⟨a, c, d1.trans (mul_le_mul_of_nonneg_right (by norm_num) r0), (mul_le_mul_of_nonneg_right (by norm_num) r0).trans d2,
      d3.trans (mul_le_mul_of_nonneg_right (by norm_num) r0), d4.trans (mul_le_mul_of_nonneg_right (by norm_num) r0)⟩
  cases b
  · exact fin rfl (two_out (idAN [iv, ci, dh, dl] _ _ _ _) (SL.chkT_spec ok g cANh1) (SL.chkT_spec ok g cANl1))
  · exact fin rfl (two_out (idAF [iv, ci, dh, dl] _ _ _ _) (SL.chkT_spec ok g cAFh1) (SL.chkT_spec ok g cAFl1))

/-! ## The sum -/

/-- The sum in the central cell with `k = 0`, where only the last pair is there. -/
theorem sPair_centre (b : Bool) {fh fl Kh Kl t1 t2 ci dh dl zh zl : Binary64} {ρ : ℝ} (f1 : Fin64 fh) (f2 : Fin64 fl) (f3 : Fin64 Kh) (f4 : Fin64 Kl) (f5 : Fin64 t1)
    (f6 : Fin64 t2) (f7 : Fin64 ci) (f8 : Fin64 dh) (f9 : Fin64 dl) (f10 : Fin64 zh) (f11 : Fin64 zl) (h1 : val fh = 0) (h2 : val fl = 0) (h3 : val Kh = 0)
    (h4 : val Kl = 0) (h5 : val t1 = 0) (h6 : val t2 = 0) (h7 : val ci = 0) (r1 : 1 / 2 ^ 60 ≤ ρ) (r2 : ρ ≤ 1 / 100) (h8 : |val dh| ≤ (1 + 1 / 2 ^ 49) * ρ) (h8' : (1 - 1 / 2 ^ 49) * ρ ≤ |val dh|) (h9 : |val dl| ≤ ρ)
    (h10 : |val zh| ≤ ρ ^ 2) (h11 : |val zl| ≤ 1 / 2 ^ 44 * ρ ^ 2) :
    let R := sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl
    Fin64 R.1 ∧ Fin64 R.2 ∧ |val zh + val zl - val R.1| ≤ 1 / 2 ^ 43 * ρ ^ 2 ∧ |val R.1 + val R.2 - (val zh + val zl)| ≤ 1 / 2 ^ 95 * ρ ^ 2 := by
  intro R
  have r0 : 0 ≤ ρ := le_trans (by positivity) r1
  have ok : SL.Cfg.Ok ⟨1157920892373161954235709850086879078532699846656405640394575840079131296400, 60⟩ ρ := ⟨r0, by linarith only [r2], by rw [SL.S_eq]; push_cast; linarith only [r2],
    .inr (by rw [div_le_iff₀ (by positivity)] at r1; exact r1)⟩
  have g : SL.Goods ρ [⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨115792089237316401111640650159443177224417804334453686881440788205396048216064, 115792089237315989735501319857932638482122164996827441197474379810430211063808, 0, 1, 1074⟩, ⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 0, 1, 1074⟩, ⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 0, 2, 1074⟩, ⟨6582018229284824168619876730229402019930943462534319453394436096, 0, 0, 2, 1074⟩]
      [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] [0, 0, 0, 0, 0, 0, 0, val dh, val dl, val zh, val zl] :=
    ⟨zero_good f1 h1, zero_good f2 h2, zero_good f3 h3, zero_good f4 h4, zero_good f5 h5, zero_good f6 h6, zero_good f7 h7,
      av_good f8 (by rw [pow_one]; push_cast; linarith only [h8]) (by rw [pow_one]; push_cast; linarith only [h8']) (by simp) no_g,
      av_good f9 (by rw [pow_one]; push_cast; linarith only [h9]) (by simp) (by simp) no_g,
      av_good f10 (by push_cast; linarith only [h10]) (by simp) (by simp) no_g,
      av_good f11 (by push_cast; linarith only [h11]) (by simp) (by simp) no_g, trivial⟩
  have fin : ∀ {hi lo : Binary64} {T : ℝ}, T = 0 + 0 - (0 + 0) + (0 + 0) + 0 * (val dh + val dl) + (val zh + val zl) → Fin64 hi ∧ Fin64 lo ∧
      |val hi| ≤ ((115792089237329359460029554657025147606730443469680425926382652646819918512128 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 2 ∧ ((0 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 2 ≤ |val hi| ∧
      |T - val hi| ≤ ((13164036458569648337239753460458804039861886925068638906788872192 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 2 ∧ |val lo - (T - val hi)| ≤ ((2923003274661805836407369665432566039311865085952 : ℕ) : ℝ) / 2 ^ 256 * ρ ^ 2 →
      Fin64 hi ∧ Fin64 lo ∧ |val zh + val zl - val hi| ≤ 1 / 2 ^ 43 * ρ ^ 2 ∧ |val hi + val lo - (val zh + val zl)| ≤ 1 / 2 ^ 95 * ρ ^ 2 := by
    rintro hi lo T hT ⟨a, c, -, -, d3, d4⟩
    rw [show T = val zh + val zl by rw [hT]; ring] at d3 d4
    refine ⟨a, c, d3.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)), ?_⟩
    rw [show val hi + val lo - (val zh + val zl) = val lo - (val zh + val zl - val hi) by ring]
    exact d4.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  cases b
  · exact fin rfl (two_out (idCN [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] _ _ _ _ _ _ _ _ _ _ _) (SL.chkT_spec ok g cCNc1) (SL.chkT_spec ok g cCNc2))
  · exact fin rfl (two_out (idCF [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] _ _ _ _ _ _ _ _ _ _ _) (SL.chkT_spec ok g cCFc1) (SL.chkT_spec ok g cCFc2))

/-- The bounds of what the table, `d` and `r - log(1+r)` give. -/
structure SumIn (t1 t2 ci dh dl zh zl : Binary64) (t2' dl' : ℝ) : Prop where
  f1 : Fin64 t1
  f2 : Fin64 t2
  f3 : Fin64 ci
  f4 : Fin64 dh
  f5 : Fin64 dl
  f6 : Fin64 zh
  f7 : Fin64 zl
  h1 : |val t1| ≤ 1 / 8
  h2 : |t2'| ≤ 1 / 2 ^ 56
  e2 : |val t2 - t2'| ≤ 1 / 2 ^ 95
  h3 : |val ci| ≤ 1 / 2
  g3 : ∃ k : ℤ, val ci * 2 ^ 9 = k
  h4 : |val dh| ≤ 1 / 2
  g4 : ∃ k : ℤ, val dh * 2 ^ 114 = k
  h5 : |dl'| ≤ 9 / 2 ^ 56
  e5 : |val dl - dl'| ≤ 1 / 2 ^ 103
  h6 : |val zh| ≤ 1 / 2 ^ 14
  h7 : |val zl| ≤ 1 / 2 ^ 57

private theorem SumIn.goods {t1 t2 ci dh dl zh zl : Binary64} {t2' dl' : ℝ} (h : SumIn t1 t2 ci dh dl zh zl t2' dl') :
    SL.Goods 1 [⟨14474011154664524427946373126085988481658748083205070504932198000989141204992, 0, 0, 0, 1074⟩, ⟨1606938044258990275541962092341162602522202993782792835301376, 0, 2923003274661805836407369665432566039311865085952, 0, 1074⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 9⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 114⟩, ⟨14462442398330912479877658831070463422699826944045135517712384, 0, 11417981541647679048466287755595961091061972992, 0, 1074⟩, ⟨7067388259113537318333190002971674063309935587502475832486424805170479104, 0, 0, 0, 1074⟩, ⟨803469022129495137770981046170581301261101496891396417650688, 0, 0, 0, 1074⟩] [t1, t2, ci, dh, dl, zh, zl] [val t1, t2', val ci, val dh, dl', val zh, val zl] :=
  ⟨av_good h.f1 (by push_cast; linarith only [h.h1]) (by simp) (by simp) no_g,
    av_good h.f2 (by push_cast; linarith only [h.h2]) (by simp) (by push_cast; linarith only [h.e2]) no_g,
    av_good h.f3 (by push_cast; linarith only [h.h3]) (by simp) (by simp) fun _ => h.g3,
    av_good h.f4 (by push_cast; linarith only [h.h4]) (by simp) (by simp) fun _ => h.g4,
    av_good h.f5 (by push_cast; linarith only [h.h5]) (by simp) (by push_cast; linarith only [h.e5]) no_g,
    av_good h.f6 (by push_cast; linarith only [h.h6]) (by simp) (by simp) no_g,
    av_good h.f7 (by push_cast; linarith only [h.h7]) (by simp) (by simp) no_g, trivial⟩

private theorem ok1 : SL.Cfg.Ok ⟨115792089237316195423570985008687907853269984665640564039457584007913129639936, 0⟩ (1 : ℝ) := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; norm_num, .inr (by norm_num)⟩

/-- The sum with `k = 0` in another cell. -/
theorem sPair_zero (b : Bool) {fh fl Kh Kl t1 t2 ci dh dl zh zl : Binary64} {t2' dl' : ℝ} (f1 : Fin64 fh) (f2 : Fin64 fl) (f3 : Fin64 Kh) (f4 : Fin64 Kl) (h1 : val fh = 0)
    (h2 : val fl = 0) (h3 : val Kh = 0) (h4 : val Kl = 0) (H : SumIn t1 t2 ci dh dl zh zl t2' dl') :
    let R := sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl
    let T := (val t1 + t2') + val ci * (val dh + dl') + (val zh + val zl)
    Fin64 R.1 ∧ Fin64 R.2 ∧ |T - val R.1| ≤ 1 / 2 ^ 51 ∧ |val R.1 + val R.2 - T| ≤ 1 / 2 ^ 94 := by
  intro R T'
  have g : SL.Goods 1 [⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨14474011154664524427946373126085988481658748083205070504932198000989141204992, 0, 0, 0, 1074⟩, ⟨1606938044258990275541962092341162602522202993782792835301376, 0, 2923003274661805836407369665432566039311865085952, 0, 1074⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 9⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 114⟩, ⟨14462442398330912479877658831070463422699826944045135517712384, 0, 11417981541647679048466287755595961091061972992, 0, 1074⟩, ⟨7067388259113537318333190002971674063309935587502475832486424805170479104, 0, 0, 0, 1074⟩, ⟨803469022129495137770981046170581301261101496891396417650688, 0, 0, 0, 1074⟩] [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] [0, 0, 0, 0, val t1, t2', val ci, val dh, dl', val zh, val zl] :=
    ⟨zero_good f1 h1, zero_good f2 h2, zero_good f3 h3, zero_good f4 h4, H.goods⟩
  have fin : ∀ {hi lo : Binary64} {T : ℝ}, T = 0 + 0 - (0 + 0) + (val t1 + t2') + val ci * (val dh + dl') + (val zh + val zl) → Fin64 hi ∧ Fin64 lo ∧
      |val hi| ≤ ((115792089237316195423570985008687907853269984665640564039457584007913129639936 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ∧ ((0 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ≤ |val hi| ∧
      |T - val hi| ≤ ((32138760885179805510839241846823252050444059875655856706027520 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ∧ |val lo - (T - val hi)| ≤ ((5846006549323611672814739330865132078623730171904 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 →
      Fin64 hi ∧ Fin64 lo ∧ |T' - val hi| ≤ 1 / 2 ^ 51 ∧ |val hi + val lo - T'| ≤ 1 / 2 ^ 94 := by
    rintro hi lo T hT ⟨a, c, -, -, d3, d4⟩
    rw [show T = T' by rw [hT]; ring] at d3 d4
    refine ⟨a, c, d3.trans (by norm_num), ?_⟩
    rw [show val hi + val lo - T' = val lo - (T' - val hi) by ring]
    exact d4.trans (by norm_num)
  cases b
  · exact fin rfl (two_out (idCN [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] _ _ _ _ _ _ _ _ _ _ _) (SL.chkT_spec ok1 g cCNz1) (SL.chkT_spec ok1 g cCNz2))
  · exact fin rfl (two_out (idCF [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] _ _ _ _ _ _ _ _ _ _ _) (SL.chkT_spec ok1 g cCFz1) (SL.chkT_spec ok1 g cCFz2))

/-- The sum in general, `x/a ≤ 2^(8j)`. -/
theorem sPair_large (b : Bool) {fh fl Kh Kl t1 t2 ci dh dl zh zl : Binary64} {fl' Kl' t2' dl' : ℝ} {j : ℕ} (hj : j < 64) (f1 : Fin64 fh) (f2 : Fin64 fl) (f3 : Fin64 Kh)
    (f4 : Fin64 Kl) (h1 : |val fh| ≤ 2 ^ (8 * j)) (h2 : |fl'| ≤ 1 / 2 ^ 51 * 2 ^ (8 * j)) (e2 : |val fl - fl'| ≤ 1 / 2 ^ 102 * 2 ^ (8 * j))
    (h3 : |val Kh| ≤ 2 ^ 10) (h4 : |Kl'| ≤ 1 / 2 ^ 33) (e4 : |val Kl - Kl'| ≤ 1 / 2 ^ 85) (H : SumIn t1 t2 ci dh dl zh zl t2' dl') :
    let R := sPair b fh fl Kh Kl t1 t2 ci dh dl zh zl
    let T := val fh + fl' - (val Kh + Kl') + (val t1 + t2') + val ci * (val dh + dl') + (val zh + val zl)
    Fin64 R.1 ∧ Fin64 R.2 ∧ |T - val R.1| ≤ 1 / 2 ^ 31 * 2 ^ (8 * j) ∧ |val R.1 + val R.2 - T| ≤ 1 / 2 ^ 82 * 2 ^ (8 * j) := by
  intro R T
  have p : (0 : ℝ) < 2 ^ (8 * j) := by positivity
  have ga : ∀ {l}, SL.Goods 1 [⟨14474011154664524427946373126085988481658748083205070504932198000989141204992, 0, 0, 0, 1074⟩, ⟨1606938044258990275541962092341162602522202993782792835301376, 0, 2923003274661805836407369665432566039311865085952, 0, 1074⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 9⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 114⟩, ⟨14462442398330912479877658831070463422699826944045135517712384, 0, 11417981541647679048466287755595961091061972992, 0, 1074⟩, ⟨7067388259113537318333190002971674063309935587502475832486424805170479104, 0, 0, 0, 1074⟩, ⟨803469022129495137770981046170581301261101496891396417650688, 0, 0, 0, 1074⟩] [t1, t2, ci, dh, dl, zh, zl] l → SL.Goods 1 (⟨2 ^ (256 + 8 * j), 0, 0, 0, 1074⟩ :: ⟨2 ^ (205 + 8 * j), 0, 2 ^ (154 + 8 * j), 0, 1074⟩ ::
      ⟨2 ^ 266, 0, 0, 0, 1074⟩ :: ⟨2 ^ 223, 0, 2 ^ 171, 0, 1074⟩ :: [⟨14474011154664524427946373126085988481658748083205070504932198000989141204992, 0, 0, 0, 1074⟩, ⟨1606938044258990275541962092341162602522202993782792835301376, 0, 2923003274661805836407369665432566039311865085952, 0, 1074⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 9⟩, ⟨57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 0, 114⟩, ⟨14462442398330912479877658831070463422699826944045135517712384, 0, 11417981541647679048466287755595961091061972992, 0, 1074⟩, ⟨7067388259113537318333190002971674063309935587502475832486424805170479104, 0, 0, 0, 1074⟩, ⟨803469022129495137770981046170581301261101496891396417650688, 0, 0, 0, 1074⟩]) [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] (val fh :: fl' :: val Kh :: Kl' :: l) := fun g =>
    ⟨av_good f1 (by push_cast; rw [pow_add]; linarith only [h1]) (by simp) (by simp) no_g,
      av_good f2 (by push_cast; rw [pow_add]; linarith only [h2]) (by simp) (by push_cast; rw [pow_add]; linarith only [e2]) no_g,
      av_good f3 (by push_cast; linarith only [h3]) (by simp) (by simp) no_g,
      av_good f4 (by push_cast; linarith only [h4]) (by simp) (by push_cast; linarith only [e4]) no_g, g⟩
  have g := ga H.goods
  have fin : ∀ {hi lo : Binary64}, Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ ((2 ^ (267 + 8 * j) : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ∧
      ((0 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ≤ |val hi| ∧ |T - val hi| ≤ ((2 ^ (225 + 8 * j) : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ∧
      |val lo - (T - val hi)| ≤ ((2 ^ (174 + 8 * j) : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 →
      Fin64 hi ∧ Fin64 lo ∧ |T - val hi| ≤ 1 / 2 ^ 31 * 2 ^ (8 * j) ∧ |val hi + val lo - T| ≤ 1 / 2 ^ 82 * 2 ^ (8 * j) := by
    rintro hi lo ⟨a, c, -, -, d3, d4⟩
    push_cast at d3 d4
    rw [pow_add] at d3 d4
    refine ⟨a, c, d3.trans (by linarith only [p]), ?_⟩
    rw [show val hi + val lo - T = val lo - (T - val hi) by ring]
    exact d4.trans (by linarith only [p])
  cases b
  · have C := List.all_eq_true.1 cCNj j (List.mem_range.2 hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at C
    exact fin (two_out (idCN [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] _ _ _ _ _ _ _ _ _ _ _) (SL.chkT_spec ok1 g C.1) (SL.chkT_spec ok1 g C.2))
  · have C := List.all_eq_true.1 cCFj j (List.mem_range.2 hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at C
    exact fin (two_out (idCF [fh, fl, Kh, Kl, t1, t2, ci, dh, dl, zh, zl] _ _ _ _ _ _ _ _ _ _ _) (SL.chkT_spec ok1 g C.1) (SL.chkT_spec ok1 g C.2))

end Mathri.Special.GammaInc
