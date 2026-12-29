/-
`P` and `Q` for `a ≤ 1` on the whole range of `x`: nine ranges for `x ≤ 1` (`hAll_near`) and two for `x ≥ 1` (`kAll_near`), each with its
certificate (`HCerts`, `KCerts`).
-/
module

public import Mathri.Special.GammaInc.SmallAll
import Mathri.Special.GammaInc.SmallArg
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

private theorem cst {w : ℕ} {r : ℚ} (h : decodes w r = true) : Fin64 (SL.word w) ∧ val (SL.word w) = r := of_decodes h

/-- The change of variables of `H`. -/
def hSb : Sb := ⟨1, 1, 4, -1, 1, 4, 40, 24⟩
/-- That of `C`. -/
def kSb : Sb := ⟨0, 1, 2, 0, 1, 2, 40, 24⟩

/-- `s = a - 1/4`, `y = x - 3/4`. -/
structure HProg (T : FProg) : Prop where
  σ : T.σ = SL.word 4607182418800017408
  τ : T.τ = SL.word 13821547256400052224
  q0 : T.q0 = SL.word 4607182418800017408
  q1 : T.q1 = SL.word 13828302655841107968
  q2 : T.q2 = SL.word 0
  q3 : T.q3 = SL.word 4607182418800017408

theorem hArg (b : Bool) {T : FProg} (hT : HProg T) {one a x : Binary64} (fo : Fin64 one) (vo : val one = 1) (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 < val a) (a1 : val a ≤ 1)
    (x0 : 0 < val x) (x1 : val x ≤ 1) {M f Y e g : ℕ} (hM : |val a - 1 / 4| * 2 ^ 256 ≤ M) (hs : f = 1 ∧ val a ≤ 1 / 2 ∨ f = 0 ∧ 1 / 2 ≤ val a) (hY : |val x - 3 / 4| * 2 ^ 256 ≤ Y)
    (hy : e = 4 * 2 ^ 200 ∧ g = 200 ∨ (e = 0 ∧ g = 200 ∧ 1 / 4 ≤ val x) ∨ (e = 2 ^ 193 ∧ g = 2 ∧ val x ≤ 1 / 2 ^ 63)) :
    SArg hSb M f Y e g (sArg b T.σ T.τ a) (T.y b one x) (4 * val a - 2) (4 * val x - 2) := by
  obtain ⟨o1, o2⟩ := cst (w := 4607182418800017408) (r := 1) (by decide +kernel)
  obtain ⟨p1, p2⟩ := cst (w := 13821547256400052224) (r := -1 / 4) (by decide +kernel)
  obtain ⟨q1, q2⟩ := cst (w := 13828302655841107968) (r := -3 / 4) (by decide +kernel)
  obtain ⟨z1, z2⟩ := cst (w := 0) (r := 0) (by decide +kernel)
  push_cast at o2 p2 q2 z2
  obtain ⟨fs, vs⟩ := sA_val b fa o1 p1 (.inl o2) (by rw [p2]; norm_num [abs_le]) a0.le a1
  obtain ⟨fy, vy⟩ := yA_val b o1 q1 z1 o1 fx fo o2 q2 z2 o2 vo x0.le x1
  rw [o2, p2, show 1 * val a + -1 / 4 = val a - (1 : ℤ) / 4 by push_cast; ring] at vs
  rw [show val x - 3 / 4 = val x - (3 : ℤ) / 4 by norm_num] at vy
  have ea : ((hSb.A : ℝ) + hSb.B * (4 * val a - 2)) / hSb.E = val a - (1 : ℤ) / 4 := by simp only [hSb]; push_cast; ring
  have ex : ((hSb.a : ℝ) + hSb.b * (4 * val x - 2)) / hSb.D = val x - (3 : ℤ) / 4 := by simp only [hSb]; push_cast; ring
  unfold FProg.y
  rw [hT.σ, hT.τ, hT.q0, hT.q1, hT.q2, hT.q3]
  refine ⟨abs_le.2 ⟨by linarith only [a0], by linarith only [a1]⟩, abs_le.2 ⟨by linarith only [x0], by linarith only [x1]⟩, fs, fy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ea]; push_cast; exact hM
  · rw [ea, vs]
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rcases h.lt_or_eq with h | h
      · refine (sub_err (E := -2) (by norm_num) (abs_lt.2 ⟨?_, ?_⟩)).trans (by norm_num) <;> push_cast <;> norm_num <;> linarith only [a0, h]
      · rw [sub_exact (E := -1) (onGrid_val fa) (by norm_num) (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num [abs_le]), sub_self, abs_zero]; positivity
    · rw [sub_exact (E := -1) (onGrid_val fa) (by norm_num) (by norm_num) (by norm_num; exact h) (abs_le.2 ⟨by push_cast; norm_num; linarith only [a0], by push_cast; norm_num; linarith only [a1]⟩), sub_self, abs_zero]; positivity
  · rw [vs]; exact sub_grid (onGrid_val fa) a0.le (by norm_num)
  · rw [ex]; push_cast; exact hY
  · rw [ex, vy]
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · refine (sub_err (E := 0) (by norm_num) (abs_lt.2 ⟨?_, ?_⟩)).trans (by norm_num) <;> push_cast <;> norm_num <;> linarith only [x0, x1]
    · have k : Model.roundAt fmt (val x - (3 : ℤ) / 4) = val x - (3 : ℤ) / 4 := by
        rcases le_total (val x) (1 / 2) with h2 | h2
        · exact sub_exact (E := -2) (onGrid_val fx) (by norm_num) (by norm_num) (by norm_num; exact h) (abs_le.2 ⟨by push_cast; norm_num; linarith only [h], by push_cast; norm_num; linarith only [h2]⟩)
        · exact sub_exact (E := -1) (onGrid_val fx) (by norm_num) (by norm_num) (by norm_num; exact h2) (abs_le.2 ⟨by push_cast; norm_num; linarith only [h2], by push_cast; norm_num; linarith only [x1]⟩)
      rw [k, sub_self, abs_zero]; positivity
    · rw [show val x - (3 : ℤ) / 4 = val x - 3 / 4 by norm_num, sub_tiny x0.le h, show -3 / 4 - (val x - 3 / 4) = -val x by ring, abs_neg, abs_of_pos x0]
      exact h.trans (by norm_num)
  · rw [vy]
    rcases hy with ⟨-, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, h⟩
    · exact sub_grid (onGrid_val fx) x0.le (by norm_num)
    · exact sub_grid (onGrid_val fx) x0.le (by norm_num)
    · exact ⟨-3, by rw [show val x - (3 : ℤ) / 4 = val x - 3 / 4 by norm_num, sub_tiny x0.le h]; norm_num⟩

/-- The certificates for `x ≤ 1`: `a ≤ 1/2` with `x` up to 1/4, 1/2 and 1, then `a ≥ 1/2`; the last one is for `x ≤ 2^-63`. -/
structure HCerts (D : SC) (T : FProg) (b : Bool) : Prop where
  A1 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (2 ^ 254) 1 (3 * 2 ^ 254) (4 * 2 ^ 200) 200 19862 0 8506 3491
  A2 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (2 ^ 254) 1 (2 ^ 255) 0 200 10303 0 6110 2140
  A3 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (2 ^ 254) 1 (2 ^ 254) 0 200 5557 0 3997 1156
  B0 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (3 * 2 ^ 254) 0 (3 * 2 ^ 254) (4 * 2 ^ 200) 200 52477 0 13185 7920
  B1 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (3 * 2 ^ 254) 0 (5 * 2 ^ 253) (4 * 2 ^ 200) 200 39062 0 11449 6243
  B2 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (3 * 2 ^ 254) 0 (2 ^ 255) 0 200 27710 0 9825 4355
  B3 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (2 ^ 255) 0 (2 ^ 254) 0 200 8997 0 5287 1781
  B4 : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (3 * 2 ^ 254) 0 (2 ^ 254) 0 200 15046 0 6879 2694
  BT : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb (3 * 2 ^ 254) 0 (3 * 2 ^ 254) (2 ^ 193) 2 44012 0 13185 6862

/-- What the program and the arguments give, for every range. -/
structure HIn (b : Bool) (K : Ker64) (D : SC) (T : FProg) (one z a x E El : Binary64) (W : ℝ) : Prop where
  hK : ChKerGood K
  KD : D.Ok
  K3 : D.ok3 = true
  hT : HProg T
  fo : Fin64 one
  vo : val one = 1
  fz : Fin64 z
  vz : val z = 0
  fa : Fin64 a
  fx : Fin64 x
  a0 : 1 / 2 ^ 460 ≤ val a
  a1 : val a ≤ 1
  x0 : 0 < val x
  x1 : val x ≤ 1
  HE : ENear E El W
  hW : W = -(val a * Real.log (val x))
  E7 : val E ≤ 745

/-- One range `al ≤ a ≤ ah`, `x ≤ xh`. -/
private theorem box {b : Bool} {K : Ker64} {D : SC} {T : FProg} {one z a x E El : Binary64} {W : ℝ} (I : HIn b K D T one z a x E El W) {M f Y e g h u v2 : ℕ}
    (HC : SCert (hpoly D) (T.os b) T.co (T.i b) (T.j b) hSb M f Y e g h 0 u v2) {al ah xh xl wm ρ v w k q : ℝ} (hal : al ≤ val a) (hah : val a ≤ ah) (hxl : xl ≤ val x) (hxh : val x ≤ xh)
    (_xh1 : xh ≤ 1) (hs : f = 1 ∧ ah ≤ 1 / 2 ∨ f = 0 ∧ 1 / 2 ≤ al)
    (hy : e = 4 * 2 ^ 200 ∧ g = 200 ∨ (e = 0 ∧ g = 200 ∧ 1 / 4 ≤ xl) ∨ (e = 2 ^ 193 ∧ g = 2 ∧ xh ≤ 1 / 2 ^ 63)) (hM : max (1 / 4 - al) (ah - 1 / 4) * 2 ^ 256 ≤ M) (hY : max (3 / 4 - xl) (xh - 3 / 4) * 2 ^ 256 ≤ Y)
    (hv2 : v2 ≤ 9900) (hh : h ≤ 70000) (hwm : W ≤ wm) (ρ0 : 0 ≤ ρ) (hρ : (h : ℝ) / 10000 * ah + 1 / 500 ≤ ρ * (1 - xh * (ah / (ah + 1)) - 1 / 1000000))
    (hρ7 : ρ + wm * (33 / 16384) + 63 / 100 ≤ 6999 / 1000) (hE1 : val E ≤ 1 → val x ^ val a ≤ v ∧ w ≤ -Real.log (val x)) (_al0 : 0 ≤ al) (_v0 : 0 ≤ v)
    (hk : 601 / 1000 ≤ k ∨ 0 ≤ k ∧ 1401 / 10000 ≤ k * al) (q0 : 0 ≤ q) (hq : q ≤ 36787 / 100000 * (59 / 100 + 4 / 10 * al))
    (c1 : (h : ℝ) / 10000 * v + 1 / 4 + 101 / 100 * (v * k) ≤ 699 / 100 * q + 12 / 10 * w) (c2 : (h : ℝ) / 10000 * v + 1 / 4 ≤ 597 / 100 * q + w) :
    Close64 (hP b K T one z a x E El) (igamma (val a) (val x)) 3 ∧ Close64 (hQ b K T one z a x E El) (igammac (val a) (val x)) 3  ∧
      ∀ V, 0 < V → V ≤ 1 → |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * val a → val E < 1 → Close64 (hQ b K T one z a x E El) V 3 ∧ |val (hQ b K T one z a x E El) - V| ≤ 8 / 2 ^ 53 * V := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) I.a0
  have ah0 : 0 < ah := ap.trans_le hah
  have xp := I.x0
  have S := hArg b I.hT I.fo I.vo I.fa I.fx ap I.a1 I.x0 I.x1 (M := M) (f := f) (Y := Y) (e := e) (g := g)
    ((mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [le_max_left (1 / 4 - al) (ah - 1 / 4), hal], by linarith only [le_max_right (1 / 4 - al) (ah - 1 / 4), hah]⟩) (by positivity)).trans hM)
    (hs.imp (fun h => ⟨h.1, hah.trans h.2⟩) (fun h => ⟨h.1, h.2.trans hal⟩))
    ((mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [le_max_left (3 / 4 - xl) (xh - 3 / 4), hxl], by linarith only [le_max_right (3 / 4 - xl) (xh - 3 / 4), hxh]⟩) (by positivity)).trans hY)
    (hy.imp id (Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.trans hxl⟩) (fun h => ⟨h.1, h.2.1, hxh.trans h.2.2⟩)))
  have m : val a / (val a + 1) ≤ ah / (ah + 1) := by
    rw [div_le_div_iff₀ (by linarith only [ap]) (by linarith only [ah0])]; linarith only [hah]
  have n := mul_le_mul hxh m (by positivity) (xp.le.trans hxh)
  have n57 := mul_le_mul_of_nonneg_left I.a1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 57)
  have h57 : (1 : ℝ) / 2 ^ 57 * 1 ≤ 1 / 1000000 := by norm_num
  have ha := mul_le_mul_of_nonneg_left hah (by positivity : 0 ≤ (h : ℝ) / 10000)
  refine h_near b I.hK I.KD I.K3 HC S I.fa I.fz I.vz I.a0 I.a1 I.x0 I.x1 I.HE I.hW I.E7 hv2 hh (G := 1 - xh * (ah / (ah + 1)) - 1 / 1000000) (ρ := ρ) (v := v) (w := w) (k := k) (q := q)
    (by linarith only [n, n57, h57]) (by linarith only [ha, hρ]) ρ0 (by linarith only [hρ7, hwm]) (fun hE => ?_)
  obtain ⟨e1, e2⟩ := hE1 hE
  refine ⟨e1, ?_, hk.imp id (fun h => h.2.trans (mul_le_mul_of_nonneg_left hal h.1)), q0, by linarith only [hq, hal], c1, c2⟩
  rw [I.hW]; have := mul_le_mul_of_nonneg_right e2 ap.le; linarith only [this]

private theorem log_ge {x : ℝ} (n : ℕ) (x0 : 0 < x) (h : x ≤ 1 / 2 ^ n) : (n : ℝ) * (693 / 1000) ≤ -Real.log x := by
  have k := Real.log_le_log x0 h
  rw [one_div, Real.log_inv, Real.log_pow] at k
  have := mul_le_mul_of_nonneg_left (show (693 : ℝ) / 1000 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg n)
  linarith only [k, this]

private theorem pow_half {a x c v : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (h : x ≤ c) (ha : 1 / 2 ≤ a) (v0 : 0 ≤ v) (hv : c ≤ v ^ 2) : x ^ a ≤ v := by
  refine (Real.rpow_le_rpow_of_exponent_ge x0 x1 ha).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.2 ⟨v0, h.trans hv⟩

/-- **`P` and `Q` for `a ≤ 1`, `x ≤ 1`.** -/
theorem hAll_near {b : Bool} {K : Ker64} {D : SC} {T : FProg} (C : HCerts D T b) {one z a x E El : Binary64} {W : ℝ} (I : HIn b K D T one z a x E El W) :
    Close64 (hP b K T one z a x E El) (igamma (val a) (val x)) 3 ∧ Close64 (hQ b K T one z a x E El) (igammac (val a) (val x)) 3  ∧
      ∀ V, 0 < V → V ≤ 1 → |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * val a → val E < 1 → Close64 (hQ b K T one z a x E El) V 3 ∧ |val (hQ b K T one z a x E El) - V| ≤ 8 / 2 ^ 53 * V := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) I.a0
  have xp := I.x0
  have x1 := I.x1
  have a1 := I.a1
  have W0 : 0 ≤ W := by
    rw [I.hW]; have := mul_nonneg ap.le (neg_nonneg.2 (Real.log_nonpos xp.le x1)); linarith only [this]
  have W7 : W ≤ 746 := by
    have h := (abs_le.1 I.HE.hi).1
    have n := mul_le_mul_of_nonneg_right (by norm_num : 101 / 100 * (1 / 2 ^ 53) ≤ (1 : ℝ) / 1000) W0
    linarith only [h, n, I.E7]
  have X1 : val x ^ val a ≤ 1 := Real.rpow_le_one xp.le x1 ap.le
  rcases le_total (val a) (1 / 2) with ha | ha
  · rcases le_total (val x) (1 / 4) with h1 | h1
    · have l := log_ge 2 xp (by norm_num; linarith only [h1])
      exact box I C.A1 (al := 0) (ah := 1 / 2) (xl := 0) (xh := 1 / 4) (wm := 746) (ρ := 11 / 10) (v := 1) (w := 1386 / 1000) (k := 601 / 1000) (q := 217 / 1000) ap.le ha xp.le h1
        (by norm_num) (.inl ⟨rfl, le_rfl⟩) (.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W7 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨X1, by push_cast at l; linarith only [l]⟩) le_rfl (by norm_num) (.inl le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total (val x) (1 / 2) with h2 | h2
    · have l := log_ge 1 xp (by norm_num; linarith only [h2])
      exact box I C.A2 (al := 0) (ah := 1 / 2) (xl := 1 / 4) (xh := 1 / 2) (wm := 746) (ρ := 1) (v := 1) (w := 693 / 1000) (k := 601 / 1000) (q := 217 / 1000) ap.le ha h1 h2
        (by norm_num) (.inl ⟨rfl, le_rfl⟩) (.inr (.inl ⟨rfl, rfl, le_rfl⟩)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W7 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨X1, by push_cast at l; linarith only [l]⟩) le_rfl (by norm_num) (.inl le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact box I C.A3 (al := 0) (ah := 1 / 2) (xl := 1 / 2) (xh := 1) (wm := 746) (ρ := 1) (v := 1) (w := 0) (k := 601 / 1000) (q := 217 / 1000) ap.le ha h2 x1
        (by norm_num) (.inl ⟨rfl, le_rfl⟩) (.inr (.inl ⟨rfl, rfl, by norm_num⟩)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W7 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨X1, neg_nonneg.2 (Real.log_nonpos xp.le x1)⟩) le_rfl (by norm_num) (.inl le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases le_total (val x) (1 / 2 ^ 63) with h0 | h0
    · have l := log_ge 63 xp h0
      have W1 : 21 ≤ W := by
        rw [I.hW]; push_cast at l
        have := mul_le_mul ha l (by norm_num) ap.le
        linarith only [this]
      exact box I C.BT (al := 1 / 2) (ah := 1) (xl := 0) (xh := 1 / 2 ^ 63) (wm := 746) (ρ := 4405 / 1000) (v := 0) (w := 1) (k := 1) (q := 0) ha a1 xp.le h0
        (by norm_num) (.inr ⟨rfl, le_rfl⟩) (.inr (.inr ⟨rfl, rfl, le_rfl⟩)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W7 (by norm_num) (by norm_num) (by norm_num)
        (fun h => absurd h (by
          have k := (abs_le.1 I.HE.hi).1
          have n := mul_le_mul_of_nonneg_right (by norm_num : 101 / 100 * (1 / 2 ^ 53) ≤ (1 : ℝ) / 1000) W0
          linarith only [k, n, W1])) (by norm_num) (by norm_num) (.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have W4 : W ≤ 44 := by
      have k := Real.log_le_log (by positivity) h0
      rw [one_div, Real.log_inv, Real.log_pow] at k
      have l2 := Real.log_two_lt_d9
      push_cast at k
      have := mul_le_mul a1 (show -Real.log (val x) ≤ 44 by linarith only [k, l2]) (neg_nonneg.2 (Real.log_nonpos xp.le x1)) zero_le_one
      rw [I.hW]; linarith only [this]
    rcases le_total (val x) (1 / 8) with h1 | h1
    · have l := log_ge 3 xp (by norm_num; linarith only [h1])
      exact box I C.B0 (al := 1 / 2) (ah := 1) (xl := 0) (xh := 1 / 8) (wm := 44) (ρ := 5601 / 1000) (v := 354 / 1000) (w := 2079 / 1000) (k := 281 / 1000) (q := 29 / 100) ha a1 xp.le h1
        (by norm_num) (.inr ⟨rfl, le_rfl⟩) (.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W4 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨pow_half xp x1 h1 ha (by norm_num) (by norm_num), by push_cast at l; linarith only [l]⟩) (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total (val x) (1 / 4) with h2 | h2
    · have l := log_ge 2 xp (by norm_num; linarith only [h2])
      exact box I C.B1 (al := 1 / 2) (ah := 1) (xl := 1 / 8) (xh := 1 / 4) (wm := 44) (ρ := 4467 / 1000) (v := 1 / 2) (w := 1386 / 1000) (k := 281 / 1000) (q := 29 / 100) ha a1 h1 h2
        (by norm_num) (.inr ⟨rfl, le_rfl⟩) (.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W4 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨pow_half xp x1 h2 ha (by norm_num) (by norm_num), by push_cast at l; linarith only [l]⟩) (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases le_total (val x) (1 / 2) with h3 | h3
    · have l := log_ge 1 xp (by norm_num; linarith only [h3])
      exact box I C.B2 (al := 1 / 2) (ah := 1) (xl := 1 / 4) (xh := 1 / 2) (wm := 44) (ρ := 4) (v := 7072 / 10000) (w := 693 / 1000) (k := 281 / 1000) (q := 29 / 100) ha a1 h2 h3
        (by norm_num) (.inr ⟨rfl, le_rfl⟩) (.inr (.inl ⟨rfl, rfl, le_rfl⟩)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W4 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨pow_half xp x1 h3 ha (by norm_num) (by norm_num), by push_cast at l; linarith only [l]⟩) (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have L0 := neg_nonneg.2 (Real.log_nonpos xp.le x1)
    rcases le_total (val a) (3 / 4) with h4 | h4
    · exact box I C.B3 (al := 1 / 2) (ah := 3 / 4) (xl := 1 / 2) (xh := 1) (wm := 44) (ρ := 2) (v := 1) (w := 0) (k := 281 / 1000) (q := 29 / 100) ha h4 h3 x1
        (by norm_num) (.inr ⟨rfl, le_rfl⟩) (.inr (.inl ⟨rfl, rfl, by norm_num⟩)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W4 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨X1, L0⟩) (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact box I C.B4 (al := 3 / 4) (ah := 1) (xl := 1 / 2) (xh := 1) (wm := 44) (ρ := 4) (v := 1) (w := 0) (k := 188 / 1000) (q := 327 / 1000) h4 a1 h3 x1
        (by norm_num) (.inr ⟨rfl, by norm_num⟩) (.inr (.inl ⟨rfl, rfl, by norm_num⟩)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) W4 (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨X1, L0⟩) (by norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `|p - c·2^76| ≤ r·2^76` on the square: `p/2^86` is within `r/1024` of `c/1024`. -/
def ctrOK (p : Poly) (c r : ℕ) : Bool := decide (pmag (pE (padd p [[-(c * 2 ^ 76 : ℕ)]])) ≤ r * 2 ^ 76)

theorem ctrOK_spec {p : Poly} {c r : ℕ} (h : ctrOK p c r = true) {t z : ℝ} (ht : |t| ≤ 2) (hz : |z| ≤ 2) :
    (c : ℝ) / 1024 - r / 1024 ≤ ev p t z / 2 ^ 86 ∧ ev p t z / 2 ^ 86 ≤ (c : ℝ) / 1024 + r / 1024 := by
  have h1 : (pmag (pE (padd p [[-(c * 2 ^ 76 : ℕ)]])) : ℝ) ≤ r * 2 ^ 76 := by exact_mod_cast of_decide_eq_true h
  have h2 := abs_le.1 ((abs_ev_le ht hz _).trans h1)
  rw [ev_padd] at h2
  simp only [ev, rv] at h2
  push_cast at h2
  have P : (0 : ℝ) < 2 ^ 86 := by positivity
  constructor
  · rw [le_div_iff₀ P]; linarith only [h2.1]
  · rw [div_le_iff₀ P]; linarith only [h2.2]

/-- `s = 2·a - 1`, `y = z/2` with `z` as in `SC.C4`. -/
structure K4Prog (T : FProg) : Prop where
  σ : T.σ = SL.word 4611686018427387904
  τ : T.τ = SL.word 13830554455654793216
  q0 : T.q0 = SL.word 13836559255157953877
  q1 : T.q1 = SL.word 4617503167946074795
  q2 : T.q2 = SL.word 4607182418800017408
  q3 : T.q3 = SL.word 4609434218613702656

/-- `s = 2·a - 1`, `y = z/2` with `z` as in `SC.C5`. -/
structure K5Prog (T : FProg) : Prop where
  σ : T.σ = SL.word 4611686018427387904
  τ : T.τ = SL.word 13830554455654793216
  q0 : T.q0 = SL.word 13830554455654793216
  q1 : T.q1 = SL.word 4622382067542392832
  q2 : T.q2 = SL.word 4607182418800017408
  q3 : T.q3 = SL.word 4613937818241073152

/-- What `s` gives. -/
private theorem kS (b : Bool) {a σ τ : Binary64} (hσ : σ = SL.word 4611686018427387904) (hτ : τ = SL.word 13830554455654793216) (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 1) :
    Fin64 (sArg b σ τ a) ∧ |val (sArg b σ τ a) - (2 * val a - 1)| ≤ (4 : ℕ) / 8 / 2 ^ 53 ∧ ∃ k : ℤ, val (sArg b σ τ a) * 2 ^ 200 = k := by
  obtain ⟨o1, o2⟩ := cst (w := 4611686018427387904) (r := 2) (by decide +kernel)
  obtain ⟨p1, p2⟩ := cst (w := 13830554455654793216) (r := -1) (by decide +kernel)
  push_cast at o2 p2
  subst hσ hτ
  obtain ⟨fs, vs⟩ := sA_val b fa o1 p1 (.inr o2) (by rw [p2]; norm_num) a0.le a1
  have g : OnGrid (2 * val a) := onGrid_two_mul (onGrid_val fa)
  rw [o2, p2, show 2 * val a + -1 = 2 * val a - (4 : ℤ) / 4 by push_cast; ring] at vs
  refine ⟨fs, ?_, by rw [vs]; exact sub_grid g (by linarith only [a0]) (by norm_num)⟩
  rw [vs, show 2 * val a - 1 = 2 * val a - (4 : ℤ) / 4 by push_cast; ring]
  rcases a1.lt_or_eq with h | h
  · refine (sub_err (E := 0) (by norm_num) (abs_lt.2 ⟨?_, ?_⟩)).trans (by norm_num) <;> push_cast <;> norm_num <;> linarith only [a0, h]
  · rw [sub_exact (E := 1) g (by norm_num) (by norm_num) (by rw [h]; norm_num) (by rw [h]; norm_num [abs_le]), sub_self, abs_zero]; positivity

private theorem kArg (b : Bool) {T : FProg} (hσ : T.σ = SL.word 4611686018427387904) (hτ : T.τ = SL.word 13830554455654793216) {one a x : Binary64} (fo : Fin64 one) (vo : val one = 1)
    (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 < val a) (a1 : val a ≤ 1) (x0 : 1 ≤ val x) (x1 : val x ≤ 2 ^ 498) {Q0 Q1 Q3 r0 r1 e0 κ z : ℝ} {n : ℕ} (h0 : Cf T.q0 Q0 r0 e0)
    (h1 : Cf T.q1 Q1 r1 1) (f2 : Fin64 T.q2) (v2 : val T.q2 = 1) (f3 : Fin64 T.q3) (v3 : val T.q3 = Q3) (Q3a : 1 ≤ Q3) (Q3b : Q3 ≤ 12) (l0 : 1 / 16 ≤ |Q0|) (l1 : 1 / 16 ≤ |Q1|)
    (hz : z / 2 = (Q0 * val x + Q1) / (val x + Q3)) (hz2 : |z| ≤ 2) (hκ : (r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + 1 / 1000) * |Q1| + (1 / 1000 * val x + 1 / 1000 * Q3) ≤ κ * (val x + Q3))
    (κ4 : κ ≤ 8) (hn : κ + 301 / 100 ≤ (n : ℝ) / 8) :
    SArg kSb (2 ^ 256) 4 (2 ^ 256) (n * 2 ^ 200) 200 (sArg b T.σ T.τ a) (T.y b one x) (4 * val a - 2) z := by
  obtain ⟨fs, es, gs⟩ := kS b hσ hτ fa a0 a1
  have ea : ((kSb.A : ℝ) + kSb.B * (4 * val a - 2)) / kSb.E = 2 * val a - 1 := by simp only [kSb]; push_cast; ring
  have ex : ((kSb.a : ℝ) + kSb.b * z) / kSb.D = z / 2 := by simp only [kSb]; push_cast; ring
  have xp : 0 < val x := by linarith only [x0]
  have xa : (1 : ℝ) / 2 ^ 600 ≤ val x := le_trans (by norm_num) x0
  have xb : val x ≤ 2 ^ 600 := x1.trans (by norm_num)
  have oa : (1 : ℝ) / 2 ^ 600 ≤ val one := by rw [vo]; norm_num
  have ob : val one ≤ 2 ^ 600 := by rw [vo]; norm_num
  have Y1 : |z / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith only [hz2]
  have hD : val x + Q3 = 1 * val x + Q3 * val one := by rw [vo]; ring
  have hD1 : val one / 16 ≤ val x + Q3 := by rw [vo]; linarith only [x0, Q3a]
  have hY : z / 2 = (Q0 * val x + Q1 * val one) / (val x + Q3) := by rw [hz, vo, mul_one]
  have e0' : 0 ≤ e0 := by rcases h0.ex with h | h <;> [(rw [h]; norm_num); rw [h.1]]
  have h2 : Cf T.q2 1 0 0 := ⟨f2, by norm_num, le_rfl, by norm_num, by rw [v2]; norm_num, .inr ⟨rfl, .inr ⟨0, by norm_num, by rw [v2]; norm_num⟩⟩⟩
  have h3 : Cf T.q3 Q3 0 1 := ⟨f3, by rw [abs_of_nonneg (by linarith only [Q3a])]; exact Q3b, le_rfl, by norm_num, by rw [v3, sub_self, abs_zero, zero_div, zero_mul], .inl rfl⟩
  have r0' := h0.r0
  have r1' := h1.r0
  have n0 : 0 ≤ (r0 + e0 + 1 / 1000) * (|Q0| * val x) + (r1 + 0 + 1 / 1000) * (|Q1| * val one) := by rw [vo]; positivity
  have n1 : 0 ≤ (0 + 0 + 1 / 1000 : ℝ) * (|(1 : ℝ)| * val x) + (0 + 0 + 1 / 1000) * (|Q3| * val one) := by rw [vo]; positivity
  obtain ⟨fy, ey⟩ := mArg_near' b (h0.at fx xa) (h1.one vo) (h2.at fx xa) (h3.one vo) fx fo (lt_of_lt_of_le (by positivity) xa) xb oa ob le_rfl le_rfl
    n0 n1 hD hD1
    (by rw [vo, abs_one, abs_of_nonneg (by linarith only [Q3a] : 0 ≤ Q3)]; linarith only [hκ]) κ4 hY Y1 le_rfl
  have n8 : (κ + 3 * 1 + 1 / 100) / 2 ^ 53 ≤ (n : ℝ) / 8 / 2 ^ 53 := div_le_div_of_nonneg_right (by linarith only [hn]) (by positivity)
  refine ⟨abs_le.2 ⟨by linarith only [a0], by linarith only [a1]⟩, hz2, fs, fy, ?_, ?_, gs, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [a0], by linarith only [a1]⟩ : |2 * val a - 1| ≤ 1) (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [ea]; push_cast; linarith only [h]
  · rw [ea]; exact es
  · have h := mul_le_mul_of_nonneg_right Y1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    rw [ex]; push_cast; linarith only [h]
  · rw [ex]; refine (ey.trans n8).trans (le_of_eq ?_); push_cast; ring
  · exact mArg_grid b h0 h1 h2 h3 fx fo (lt_of_lt_of_le (by positivity) xa) (.inl xa) xb (by rw [vo]) ob l0 l1 hD hD1 hY Y1 fy (ey.trans (div_le_div_of_nonneg_right (by linarith only [κ4]) (by positivity)))

structure KCerts (D : SC) (T4 T5 : FProg) (b : Bool) : Prop where
  p4 : K4Prog T4
  p5 : K5Prog T5
  r4 : ctrOK D.c4 921 344 = true
  r5 : ctrOK D.c5 1043 215 = true
  c4 : SCert D.c4 (T4.os b) T4.co (T4.i b) (T4.j b) kSb (2 ^ 256) 4 (2 ^ 256) (52 * 2 ^ 200) 200 36026 5116 13826 6415
  c5 : SCert D.c5 (T5.os b) T5.co (T5.i b) (T5.j b) kSb (2 ^ 256) 4 (2 ^ 256) (25 * 2 ^ 200) 200 29220 7752 13905 5513

/-- **`P` and `Q` for `a ≤ 1`, `x ≥ 1`.** -/
theorem kAll_near {b : Bool} {K : Ker64} (hK : ChKerGood K) {D : SC} (KD : D.Ok) {T4 T5 : FProg} (C : KCerts D T4 T5 b) {one a x ix E El : Binary64} {W : ℝ} (fo : Fin64 one) (vo : val one = 1)
    (fa : Fin64 a) (fx : Fin64 x) (fi : Fin64 ix) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (x0 : 1 ≤ val x) (x1 : val x ≤ 2 ^ 498) (hi : val ix = Model.roundAt fmt (1 / val x))
    (HE : ENear E El W) (hW : W = val x - val a * Real.log (val x)) (E7 : val E ≤ 745) :
    let q := kQ b K (if val x ≤ 4 then T4 else T5) one a x ix E El
    Close64 q (igammac (val a) (val x)) 3 ∧ Close64 (comp q) (igamma (val a) (val x)) 3  ∧
      ∀ V, 0 < V → |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * V → Close64 q V 3 ∧ (1 / 2 ^ 900 ≤ V → |val q - V| ≤ 81 / 10 / 2 ^ 53 * V) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have L0 := Real.log_nonneg x0
  have aL := mul_nonneg ap.le L0
  have t0 : -2 < 4 * val a - 2 := by linarith only [ap]
  have t2 : 4 * val a - 2 ≤ 2 := by linarith only [a1]
  have ht : |4 * val a - 2| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  have ta : (2 + (4 * val a - 2)) / 4 = val a := by ring
  have W0 : 0 ≤ W := by rw [hW]; have := half_le_W a1 x0; linarith only [this, x0]
  simp only
  split_ifs with h
  · obtain ⟨p1, p2⟩ := cst (w := 13836559255157953877) (r := (-6004799503160661 / 2251799813685248)) (by decide +kernel)
    obtain ⟨q1, q2⟩ := cst (w := 4617503167946074795) (r := (5817149518686891 / 1125899906842624)) (by decide +kernel)
    obtain ⟨o1, o2⟩ := cst (w := 4607182418800017408) (r := 1) (by decide +kernel)
    obtain ⟨s1, s2⟩ := cst (w := 4609434218613702656) (r := 3 / 2) (by decide +kernel)
    push_cast at p2 q2 o2 s2
    have xs : 0 < val x + 3 / 2 := by linarith only [x0]
    have hz : |(55 / (val x + 3 / 2) - 16) / 3| ≤ 2 := by
      have e := div_mul_cancel₀ (55 : ℝ) xs.ne'
      have u1 : 55 / (val x + 3 / 2) ≤ 22 := by rw [div_le_iff₀ xs]; linarith only [x0]
      have u2 : 10 ≤ 55 / (val x + 3 / 2) := by rw [le_div_iff₀ xs]; linarith only [h]
      exact abs_le.2 ⟨by linarith only [u2], by linarith only [u1]⟩
    have S := kArg b (T := T4) C.p4.σ C.p4.τ fo vo fa fx ap a1 x0 x1 (Q0 := -8 / 3) (Q1 := 31 / 6) (Q3 := 3 / 2) (r0 := 501 / 1000) (r1 := 517 / 1000) (e0 := 1) (κ := 342 / 100)
      (z := (55 / (val x + 3 / 2) - 16) / 3) (n := 52) (by rw [C.p4.q0]; exact ⟨p1, by norm_num [abs_le], by norm_num, by norm_num, by rw [p2]; norm_num [abs_le], .inl rfl⟩)
      (by rw [C.p4.q1]; exact ⟨q1, by norm_num [abs_le], by norm_num, by norm_num, by rw [q2]; norm_num [abs_le], .inl rfl⟩) (by rw [C.p4.q2]; exact o1) (by rw [C.p4.q2]; exact o2)
      (by rw [C.p4.q3]; exact s1) (by rw [C.p4.q3]; exact s2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by field_simp; ring) hz
      (by norm_num; linarith only [h, x0]) (by norm_num) (by norm_num)
    have r := ctrOK_spec C.r4 ht hz
    have k := SC.Q4 KD t0 t2 x0 h
    rw [ta] at k
    exact k_near b hK C.c4 S fa fx fi a0 a1 x0 hi HE hW E7 (C0 := 577 / 1024) (ρ := 6394 / 1000) (by have := r.1; norm_num at this ⊢; exact this) (by norm_num)
      (r.2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by rw [hW]; linarith only [h, aL]) k
  · rw [not_le] at h
    obtain ⟨p1, p2⟩ := cst (w := 13830554455654793216) (r := -1) (by decide +kernel)
    obtain ⟨q1, q2⟩ := cst (w := 4622382067542392832) (r := 11) (by decide +kernel)
    obtain ⟨o1, o2⟩ := cst (w := 4607182418800017408) (r := 1) (by decide +kernel)
    obtain ⟨s1, s2⟩ := cst (w := 4613937818241073152) (r := 3) (by decide +kernel)
    push_cast at p2 q2 o2 s2
    have xs : 0 < val x + 3 := by linarith only [x0]
    have hz : |28 / (val x + 3) - 2| ≤ 2 := by
      have u1 : 28 / (val x + 3) ≤ 4 := by rw [div_le_iff₀ xs]; linarith only [h]
      have u2 : 0 < 28 / (val x + 3) := by positivity
      exact abs_le.2 ⟨by linarith only [u2], by linarith only [u1]⟩
    have S := kArg b (T := T5) C.p5.σ C.p5.τ fo vo fa fx ap a1 x0 x1 (Q0 := -1) (Q1 := 11) (Q3 := 3) (r0 := 0) (r1 := 0) (e0 := 0) (κ := 1 / 100)
      (z := 28 / (val x + 3) - 2) (n := 25) (by rw [C.p5.q0]; exact ⟨p1, by norm_num, by norm_num, by norm_num, by rw [p2]; norm_num, .inr ⟨rfl, .inr ⟨0, by norm_num, by rw [p2]; norm_num⟩⟩⟩)
      (by rw [C.p5.q1]; exact ⟨q1, by norm_num [abs_le], by norm_num, by norm_num, by rw [q2]; norm_num, .inl rfl⟩) (by rw [C.p5.q2]; exact o1) (by rw [C.p5.q2]; exact o2)
      (by rw [C.p5.q3]; exact s1) (by rw [C.p5.q3]; exact s2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by field_simp; ring) hz
      (by norm_num; linarith only [h]) (by norm_num) (by norm_num)
    have r := ctrOK_spec C.r5 ht hz
    have k := SC.Q5 KD t0 t2 h.le
    rw [ta] at k
    have W7 : W ≤ 746 := by
      have h := (abs_le.1 HE.hi).1
      have n := mul_le_mul_of_nonneg_right (by norm_num : 101 / 100 * (1 / 2 ^ 53) ≤ (1 : ℝ) / 1000) W0
      linarith only [h, n, E7]
    exact k_near b hK C.c5 S fa fx fi a0 a1 x0 hi HE hW E7 (C0 := 828 / 1024) (ρ := 362 / 100) (by have := r.1; norm_num at this ⊢; exact this) (by norm_num)
      (r.2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by linarith only [W7]) k

end Mathri.Special.GammaInc
