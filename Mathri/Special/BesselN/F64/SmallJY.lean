/-
The rounding errors of `pjK` and `pyK` (`SmallFn`): `pj_ok`, `py_ok`, the pairs of `m^n·A(z)·c` and of `c·B(z)/m^n`, where the tail of each
polynomial (`horD`) comes with a bound `E` of its error.
-/
module

public import Mathri.Special.BesselN.F64.SmallErr
public import Mathri.Special.BesselN.F64.HorErr
import Mathri.F64.Err
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

variable {p q : Binary64 × Binary64} {x : Binary64} {b : Bool}

/-! ## `x²` -/

/-- `x`, 0 below `2^-500`. -/
def xqV (x : Binary64) : Binary64 := if x < word 0x20b0000000000000 then word 0 else x

theorem xqV_ok (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x ≤ 32) : Fin64 (xqV x) ∧ 0 ≤ val (xqV x) ∧ val (xqV x) ≤ 32 ∧ |val (xqV x) ^ 2 - val x ^ 2| ≤ 1 / 2 ^ 900 := by
  have k := of_decodes (w := 0x20b0000000000000) (q := 1 / 2 ^ 500) (by decide +kernel)
  unfold xqV
  split_ifs with c
  · have c' : val x < 1 / 2 ^ 500 := by have := (lt_iff fx k.1).1 c; rw [show val (word 0x20b0000000000000) = _ from k.2] at this; push_cast at this; exact this
    refine ⟨w0_ok.1, by rw [w0_ok.2], by rw [w0_ok.2]; norm_num, ?_⟩
    rw [w0_ok.2, show (0 : ℝ) ^ 2 - val x ^ 2 = -(val x ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ h0 c'.le 2).trans (by rw [div_pow, one_pow, ← pow_mul]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  · exact ⟨fx, h0, h1, by rw [sub_self, abs_zero]; positivity⟩

/-- `x²·c`, at most 2. -/
theorem xsq_ok (b : Bool) {c : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x ≤ 32) (fc : Fin64 c) (c0 : 0 ≤ val c) (c1 : val c ≤ 8) (h : val x ^ 2 * val c ≤ 2) :
    Pb (mdsD b (prdD b (xqV x) (xqV x)) c) (val x ^ 2 * val c) (2 + 1 / 2 ^ 50) (9 / 2 ^ 53) (1 / 2 ^ 102) := by
  obtain ⟨f, g0, g1, e⟩ := xqV_ok fx h0 h1
  have a : |val (xqV x)| = val (xqV x) := abs_of_nonneg g0
  have p := prd_err b f f a.le a.le (by linarith only [g1, show (32 : ℝ) ≤ 2 ^ 64 by norm_num]) (by linarith only [g1, show (32 : ℝ) ≤ 2 ^ 64 by norm_num])
  rw [← pow_two] at p
  set w := val (xqV x) ^ 2
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ 1024 := (pow_le_pow_left₀ g0 g1 2).trans (by norm_num)
  have big : (2 : ℝ) ^ 11 ≤ 2 ^ 64 := by norm_num
  have T : (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4, T5⟩ := T
  have m := p.mds b fc (B := val c) (by rw [abs_of_nonneg c0]) (by linarith only [w1, big, T2]) (by linarith only [w1, big, T1]) (by linarith only [c1, big])
  have d : |w * val c - val x ^ 2 * val c| ≤ 1 / 2 ^ 900 * 8 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg c0]; exact mul_le_mul e c1 c0 (by positivity)
  have wc : w * val c ≤ 2 + 8 / 2 ^ 900 := by have := (abs_le.1 d).2; linarith only [this, h]
  have wc0 : 0 ≤ w * val c := mul_nonneg w0 c0
  exact (m.near d).mono (by linarith only [wc, c1, c0, T2, T3, mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)])
    (by linarith only [wc, c1, c0, T1, T3, T5, mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 1 / 2 ^ 299 by positivity)])
    (by linarith only [wc, c1, c0, T1, T3, T4, T5, mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 1 / 2 ^ 299 by positivity), mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 1 / 2 ^ 300 by positivity)])

/-! ## `J` -/

/-- `z = c·x² - 1`. -/
def zjV (b : Bool) (x c : Binary64) : Binary64 × Binary64 := nrmD (add1 (word 0xbff0000000000000) (mdsD b (prdD b (xqV x) (xqV x)) c))

/-- `c₀ + z·(c₂ + z·(c₄ + z·h))`, on pairs. -/
def polJ (b : Bool) (z P0 P2 P4 : Binary64 × Binary64) (h : Binary64) : Binary64 × Binary64 :=
  nrmD (addS P0 (pmul b (nrmD (addS P2 (pmul b (nrmD (padd P4 (mdsD b z h))) z))) z))

private theorem m1_ok : Fin64 (word 0xbff0000000000000) ∧ val (word 0xbff0000000000000) = -1 := by
  have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨this.1, by have h := this.2; norm_num at h; exact h⟩

theorem zjV_ok (b : Bool) {c : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x ≤ 32) (fc : Fin64 c) (c0 : 0 ≤ val c) (c1 : val c ≤ 8) (h : val x ^ 2 * val c ≤ 2) :
    Pb (zjV b x c) (val x ^ 2 * val c - 1) (1 + 1 / 2 ^ 48) (5 / 4 / 2 ^ 53) (3 / 2 ^ 102) := by
  have s := xsq_ok b fx h0 h1 fc c0 c1 h
  set w := val x ^ 2 * val c
  have w0 : 0 ≤ w := mul_nonneg (by positivity) c0
  have z1 : |w - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [w0, h]
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2⟩ := T
  have S1 : |val (word 0xbff0000000000000) + val (mdsD b (prdD b (xqV x) (xqV x)) c).1| ≤ 1 + 10 / 2 ^ 53 := by
    have := tri3 z1 s.e (ng s.l)
    rw [m1_ok.2]
    set A := val (mdsD b (prdD b (xqV x) (xqV x)) c).1
    set B := val (mdsD b (prdD b (xqV x) (xqV x)) c).2
    rw [show w - 1 + (A + B - w) + -B = -1 + A by ring] at this
    linarith only [this]
  have a := Pb.add1 m1_ok.1 s (by rw [m1_ok.2]; norm_num) (by norm_num) (by norm_num) S1 (by norm_num)
  rw [m1_ok.2, show -1 + w = w - 1 by ring] at a
  have a := a.mono (H' := 2) (L' := 11 / 2 ^ 53) (e' := 7 / 4 / 2 ^ 102) (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])
  have n := a.nrm2 (S := 1 + 1 / 2 ^ 90) (by norm_num) (by norm_num) (by linarith only [z1])
  exact n.mono (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])

theorem polJ_ok (b : Bool) {z P0 P2 P4 : Binary64 × Binary64} {h : Binary64} {Z C0 C2 C4 : ℝ} (hz : Pb z Z (1 + 1 / 2 ^ 48) (5 / 4 / 2 ^ 53) (3 / 2 ^ 102)) (Z1 : |Z| ≤ 1)
    (h0 : Pb P0 C0 1 (1 / 2 ^ 53) 0) (h2 : Pb P2 C2 1 (1 / 2 ^ 53) 0) (h4 : Pb P4 C4 1 (1 / 2 ^ 53) 0) (fh : Fin64 h) (hh : |val h| ≤ 1) :
    Pb (polJ b z P0 P2 P4 h) (C0 + Z * (C2 + Z * (C4 + Z * val h))) 6 (1 / 2 ^ 49) (1 / 2 ^ 92) := by
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have b0 : ∀ {p : Binary64 × Binary64} {C : ℝ}, Pb p C 1 (1 / 2 ^ 53) 0 → |C| ≤ 1 + 1 / 2 ^ 53 := fun {p C} h => by
    have := tri3 h.h h.l (ng h.e)
    rw [show val p.1 + val p.2 + -(val p.1 + val p.2 - C) = C by ring] at this
    linarith only [this]
  have t1 := (hz.mds b fh hh (by norm_num) (by norm_num) (by norm_num)).mono (H' := 1 + 1 / 2 ^ 40) (L' := 4 / 2 ^ 53) (e' := 1 / 2 ^ 100)
    (by linarith only [T1]) (by linarith only [T3]) (by linarith only [T3])
  have x1 : |Z * val h| ≤ 1 := (mul_le' Z1 hh).trans (by norm_num)
  have s1 := (h4.addP t1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (tri2 h4.h t1.h) (by norm_num)).mono (H' := 3) (L' := 8 / 2 ^ 53) (e' := 1 / 2 ^ 99)
    (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])
  have y1 : |C4 + Z * val h| ≤ 2 + 1 / 2 ^ 53 := (tri2 (b0 h4) x1).trans (by linarith only)
  have n1 := (s1.nrm2 (S := 2 + 1 / 2 ^ 50) (by norm_num) (by norm_num) (by linarith only [y1])).mono (H' := 2 + 1 / 2 ^ 40) (L' := 3 / 2 ^ 53) (e' := 1 / 2 ^ 98)
    (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])
  have m1 := (n1.mdd b hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (H' := 2 + 1 / 2 ^ 38) (L' := 8 / 2 ^ 53) (e' := 1 / 2 ^ 96)
    (by linarith only [T1]) (by linarith only [T3]) (by linarith only [T3])
  have s2 := (h2.addS m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (tri2 h2.h m1.h) (by norm_num)).mono (H' := 4) (L' := 13 / 2 ^ 53) (e' := 1 / 2 ^ 95)
    (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])
  have x2 : |(C4 + Z * val h) * Z| ≤ 2 + 1 / 2 ^ 53 := (mul_le' y1 Z1).trans (by norm_num)
  have y2 : |C2 + (C4 + Z * val h) * Z| ≤ 3 + 2 / 2 ^ 53 := (tri2 (b0 h2) x2).trans (by linarith only)
  have n2 := (s2.nrm2 (S := 3 + 1 / 2 ^ 50) (by norm_num) (by norm_num) (by linarith only [y2])).mono (H' := 3 + 1 / 2 ^ 40) (L' := 4 / 2 ^ 53) (e' := 1 / 2 ^ 94)
    (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])
  have m2 := (n2.mdd b hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (H' := 3 + 1 / 2 ^ 38) (L' := 12 / 2 ^ 53) (e' := 5 / 4 / 2 ^ 94)
    (by linarith only [T1]) (by linarith only [T3]) (by linarith only [T3])
  have s3 := (h0.addS m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (tri2 h0.h m2.h) (by norm_num)).mono (H' := 5) (L' := 18 / 2 ^ 53) (e' := 3 / 2 / 2 ^ 94)
    (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])
  have x3 : |(C2 + (C4 + Z * val h) * Z) * Z| ≤ 3 + 2 / 2 ^ 53 := (mul_le' y2 Z1).trans (by norm_num)
  have y3 : |C0 + (C2 + (C4 + Z * val h) * Z) * Z| ≤ 4 + 3 / 2 ^ 53 := (tri2 (b0 h0) x3).trans (by linarith only)
  have n3 := s3.nrm2 (S := 4 + 1 / 2 ^ 50) (by norm_num) (by norm_num) (by linarith only [y3])
  rw [show C0 + Z * (C2 + Z * (C4 + Z * val h)) = C0 + (C2 + (C4 + Z * val h) * Z) * Z by ring]
  exact n3.mono (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])

/-- `x, m^n ↦ m^n·A(x²)`, `cs` the coefficients of the tail. -/
def pjV (b : Bool) (x : Binary64) (P c0 c2 c4 : Binary64 × Binary64) (cs : List Binary64) (q s : Binary64) : Binary64 × Binary64 :=
  nrmD (mdsD b (pmul b P (polJ b (zjV b x q) c0 c2 c4 (horD b cs (zjV b x q).1))) s)

theorem scale_ok (b : Bool) {P h : Binary64 × Binary64} {s : Binary64} {X R : ℝ} (hP : RelP P X 40) (hX : X ≤ 2 ^ 16) (hh : Pb h R 6 (1 / 2 ^ 49) (1 / 2 ^ 92)) (hR : |R| ≤ 5)
    (fs : Fin64 s) (s0 : 1 / 2 ^ 100 ≤ val s) (s1 : val s ≤ 1) :
    Pb (nrmD (mdsD b (pmul b P h) s)) (X * (R * val s)) (6 * (X * val s)) (X * val s / 2 ^ 49) (X * val s / 2 ^ 90) := by
  obtain ⟨X1, hP⟩ := hP
  have T : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 250 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 250 ∧ (1 : ℝ) / 2 ^ 250 = 1 / 2 ^ 100 * (1 / 2 ^ 150) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4⟩ := T
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 64 := by norm_num
  have sm : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 150 := by norm_num
  have Xp : 0 < X := by linarith only [X1]
  have sp : 0 < val s := lt_of_lt_of_le (by positivity) s0
  have m := (hP.mdd b hh (by linarith only [hX, big]) (by linarith only [hX, big]) (by linarith only [big]) (by linarith only [big])).mono
    (H' := X * (6 + 1 / 2 ^ 40)) (L' := X * (18 / 2 ^ 49)) (e' := X * (17 / 8 / 2 ^ 92)) (by linarith only [X1, T2, sm]) (by linarith only [X1, T1, sm]) (by linarith only [X1, T1, sm])
  have ss : 1 / 2 ^ 250 ≤ X * val s * (1 / 2 ^ 150) := by
    rw [T4]; exact mul_le_mul_of_nonneg_right (s0.trans (by linarith only [mul_le_mul_of_nonneg_right X1 sp.le])) (by positivity)
  have u0 : 0 < X * val s := mul_pos Xp sp
  have u1 : X * val s ≤ 2 ^ 16 := (mul_le_mul hX s1 sp.le (by norm_num)).trans (by norm_num)
  have n := (m.mds b fs (B := val s) (by rw [abs_of_pos sp]) (by linarith only [hX, big]) (by linarith only [hX, big]) (by linarith only [s1, big])).mono
    (H' := X * val s * 7) (L' := X * val s * (20 / 2 ^ 49)) (e' := X * val s * (5 / 2 / 2 ^ 92)) (by linarith only [u0, ss, T2, sm]) (by linarith only [u0, ss, T1, sm]) (by linarith only [u0, ss, T1, sm])
  have a : |X * R * val s| ≤ 5 * (X * val s) := by
    rw [abs_mul, abs_mul, abs_of_pos Xp, abs_of_pos sp]
    calc _ ≤ X * 5 * val s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR Xp.le) sp.le
      _ = _ := by ring
  have r := n.nrm2 (S := X * val s * (5 + 1 / 2 ^ 80)) (by linarith only [u1, show (2 : ℝ) ^ 40 ≤ 2 ^ 900 by norm_num]) (by linarith only [u1, show (2 : ℝ) ^ 40 ≤ 2 ^ 900 by norm_num])
    (by linarith only [a, u0])
  rw [mul_assoc] at r
  exact r.mono (by linarith only [u0, ss, T2, sm]) (by linarith only [u0, ss, T3, sm]) (by linarith only [u0, ss, T3, sm])

/-! ## The code -/

section words
variable {g : ℕ → Binary64} (b : Bool)

theorem grow_bind {α β : Type} {m : B α} {f : α → B β} (h1 : Grow m) (h2 : ∀ a, Grow (f a)) : Grow (m >>= f) := inferInstance

/-- `Wp.bind` for long programs: the search for instances grows too fast. -/
theorem Wp.step {α β : Type} {m : B α} {f : α → B β} {P : α → Prop} {R : β → Prop} (h : Wp g m P) (k : ∀ a, P a → Wp g (f a) R)
    (hf : ∀ a, Grow (f a) := by intro _; repeat' (first | refine grow_bind inferInstance fun _ => ?_ | infer_instance)) : Wp g (m >>= f) R := Wp.bind h k

/-- The values of a pair as a list. -/
def two2 (p : Binary64 × Binary64) : List Binary64 := [p.1, p.2]

private theorem sel2 {c : Prop} [Decidable c] {p q r s : Binary64} : ((if c then p else q), (if c then r else s)) = if c then (p, r) else (q, s) := by
  split_ifs <;> rfl

theorem powK_w (m b1 b2 b4 b8 : Va) : Wp g (powK b [m, b1, b2, b4, b8]) fun r => r.map (Va.at g) =
    two2 (powV b (m.at g) (word 0 < b1.at g) (word 0 < b2.at g) (word 0 < b4.at g) (word 0 < b8.at g)) := by
  unfold powK
  refine (prd_w _ _ _ _).step fun a1 h1 => (nrm_w _ _).step fun m2 h2 => (mdd_w _ _ _ _).step fun a2 h3 => (nrm_w _ _).step fun m4 h4 =>
    (mdd_w _ _ _ _).step fun a3 h5 => (nrm_w _ _).step fun m8 h6 => (sel_w _ _ _ _ _).step fun s1 h7 => (sel_w _ _ _ _ _).step fun p2 h8 =>
    (sel_w _ _ _ _ _).step fun q2 h9 => (sel_w _ _ _ _ _).step fun p4 h10 => (sel_w _ _ _ _ _).step fun q4 h11 => (sel_w _ _ _ _ _).step fun p8 h12 =>
    (sel_w _ _ _ _ _).step fun q8 h13 => (mds_w _ _ _ _).step fun u1 h14 => (nrm_w _ _).step fun u h15 => (mdd_w _ _ _ _).step fun v1 h16 =>
    (nrm_w _ _).step fun v h17 => (mdd_w _ _ _ _).step fun r1 h18 => (nrm_w _ _).step fun r h19 => .ret ?_
  rw [h1] at h2; rw [h2] at h3; rw [h3] at h4; rw [h4] at h5; rw [h5] at h6
  rw [h14, at_mk p2 q2, h8, h9, sel2, h7] at h15
  rw [h16, at_mk p4 q4, at_mk p8 q8, h10, h11, h12, h13, sel2, sel2] at h17
  rw [h18, h15, h17] at h19
  rw [← at_fst m2, ← at_snd m2, h2, ← at_fst m4, ← at_snd m4, h4, ← at_fst m8, ← at_snd m8, h6] at h19
  show [r.h.at g, r.l.at g] = _
  rw [← at_fst r, ← at_snd r, h19]; rfl

theorem xqD_w (x : Va) : Wp g (xqD b x) fun v => v.at g = prdD b (xqV (x.at g)) (xqV (x.at g)) := by
  unfold xqD
  exact (sel_w _ _ _ _ _).step fun y hy => (prd_w _ _ _ _).mono fun v hv => by rw [hv, hy]; rfl

instance (x : Va) : Grow (xqD b x) := by unfold xqD; infer_instance

theorem pjK_w (x ph pl : Va) (T : List Va) : Wp g (pjK b [x, ph, pl] T) fun r => r.map (Va.at g) =
    let c := fun i => (T.map (Va.at g)).getD i (x.at g)
    two2 (pjV b (x.at g) (ph.at g, pl.at g) (c 0, c 1) (c 2, c 3) (c 4, c 5) (((T.map (Va.at g)).drop 6).take 15) (c 21) (c 22)) := by
  unfold pjK
  refine (xqD_w _ _).step fun a1 h1 => (mds_w _ _ _ _).step fun a2 h2 => (two_w _ _ _).step fun y h3 => (add_w _ _ _).step fun a3 h4 =>
    (nrm_w _ _).step fun z h5 => (hor_w _ _ _).step fun h h6 => (mds_w _ _ _ _).step fun a4 h7 => (addP_w _ _ _).step fun H1 h8 =>
    (nrm_w _ _).step fun H2 h9 => (mdd_w _ _ _ _).step fun H3 h10 => (two_w _ _ _).step fun G1 h11 => (add_w _ _ _).step fun t1 h12 =>
    (add_w _ _ _).step fun t2 h13 => (nrm_w _ _).step fun G2 h14 => (mdd_w _ _ _ _).step fun G3 h15 => (two_w _ _ _).step fun H4 h16 =>
    (add_w _ _ _).step fun t3 h17 => (add_w _ _ _).step fun t4 h18 => (nrm_w _ _).step fun H h19 => (mdd_w _ _ _ _).step fun J1 h20 =>
    (mds_w _ _ _ _).step fun J2 h21 => (nrm_w _ _).step fun J h22 => .ret ?_
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Binary64, c = fun i => (T.map (Va.at g)).getD i (x.at g) := ⟨_, rfl⟩
  have gd : ∀ i, (T.getD i x).at g = c i := fun i => by
    rw [hc]
    show _ = (T.map (Va.at g)).getD i (x.at g)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases T[i]? <;> rfl
  rw [h1, gd] at h2
  rw [at_mk y.h a3, h4, ← at_fst y, ← at_snd y, h3, ← at_fst a2, ← at_snd a2, h2, at_c] at h5
  have ez : z.at g = zjV b (x.at g) (c 21) := h5
  rw [List.map_take, List.map_drop, ← at_fst z, ez] at h6
  rw [h6, ez] at h7
  rw [at_mk (T.getD 4 x) (T.getD 5 x), gd, gd, h7] at h8
  rw [h8] at h9
  rw [h9, ez] at h10
  rw [at_mk G1.h t2, h13, h12, ← at_fst G1, ← at_snd G1, h11, ← at_fst H3, ← at_snd H3, h10, gd, gd] at h14
  rw [h14, ez] at h15
  rw [at_mk H4.h t4, h18, h17, ← at_fst H4, ← at_snd H4, h16, ← at_fst G3, ← at_snd G3, h15, gd, gd] at h19
  rw [h19, at_mk ph pl] at h20
  rw [h20, gd] at h21
  rw [h21] at h22
  show [J.h.at g, J.l.at g] = _
  rw [← at_fst J, ← at_snd J, h22, hc]; rfl

end words

end Mathri.Special.BesselN.F64
