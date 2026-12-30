/-
The rounding errors of `pyK` (`SmallFn`): `pyV_ok`, the pair of `c·B(z)/m^n` with `B = 1 + c₁·z + h`, where `h` is the computed `z²·hor(z)`.
-/
module

public import Mathri.Special.BesselN.F64.SmallJY
import Mathri.F64.Err
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

variable {p q : Binary64 × Binary64} {x : Binary64} {b : Bool}

/-! ## The values -/

/-- `z = c·x²`. -/
def zyV (b : Bool) (x c : Binary64) : Binary64 × Binary64 := nrmD (mdsD b (prdD b (xqV x) (xqV x)) c)

/-- `z²·hor(z)`. -/
def hyV (b : Bool) (z : Binary64) (cs : List Binary64) : Binary64 := z * z * horD b cs z

/-- `1 + c₁·z + h`. -/
def polY (b : Bool) (z : Binary64 × Binary64) (c1 h : Binary64) : Binary64 × Binary64 :=
  let y := mdsD b z c1
  let H := t2s (word 0x3ff0000000000000) y.1
  nrmD (H.1, H.2 + (y.2 + h))

def pyV (b : Bool) (x : Binary64) (P : Binary64 × Binary64) (c1 : Binary64) (cs : List Binary64) (q s : Binary64) : Binary64 × Binary64 :=
  nrmD (divdD b (nrmD (mdsD b (polY b (zyV b x q) c1 (hyV b (zyV b x q).1 cs)) s)) P)

theorem pyK_w {g : ℕ → Binary64} (b : Bool) (x ph pl : Va) (T : List Va) : Wp g (pyK b [x, ph, pl] T) fun r => r.map (Va.at g) =
    let c := fun i => (T.map (Va.at g)).getD i (x.at g)
    two2 (pyV b (x.at g) (ph.at g, pl.at g) (c 1) (((T.map (Va.at g)).drop 2).take 14) (c 16) (c 17)) := by
  unfold pyK
  refine (xqD_w _ _).step fun a1 h1 => (mds_w _ _ _ _).step fun a2 h2 => (nrm_w _ _).step fun z h3 => (mds_w _ _ _ _).step fun y h4 =>
    (mul_w _ _ _).step fun t1 h5 => (hor_w _ _ _).step fun t2 h6 => (mul_w _ _ _).step fun h h7 => (two_w _ _ _).step fun H1 h8 =>
    (add_w _ _ _).step fun t3 h9 => (add_w _ _ _).step fun t4 h10 => (nrm_w _ _).step fun H h11 => (mds_w _ _ _ _).step fun Y1 h12 =>
    (nrm_w _ _).step fun Y2 h13 => (divd_w _ _ _ _).step fun Y3 h14 => (nrm_w _ _).step fun Y h15 => .ret ?_
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Binary64, c = fun i => (T.map (Va.at g)).getD i (x.at g) := ⟨_, rfl⟩
  have gd : ∀ i, (T.getD i x).at g = c i := fun i => by
    rw [hc]
    show _ = (T.map (Va.at g)).getD i (x.at g)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases T[i]? <;> rfl
  rw [h1, gd] at h2
  rw [h2] at h3
  have ez : z.at g = zyV b (x.at g) (c 16) := h3
  rw [ez, gd] at h4
  rw [← at_fst z, ez] at h5 h6
  rw [List.map_take, List.map_drop] at h6
  rw [h5, h6] at h7
  rw [at_mk H1.h t4, h10, h9, ← at_fst H1, ← at_snd H1, h8, h7, ← at_fst y, ← at_snd y, h4] at h11
  rw [h11, gd] at h12
  rw [h12] at h13
  rw [h13, at_mk ph pl] at h14
  rw [h14] at h15
  show [Y.h.at g, Y.l.at g] = _
  rw [← at_fst Y, ← at_snd Y, h15, hc]; rfl

/-! ## The errors -/

theorem zyV_ok (b : Bool) {c : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x ≤ 32) (fc : Fin64 c) (c0 : 0 ≤ val c) (c1 : val c ≤ 8) (h : val x ^ 2 * val c ≤ 1) :
    Pb (zyV b x c) (val x ^ 2 * val c) (1 + 1 / 2 ^ 48) (5 / 4 / 2 ^ 53) (3 / 2 ^ 102) := by
  have s := xsq_ok b fx h0 h1 fc c0 c1 (h.trans (by norm_num))
  have w0 : 0 ≤ val x ^ 2 * val c := mul_nonneg (by positivity) c0
  have n := s.nrm2 (S := 1 + 1 / 2 ^ 90) (by norm_num) (by norm_num) (by rw [abs_of_nonneg w0]; linarith only [h])
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2⟩ := T
  exact n.mono (by linarith only [T1]) (by linarith only [T2]) (by linarith only [T2])

theorem polY_ok (b : Bool) {z : Binary64 × Binary64} {Z : ℝ} {c h : Binary64} (hz : Pb z Z (1 + 1 / 2 ^ 48) (5 / 4 / 2 ^ 53) (3 / 2 ^ 102)) (Z1 : |Z| ≤ 1)
    (fc : Fin64 c) (hc : |val c| ≤ 1) (fh : Fin64 h) (hh : |val h| ≤ 1) :
    Pb (polY b z c h) (1 + Z * val c + val h) 4 (1 / 2 ^ 50) ((3 * |val h| + 1 / 2 ^ 40) / 2 ^ 53) := by
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 150 ∧ (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 150 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3⟩ := T
  have big : (8 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have h0 := abs_nonneg (val h)
  have y := (hz.mds b fc hc (by norm_num) (by norm_num) (by norm_num)).mono (H' := 1 + 1 / 2 ^ 40) (L' := 3 / 2 ^ 53) (e' := 1 / 2 ^ 99)
    (by linarith only [T1]) (by linarith only [T3]) (by linarith only [T3])
  have o : |val (word 0x3ff0000000000000)| ≤ 1 := by rw [one_ok.2, abs_one]
  have w := two_err one_ok.1 y.fh (o.trans (by norm_num)) (y.h.trans (by norm_num)) (tri2 o y.h)
  rw [one_ok.2] at w
  have s1 := tri2 y.l (le_refl |val h|)
  obtain ⟨f1, -, e1⟩ := op_add y.fl fh (s1.trans (by linarith only [hh, big]))
  have s2 := tri2 e1 s1
  rw [sub_add_cancel] at s2
  have s3 := tri2 w.l s2
  obtain ⟨f2, -, e2⟩ := op_add w.fl f1 (s3.trans (by linarith only [hh, big, s1, T1]))
  have s4 := tri2 e2 s3
  rw [sub_add_cancel] at s4
  have p : Pb ((t2s (word 0x3ff0000000000000) (mdsD b z c).1).1, (t2s (word 0x3ff0000000000000) (mdsD b z c).1).2 + ((mdsD b z c).2 + h)) (1 + Z * val c + val h)
      (2 + 1 / 2 ^ 30) (|val h| + 8 / 2 ^ 53 + |val h| * (3 / 2 ^ 53)) ((2 * |val h| + 1 / 2 ^ 44) / 2 ^ 53) := by
    refine ⟨w.fh, f2, w.h.trans (by linarith only [T1]), s4.trans (by linarith only [s1, s3, h0, hh, T1]), ?_⟩
    have a := tri3 e2 e1 (tri2 w.e y.e)
    refine le_trans (le_of_eq ?_) (a.trans (by linarith only [s1, s3, h0, hh, T1]))
    congr 1; ring
  have x1 : |1 + Z * val c + val h| ≤ 3 := (tri3 (abs_one (α := ℝ)).le (mul_le' Z1 hc) hh).trans (by norm_num)
  have n := p.nrm2 (S := 3 + 1 / 2 ^ 20) (by norm_num) (by linarith only [hh, h0, show (8 : ℝ) ≤ 2 ^ 900 by norm_num]) (by linarith only [x1, hh, h0])
  exact n.mono (by linarith only [T1]) (by linarith only [hh, h0, T2]) (by linarith only [hh, h0, T2])

/-- Times `s` over `m^n`. -/
theorem quot_ok (b : Bool) {P h : Binary64 × Binary64} {s : Binary64} {X R e C : ℝ} (hP : RelP P X 40) (hX : X ≤ 2 ^ 16) (hh : Pb h R 4 (1 / 2 ^ 50) e) (hR : |R| ≤ 3)
    (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 48) (fs : Fin64 s) (hs : |val s| = C) (C0 : 1 ≤ C) (C1 : C ≤ 2 ^ 55) :
    Pb (nrmD (divdD b (nrmD (mdsD b h s)) P)) (R * val s / X) (4 * (C / X)) (C / X / 2 ^ 49) (C / X * (17 / 16 * e + 1 / 2 ^ 92)) := by
  obtain ⟨X1, hP⟩ := hP
  have Xp : 0 < X := by linarith only [X1]
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 170 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 170 ∧ (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 170 ∧ (1 : ℝ) / 2 ^ 230 ≤ 1 / 2 ^ 170 ∧ (1 : ℝ) / 2 ^ 220 ≤ 1 / 2 ^ 170 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4, T5⟩ := T
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ 64 := by norm_num
  have big9 : (2 : ℝ) ^ 60 ≤ 2 ^ 900 := by norm_num
  have eC : e * C ≤ 1 / 2 ^ 48 * C := mul_le_mul_of_nonneg_right e1 (by linarith only [C0])
  have eC0 : 0 ≤ e * C := mul_nonneg e0 (by linarith only [C0])
  have m := (hh.mds b fs hs.le (by norm_num) (by norm_num) (by linarith only [C1, big])).mono (H' := 5 * C) (L' := 14 * C / 2 ^ 53) (e' := e * C + 32 * C / 2 ^ 106)
    (by linarith only [C0, T1]) (by linarith only [C0, T3]) (by linarith only [C0, T3])
  have r : |R * val s| ≤ 3 * C := mul_le' hR hs.le
  have n := (m.nrm2 (S := C * (3 + 1 / 2 ^ 40)) (by linarith only [C1, big9]) (by linarith only [C1, big9]) (by linarith only [r, eC, C0])).mono
    (H' := C * (3 + 1 / 2 ^ 30)) (L' := C * (33 / 2 ^ 53)) (e' := C * (e + 64 / 2 ^ 106)) (by linarith only [C0, T1]) (by linarith only [C0, T2]) (by linarith only [C0, T2])
  obtain ⟨m, hm⟩ : ∃ m, m = X * (1 - 1 / 2 ^ 40) := ⟨_, rfl⟩
  have m0 : 1 / 2 ≤ m := by rw [hm]; linarith only [X1]
  have mp : 0 < m := by linarith only [m0]
  have hmP : m ≤ |val P.1| := by
    have a := tri2 (ng hP.e) hP.l
    have b := abs_sub_abs_le_abs_sub X (val P.1)
    rw [show -(val P.1 + val P.2 - X) + val P.2 = X - val P.1 by ring] at a
    rw [hm]; rw [abs_of_pos Xp] at b
    linarith only [a, b, Xp]
  obtain ⟨l, hl⟩ : ∃ l, l = C / m := ⟨_, rfl⟩
  have lm : l * m = C := by rw [hl]; field_simp
  have l0 : 0 < l := by rw [hl]; positivity
  have l1 : l ≤ 2 ^ 56 := by rw [hl, div_le_iff₀ mp]; linarith only [m0, C1]
  have lk : l ≤ C / X * (1 + 1 / 2 ^ 39) := by
    rw [hl, div_le_iff₀ mp, hm, show C / X * (1 + 1 / 2 ^ 39) * (X * (1 - 1 / 2 ^ 40)) = C * ((1 + 1 / 2 ^ 39) * (1 - 1 / 2 ^ 40)) by field_simp]
    linarith only [C0]
  have lk0 : 1 / 2 ^ 16 ≤ C / X := by rw [div_le_div_iff₀ (by positivity) Xp]; linarith only [C0, hX]
  have hp := n.mono (H' := l * (3 + 1 / 2 ^ 30) * m) (L' := l * (33 / 2 ^ 53) * m) (e' := l * (e + 64 / 2 ^ 106) * m)
    (by rw [← lm]; exact le_of_eq (by ring)) (by rw [← lm]; exact le_of_eq (by ring)) (by rw [← lm]; exact le_of_eq (by ring))
  have hq := hP.mono (H' := 2 ^ 17) (L' := 1 / 2 ^ 50 * m) (e' := 1 / 2 ^ 94 * m) (by linarith only [hX, Xp]) (by rw [hm]; linarith only [Xp]) (by rw [hm]; linarith only [Xp])
  have le0 : 0 ≤ l * e := mul_nonneg l0.le e0
  have le1 : l * e ≤ l * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left e1 l0.le
  have d := hp.divd b hq hmP (by linarith only [m0]) (by rw [show l * (3 + 1 / 2 ^ 30) * m = l * m * (3 + 1 / 2 ^ 30) by ring, lm]; linarith only [C1, show (2 : ℝ) ^ 60 ≤ 2 ^ 998 by norm_num])
    (by rw [show l * (33 / 2 ^ 53) * m = l * m * (33 / 2 ^ 53) by ring, lm]; linarith only [C1, show (2 : ℝ) ^ 60 ≤ 2 ^ 990 by norm_num])
    (by linarith only [l1, show (2 : ℝ) ^ 60 ≤ 2 ^ 990 by norm_num]) (by norm_num) (by norm_num) (.inl ⟨by linarith only [l1], by norm_num⟩)
  have le2 : l * e ≤ C / X * (1 + 1 / 2 ^ 39) * e := mul_le_mul_of_nonneg_right lk e0
  have ke0 : 0 ≤ C / X * e := mul_nonneg (by linarith only [lk0]) e0
  have l17 : 1 / 2 ^ 17 ≤ l := by rw [hl, le_div_iff₀ mp, hm]; linarith only [hX, C0, Xp]
  have tl : (1 : ℝ) / 2 ^ 170 ≤ l * (1 / 2 ^ 150) := le_trans (by norm_num) (mul_le_mul_of_nonneg_right l17 (by positivity))
  have d := d.mono (H' := l * 4) (L' := l * (64 / 2 ^ 53)) (e' := l * (33 / 32 * e) + l * (1 / 2 ^ 92 * (31 / 32)))
    (by linarith only [l0, tl, T4]) (by linarith only [l0, tl, T5]) (by linarith only [l0, le0, tl, T5])
  have rx : |R * val s / X| ≤ 3 * (C / X) := by
    rw [abs_div, abs_of_pos Xp, ← mul_div_assoc]; exact div_le_div_of_nonneg_right r Xp.le
  have k56 : C / X ≤ 2 ^ 55 := (div_le_self (by linarith only [C0]) X1).trans C1
  have ke : C / X * e ≤ C / X * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left e1 (by linarith only [lk0])
  have f := d.nrm2 (S := C / X * (3 + 1 / 2 ^ 40)) (by linarith only [l1, big9]) (by linarith only [l1, big9]) (by linarith only [rx, le2, lk, ke, ke0, lk0])
  exact f.mono (by linarith only [lk0, tl, lk, T1]) (by linarith only [lk0, tl, lk, T2]) (by linarith only [lk0, tl, lk, T2, le2, ke0])

end Mathri.Special.BesselN.F64
