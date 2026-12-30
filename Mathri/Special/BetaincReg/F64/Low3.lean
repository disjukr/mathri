/-
What fraction 2 starts from on the low side (`lfC`, `lfK`), as computed: it meets `F2P` (`lf_ok`). Here `F2D`.
-/
module

public import Mathri.Special.BetaincReg.F64.Low1
public import Mathri.Special.BetaincReg.F64.Low2
public import Mathri.Special.BetaincReg.F64.Frac2J
import Mathri.Special.BetaincReg.F64.Frac2X
import Mathri.Special.BetaincReg.F64.ScaleP
import Mathri.Special.F64.RootScale
import Mathri.F64.EndsX
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- The doubles. -/
def lfC (a c e f : Binary64) (x y d : Pair) : F2C where
  e := e
  as := a * e
  bs := c * e
  X := x.1
  Xe := x.1 * e
  rx := a * e + (pSc d e).1
  is := lfI a c d.1
  isf := lfI a c d.1 * f
  L := -d.1
  Y1 := dK 1 + y.1

/-- The pairs. -/
def lfK (b : Bool) (a c e f1 g1 : Binary64) (x y d : Pair) : F2K where
  xs := lowXs x f1
  y := y
  lam := pAd2 (pNeg d) (d64 0x3ff0000000000000, d64 0)
  rx := pMul b (t2s (a * e) (c * e)) (lowXs x f1)
  g := g1

variable {a c e f f1 g1 : Binary64} {x y d ds r : Pair} {s X D D0 D1 Z B σ : ℝ} {m : ℕ}

/-- `x`, `x·e` and `1 + (1 - x)`. -/
private theorem xs_ok (h : LowIn a c (a * e) (c * e) x y d ds r s X D D0 D1) (g : LfX (val a) (val c) X D Z B) (fe : Fin64 e) (ve : val e = 1 / 2 ^ m) :
    Re (101 / 100) 0 (val x.1) Z ∧ Fin64 (x.1 * e) ∧ Re (101 / 100) (1 / 2 ^ 1074) (val (x.1 * e)) (Z * (1 / 2 ^ m)) ∧
      Fin64 (dK 1 + y.1) ∧ Re (201 / 100) 0 (val (dK 1 + y.1)) (2 - Z) := by
  have z0 := g.z0
  have z1 : 0 < 1 - Z := sub_pos.2 g.z1
  have e1 : |val x.1 - Z| ≤ 1005 / 1000 / 2 ^ 53 * Z := by
    have a := (abs_sub_le (val x.1) X Z).trans (add_le_add (Re.hd h.hx h.nx) g.dx)
    have b := abs_sub_abs_le_abs_sub X Z
    rw [abs_of_pos z0] at b
    refine a.trans ?_
    have := g.dx
    norm_num at this ⊢; linarith only [b, this, z0]
  have e2 : |val y.1 - (1 - Z)| ≤ 1005 / 1000 / 2 ^ 53 * (1 - Z) := by
    have q : |1 - X - (1 - Z)| ≤ 1 / 2 ^ 108 * (1 - Z) := by rw [show 1 - X - (1 - Z) = -(X - Z) by ring, abs_neg]; exact g.dy
    have a := (abs_sub_le (val y.1) (1 - X) (1 - Z)).trans (add_le_add (Re.hd h.hy h.ny) q)
    have b := abs_sub_abs_le_abs_sub (1 - X) (1 - Z)
    rw [abs_of_pos z1] at b
    refine a.trans ?_
    have b := b.trans q
    generalize |1 - X| = p at *
    norm_num at b ⊢; linarith only [b, z1]
  have ax : |val x.1| ≤ 2 := by
    have := abs_add_le (val x.1 - Z) Z
    rw [sub_add_cancel, abs_of_pos z0] at this
    norm_num at e1; linarith only [this, e1, g.z1]
  have M0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨f1, d1, -⟩ := down1 h.hx.fh fe ve (ax.trans (by norm_num))
  refine ⟨?_, f1, ?_, ?_⟩
  · unfold Re; rw [abs_of_pos z0, add_zero]; refine e1.trans ?_; norm_num; linarith only [z0]
  · unfold Re
    have zm : 0 < Z / 2 ^ m := by positivity
    rw [mul_one_div, abs_of_pos zm]
    have q := div_le_div_of_nonneg_right e1 M0.le
    rw [← abs_of_pos M0, ← abs_div, abs_of_pos M0, sub_div] at q
    have := (abs_sub_le _ _ _).trans (add_le_add d1 q)
    refine this.trans ?_
    rw [mul_div_assoc]
    generalize Z / 2 ^ m = w at *
    norm_num; linarith only [zm]
  · obtain ⟨fo, vo⟩ := dK1
    have w := abs_le.1 e2
    obtain ⟨f2, v2, -⟩ := op_add fo h.hy.fh (by
      rw [vo, abs_le]
      have : (4 : ℝ) ≤ 2 ^ 1000 := by norm_num
      norm_num at w; constructor <;> linarith only [w.1, w.2, z0, z1, this])
    refine ⟨f2, ?_⟩
    have er := u_eta (val (dK 1) + val y.1)
    rw [← v2, vo] at er
    have t : |val (dK 1 + y.1) - (2 - Z)| ≤ 1 / 2 ^ 53 * |1 + val y.1| + 1 / 2 ^ 1075 + 1005 / 1000 / 2 ^ 53 * (1 - Z) := by
      have := (abs_add_le _ _).trans (add_le_add er e2)
      rwa [show val (dK 1 + y.1) - (1 + val y.1) + (val y.1 - (1 - Z)) = val (dK 1 + y.1) - (2 - Z) by ring] at this
    unfold Re
    rw [add_zero, abs_of_pos (by linarith only [z1] : 0 < 2 - Z)]
    refine t.trans ?_
    have a1 : |1 + val y.1| ≤ 1001 / 1000 * (2 - Z) := by rw [abs_le]; norm_num at w; constructor <;> linarith only [w.1, w.2, z0, z1]
    have e75 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
    generalize (1 : ℝ) / 2 ^ 1075 = q at *
    generalize |1 + val y.1| = p at *
    norm_num at e75 ⊢; linarith only [a1, e75, z1]

/-- `as + ds`. -/
private theorem rx_ok (h : LowIn a c (a * e) (c * e) x y d ds r s X D D0 D1) (g : LfX (val a) (val c) X D Z B) :
    Fin64 (a * e + ds.1) ∧ |val (a * e + ds.1) - (val a + val c) * Z * s| ≤ 101 / 100 / 2 ^ 53 * (f2L (val a) (val c) Z * s + (val a + val c) * Z * s) := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) h.s0
  have L : f2L (val a) (val c) Z = -B := by unfold f2L; rw [g.hB]; ring
  have B0 := g.B0
  have R : (val a + val c) * Z * s = val a * s + B * s := by rw [g.hB]; ring
  have as0 : 0 < val a * s := mul_pos (by linarith only [h.a0]) sp
  -- `D·s`
  have n1 : |val ds.1 - D1| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 * |D1| + 1 / 2 ^ 899 := by
    have e := h.hds.err
    rw [zero_div, zero_mul] at e
    have e' : val ds.1 + val ds.2 = D1 := by have := abs_nonpos_iff.1 e; linarith only [this]
    have nds := h.nds
    rw [show val ds.1 - D1 = -val ds.2 by rw [← e']; ring, abs_neg, show (1 : ℝ) / 2 ^ 899 = 2 * (1 / 2 ^ 900) by norm_num]
    have t := abs_sub_abs_le_abs_sub (val ds.1) (val ds.1 + val ds.2)
    rw [show val ds.1 - (val ds.1 + val ds.2) = -val ds.2 by ring, abs_neg, e'] at t
    have x0 := abs_nonneg D1
    have g0 : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
    generalize (1 : ℝ) / 2 ^ 900 = g at *
    norm_num at nds ⊢; linarith only [nds, t, x0, g0]
  have Ds : |D * s - B * s| ≤ 1 / 2 ^ 106 * s := by rw [← sub_mul, abs_mul, abs_of_pos sp]; exact mul_le_mul_of_nonneg_right g.dD sp.le
  have aD : |D| ≤ -B + 1 / 2 ^ 106 := by
    have := abs_sub_abs_le_abs_sub D B
    rw [abs_of_nonpos B0] at this
    linarith only [this, g.dD]
  have e1 : |D1 - D * s| ≤ 1 / 2 ^ 100 * (-B * s) + 1 / 2 ^ 107 * s + 1 / 2 ^ 1000 := by
    refine h.e1.trans (add_le_add_left ?_ _)
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ^ 100 * |D| + 1 / 2 ^ 108 ≤ 1 / 2 ^ 100 * -B + 1 / 2 ^ 107 by norm_num at aD ⊢; linarith only [aD]) sp.le
    linarith only [this]
  have b0 : 0 ≤ -B * s := mul_nonneg (by linarith only [B0]) sp.le
  have s4 : (1 : ℝ) / 2 ^ 899 ≤ 1 / 2 ^ 400 * s := (by norm_num : (1 : ℝ) / 2 ^ 899 ≤ 1 / 2 ^ 400 * (1 / 2 ^ 400)).trans (mul_le_mul_of_nonneg_left h.s0 (by positivity))
  have s5 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 * s := le_trans (by norm_num) s4
  have n2 : |val ds.1 - B * s| ≤ 1002 / 1000 / 2 ^ 53 * (-B * s) + 1 / 2 ^ 104 * s := by
    have t := (abs_sub_le D1 (D * s) (B * s)).trans (add_le_add e1 Ds)
    have t2 := abs_sub_abs_le_abs_sub D1 (B * s)
    rw [abs_of_nonpos (by linarith only [b0] : B * s ≤ 0)] at t2
    have t3 := (abs_sub_le (val ds.1) D1 (B * s)).trans (add_le_add n1 t)
    refine t3.trans ?_
    generalize (1 : ℝ) / 2 ^ 899 = p at *
    generalize (1 : ℝ) / 2 ^ 1000 = q at *
    norm_num at s4 s5 t t2 ⊢; linarith only [s4, s5, t, t2, b0, sp]
  -- the sum
  have as8 : 8 * s ≤ val a * s := mul_le_mul_of_nonneg_right h.a0 sp.le
  have Rp : 0 ≤ (val a + val c) * Z * s := by have := g.z0; have := h.a0; have := h.c0; positivity
  rw [L, show -B * s + (val a + val c) * Z * s = val a * s by rw [R]; ring, R]
  rw [R] at Rp
  have w := abs_le.1 n2
  have w1 : |val (a * e) + val ds.1| ≤ val a * s + B * s + 1 / 2 ^ 50 * (val a * s) := by
    rw [h.vas, abs_le]; norm_num at w ⊢; constructor <;> linarith only [w.1, w.2, Rp, as8, sp, b0]
  have w2 : |val (a * e) + val ds.1| ≤ 2 ^ 1000 := by
    refine w1.trans (le_trans (b := 2 * 2 ^ 624) ?_ (by norm_num))
    have := h.a1
    norm_num; linarith only [this, b0, as0]
  obtain ⟨f, v, -⟩ := op_add h.fas h.hds.fh w2
  refine ⟨f, ?_⟩
  have er := u_eta (val (a * e) + val ds.1)
  rw [← v] at er
  have s6 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 400 * s := le_trans (by norm_num) s4
  have t := (abs_add_le _ _).trans (add_le_add er n2)
  rw [show val (a * e + ds.1) - (val (a * e) + val ds.1) + (val ds.1 - B * s) = val (a * e + ds.1) - (val a * s + B * s) by rw [h.vas]; ring] at t
  refine t.trans ?_
  generalize |val (a * e) + val ds.1| = p at *
  generalize (1 : ℝ) / 2 ^ 1075 = q at *
  norm_num at w1 s6 ⊢; linarith only [w1, s6, Rp, as8, b0, sp]

/-- `-d` and `d + 1`. -/
private theorem l_ok (h : LowIn a c (a * e) (c * e) x y d ds r s X D D0 D1) (nd : Nm d) (g : LfX (val a) (val c) X D Z B) (Db : |D| ≤ 2 ^ 519) :
    Fin64 (-d.1) ∧ val (-d.1) = -val d.1 ∧ Re (101 / 100) (1 / 2 ^ 100) (-val d.1) (f2L (val a) (val c) Z) ∧
      Dw 4096 (pAd2 (pNeg d) (d64 0x3ff0000000000000, d64 0)) (f2L (val a) (val c) Z + 1) := by
  have L : f2L (val a) (val c) Z = -B := by unfold f2L; rw [g.hB]; ring
  have B0 := g.B0
  have aB : |(-B)| = -B := abs_of_nonneg (by linarith only [B0])
  have aD : |D| ≤ -B + 1 / 2 ^ 106 := by
    have := abs_sub_abs_le_abs_sub D B
    rw [abs_of_nonpos B0] at this
    linarith only [this, g.dD]
  have e0 : |D0 - B| ≤ 1 / 2 ^ 90 * -B + 1 / 2 ^ 104 := by
    refine (abs_sub_le D0 D B).trans ((add_le_add h.e0 g.dD).trans ?_)
    norm_num at aD ⊢; linarith only [aD, B0]
  have e := h.hd.err
  rw [zero_div, zero_mul] at e
  have e' : val d.1 + val d.2 = D0 := by have := abs_nonpos_iff.1 e; linarith only [this]
  have n' : |val d.2| ≤ |val d.1| / 2 ^ 53 := nd
  have t := abs_sub_abs_le_abs_sub (val d.1) (val d.1 + val d.2)
  rw [show val d.1 - (val d.1 + val d.2) = -val d.2 by ring, abs_neg, e'] at t
  have t2 := abs_sub_abs_le_abs_sub D0 B
  rw [abs_of_nonpos B0] at t2
  refine ⟨neg_fin h.hd.fh, val_neg h.hd.fh, ?_, ?_⟩
  · unfold Re
    rw [L, aB]
    have k := (abs_add_le _ _).trans (add_le_add n' e0)
    rw [show val d.2 + (D0 - B) = -(-val d.1 - -B) + 2 * val d.2 by rw [← e']; ring] at k
    have k2 := (abs_sub _ _).trans (add_le_add n' e0)
    rw [show val d.2 - (D0 - B) = -val d.1 - -B by rw [← e']; ring] at k2
    refine k2.trans ?_
    norm_num at e0 n' ⊢; linarith only [t, t2, e0, n', B0]
  · have h1 : Da 0 (pNeg d) (-D0) := Da.mono (Dw.neg h.hd) (by rw [zero_div, zero_mul])
    have h2 : Da 0 (d64 0x3ff0000000000000, d64 0) (1 : ℝ) := by
      have := (Dw.single d64_one.1 d64_zero.1 d64_zero.2).1
      rw [d64_one.2] at this
      exact Da.mono this (by rw [zero_div, zero_mul])
    have b1 : |(-D0)| ≤ 2 * -B + 1 := by rw [abs_neg]; norm_num at e0; linarith only [t2, e0, B0]
    have b2 : -B ≤ 2 ^ 520 := by
      rw [← aB, abs_neg]; exact g.bD.trans (Db.trans (by norm_num))
    have b3 : 2 * 2 ^ 520 + 1 ≤ (2 : ℝ) ^ 899 := by norm_num
    have k := (Da.add h1 h2 (by rw [add_zero]; linarith only [b1, b2, b3]) (by rw [abs_one]; linarith only [b3, (by positivity : (0 : ℝ) < 2 ^ 520)])).1
    have k := Da.to k (Y := -B + 1) (F := 1 / 2 ^ 90 * -B + 1 / 2 ^ 104) (by rw [show -D0 + 1 - (-B + 1) = -(D0 - B) by ring, abs_neg]; exact e0)
    rw [L]
    refine k.mono ?_
    rw [abs_of_pos (by linarith only [B0] : 0 < -B + 1), abs_one]
    generalize |(-D0)| = p at *
    norm_num; linarith only [b1, B0]

/-- **What fraction 2 starts from.** -/
theorem lf_ok (b : Bool) (h : LowPre a c e f1 x y d s X D m) (h' : LowIn a c (a * e) (c * e) x y d (pSc d e) (t2s (a * e) (c * e)) s X D D0 D1) (nd : Nm d)
    (g : LfX (val a) (val c) X D Z B) {w : ℝ} (H : F2In (val a) (val c) Z w) (sq : D ^ 2 ≤ 2602 * min (val a) (val c + |D|) + 2)
    (hT : Dw 0 (lowXs x f1) (X * 2 ^ m)) (hr : Dw 3 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)) ((val a + val c) * s * (X * 2 ^ m)))
    (lo : val a ≤ 2 ^ 228 * ((val a + val c) * Z)) (lo2 : 2 ^ 20 < val a → val a ≤ 2 * ((val a + val c) * Z))
    (ff : Fin64 f) (vf : val f = 2 ^ (2 * m)) (fg : Fin64 g1) (vg : val g1 = 1 / 2 ^ m) :
    F2P (lfC a c e f x y d) (lfK b a c e f1 g1 x y d) (val a) (val c) Z w s (val (lfI a c d.1)) m ∧ √(1 / uc (val a) (val c)) ≤ 2 ^ 520 ∧
      √(1 / uc (val a) (val c)) * val (lfI a c d.1) ≤ 2 := by
  obtain ⟨s0, s1, a1, c1, -, -, m2⟩ := h.sz
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  have L : f2L (val a) (val c) Z = -B := by unfold f2L; rw [g.hB]; ring
  have B0 := g.B0
  have aB : |B| = -B := abs_of_nonpos B0
  have z0 := g.z0
  have Db : |D| ≤ 2 ^ 519 := by
    have m1 := min_le_left (val a) (val c + |D|)
    have := val_le_1024 h.fa
    refine abs_le_of_sq_le_sq' (a := |D|) (b := 2 ^ 519) ?_ (by positivity) |>.2
    rw [sq_abs]
    refine sq.trans (le_trans (b := 2602 * 2 ^ 1024 + 2) (by linarith) (by norm_num))
  have l7 : -val d.1 ≤ 2 ^ 700 := h.l1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) m2) (by positivity)).trans (by norm_num))
  obtain ⟨x1, x2, x3, x4, x5⟩ := xs_ok h' g h.fe (by rw [h.ve, h.hs])
  rw [← h.hs] at x3
  obtain ⟨r1, r2⟩ := rx_ok h' g
  obtain ⟨l1, l2, l3, l4⟩ := l_ok h' nd g Db
  obtain ⟨G, g1', g2, g3⟩ := lfI_ok h.fa h.fc h.a0 h.c0 h.fd l7
  have L0 := H.L0
  have l3' : |-val d.1 - f2L (val a) (val c) Z| ≤ 1 / 2 ^ 40 * f2L (val a) (val c) Z + 1 / 2 ^ 40 := by
    refine le_trans l3 ?_
    rw [abs_of_nonneg L0]; norm_num; linarith only [L0]
  have sq' : f2L (val a) (val c) Z ^ 2 ≤ 2602 * min (val a) (val c + f2L (val a) (val c) Z) + 2 := by
    rw [L]
    rcases g.hs with ⟨e, -⟩ | ⟨e, -⟩
    · rw [← e, aB, ← neg_sq] at sq; exact sq
    · rw [e, neg_zero, add_zero]
      have : 0 ≤ min (val a) (val c) := le_min ap.le cp.le
      linarith only [this]
  have zl : 1 / 2 ^ 1074 ≤ Z := by
    rcases g.hs with ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact h.xl
    · have k : (val a + val c) * Z = val a := by have := g.hB; linarith only [this, e]
      have sm := add_le_add (val_le_1024 h.fa) (val_le_1024 h.fc)
      by_contra! q
      have := mul_lt_mul'' (lt_of_le_of_lt sm (by norm_num : (2 : ℝ) ^ 1024 + 2 ^ 1024 < 2 ^ 1026)) q (by positivity) z0.le
      rw [k] at this
      have := h.a0.trans_lt this
      norm_num at this
  have F := f2x_ok (m := m) H (val_le_1024 h.fa) (h.hm.imp (fun q => q) (fun q => q.1)) zl sq' lo lo2 l3' g1' g3
  have P0 : (0 : ℝ) < 2 ^ m := by positivity
  have Q0 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  obtain ⟨f2, v2⟩ := Mathri.Special.RootFaithful.scale_exact g2 ff (m := ((2 * m : ℕ) : ℤ)) (by rw [vf, zpow_natCast])
      (Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val g2) (by positivity)) (by
    rw [zpow_natCast, abs_of_nonneg (mul_nonneg (le_trans (by positivity) F.s0) Q0.le)]
    have := mul_le_mul F.s1 (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * m ≤ 1000)) Q0.le (by norm_num)
    rw [one_mul] at this
    exact_mod_cast this)
  refine ⟨?_, F.S1, F.S2⟩
  have rel : ∀ {k j : ℝ} {p : Pair} {K : ℝ}, 0 < K → 0 ≤ k → k ≤ 4 → k + 1 / 2 ≤ j → Dw k p (K * X) → Dw j p (K * Z) := fun {k j p K} K0 k0 k4 kj hp => by
    refine Da.mono (Da.to hp (Y := K * Z) (F := 1 / 2 ^ 108 * (K * Z)) ?_) ?_
    · rw [← mul_sub, abs_mul, abs_of_pos K0]
      have := mul_le_mul_of_nonneg_left g.dx K0.le
      linarith only [this]
    · have KZ := mul_pos K0 z0
      have KX : |K * X| ≤ (1 + 1 / 2 ^ 108) * (K * Z) := by
        have q := (abs_sub_abs_le_abs_sub X Z).trans g.dx
        rw [abs_of_pos z0] at q
        rw [abs_mul, abs_of_pos K0]
        have := mul_le_mul_of_nonneg_left (show |X| ≤ (1 + 1 / 2 ^ 108) * Z by linarith only [q]) K0.le
        linarith only [this]
      rw [abs_of_pos KZ]
      have a := mul_le_mul_of_nonneg_left KX (show 0 ≤ k / 2 ^ 100 by positivity)
      have k5 := mul_le_mul_of_nonneg_right k4 KZ.le
      have k6 := mul_le_mul_of_nonneg_right kj KZ.le
      refine (add_le_add_left a _).trans ?_
      rw [show k / 2 ^ 100 * ((1 + 1 / 2 ^ 108) * (K * Z)) = 1 / 2 ^ 100 * (k * (K * Z)) + 1 / 2 ^ 208 * (k * (K * Z)) by ring, show j / 2 ^ 100 * (K *
          Z) = 1 / 2 ^ 100 * (j * (K * Z)) by ring]
      rw [add_mul] at k6
      norm_num at k5 k6 ⊢; linarith only [k5, k6, KZ]
  refine ⟨⟨H, ?_, h.fe, h.ve, h'.fas, h'.vas, a1, h'.fcs, h'.vcs, c1, h'.hx.fh, x1, x2, x3, r1, r2, g2, rfl, F.s0, F.s1, F.sL, F.sU, F.sb, f2, ?_, l1, ?_, ?_, x4, x5⟩,
    m2, h.hs, ?_, ?_, l4, ?_, fg, vg, F.xm, F.A1, F.A2, F.A3, F.A4, F.A5⟩
  · rcases h.hm with q | q
    · exact .inl (by rw [h.hs, q.1]; norm_num)
    · exact .inr (by rw [h.hs, q.1])
  · show val (lfI a c d.1 * f) = _
    rw [v2, h.hs, zpow_natCast]; field_simp
  · show Re _ _ (val (-d.1)) _
    rw [l2]; exact l3
  · rw [L, ← aB]; exact g.bD.trans (Db.trans (by norm_num))
  · have := rel P0 le_rfl (by norm_num) (by norm_num : (0 : ℝ) + 1 / 2 ≤ 2) (by rwa [mul_comm] at hT)
    rwa [mul_comm] at this
  · -- `1 - x`
    refine Da.mono (Da.to h'.hy (Y := 1 - Z) (F := 1 / 2 ^ 108 * (1 - Z)) ?_) ?_
    · rw [show 1 - X - (1 - Z) = -(X - Z) by ring, abs_neg]; exact g.dy
    · have := sub_pos.2 g.z1
      rw [abs_of_pos this]; norm_num; linarith only [this]
  · have := rel (K := (val a + val c) * s * 2 ^ m) (by positivity) (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) + 1 / 2 ≤ 4) (by
      rwa [show (val a + val c) * s * (X * 2 ^ m) = (val a + val c) * s * 2 ^ m * X by ring] at hr)
    rwa [show (val a + val c) * s * 2 ^ m * Z = (val a + val c) * Z * s * 2 ^ m by ring] at this

end Mathri.Special.BetaincReg.F64
