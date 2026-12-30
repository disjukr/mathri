/-
The arguments of the program's table at the start of the recurrence: `1/l²` (`mdN_ok`) and `t = (1 + x)/(1 + x + 2ly)` (`mdTp_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.MidArg
public import Mathri.Special.BetaincReg.F64.DWMul
import Mathri.Special.BetaincReg.F64.DWDiv
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {l x y a p : Pair} {L X Y A N : ℝ} {k : ℝ}

private theorem T3 {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a - c| ≤ A + C := (abs_sub _ _).trans (add_le_add h1 h2)

/-- Twice a pair. -/
def pDbl (p : Pair) : Pair := (d64 0x4000000000000000 * p.1, d64 0x4000000000000000 * p.2)

/-- `1/l²`. -/
def mdN (l : Pair) : Binary64 := d64 0x3ff0000000000000 / l.1 / l.1

/-- `1 + x`. -/
def mdO (x : Pair) : Pair := pAd2 (d64 0x3ff0000000000000, d64 0) x

/-- `t = (1 + x)/(1 + x + 2ly)`. -/
def mdTp (b : Bool) (l y x : Pair) : Pair := pDivN b (mdO x) (pAd2 (mdO x) (pDbl (pMul b l y)))

/-- `F·A` and `l`. -/
def mdSt (b : Bool) (B : Binary64) (l a y x : Pair) : Pair × Pair := (pMul b (mdPr b B (mdN l) (mdTp b l y x)) a, l)

theorem pDbl_ok (h : Dw k p X) (hk : k ≤ 2 ^ 40) (hX : |X| ≤ 2 ^ 890) : Dw k (pDbl p) (2 * X) := by
  obtain ⟨f2, v2⟩ := d64_two
  have hd := (Dw.head h hk).1
  have big : (2 : ℝ) ^ 890 * 64 ≤ 2 ^ 1000 := by norm_num
  have h1 : |val p.1| ≤ 2 * 2 ^ 890 := by norm_num at hd hX ⊢; linarith only [hd, hX]
  have h2 : |val p.2| ≤ 2 * 2 ^ 890 := h.sh.trans (by norm_num at h1 ⊢; linarith only [h1])
  have go : ∀ {z : Binary64}, Fin64 z → |val z| ≤ 2 * 2 ^ 890 → Fin64 (d64 0x4000000000000000 * z) ∧ val (d64 0x4000000000000000 * z) = 2 * val z :=
    fun {z} f b => by
      obtain ⟨f', e, -⟩ := op_mul f2 f (by rw [v2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [b, big])
      exact ⟨f', by rw [e, v2]; exact roundAt_of_onGrid (onGrid_two_mul (onGrid_val f))⟩
  obtain ⟨g1, w1⟩ := go h.fh h1
  obtain ⟨g2, w2⟩ := go h.fl h2
  refine ⟨g1, g2, ?_, ?_⟩
  · change |val (d64 0x4000000000000000 * p.2)| ≤ |val (d64 0x4000000000000000 * p.1)| / _
    rw [w1, w2, abs_mul, abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.sh (abs_nonneg _)
  · change |val (d64 0x4000000000000000 * p.1) + val (d64 0x4000000000000000 * p.2) - _| ≤ _
    rw [w1, w2, show 2 * val p.1 + 2 * val p.2 - 2 * X = 2 * (val p.1 + val p.2 - X) by ring, abs_mul, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.err (abs_nonneg _)

/-- `n` for a normalized `l`. -/
theorem mdN_ok (hl : Dw k l L) (nl : Nm l) (hk : k ≤ 2 ^ 40) (L0 : 15 / 2 ≤ L) (L1 : L ≤ 2 ^ 835) :
    Fin64 (mdN l) ∧ |val (mdN l) - 1 / L ^ 2| ≤ 33 / 8 / 2 ^ 53 * (1 / L ^ 2) + 1 / 2 ^ 900 := by
  obtain ⟨f1, v1⟩ := d64_one
  have L2 : 0 < L := by linarith only [L0]
  have eL : |L| = L := abs_of_pos L2
  obtain ⟨hd1, -, hd2⟩ := Dw.head hl hk
  have er := hl.err
  have ek := small_k hk L
  rw [eL] at hd1 hd2 er ek
  have nl' : |val l.2| ≤ |val l.1| / 2 ^ 53 := nl
  obtain ⟨h, eh⟩ : ∃ h, h = val l.1 := ⟨_, rfl⟩
  rw [← eh] at hd1 hd2 er nl'
  obtain ⟨g1, g2⟩ := abs_le.1 hd2
  have h0 : 0 < h := by norm_num at g1; linarith only [g1, L0]
  rw [abs_of_pos h0] at hd1 nl'
  have dh : |h - L| ≤ 101 / 100 / 2 ^ 53 * L := by
    have := T3 er nl'
    rw [show h + val l.2 - L - val l.2 = h - L by ring] at this
    refine this.trans ?_
    norm_num at hd1 ek ⊢; linarith only [hd1, ek, L0]
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / L := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 2 / 15 := by rw [hw, div_le_div_iff₀ L2 (by norm_num)]; linarith only [L0]
  have w2 : 1 / 2 ^ 835 ≤ w := by rw [hw]; exact one_div_le_one_div_of_le L2 L1
  -- `1/h = w·c`
  obtain ⟨c, hc⟩ : ∃ c, c = L / h := ⟨_, rfl⟩
  have ez : 1 / h = w * c := by rw [hw, hc]; field_simp
  have c1 : |c - 1| ≤ 102 / 100 / 2 ^ 53 := by
    rw [hc, show L / h - 1 = -((h - L) / h) by field_simp; ring, abs_neg, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    refine dh.trans ?_
    norm_num at g1 ⊢; linarith only [g1, L0]
  obtain ⟨c2, c3⟩ := abs_le.1 c1
  have c4 : 0 < c := by norm_num at c2; linarith only [c2]
  have c5 : c ≤ 2 := by norm_num at c3; linarith only [c3]
  have big : (4 : ℝ) ≤ 2 ^ 64 := by norm_num
  have z1 : |1 / h| ≤ 2 ^ 64 := by
    rw [ez, abs_of_pos (mul_pos w0 c4)]
    have := mul_le_mul w1 c5 c4.le (by norm_num)
    linarith only [this, big]
  obtain ⟨fq, vq⟩ := div_ok f1 hl.fh (by rw [← eh]; exact h0.ne') (by rw [v1, ← eh]; exact z1)
  have eq := rerr (val (d64 0x3ff0000000000000) / val l.1)
  rw [← vq, v1, ← eh, ez, abs_of_pos (mul_pos w0 c4)] at eq
  obtain ⟨q, hq⟩ : ∃ q, q = val (d64 0x3ff0000000000000 / l.1) := ⟨_, rfl⟩
  rw [← hq] at eq
  -- `q = w·d`
  obtain ⟨d, hd⟩ : ∃ d, d = q / w := ⟨_, rfl⟩
  have ed : q = w * d := by rw [hd]; field_simp
  have d1 : |d - c| ≤ 1 / 2 ^ 53 * c + 1 / 2 ^ 165 := by
    refine le_of_mul_le_mul_left ?_ w0
    rw [ed, ← mul_sub, abs_mul, abs_of_pos w0] at eq
    refine eq.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 835 * (1 / 2 ^ 165) := by norm_num
    have k := mul_le_mul_of_nonneg_right w2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 165)
    linarith only [this, k]
  obtain ⟨d2, d3⟩ := abs_le.1 d1
  have d4 : |d - 1| ≤ 203 / 100 / 2 ^ 53 := by
    norm_num at c2 c3 d2 d3 ⊢
    exact abs_le.2 ⟨by linarith only [c2, c3, d2], by linarith only [c3, d3]⟩
  have m1 : |c * d - 1| ≤ 306 / 100 / 2 ^ 53 := by
    have k : |(c - 1) * (d - 1)| ≤ 102 / 100 / 2 ^ 53 * (203 / 100 / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul c1 d4 (abs_nonneg _) (by positivity)
    rw [show c * d - 1 = (c - 1) + (d - 1) + (c - 1) * (d - 1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add c1 d4)) k).trans ?_)
    norm_num
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  have m0 : 0 < c * d := by norm_num at m2; linarith only [m2]
  have m5 : c * d ≤ 2 := by norm_num at m3; linarith only [m3]
  have ww : 0 < w * w := mul_pos w0 w0
  have w3 : w * w ≤ 1 := by have := mul_le_mul w1 w1 w0.le (by norm_num); norm_num at this ⊢; linarith only [this]
  have e2 : q / h = w * w * (c * d) := by rw [← mul_one_div, ez, ed]; ring
  have z2 : |q / h| ≤ 2 ^ 64 := by
    rw [e2, abs_of_pos (mul_pos ww m0)]
    have := mul_le_mul w3 m5 m0.le (by norm_num)
    linarith only [this, big]
  obtain ⟨fr, vr⟩ := div_ok fq hl.fh (by rw [← eh]; exact h0.ne') (by rw [← hq, ← eh]; exact z2)
  have er2 := rerr (val (d64 0x3ff0000000000000 / l.1) / val l.1)
  rw [← vr, ← hq, ← eh, e2, abs_of_pos (mul_pos ww m0)] at er2
  refine ⟨fr, ?_⟩
  change |val (d64 0x3ff0000000000000 / l.1 / l.1) - _| ≤ _
  generalize val (d64 0x3ff0000000000000 / l.1 / l.1) = r at *
  have eN : 1 / L ^ 2 = w * w := by rw [hw]; field_simp
  rw [eN]
  have m6 : |w * w * (c * d) - w * w| ≤ w * w * (306 / 100 / 2 ^ 53) := by
    rw [show w * w * (c * d) - w * w = w * w * (c * d - 1) by ring, abs_mul, abs_of_pos ww]; exact mul_le_mul_of_nonneg_left m1 ww.le
  have m7 : w * w * (c * d) ≤ w * w * (1 + 1 / 2 ^ 50) := mul_le_mul_of_nonneg_left (by norm_num at m3 ⊢; linarith only [m3]) ww.le
  have m6' : |-(w * w * (c * d) - w * w)| ≤ w * w * (306 / 100 / 2 ^ 53) := by rw [abs_neg]; exact m6
  have k := T3 er2 m6'
  rw [show r - w * w * (c * d) - -(w * w * (c * d) - w * w) = r - w * w by ring] at k
  refine k.trans ?_
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1000 = t1 at *
  generalize (1 : ℝ) / 2 ^ 900 = t2 at *
  norm_num at m7 ⊢
  linarith only [m7, t, ww]

/-- `t`. -/
theorem mdTp_ok (b : Bool) {kl ky kx : ℝ} (hl : Dw kl l L) (hy : Dw ky y Y) (hx : Dw kx x X) (l1 : kl ≤ 2 ^ 8) (y1 : ky ≤ 2 ^ 8) (x1 : kx ≤ 2 ^ 8)
    (rL : Rg L) (rY : Rg Y) (X0 : 0 ≤ X) (X1 : X ≤ 1) (R0 : 1 / 5 ≤ L * Y) (R1 : L * Y ≤ 16) :
    Da (1 / 2 ^ 88) (mdTp b l y x) ((1 + X) / (1 + X + 2 * (L * Y))) := by
  obtain ⟨f1, v1⟩ := d64_one
  obtain ⟨f0, v0⟩ := d64_zero
  have big : ∀ {r : ℝ}, 1 / 5 ≤ r → r ≤ 64 → Rg r := fun {r} h1 h2 => by
    constructor
    · rw [abs_of_pos (by linarith only [h1])]; exact le_trans (by norm_num) h1
    · rw [abs_of_pos (by linarith only [h1])]; exact h2.trans (by norm_num)
  have ax : |X| ≤ 2 ^ 890 := by rw [abs_of_nonneg X0]; exact X1.trans (by norm_num)
  have o := (Dw.add (m := 2 ^ 8) (Dw.single f1 f0 v0).1 hx (by rw [v1]; linarith only [X0]) (by norm_num) x1 (by norm_num) (by rw [v1]; norm_num) ax).1
  rw [v1] at o
  have m := (Dw.mul b hl hy (l1.trans (by norm_num)) (y1.trans (by norm_num)) rL rY (big R0 (by linarith only [R1]))).1
  have rm := big R0 (by linarith only [R1] : L * Y ≤ 64)
  have d := pDbl_ok (m.mono (j := 2 ^ 10) (by norm_num at l1 y1 ⊢; linarith only [l1, y1])) (by norm_num) rm.hi
  have oo : |1 + X| ≤ 2 ^ 890 := (big (by linarith only [X0]) (by linarith only [X1])).hi
  have s := (Dw.add (m := 2 ^ 10) o d (mul_nonneg (by linarith only [X0]) (by linarith only [R0])) (by norm_num) (by norm_num) (by norm_num) oo
    (big (by linarith only [R0]) (by linarith only [R1])).hi).1
  have p1 : 0 < 1 + X + 2 * (L * Y) := by linarith only [X0, R0]
  have q1 : (1 + X) / (1 + X + 2 * (L * Y)) ≤ 1 := by rw [div_le_one p1]; linarith only [R0]
  have q0 : 1 / 34 ≤ (1 + X) / (1 + X + 2 * (L * Y)) := by rw [div_le_div_iff₀ (by norm_num) p1]; linarith only [X0, R1]
  have r := (Dw.div b o s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (big (by linarith only [X0]) (by linarith only [X1]))
    (big (by linarith only [X0, R0]) (by linarith only [X1, R1])) ⟨by rw [abs_of_pos (by linarith only [q0])]; exact le_trans (by norm_num) q0,
      by rw [abs_of_pos (by linarith only [q0])]; exact q1.trans (by norm_num)⟩).1
  refine Da.mono r ?_
  rw [abs_of_pos (by linarith only [q0])]
  norm_num
  linarith only [q1]

end Mathri.Special.BetaincReg.F64
