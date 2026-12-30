/-
Where the program does not take the uniform form (`ltT_no`): `w ≤ -0.148` or `2w² ≥ 13.8·c`, what the fraction needs.
-/
module

public import Mathri.Special.BetaincReg.F64.LowT
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {c w : Binary64} {C w0 : ℝ}

/-- From the rounded sides to `w0`. -/
private theorem no_core {v r p q e : ℝ} (Cp : 0 < C) (C1 : C ≤ 1 / 4) (hw : |v - w0| ≤ 1 / 2 ^ 50 * |w0| + 1 / 2 ^ 48 * C) (h1 : |w0| ≤ 1) (hr : 1389 / 100 * C ≤ r)
    (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 50 * C) (hp : |p - 2 * v| ≤ 1 / 2 ^ 53 * |2 * v| + e) (hq : |q - p * v| ≤ 1 / 2 ^ 53 * |p * v| + e) (t : r < q) :
    69 / 5 * C ≤ 2 * w0 ^ 2 := by
  have W0 := abs_nonneg w0
  have av : |v| ≤ 101 / 100 := by
    have := abs_add_le (v - w0) w0
    rw [sub_add_cancel] at this
    norm_num at hw; linarith only [this, hw, h1, C1, W0]
  have v0 := abs_nonneg v
  have V0 := sq_nonneg v
  have pv : |p * v - 2 * v ^ 2| ≤ 1 / 2 ^ 53 * (2 * v ^ 2) + 2 * e := by
    rw [show p * v - 2 * v ^ 2 = (p - 2 * v) * v by ring, abs_mul]
    have m := mul_le_mul_of_nonneg_right hp v0
    rw [abs_mul, abs_two, show (1 / 2 ^ 53 * (2 * |v|) + e) * |v| = 1 / 2 ^ 53 * (2 * (|v| * |v|)) + e * |v| by ring, abs_mul_abs_self, ← sq] at m
    have := mul_le_mul_of_nonneg_left (av.trans (by norm_num : (101 : ℝ) / 100 ≤ 2)) e0
    linarith only [m, this]
  have b := abs_le.1 pv
  have pp : |p * v| ≤ 3 * v ^ 2 + 2 * e := by rw [abs_le]; norm_num at b ⊢; constructor <;> linarith only [b.1, b.2, V0, e0]
  have a := (abs_le.1 hq).2
  have qL : 1388 / 100 * C ≤ 2 * (1 + 1 / 2 ^ 40) * v ^ 2 := by
    norm_num at a b pp e1 ⊢
    linarith only [a, b.2, pp, hr, t, e1, Cp, V0]
  obtain ⟨d, hd⟩ : ∃ d, d = v - w0 := ⟨_, rfl⟩
  rw [← hd] at hw
  have d2 : d ^ 2 ≤ 1 / 2 ^ 40 * w0 ^ 2 + 1 / 2 ^ 40 * C := by
    have m := mul_self_le_mul_self (abs_nonneg d) hw
    rw [abs_mul_abs_self, ← sq] at m
    refine m.trans ?_
    have k : (1 / 2 ^ 50 * |w0| + 1 / 2 ^ 48 * C) * (1 / 2 ^ 50 * |w0| + 1 / 2 ^ 48 * C) = (1 / 2 ^ 50) ^ 2 * w0 ^ 2 + (1 / 2 ^ 97 * |w0| + 1 / 2 ^ 96 * C) * C := by
      rw [← sq_abs w0]; ring
    rw [k]
    have n : 1 / 2 ^ 97 * |w0| + 1 / 2 ^ 96 * C ≤ 1 / 2 ^ 40 := by norm_num; linarith only [h1, C1]
    have := mul_le_mul_of_nonneg_right n Cp.le
    have := sq_nonneg w0
    norm_num at *; linarith
  have e3 : v ^ 2 ≤ (1 + 1 / 2 ^ 10) * w0 ^ 2 + (1 + 2 ^ 10) * d ^ 2 := by
    have := sq_nonneg (w0 / 2 ^ 5 - 2 ^ 5 * d)
    have q : v = w0 + d := by rw [hd]; ring
    rw [q]
    rw [show (w0 / 2 ^ 5 - 2 ^ 5 * d) ^ 2 = 1 / 2 ^ 10 * w0 ^ 2 - 2 * w0 * d + 2 ^ 10 * d ^ 2 by ring] at this
    rw [show (w0 + d) ^ 2 = w0 ^ 2 + 2 * w0 * d + d ^ 2 by ring]
    linarith only [this]
  have := sq_nonneg w0
  norm_num at d2 e3 qL ⊢; linarith only [d2, e3, qL, Cp, this]

theorem ltT_no (fc : Fin64 c) (fw : Fin64 w) (hc : Re (2 + 1 / 2 ^ 48) (1 / 2 ^ 1072) (val c) C) (C0 : 1 / 2 ^ 1024 ≤ C) (C1 : C ≤ 1 / 4)
    (hw : |val w - w0| ≤ 5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 99 * C + 1 / 2 ^ 1074) (h1 : |w0| ≤ 1) (t : ¬ltT c w) :
    w0 ≤ -(37 / 250) ∨ 69 / 5 * C ≤ 2 * w0 ^ 2 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbfc3126e978d4fdf) (q := -5368290755825631 / 36028797018963968) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x402bcccccccccccd) (q := 7825004352556237 / 562949953421312) (by decide +kernel)
  push_cast at v1 v2 v3
  have Cp : 0 < C := lt_of_lt_of_le (by positivity) C0
  have W0 := abs_nonneg w0
  have g : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 50 * C := by
    have := mul_le_mul_of_nonneg_left C0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    exact le_trans (by norm_num) this
  have g2 : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 48 * C := by
    have := mul_le_mul_of_nonneg_left C0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    exact le_trans (by norm_num) this
  have g3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 50 * C := le_trans (by norm_num) g
  have hw1 : |val w - w0| ≤ 1 / 2 ^ 50 * |w0| + 1 / 2 ^ 48 * C := by
    refine hw.trans ?_
    generalize (1 : ℝ) / 2 ^ 1074 = e at g ⊢
    norm_num at g ⊢; linarith only [g, Cp, W0]
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have aw : |val w| ≤ 101 / 100 := by
    have := abs_add_le (val w - w0) w0
    rw [sub_add_cancel] at this
    norm_num at hw1; linarith only [this, hw1, h1, C1, W0]
  have t : val w < val (d64 0xbfc3126e978d4fdf) ∨ d64 0x402bcccccccccccd * c < d64 0x4000000000000000 * w * w := by
    rw [ltT, not_and_or, not_not, not_not, lt_iff fw f1] at t; exact t
  rcases t with t | t
  · left
    rw [show val (d64 0xbfc3126e978d4fdf) = -5368290755825631 / 36028797018963968 from v1] at t
    have := (abs_le.1 hw1).1
    norm_num at this t ⊢; linarith only [this, t, h1, C1]
  · right
    have hc' : |val c - C| ≤ (2 + 1 / 2 ^ 48) / 2 ^ 53 * |C| + 1 / 2 ^ 1072 := hc
    rw [abs_of_pos Cp] at hc'
    have cU := abs_le.1 (hc'.trans (add_le_add_right g2 _))
    have r1 : |val (d64 0x402bcccccccccccd) * val c| ≤ 1391 / 100 * C ∧ 13899 / 1000 * C ≤ val (d64 0x402bcccccccccccd) * val c := by
      rw [show val (d64 0x402bcccccccccccd) = 7825004352556237 / 562949953421312 from v3, abs_le]
      norm_num at cU ⊢; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [cU.1, cU.2, Cp]
    obtain ⟨fr, vr, -⟩ := op_mul f3 fc (r1.1.trans (by linarith only [C1, big]))
    have er := u_eta (val (d64 0x402bcccccccccccd) * val c)
    rw [← vr] at er
    have p1 : |val (d64 0x4000000000000000) * val w| ≤ 3 := by
      rw [show val (d64 0x4000000000000000) = 2 from v2, abs_mul, abs_two]; linarith only [aw]
    obtain ⟨fp, vp, -⟩ := op_mul f2 fw (p1.trans (by linarith only [big]))
    have ep := u_eta (val (d64 0x4000000000000000) * val w)
    rw [← vp] at ep
    have g4 : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    have p3 : |val (d64 0x4000000000000000 * w)| ≤ 5 := by
      have := abs_add_le (val (d64 0x4000000000000000 * w) - val (d64 0x4000000000000000) * val w) (val (d64 0x4000000000000000) * val w)
      rw [sub_add_cancel] at this
      have k := ep.trans (add_le_add (mul_le_mul_of_nonneg_left p1 (by positivity)) g4)
      refine this.trans ((add_le_add k p1).trans (by norm_num))
    obtain ⟨fq, vq, -⟩ := op_mul fp fw (by rw [abs_mul]; exact (mul_le_mul p3 aw (abs_nonneg _) (by norm_num)).trans (by linarith only [big]))
    have eq := u_eta (val (d64 0x4000000000000000 * w) * val w)
    rw [← vq] at eq
    rw [lt_iff fr fq] at t
    rw [show val (d64 0x4000000000000000) = 2 from v2] at ep
    refine no_core Cp C1 hw1 h1 ?_ (by positivity) g3 ep eq t
    have a := (abs_le.1 er).1
    have a2 := mul_le_mul_of_nonneg_left r1.1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    norm_num at a a2 g3 ⊢; linarith only [a, a2, r1.2, g3, Cp]

end Mathri.Special.BetaincReg.F64
