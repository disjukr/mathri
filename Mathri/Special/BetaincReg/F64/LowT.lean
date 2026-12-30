/-
What `sLow` is given, from the computed `c` and `w` and the two tests of the program (`lowT`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowD
public import Mathri.Special.F64.DqPr
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.Special.F64.RootScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg Mathri.Special.RootFaithful

set_option exponentiation.threshold 2000

variable {c w : Binary64} {C w0 : ℝ}

/-- `32c - 1`. -/
def ltC (b : Bool) (c : Binary64) : Binary64 := pFm b (d64 0x4040000000000000) c (d64 0xbff0000000000000)
/-- `13w/2`. -/
def ltW (w : Binary64) : Binary64 := d64 0x401a000000000000 * w
/-- `√(c/2π)`. -/
def ltG (c : Binary64) : Binary64 := ExecFloat.Binary.sqrt c * d64 0x3fd9884533d43651
/-- The program takes the uniform form: `w ≥ -0.149` and `2w² ≤ 13.9c`. -/
def ltT (c w : Binary64) : Prop := ¬ w < d64 0xbfc3126e978d4fdf ∧ ¬ d64 0x402bcccccccccccd * c < d64 0x4000000000000000 * w * w

theorem ltC_ok (b : Bool) (fc : Fin64 c) (hc : Re (2 + 1 / 2 ^ 48) (1 / 2 ^ 1072) (val c) C) (C0 : 0 < C) (C1 : C ≤ 1 / 16) :
    Fin64 (ltC b c) ∧ |val (ltC b c) - (32 * C - 1)| ≤ 5005 / 1000 / 2 ^ 53 := by
  obtain ⟨f32, v32⟩ := of_decodes (w := 0x4040000000000000) (q := 32) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at v32 v1
  have hc' : |val c - C| ≤ (2 + 1 / 2 ^ 48) / 2 ^ 53 * |C| + 1 / 2 ^ 1072 := hc
  rw [abs_of_pos C0] at hc'
  have g : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 100 := by norm_num
  have hc2 : |val c - C| ≤ (2 + 1 / 2 ^ 20) / 2 ^ 53 * (1 / 16) := by norm_num at hc' g ⊢; linarith only [hc', g, C1]
  obtain ⟨h1, h2⟩ := abs_le.1 hc2
  have g3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  have q : |val (d64 0x4040000000000000) * val c + val (d64 0xbff0000000000000)| ≤ 1 + 1 / 2 ^ 40 := by
    rw [show val (d64 0x4040000000000000) = 32 from v32, show val (d64 0xbff0000000000000) = -1 from v1, abs_le]
    norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2, C0, C1]
  have fin : ∀ {z : Binary64}, Fin64 z → |val z - (val (d64 0x4040000000000000) * val c + val (d64 0xbff0000000000000))| ≤
      1 / 2 ^ 53 * |val (d64 0x4040000000000000) * val c + val (d64 0xbff0000000000000)| + 1 / 2 ^ 1075 → |val z - (32 * C - 1)| ≤ 5005 / 1000 / 2 ^ 53 :=
          fun {z} _ h => by
    have k := h.trans (add_le_add (mul_le_mul_of_nonneg_left q (by positivity)) g3)
    rw [show val (d64 0x4040000000000000) = 32 from v32, show val (d64 0xbff0000000000000) = -1 from v1] at k
    obtain ⟨k1, k2⟩ := abs_le.1 k
    rw [abs_le]; norm_num at k1 k2 h1 h2 ⊢; constructor <;> linarith only [k1, k2, h1, h2]
  have big : (1 : ℝ) + 1 / 2 ^ 40 ≤ 2 ^ 1000 := by norm_num
  unfold ltC pFm
  cases b
  · -- `32c` is exact
    have v0 : |val c| ≤ 1 := abs_le.2 (by norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2, C0, C1])
    have ex : Model.roundAt fmt (val (d64 0x4040000000000000) * val c) = val (d64 0x4040000000000000) * val c := by
      rw [show val (d64 0x4040000000000000) = 32 from v32, mul_comm]
      have := onGrid_scale_up (onGrid_val fc) (m := 5) (by norm_num)
      norm_num at this
      exact roundAt_of_onGrid this
    obtain ⟨f2, v2, -⟩ := op_mul f32 fc (by rw [show val (d64 0x4040000000000000) = 32 from v32, abs_mul]; norm_num; linarith only [v0])
    rw [ex] at v2
    obtain ⟨f3, v3, -⟩ := op_add f2 f1 (by rw [v2]; exact q.trans big)
    have er := u_eta (val (d64 0x4040000000000000 * c) + val (d64 0xbff0000000000000))
    rw [← v3, v2] at er
    exact ⟨f3, fin f3 er⟩
  · have f :=
        fma_fin f32 fc f1
        (q.trans (big.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))))
    have er := u_eta (val (d64 0x4040000000000000) * val c + val (d64 0xbff0000000000000))
    rw [← fma_val f] at er
    exact ⟨f, fin f er⟩

/-- The test, in reals. -/
theorem ltT_ok (fc : Fin64 c) (fw : Fin64 w) (hc : Re (2 + 1 / 2 ^ 48) (1 / 2 ^ 1072) (val c) C) (C0 : 1 / 2 ^ 1024 ≤ C) (C1 : C ≤ 1 / 16)
    (hw : |val w - w0| ≤ 5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 99 * C + 1 / 2 ^ 1074) (n0 : w0 ≤ 0) (t : ltT c w) :
    -(3 / 20) < w0 ∧ 2 * w0 ^ 2 ≤ 1392 / 100 * C ∧ |val w| ≤ 3 / 20 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbfc3126e978d4fdf) (q := -5368290755825631 / 36028797018963968) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x402bcccccccccccd) (q := 7825004352556237 / 562949953421312) (by decide +kernel)
  push_cast at v1 v2 v3
  have Cp : 0 < C := lt_of_lt_of_le (by positivity) C0
  obtain ⟨t1, t2⟩ := t
  rw [lt_iff fw f1, not_lt, show val (d64 0xbfc3126e978d4fdf) = -5368290755825631 / 36028797018963968 from v1] at t1
  have g : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 50 * C := by
    have := mul_le_mul_of_nonneg_left C0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50)
    exact le_trans (by norm_num) this
  have aw : |w0| = -w0 := abs_of_nonpos n0
  have hw1 : |val w - w0| ≤ 5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 49 * C := by
    refine hw.trans ?_
    generalize (1 : ℝ) / 2 ^ 1074 = e at g ⊢
    norm_num at g ⊢; linarith only [g, Cp]
  have hw2 := hw1
  rw [aw] at hw2
  obtain ⟨h1, h2⟩ := abs_le.1 hw2
  have lo : -(3 / 20) < w0 := by norm_num at h1 h2 t1 ⊢; linarith only [h1, h2, t1, C1]
  have avw : |val w| ≤ 3 / 20 := abs_le.2 (by norm_num at h1 h2 t1 lo ⊢; constructor <;> linarith only [h1, h2, t1, C1, lo, n0])
  refine ⟨lo, ?_, avw⟩
  -- the two sides of the test
  have hc' : |val c - C| ≤ (2 + 1 / 2 ^ 48) / 2 ^ 53 * |C| + 1 / 2 ^ 1072 := hc
  rw [abs_of_pos Cp] at hc'
  have g2 : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 48 * C := by
    have := mul_le_mul_of_nonneg_left C0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    exact le_trans (by norm_num) this
  have cU : |val c| ≤ (1 + 1 / 2 ^ 47) * C := by
    have := abs_le.1 (hc'.trans (add_le_add_right g2 _))
    rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, Cp]
  have g3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 50 * C := le_trans (by norm_num) g
  have r1 : |val (d64 0x402bcccccccccccd) * val c| ≤ 1391 / 100 * C := by
    rw [show val (d64 0x402bcccccccccccd) = 7825004352556237 / 562949953421312 from v3, abs_mul, abs_of_pos (by norm_num)]
    norm_num at cU ⊢; linarith only [cU, Cp]
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fr, vr, -⟩ := op_mul f3 fc (r1.trans (by linarith only [C1, big]))
  have er := u_eta (val (d64 0x402bcccccccccccd) * val c)
  rw [← vr] at er
  have p1 : |val (d64 0x4000000000000000) * val w| ≤ 3 / 10 := by
    rw [show val (d64 0x4000000000000000) = 2 from v2, abs_mul, abs_two]; linarith only [avw]
  obtain ⟨fp, vp, -⟩ := op_mul f2 fw (p1.trans (by linarith only [big]))
  have ep := u_eta (val (d64 0x4000000000000000) * val w)
  rw [← vp, show val (d64 0x4000000000000000) = 2 from v2] at ep
  have aW := abs_nonneg (val w)
  have g4 : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by positivity
  have p2 : |val (d64 0x4000000000000000 * w) * val w| ≤ 1 := by
    have t := abs_sub_abs_le_abs_sub (val (d64 0x4000000000000000 * w)) (2 * val w)
    have a2 : |2 * val w| = 2 * |val w| := by rw [abs_mul, abs_two]
    rw [a2] at t ep
    have : |val (d64 0x4000000000000000 * w)| ≤ 2 := by norm_num at t ep g4 ⊢; linarith only [t, ep, g4, avw]
    rw [abs_mul]
    exact (mul_le_mul this avw aW (by norm_num)).trans (by norm_num)
  obtain ⟨fq, vq, -⟩ := op_mul fp fw (p2.trans (by linarith only [big]))
  have eq := u_eta (val (d64 0x4000000000000000 * w) * val w)
  rw [← vq] at eq
  rw [lt_iff fr fq, not_lt] at t2
  generalize val (d64 0x4000000000000000 * w * w) = q at *
  generalize val (d64 0x402bcccccccccccd * c) = r at *
  generalize val (d64 0x402bcccccccccccd) * val c = r' at *
  generalize val (d64 0x4000000000000000 * w) = p at *
  generalize val w = v at *
  generalize (1 : ℝ) / 2 ^ 1075 = e at *
  have rU : r ≤ 13911 / 1000 * C := by
    have a := (abs_le.1 er).2
    have b := le_abs_self r'
    norm_num at a g3 ⊢; linarith only [a, b, r1, g3, Cp]
  -- `p·v` against `2v²`
  have pv : |p * v - 2 * v ^ 2| ≤ 1 / 2 ^ 53 * (2 * v ^ 2) + e := by
    rw [show p * v - 2 * v ^ 2 = (p - 2 * v) * v by ring, abs_mul]
    have m := mul_le_mul_of_nonneg_right ep aW
    rw [abs_mul, abs_two, show (1 / 2 ^ 53 * (2 * |v|) + e) * |v| = 1 / 2 ^ 53 * (2 * (|v| * |v|)) + e * |v| by ring, abs_mul_abs_self, ← sq] at m
    have := mul_le_mul_of_nonneg_left (avw.trans (by norm_num : (3 : ℝ) / 20 ≤ 1)) e0
    linarith only [m, this]
  have V0 := sq_nonneg v
  have qL : 2 * v ^ 2 ≤ 13912 / 1000 * C := by
    have a := (abs_le.1 eq).1
    have b := abs_le.1 pv
    have pp : |p * v| ≤ 3 * v ^ 2 + e := by rw [abs_le]; norm_num at b ⊢; constructor <;> linarith only [b.1, b.2, V0]
    norm_num at a b pp g3 ⊢
    linarith only [a, b.1, pp, rU, t2, g3, Cp, V0]
  -- from `v` to `w0`
  obtain ⟨d, hd⟩ : ∃ d, d = v - w0 := ⟨_, rfl⟩
  rw [← hd] at hw1
  have d2 : d ^ 2 ≤ 1 / 2 ^ 90 * w0 ^ 2 + 1 / 2 ^ 90 * C := by
    have m := mul_self_le_mul_self (abs_nonneg d) hw1
    rw [abs_mul_abs_self, ← sq] at m
    have k : (5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 49 * C) * (5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 49 * C) =
      (5001 / 1000 / 2 ^ 53) ^ 2 * w0 ^ 2 + (2 * (5001 / 1000 / 2 ^ 53) * (1 / 2 ^ 49) * |w0| + (1 / 2 ^ 49) ^ 2 * C) * C := by rw [← sq_abs w0]; ring
    rw [k] at m
    have w1 : |w0| ≤ 1 := by rw [aw]; linarith only [lo]
    have n : (2 * (5001 / 1000 / 2 ^ 53) * (1 / 2 ^ 49) * |w0| + (1 / 2 ^ 49) ^ 2 * C) ≤ 1 / 2 ^ 90 := by norm_num; linarith only [w1, C1]
    have n' := mul_le_mul_of_nonneg_right n Cp.le
    have := sq_nonneg w0
    norm_num at m n' ⊢; linarith only [m, n', this]
  have e3 : w0 ^ 2 ≤ (1 + 1 / 2 ^ 20) * v ^ 2 + (1 + 2 ^ 20) * d ^ 2 := by
    have := sq_nonneg (v / 2 ^ 10 + 2 ^ 10 * d)
    have q : w0 = v - d := by rw [hd]; ring
    rw [q]
    rw [show (v / 2 ^ 10 + 2 ^ 10 * d) ^ 2 = 1 / 2 ^ 20 * v ^ 2 + 2 * v * d + 2 ^ 20 * d ^ 2 by ring] at this
    rw [show (v - d) ^ 2 = v ^ 2 - 2 * v * d + d ^ 2 by ring]
    linarith only [this]
  have := sq_nonneg w0
  norm_num at d2 e3 ⊢; linarith only [d2, e3, qL, Cp, this, V0]

theorem ltW_ok (fw : Fin64 w) (C1 : C ≤ 1 / 16) (hw : |val w - w0| ≤ 5001 / 1000 / 2 ^ 53 * |w0| + 1 / 2 ^ 99 * C + 1 / 2 ^ 1074)
    (h : |w0| ≤ 3 / 20) : Fin64 (ltW w) ∧ |val (ltW w) - 13 * w0 / 2| ≤ 605 / 100 / 2 ^ 53 := by
  obtain ⟨f6, v6⟩ := of_decodes (w := 0x401a000000000000) (q := 13 / 2) (by decide +kernel)
  push_cast at v6
  have g : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 100 := by norm_num
  have g3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
  have hw' : |val w - w0| ≤ 5002 / 1000 / 2 ^ 53 * (3 / 20) := by norm_num at hw g ⊢; linarith only [hw, g, C1, h]
  obtain ⟨h1, h2⟩ := abs_le.1 hw'
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have q : |val (d64 0x401a000000000000) * val w| ≤ 976 / 1000 := by
    rw [show val (d64 0x401a000000000000) = 13 / 2 from v6, abs_le]
    norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2, h3, h4]
  obtain ⟨f, v, -⟩ := op_mul f6 fw (q.trans (by norm_num))
  have er := u_eta (val (d64 0x401a000000000000) * val w)
  rw [← v] at er
  have k := er.trans (add_le_add (mul_le_mul_of_nonneg_left q (by positivity)) g3)
  rw [show val (d64 0x401a000000000000) = 13 / 2 from v6] at k
  obtain ⟨k1, k2⟩ := abs_le.1 k
  refine ⟨f, ?_⟩
  show |val (d64 0x401a000000000000 * w) - _| ≤ _
  rw [abs_le]; norm_num at k1 k2 h1 h2 ⊢; constructor <;> linarith only [k1, k2, h1, h2]

theorem ltG_ok (fc : Fin64 c) (hc : Re (2 + 1 / 2 ^ 48) (1 / 2 ^ 1072) (val c) C) (C0 : 1 / 2 ^ 1024 ≤ C) (C1 : C ≤ 1 / 16) :
    Fin64 (ltG c) ∧ |val (ltG c) - √(C / (2 * Real.pi))| ≤ 357 / 100 / 2 ^ 53 * √(C / (2 * Real.pi)) + 1 / 2 ^ 200 := by
  obtain ⟨fk, vk⟩ := of_decodes (w := 0x3fd9884533d43651) (q := 7186705221432913 / 18014398509481984) (by decide +kernel)
  push_cast at vk
  have Cp : 0 < C := lt_of_lt_of_le (by positivity) C0
  have hc' : |val c - C| ≤ (2 + 1 / 2 ^ 48) / 2 ^ 53 * |C| + 1 / 2 ^ 1072 := hc
  rw [abs_of_pos Cp] at hc'
  have g2 : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 48 * C := by
    have := mul_le_mul_of_nonneg_left C0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 48)
    exact le_trans (by norm_num) this
  have cL : (1 - 1 / 2 ^ 47) ^ 2 * C ≤ val c := by
    have := abs_le.1 (hc'.trans (add_le_add_right g2 _))
    norm_num at this ⊢; linarith only [this.1, Cp]
  have c0 : 0 ≤ val c := le_trans (by positivity) cL
  have fs := sqrt_fin fc c0
  have vs := sqrt_val fc c0
  have es := u_eta (√(val c))
  rw [← vs] at es
  -- the square roots
  have S0 : 0 < √C := Real.sqrt_pos.2 Cp
  have S1 : √C ≤ 1 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; exact C1.trans (by norm_num)
  have Sq := Real.mul_self_sqrt Cp.le
  have sL : (1 - 1 / 2 ^ 47) * √C ≤ √(val c) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt Cp.le]; exact cL
  have sq2 := Real.mul_self_sqrt c0
  have S2 : 1 / 2 ^ 512 ≤ √C := Real.le_sqrt_of_sq_le (le_trans (by norm_num) C0)
  have dS : |√(val c) - √C| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 * √C + 1 / 2 ^ 560 := by
    have k : |√(val c) - √C| * (√(val c) + √C) = |val c - C| := by
      rw [← abs_of_pos (show 0 < √(val c) + √C by linarith only [S0, Real.sqrt_nonneg (val c)]), ← abs_mul]
      congr 1; nlinarith only [Sq, sq2]
    have hp : 0 < √(val c) + √C := by linarith only [S0, Real.sqrt_nonneg (val c)]
    refine le_of_mul_le_mul_right ?_ hp
    rw [k]
    refine hc'.trans ?_
    have m := mul_le_mul_of_nonneg_left (show (2 - 1 / 2 ^ 47) * √C ≤ √(val c) + √C by linarith only [sL])
        (show 0 ≤ (1 + 1 / 2 ^ 20) / 2 ^ 53 * √C + 1 / 2 ^ 560 by positivity)
    refine le_trans ?_ m
    rw [show ((1 + 1 / 2 ^ 20) / 2 ^ 53 * √C + 1 / 2 ^ 560) * ((2 - 1 / 2 ^ 47) * √C) = (1 + 1 / 2 ^ 20) / 2 ^ 53 * (2 - 1 / 2 ^ 47) * (√C * √C) + (2 - 1 / 2 ^ 47) *
        (1 / 2 ^ 560 * √C) by ring, Sq]
    have a := mul_le_mul_of_nonneg_left S2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 560)
    have b : (1 : ℝ) / 2 ^ 1072 ≤ 1 / 2 ^ 560 * (1 / 2 ^ 512) := by norm_num
    have ab := b.trans a
    generalize (1 : ℝ) / 2 ^ 560 * √C = z at *
    generalize (1 : ℝ) / 2 ^ 1072 = y at *
    have y0 : 0 ≤ z := by have : (0 : ℝ) ≤ 1 / 2 ^ 1072 := by positivity
                          exact le_trans (by positivity) a
    norm_num; linarith only [ab, y0, Cp]
  -- the constant
  have p0 := Real.pi_gt_d20
  have p1 := Real.pi_lt_d20
  have Pp : 0 < 2 * Real.pi := by linarith only [p0]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (√(2 * Real.pi))⁻¹ := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact inv_pos.2 (Real.sqrt_pos.2 Pp)
  have κ2 : κ ^ 2 * (2 * Real.pi) = 1 := by rw [hκ, inv_pow, Real.sq_sqrt Pp.le]; exact inv_mul_cancel₀ Pp.ne'
  have G0 : √(C / (2 * Real.pi)) = √C * κ := by rw [Real.sqrt_div Cp.le, hκ, div_eq_mul_inv]
  have κ1 : κ ≤ 2 / 5 := by nlinarith only [κ2, p0, κ0]
  have κ3 : 39 / 100 ≤ κ := by nlinarith only [κ2, p1, κ0]
  have dk : |val (d64 0x3fd9884533d43651) - κ| ≤ 563 / 1000 / 2 ^ 53 * κ := by
    rw [show val (d64 0x3fd9884533d43651) = 7186705221432913 / 18014398509481984 from vk, abs_le]
    constructor
    · have : (1 - 563 / 1000 / 2 ^ 53) * κ ≤ 7186705221432913 / 18014398509481984 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        have : κ ^ 2 = 1 / (2 * Real.pi) := by field_simp; linarith only [κ2]
        rw [mul_pow, this, mul_one_div, div_le_iff₀ Pp]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p0.le zero_le_two) (by positivity))
        norm_num
      linarith only [this]
    · have : 7186705221432913 / 18014398509481984 ≤ (1 + 563 / 1000 / 2 ^ 53) * κ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have : κ ^ 2 = 1 / (2 * Real.pi) := by field_simp; linarith only [κ2]
        rw [mul_pow, this, mul_one_div, le_div_iff₀ Pp]
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p1.le zero_le_two) (by positivity)) ?_
        norm_num
      linarith only [this]
  rw [G0]
  -- together
  have r1 : Re 1 (1 / 2 ^ 1075) (val (ExecFloat.Binary.sqrt c)) (√(val c)) := es
  have r2 : Re (1 + 1 / 2 ^ 20) (1 / 2 ^ 560) (√(val c)) (√C) := by unfold Re; rw [abs_of_pos S0]; exact dS
  have r3 := Re.rnd r2 (by exact es) (by norm_num) (by positivity)
  have r4 : Re (563 / 1000) 0 (val (d64 0x3fd9884533d43651)) κ := by unfold Re; rw [abs_of_pos κ0, add_zero]; exact dk
  have m := Re.mul r3 r4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
  have sz : |√C * κ| ≤ 1 := by rw [abs_of_pos (mul_pos S0 κ0)]; exact (mul_le_mul S1 κ1 κ0.le (by norm_num)).trans (by norm_num)
  have sm : 2 * (2 * (1 / 2 ^ 560) + 1 / 2 ^ 1075) * |κ| ≤ (1 : ℝ) / 2 ^ 500 := by
    rw [abs_of_pos κ0]
    refine (mul_le_mul_of_nonneg_left κ1 (by positivity)).trans (by norm_num)
  have m' := m.mono le_rfl sm
  obtain ⟨f, v, -⟩ := op_mul fs fk (Re.fin m' (by norm_num) sz (by norm_num) (by norm_num))
  have ef := u_eta (val (ExecFloat.Binary.sqrt c) * val (d64 0x3fd9884533d43651))
  rw [← v] at ef
  have e := (Re.rnd m' ef (by norm_num) (by positivity)).mono (show _ ≤ (357 : ℝ) / 100 by norm_num) (show _ ≤ (1 : ℝ) / 2 ^ 200 by norm_num)
  refine ⟨f, ?_⟩
  have e' : |val (ltG c) - √C * κ| ≤ 357 / 100 / 2 ^ 53 * |√C * κ| + 1 / 2 ^ 200 := e
  rwa [abs_of_pos (mul_pos S0 κ0)] at e'

end Mathri.Special.BetaincReg.F64
