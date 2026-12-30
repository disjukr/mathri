/-
The reduction of the phase in the oscillating region: `h + l = K·π/128 + f` with `f` the pair `osF` and `K` modulo 256 in the low bits of `osK` and the index of
Payne and Hanek's reduction of `h` (`osF_ok`).
-/
module

public import Mathri.Special.BesselN.F64.Run
public import Mathri.Sin.F64.NoFma.PHR
import Mathri.Special.BesselN.F64.ExpRed
import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.NoFma FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- The word with the index in its low bits, and the index. -/
def osK (l rh : Binary64) : Binary64 := (rh + l) * word 0x40445f306dc9c883 + word 0x4338000000000000
def osJ (l rh : Binary64) : Binary64 := osK l rh - word 0x4338000000000000

/-- The rest. -/
def osF (b : Bool) (l rh rl : Binary64) : Binary64 × Binary64 :=
  let j := osJ l rh
  let m := prdD b j (word 0x3f9921fb54442d18)
  let d := t2s l (-m.1)
  let e := t2s rh d.1
  fastD e.1 (e.2 + (d.2 + (rl - m.2) - j * word 0x3c31a62633145c07))

private theorem cW : (Fin64 (word 0x40445f306dc9c883) ∧ val (word 0x40445f306dc9c883) = 5734161139222659 / 2 ^ 47) ∧
    (Fin64 (word 0x3f9921fb54442d18) ∧ val (word 0x3f9921fb54442d18) = 884279719003555 / 2 ^ 55) ∧
    Fin64 (word 0x3c31a62633145c07) ∧ val (word 0x3c31a62633145c07) = 4967757600021511 / 2 ^ 112 := by
  have k1 := of_decodes (w := 0x40445f306dc9c883) (q := 5734161139222659 / 2 ^ 47) (by decide +kernel)
  have k2 := of_decodes (w := 0x3f9921fb54442d18) (q := 884279719003555 / 2 ^ 55) (by decide +kernel)
  have k3 := of_decodes (w := 0x3c31a62633145c07) (q := 4967757600021511 / 2 ^ 112) (by decide +kernel)
  exact ⟨⟨k1.1, by have := k1.2; push_cast at this; exact this⟩, ⟨k2.1, by have := k2.2; push_cast at this; exact this⟩, k3.1, by have := k3.2; push_cast at this; exact this⟩

private theorem T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
private theorem big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num

private theorem tri {v z e Z : ℝ} (h : |v - z| ≤ e) (hz : |z| ≤ Z) : |v| ≤ Z + e := by
  have := abs_add_le (v - z) z
  rw [sub_add_cancel] at this
  linarith only [this, h, hz]

/-- Fast2Sum with a second word that may be the greater one, if it is small. -/
private theorem fast_small {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 1) (hy : |val y| ≤ 1 / 2 ^ 46) :
    Fin64 (fastD x y).1 ∧ Fin64 (fastD x y).2 ∧ |val (fastD x y).1 - (val x + val y)| ≤ 1 / 2 ^ 53 * |val x + val y| + 1 / 2 ^ 1000 ∧
      |val (fastD x y).2| ≤ 1 / 2 ^ 53 * |val x + val y| + 1 / 2 ^ 97 ∧ |val (fastD x y).1 + val (fastD x y).2 - (val x + val y)| ≤ 1 / 2 ^ 97 := by
  have t0 := T; have b0 := big
  have s0 : |val x + val y| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hx, hy])
  obtain ⟨f1, -, e1⟩ := op_add fx fy (s0.trans (by linarith only [b0]))
  have h1 := abs_add_le (val (x + y) - (val x + val y)) (val y)
  rw [show val (x + y) - (val x + val y) + val y = val (x + y) - val x by ring] at h1
  have h1' : |val (x + y) - val x| ≤ 3 / 2 ^ 46 + 1 / 2 ^ 52 := by linarith only [h1, e1, s0, hy, t0]
  obtain ⟨f2, -, e2⟩ := op_sub f1 fx (h1'.trans (by linarith only [b0]))
  have q : val y - val (x + y - x) = -(val (x + y) - (val x + val y)) + -(val (x + y - x) - (val (x + y) - val x)) := by ring
  have h2 := abs_add_le (-(val (x + y) - (val x + val y))) (-(val (x + y - x) - (val (x + y) - val x)))
  rw [← q, abs_neg, abs_neg] at h2
  have h2' : |val y - val (x + y - x)| ≤ 1 / 2 ^ 50 := by linarith only [h2, e1, e2, h1', s0, t0]
  obtain ⟨f3, -, e3⟩ := op_sub fy f2 (h2'.trans (by linarith only [b0]))
  refine ⟨f1, f3, e1, ?_, ?_⟩
  · have := tri e3 le_rfl
    show |val (y - (x + y - x))| ≤ _
    linarith only [this, h2, h2', e1, e2, h1', t0]
  · show |val (x + y) + val (y - (x + y - x)) - _| ≤ _
    rw [show val (x + y) + val (y - (x + y - x)) - (val x + val y) = val (y - (x + y - x)) - (val y - val (x + y - x)) - (val (x + y - x) - (val (x + y) - val x)) by ring]
    have := abs_sub (val (y - (x + y - x)) - (val y - val (x + y - x))) (val (x + y - x) - (val (x + y) - val x))
    linarith only [this, e3, e2, h1', h2', t0]

/-- The reduction of `rh + l`, `|rh| ≤ 1/80` and `|l| ≤ 40`. -/
theorem osR_ok (b : Bool) {l rh rl : Binary64} (fl : Fin64 l) (fh : Fin64 rh) (fr : Fin64 rl) (hl : |val l| ≤ 40) (hh : |val rh| ≤ 1 / 80) (hr : |val rl| ≤ 1 / 2 ^ 56) :
    ∃ k : ℤ, |k| ≤ 1632 ∧ (ExecFloat.Binary.toNatBits (osK l rh) : ℤ) % 2 ^ 52 = 2 ^ 51 + k ∧ Fin64 (osF b l rh rl).1 ∧ Fin64 (osF b l rh rl).2 ∧
      |val (osF b l rh rl).1| ≤ 1 / 80 ∧ |val (osF b l rh rl).2| ≤ 1 / 2 ^ 59 ∧
      |val (osF b l rh rl).1 + val (osF b l rh rl).2 - (val rh + val rl + val l - k * (Real.pi / 128))| ≤ 1 / 2 ^ 90 := by
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, f2, v2⟩ := cW
  have t0 := T; have b0 := big
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  -- the index
  have s0 : |val rh + val l| ≤ 401 / 10 := (abs_add_le _ _).trans (by linarith only [hl, hh])
  obtain ⟨g0, -, e0⟩ := op_add fh fl (s0.trans (by linarith only [b0]))
  have s1 := tri e0 s0
  have s1' : |val (rh + l)| ≤ 402 / 10 := by linarith only [s1, s0, t0]
  have m0 : |val (rh + l) * val (word 0x40445f306dc9c883)| ≤ 1639 := by
    rw [v0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 47)]
    exact (mul_le_mul_of_nonneg_right s1' (by norm_num)).trans (by norm_num)
  obtain ⟨g1, -, e1⟩ := op_mul g0 f0 (m0.trans (by linarith only [b0]))
  have s2 : |val ((rh + l) * word 0x40445f306dc9c883)| ≤ 1640 := by have := tri e1 m0; linarith only [this, m0, t0]
  obtain ⟨k, k1, fj, vj, kb⟩ := shift_ok g1 (s2.trans (by norm_num))
  change Fin64 (osJ l rh) at fj
  change val (osJ l rh) = k at vj
  change (ExecFloat.Binary.toNatBits (osK l rh) : ℤ) % 2 ^ 52 = 2 ^ 51 + k at kb
  -- `rh + l - kπ/128`
  have kq : |(k : ℝ) - (val rh + val l) * (5734161139222659 / 2 ^ 47)| ≤ 1 / 2 + 1 / 2 ^ 40 := by
    have a := abs_add_le ((k : ℝ) - val ((rh + l) * word 0x40445f306dc9c883)) (val ((rh + l) * word 0x40445f306dc9c883) - val (rh + l) * val (word 0x40445f306dc9c883) +
      (val (rh + l) - (val rh + val l)) * (5734161139222659 / 2 ^ 47))
    have c := abs_add_le (val ((rh + l) * word 0x40445f306dc9c883) - val (rh + l) * val (word 0x40445f306dc9c883)) ((val (rh + l) - (val rh + val l)) * (5734161139222659 / 2 ^ 47))
    have d : |(val (rh + l) - (val rh + val l)) * (5734161139222659 / 2 ^ 47)| ≤ 1 / 2 ^ 41 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 47)]
      exact (mul_le_mul_of_nonneg_right (by linarith only [e0, s0, t0] : _ ≤ (1 : ℝ) / 2 ^ 47) (by norm_num)).trans (by norm_num)
    rw [v0] at a c e1 m0
    rw [show ∀ K u v w z : ℝ, K - u + (u - v * w + (v - z) * w) = K - z * w from fun K u v w z => by ring] at a
    linarith only [a, c, d, e1, m0, k1, t0]
  have R : |val rh + val l - k * (Real.pi / 128)| ≤ 12272 / 1000000 := by
    have hq : val rh + val l - k * (Real.pi / 128) = -((k - (val rh + val l) * (5734161139222659 / 2 ^ 47)) * (Real.pi / 128)) +
      (val rh + val l) * (1 - 5734161139222659 / 2 ^ 47 * (Real.pi / 128)) := by ring
    have a := abs_add_le (-((k - (val rh + val l) * (5734161139222659 / 2 ^ 47)) * (Real.pi / 128))) ((val rh + val l) * (1 - 5734161139222659 / 2 ^ 47 * (Real.pi / 128)))
    rw [← hq, abs_neg] at a
    have c := mul_le' kq (by rw [abs_of_pos (by positivity)]; linarith only [p1] : |Real.pi / 128| ≤ 245437 / 10000000)
    have d := mul_le' s0 (by rw [abs_le]; constructor <;> linarith only [p0, p1] : |1 - 5734161139222659 / 2 ^ 47 * (Real.pi / 128)| ≤ 1 / 2 ^ 40)
    linarith only [a, c, d]
  have kr : |(k : ℝ)| ≤ 1641 := by have := tri k1 s2; linarith only [this]
  have kz : |k| ≤ 1632 := by
    have c := abs_add_le ((k : ℝ) * (Real.pi / 128) - (val rh + val l)) (val rh + val l)
    rw [sub_add_cancel, abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128)] at c
    have hh1 := (abs_add_le (val rh) (val l)).trans (add_le_add hh hl)
    have : |(k : ℝ)| < 1633 := by
      by_contra n
      have := mul_le_mul (not_lt.1 n) (by linarith only [p0] : (245436 : ℝ) / 10000000 ≤ Real.pi / 128) (by norm_num) (abs_nonneg _)
      linarith only [this, c, R, hh1]
    have : |k| < 1633 := by exact_mod_cast this
    omega
  -- the product
  have M := prd_err b fj f1 (vj ▸ kr) (by rw [v1, abs_of_pos (by norm_num)] : |val (word 0x3f9921fb54442d18)| ≤ 884279719003555 / 2 ^ 55) (by norm_num) (by norm_num)
  rw [vj, v1] at M
  set m := prdD b (osJ l rh) (word 0x3f9921fb54442d18) with hm
  have ml : |val m.2| ≤ 1 / 2 ^ 47 := M.l.trans (by norm_num)
  have mh : |val m.1| ≤ 41 := M.h.trans (by norm_num)
  have me := M.e.trans (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200)
  have c12 : |(k : ℝ) * (884279719003555 / 2 ^ 55 + 4967757600021511 / 2 ^ 112) - k * (Real.pi / 128)| ≤ 1 / 2 ^ 91 := by
    rw [← mul_sub]
    exact (mul_le' kr (by rw [abs_le]; constructor <;> linarith only [p0, p1] : _ ≤ (1 : ℝ) / 2 ^ 102)).trans (by norm_num)
  have k2 : |(k : ℝ) * (4967757600021511 / 2 ^ 112)| ≤ 1 / 2 ^ 49 := by
    exact (mul_le' kr (by rw [abs_of_pos (by norm_num)])).trans (by norm_num)
  -- `l - m`
  have nv := val_neg M.fh
  have S : |val rh + (val l + val (-m.1))| ≤ 12273 / 1000000 := by
    rw [nv]
    have a := abs_add_le (val rh + val l - k * (Real.pi / 128)) (-(k * (884279719003555 / 2 ^ 55 + 4967757600021511 / 2 ^ 112) - k * (Real.pi / 128)) + (k * (4967757600021511 / 2 ^ 112) +
      (val m.2 - (val m.1 + val m.2 - k * (884279719003555 / 2 ^ 55)))))
    have c := abs_add_le (-(k * (884279719003555 / 2 ^ 55 + 4967757600021511 / 2 ^ 112) - k * (Real.pi / 128))) (k * (4967757600021511 / 2 ^ 112) +
      (val m.2 - (val m.1 + val m.2 - k * (884279719003555 / 2 ^ 55))))
    have d := abs_add_le ((k : ℝ) * (4967757600021511 / 2 ^ 112)) (val m.2 - (val m.1 + val m.2 - k * (884279719003555 / 2 ^ 55)))
    have e := abs_sub (val m.2) (val m.1 + val m.2 - k * (884279719003555 / 2 ^ 55))
    rw [abs_neg] at c
    rw [show ∀ r l q K a b m n : ℝ, r + l - q + (-(K * (a + b) - q) + (K * b + (n - (m + n - K * a)))) = r + (l + -m) from fun r l q K a b m n => by ring] at a
    linarith only [a, c, d, e, R, c12, k2, ml, me]
  have S1 : |val l + val (-m.1)| ≤ 25 / 1000 := by
    have := abs_sub (val rh + (val l + val (-m.1))) (val rh)
    rw [add_sub_cancel_left] at this; linarith only [this, S, hh]
  obtain ⟨d1, d2, d3, d4, d5⟩ := two_err fl (neg_fin M.fh) (hl.trans (by norm_num)) (by rw [nv, abs_neg]; exact mh.trans (by norm_num)) S1
  set d := t2s l (-m.1) with hd
  have d5 : val d.1 + val d.2 = val l - val m.1 := by have := abs_nonpos_iff.1 d5; rw [nv] at this; linarith only [this]
  have d4 : |val d.2| ≤ 1 / 2 ^ 58 := by linarith only [d4, t0]
  have S2 : |val rh + val d.1| ≤ 12274 / 1000000 := by
    have := abs_sub (val rh + (val l + val (-m.1))) (val d.2)
    rw [show val rh + (val l + val (-m.1)) - val d.2 = val rh + val d.1 by rw [nv]; linarith only [d5]] at this
    linarith only [this, S, d4]
  obtain ⟨u1, u2, u3, u4, u5⟩ := two_err fh d1 (hh.trans (by norm_num)) (d3.trans (by norm_num)) S2
  set e := t2s rh d.1 with he
  have u5 : val e.1 + val e.2 = val rh + val d.1 := by have := abs_nonpos_iff.1 u5; linarith only [this]
  have u4 : |val e.2| ≤ 1 / 2 ^ 59 := by linarith only [u4, t0]
  have u3 : |val e.1| ≤ 1 := u3.trans (by norm_num)
  -- the low words
  have a1 : |val rl - val m.2| ≤ 1 / 2 ^ 46 := (abs_sub _ _).trans (by linarith only [hr, ml])
  obtain ⟨w1, -, r1⟩ := op_sub fr M.fl (a1.trans (by linarith only [b0]))
  have a2 : |val d.2 + val (rl - m.2)| ≤ 1 / 2 ^ 45 := (abs_add_le _ _).trans (by linarith only [d4, tri r1 a1, a1, t0])
  obtain ⟨w2, -, r2⟩ := op_add d2 w1 (a2.trans (by linarith only [b0]))
  have k3 : |val (osJ l rh) * val (word 0x3c31a62633145c07)| ≤ 1 / 2 ^ 49 := by rw [vj, v2]; exact k2
  obtain ⟨w3, -, r3⟩ := op_mul fj f2 (k3.trans (by linarith only [b0]))
  rw [vj, v2] at r3
  -- sharper sizes for the last sum
  have a1' : |val rl - val m.2| ≤ 1 / 2 ^ 47 + 1 / 2 ^ 56 := (abs_sub _ _).trans (by linarith only [hr, ml])
  have a2' : |val (d.2 + (rl - m.2))| ≤ 1 / 2 ^ 47 + 1 / 2 ^ 54 := by
    have x1 := tri r1 a1'
    have x2 := abs_add_le (val d.2) (val (rl - m.2))
    have x3 := tri r2 le_rfl
    linarith only [x1, x2, x3, d4, t0, a1, a2]
  have a3 : |val (d.2 + (rl - m.2)) - val (osJ l rh * word 0x3c31a62633145c07)| ≤ 1 / 2 ^ 47 + 1 / 2 ^ 48 := (abs_sub _ _).trans (by linarith only [a2', tri r3 k2, k2, t0])
  obtain ⟨w4, -, r4⟩ := op_sub w2 w3 (a3.trans (by linarith only [b0]))
  have a4 : |val e.2 + val (d.2 + (rl - m.2) - osJ l rh * word 0x3c31a62633145c07)| ≤ 1 / 2 ^ 47 + 1 / 2 ^ 48 + 1 / 2 ^ 57 := (abs_add_le _ _).trans (by linarith only [u4, tri r4 a3, a3, t0])
  obtain ⟨w5, -, r5⟩ := op_add u2 w4 (a4.trans (by linarith only [b0]))
  have a5 : |val (e.2 + (d.2 + (rl - m.2) - osJ l rh * word 0x3c31a62633145c07))| ≤ 1 / 2 ^ 46 := by linarith only [tri r5 a4, a4, t0]
  obtain ⟨o1, o2, o3, o4, o5⟩ := fast_small u1 w5 u3 a5
  have O : osF b l rh rl = fastD e.1 (e.2 + (d.2 + (rl - m.2) - osJ l rh * word 0x3c31a62633145c07)) := rfl
  rw [O]
  set c := e.2 + (d.2 + (rl - m.2) - osJ l rh * word 0x3c31a62633145c07)
  -- the total
  have tot : |val e.1 + val c - (val rh + val rl + val l - k * (Real.pi / 128))| ≤ 1 / 2 ^ 91 + 1 / 2 ^ 94 := by
    have x := abs_le.1 r1; have y := abs_le.1 r2; have z := abs_le.1 r3; have w := abs_le.1 r4; have v := abs_le.1 r5
    have q := abs_le.1 me; have p := abs_le.1 c12
    have hh : (0 : ℝ) < 1 := one_pos
    rw [abs_le]
    constructor <;> linarith only [x.1, x.2, y.1, y.2, z.1, z.2, w.1, w.2, v.1, v.2, q.1, q.2, p.1, p.2, d5, u5, a1, a2, a3, a4, k2, t0]
  have sz : |val e.1 + val c| ≤ 12275 / 1000000 := by
    have := abs_add_le (val rh + val d.1) (val c - val e.2)
    have x := abs_sub (val c) (val e.2)
    rw [show val rh + val d.1 + (val c - val e.2) = val e.1 + val c by linarith only [u5]] at this
    linarith only [this, x, S2, a5, u4]
  refine ⟨k, kz, kb, o1, o2, ?_, ?_, ?_⟩
  · linarith only [tri o3 sz, sz, t0]
  · linarith only [o4, sz]
  · linarith only [abs_sub_le (val (fastD e.1 c).1 + val (fastD e.1 c).2) (val e.1 + val c) (val rh + val rl + val l - k * (Real.pi / 128)), tot, o5]

/-- **The reduction of the phase** `h + l`. -/
theorem osF_ok (b : Bool) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l) (h0 : 1 / 2 ^ 26 ≤ val h) (hl : |val l| ≤ 40) :
    ∃ K : ℤ, ((nfPHR h).1.toNat + ExecFloat.Binary.toNatBits (osK l (nfPHR h).2.1) : ℤ) % 256 = K % 256 ∧
      Fin64 (osF b l (nfPHR h).2.1 (nfPHR h).2.2).1 ∧ Fin64 (osF b l (nfPHR h).2.1 (nfPHR h).2.2).2 ∧
      |val (osF b l (nfPHR h).2.1 (nfPHR h).2.2).1| ≤ 1 / 80 ∧ |val (osF b l (nfPHR h).2.1 (nfPHR h).2.2).2| ≤ 1 / 2 ^ 59 ∧
      |val (osF b l (nfPHR h).2.1 (nfPHR h).2.2).1 + val (osF b l (nfPHR h).2.1 (nfPHR h).2.2).2 - (val h + val l - K * (Real.pi / 128))| ≤ 1 / 2 ^ 70 := by
  have h1 : |val h| = val h := abs_of_nonneg (le_trans (by norm_num) h0)
  obtain ⟨K, i, g1, g2, r, s1, s2, -, e⟩ := nfPH_spec fh (h1.symm ▸ h0)
  rw [h1] at r e
  obtain ⟨k, -, j, f1, f2, z1, z2, E⟩ := osR_ok b fl g1 g2 hl s1 (s2.trans (by linarith only [s1]))
  refine ⟨K + k, by omega, f1, f2, z1, z2, ?_⟩
  have p := Real.pi_lt_four
  have a := abs_add_le (val (osF b l (nfPHR h).2.1 (nfPHR h).2.2).1 + val (osF b l (nfPHR h).2.1 (nfPHR h).2.2).2 - (val (nfPHR h).2.1 + val (nfPHR h).2.2 + val l - k * (Real.pi / 128)))
    (val (nfPHR h).2.1 + val (nfPHR h).2.2 - (val h - K * Real.pi / 128))
  rw [show ∀ x y z u v w : ℝ, x - (y + z - u) + (y - (v - w)) = x - (v + z - (w + u)) from fun x y z u v w => by ring,
    show K * Real.pi / 128 + k * (Real.pi / 128) = ((K + k : ℤ) : ℝ) * (Real.pi / 128) by push_cast; ring] at a
  linarith only [a, E, e, r, p]

end Mathri.Special.BesselN.F64
