/-
The slow path of `E` up to the angle: six steps of Gauss's transformation with the sums `W` and `T` in pairs
(`slowW`, `slowW_ok`).
-/
module

public import Mathri.Special.F64.EllAcc
import Mathri.Special.F64.EllHalf
import Mathri.Special.F64.Plain
import Mathri.Special.Real.EllGaussE
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `k²`. -/
def pSqD (b : Bool) (k : Binary64) : Pair := (k * k, mulE b k k (k * k))

/-- The start. -/
def eStart (b : Bool) (k : Binary64) (g : GVars) : EV :=
  { g := g, D := pSqD b k, T := (d64 0, d64 0), W := pHalf (pAd2 (d64 0x3ff0000000000000, d64 0) (pOneSub b k)), pw := d64 0x3ff0000000000000 }

/-- Six steps: the end, `W` before the last, `T`. -/
def slowW (b : Bool) (k : Binary64) (s s2 : Pair) (g : GVars) : EndV × Pair × Pair :=
  let e := eStep b s s2 (eStep b s s2 (eStep b s s2 (eStep b s s2 (eStep b s s2 (eStart b k g)))))
  (slowL b s s2 e.g, pF2 e.W.1 e.W.2, tAcc b s e)

theorem pSqD_near (b : Bool) {k : Binary64} (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) : Ps (1 / 2 ^ 100) 1 (pSqD b k) (val k ^ 2) := by
  have kk : 0 ≤ val k * val k := mul_nonneg k0 k0
  have kk1 : val k * val k ≤ 1 := (mul_le_mul k1 k1 k0 (by norm_num)).trans (by norm_num)
  obtain ⟨f1, f2, e1, e2⟩ := mulE_near b fk fk (by rw [abs_of_nonneg k0]; exact k1.trans (by norm_num)) (by rw [abs_of_nonneg k0]; exact k1.trans (by norm_num))
    (by rw [abs_of_nonneg kk]; exact kk1.trans (by norm_num))
  rw [abs_of_nonneg kk] at e1 e2
  have e1 := abs_le.1 e1
  have e2 := abs_le.1 e2
  have t1 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 120 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  refine ⟨f1, f2, by rw [abs_of_nonneg (sq_nonneg _), sq]; exact kk1, ?_, ?_⟩
  · change |val (mulE b k k (k * k))| ≤ _
    rw [abs_le]; constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, kk1, t1, t2]
  · change |val (k * k) + val (mulE b k k (k * k)) - _| ≤ _
    rw [sq, abs_le]; constructor <;> linarith only [e2.1, e2.2, kk1, t1]

variable {ps ps2 pc : Pair} {k : Binary64} {r : ℝ} {g : GVars}

/-- The first state. -/
theorem eStart_ok (b : Bool) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k < 1) {b₀ N V : ℝ} (hb : b₀ ^ 2 = 1 - val k ^ 2) (B0 : 1 / 2 ^ 27 ≤ b₀)
    (G : GPr 68 ps ps2 g (pv2 ps) 1 b₀ N V (pv2 pc)) {r' : ℝ} (hr : GRun b₀ r' 0 (pv2 ps) 1 b₀ N V (pv2 pc) ((1 + b₀ ^ 2) / 2) 0) :
    EInv 68 (1 / 2 ^ 27) 1 0 1 0 5 ps ps2 (eStart b k g) (pv2 ps) (pv2 pc) b₀ r' 0 1 b₀ N V (pv2 pc) ((1 + b₀ ^ 2) / 2) 0 := by
  have fz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (show decodes 0 0 = true by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fo, vo⟩ := dq_one_ok
  have s0 := G.hs.pos
  have o : Prn 0 1 (d64 0x3ff0000000000000, d64 0) (1 : ℝ) := by
    refine ⟨⟨fo, fz.1, by norm_num, by norm_num, ?_, ?_⟩, ?_⟩ <;> simp only [vo, fz.2, abs_zero, add_zero, sub_self] <;> positivity
  have q := oneSub_pr b fk k0 k1
  rw [← hb] at q
  have b1 : b₀ ^ 2 ≤ 1 := by rw [hb]; linarith only [sq_nonneg (val k)]
  have w := ((o.toPr.mono (k' := 2) (by norm_num) le_rfl).ad2 q.toPr (by norm_num) (by norm_num) (by linarith only [b1])).half (by norm_num) (by norm_num)
  refine ⟨G, hr, by rw [mul_one]; exact B0, le_rfl, le_rfl, ?_, fo, by rw [pow_zero]; exact vo, ⟨fz.1, fz.1⟩, ?_, ?_, le_rfl, by rw [zero_mul], by linarith only [b1], fun _ => ?_⟩
  · rw [hb, one_pow, sub_sub_cancel]; exact pSqD_near b fk k0 k1.le
  · change |val (d64 0)| ≤ _
    rw [fz.2, abs_zero]; positivity
  · change |val (d64 0) + val (d64 0) - 0| ≤ _
    rw [fz.2, add_zero, sub_self, abs_zero, zero_div, zero_mul]
  · have W1 : (1 + b₀ ^ 2) / 2 ≤ 1 := by linarith only [b1]
    have W0 : 0 ≤ (1 + b₀ ^ 2) / 2 := by positivity
    exact ⟨w.fh, w.fl, by rw [abs_of_nonneg W0]; exact W1, w.nm.trans (by linarith only [W1]), w.err.trans (by linarith only [W1])⟩

/-- What six steps give. -/
structure SlowEOK (o : EndV × Pair × Pair) (ps pc : Pair) (b₀ r' a' b' f U' V' C' W T : ℝ) : Prop extends SlowOK o.1 ps pc b₀ r' a' b' f U' V' C' W T where
  hW : Ps (1 / 2 ^ 72) (102 / 100 * a') o.2.1 (W + 32 * f ^ 2)
  fT : Fin64 o.2.2.1 ∧ Fin64 o.2.2.2
  lT : |val o.2.2.2| ≤ 5 / 2 ^ 48 * (24 * pv2 ps)
  hT : |val o.2.2.1 + val o.2.2.2 - T| ≤ 1 / 2 ^ 65 * pv2 ps
  T0 : 0 ≤ T
  T1 : T ≤ 19 * pv2 ps

/-- The last two steps. -/
theorem slowW_last (b : Bool) (h : SCOK ps pc r) {e : EV} {a b' U V C W T b₀ : ℝ} (hb : b₀ ^ 2 = 1 - val k ^ 2) (k2 : val k ^ 2 ≤ 1)
    (h4 : EInv 693788 (213 / 250) (41 / 500) (1423 / 100) 308372 38000000 2700000 ps ps2 e (pv2 ps) (pv2 pc) b₀ (scA ps pc) 4 a b' U V C W T) :
    ∃ a' b'' f U' V' C' W' T' : ℝ, SlowEOK (slowL b ps ps2 (eStep b ps ps2 e).g, pF2 (eStep b ps ps2 e).W.1 (eStep b ps ps2 e).W.2, tAcc b ps (eStep b ps ps2 e)) ps pc b₀ (scA ps pc) a' b'' f U' V' C' W' T' := by
  have c0 := h.hc.pos.le
  have n0 : 1 - 1 / 2 ^ 50 ≤ pv2 ps ^ 2 + pv2 pc ^ 2 := by linarith only [(abs_le.1 h.norm.2.2.2).1, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 50)]
  have s0 := h.hs.pos
  have h5 := h4.next b (σ := 996 / 1000) (lo' := 75 / 1000) (β' := 18630 / 1000) (eT' := 1050000000) (eW' := 48000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 n0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have L := slowL_ok b h h4.g h4.run (by linarith only [h4.hb]) (by linarith only [h4.hl]) h4.hc
  obtain ⟨t1, t2, t3, t4, t5⟩ := tAcc_near b h5.g (by norm_num) h5.hD (by norm_num) (by norm_num) h5.hb (by norm_num) (by norm_num) h5.hl (by norm_num) h5.hc c0 n0 (by norm_num) h5.fp h5.vp h5.fT h5.lT h5.hT
    (by norm_num) h5.T0 h5.T1 (β' := 19) (eT' := 22000000000) (by norm_num) (by norm_num) (by norm_num)
  have f1 := L.f1
  have f0 := L.f0
  have f2 := L.f2
  have a0 := L.a0
  have run := L.run
  refine ⟨_, _, _, _, _, _, _, _, { L with hW := ?_, fT := t1, lT := t2, hT := t3.trans (mul_le_mul_of_nonneg_right (by norm_num) s0.le), T0 := t4, T1 := t5 }⟩
  have hW5 := h5.hW
  generalize hWp : W - 2 ^ 4 * ((a - b') / 2) ^ 2 = Wp at *
  generalize ((a + b') / 2 + √(a * b')) / 2 = a' at *
  generalize √((a + b') / 2 * √(a * b')) = b'' at *
  generalize ((a + b') / 2 - √(a * b')) / 2 = f at *
  have ap : 0 < a' := by linarith only [a0]
  have v0 : 0 ≤ f / a' := by positivity
  have v1 : f / a' ≤ 25 / 10000 := by rw [div_le_iff₀ ap]; exact f1
  have μ1 : (f / a') ^ 2 ≤ (25 / 10000) ^ 2 := pow_le_pow_left₀ v0 v1 2
  have fμ : f ^ 2 = (f / a') ^ 2 * a' ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have a1 := L.a1
  have := run.E_omega (A := 2 ^ 6 * a') (Wp := Wp) (μ := (f / a') ^ 2) hb (sq_nonneg _) k2 (sq_nonneg _) (μ1.trans (by norm_num)) (by rw [f2, fμ]) rfl
    (by rw [show 2 ^ 6 * a' * a' * (f / a') ^ 2 / 2 = 32 * ((f / a') ^ 2 * a' ^ 2) by ring, ← fμ]; ring) (by linarith only [a0]) (by linarith only [a1])
    (by have := mul_le_mul_of_nonneg_left μ1 ap.le; linarith only [this, a1])
  obtain ⟨w0, w1, -⟩ := this
  rw [div_le_iff₀ ap] at w1
  rw [le_div_iff₀ ap] at w0
  have q := hW5 (by linarith only [w0, ap])
  have := ps_f2 (B := 102 / 100 * a') q.fh q.fl (by rw [abs_of_nonneg (by linarith only [w0, ap])]; exact w1) (by linarith only [a1]) (by linarith only [a0]) (q.ln.trans (by linarith only [a0]))
    (by linarith only [a0, (by norm_num : (48000000 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 70)]) q.err
  rw [show Wp - 2 ^ 5 * f ^ 2 + 32 * f ^ 2 = Wp by ring]
  exact ⟨this.fh, this.fl, this.hB, this.ln, this.err.trans (by linarith only [a1, (by norm_num : (48000000 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 74)])⟩

/-- **Six steps with the sums.** -/
theorem slowW_ok (b : Bool) (h : SCOK ps pc r) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1 - 1 / 2 ^ 53) :
    ∃ a' b' f U' V' C' W T : ℝ, SlowEOK (slowW b k ps (gStart b k ps pc).1 (gStart b k ps pc).2) ps pc √(1 - val k ^ 2) (scA ps pc) a' b' f U' V' C' W T := by
  obtain ⟨G, -, -⟩ := start_ok b h fk k0 (lt_of_le_of_lt k1 (by norm_num))
  have k2 : val k ^ 2 ≤ (1 - 1 / 2 ^ 53) ^ 2 := pow_le_pow_left₀ k0 k1 2
  norm_num at k2
  have B0 : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [k2])
  have hb : √(1 - val k ^ 2) ^ 2 = 1 - val k ^ 2 := Real.sq_sqrt (by linarith only [k2])
  generalize gStart b k ps pc = g at *
  obtain ⟨ps2, g⟩ := g
  dsimp only at G ⊢
  generalize √(1 - val k ^ 2) = b₀ at *
  have c0 := h.hc.pos.le
  have n0 : 1 - 1 / 2 ^ 50 ≤ pv2 ps ^ 2 + pv2 pc ^ 2 := by linarith only [(abs_le.1 h.norm.2.2.2).1, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 50)]
  have s0 := h.hs.pos
  have h0 := eStart_ok b fk k0 (lt_of_le_of_lt k1 (by norm_num)) hb B0 G (start_run G.z.toGSt)
  have h1 := h0.next b (σ := 17 / 100000) (lo' := 1 / 2) (β' := 1002 / 1000) (eT' := 7200) (eW' := 5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 n0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h1.next b (σ := 26 / 1000) (lo' := 1 / 4) (β' := 3005 / 1000) (eT' := 43000) (eW' := 17000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 n0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.next b (σ := 314 / 1000) (lo' := 1 / 8) (β' := 7010 / 1000) (eT' := 1100000) (eW' := 160000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 n0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.next b (σ := 852 / 1000) (lo' := 82 / 1000) (β' := 14230 / 1000) (eT' := 38000000) (eW' := 2700000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 n0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold slowW
  dsimp only
  generalize eStep b ps ps2 (eStep b ps ps2 (eStep b ps ps2 (eStep b ps ps2 (eStart b k g)))) = e4 at *
  clear h0 h1 h2 h3
  norm_num only at h4
  exact slowW_last b h hb (by linarith only [k2]) h4

end Mathri.Special.F64
