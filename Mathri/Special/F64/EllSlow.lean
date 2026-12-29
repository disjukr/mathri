/-
Six steps of Gauss's transformation in pairs, for any `b₀ ≥ 2^-27` (`GInv.next`, `slowS`, `slowS_ok`): then `b/a` is within
`2·10^-6` of `1`, and the pairs are within `2^-74`.
-/
module

public import Mathri.Special.F64.EllStep
public import Mathri.Special.F64.EllEnd
public import Mathri.Special.F64.EllStart
public import Mathri.Special.F64.EllFin
public import Mathri.Special.Real.EllGaussRatio
public import Mathri.Special.Real.EllGaussRun
import Mathri.Special.F64.DqHead
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {ps ps2 pc : Pair} {g : GVars} {s c b₀ r' K ρ lo : ℝ}

/-- The pairs are near a state of the run from `b₀`, with `b ≥ ρa`, `a ≥ lo`. -/
def GInv (K ρ lo : ℝ) (ps ps2 : Pair) (g : GVars) (s c b₀ r' : ℝ) (i : ℕ) : Prop :=
  ∃ a b U V C W T : ℝ, GPr K ps ps2 g s a b U V C ∧ GRun b₀ r' i s a b U V C W T ∧ ρ * a ≤ b ∧ lo ≤ a ∧ c ≤ C

theorem GInv.next (fma : Bool) {i : ℕ} (h : GInv K ρ lo ps ps2 g s c b₀ r' i) (hK : K ≤ 2 ^ 26) {σ lo' : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1)
    (hσ : σ ^ 2 * (1 + ρ) ^ 2 ≤ 4 * ρ) (hl : lo' ≤ lo * ((1 + ρ) / 2)) :
    GInv (9 * K + 302) σ lo' ps ps2 (gStep fma ps ps2 g) s c b₀ r' (i + 1) := by
  obtain ⟨a, b, U, V, C, W, T, h1, h2, h3, h4, h5⟩ := h
  have z := h1.z.toGSt
  refine ⟨_, _, _, _, _, _, _, h1.next fma hK, h2.next, ratio_next z.a0 z.ab h3 ρ0 hσ ρ1, hl.trans ?_, h5.trans (le_of_sq_le_sq z.C_le z.next.C0)⟩
  have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (1 + ρ) / 2 by positivity)
  linarith only [this, h3]

/-- The last two steps. -/
def slowL (fma : Bool) (s s2 : Pair) (g : GVars) : EndV :=
  let e := gStep fma s s2 g
  { a := e.a, f := endF g.a g.b, U := e.U, C := pSqrt fma e.C2 }

/-- The last step, with half the difference of the means before it. -/
def slowS (fma : Bool) (s s2 : Pair) (g : GVars) : EndV :=
  let g := gStep fma s s2 (gStep fma s s2 (gStep fma s s2 (gStep fma s s2 (gStep fma s s2 g))))
  slowL fma s s2 g

/-- What six steps give. -/
structure SlowOK (w : EndV) (ps pc : Pair) (b₀ r' : ℝ) (a' b' f U' V' C' W T : ℝ) : Prop where
  run : GRun b₀ r' 6 (pv2 ps) a' b' U' V' C' W T
  ha : Prn (2 ^ 26) 28 w.a a'
  hU : Prn (2 ^ 26) 28 w.U U'
  hC : Pr (2 ^ 26) 62 w.C C'
  hCh : |val w.C.1 - C'| ≤ 4 / 2 ^ 53 * C'
  ff : Fin64 w.f
  hf : |val w.f - f| ≤ 13 / 100 / 2 ^ 53 * a'
  f0 : 0 ≤ f
  f1 : f ≤ 25 / 10000 * a'
  f2 : a' ^ 2 - b' ^ 2 = f ^ 2
  a0 : 1 / 16 ≤ a'
  a1 : a' ≤ 1
  U1 : U' ≤ 9 / 8
  C1 : pv2 pc ≤ C'

/-- The high part of the next `C`. -/
theorem C_head (fma : Bool) {a b U V C : ℝ} (h : GPr K ps ps2 g s a b U V C) (hK : K ≤ 2 ^ 26) :
    |val (pSqrt fma (gStep fma ps ps2 g).C2).1 - gC s a b U V C| ≤ 4 / 2 ^ 53 * gC s a b U V C := by
  have z := h.z
  have zn := z.next
  have K0 : 0 ≤ K := le_trans (by norm_num) h.K1
  have hK3 : K ≤ 2 ^ 30 := hK.trans (by norm_num)
  have b9 : b ≤ 1 := z.ab.trans z.a1
  have V9 : V ≤ 9 / 8 := z.VU.trans z.U1
  have hA := gA_pr fma h.hs h.hU h.ha K0 hK3 z.s2 z.U1 (z.a1.trans (by norm_num))
  have hB := gA_pr fma h.hs h.hV h.hb K0 hK3 z.s2 V9 (b9.trans (by norm_num))
  have as : a * s ≤ 9 / 8 := (mul_le_mul z.a1 z.s2 z.s0 (by norm_num)).trans (by norm_num)
  have bs : b * s ≤ 9 / 8 := (mul_le_mul b9 z.s2 z.s0 (by norm_num)).trans (by norm_num)
  have C9 : C ^ 2 ≤ 2 := (pow_le_pow_left₀ z.C0 (z.CU.trans z.U1) 2).trans (by norm_num)
  have Cn : gC s a b U V C ^ 2 ≤ 2 := (pow_le_pow_left₀ zn.C0 (zn.toGSt.CU.trans zn.U1) 2).trans (by norm_num)
  have Cl : 1 / 2 ^ 124 ≤ gC s a b U V C ^ 2 := h.hC.lo.trans z.C_le
  have eC := z.toGSt.gC_sq
  have hC := gC2_pr fma hA hB h.hC K0 hK3 (by linarith only [as, z.U1]) (by linarith only [bs, V9]) C9 (by rw [← eC]; linarith only [Cn]) (by rw [← eC]; exact Cl)
  rw [← eC] at hC
  have := (sqrtN hC.1.fh hC.2 (by positivity) (by norm_num) (le_trans (by norm_num) Cl)).2
  rw [Real.sqrt_sq zn.C0] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) zn.C0)

/-- **The sixth step**, from the state before the fifth. -/
theorem slowL_ok (fma : Bool) {r : ℝ} (h : SCOK ps pc r) {g4 : GVars} {a b U V C W T b₀ : ℝ} (p : GPr 693788 ps ps2 g4 (pv2 ps) a b U V C) (q : GRun b₀ (scA ps pc) 4 (pv2 ps) a b U V C W T)
    (h3 : 852 / 1000 * a ≤ b) (h4 : 82 / 1000 ≤ a) (h5 : pv2 pc ≤ C) :
    SlowOK (slowL fma ps ps2 (gStep fma ps ps2 g4)) ps pc b₀ (scA ps pc) (((a + b) / 2 + √(a * b)) / 2) √((a + b) / 2 * √(a * b)) (((a + b) / 2 - √(a * b)) / 2)
      (((U + V) / 2 + gV (pv2 ps) a b U V C) / 2) (gV (pv2 ps) ((a + b) / 2) √(a * b) ((U + V) / 2) (gV (pv2 ps) a b U V C) (gC (pv2 ps) a b U V C))
      (gC (pv2 ps) ((a + b) / 2) √(a * b) ((U + V) / 2) (gV (pv2 ps) a b U V C) (gC (pv2 ps) a b U V C))
      (W - 2 ^ 4 * ((a - b) / 2) ^ 2 - 2 ^ 5 * (((a + b) / 2 - √(a * b)) / 2) ^ 2)
      (T + 2 ^ 4 * ((a ^ 2 - b ^ 2) * pv2 ps * C / (U * (U + V))) + 2 ^ 5 * ((((a + b) / 2) ^ 2 - √(a * b) ^ 2) * pv2 ps * gC (pv2 ps) a b U V C /
        ((U + V) / 2 * ((U + V) / 2 + gV (pv2 ps) a b U V C)))) := by
  unfold slowL
  dsimp only
  have z := p.z.toGSt
  have p5 := p.next fma (by norm_num)
  have q5 := q.next
  have z5 := p5.z
  have p6 := p5.next fma (by norm_num)
  have q6 := q5.next
  have z6 := p6.z
  have hs := h.size
  have m : GMid (pv2 ps) (pv2 pc) a b U V C := { z with
    a1 := p.z.a1, hb := by linarith only [h3, z.a0], c0 := h.hc.pos.le, cC := h5
    n0 := by linarith only [(abs_le.1 h.norm.2.2.2).1, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 50)], s1 := hs.1, s0' := h.hs.pos }
  have t := m.tiny
  have r5 := ratio_next (σ := 996 / 1000) z.a0 z.ab h3 (by norm_num) (by norm_num) (by norm_num)
  have α0 : 75 / 1000 ≤ (a + b) / 2 := by linarith only [h3, h4]
  obtain ⟨g1, g2⟩ := endF_near t (le_trans (by norm_num) α0) z5.a1 (by norm_num) p5.ha p5.hb
  have ma := meanA_pr p5.ha p5.hb (by norm_num) (by linarith only [z5.a1, z5.ab]) (le_trans (by norm_num) z6.b1 |>.trans z6.ab)
  have mU := meanA_pr p5.hU p5.hV (by norm_num) (by linarith only [z5.U1, z5.VU]) (le_trans (by norm_num) z6.V1 |>.trans z6.VU)
  have cc5 := h5.trans (le_of_sq_le_sq z.C_le z.next.C0)
  have cc6 := cc5.trans (le_of_sq_le_sq z5.C_le z6.C0)
  have b1 : √((a + b) / 2 * √(a * b)) ^ 2 = (a + b) / 2 * √(a * b) := Real.sq_sqrt (mul_nonneg z5.a0.le z5.b0.le)
  have hC := (p6.hC.sqrt fma (n := 62) (by norm_num) (by norm_num) (by norm_num))
  rw [Real.sqrt_sq z6.C0] at hC
  refine ⟨q6, ma.mono' (by norm_num), mU.mono' (by norm_num), hC.mono (by norm_num) le_rfl, ?_, g1,
    g2.trans ?_, t.f0, ?_, ?_, ?_, z6.a1, z6.U1, cc6⟩
  · exact C_head fma p5 (by norm_num)
  · linarith only [r5, α0]
  · linarith only [r5, α0]
  · rw [b1]; ring
  · linarith only [r5, α0]

/-- **Six steps.** -/
theorem slowS_ok (fma : Bool) {k : Binary64} {r : ℝ} (h : SCOK ps pc r) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1 - 1 / 2 ^ 53) :
    ∃ a' b' f U' V' C' W T : ℝ, SlowOK (slowS fma ps (gStart fma k ps pc).1 (gStart fma k ps pc).2) ps pc √(1 - val k ^ 2) (scA ps pc) a' b' f U' V' C' W T := by
  obtain ⟨G, s2, -⟩ := start_ok fma h fk k0 (lt_of_le_of_lt k1 (by norm_num))
  have B0 : 1 / 2 ^ 27 ≤ √(1 - val k ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul k1 k1 k0 (by norm_num)
    rw [← sq] at this; norm_num at this ⊢; linarith only [this]
  generalize gStart fma k ps pc = g at *
  obtain ⟨ps2, g⟩ := g
  dsimp only at G s2 ⊢
  generalize √(1 - val k ^ 2) = b₀ at *
  have h0 : GInv 68 (1 / 2 ^ 27) 1 ps ps2 g (pv2 ps) (pv2 pc) b₀ (scA ps pc) 0 :=
    ⟨_, _, _, _, _, _, _, G, start_run G.z.toGSt, by rw [mul_one]; exact B0, le_rfl, le_rfl⟩
  have h1 := h0.next fma (σ := 17 / 100000) (lo' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := h1.next fma (σ := 26 / 1000) (lo' := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.next fma (σ := 314 / 1000) (lo' := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := h3.next fma (σ := 852 / 1000) (lo' := 82 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold slowS
  dsimp only
  generalize gStep fma ps ps2 (gStep fma ps ps2 (gStep fma ps ps2 (gStep fma ps ps2 g))) = g4 at *
  norm_num at h4
  obtain ⟨a, b, U, V, C, W, T, p, q, h3, h4, h5⟩ := h4
  exact ⟨_, _, _, _, _, _, _, _, slowL_ok fma h p q (by linarith only [h3]) (by linarith only [h4]) h5⟩

end Mathri.Special.F64
