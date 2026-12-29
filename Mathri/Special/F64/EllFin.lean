/-
The last two steps of Gauss's transformation (`endS`), from `b ≥ 5/11·a` on: the first in pairs, the second by the small
corrections of `Mathri.Special.F64.EllEnd` (`endS_ok`).
-/
module

public import Mathri.Special.F64.EllLast
public import Mathri.Special.F64.EllStep
public import Mathri.Special.F64.DqS
import Mathri.Special.F64.DqHead
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The end: `a`, `U`, `C` after the last step and `f = (a' - b')/2` of the step before. -/
structure EndV where
  a : Pair
  f : Binary64
  U : Pair
  C : Pair

/-- `(a - b)/2`. -/
def gHalfD (a b : Pair) : Pair := pHalf (pAd2 a (pNeg b))

/-- **Two steps**, `ab` the product of `a` and `b`. -/
def endS (fma : Bool) (s s2 ab : Pair) (g : GVars) : EndV :=
  let A := gA fma s g.U g.a
  let B := gA fma s g.V g.b
  let C2 := gC2 fma g.C2 A B
  let α := gMeanA g.a g.b
  let β := pSqrt fma ab
  let U := gMeanA g.U g.V
  let e := endE (gHalfD g.a g.b) s2 U (endV fma ab s2 C2)
  let f := endF α β
  { a := gMeanA α β
    f := f
    U := endU U e
    C := lastC fma C2 (endQ (endW fma f s e) (gMeanA A B)) }

variable {K : ℝ} {ps ps2 pab : Pair} {g : GVars} {s c a b U V C : ℝ}

/-- What the end promises of the values after two steps. -/
structure EndOK (w : EndV) (s a' f U' C' : ℝ) : Prop where
  ha : ∃ K, 0 ≤ K ∧ K + 32 ≤ 2 ^ 30 ∧ Prn K 28 w.a a'
  ff : Fin64 w.f
  hf : |val w.f - f| ≤ 13 / 100 / 2 ^ 53 * a'
  f0 : 0 ≤ f
  f1 : f ≤ 381 / 10000 * a'
  hU : ∃ X, Prn 0 30 w.U X ∧ |X - U'| ≤ 613 / 1000 / 2 ^ 53 * a' * s ^ 2 + 1 / 2 ^ 69
  hC : ∃ X, Pr 32 63 w.C X ∧ |X - C'| ≤ (95 / 1000 / 2 ^ 53 * s ^ 2 + 1 / 2 ^ 68) * C'
  hCh : |val w.C.1 - C'| ≤ 2 / 2 ^ 53 * C'

theorem gHalfD_near {pa pb : Pair} (ha : Pr K 28 pa a) (hb : Pr K 28 pb b) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 34) (ab : b ≤ a) (a1 : a ≤ 1) (h : 5 / 11 * a ≤ b) :
    Ps ((K + 41) / 2 ^ 100 * a) (3 / 11 * a) (gHalfD pa pb) ((a - b) / 2) := by
  have a0 := ha.pos
  have k1 : (2 * K + 80) / 2 ^ 100 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]
  have l : (1 : ℝ) / 2 ^ 180 ≤ 1 / 4 * (1 / 2 ^ 28) := by norm_num
  have d := (Ps.subD (B := a) (D := 6 / 11 * a) (by rw [abs_of_nonneg (by linarith only [ab])]; linarith only [h]) (by linarith only [a0]) (by linarith only [a0])
    ha hb K0 (hK.trans (by norm_num)) le_rfl ab (by linarith only [a1]) (by linarith only [ha.lo, l, a0])).half (by linarith only [ha.lo, l, a0, (by norm_num : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 180)])
      (by linarith only [a1]) (by have := mul_le_mul_of_nonneg_right k1 a0.le; linarith only [this, a1])
  refine ⟨d.fh, d.fl, d.hB.trans (by linarith only []), d.ln.trans (by linarith only []), d.err.trans ?_⟩
  linarith only [ha.lo, (by norm_num : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 28))]

theorem endS_ok (fma : Bool) (h : GPr K ps ps2 g s a b U V C) (hK : K ≤ 2 ^ 26) (m : GMid s c a b U V C) (hsn : Prn K 62 ps s) (hs2 : Prn K 124 ps2 (s ^ 2))
    (hab : Pr (2 * K + 32) 60 pab (a * b)) (hah : |val pab.1 - a * b| ≤ 2 / 2 ^ 53 * (a * b)) (s1 : s ≤ 1 + 1 / 2 ^ 50) :
    EndOK (endS fma ps ps2 pab g) s (((a + b) / 2 + √(a * b)) / 2) (((a + b) / 2 - √(a * b)) / 2) (((U + V) / 2 + gV s a b U V C) / 2)
      (gC s ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C)) := by
  have z := h.z
  have zn := z.next
  have t := m.tiny
  have K0 : 0 ≤ K := le_trans (by norm_num) h.K1
  have b26 : (2 : ℝ) ^ 26 * 10 + 400 ≤ 2 ^ 30 := by norm_num
  have hK3 : K ≤ 2 ^ 30 := by linarith only [hK, b26, K0]
  have b9 : b ≤ 1 := z.ab.trans z.a1
  have V9 : V ≤ 9 / 8 := z.VU.trans z.U1
  have ab : a * b ≤ 1 := (mul_le_mul z.a1 b9 z.b0.le (by norm_num)).trans (by norm_num)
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
  obtain ⟨hC, hCh⟩ := hC
  have hα := meanA_pr h.ha h.hb hK3 (by linarith only [z.a1, b9]) (by linarith only [h.ha.lo, h.hb.lo])
  have hU := meanA_pr h.hU h.hV hK3 (by linarith only [z.U1, V9]) (by linarith only [h.hU.lo, h.hV.lo])
  have hβ : Pr (K + 48) 28 (pSqrt fma pab) √(a * b) :=
    (Pr.sqrt fma (n := 30) hab (by linarith only [K0]) (by linarith only [hK, b26, K0, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 40)]) (by norm_num)).mono (by linarith only []) le_rfl |>.low
      (h.hb.lo.trans z.toGSt.b_le)
  have hA1 := (hA.toPr.ad2 hB.toPr (by linarith only [hK, b26, K0, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 40)]) (by norm_num) (by linarith only [as, bs, z.U1, V9])).half
    (by linarith only [hK, b26, K0, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 40)]) (by norm_num)
  have hd := gHalfD_near h.ha h.hb K0 (hK3.trans (by norm_num)) z.ab z.a1 m.hb
  -- the level after the first step
  have hVn : gV s a b U V C ^ 2 = gC s a b U V C ^ 2 + a * b * s ^ 2 := by
    rw [zn.hV, Real.sq_sqrt (mul_nonneg z.a0.le z.b0.le)]; ring
  have Vn2 : gV s a b U V C ^ 2 ≤ 2 := (pow_le_pow_left₀ zn.V0.le (zn.VU.trans zn.U1) 2).trans (by norm_num)
  -- one constant for all
  obtain ⟨L, hL⟩ : ∃ x, x = 9 * K + 302 := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by linarith only [hL, K0]
  have L1 : L ≤ 2 ^ 30 := by linarith only [hL, hK, b26]
  have L2 : L ≤ 2 ^ 35 := L1.trans (by norm_num)
  have L3 : L ≤ 2 ^ 40 := L1.trans (by norm_num)
  have KL : K ≤ L := by linarith only [hL, K0]
  rw [← hL] at hC
  replace hab := hab.mono (k' := L) (by linarith only [hL, K0]) le_rfl
  replace hs2 := hs2.mono' KL
  replace hsn := hsn.mono' KL
  replace hα := hα.mono' (k' := L) (by linarith only [hL, K0])
  replace hU := hU.mono' (k' := L) (by linarith only [hL, K0])
  replace hβ := hβ.mono (k' := L) (by linarith only [hL, K0]) le_rfl
  replace hA1 : Prn L 28 (gMeanA (gA fma ps g.U g.a) (gA fma ps g.V g.b)) ((U + V) / 2 + (a + b) / 2 * s) := by
    have e : (U + a * s + (V + b * s)) / 2 = (U + V) / 2 + (a + b) / 2 * s := by ring
    rw [e] at hA1
    exact (hA1.mono' (by linarith only [hL, K0])).low (by
      have := hU.lo; have := mul_nonneg zn.a0.le z.s0; linarith only [hU.lo, this])
  have dα : 3 / 11 * a ≤ 3 / 8 * ((a + b) / 2) := by linarith only [m.hb]
  have ed : |val (gHalfD g.a g.b).1 - (a - b) / 2| ≤ 7 / 8 / 2 ^ 53 * ((a + b) / 2) := by
    have k : (K + 41) / 2 ^ 100 * a ≤ 1 / 2 ^ 65 * a := mul_le_mul_of_nonneg_right (by
      rw [div_le_iff₀ (by positivity)]; norm_num at hK ⊢; linarith only [hK]) z.a0.le
    have h1 := abs_le.1 hd.ln
    have h2 := abs_le.1 (hd.err.trans k)
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, dα, z.a0]
  have s12 : s ^ 2 ≤ 1 + 1 / 2 ^ 40 := (pow_le_pow_left₀ z.s0 s1 2).trans (by norm_num)
  have s14 : s ≤ 1 + 1 / 2 ^ 40 := s1.trans (by norm_num)
  obtain ⟨fv, ev⟩ := endV_near fma hab hah hs2 hC hCh L3 zn.V0.le hVn Vn2
  have C4 : gC s a b U V C ^ 2 ≤ 4 := Cn.trans (by norm_num)
  have Un : (1 - 1 / 2 ^ 40) * ((a + b) / 2 * (1 + s)) ≤ (U + V) / 2 + (a + b) / 2 * s := by
    have := mul_nonneg zn.a0.le z.s0; linarith only [t.U1, this]
  have Ule : (U + V) / 2 + (a + b) / 2 * s ≤ 9 / 4 := by
    have := (mul_le_mul zn.a1 z.s2 z.s0 (by norm_num)); linarith only [this, zn.U1]
  have s0 := hsn.lo
  have fdh := hd.fh
  unfold endS
  clear hd dα ab as bs C9 hVn Vn2 Cn Cl eC hab hah hA hB z h m V9 b9 L2
  dsimp only
  generalize gC2 fma g.C2 (gA fma ps g.U g.a) (gA fma ps g.V g.b) = pC at *
  generalize gMeanA (gA fma ps g.U g.a) (gA fma ps g.V g.b) = pA at *
  generalize gMeanA g.a g.b = pα at *
  generalize gMeanA g.U g.V = pU at *
  generalize pSqrt fma pab = pβ at *
  generalize gHalfD g.a g.b = pd at *
  generalize endV fma pab ps2 pC = v at *
  generalize hα' : (a + b) / 2 = α at *
  generalize hβ' : √(a * b) = β at *
  generalize hU' : (U + V) / 2 = U₁ at *
  generalize hV' : gV s a b U V C = V₁ at *
  generalize hC' : gC s a b U V C = C₁ at *
  generalize (a - b) / 2 = d at *
  have α0 := hα.lo
  have αp := zn.a0
  have L4 : L ≤ 2 ^ 35 := L1.trans (by norm_num)
  -- `e`, `f`, `w`, `q`
  obtain ⟨fe, ee⟩ := endE_near t α0 zn.a1 zn.U1 zn.VU s12 L3 fdh ed hs2 hU fv ev
  obtain ⟨ff, ef⟩ := endF_near t α0 zn.a1 L4 hα.toPr hβ
  obtain ⟨fw, ew, w0, w1⟩ := endW_near fma t α0 zn.a1 L3 hsn s14 ff ef fe ee
  have w2 : (α - β) / 2 * s + (U₁ - V₁) / 2 ≤ 3661 / 100000 * (U₁ + α * s) * s := by
    have k1 := mul_le_mul_of_nonneg_right t.f1 zn.s0
    have k2 := mul_le_mul_of_nonneg_right t.U1 zn.s0
    have k3 : 0 ≤ α * s := mul_nonneg αp.le zn.s0
    have k4 : 0 ≤ α * s ^ 2 := mul_nonneg αp.le (sq_nonneg s)
    linarith only [k1, k2, k3, k4, t.e1]
  obtain ⟨fq, eq, q0, q1⟩ := endQ_near α0 zn.a1 L3 s0 s14 hA1 Un Ule fw ew w0 w1 w2
  have near := zn.toGSt.gC_near (w := (α - β) / 2 * s + (U₁ - V₁) / 2) (by ring)
  obtain ⟨hh, Y, hY, eY⟩ := lastC_pr fma L1 s12 hC hCh C4 fq eq q0 q1 zn.next.C0 near
  obtain ⟨X, hX, eX⟩ := endU_pr t α0 zn.a1 zn.U1 L1 s0 s12 hU fe ee
  have αa : α ≤ 1038 / 1000 * ((α + β) / 2) := by linarith only [t.β1, αp]
  have hKm := meanA_pr hα.toPr hβ L1 (by linarith only [zn.a1, zn.ab]) (by linarith only [α0, hβ.lo])
  refine ⟨⟨L + 3, by linarith only [L0], by linarith only [hL, hK, (by norm_num : (2 : ℝ) ^ 26 * 9 + 305 ≤ 2 ^ 30)], hKm⟩, ff, ef.trans (by linarith only [αa, αp]), t.f0,
    by linarith only [t.f1, αa, αp], ⟨X, hX, ?_⟩, ⟨Y, hY, eY⟩, hh⟩
  rw [show (U₁ + V₁) / 2 = U₁ - (U₁ - V₁) / 2 by ring]
  refine eX.trans ?_
  have := mul_le_mul_of_nonneg_right αa (sq_nonneg s)
  have k4 : 0 ≤ α * s ^ 2 := mul_nonneg αp.le (sq_nonneg s)
  linarith only [this, k4]

end Mathri.Special.F64
