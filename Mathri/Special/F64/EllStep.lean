/-
A step of Gauss's transformation (`Mathri.Special.Real.EllGaussSt`) in pairs of doubles (`gStep`), and what it does to
the error: from `K·2^-100` to `(9K + 302)·2^-100` relatively (`GPr.next`). The means of `a` and `b` alone (`gMeanA`,
`gMeanB`; `GPr.meanA`, `GPr.meanB`) are the step of the complete integrals.
-/
module

public import Mathri.Special.F64.DqDiv
import Mathri.Special.F64.DqHead
public import Mathri.Special.Real.EllGaussSt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the iteration carries: `a`, `b`, `U`, `V`, `C²`. -/
structure GVars where
  a : Pair
  b : Pair
  U : Pair
  V : Pair
  C2 : Pair

/-- `(a + b)/2`. -/
def gMeanA (a b : Pair) : Pair := pHalf (pAd2 a b)

/-- `√(ab)`. -/
def gMeanB (fma : Bool) (a b : Pair) : Pair := pSqrt fma (pMul fma a b)

/-- `U + as`. -/
def gA (fma : Bool) (s U a : Pair) : Pair := pAd2 U (pMul fma a s)

/-- The next `C²`. -/
def gC2 (fma : Bool) (C2 A B : Pair) : Pair :=
  let A1 := pHalf (pAd2 A B)
  pDiv fma (pMul fma C2 (pMul fma A1 A1)) (pMul fma A B)

/-- **The step.** -/
def gStep (fma : Bool) (s s2 : Pair) (g : GVars) : GVars :=
  let A := gA fma s g.U g.a
  let B := gA fma s g.V g.b
  let C2 := gC2 fma g.C2 A B
  let ab := pMul fma g.a g.b
  { a := gMeanA g.a g.b
    b := pSqrt fma ab
    U := gMeanA g.U g.V
    V := pSqrt fma (pAd2 C2 (pMul fma ab s2))
    C2 := C2 }

variable {K : ℝ} {ps ps2 : Pair} {g : GVars} {s a b U V C : ℝ}

/-- A pair with another lower bound. -/
theorem Pr.low {k : ℝ} {n m : ℕ} {p : Pair} {X : ℝ} (h : Pr k n p X) (l : 1 / 2 ^ m ≤ X) : Pr k m p X :=
  ⟨h.fh, h.fl, l, h.hi, h.ln, h.err⟩

theorem Prn.low {k : ℝ} {n m : ℕ} {p : Pair} {X : ℝ} (h : Prn k n p X) (l : 1 / 2 ^ m ≤ X) : Prn k m p X :=
  ⟨h.toPr.low l, h.nm⟩

theorem Prn.mono' {k k' : ℝ} {n : ℕ} {p : Pair} {X : ℝ} (h : Prn k n p X) (hk : k ≤ k') : Prn k' n p X :=
  ⟨h.toPr.mono hk le_rfl, h.nm⟩

/-- The sizes of the scaled values. -/
structure GSz (s a b U V C : ℝ) : Prop extends GSt s a b U V C where
  a1 : a ≤ 1
  U1 : U ≤ 9 / 8
  s1 : 1 / 2 ^ 62 ≤ s
  s2 : s ≤ 9 / 8
  b1 : 1 / 2 ^ 28 ≤ b
  V1 : 1 / 2 ^ 28 ≤ V
  C1 : 1 / 2 ^ 62 ≤ C

theorem _root_.Mathri.Real.GSt.VU (h : GSt s a b U V C) : V ≤ U := by
  refine le_of_sq_le_sq ?_ h.U0.le
  rw [h.hU, h.hV]
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.b0.le h.ab 2) (sq_nonneg s)
  linarith only [this]

theorem _root_.Mathri.Real.GSt.CU (h : GSt s a b U V C) : C ≤ U := by
  refine le_of_sq_le_sq ?_ h.U0.le
  rw [h.hU]; linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg s)]

/-- `C` grows. -/
theorem _root_.Mathri.Real.GSt.C_le (h : GSt s a b U V C) : C ^ 2 ≤ gC s a b U V C ^ 2 := by
  have A0 := h.A0; have B0 := h.B0
  rw [h.gC_sq, le_div_iff₀ (mul_pos A0 B0)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  linarith only [sq_nonneg (U + a * s - (V + b * s))]

theorem _root_.Mathri.Real.GSt.b_le (h : GSt s a b U V C) : b ≤ √(a * b) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right h.ab h.b0.le

theorem _root_.Mathri.Real.GSt.V_le (h : GSt s a b U V C) : V ≤ gV s a b U V C := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [h.hV]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.ab h.b0.le) (sq_nonneg s)
  linarith only [this, h.C_le]

theorem GSz.next (h : GSz s a b U V C) : GSz s ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C) := by
  have n := h.toGSt.next
  refine ⟨n, by linarith only [h.a1, h.ab], by linarith only [h.U1, h.VU], h.s1, h.s2, h.b1.trans h.b_le, h.V1.trans h.V_le, ?_⟩
  exact h.C1.trans (le_of_sq_le_sq h.C_le n.C0)

/-- The iteration in pairs, within `K·2^-100`. -/
structure GPr (K : ℝ) (ps ps2 : Pair) (g : GVars) (s a b U V C : ℝ) : Prop where
  z : GSz s a b U V C
  K1 : 32 ≤ K
  hs : Pr K 62 ps s
  hs2 : Pr K 124 ps2 (s ^ 2)
  ha : Pr K 28 g.a a
  hb : Pr K 28 g.b b
  hU : Pr K 28 g.U U
  hV : Pr K 28 g.V V
  hC : Pr K 124 g.C2 (C ^ 2)

/-- The mean of two. -/
theorem meanA_pr {p q : Pair} {X Y : ℝ} (hp : Pr K 28 p X) (hq : Pr K 28 q Y) (hK : K ≤ 2 ^ 30) (h : X + Y ≤ 32)
    (hl : 1 / 2 ^ 28 ≤ (X + Y) / 2) : Prn (K + 3) 28 (gMeanA p q) ((X + Y) / 2) := by
  have hK' : K ≤ 2 ^ 40 := hK.trans (by norm_num)
  have := (hp.ad2 hq hK' (by norm_num) h).half (by linarith only [hK, (by norm_num : (2 : ℝ) ^ 30 + 2 ≤ 2 ^ 40)]) (by norm_num)
  exact (this.mono' (by linarith only [])).low hl

/-- The geometric mean. -/
theorem meanB_pr (fma : Bool) {p q : Pair} {X Y : ℝ} (hp : Pr K 28 p X) (hq : Pr K 28 q Y) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 30) (h : X * Y ≤ 32) :
    Pr (K + 48) 28 (gMeanB fma p q) √(X * Y) := by
  have hK' : K ≤ 2 ^ 40 := hK.trans (by norm_num)
  have m := hp.mul fma hq K0 K0 hK' hK' (by norm_num) h
  exact (Pr.sqrt fma (n := 28) m.toPr (by linarith only [K0]) (by linarith only [hK, (by norm_num : (2 : ℝ) ^ 30 + 2 ^ 30 + 32 ≤ 2 ^ 40)])
    (by norm_num)).mono (by linarith only []) le_rfl

/-- `U + as`. -/
theorem gA_pr (fma : Bool) {p q : Pair} {X Y : ℝ} (hs : Pr K 62 ps s) (hp : Pr K 28 p X) (hq : Pr K 28 q Y) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 30)
    (s1 : s ≤ 9 / 8) (hX : X ≤ 9 / 8) (hY : Y ≤ 9 / 8) : Prn (2 * K + 34) 28 (gA fma ps p q) (X + Y * s) := by
  have hK' : K ≤ 2 ^ 40 := hK.trans (by norm_num)
  have Y0 := hq.pos
  have s0 := hs.pos
  have ys : Y * s ≤ 9 / 8 * (9 / 8) := mul_le_mul hY s1 s0.le (by norm_num)
  have m := hq.mul fma hs K0 K0 hK' hK' (by norm_num) (by linarith only [ys])
  exact (((hp.mono (k' := 2 * K + 32) (by linarith only [K0]) le_rfl).ad2 (m.toPr.mono (k' := 2 * K + 32) (by linarith only []) le_rfl)
    (by linarith only [hK, (by norm_num : (2 : ℝ) * 2 ^ 30 + 32 ≤ 2 ^ 40)]) (by norm_num) (by linarith only [ys, hX])).mono' (by linarith only []))

/-- The next `C²`. -/
theorem gC2_pr (fma : Bool) {pA pB pC : Pair} {A B : ℝ} (hA : Prn (2 * K + 34) 28 pA A) (hB : Prn (2 * K + 34) 28 pB B)
    (hC : Pr K 124 pC (C ^ 2)) (K0 : 0 ≤ K) (hK : K ≤ 2 ^ 30) (A1 : A ≤ 5 / 2) (B1 : B ≤ 5 / 2) (C1 : C ^ 2 ≤ 2)
    (h : C ^ 2 * ((A + B) / 2) ^ 2 / (A * B) ≤ 32) (h' : 1 / 2 ^ 124 ≤ C ^ 2 * ((A + B) / 2) ^ 2 / (A * B)) :
    Pr (9 * K + 302) 124 (gC2 fma pC pA pB) (C ^ 2 * ((A + B) / 2) ^ 2 / (A * B)) ∧
      |val (gC2 fma pC pA pB).1 - C ^ 2 * ((A + B) / 2) ^ 2 / (A * B)| ≤ 5 / 2 ^ 53 * (C ^ 2 * ((A + B) / 2) ^ 2 / (A * B)) := by
  have A0 := hA.pos
  have B0 := hB.pos
  have b30 : (2 : ℝ) ^ 30 * 100 + 1000 ≤ 2 ^ 40 := by norm_num
  have m := (hA.toPr.ad2 hB.toPr (by linarith only [hK, b30, K0]) (by norm_num) (by linarith only [A1, B1])).toPr.half
    (by linarith only [hK, b30, K0]) (by norm_num)
  have mb : (A + B) / 2 ≤ 5 / 2 := by linarith only [A1, B1]
  have m0 := m.pos
  have m2 := m.mul fma m (by linarith only [K0]) (by linarith only [K0]) (by linarith only [hK, b30, K0]) (by linarith only [hK, b30, K0]) (by norm_num)
    (by have := mul_le_mul mb mb m0.le (by norm_num); linarith only [this])
  have c0 : (0 : ℝ) ≤ C ^ 2 := sq_nonneg C
  have mm : (A + B) / 2 * ((A + B) / 2) ≤ 25 / 4 := by have := mul_le_mul mb mb m0.le (by norm_num); linarith only [this]
  have num := hC.mul fma m2.toPr K0 (by linarith only [K0]) (by linarith only [hK, b30, K0]) (by linarith only [hK, b30, K0]) (by norm_num)
    ((mul_le_mul C1 mm (by positivity) (by norm_num)).trans (by norm_num))
  have den := hA.toPr.mul fma hB.toPr (by linarith only [K0]) (by linarith only [K0]) (by linarith only [hK, b30, K0]) (by linarith only [hK, b30, K0]) (by norm_num)
    (by have := mul_le_mul A1 B1 B0.le (by norm_num); linarith only [this])
  have e : C ^ 2 * ((A + B) / 2 * ((A + B) / 2)) / (A * B) = C ^ 2 * ((A + B) / 2) ^ 2 / (A * B) := by ring
  have nl : 1 / 2 ^ 180 ≤ C ^ 2 * ((A + B) / 2 * ((A + B) / 2)) := by
    have q := mul_le_mul h' den.lo (by positivity) (le_trans (by positivity) h')
    rw [← e, div_mul_cancel₀ _ (mul_pos A0 B0).ne'] at q
    exact le_trans (by norm_num) q
  have d := Pr.div fma (num.low nl) den (by linarith only [K0]) (by linarith only [K0]) (by linarith only [hK, b30, K0]) (by linarith only [hK, b30, K0])
    (by norm_num) (by norm_num) (by rw [e]; exact h)
  have dh := Prn.div_head fma (num.low nl) den (by linarith only [hK, b30, K0]) (by linarith only [hK, b30, K0]) (by norm_num) (by norm_num) (by rw [e]; exact h)
  rw [e] at d dh
  exact ⟨(d.mono (by linarith only []) le_rfl).low h', dh.trans (by linarith only [h', (by positivity : (0 : ℝ) < 1 / 2 ^ 124)])⟩

/-- **The step in pairs.** -/
theorem GPr.next (fma : Bool) (h : GPr K ps ps2 g s a b U V C) (hK : K ≤ 2 ^ 26) :
    GPr (9 * K + 302) ps ps2 (gStep fma ps ps2 g) s ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C) := by
  have z := h.z
  have zn := z.next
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
  replace hC := hC.1
  rw [← eC] at hC
  have K9 : 0 ≤ 9 * K + 302 := by linarith only [K0]
  have p := h.ha.mul fma h.hb K0 K0 (by linarith only [hK, b26, K0]) (by linarith only [hK, b26, K0]) (by norm_num) (by linarith only [ab])
  have ab0 : 0 ≤ a * b := mul_nonneg z.a0.le z.b0.le
  have s29 : s ^ 2 ≤ 2 := (pow_le_pow_left₀ z.s0 z.s2 2).trans (by norm_num)
  have pp : a * b * s ^ 2 ≤ 2 := (mul_le_mul ab s29 (sq_nonneg s) (by norm_num)).trans (by norm_num)
  have p2 := p.toPr.mul fma h.hs2 (by linarith only [K0]) K0 (by linarith only [hK, b26, K0]) (by linarith only [hK, b26, K0]) (by norm_num) (by linarith only [pp])
  have v := (hC.ad2 (p2.toPr.mono (k' := 9 * K + 302) (by linarith only [K0]) le_rfl) (by linarith only [hK, b26, K0]) (by norm_num)
    (by linarith only [Cn, pp])).toPr.sqrt fma (n := 62) (by linarith only [K0]) (by linarith only [hK, b26, K0]) (by norm_num)
  refine ⟨zn, by linarith only [h.K1], h.hs.mono (by linarith only [K0]) le_rfl, h.hs2.mono (by linarith only [K0]) le_rfl, ?_, ?_, ?_, ?_, hC⟩
  · exact (meanA_pr h.ha h.hb hK3 (by linarith only [z.a1, b9]) (by linarith only [h.ha.lo, h.hb.lo])).toPr.mono (by linarith only [K0]) le_rfl
  · exact (meanB_pr fma h.ha h.hb K0 hK3 (by linarith only [ab])).mono (by linarith only [K0]) le_rfl
  · exact (meanA_pr h.hU h.hV hK3 (by linarith only [z.U1, V9]) (by linarith only [h.hU.lo, h.hV.lo])).toPr.mono (by linarith only [K0]) le_rfl
  · exact (v.mono (by linarith only [K0]) le_rfl).low zn.V1

end Mathri.Special.F64
