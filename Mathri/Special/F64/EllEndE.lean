/-
`V` and `e = (U - V)/2` of the last step (`endV_near`, `endE_near`), for `Mathri.Special.F64.EllEnd`.
-/
module

public import Mathri.Special.F64.Plain
public import Mathri.Special.F64.DqDiv
public import Mathri.Special.Real.EllGaussSz
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `V` of the next step. -/
def endV (b : Bool) (ab s2 C1 : Pair) : Binary64 := ExecFloat.Binary.sqrt (pFm b ab.1 s2.1 C1.1)

/-- `(U - V)/2 = d²s²/(2(U + V))`. -/
def endE (d s2 U : Pair) (V : Binary64) : Binary64 := d64 0x3fe0000000000000 * (d.1 * d.1 * s2.1) / (U.1 + V)

/-- `(α - β)/2`. -/
def endF (α β : Pair) : Binary64 := d64 0x3fe0000000000000 * (α.1 - β.1 + (α.2 - β.2))

/-- The last `U`. -/
def endU (U : Pair) (e : Binary64) : Pair := pF2 U.1 (U.2 - e)

/-- `f·s + e`. -/
def endW (b : Bool) (f : Binary64) (s : Pair) (e : Binary64) : Binary64 := pFm b f s.1 e

/-- `w²/(A(A - 2w))`. -/
def endQ (w : Binary64) (A : Pair) : Binary64 := w * w / (A.1 * (A.1 - (w + w)))

/-- `C²(1 + q)`. -/
def endC (b : Bool) (C : Pair) (q : Binary64) : Pair := pF2 C.1 (pFm b C.1 q C.2)

variable {s α β U V d f e C K : ℝ}

theorem tiny_700 {x : ℝ} (h : 1 / 2 ^ 200 ≤ x) : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * x := by
  linarith only [h, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 * (1 / 2 ^ 200))]

theorem endV_near (b : Bool) {pab ps2 pC : Pair} {ab : ℝ} (ha : Pr K 60 pab ab) (hah : |val pab.1 - ab| ≤ 2 / 2 ^ 53 * ab) (hs : Prn K 124 ps2 (s ^ 2))
    (hC : Pr K 124 pC (C ^ 2)) (hCh : |val pC.1 - C ^ 2| ≤ 5 / 2 ^ 53 * C ^ 2) (hK : K ≤ 2 ^ 40)
    (V0 : 0 ≤ V) (hV : V ^ 2 = C ^ 2 + ab * s ^ 2) (V2 : V ^ 2 ≤ 2) :
    Fin64 (endV b pab ps2 pC) ∧ |val (endV b pab ps2 pC) - V| ≤ 57 / 10 / 2 ^ 53 * V := by
  have a0 := ha.pos
  have s0 := hs.pos
  have c0 := hC.pos
  have h2 := hs.headT hK
  have p0 : 0 < ab * s ^ 2 := mul_pos a0 s0
  obtain ⟨f, e⟩ := fmN b ha.fh hs.fh hC.fh hah h2 hCh (le_of_eq (abs_of_pos a0)) (le_of_eq (abs_of_pos s0)) (M := (1 + 1 / 2 ^ 40) * V ^ 2)
    (by rw [hV]; linarith only [p0, c0]) (by rw [abs_of_pos c0, hV]; linarith only [p0, c0]) (by linarith only [V2, (by norm_num : (4 : ℝ) ≤ 2 ^ 100)])
  have t := tiny_700 (hC.lo.trans' (by norm_num))
  have hX : ab * s ^ 2 + C ^ 2 = V ^ 2 := by rw [hV]; ring
  rw [hX] at e
  obtain ⟨g, r⟩ := sqrtN (η := 901 / 100 / 2 ^ 53) f (X := V ^ 2) (e.trans (by rw [hV]; linarith only [p0, c0, t])) (by norm_num) (by norm_num)
    (by rw [hV]; linarith only [p0, hC.lo, (by norm_num : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 124)])
  rw [Real.sqrt_sq V0] at r
  exact ⟨g, r.trans (mul_le_mul_of_nonneg_right (by norm_num) V0)⟩

theorem endE_near (t : GTiny s α β U V d f e) {pd ps2 pU : Pair} {v : Binary64} (α0 : 1 / 2 ^ 28 ≤ α) (α1 : α ≤ 1) (U1 : U ≤ 9 / 8) (V1 : V ≤ U)
    (s1 : s ^ 2 ≤ 1 + 1 / 2 ^ 40) (hK : K ≤ 2 ^ 40) (fd : Fin64 pd.1) (hd : |val pd.1 - d| ≤ 7 / 8 / 2 ^ 53 * α)
    (hs : Prn K 124 ps2 (s ^ 2)) (hU : Prn K 28 pU U) (fv : Fin64 v) (hv : |val v - V| ≤ 57 / 10 / 2 ^ 53 * V) :
    Fin64 (endE pd ps2 pU v) ∧ |val (endE pd ps2 pU v) - e| ≤ 54 / 100 / 2 ^ 53 * (α * s ^ 2) := by
  obtain ⟨fh, vh⟩ := dq_half_ok
  have αp : 0 < α := lt_of_lt_of_le (by positivity) α0
  have s0 := hs.pos
  have U0 := hU.pos
  have big : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have ad : |d| ≤ 3 / 8 * α := by rw [abs_of_nonneg t.d0]; exact t.d1
  have α2 : α ^ 2 ≤ 1 := pow_le_one₀ αp.le α1
  have α20 : 0 < α ^ 2 := by positivity
  have s2 := hs.headT hK
  have m0 : 0 < α ^ 2 * s ^ 2 := mul_pos α20 s0
  have m1 : α ^ 2 * s ^ 2 ≤ 2 := by
    have := mul_le_mul α2 s1 s0.le (by norm_num); linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1)]
  have ml : 1 / 2 ^ 200 ≤ α ^ 2 * s ^ 2 := by
    have := mul_le_mul (pow_le_pow_left₀ (by positivity) α0 2) hs.lo (by positivity) α20.le
    exact le_trans (by norm_num) this
  have αl : (1 : ℝ) / 2 ^ 200 ≤ α ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) α0 2)
  have t0 := tiny_700 αl
  have t1 := tiny_700 ml
  obtain ⟨f1, e1⟩ := mulN fd fd hd hd ad ad (by linarith only [α2, big])
  have n1 : |val (pd.1 * pd.1) - d * d| ≤ 81 / 100 / 2 ^ 53 * α ^ 2 := by linarith only [e1, t0, α20]
  have add' : |d * d| ≤ 9 / 64 * α ^ 2 := by
    rw [abs_mul]; have := mul_le_mul ad ad (abs_nonneg _) (by positivity); linarith only [this]
  obtain ⟨f2, e2⟩ := mulN f1 hs.fh n1 s2 add' (le_of_eq (abs_of_pos s0)) (by linarith only [m1, m0, big])
  have n2 : |val (pd.1 * pd.1 * ps2.1) - d * d * s ^ 2| ≤ 113 / 100 / 2 ^ 53 * (α ^ 2 * s ^ 2) := by linarith only [e2, t1, m0]
  have add2 : |d * d * s ^ 2| ≤ 9 / 64 * (α ^ 2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos s0]; have := mul_le_mul_of_nonneg_right add' s0.le; linarith only [this]
  obtain ⟨f3, e3⟩ := mulN (X := 1 / 2) (ex := 0) (A := 1 / 2) fh f2 (by rw [vh]; norm_num) n2 (by norm_num) add2 (by linarith only [m1, m0, big])
  have n3 : |val (d64 0x3fe0000000000000 * (pd.1 * pd.1 * ps2.1)) - 1 / 2 * (d * d * s ^ 2)| ≤ 65 / 100 / 2 ^ 53 * (α ^ 2 * s ^ 2) := by
    linarith only [e3, t1, m0]
  have Vp : 0 < V := by linarith only [t.V1, αp]
  have tU := tiny_700 (hU.lo.trans' (by norm_num))
  obtain ⟨f4, e4⟩ := addN hU.fh fv (hU.headT hK) hv (A := U + V) (le_of_eq (abs_of_pos (add_pos U0 Vp))) (by linarith only [U1, V1, big, U0])
  have n4 : |val (pU.1 + v) - (U + V)| ≤ 45 / 10 / 2 ^ 53 * (U + V) := by linarith only [e4, tU, V1, U0, Vp]
  have hD : 1925 / 1000 * α ≤ U + V := by linarith only [t.U1, t.V1, αp]
  have ee : 1 / 2 * (d * d * s ^ 2) / (U + V) = e := by rw [t.he']; field_simp
  obtain ⟨f5, e5⟩ := divN f3 f4 n3 hD (by positivity) n4 (by norm_num) (by norm_num) (Q := 366 / 10000 * (α * s ^ 2)) (by
    rw [ee, abs_of_nonneg t.e0]; linarith only [t.e1]) (by
    rw [show 65 / 100 / 2 ^ 53 * (α ^ 2 * s ^ 2) / (1925 / 1000 * α) = 65 / 100 / 2 ^ 53 / (1925 / 1000) * (α * s ^ 2) by field_simp]
    have := mul_le_mul α1 s1 s0.le (by norm_num)
    linarith only [this, (by norm_num : (64 : ℝ) ≤ 2 ^ 900)])
  rw [ee, show 65 / 100 / 2 ^ 53 * (α ^ 2 * s ^ 2) / (1925 / 1000 * α) = 65 / 100 / 2 ^ 53 / (1925 / 1000) * (α * s ^ 2) by field_simp] at e5
  have k0 : 0 < α * s ^ 2 := mul_pos αp s0
  have t3 := tiny_700 (x := α * s ^ 2) (le_trans (by norm_num) (mul_le_mul α0 hs.lo (by positivity) αp.le))
  exact ⟨f5, by change |val (d64 0x3fe0000000000000 * _ / _) - e| ≤ _; linarith only [e5, t3, k0]⟩

end Mathri.Special.F64
