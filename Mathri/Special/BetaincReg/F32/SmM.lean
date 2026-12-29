/-
The exponent `a·m` of the small form in binary64 (`mF_near`): `x^a·Γ(a+B)/(Γ(B)·Γ(1+a)) = e^(a·m)` for `B ≥ 8`, with

    m = log(x·B) + (λ - 1) + (a - 1/2)·λ/B + C(1/(a+B), 1/B) - L(a),      λ = log(1+h)/h,  h = a/B.
-/
module

public import Mathri.Special.BetaincReg.F32.Loop
public import Mathri.Special.BetaincReg.F32.Lg
public import Mathri.Special.BetaincReg.GamRatio
import Mathri.Special.BetaincReg.SmallLow
import Mathri.Special.GammaInc.F32.LCert
import Mathri.Special.GammaInc.F32.Kern
import Mathri.Special.GammaInc.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Erf (dq)

/-- `1/12`, `1/360`, `1/1260`, `1/1680`. -/
def w12 : Nat := 0x3fb5555555555555
def w360 : Nat := 0x3f66c16c16c16c17
def w1260 : Nat := 0x3f4a01a01a01a01a
def w1680 : Nat := 0x3f43813813813814

/-- `log(1+h)/h`. -/
def laF (H : Binary64) : Binary64 :=
  let W := cN 1 / (cN 2 + H)
  let S := H * W
  let Z := S * S
  (W + W) * (cN 1 + Z * estF (sqs Z 4) (cs64 wB))

/-- `csR`. -/
def csF (U V : Binary64) : Binary64 :=
  let U2 := U * U
  let H2 := U2 + V * (U + V)
  let H4 := U2 * U2 + V * (U2 * U + V * H2)
  let H6 := U2 * U2 * U2 + V * (U2 * U2 * U + V * H4)
  U * V * (((H6 * c64 w1680 - H4 * c64 w1260) + H2 * c64 w360) - c64 w12)

/-- `m`. -/
def mF (A X BB : Binary64) : Binary64 :=
  let V := cN 1 / BB
  let U := cN 1 / (A + BB)
  let LA := laF (A * V)
  lg0F (X * BB) + (((LA - cN 1) + ((A - c64 wHalf) * LA * V + csF U V)) - estF (sqs A 4) (cs64 wL))

private theorem w_ok : (decodes w12 (dq w12) = true ∧ |dq w12 - 1 / 12| ≤ 1 / 2 ^ 52 * (1 / 12)) ∧ (decodes w360 (dq w360) = true ∧ |dq w360 - 1 / 360| ≤ 1 / 2 ^ 52 * (1 / 360)) ∧
    (decodes w1260 (dq w1260) = true ∧ |dq w1260 - 1 / 1260| ≤ 1 / 2 ^ 52 * (1 / 1260)) ∧ (decodes w1680 (dq w1680) = true ∧ |dq w1680 - 1 / 1680| ≤ 1 / 2 ^ 52 * (1 / 1680)) ∧
    decodes wHalf (1 / 2) = true := by decide +kernel

private theorem nw {w : ℕ} {q : ℚ} (q0 : 0 < q) (h : decodes w (dq w) = true ∧ |dq w - q| ≤ 1 / 2 ^ 52 * q) : Nr 1 (c64 w) (q : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  refine ⟨f, (abs_of_pos q0').le, ?_⟩
  rw [v]; push_cast at h2 ⊢; exact h2

private theorem wL_ok : wsOK 1 wL = true ∧ pabs (wL.map dq) 1 ≤ 5 := by decide +kernel
private theorem wB_ok : wsOK 1 wB = true ∧ pabs (wB.map dq) (1 / 13) ≤ 2 / 5 := by decide +kernel

private theorem n1 : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
private theorem n2 : Nr 0 (cN 2) 2 := by have := cN_nr (n := 2) (by norm_num) 0; exact_mod_cast this
private theorem mc {y : ℝ} (h0 : 1 / 2 ^ 700 ≤ y) (h1 : y ≤ 2 ^ 700) : Mid y := mid_of (by norm_num) h0 h1

/-- An error against another bound. -/
private theorem Ab.re {n m : ℕ} {X : Binary64} {x b c : ℝ} (h : Ab n X x b) (h1 : n * b ≤ m * c) (h2 : |x| ≤ c) : Ab m X x c :=
  ⟨h.1, h2, h.2.2.trans (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 (by positivity))⟩

theorem laF_near {H : Binary64} {h : ℝ} (hH : Nr 3 H h) (h0 : 1 / 2 ^ 280 ≤ h) (h1 : h ≤ 1 / 8) :
    Ab 30 (laF H) (Real.log (1 + h) / h) 2 ∧ 0 ≤ Real.log (1 + h) / h ∧ Real.log (1 + h) / h ≤ 1 := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity) h0
  have p2 : 0 < 2 + h := by linarith only [hp]
  have b0 : Bd 280 0 h := ⟨h0, by norm_num; linarith only [h1]⟩
  have s1 := Nr.add (n2.mono (m := 3) (by norm_num) le_rfl) hH (mc (le_trans (by norm_num) (by linarith only [hp] : (2 : ℝ) ≤ 2 + h)) (by norm_num; linarith only [h1])) (by norm_num)
  have bW : Bd 2 0 (1 / (2 + h)) := ⟨one_div_le_one_div_of_le p2 (by norm_num; linarith only [h1]), by rw [pow_zero, div_le_one p2]; linarith only [hp]⟩
  have W := n1.div s1 p2 (bW.mid (by norm_num) (by norm_num)) (by norm_num)
  have bS := b0.mul bW
  have S := hH.mul W (bS.mid (by norm_num) (by norm_num)) (by norm_num)
  have bZ := bS.mul bS
  have Z := S.mul S (bZ.mid (by norm_num) (by norm_num)) (by norm_num)
  obtain ⟨o1, o2⟩ := wB_ok
  have o2' : ((pabs (wB.map dq) (1 / 13) : ℚ) : ℝ) ≤ 2 / 5 := ((Rat.cast_le (K := ℝ)).2 o2).trans (by norm_num)
  have w8 : h * (1 / (2 + h)) ≤ 1 / 16 := by rw [mul_one_div, div_le_iff₀ p2]; linarith only [h1, hp]
  have zb : h * (1 / (2 + h)) * (h * (1 / (2 + h))) ≤ ((1 / 13 : ℚ) : ℝ) := by
    push_cast; have := mul_le_mul w8 w8 bS.pos.le (by norm_num); norm_num at this ⊢; linarith only [this]
  have P := est_words (l := 4) (W := 1 / 13) o1 (by decide) (by decide) (Z.mono le_rfl zb) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have P2 := P.mono (m := 500) (by decide) o2'
  have b25 : Bd 2 0 (2 / 5 : ℝ) := ⟨by norm_num, by norm_num⟩
  have ZP := Z.mul P2 ((bZ.mul b25).mid (by norm_num) (by norm_num)) (by norm_num)
  have zb' : h * (1 / (2 + h)) * (h * (1 / (2 + h))) * (2 / 5) ≤ 1 / 640 := by
    have := mul_le_mul w8 w8 bS.pos.le (by norm_num); linarith only [this]
  have ZP2 := Ab.re (m := 2) (c := 1 / 2) ZP (by push_cast; norm_num at zb' ⊢; linarith only [zb']) (ZP.2.1.trans (zb'.trans (by norm_num)))
  have T := (n1.mono (m := 2) (by norm_num) le_rfl).addK (K := 1) (e := 3 / 2) ZP2 (mid_ge (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [ZP2.2.1])) (by norm_num) (by norm_num)
  have bWW : Bd 2 1 (1 / (2 + h) + 1 / (2 + h)) := ⟨by linarith only [bW.1, bW.pos], by norm_num at bW ⊢; have := bW.2; norm_num at this; linarith only [this]⟩
  have WW := Nr.add W W (bWW.mid (by norm_num) (by norm_num)) (by norm_num)
  have bt : Bd 0 1 (3 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have R := WW.mul T ((bWW.mul bt).mid (by norm_num) (by norm_num)) (by norm_num)
  have ww1 : (1 / (2 + h) + 1 / (2 + h)) * (3 / 2) ≤ 3 / 2 := by
    rw [← add_div, div_mul_eq_mul_div, div_le_iff₀ p2]; linarith only [hp]
  have R2 := R.mono (m := 12) (by norm_num) ww1
  -- the real function
  have hm : (1 + h - 1) / (1 + h + 1) = h * (1 / (2 + h)) := by rw [mul_one_div]; congr 1 <;> ring
  obtain ⟨-, -, l3, -⟩ := lm_real (m := 1 + h) (by linarith only [hp]) (by linarith only [h1]) (by linarith only [hp])
  rw [hm] at l3
  set w := h * (1 / (2 + h)) with hw
  have wp : 0 < w := bS.pos
  have lp0 : 0 ≤ Real.log (1 + h) / h := div_nonneg (Real.log_nonneg (by linarith only [hp] : 1 ≤ 1 + h)) hp.le
  have lp : Real.log (1 + h) / h ≤ 1 := by
    rw [div_le_one hp]
    have := Real.log_le_sub_one_of_pos (by linarith only [hp] : 0 < 1 + h); linarith only [this]
  have near : |(1 / (2 + h) + 1 / (2 + h)) * (1 + w * w * pv (wB.map dq) (w * w)) - Real.log (1 + h) / h| ≤ 1 / 2 ^ 47 := by
    have e : (1 / (2 + h) + 1 / (2 + h)) * (1 + w * w * pv (wB.map dq) (w * w)) - Real.log (1 + h) / h =
        ((w + w) * (1 + w * w * pv (wB.map dq) (w * w)) - Real.log (1 + h)) / h := by
      rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne', hw]; ring
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine l3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_pos wp, hw]
    exact mul_le_of_le_one_right hp.le (by rw [div_le_one p2]; linarith only [hp])
  refine ⟨⟨R2.1, by rw [abs_of_nonneg lp0]; linarith only [lp], ?_⟩, lp0, lp⟩
  have s := abs_sub_le (val (laF H)) ((1 / (2 + h) + 1 / (2 + h)) * (1 + w * w * pv (wB.map dq) (w * w))) (Real.log (1 + h) / h)
  have r := R2.2.2
  change |val (laF H) - _| ≤ _ at r
  norm_num at r near s ⊢; linarith only [r, near, s]

private theorem csF_near {U V : Binary64} {u v : ℝ} (hU : Nr 3 U u) (hV : Nr 3 V v) (u0 : 1 / 2 ^ 130 ≤ u) (u1 : u ≤ 1 / 8) (v0 : 1 / 2 ^ 130 ≤ v)
    (v1 : v ≤ 1 / 8) : Ab 100 (csF U V) (csR u v) (1 / 2) := by
  obtain ⟨c12, c360, c1260, c1680, -⟩ := w_ok
  have bu : Bd 130 0 u := ⟨u0, by norm_num; linarith only [u1]⟩
  have bv : Bd 130 0 v := ⟨v0, by norm_num; linarith only [v1]⟩
  have up := bu.pos
  have vp := bv.pos
  have ad : ∀ {i j k l : ℕ} {p q : ℝ}, Bd i j p → Bd k l q → q ≤ 1 → p ≤ 1 → Bd i 1 (p + q) := fun h g h1 h2 =>
    ⟨by linarith only [h.1, g.pos], by norm_num; linarith only [h1, h2]⟩
  have le1 : ∀ {p q : ℝ}, 0 < p → 0 < q → p ≤ 1 / 8 → q ≤ 2 → p * q ≤ 1 / 4 := fun hp hq h1 h2 =>
    (mul_le_mul h1 h2 hq.le (by norm_num)).trans (by norm_num)
  have U2 := hU.mul hU ((bu.mul bu).mid (by norm_num) (by norm_num)) (by norm_num)
  have b2 := bu.mul bu
  have l2 := le1 up up u1 (by linarith only [u1])
  have buv := ad bu bv (by linarith only [v1]) (by linarith only [u1])
  have UV := hU.add hV (buv.mid (by norm_num) (by norm_num)) (by norm_num)
  have t2 := le1 vp buv.pos v1 (by have := buv.2; norm_num at this; exact this)
  have T2 := hV.mul UV ((bv.mul buv).mid (by norm_num) (by norm_num)) (by norm_num)
  have bh2 := ad b2 (bv.mul buv) (by linarith only [t2]) (by linarith only [l2])
  have H2 := Nr.add (U2.mono (m := 20) (by norm_num) le_rfl) (T2.mono (m := 20) (by norm_num) le_rfl) (bh2.mid (by norm_num) (by norm_num)) (by norm_num)
  have h2 : u * u + v * (u + v) ≤ 1 := by linarith only [t2, l2]
  -- `h4`
  have b4 := b2.mul b2
  have l4 : u * u * (u * u) ≤ 1 / 4 := (mul_le_mul l2 l2 b2.pos.le (by norm_num)).trans (by norm_num)
  have U4 := U2.mul U2 (b4.mid (by norm_num) (by norm_num)) (by norm_num)
  have b3 := b2.mul bu
  have l3 : u * u * u ≤ 1 / 4 := (mul_le_mul l2 (by linarith only [u1] : u ≤ 1) up.le (by norm_num)).trans (by norm_num)
  have U3 := U2.mul hU (b3.mid (by norm_num) (by norm_num)) (by norm_num)
  have bvh := bv.mul bh2
  have lvh := le1 vp bh2.pos v1 (by linarith only [h2])
  have VH := hV.mul H2 (bvh.mid (by norm_num) (by norm_num)) (by norm_num)
  have b3s := ad b3 bvh (by linarith only [lvh]) (by linarith only [l3])
  have S3 := Nr.add (U3.mono (m := 30) (by norm_num) le_rfl) (VH.mono (m := 30) (by norm_num) le_rfl) (b3s.mid (by norm_num) (by norm_num)) (by norm_num)
  have t4 := le1 vp b3s.pos v1 (by linarith only [l3, lvh])
  have T4 := hV.mul S3 ((bv.mul b3s).mid (by norm_num) (by norm_num)) (by norm_num)
  have bh4 := ad b4 (bv.mul b3s) (by linarith only [t4]) (by linarith only [l4])
  have H4 := Nr.add (U4.mono (m := 40) (by norm_num) le_rfl) (T4.mono (m := 40) (by norm_num) le_rfl) (bh4.mid (by norm_num) (by norm_num)) (by norm_num)
  have h4 : u * u * (u * u) + v * (u * u * u + v * (u * u + v * (u + v))) ≤ 1 := by linarith only [t4, l4]
  -- `h6`
  have b6 := b4.mul b2
  have l6 : u * u * (u * u) * (u * u) ≤ 1 / 4 := (mul_le_mul l4 l2 b2.pos.le (by norm_num)).trans (by norm_num)
  have U6 := U4.mul U2 (b6.mid (by norm_num) (by norm_num)) (by norm_num)
  have b5 := b4.mul bu
  have l5 : u * u * (u * u) * u ≤ 1 / 4 := (mul_le_mul l4 (by linarith only [u1] : u ≤ 1) up.le (by norm_num)).trans (by norm_num)
  have U5 := U4.mul hU (b5.mid (by norm_num) (by norm_num)) (by norm_num)
  have bvh4 := bv.mul bh4
  have lvh4 := le1 vp bh4.pos v1 (by linarith only [h4])
  have VH4 := hV.mul H4 (bvh4.mid (by norm_num) (by norm_num)) (by norm_num)
  have b5s := ad b5 bvh4 (by linarith only [lvh4]) (by linarith only [l5])
  have S5 := Nr.add (U5.mono (m := 50) (by norm_num) le_rfl) (VH4.mono (m := 50) (by norm_num) le_rfl) (b5s.mid (by norm_num) (by norm_num)) (by norm_num)
  have t6 := le1 vp b5s.pos v1 (by linarith only [l5, lvh4])
  have T6 := hV.mul S5 ((bv.mul b5s).mid (by norm_num) (by norm_num)) (by norm_num)
  have bh6 := ad b6 (bv.mul b5s) (by linarith only [t6]) (by linarith only [l6])
  have H6 := Nr.add (U6.mono (m := 60) (by norm_num) le_rfl) (T6.mono (m := 60) (by norm_num) le_rfl) (bh6.mid (by norm_num) (by norm_num)) (by norm_num)
  have h6 : u * u * (u * u) * (u * u) + v * (u * u * (u * u) * u + v * (u * u * (u * u) + v * (u * u * u + v * (u * u + v * (u + v))))) ≤ 1 := by
    linarith only [t6, l6]
  -- together
  have k12 := nw (q := 1 / 12) (by norm_num) c12
  have k360 := nw (q := 1 / 360) (by norm_num) c360
  have k1260 := nw (q := 1 / 1260) (by norm_num) c1260
  have k1680 := nw (q := 1 / 1680) (by norm_num) c1680
  have q360 : Bd 9 0 (((1 / 360 : ℚ) : ℝ)) := ⟨by norm_num, by norm_num⟩
  have q1260 : Bd 11 0 (((1 / 1260 : ℚ) : ℝ)) := ⟨by norm_num, by norm_num⟩
  have q1680 : Bd 11 0 (((1 / 1680 : ℚ) : ℝ)) := ⟨by norm_num, by norm_num⟩
  have A6 := H6.mul k1680 ((bh6.mul q1680).mid (by norm_num) (by norm_num)) (by norm_num)
  have A4 := H4.mul k1260 ((bh4.mul q1260).mid (by norm_num) (by norm_num)) (by norm_num)
  have A2 := H2.mul k360 ((bh2.mul q360).mid (by norm_num) (by norm_num)) (by norm_num)
  have p6 := (bh6.mul q1680).pos
  have p4 := (bh4.mul q1260).pos
  have p2 := (bh2.mul q360).pos
  set y2 := u * u + v * (u + v) with e2
  set y4 := u * u * (u * u) + v * (u * u * u + v * y2) with e4
  set y6 := u * u * (u * u) * (u * u) + v * (u * u * (u * u) * u + v * y4) with e6
  have B6 := Ab.re (m := 1) (c := 1 / 8) A6 (by push_cast; linarith only [h6]) (A6.2.1.trans (by push_cast; linarith only [h6]))
  have B4 := Ab.re (m := 1) (c := 1 / 8) A4 (by push_cast; linarith only [h4]) (A4.2.1.trans (by push_cast; linarith only [h4]))
  have B2 := Ab.re (m := 1) (c := 1 / 8) A2 (by push_cast; linarith only [h2]) (A2.2.1.trans (by push_cast; linarith only [h2]))
  have K12 := k12.mono (c := 1 / 8) (m := 1) le_rfl (by norm_num)
  have m1 : ∀ {c : ℝ}, 1 / 2 ^ 20 ≤ c → c ≤ 4 → Mid c := fun h1 h2 => mid_of (n := 20) (by norm_num) h1 (h2.trans (by norm_num))
  have R1 := B6.subK (K := 1) (e := 1 / 4) B4 (m1 (by norm_num) (by norm_num)) ((abs_sub _ _).trans ((add_le_add B6.2.1 B4.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have R2 := R1.addK (K := 1) (e := 3 / 8) (B2.mono (m := 2) (by norm_num) le_rfl) (m1 (by norm_num) (by norm_num)) ((abs_add_le _ _).trans ((add_le_add R1.2.1 B2.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have R3 := R2.subK (K := 1) (e := 1 / 2) (K12.mono (m := 3) (by norm_num) le_rfl) (m1 (by norm_num) (by norm_num)) ((abs_sub _ _).trans ((add_le_add R2.2.1 K12.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  have buv' := bu.mul bv
  have P := hU.mul hV (buv'.mid (by norm_num) (by norm_num)) (by norm_num)
  have bh : Bd 1 0 (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have F := P.mul R3 ((buv'.mul bh).mid (by norm_num) (by norm_num)) (by norm_num)
  have uv : u * v * (1 / 2) ≤ 1 / 2 := by have := le1 up vp u1 (by linarith only [v1]); linarith only [this]
  have e : csR u v = u * v * (y6 * ((1 / 1680 : ℚ) : ℝ) - y4 * ((1 / 1260 : ℚ) : ℝ) + y2 * ((1 / 360 : ℚ) : ℝ) - ((1 / 12 : ℚ) : ℝ)) := by
    rw [e6, e4, e2]; unfold csR; push_cast; ring
  rw [e]
  exact F.mono (by norm_num) uv

/-- **The exponent over `a`.** -/
theorem mF_near {A X BB : Binary64} {a x B : ℝ} (hA : Nr 0 A a) (hX : Nr 1 X x) (hB : Nr 1 BB B) (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 1)
    (x0 : 1 / 2 ^ 149 ≤ x) (B0 : 8 ≤ B) (B1 : B ≤ 2 ^ 129) (xB : x * B ≤ 7) :
    ∃ m : ℝ, Fin64 (mF A X BB) ∧ |val (mF A X BB) - m| ≤ 1 / 2 ^ 36 ∧ |m| ≤ 113 ∧
      |a * m - (a * Real.log x + (Real.log (Real.Gamma (a + B)) - Real.log (Real.Gamma B)) - Real.log (Real.Gamma (1 + a)))| ≤ 1 / 2 ^ 35 * a := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have Bp : 0 < B := by linarith only [B0]
  have bB : Bd 0 129 B := ⟨by norm_num; linarith only [B0], B1⟩
  have baB : Bd 0 130 (a + B) := ⟨by norm_num; linarith only [B0, ap], by norm_num at B1 ⊢; linarith only [B1, a1]⟩
  have bO : Bd 0 0 (1 : ℝ) := ⟨by norm_num, by norm_num⟩
  have bV : Bd 129 0 (1 / B) := (bO.div bB).mono (by norm_num) (by norm_num)
  have bU : Bd 130 0 (1 / (a + B)) := (bO.div baB).mono (by norm_num) (by norm_num)
  have V := n1.div hB Bp (bV.mid (by norm_num) (by norm_num)) (by norm_num)
  have AB := Nr.add (hA.mono (m := 1) (by norm_num) le_rfl) hB (baB.mid (by norm_num) (by norm_num)) (by norm_num)
  have U := n1.div AB baB.pos (bU.mid (by norm_num) (by norm_num)) (by norm_num)
  have ba : Bd 149 0 a := ⟨a0, by rw [pow_zero]; exact a1⟩
  have H := hA.mul V ((ba.mul bV).mid (by norm_num) (by norm_num)) (by norm_num)
  have v8 : 1 / B ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) B0
  have u8 : 1 / (a + B) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith only [B0, ap])
  have h8 : a * (1 / B) ≤ 1 / 8 := (mul_le_mul a1 v8 bV.pos.le (by norm_num)).trans (by norm_num)
  obtain ⟨LA, la0, la1⟩ := laF_near (H.mono (by norm_num) le_rfl) (le_trans (by norm_num) (ba.mul bV).1) h8
  have C := csF_near U (V.mono (by norm_num) le_rfl) bU.1 u8 (bV.mono (k := 130) (by norm_num) le_rfl).1 v8
  set lam := Real.log (1 + a * (1 / B)) / (a * (1 / B)) with hlam
  have m1 : ∀ {c : ℝ}, 1 / 2 ^ 20 ≤ c → c ≤ 16 → Mid c := fun h1 h2 => mid_of (n := 20) (by norm_num) h1 (h2.trans (by norm_num))
  have h12 : Ab 0 (c64 wHalf) (1 / 2) (1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes w_ok.2.2.2.2
    exact ⟨f, by rw [abs_of_pos (by norm_num)], by rw [v]; norm_num⟩
  have a2 : |a - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith only [a1, ap]
  have R1 := LA.subK (K := 3) (e := 1) (n1.mono (m := 30) (by norm_num) le_rfl) (m1 (by norm_num) (by norm_num))
    (by rw [abs_le]; constructor <;> linarith only [la0, la1]) (by norm_num) (by norm_num)
  have hA1 : Ab 0 A a 1 := ⟨hA.1, by rw [abs_of_pos ap]; exact a1, by have := hA.2.2; simpa using this⟩
  have R2 := hA1.subK (K := 3) (e := 1 / 2) h12 (m1 (by norm_num) (by norm_num)) a2 (by norm_num) (by norm_num)
  have R3 := R2.mul LA (m1 (by norm_num) (by norm_num)) (by norm_num)
  have b8 : Bd 3 0 (1 / 8 : ℝ) := ⟨by norm_num, by norm_num⟩
  have R4 := R3.mul (V.mono le_rfl v8) (m1 (by norm_num) (by norm_num)) (by norm_num)
  have R5 := (R4.mono (m := 100) (c := 1) (by norm_num) (by norm_num)).addK (K := 2) (e := 1) C (m1 (by norm_num) (by norm_num)) (by
    have q1 : |(a - 1 / 2) * lam * (1 / B)| ≤ 1 / 4 := R4.2.1.trans (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [q1, C.2.1])) (by norm_num) (by norm_num)
  have R6 := (R1.mono (m := 201) (by norm_num) le_rfl).addK (K := 1) (e := 2) R5 (m1 (by norm_num) (by norm_num))
    ((abs_add_le _ _).trans ((add_le_add R1.2.1 R5.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  obtain ⟨w1, w2⟩ := wL_ok
  have hA2 : Ab 0 A a ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; exact hA1
  have hP := est_words (l := 4) w1 (by decide) (by decide) hA2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [show estC 4 0 0 = 19 by decide] at hP
  have w2' : ((pabs (wL.map dq) 1 : ℚ) : ℝ) ≤ 5 := ((Rat.cast_le (K := ℝ)).2 w2).trans (by norm_num)
  have hP2 := hP.mono (m := 202) (by norm_num) w2'
  have R7 := R6.subK (K := 1) (e := 8) hP2 (m1 (by norm_num) (by norm_num)) ((abs_sub _ _).trans ((add_le_add R6.2.1 hP2.2.1).trans (by norm_num))) (by norm_num) (by norm_num)
  -- the logarithm
  have pB : 0 < x * B := mul_pos xp Bp
  have xb0 : 1 / 2 ^ 149 ≤ x * B := x0.trans (le_mul_of_one_le_right xp.le (by linarith only [B0]))
  have hQ := hX.mul hB (mid_of (n := 700) (by norm_num) (le_trans (by norm_num) xb0) (xB.trans (by norm_num))) (by norm_num)
  have q1 := abs_le.1 hQ.2.2
  have q0 : x * B * (1 - 1 / 2 ^ 40) ≤ val (X * BB) := by norm_num at q1 ⊢; linarith only [q1.1, pB]
  have qp : 0 < val (X * BB) := lt_of_lt_of_le (mul_pos pB (by norm_num)) q0
  obtain ⟨fL, eL, -⟩ := lg0F_near hQ.1 (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right xb0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 40))) q0)
  have l1 := log104 (le_trans (by norm_num) xb0) (xB.trans (by norm_num))
  have dl : |Real.log (val (X * BB)) - Real.log (x * B)| ≤ 1 / 2 ^ 49 := by
    have g1 := Real.log_le_sub_one_of_pos (div_pos qp pB)
    have g2 := Real.log_le_sub_one_of_pos (div_pos pB qp)
    rw [Real.log_div qp.ne' pB.ne', ← sub_nonneg] at g1
    rw [Real.log_div pB.ne' qp.ne', ← sub_nonneg] at g2
    have r1 : val (X * BB) / (x * B) ≤ 1 + 1 / 2 ^ 49 := by rw [div_le_iff₀ pB]; norm_num at q1 ⊢; linarith only [q1.2, pB]
    have r2 : x * B / val (X * BB) ≤ 1 + 1 / 2 ^ 49 := by rw [div_le_iff₀ qp]; norm_num at q1 ⊢; linarith only [q1.1, pB]
    rw [abs_le]; constructor <;> linarith only [g1, g2, r1, r2]
  set rr := lam - 1 + ((a - 1 / 2) * lam * (1 / B) + csR (1 / (a + B)) (1 / B)) - pv (wL.map dq) a with hrr
  have t0 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have e3 : (21 / 10 : ℝ) / 2 ^ 1070 = 21 / 10 * (1 / 2 ^ 1070) := by ring
  rw [e3] at eL
  have m8 : |rr| ≤ 8 := R7.2.1
  have mm : |Real.log (x * B) + rr| ≤ 112 := (abs_add_le _ _).trans (by linarith only [l1, m8])
  have k7 := R7.2.2
  have k : |val (lg0F (X * BB)) + val (((laF (A * (cN 1 / BB)) - cN 1) + ((A - c64 wHalf) * laF (A * (cN 1 / BB)) * (cN 1 / BB) + csF (cN 1 / (A + BB)) (cN 1 / BB))) -
      estF (sqs A 4) (cs64 wL)) - (Real.log (x * B) + rr)| ≤ 1 / 2 ^ 37 := by
    have a1 := abs_add_le (val (lg0F (X * BB)) - Real.log (val (X * BB))) (Real.log (val (X * BB)) - Real.log (x * B))
    have a3 := abs_sub_abs_le_abs_sub (Real.log (val (X * BB))) (Real.log (x * B))
    rw [sub_add_sub_cancel] at a1
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (a1.trans (add_le_add eL dl)) k7).trans ?_
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at dl t1 ⊢
    linarith only [a3, dl, t1, l1]
  have fR := add_fin fL R7.1 (by
    have := abs_sub_abs_le_abs_sub (val (lg0F (X * BB)) + val (((laF (A * (cN 1 / BB)) - cN 1) + ((A - c64 wHalf) * laF (A * (cN 1 / BB)) * (cN 1 / BB) + csF (cN 1 / (A + BB)) (cN 1 / BB))) -
      estF (sqs A 4) (cs64 wL))) (Real.log (x * B) + rr)
    refine le_trans (b := (2 : ℝ) ^ 20) ?_ (by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    norm_num at k ⊢; linarith only [this, k, mm])
  refine ⟨Real.log (x * B) + rr, fR, ?_, mm.trans (by norm_num), ?_⟩
  · have kR := roff k
    rw [← add_val fR] at kR
    refine kR.trans ?_
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at t1 ⊢
    linarith only [t1, mm]
  · have hl : Real.log (1 + a / B) = a / B * lam := by
      rw [hlam, ← mul_one_div a B, mul_div_cancel₀ _ (ba.mul bV).pos.ne']
    have g1 := ratio_near B0 ap hl
    have g2 := lpoly_near ap a1
    rw [Real.log_mul xp.ne' Bp.ne', hrr]
    have s1 := abs_sub (Real.log (Real.Gamma (1 + a)) - a * pv (wL.map dq) a) (Real.log (Real.Gamma (a + B)) - Real.log (Real.Gamma B) -
      a * (Real.log B + (lam - 1) + (a - 1 / 2) * lam * (1 / B) + csR (1 / (a + B)) (1 / B)))
    rw [show a * (Real.log x + Real.log B + (lam - 1 + ((a - 1 / 2) * lam * (1 / B) + csR (1 / (a + B)) (1 / B)) - pv (wL.map dq) a)) -
        (a * Real.log x + (Real.log (Real.Gamma (a + B)) - Real.log (Real.Gamma B)) - Real.log (Real.Gamma (1 + a))) =
      (Real.log (Real.Gamma (1 + a)) - a * pv (wL.map dq) a) - (Real.log (Real.Gamma (a + B)) - Real.log (Real.Gamma B) -
        a * (Real.log B + (lam - 1) + (a - 1 / 2) * lam * (1 / B) + csR (1 / (a + B)) (1 / B))) by ring]
    refine s1.trans ((add_le_add g2 g1).trans (le_of_eq (by ring)))

end Mathri.Special.BetaincReg.F32
