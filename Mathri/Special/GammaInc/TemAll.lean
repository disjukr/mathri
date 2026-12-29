/-
**Temme's path on one cell**, from the arguments to the result: `temAll`, with the exponent's pair `E` (shared by all paths), the polynomial
`S` of a certificate (`TemCert`) and `1/√a`.
-/
module

public import Mathri.Special.GammaInc.Tem
public import Mathri.Special.GammaInc.TemKer
public import Mathri.Special.GammaInc.YArg
public import Mathri.Special.GammaInc.GPair
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Cheb

set_option exponentiation.threshold 2000

/-- A cell of the program: the polynomial and the substitutions. -/
structure TemProg where
  os : Bool → List SL.Op
  co : List ℕ
  i : Bool → ℕ
  j : Bool → ℕ
  σ : Binary64
  τ : Binary64
  k : Binary64

/-- The two words of `S`. -/
def TemProg.S (T : TemProg) (b : Bool) (a ia x : Binary64) : Binary64 × Binary64 :=
  let r := SL.run (T.os b) ([sArg b T.σ T.τ ia, yArg a x T.k] ++ T.co.map SL.word)
  (r.getD (T.i b) (SL.word 0), r.getD (T.j b) (SL.word 0))

def temAll (b : Bool) (K : Ker64) (T : TemProg) (sg a ia x E El : Binary64) : Binary64 :=
  let S := T.S b a ia x
  let g := gPair b a ia (ExecFloat.Binary.sqrt a)
  temPQ b K sg E El S.1 S.2 g.1 g.2

/-- What a cell needs for an argument `a`: the constants, `s` in the certificate's variable `t`, and certificates for `x ≤ a`, `x ≤ 3.01a` and
`x ≤ 4a`. -/
structure TemProg.At (T : TemProg) (C : AC) (B : Sb) (Yl Ym Yf f hl hm hf u : ℕ) (a t : ℝ) : Prop where
  certL : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yl 25 hl u
  certM : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Ym (13 + f) hm u
  certF : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yf (6 + f) hf u
  fσ : Fin64 T.σ
  fτ : Fin64 T.τ
  fk : YK T.k f
  ht : |t| ≤ 2
  s4 : |val T.σ / a| ≤ 4
  s1 : |val T.σ / a + val T.τ| ≤ 1
  hs : (B.A + B.B * t) / B.E = val T.σ / a + val T.τ

theorem ee_split {a l X : ℝ} (a0 : 0 < a) : ee a l * X = Real.exp (-(a * phi l)) * (X / √(2 * Real.pi) * (1 / √a)) := by
  have := Real.pi_pos
  unfold ee; rw [Real.sqrt_mul (by positivity)]; field_simp

variable {T : TemProg} {C : AC} {B : Sb} {Yl Ym Yf f hl hm hf u : ℕ} {t : ℝ}

/-- **`P` for `x ≤ a`, and `Q`**, within 8 ulp, from what the cell's certificate says of Temme's form. -/
theorem temAll_left (b : Bool) {K : Ker64} (hK : ChKerGood K) {sg a ia x E El : Binary64} (H : T.At C B Yl Ym Yf f hl hm hf u (val a) t)
    (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg) (hs : val sg = -1) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 4 ≤ val x) (x2 : val x ≤ val a) (hu : u ≤ 1784) (hh : hl ≤ 6900)
    (hz : |wz C.α C.β C.N (val x / val a)| ≤ 2) (hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k))
    (y1 : |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Yl)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 745)
    (hT : |erfc √(val a * phi (val x / val a)) / 2 - ee (val a) (val x / val a) * C.S t (val x / val a) - igamma (val a) (val x)| ≤ 1 / 2 ^ 60 * igamma (val a) (val x)) :
    Close64 (temAll b K T sg a ia x E El) (igamma (val a) (val x)) 3 ∧ Close64 (comp (temAll b K T sg a ia x E El)) (igammac (val a) (val x)) 3 := by
  have a0 : 0 < val a := by linarith only [a1]
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  obtain ⟨f2, e2, g2⟩ := yArg_left fa fx H.fk a1 a2 x1 x2
  obtain ⟨U, hU, U1, U2, hS⟩ := (H.certL b).near H.ht hz f1 f2 (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) (by rw [hy]; exact y1) (by rw [hy]; exact e2) g2
  have hg := gPair_near b fa fi a1 a2 hi
  have ex : val x = val a * (val x / val a) := by field_simp
  have es : ee (val a) (val x / val a) * C.S t (val x / val a) = -(Real.exp (-(val a * phi (val x / val a))) * (U * (1 / √(val a)))) := by
    rw [ee_split a0, hU]; ring
  rw [es, sub_neg_eq_add] at hT
  have hu' : (u : ℝ) ≤ 1784 := by exact_mod_cast hu
  have hh' : (hl : ℝ) ≤ 6900 := by exact_mod_cast hh
  have := temPQ_left b hK (l := val x / val a) fs hs a1 a2 (div_pos (by linarith only [x1, a0]) a0) ((div_le_one a0).2 x2) HE hW hE hS (by positivity)
    (by linarith only [hh']) U1 (by linarith only [U2, hu']) hg (by rw [← ex]; exact hT)
  rw [← ex] at this; exact this

/-- **`Q` for `x ≥ a`, and `P`**. -/
theorem temAll_right (b : Bool) {K : Ker64} (hK : ChKerGood K) {sg a ia x E El : Binary64} (H : T.At C B Yl Ym Yf f hl hm hf u (val a) t)
    (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg) (hs : val sg = 1) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a ≤ val x) (x2 : val x ≤ 4 * val a) (hu : u ≤ 1784) (hh : hm ≤ 5500) (hh2 : hf ≤ 5500)
    (hz : |wz C.α C.β C.N (val x / val a)| ≤ 2) (hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k))
    (y1 : val x / val a ≤ 301 / 100 → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Ym) (y2 : 301 / 100 ≤ val x / val a → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Yf)
    (hB : ∀ U, U ≤ (u : ℝ) / 10000 → (val x / val a ≤ 301 / 100 → Budget (val a) (val x / val a) U (hm / 10000)) ∧
      (301 / 100 ≤ val x / val a → Budget (val a) (val x / val a) U (hf / 10000)))
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 745)
    (hT : |erfc √(val a * phi (val x / val a)) / 2 + ee (val a) (val x / val a) * C.S t (val x / val a) - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * igammac (val a) (val x)) :
    Close64 (temAll b K T sg a ia x E El) (igammac (val a) (val x)) 3 ∧ Close64 (comp (temAll b K T sg a ia x E El)) (igamma (val a) (val x)) 3 := by
  have a0 : 0 < val a := by linarith only [a1]
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  have hu' : (u : ℝ) ≤ 1784 := by exact_mod_cast hu
  have l1 : 1 ≤ val x / val a := (one_le_div a0).2 x1
  have l4 : val x / val a ≤ 4 := (div_le_iff₀ a0).2 x2
  obtain ⟨U, η, hU, U1, U2, η0, η1, hS, hB⟩ : ∃ U η : ℝ, U = -(C.S t (val x / val a) / √(2 * Real.pi)) ∧ 87 / 1000 ≤ U ∧ U ≤ u / 10000 ∧ 0 ≤ η ∧ η ≤ 55 / 100 ∧
      PNear (T.S b a ia x).1 (T.S b a ia x).2 (-U) (η / 2 ^ 53) ∧ Budget (val a) (val x / val a) U η := by
    rcases le_total (val x / val a) (301 / 100) with h | h
    · obtain ⟨f2, e2, g2⟩ := yArg_mid fa fx H.fk a1 a2 x1 ((div_le_iff₀ a0).1 h)
      obtain ⟨U, hU, U1, U2, hS⟩ := (H.certM b).near H.ht hz f1 f2 (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) (by rw [hy]; exact y1 h)
        (by rw [hy]; exact e2) g2
      have hh' : (hm : ℝ) ≤ 5500 := by exact_mod_cast hh
      exact ⟨U, hm / 10000, hU, U1, U2, by positivity, by linarith only [hh'], hS, (hB U U2).1 h⟩
    · obtain ⟨f2, e2, g2⟩ := yArg_far fa fx H.fk a1 a2 ((le_div_iff₀ a0).1 h) x2
      obtain ⟨U, hU, U1, U2, hS⟩ := (H.certF b).near H.ht hz f1 f2 (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) (by rw [hy]; exact y2 h)
        (by rw [hy]; exact e2) g2
      have hh' : (hf : ℝ) ≤ 5500 := by exact_mod_cast hh2
      exact ⟨U, hf / 10000, hU, U1, U2, by positivity, by linarith only [hh'], hS, (hB U U2).2 h⟩
  have hg := gPair_near b fa fi a1 a2 hi
  have ex : val x = val a * (val x / val a) := by field_simp
  have es : ee (val a) (val x / val a) * C.S t (val x / val a) = -(Real.exp (-(val a * phi (val x / val a))) * (U * (1 / √(val a)))) := by
    rw [ee_split a0, hU]; ring
  rw [es, ← sub_eq_add_neg] at hT
  have := temPQ_right b hK (l := val x / val a) fs hs a1 a2 l1 l4 HE hW hE hS η0 η1 U1 (by linarith only [U2, hu']) hB hg (by rw [← ex]; exact hT)
  rw [← ex] at this; exact this

end Mathri.Special.GammaInc
