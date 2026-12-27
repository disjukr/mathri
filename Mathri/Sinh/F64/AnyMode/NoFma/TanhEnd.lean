/-
The ends of `Mathri.Sinh.thNf`: the test (`Mathri.Sinh.th_endCR`) or `fixDD` (`th_endF`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.TanhFn
public import Mathri.F64.Mode
public import Mathri.F64.Directed
import Mathri.Sinh.F64.AnyMode.NoFma.TanhQuot
import Mathri.Sinh.F64.AnyMode.TanhCrEnd
import Mathri.Sinh.F64.AnyMode.TanhCrReal
import Mathri.Sinh.F64.AnyMode.TanhPath
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Real.Tanh
import Mathri.Real.HypTiny
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Poly
import Mathri.Expm1.F64.AnyMode.NoFma.Arm
import Mathri.Expm1.F64.AnyMode.Poly
import Mathri.Expm1.F64.AnyMode.Exp
import Mathri.Expm1.F64.AnyMode.Ends
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.CellSigned
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.TinyStep
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Sinh.F64.AnyMode.NoFma.TanhEndCR

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (zwF zw_spec isRound_fin PolyOK polyNf_spec polyD ArmOK expArmNf_spec
  polyArmNf expArmNf armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)

set_option exponentiation.threshold 2000

/-- What an end gives for `t`: rounded or NaN (`cr`), or faithful. -/
def EndOK (m : Mode) (cr : Bool) (t : ℝ) (r : Binary64) : Prop :=
  if cr then r = altNaN64 ∨ IsRound m t r else Fin64 r ∧ |val r - t| ≤ ulp t

/-! ## The faithful end -/

theorem th_endF {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {s l ch cl W x : Binary64} {sg : BitVec 64} {σ E F : ℝ}
    (fs : Fin64 s) (fl : Fin64 l) (fc : Fin64 ch) (fcl : Fin64 cl)
    (hσ : |σ| = 1) (sgn : ∀ y : Binary64, Fin64 y → Fin64 (thSign sg y) ∧
      val (thSign sg y) = σ * val y)
    (htanh : Real.tanh (val x) = σ * (E / F))
    (hE : 1 / 2 ^ 60 ≤ E) (hEF : E ≤ F) (hF : 99 / 100 ≤ F) (hF8 : F ≤ 4)
    (ls : |val l| ≤ |val s| / 4) (lc : |val cl| ≤ |val ch| / 4)
    (hs : |val s + val l - E| ≤ E / 2 ^ 55) (hc : |val ch + val cl - F| ≤ F / 2 ^ 58) :
    Fin64 (thNfEnd m false sg s l ch cl W) ∧
      |val (thNfEnd m false sg s l ch cl W) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  have E0 : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have F0 : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have h1 := abs_le.1 hs
  have h2 := abs_le.1 hc
  have S0 : 0 < val s + val l := by linarith only [h1.1, E0]
  have C0 : 0 < val ch + val cl := by linarith only [h2.1, F0]
  have C1 : 98 / 100 ≤ val ch + val cl := by linarith only [h2.1, hF]
  have C5 : val ch + val cl ≤ 5 := by linarith only [h2.2, hF8]
  obtain ⟨fq, ft, hqt, ht⟩ := qtNf_wide m fs fl fc fcl
    (by rw [abs_of_pos S0]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 70 ≤
      1 / 2 ^ 60 / 2) (by linarith only [h1.1, hE, E0]))
    (by rw [abs_of_pos S0]; linarith only [h1.2, hEF, hF8])
    (by rw [abs_of_pos C0]; exact le_trans (by norm_num) C1)
    (by rw [abs_of_pos C0]; linarith only [C5])
    ls lc
  have key : thNfEnd m false sg s l ch cl W =
      fixDD m (thSign sg (qtNf m s l ch cl).1) (thSign sg (qtNf m s l ch cl).2) := rfl
  rw [key]
  set p := qtNf m s l ch cl with hp
  set τ := E / F with hτ
  have τ0 : 0 < τ := div_pos E0 F0
  have τ1 : τ ≤ 1 := (div_le_one F0).2 hEF
  have τlo : 1 / 2 ^ 62 ≤ τ := by
    rw [hτ, le_div_iff₀ F0]; linarith only [hE, hF8]
  have eE : E = τ * F := (div_mul_cancel₀ E F0.ne').symm
  set r := (val s + val l) / (val ch + val cl) with hr
  have r0 : 0 < r := div_pos S0 C0
  rw [abs_of_pos r0] at hqt ht
  have rτ : |r - τ| ≤ τ * (1 / 2 ^ 55 + 1 / 2 ^ 57) := by
    have e : r - τ = ((val s + val l - E) - τ * (val ch + val cl - F)) / (val ch + val cl) := by
      rw [hr]; field_simp; rw [eE]; ring
    rw [e, abs_div, abs_of_pos C0, div_le_iff₀ C0]
    have a : |τ * (val ch + val cl - F)| ≤ τ * (F / 2 ^ 58) := by
      rw [abs_mul, abs_of_pos τ0]; exact mul_le_mul_of_nonneg_left hc τ0.le
    have b := abs_sub (val s + val l - E) (τ * (val ch + val cl - F))
    have s2 : |val s + val l - E| ≤ τ * F / 2 ^ 55 := eE ▸ hs
    have c : τ * F * (1 / 2 ^ 55 + 1 / 2 ^ 58) ≤ τ * (val ch + val cl) *
        (1 / 2 ^ 55 + 1 / 2 ^ 57) := by
      rw [mul_assoc τ F, mul_assoc τ (val ch + val cl)]
      refine mul_le_mul_of_nonneg_left ?_ τ0.le
      linarith only [h2.1, F0]
    have d : τ * F / 2 ^ 55 + τ * (F / 2 ^ 58) = τ * F * (1 / 2 ^ 55 + 1 / 2 ^ 58) := by ring
    have f : τ * (val ch + val cl) * (1 / 2 ^ 55 + 1 / 2 ^ 57) =
        τ * (1 / 2 ^ 55 + 1 / 2 ^ 57) * (val ch + val cl) := by ring
    linarith only [a, b, s2, c, d, f]
  have rτ' := abs_le.1 rτ
  have r1 : r ≤ 2 * τ := by linarith only [rτ'.2, τ0]
  have r2 : τ / 2 ≤ r := by linarith only [rτ'.1, τ0]
  have a := abs_le.1 hqt
  have b := abs_le.1 ht
  have q1 : r / 2 ≤ val p.1 := by linarith only [a.1, b.2, r0]
  have q2 : val p.1 ≤ 2 * r := by linarith only [a.2, b.1, r0]
  have q0 : 0 < val p.1 := by linarith only [q1, r0]
  obtain ⟨f1, v1⟩ := sgn p.1 fq
  obtain ⟨f2, v2⟩ := sgn p.2 ft
  have ab : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσ, one_mul]
  have av : |Real.tanh (val x)| = τ := by rw [htanh, ab, abs_of_pos τ0]
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 70 := by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have av1 : |val (thSign sg p.1)| = val p.1 := by rw [v1, ab, abs_of_pos q0]
  have av2 : |val (thSign sg p.2)| = |val p.2| := by rw [v2, ab]
  refine fixDD_faithful hm f1 f2 (by rw [av1]; exact h1000.trans (by
      linarith only [q1, r2, τlo, show (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 62 / 4 by norm_num]))
    (by rw [av1]; exact le_trans (by linarith only [q2, r1, τ1]) big)
    (by rw [av1, av2]; linarith only [ht, q1, r0])
    (by rw [av]; exact h1000.trans (le_trans (by norm_num) τlo)) ?_
  rw [av, v1, v2, htanh, ← mul_add, ← mul_sub, ab]
  have t := abs_sub_le (val p.1 + val p.2) r τ
  linarith only [t, hqt, rτ, r1, τ0]

/-- What an end `Z` of the quotient `(s + l)/(ch + cl) = E/F` with `W` for its error gives for `t = σ·E/F`. -/
def ThRule {α : Type} (Z : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → α) (t σ : ℝ)
    (P : α → Prop) : Prop :=
  ∀ ⦃s l ch cl W : Binary64⦄ ⦃E F : ℝ⦄, Fin64 s → Fin64 l → Fin64 ch → Fin64 cl → Fin64 W →
    t = σ * (E / F) → 1 / 2 ^ 60 ≤ E → E ≤ F → 99 / 100 ≤ F → F ≤ 4 →
    |val s + val l - E| ≤ val W → |val s + val l - E| ≤ E / 2 ^ 40 →
    |val ch + val cl - F| ≤ val W + 1 / 2 ^ 90 → |val ch + val cl - F| ≤ F / 2 ^ 40 →
    |val ch - (val ch + val cl)| ≤ (val ch + val cl) / 2 ^ 10 →
    |val l| ≤ |val s| / 4 → |val cl| ≤ |val ch| / 4 → 1 / 2 ^ 130 ≤ val W → val W ≤ 1 →
    |val s + val l - E| ≤ E / 2 ^ 55 → |val ch + val cl - F| ≤ F / 2 ^ 58 → P (Z s l ch cl W)

theorem thNfEnd_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (cr : Bool)
    {s l ch cl W x : Binary64} {sg : BitVec 64} {σ E F : ℝ}
    (fs : Fin64 s) (fl : Fin64 l) (fc : Fin64 ch) (fcl : Fin64 cl) (fW : Fin64 W)
    (hσ : |σ| = 1) (sgn : ∀ y : Binary64, Fin64 y → Fin64 (thSign sg y) ∧
      val (thSign sg y) = σ * val y)
    (htanh : Real.tanh (val x) = σ * (E / F))
    (hE : 1 / 2 ^ 60 ≤ E) (hEF : E ≤ F) (hF : 99 / 100 ≤ F) (hF8 : F ≤ 4)
    (hS : |val s + val l - E| ≤ val W) (hS' : |val s + val l - E| ≤ E / 2 ^ 40)
    (hC : |val ch + val cl - F| ≤ val W + 1 / 2 ^ 90)
    (hC' : |val ch + val cl - F| ≤ F / 2 ^ 40)
    (hch : |val ch - (val ch + val cl)| ≤ (val ch + val cl) / 2 ^ 10)
    (ls : |val l| ≤ |val s| / 4) (lc : |val cl| ≤ |val ch| / 4)
    (hW0 : 1 / 2 ^ 130 ≤ val W) (hW1 : val W ≤ 1)
    (hs : |val s + val l - E| ≤ E / 2 ^ 55) (hc : |val ch + val cl - F| ≤ F / 2 ^ 58) :
    EndOK m cr (Real.tanh (val x)) (thNfEnd m cr sg s l ch cl W) := by
  unfold EndOK
  cases cr
  · exact th_endF hm fs fl fc fcl hσ sgn htanh hE hEF hF hF8 ls lc hs hc
  · exact th_endCR m fs fl fc fcl fW hσ sgn htanh hE hEF hF hF8 hS hS' hC hC' hch ls lc hW0 hW1

theorem thNfEnd_rule {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (cr : Bool)
    {x : Binary64} {sg : BitVec 64} {σ : ℝ} (hσ : |σ| = 1)
    (sgn : ∀ y : Binary64, Fin64 y → Fin64 (thSign sg y) ∧ val (thSign sg y) = σ * val y) :
    ThRule (thNfEnd m cr sg) (Real.tanh (val x)) σ (EndOK m cr (Real.tanh (val x))) :=
  fun _ _ _ _ _ _ _ fs fl fc fcl fW htanh hE hEF hF hF8 hS hS' hC hC' hch ls lc hW0 hW1 hs hc =>
    thNfEnd_spec hm cr fs fl fc fcl fW hσ sgn htanh hE hEF hF hF8 hS hS' hC hC' hch ls lc hW0 hW1
      hs hc

end Mathri.Sinh
