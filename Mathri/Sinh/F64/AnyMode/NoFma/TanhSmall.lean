/-
The path of `Mathri.Sinh.thNf` on `2^-27 ≤ a ≤ 1/32` (`thNf_small`).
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
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhEnd

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (zwF zw_spec isRound_fin PolyOK polyNf_spec polyD ArmOK expArmNf_spec
  polyArmNf expArmNf armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)

set_option exponentiation.threshold 2000

/-- The path of small `a` of `thNf`, on `y = 2a`, with the end `Z`. -/
noncomputable def thSmallW {α : Type} (m : Mode) (y : Binary64)
    (Z : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → α) : α :=
  let p := polyArmNf m y
  let ch := ExecFloat.Binary.add (d64 wTh2) p.1 m
  let cl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub p.1 (ExecFloat.Binary.sub ch (d64 wTh2) m) m) p.2.1 m
  Z p.1 p.2.1 ch cl p.2.2

theorem thSmallW_rule {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → α}
    {P : α → Prop} (m : Mode) {x y : Binary64} {σ a : ℝ} (fy : Fin64 y)
    (vy : val y = 2 * a) (a0 : 1 / 2 ^ 27 ≤ a) (a1 : a ≤ 1 / 32)
    (htanh : Real.tanh (val x) = σ * Real.tanh a) (HZ : ThRule Z (Real.tanh (val x)) σ P) :
    P (thSmallW m y Z) := by
  set X := val y with hX
  have X0 : 0 < X := by rw [vy]; linarith only [a0]
  have aX : |X| = X := abs_of_pos X0
  have Xlo : 1 / 2 ^ 26 ≤ X := by rw [vy]; linarith only [a0]
  have Xhi : X ≤ 1 / 16 := by rw [vy]; linarith only [a1]
  have H := polyNf_spec m fy (by rw [← hX, aX]; exact le_trans (by norm_num) Xlo)
    (by rw [← hX, aX]; exact Xhi)
  rw [← hX] at H
  obtain ⟨fs, fl, fw, s_ge, s_le, l_le, l_le', w_le, w_ge, -, err, fix_err, zw_err⟩ := H
  rw [aX] at s_ge l_le' w_ge err fix_err zw_err
  set E := Real.exp X - 1 with hEd
  have EX : X ≤ E := by
    have := Real.add_one_le_exp X; rw [hEd]; linarith only [this]
  have E1 : E ≤ 7 / 100 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := X) (by rw [aX]; linarith only [Xhi])
    have h2 := (abs_le.1 h).2
    have h3 : X ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ X0.le Xhi 2
    rw [hEd]; linarith only [h2, h3, Xhi]
  have E0 : 0 < E := lt_of_lt_of_le X0 EX
  set s := (polyArmNf m y).1 with hs
  set l := (polyArmNf m y).2.1 with hl
  set W := (polyArmNf m y).2.2 with hW
  obtain ⟨f2, v2⟩ := th_word (w := wTh2) (q := 2) (by decide +kernel)
  push_cast at v2
  have s1 := abs_le.1 s_le
  have l1 : |val l| ≤ 1 / 4 := l_le.trans (by linarith only [s_le])
  have l2 := abs_le.1 l1
  have hsl : |val (d64 wTh2) + val s| ≤ 4 := by
    rw [v2, abs_le]; constructor <;> linarith only [s1.1, s1.2]
  have big4 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) th_big
  obtain ⟨fch, vch⟩ := addM_spec m f2 fs (hsl.trans big4)
  set ch := ExecFloat.Binary.add (d64 wTh2) s m with hch
  have ech := rndM vch le_rfl
  rw [v2] at ech hsl
  -- `s + l` is close to `E`, and `s` is small
  have sl := abs_le.1 err
  have pD : polyD X ≤ E / 2 ^ 50 := by
    refine fix_err.trans ?_
    rw [abs_of_pos E0]
    linarith only [E0]
  have l3 := abs_le.1 l_le
  have sabs : |val s| ≤ 2 / 10 := by
    have h1 : |val s + val l| ≤ 8 / 100 := by
      rw [abs_le]; constructor <;> linarith only [sl.1, sl.2, pD, E1, E0]
    have h2 := abs_sub (val s + val l) (val l)
    rw [add_sub_cancel_right] at h2
    linarith only [h1, h2, l_le]
  have s2 := abs_le.1 sabs
  have echb := abs_le.1 ech
  have hsl2 : |2 + val s| ≤ 22 / 10 := by
    rw [abs_le]; constructor <;> linarith only [s2.1, s2.2]
  have chb : |val ch - (2 + val s)| ≤ 1 / 2 ^ 50 := by
    refine ech.trans ?_
    linarith only [hsl2, show (22 : ℝ) / 10 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 50 by norm_num]
  have chb' := abs_le.1 chb
  have ch1 : 17 / 10 ≤ val ch := by
    linarith only [chb'.1, s2.1, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 100 by norm_num]
  have ch2 : val ch ≤ 23 / 10 := by
    linarith only [chb'.2, s2.2, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 100 by norm_num]
  -- the fast two-sum
  have st : Model.roundAt fmt (val ch - val (d64 wTh2)) m = val ch - val (d64 wTh2) := by
    refine roundAtM_of_onGrid m ?_
    rw [← sterbenz (onGrid_val fch) (onGrid_val f2) (by rw [v2]; linarith only [ch2])
      (by rw [v2]; linarith only [ch1])]
    exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := subM_spec m fch f2 (by
    rw [v2]
    refine le_trans ?_ big4
    rw [abs_le]; constructor <;> linarith only [ch1, ch2])
  rw [st, v2] at vd
  set d := ExecFloat.Binary.sub ch (d64 wTh2) m with hdd
  have esd : val s - val d = 2 + val s - val ch := by rw [vd]; ring
  have bsd : |val s - val d| ≤ 1 / 2 ^ 50 := by rw [esd, abs_sub_comm]; exact chb
  obtain ⟨fe, ve⟩ := subM_spec m fs fd (bsd.trans (le_trans (by norm_num) big4))
  set e := ExecFloat.Binary.sub s d m with he
  have ee := rndM ve bsd
  have ee' : |val e - (val s - val d)| ≤ 1 / 2 ^ 101 :=
    ee.trans (by norm_num)
  have eb : |val e| ≤ 1 / 2 ^ 49 := by
    have := abs_le_of_sub ee'
    linarith only [this, bsd, show (1 : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 50 by norm_num]
  have hel : |val e + val l| ≤ |val l| + 1 / 2 ^ 49 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [eb]
  obtain ⟨fcl, vcl⟩ := addM_spec m fe fl (hel.trans (le_trans (by
    linarith only [l1, show (1 : ℝ) / 2 ^ 49 ≤ 1 by norm_num]) big4))
  set cl := ExecFloat.Binary.add e l m with hcl
  have ecl := rndM vcl hel
  have ecl' : |val cl - (val e + val l)| ≤ |val l| / 2 ^ 52 + 1 / 2 ^ 100 := by
    refine ecl.trans (le_of_eq_of_le (by rw [add_div]) ?_)
    have : (1 : ℝ) / 2 ^ 49 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [this]
  have CV : |val ch + val cl - (2 + val s + val l)| ≤ |val l| / 2 ^ 52 + 1 / 2 ^ 99 := by
    have h : val ch + val cl - (2 + val s + val l) =
        (val cl - (val e + val l)) + (val e - (val s - val d)) := by rw [vd]; ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    linarith only [ecl', ee', show (1 : ℝ) / 2 ^ 101 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 99 by norm_num]
  -- the width
  have X3 : 0 ≤ X ^ 3 := by positivity
  have Wge : X ^ 3 * (2 - 1 / 2 ^ 40) / 2 ^ 52 + X * (8 - 1 / 2 ^ 40) / 2 ^ 104 ≤ val W := w_ge
  have key : polyD X + |val l| / 2 ^ 52 ≤ val W := by
    have h1 := div_le_div_of_nonneg_right l_le' (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have h2 : (1 : ℝ) / 2 ^ 190 ≤ X / 2 ^ 140 := by
      have := div_le_div_of_nonneg_right Xlo (by positivity : (0 : ℝ) ≤ 2 ^ 140)
      exact le_trans (by norm_num) this
    unfold polyD
    linarith only [h1, h2, Wge, X3, X0]
  have W0 : 1 / 2 ^ 130 ≤ val W := by
    have h1 : (1 : ℝ) / 2 ^ 130 ≤ 1 / 2 ^ 26 * (7 : ℝ) / 2 ^ 104 := by norm_num
    have h2 : 1 / 2 ^ 26 * (7 : ℝ) ≤ X * (8 - 1 / 2 ^ 40) :=
      mul_le_mul Xlo (by norm_num) (by norm_num) X0.le
    have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 104)
    have h4 : 0 ≤ X ^ 3 * (2 - 1 / 2 ^ 40) / 2 ^ 52 :=
      div_nonneg (mul_nonneg X3 (by norm_num)) (by positivity)
    linarith only [h1, h3, h4, Wge]
  have W1 : val W ≤ 1 := (le_abs_self _).trans (w_le.trans (by norm_num))
  have SE : |val s + val l - E| ≤ val W :=
    err.trans (le_trans (le_add_of_nonneg_right (by positivity)) key)
  have CF : |val ch + val cl - (E + 2)| ≤ val W + 1 / 2 ^ 90 := by
    have h : val ch + val cl - (E + 2) =
        (val ch + val cl - (2 + val s + val l)) + (val s + val l - E) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    linarith only [CV, err, key, show (1 : ℝ) / 2 ^ 99 ≤ 1 / 2 ^ 90 by norm_num]
  have CF' : |val ch + val cl - (E + 2)| ≤ (E + 2) / 2 ^ 40 := by
    have h : val ch + val cl - (E + 2) =
        (val ch + val cl - (2 + val s + val l)) + (val s + val l - E) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    have h2 : |val l| / 2 ^ 52 ≤ 1 / 2 ^ 54 := by
      have := div_le_div_of_nonneg_right l1 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
      exact this.trans (by norm_num)
    linarith only [CV, err, pD, E1, E0, h2,
      show (1 : ℝ) / 2 ^ 54 + 1 / 2 ^ 99 + 7 / 100 / 2 ^ 50 ≤ 2 / 2 ^ 40 by norm_num]
  have htx : Real.tanh (val x) = σ * (E / (E + 2)) := by
    rw [htanh, tanh_expm1, ← vy, hEd]
    congr 2
    ring
  have lX : |val l| ≤ 1 / 2 ^ 13 := by
    have h1 : X ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ X0.le Xhi 3
    linarith only [l_le', h1, Xhi, show (1 : ℝ) / 16 / 2 ^ 50 ≤ 1 / 2 ^ 20 by norm_num]
  have clb : |val cl| ≤ 1 / 2 ^ 12 := by
    have h := abs_le_of_sub ecl'
    have h2 : |val l| / 2 ^ 52 ≤ 1 / 2 ^ 60 := by
      have := div_le_div_of_nonneg_right lX (by positivity : (0 : ℝ) ≤ 2 ^ 52)
      exact this.trans (by norm_num)
    linarith only [h, h2, hel, lX,
      show (1 : ℝ) / 2 ^ 60 + 1 / 2 ^ 100 + 1 / 2 ^ 49 + 1 / 2 ^ 13 ≤ 1 / 2 ^ 12 by norm_num]
  have cl4 := abs_le.1 clb
  have chC : |val ch - (val ch + val cl)| ≤ (val ch + val cl) / 2 ^ 10 := by
    rw [sub_add_cancel_left, abs_neg]
    linarith only [clb, cl4.1, ch1]
  have lc : |val cl| ≤ |val ch| / 4 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) ch1)]
    linarith only [clb, ch1]
  have key2 : thSmallW m y Z = Z s l ch cl W := rfl
  rw [key2]
  -- the relative errors, for the faithful end
  have pE : polyD X ≤ E / 2 ^ 56 := by
    have h1 : X ^ 2 ≤ 1 / 256 := by
      have := pow_le_pow_left₀ X0.le Xhi 2; linarith only [this]
    have h2 : X ^ 3 ≤ X / 256 := by
      have := mul_le_mul_of_nonneg_left h1 X0.le
      linarith only [this, show X * X ^ 2 = X ^ 3 by ring]
    have h3 : (1 : ℝ) / 2 ^ 190 ≤ X / 2 ^ 140 := by
      have := div_le_div_of_nonneg_right Xlo (by positivity : (0 : ℝ) ≤ 2 ^ 140)
      exact le_trans (by norm_num) this
    unfold polyD
    linarith only [h2, h3, X0, EX]
  refine HZ fs fl fch fcl fw htx (le_trans (by norm_num) (Xlo.trans EX))
    (by linarith only []) (by linarith only [E0]) (by linarith only [E1]) SE
    (err.trans (pD.trans (by linarith only [E0]))) CF CF' chC l_le lc W0 W1
    (err.trans pE |>.trans (div_le_div_of_nonneg_left E0.le (by positivity) (by norm_num))) ?_
  have h : val ch + val cl - (E + 2) =
      (val ch + val cl - (2 + val s + val l)) + (val s + val l - E) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h2 : |val l| / 2 ^ 52 ≤ 1 / 2 ^ 64 := by
    have := div_le_div_of_nonneg_right lX (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    exact this.trans (by norm_num)
  linarith only [CV, err, pE, E1, E0, h2,
    show (1 : ℝ) / 2 ^ 64 + 1 / 2 ^ 99 + 7 / 100 / 2 ^ 56 ≤ 2 / 2 ^ 58 by norm_num]

theorem thNf_small (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (cr : Bool) {x y : Binary64} {sg : BitVec 64} {σ a : ℝ} (fy : Fin64 y)
    (vy : val y = 2 * a) (a0 : 1 / 2 ^ 27 ≤ a) (a1 : a ≤ 1 / 32)
    (hσ : |σ| = 1) (sgn : ∀ z : Binary64, Fin64 z → Fin64 (thSign sg z) ∧
      val (thSign sg z) = σ * val z)
    (htanh : Real.tanh (val x) = σ * Real.tanh a) :
    EndOK m cr (Real.tanh (val x)) (thNfSmall m cr sg y) :=
  thSmallW_rule (Z := thNfEnd m cr sg) m fy vy a0 a1 htanh (thNfEnd_rule hm cr hσ sgn)

end Mathri.Sinh
