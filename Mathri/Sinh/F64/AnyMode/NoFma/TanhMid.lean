/-
The path of `Mathri.Sinh.thNf` on `1/32 ≤ a < 20` (`thNf_mid`).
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

private theorem thNf_width (m : Mode) {y th fl : Binary64} {sb : BitVec 64} (fth : Fin64 th)
    (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (npos : ¬ wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat) :
    val th * (9 / 2 ^ 64) * (1 - 1 / 2 ^ 50) ≤ val (expArmNf m y th fl sb).2.2.1 ∧
      val (expArmNf m y th fl sb).2.2.1 ≤ 10 * val th / 2 ^ 64 := by
  set W := (expArmNf m y th fl sb).2.2.1 with hW
  set mm := powW (-(armK sb)) with hmmd
  have big4 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) th_big
  have rnd : ∀ z : ℝ, |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000 :=
    fun z => rndM (m := m) rfl le_rfl
  obtain ⟨fF, vF⟩ := th_word (w := wFlr) (q := 1 / 2 ^ 100) (by decide +kernel)
  obtain ⟨fW, vW⟩ := th_word (w := wWid) (q := 9 / 2 ^ 64) (by decide +kernel)
  push_cast at vF vW
  have eAA : armAA y th mm = th := by
    unfold armAA
    exact ite_eq_right npos
  have eW : W = ExecFloat.Binary.add (ExecFloat.Binary.mul th (d64 wWid) m)
      (ExecFloat.Binary.mul (armAA y th mm) (d64 wFlr) m) m := rfl
  rw [eAA] at eW
  have pz : |val th * val (d64 wFlr)| = val th / 2 ^ 100 := by
    rw [vF, abs_of_nonneg (mul_nonneg (le_trans zero_le_one h1) (by positivity))]; ring
  obtain ⟨fc, vc⟩ := mulM_spec m fth fF (by
    rw [pz]; refine le_trans ?_ big4; linarith only [h2])
  have c0 : 0 ≤ val (ExecFloat.Binary.mul th (d64 wFlr) m) := by
    rw [vc]
    refine le_of_eq_of_le (roundAtM_of_onGrid m onGrid_zero).symm (Model.roundAt_mono fmt ?_ m)
    rw [vF]; exact mul_nonneg (le_trans zero_le_one h1) (by positivity)
  have c1 : val (ExecFloat.Binary.mul th (d64 wFlr) m) ≤ 1 / 2 ^ 98 := by
    have h := rnd (val th * val (d64 wFlr))
    rw [← vc, pz] at h
    have := abs_le_of_sub h
    rw [pz] at this
    refine (le_abs_self _).trans (this.trans ?_)
    linarith only [h2, h1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 101 by norm_num]
  set c := ExecFloat.Binary.mul th (d64 wFlr) m with hc
  have pw : |val th * val (d64 wWid)| = val th * (9 / 2 ^ 64) := by
    rw [vW, abs_of_nonneg (mul_nonneg (le_trans zero_le_one h1) (by positivity))]
  obtain ⟨fc1, vc1⟩ := mulM_spec m fth fW (by
    rw [pw]; refine le_trans ?_ big4; linarith only [h2])
  have e1 := rnd (val th * val (d64 wWid))
  rw [← vc1, pw, vW] at e1
  set c1' := ExecFloat.Binary.mul th (d64 wWid) m with hc1
  have e1' := abs_le.1 e1
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  have s1 : 0 ≤ val c1' + val c := by
    linarith only [e1'.1, h1, c0, tiny]
  obtain ⟨-, vw⟩ := addM_spec m fc1 fc (by
    rw [abs_of_nonneg s1]; refine le_trans ?_ big4
    linarith only [e1'.2, h2, c1, tiny, show (1 : ℝ) / 2 ^ 98 ≤ 1 by norm_num])
  have e := rnd (val c1' + val c)
  rw [← vw, ← eW, abs_of_nonneg s1] at e
  have e' := abs_le.1 e
  constructor
  · linarith only [e'.1, e1'.1, c0, c1, h1, tiny]
  · linarith only [e'.2, e1'.2, c1, h1, h2, tiny]

/-- The path of the kernel of `thNf`, on `y = 2a`, with the end `Z`. -/
noncomputable def thMidW {α : Type} (m : Mode) (y : Binary64)
    (Z : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → α) : α :=
  let r := acKerNf m y
  let p := expArmNf m y r.1 r.2.1 r.2.2
  let mm := powW (-(armK r.2.2))
  let ch := ExecFloat.Binary.add r.1 mm m
  let cl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub mm (ExecFloat.Binary.sub ch r.1 m) m) r.2.1 m
  Z p.1 p.2.1 ch cl p.2.2.1

theorem thMidW_rule {α : Type} {Z : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 → α}
    {P : α → Prop} (m : Mode) {x y : Binary64} {σ a : ℝ} (fy : Fin64 y)
    (vy : val y = 2 * a) (a0 : 1 / 32 ≤ a) (a1 : a < 20)
    (htanh : Real.tanh (val x) = σ * Real.tanh a) (HZ : ThRule Z (Real.tanh (val x)) σ P) :
    P (thMidW m y Z) := by
  have Xlo : 1 / 16 ≤ val y := by rw [vy]; linarith only [a0]
  have Xhi : |val y| < 708 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) Xlo), vy]; linarith only [a1]
  obtain ⟨ie, hie1, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := acKerNf_spec m fy Xhi
  set th := (acKerNf m y).1 with hth
  set fl := (acKerNf m y).2.1 with hfld
  set sb := (acKerNf m y).2.2 with hsb
  set T := Real.exp (val y) with hTd
  have hT : T * 2 ^ (-ie) = (2 : ℝ) ^ (val y / Real.log 2 - ie) := by
    rw [hTd, Mathri.Real.exp_eq_two_rpow, sub_eq_add_neg, Mathri.Real.two_rpow_add,
      ← Real.rpow_intCast]
    norm_num
  have e16 : 17 / 16 ≤ Real.exp (1 / 16) := by
    have := Real.add_one_le_exp (1 / 16 : ℝ); linarith only [this]
  have T16 : 17 / 16 ≤ T := e16.trans (Real.exp_le_exp.2 Xlo)
  have h2' : |val th + val fl - T * 2 ^ (-ie)| ≤ 13 * val th / 2 ^ 65 := by
    rw [hT]; exact hv
  have h2'' : |val th + val fl - T * 2 ^ (-ie)| ≤ 27 * val th / 2 ^ 66 := by
    linarith only [h2', h1]
  have vy0 : 0 ≤ val y := le_trans (by norm_num) Xlo
  have npos : ¬ wSignM.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat := by
    have hw := toNatBits_lt64 y
    have s2 := (val_word_sign y fy).2.1
    rw [show wSignM.toNat = 2 ^ 63 - 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    intro h
    have := s2 (by omega)
    linarith only [this, Xlo]
  obtain ⟨δ, H⟩ := expArmNf_spec m (x := y) (T := T) hie1 hie2 hsc fth ffl h1 h2 hfl h2''
    (le_trans (by norm_num) T16) (fun h => absurd h npos)
    (fun _ => le_trans (by norm_num) T16)
  -- `T·2^-ie` and `2^-ie`
  have hz := two_zpow_pos (-ie)
  set T2 := T * 2 ^ (-ie) with hT2
  have t := abs_le.1 h2'
  have f := abs_le.1 hfl
  have T2u : T2 ≤ 201 / 100 := by linarith only [t.1, f.2, h2, h1]
  have T2l : 99 / 100 ≤ T2 := by linarith only [t.2, f.1, h1, h2]
  have ie0 : 0 ≤ ie := by
    by_contra h
    have hm2 : (2 : ℝ) ≤ 2 ^ (-ie) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ -ie by omega)
      simpa using this
    have := mul_le_mul T16 hm2 (by norm_num) (le_trans (by norm_num) T16)
    rw [← hT2] at this
    linarith only [this, T2u]
  have hsc' : -(armK sb) = BitVec.ofInt 64 (-ie * 2 ^ 52) := by
    rw [show armK sb = BitVec.ofInt 64 (ie * 2 ^ 52) from hsc, neg_mul, BitVec.ofInt_neg]
  obtain ⟨fm, vm⟩ := powW_spec hsc' (by omega) (by omega)
  set mm := powW (-(armK sb)) with hmmd
  have mm0 : 0 < val mm := by rw [vm]; exact hz
  have mm1 : val mm ≤ 1 := by
    rw [vm]
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -ie ≤ 0 by omega)
    simpa using this
  set V := (T - 1) * 2 ^ (-ie) with hVd
  have hV : V = T2 - val mm := by rw [hVd, hT2, vm]; ring
  have V0 : 0 ≤ V := mul_nonneg (by linarith only [T16]) hz.le
  obtain ⟨fs, fsl, fw, -, -, -, -, -, -, l_le, -, V_ge, -, err, fix_err, zw_err⟩ := H
  rw [abs_of_nonneg V0] at V_ge fix_err
  set p := expArmNf m y th fl sb with hp
  set s := p.1 with hs
  set l := p.2.1 with hl
  set W := p.2.2.1 with hW
  have δW : δ ≤ val W := by
    have a : 0 ≤ (|val l| + val W) / 2 ^ 52 + 1 / 2 ^ 1000 := by
      have : 0 ≤ val W := by
        have h0 := (abs_nonneg _).trans err
        have h3 := abs_nonneg (val l)
        by_contra h
        linarith only [zw_err, h0, h3, h, show (0 : ℝ) < 1 / 2 ^ 1000 by positivity]
      exact add_nonneg (div_nonneg (add_nonneg (abs_nonneg _) this) (by positivity))
        (by positivity)
    linarith only [zw_err, a]
  -- the width
  have big4 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) th_big
  have rnd : ∀ z : ℝ, |Model.roundAt fmt z m - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000 :=
    fun z => rndM (m := m) rfl le_rfl
  have Wb : val th * (9 / 2 ^ 64) * (1 - 1 / 2 ^ 50) ≤ val W ∧ val W ≤ 10 * val th / 2 ^ 64 :=
    thNf_width m fth h1 h2 npos
  -- the quotient's two sums
  obtain ⟨fch, vch⟩ := addM_spec m fth fm (by
    refine le_trans ?_ big4
    rw [abs_le]; constructor <;> linarith only [h1, h2, mm0, mm1])
  set ch := ExecFloat.Binary.add th mm m with hch
  have ech := rnd (val th + val mm)
  rw [← vch, abs_of_pos (by linarith only [h1, mm0] : 0 < val th + val mm)] at ech
  have chb : |val ch - (val th + val mm)| ≤ 1 / 2 ^ 50 :=
    ech.trans (by
      linarith only [h2, mm1,
        show (3 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 50 by norm_num])
  have chb' := abs_le.1 chb
  have ch1 : 3 / 4 ≤ val ch := by
    linarith only [chb'.1, h1, mm0, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 4 by norm_num]
  have ch2 : val ch ≤ 4 := by
    linarith only [chb'.2, h2, mm1, show (1 : ℝ) / 2 ^ 50 ≤ 1 by norm_num]
  have gd : OnGrid (val ch - val th) := by
    have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val th := by
      refine le_trans ?_ h1
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1000 : ℤ) ≤ 0 by norm_num)
      simpa using this
    have ha : |val th| = val th := abs_of_nonneg (le_trans zero_le_one h1)
    have := onGrid_neg (f2s_first_onGrid m (onGrid_val fth) (onGrid_val fm)
      (by rw [ha, abs_of_pos mm0]; exact mm1.trans h1) (by rw [ha]; exact h1000))
    rw [neg_sub] at this
    rwa [vch]
  obtain ⟨fd, vd⟩ := subM_exact m fch fth (by
    refine le_trans ?_ big4
    rw [abs_le]; constructor <;> linarith only [ch1, ch2, h1, h2]) gd
  set d := ExecFloat.Binary.sub ch th m with hdd
  have esd : val mm - val d = val th + val mm - val ch := by rw [vd]; ring
  have bsd : |val mm - val d| ≤ 1 / 2 ^ 50 := by rw [esd, abs_sub_comm]; exact chb
  obtain ⟨fe, ve⟩ := subM_spec m fm fd (bsd.trans (le_trans (by norm_num) big4))
  set e := ExecFloat.Binary.sub mm d m with he
  have ee := rndM ve bsd
  have ee' : |val e - (val mm - val d)| ≤ 1 / 2 ^ 101 := ee.trans (by norm_num)
  have eb : |val e| ≤ 1 / 2 ^ 49 := by
    have := abs_le_of_sub ee'
    linarith only [this, bsd, show (1 : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 50 by norm_num]
  have flb : |val fl| ≤ 1 / 2 ^ 11 := hfl.trans (by linarith only [h2])
  have hel : |val e + val fl| ≤ |val fl| + 1 / 2 ^ 49 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [eb]
  obtain ⟨fcl, vcl⟩ := addM_spec m fe ffl (hel.trans (le_trans (by
    linarith only [flb, show (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 11 ≤ 1 by norm_num]) big4))
  set cl := ExecFloat.Binary.add e fl m with hcl
  have ecl := rndM vcl hel
  have ecl' : |val cl - (val e + val fl)| ≤ val th / 2 ^ 64 + 1 / 2 ^ 100 := by
    refine ecl.trans ?_
    have h3 : |val fl| / 2 ^ 52 ≤ val th / 2 ^ 64 := by
      have := div_le_div_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ 2 ^ 52)
      exact this.trans (le_of_eq (by ring))
    have : (1 : ℝ) / 2 ^ 49 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    rw [add_div]
    linarith only [this, h3]
  have CV : |val ch + val cl - (val th + val mm + val fl)| ≤ val th / 2 ^ 64 + 1 / 2 ^ 99 := by
    have h : val ch + val cl - (val th + val mm + val fl) =
        (val cl - (val e + val fl)) + (val e - (val mm - val d)) := by rw [vd]; ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    linarith only [ecl', ee', show (1 : ℝ) / 2 ^ 101 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 99 by norm_num]
  have CF : |val ch + val cl - (T2 + val mm)| ≤ val W := by
    have h : val ch + val cl - (T2 + val mm) =
        (val ch + val cl - (val th + val mm + val fl)) + (val th + val fl - T2) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    have := Wb.1
    linarith only [CV, h2', this, h1, show (1 : ℝ) / 2 ^ 99 ≤ 1 / 2 ^ 80 by norm_num]
  have CF' : |val ch + val cl - (T2 + val mm)| ≤ (T2 + val mm) / 2 ^ 40 := by
    refine CF.trans (Wb.2.trans ?_)
    linarith only [T2l, mm0, h2, show (20 : ℝ) / 2 ^ 64 ≤ 1 / 2 / 2 ^ 40 by norm_num]
  have clb : |val cl| ≤ 1 / 2 ^ 11 + 1 / 2 ^ 20 := by
    have h := abs_le_of_sub ecl'
    linarith only [h, hel, flb, h2,
      show (2 : ℝ) / 2 ^ 64 + 1 / 2 ^ 100 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 20 by norm_num]
  have cl4 := abs_le.1 clb
  have chC : |val ch - (val ch + val cl)| ≤ (val ch + val cl) / 2 ^ 10 := by
    rw [sub_add_cancel_left, abs_neg]
    linarith only [clb, cl4.1, ch1]
  have lc : |val cl| ≤ |val ch| / 4 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) ch1)]
    linarith only [clb, ch1]
  have V12 : 1 / 2 ^ 60 ≤ V := le_trans (by norm_num) V_ge
  have SE : |val s + val l - V| ≤ val W := err.trans δW
  have SE' : |val s + val l - V| ≤ V / 2 ^ 40 :=
    err.trans (fix_err.trans (by linarith only [V0]))
  have htx : Real.tanh (val x) = σ * (V / (T2 + val mm)) := by
    rw [htanh, tanh_expm1, ← vy, ← hTd, hVd, hT2, vm,
      show T * (2 : ℝ) ^ (-ie) + 2 ^ (-ie) = (T + 1) * 2 ^ (-ie) by ring,
      mul_div_mul_right _ _ hz.ne']
  have key2 : thMidW m y Z = Z s l ch cl W := rfl
  rw [key2]
  have W20 : val W ≤ 20 / 2 ^ 64 := Wb.2.trans (by linarith only [h2])
  have V18 : 1 / 18 ≤ V := by
    rcases ie0.lt_or_eq with h | h
    · have hm2 : val mm ≤ 1 / 2 := by
        rw [vm]
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show -ie ≤ -1 by omega)
        simpa using this
      linarith only [hV, T2l, hm2]
    · have e1 : V = T - 1 := by rw [hVd, ← h]; simp
      linarith only [e1, T16]
  refine HZ fs fsl fch fcl fw htx V12 (by linarith only [hV, mm0])
    (by linarith only [T2l, mm0]) (by linarith only [T2u, mm1]) SE SE'
    (CF.trans (le_add_of_nonneg_right (by positivity))) CF' chC l_le lc
    (le_trans (by
      have : (1 : ℝ) / 2 ^ 130 ≤ 1 * (9 / 2 ^ 64) * (1 - 1 / 2 ^ 50) := by norm_num
      exact this.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num))) Wb.1)
    (W20.trans (by norm_num)) (SE.trans (W20.trans ?_)) (CF.trans (W20.trans ?_))
  · exact le_trans (by norm_num : (20 : ℝ) / 2 ^ 64 ≤ 1 / 18 / 2 ^ 55)
      (div_le_div_of_nonneg_right V18 (by positivity))
  · exact le_trans (by norm_num : (20 : ℝ) / 2 ^ 64 ≤ 1 / 2 / 2 ^ 58)
      (div_le_div_of_nonneg_right (by linarith only [T2l, mm0]) (by positivity))

theorem thNf_mid (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (cr : Bool) {x y : Binary64} {sg : BitVec 64} {σ a : ℝ}
    (fy : Fin64 y) (vy : val y = 2 * a) (a0 : 1 / 32 ≤ a) (a1 : a < 20)
    (hσ : |σ| = 1) (sgn : ∀ z : Binary64, Fin64 z → Fin64 (thSign sg z) ∧
      val (thSign sg z) = σ * val z)
    (htanh : Real.tanh (val x) = σ * Real.tanh a) :
    EndOK m cr (Real.tanh (val x)) (thNfMid m cr sg y) :=
  thMidW_rule (Z := thNfEnd m cr sg) m fy vy a0 a1 htanh (thNfEnd_rule hm cr hσ sgn)

end Mathri.Sinh
