/-
The rounding end of `Mathri.Sinh.thNf`: given the sums `s + l` and `ch + cl` and the width's `W`, the
quotient and its test return NaN or `tanh x` rounded in the mode (`th_endCR`).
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
import Mathri.Sinh.F64.AnyMode.NoFma.TanhReal

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec)
open Mathri.Expm1 (zwF zw_spec isRound_fin PolyOK polyNf_spec polyD ArmOK expArmNf_spec
  polyArmNf expArmNf armK powW powW_spec rndM wSignM wWid wFlr armAA wOneM)

set_option exponentiation.threshold 2000

/-- The quotient `(q, t)` of the two sums and the width of the test, given their errors. -/
theorem th_data (m : Mode) {s l ch cl W : Binary64} {E F : ℝ}
    (fs : Fin64 s) (fl : Fin64 l) (fc : Fin64 ch) (fcl : Fin64 cl) (fW : Fin64 W)
    (hE : 1 / 2 ^ 60 ≤ E) (hEF : E ≤ F) (hF : 99 / 100 ≤ F) (hF8 : F ≤ 4)
    (hS : |val s + val l - E| ≤ val W) (hS' : |val s + val l - E| ≤ E / 2 ^ 40)
    (hC : |val ch + val cl - F| ≤ val W + 1 / 2 ^ 90)
    (hC' : |val ch + val cl - F| ≤ F / 2 ^ 40)
    (hch : |val ch - (val ch + val cl)| ≤ (val ch + val cl) / 2 ^ 10)
    (ls : |val l| ≤ |val s| / 4) (lc : |val cl| ≤ |val ch| / 4)
    (hW0 : 1 / 2 ^ 130 ≤ val W) (hW1 : val W ≤ 1) :
    let q := (qtNf m s l ch cl).1
    let t := (qtNf m s l ch cl).2
    let w := thWidNf m W ch q
    let δ := val W * (1 + E / F) / (val ch + val cl) + val q / 2 ^ 88
    Fin64 q ∧ Fin64 t ∧ Fin64 w ∧ |val w| ≤ 8 ∧ |val q| ≤ 2 ∧ |val t| ≤ 1 ∧
      |val q + val t - E / F| ≤ δ ∧ δ + (|val t| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w ∧
      1 / 2 ^ 70 ≤ val q ∧ |val t| ≤ val q / 4 ∧ |val q + val t - E / F| ≤ val q / 8 := by
  have E0 : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have F0 : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have h1 := abs_le.1 hS'
  have h2 := abs_le.1 hC'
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
  set p := qtNf m s l ch cl with hp
  obtain ⟨fWw, vWw⟩ := th_word (w := wThW) (q := 9 / 8) (by decide +kernel)
  obtain ⟨fTF, vTF⟩ := th_word (w := wThF) (q := 1 / 2 ^ 80) (by decide +kernel)
  -- the roundings of the width, for `q` and `W` in range
  have rnd : ∀ z : ℝ, |Model.roundAt fmt z m - z| ≤
      1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
    intro z
    have := rndM (m := m) (r := Model.roundAt fmt z m) (z := z) rfl le_rfl
    refine this.trans (add_le_add (le_of_eq (by ring)) ?_)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `q` is small
  have qb : |val p.1| ≤ 8 := by
    have S8 : (val s + val l) / (val ch + val cl) ≤ 5 := by
      rw [div_le_iff₀ C0]
      linarith only [h1.2, hEF, hF8, C1, E0]
    have r0 : 0 < (val s + val l) / (val ch + val cl) := div_pos S0 C0
    rw [abs_of_pos r0] at hqt ht
    refine abs_le.2 ?_
    have a := abs_le.1 hqt
    have b := abs_le.1 ht
    constructor
    · linarith only [a.1, b.2, r0, S8]
    · linarith only [a.2, b.1, r0, S8]
  have hn : |val p.1 * val W + val W| ≤ 16 := by
    have : |val p.1 * val W| ≤ 8 * 1 := by
      rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hW0)]
      exact mul_le_mul qb hW1 (le_trans (by norm_num) hW0) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (le_trans (by norm_num) hW0)]
    linarith only [this, hW1]
  have hW2 : |val p.1 * val W| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hW0 : 0 ≤ val W)]
    exact (mul_le_mul qb hW1 (le_trans (by norm_num) hW0) (by norm_num)).trans (by norm_num)
  obtain ⟨fm1, vm1⟩ := mulM_spec m fq fW (hW2.trans (le_trans (by norm_num) th_big))
  have e1 := rnd (val p.1 * val W)
  rw [← vm1] at e1
  set m1 := ExecFloat.Binary.mul p.1 W m with hm1d
  have bm1 : |val m1 + val W| ≤ 20 := by
    have h1 := abs_le_of_sub e1
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (le_trans (by norm_num) hW0 : 0 ≤ val W)]
    linarith only [h1, hW2, hW1, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 by norm_num]
  obtain ⟨fp, vp⟩ := addM_spec m fm1 fW (bm1.trans (le_trans (by norm_num) th_big))
  have e2 := rnd (val m1 + val W)
  rw [← vp] at e2
  set pn := ExecFloat.Binary.add m1 W m with hpn
  have n0 : 0 ≤ val p.1 * val W + val W := by
    have q1p : 0 < val p.1 := by
      have h3 : 1 / 2 ^ 64 ≤ (val s + val l) / (val ch + val cl) := by
        rw [le_div_iff₀ C0]
        linarith only [h1.1, C5, hE, E0]
      have r0 : 0 < (val s + val l) / (val ch + val cl) := lt_of_lt_of_le (by positivity) h3
      rw [abs_of_pos r0] at hqt ht
      have a := abs_le.1 hqt
      have b := abs_le.1 ht
      linarith only [a.1, b.2, r0, h3]
    exact add_nonneg (mul_nonneg q1p.le (le_trans (by norm_num) hW0)) (le_trans (by norm_num) hW0)
  have ep : |val pn - (val p.1 * val W + val W)| ≤
      3 / 2 ^ 52 * |val p.1 * val W + val W| + 1 / 2 ^ 198 := by
    have tri := abs_sub_le (val pn) (val m1 + val W) (val p.1 * val W + val W)
    rw [show val m1 + val W - (val p.1 * val W + val W) = val m1 - val p.1 * val W by ring] at tri
    have h2 := abs_le_of_sub e1
    have h3 : |val p.1 * val W| = val p.1 * val W := by
      have h4 : 0 ≤ val p.1 * val W := by
        have h5 : 0 ≤ val p.1 := by
          by_contra h6
          have h7 : val p.1 * val W ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h6) (le_trans (by norm_num) hW0)
          have h8 : val p.1 * val W + val W < val W := by
            linarith only [mul_neg_of_neg_of_pos (lt_of_not_ge h6)
              (lt_of_lt_of_le (by norm_num) hW0 : 0 < val W)]
          have h9 : 1 / 2 ^ 64 ≤ (val s + val l) / (val ch + val cl) := by
            rw [le_div_iff₀ C0]
            linarith only [h1.1, C5, hE, E0]
          have r0 : 0 < (val s + val l) / (val ch + val cl) := lt_of_lt_of_le (by positivity) h9
          rw [abs_of_pos r0] at hqt ht
          have a := abs_le.1 hqt
          have b := abs_le.1 ht
          linarith only [a.1, b.2, r0, h9, lt_of_not_ge h6]
        exact mul_nonneg h5 (le_trans (by norm_num) hW0)
      exact abs_of_nonneg h4
    rw [h3] at h2 e1
    have h4 : |val m1 + val W| ≤
        (val p.1 * val W + val W) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (le_trans (by norm_num) hW0 : 0 ≤ val W)]
      linarith only [h2, h3, le_trans (by norm_num) hW0 |> fun h : 0 ≤ val W => h]
    rw [abs_of_nonneg n0]
    linarith only [tri, e2, e1, h3, h4, n0, hW0,
      show (0 : ℝ) ≤ val W from le_trans (by norm_num) hW0,
      show (1 : ℝ) / 2 ^ 199 * 2 ≤ 1 / 2 ^ 198 by norm_num]
  have hcv := abs_le.1 hch
  have ch0 : 97 / 100 ≤ val ch := by linarith only [hcv.1, C1, C5]
  have pb : |val pn| ≤ 17 := by
    have := abs_le_of_sub ep
    linarith only [this, hn, show (1 : ℝ) / 2 ^ 198 ≤ 1 / 2 by norm_num]
  have hdz : |val pn / val ch| ≤ 18 := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) ch0),
      div_le_iff₀ (lt_of_lt_of_le (by norm_num) ch0)]
    linarith only [pb, ch0]
  have q0 : 1 / 2 ^ 70 ≤ val p.1 := by
    have h3 : 1 / 2 ^ 64 ≤ (val s + val l) / (val ch + val cl) := by
      rw [le_div_iff₀ C0]
      linarith only [h1.1, C5, hE, E0]
    have r0 : 0 < (val s + val l) / (val ch + val cl) := lt_of_lt_of_le (by positivity) h3
    rw [abs_of_pos r0] at hqt ht
    have a := abs_le.1 hqt
    have b := abs_le.1 ht
    linarith only [a.1, b.2, r0, h3]
  have nlo : 1 / 2 ^ 131 ≤ val pn := by
    have hqW : 0 ≤ val p.1 * val W :=
      mul_nonneg (le_trans (by norm_num) q0) (le_trans (by norm_num) hW0)
    have a := abs_le.1 ep
    rw [abs_of_nonneg n0] at a
    linarith only [a.1, hqW, hW0]
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val pn / val ch| := by
    have h3 : 1 / 2 ^ 135 ≤ val pn / val ch := by
      rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) ch0)]
      have h4 := abs_le.1 hch
      linarith only [h4.2, C5, nlo]
    refine le_trans ?_ (h3.trans (le_abs_self _))
    rw [show (1 : ℝ) / 2 ^ 135 = 2 ^ (-135 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, ed⟩ := divM_relErr m fp fc (ne_of_gt (lt_of_lt_of_le (by norm_num) ch0)) hlo
    (hdz.trans (le_trans (by norm_num) th_big))
  rw [show 2 * u = 1 / 4503599627370496 by rw [u_eq]; norm_num] at ed
  set d := ExecFloat.Binary.div pn ch m with hd
  have gz : |val p.1 * val (d64 wThF)| ≤ 1 := by
    rw [vTF, abs_mul]
    refine (mul_le_mul_of_nonneg_right qb (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg (by positivity)]; norm_num
  obtain ⟨fg, vg⟩ := mulM_spec m fq fTF (gz.trans (le_trans (by norm_num) th_big))
  have eg := rnd (val p.1 * val (d64 wThF))
  rw [← vg] at eg
  rw [vTF] at eg
  set g := ExecFloat.Binary.mul p.1 (d64 wThF) m with hg
  have db : |val d| ≤ 19 := by
    have := abs_le_of_sub ed
    linarith only [this, hdz]
  have gb : |val g| ≤ 2 := by
    have := abs_le_of_sub eg
    rw [vTF] at gz
    push_cast at this gz
    linarith only [this, gz, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 by norm_num]
  have gb' : |val d * val (d64 wThW)| ≤ 24 := by
    rw [vWw]; push_cast
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    linarith only [db]
  obtain ⟨fm2, vm2⟩ := mulM_spec m fd fWw (gb'.trans (le_trans (by norm_num) th_big))
  have e3 := rnd (val d * val (d64 wThW))
  rw [← vm2] at e3
  rw [vWw] at e3 gb'
  set m2 := ExecFloat.Binary.mul d (d64 wThW) m with hm2d
  push_cast at e3 gb' eg
  have bm2 : |val m2 + val g| ≤ 30 := by
    have h1 := abs_le_of_sub e3
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, gb', gb, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 by norm_num]
  obtain ⟨fw, vw⟩ := addM_spec m fm2 fg (bm2.trans (le_trans (by norm_num) th_big))
  have e4 := rnd (val m2 + val g)
  rw [← vw] at e4
  set w := ExecFloat.Binary.add m2 g m with hw
  have d0 : 0 ≤ val d := by
    have h1 : 0 ≤ val pn / val ch :=
      div_nonneg (le_trans (by norm_num) nlo) (le_trans (by norm_num) ch0)
    have h2 := abs_le.1 ed
    rw [abs_of_nonneg h1] at h2
    linarith only [h2.1, h1]
  have g0 : 0 ≤ val g := by
    have h1 := abs_le.1 eg
    rw [abs_of_nonneg (mul_nonneg (le_trans (by norm_num) q0) (by positivity))] at h1
    linarith only [h1.1, q0]
  have dg : (1 : ℝ) / 2 ^ 152 ≤ val d * (9 / 8) + val g := by
    have h1 := abs_le.1 eg
    rw [abs_of_nonneg (mul_nonneg (le_trans (by norm_num) q0) (by positivity))] at h1
    have h2 : (1 : ℝ) / 2 ^ 70 * (1 / 2 ^ 80) ≤ val p.1 * (1 / 2 ^ 80) :=
      mul_le_mul_of_nonneg_right q0 (by positivity)
    linarith only [h1.1, h2, d0]
  have ew : |val w - (val d * (9 / 8) + val g)| ≤
      3 / 2 ^ 52 * |val d * (9 / 8) + val g| + 1 / 2 ^ 198 := by
    have s0 : 0 ≤ val d * (9 / 8) + val g := add_nonneg (mul_nonneg d0 (by norm_num)) g0
    have m0 : |val d * (9 / 8)| = val d * (9 / 8) := abs_of_nonneg (mul_nonneg d0 (by norm_num))
    rw [m0] at e3
    have h1 := abs_sub_le (val w) (val m2 + val g) (val d * (9 / 8) + val g)
    rw [show val m2 + val g - (val d * (9 / 8) + val g) = val m2 - val d * (9 / 8) by ring] at h1
    have h2 := abs_le_of_sub e3
    rw [m0] at h2
    have h4 : |val m2 + val g| ≤ (val d * (9 / 8) + val g) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 199 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg g0]
      linarith only [h2, g0]
    rw [abs_of_nonneg s0]
    linarith only [h1, e3, e4, h4, s0, d0, g0,
      show (1 : ℝ) / 2 ^ 152 ≤ val d * (9 / 8) + val g from dg,
      show (1 : ℝ) / 2 ^ 199 * 2 ≤ 1 / 2 ^ 198 by norm_num]
  obtain ⟨main, wb, qb2, tb, key⟩ := th_quotNf (S := val s + val l) (C := val ch + val cl)
    (E := E) (F := F) (W := val W) (ch := val ch) (q := val p.1) (t := val p.2) (p := val pn)
    (d := val d) (g := val g) (w := val w) hE hEF hF hF8 hS hS' hC hC' hch hqt ht ep ed eg ew
    hW0 hW1
  have F0' : 0 < F := F0
  have rτ : |(val s + val l) / (val ch + val cl) - E / F| ≤ E / F / 2 ^ 38 := by
    have τ0 : 0 < E / F := div_pos E0 F0
    have eE : E = E / F * F := (div_mul_cancel₀ E F0.ne').symm
    generalize E / F = τ at τ0 eE ⊢
    have e : (val s + val l) / (val ch + val cl) - τ =
        ((val s + val l - E) - τ * (val ch + val cl - F)) / (val ch + val cl) := by
      field_simp; rw [eE]; ring
    rw [e, abs_div, abs_of_pos C0, div_le_iff₀ C0]
    have a : |τ * (val ch + val cl - F)| ≤ τ * (F / 2 ^ 40) := by
      rw [abs_mul, abs_of_pos τ0]; exact mul_le_mul_of_nonneg_left hC' τ0.le
    have b := abs_sub (val s + val l - E) (τ * (val ch + val cl - F))
    have s2 : |val s + val l - E| ≤ τ * F / 2 ^ 40 := eE ▸ hS'
    have c := mul_le_mul_of_nonneg_left (show F * (2 / 2 ^ 40) ≤ (val ch + val cl) / 2 ^ 38 by
      linarith only [h2.1, F0]) τ0.le
    linarith only [a, b, s2, c]
  have r0 : 0 < (val s + val l) / (val ch + val cl) := div_pos S0 C0
  have τ0 : 0 < E / F := div_pos E0 F0
  rw [abs_of_pos r0] at hqt ht
  have a := abs_le.1 hqt
  have b := abs_le.1 ht
  have rτ' := abs_le.1 rτ
  have q2 : (val s + val l) / (val ch + val cl) / 2 ≤ val p.1 := by
    linarith only [a.1, b.2, r0]
  have rlo : E / F / 2 ≤ (val s + val l) / (val ch + val cl) := by linarith only [rτ'.1, τ0]
  have rhi : (val s + val l) / (val ch + val cl) ≤ 2 * (E / F) := by linarith only [rτ'.2, τ0]
  refine ⟨fq, ft, fw, wb, qb2, tb, main, key, q0, by linarith only [ht, q2, r0], ?_⟩
  have tri := abs_sub_le (val p.1 + val p.2) ((val s + val l) / (val ch + val cl)) (E / F)
  linarith only [tri, hqt, rτ, rlo, rhi, q2, r0, τ0]

/-- The test on the quotient, given the two sums and their errors. -/
theorem th_endCR (m : Mode) {s l ch cl W x : Binary64} {sg : BitVec 64} {σ E F : ℝ}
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
    (hW0 : 1 / 2 ^ 130 ≤ val W) (hW1 : val W ≤ 1) :
    thNfEnd m true sg s l ch cl W = altNaN64 ∨
      IsRound m (Real.tanh (val x)) (thNfEnd m true sg s l ch cl W) := by
  have E0 : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have F0 : 0 < F := lt_of_lt_of_le (by norm_num) hF
  obtain ⟨fq, ft, fw, wb, qb2, tb, main, key, -⟩ :=
    th_data m fs fl fc fcl fW hE hEF hF hF8 hS hS' hC hC' hch ls lc hW0 hW1
  set p := qtNf m s l ch cl with hp
  set w := thWidNf m W ch p.1 with hw
  have key2 : thNfEnd m true sg s l ch cl W = zwF m (thSign sg p.1) (thSign sg p.2) w id := rfl
  rw [key2]
  obtain ⟨f1, v1⟩ := sgn p.1 fq
  obtain ⟨f2, v2⟩ := sgn p.2 ft
  have ab : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσ, one_mul]
  have h80 : (8 : ℝ) ≤ 2 ^ 80 := by norm_num
  rcases zw_spec m (V := σ * (E / F))
      (δ := val W * (1 + E / F) / (val ch + val cl) + val p.1 / 2 ^ 88) id f1 f2 fw
      (by rw [v1, ab]; exact qb2.trans (le_trans (by norm_num) h80))
      (by rw [v2, ab]; exact tb.trans (le_trans (by norm_num) h80)) (wb.trans h80)
      (by rw [v1, v2, ← mul_add, ← mul_sub, ab]; exact main)
      (by rw [v2, ab]; exact key) with h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  · rw [e, htanh]
    refine Or.inr (isRound_fin fy vy ?_)
    rw [ab, abs_of_pos (div_pos E0 F0)]
    have h3 : 1 / 2 ^ 62 ≤ E / F := by
      rw [le_div_iff₀ F0]
      linarith only [hE, hF8]
    refine le_trans ?_ h3
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Sinh
