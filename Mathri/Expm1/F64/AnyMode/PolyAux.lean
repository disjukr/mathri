/-
The definitions of the polynomial path of `expm1` (`Mathri.Expm1.polyArm`), what its endings need of
it (`PolyOK`), and the bounds of its Horner scheme and width (`horM_err`, `width_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.Ends
public import Mathri.Expm1.F64.Horner
public import Mathri.Expm1.F64.Poly
import Mathri.Expm1.F64.PolyReal
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

set_option exponentiation.threshold 2000

/-- `2^-50`: the width of the polynomial path, relative to `|x|·x2h`. -/
def wPolW : Nat := 0x3cd0000000000000
/-- `2^-101`: the floor of that width relative to `|x|`. -/
def wPolF : Nat := 0x39a0000000000000

/-- Horner's scheme with FMA in the mode `m`. -/
noncomputable def horM (m : Mode) (x : Binary64) : List Nat → Binary64
  | [] => d64 0
  | [c] => d64 c
  | c :: c' :: cs => ExecFloat.Binary.fma x (horM m x (c' :: cs)) (d64 c) m

theorem emHorIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    ∀ cs : List Nat, (emHorIR cs).evalM m pool (.cons x ρ) = horM m x cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
      simp only [emHorIR, horM, Exp.evalM, Env.get, emHorIR_evalM m pool x ρ (c' :: cs)]

/-- The polynomial path: `(s, l, w)`. -/
noncomputable def polyArm (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let hx := ExecFloat.Binary.mul x (d64 wHalfE) m
  let x2h := ExecFloat.Binary.mul x hx m
  let x2l := ExecFloat.Binary.fma x hx (-x2h) m
  let s := ExecFloat.Binary.add x x2h m
  let e := ExecFloat.Binary.sub x2h (ExecFloat.Binary.sub s x m) m
  let n := ExecFloat.Binary.mul (ExecFloat.Binary.mul x x2h m) (horM m x emCs) m
  let l := ExecFloat.Binary.add e (ExecFloat.Binary.add x2l n m) m
  let w := ExecFloat.Binary.mul (emAbs x)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul x2h (d64 wPolW) m) (d64 wPolF) m) m
  (s, l, w)

/-- The error of `s + l` at `|x| = a`. -/
noncomputable def polyD (a : ℝ) : ℝ := a ^ 3 * 3 / 2 ^ 53 + a * 3 / 2 ^ 104 + 1 / 2 ^ 190

/-- What the endings need of the path's `(s, l, w)` at `x`. -/
structure PolyOK (p : Binary64 × Binary64 × Binary64) (X : ℝ) : Prop where
  fs : Fin64 p.1
  fl : Fin64 p.2.1
  fw : Fin64 p.2.2
  s_ge : |X| / 2 ≤ |val p.1|
  s_le : |val p.1| ≤ 1
  l_le : |val p.2.1| ≤ |val p.1| / 4
  l_le' : |val p.2.1| ≤ |X| ^ 3 / 4 + |X| / 2 ^ 50
  w_le : |val p.2.2| ≤ 1 / 4
  w_ge : |X| ^ 3 * (2 - 1 / 2 ^ 40) / 2 ^ 52 + |X| * (8 - 1 / 2 ^ 40) / 2 ^ 104 ≤ val p.2.2
  V_ge : |X| / 2 ≤ |Real.exp X - 1|
  err : |val p.1 + val p.2.1 - (Real.exp X - 1)| ≤ polyD |X|
  fix_err : polyD |X| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.exp X - 1|
  zw_err : polyD |X| + (|val p.2.1| + val p.2.2) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val p.2.2

/-- A rounding in any mode, with the underflow term absorbed. -/
theorem rndM {m : Mode} {r z Z : ℝ} (h : r = Model.roundAt fmt z m) (hz : |z| ≤ Z) :
    |r - z| ≤ Z / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 := roundAtM_err m z
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  rw [← h, h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring] at h1
  exact h1.trans (add_le_add (div_le_div_of_nonneg_right hz (by positivity)) hη)

theorem horM_err (m : Mode) {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16) :
    ∀ (cs : List Nat) (ts : List ℝ), cs ≠ [] → CoefOK cs ts →
      Fin64 (horM m x cs) ∧ |val (horM m x cs) - hR (val x) ts| ≤ 1 / 2 ^ 52 ∧
        |hR (val x) ts| ≤ 16 / 45
  | [], _, h, _ => (h rfl).elim
  | [_], [], _, hc => hc.elim
  | [_], [_], _, hc => by
      obtain ⟨⟨f, e, b⟩, -⟩ := hc
      refine ⟨f, ?_, by simp only [hR]; linarith only [b]⟩
      simp only [horM, hR]
      exact e.trans (by norm_num)
  | [_], _ :: _ :: _, _, hc => hc.2.elim
  | _ :: _ :: _, [], _, hc => hc.elim
  | _ :: _ :: _, [_], _, hc => hc.2.elim
  | c :: c' :: cs, t :: t' :: ts, _, hc => by
      obtain ⟨⟨fc, ec, bc⟩, hc'⟩ := hc
      obtain ⟨f1, e1, b1⟩ := horM_err m hx hx1 (c' :: cs) (t' :: ts) (by simp) hc'
      simp only [horM, hR]
      set P := hR (val x) (t' :: ts)
      set q := val (horM m x (c' :: cs)) with hq
      have hqa : |q| ≤ 16 / 45 + 1 / 2 ^ 52 := by
        have := abs_le_of_sub e1; linarith only [this, b1]
      have bc' : |val (d64 c)| ≤ 1 / 3 + 1 / 2 ^ 55 := by
        have := abs_le_of_sub ec; linarith only [this, bc]
      have hz : |val x * q + val (d64 c)| ≤ 36 / 100 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul hx1 hqa (abs_nonneg _) (by norm_num)
        linarith only [this, bc']
      obtain ⟨f, v⟩ := fmaM_val m hx f1 fc (by
        rw [← hq]; exact hz.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show (0 : ℤ) ≤ 1023 by norm_num))))
      have er := rndM v hz
      refine ⟨f, ?_, ?_⟩
      · have e : val (ExecFloat.Binary.fma x (horM m x (c' :: cs)) (d64 c) m) - (t + val x * P) =
            (val (ExecFloat.Binary.fma x (horM m x (c' :: cs)) (d64 c) m) -
              (val x * q + val (d64 c))) + val x * (q - P) + (val (d64 c) - t) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        have h2 := abs_add_le (val (ExecFloat.Binary.fma x (horM m x (c' :: cs)) (d64 c) m) -
          (val x * q + val (d64 c))) (val x * (q - P))
        have h3 : |val x * (q - P)| ≤ 1 / 16 * (1 / 2 ^ 52) := by
          rw [abs_mul]; exact mul_le_mul hx1 e1 (abs_nonneg _) (by norm_num)
        have h4 : (36 : ℝ) / 100 / 2 ^ 52 + 1 / 2 ^ 1000 + 1 / 16 * (1 / 2 ^ 52) + 1 / 2 ^ 55 ≤
            1 / 2 ^ 52 := by norm_num
        linarith only [h2, h3, h4, er, ec]
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul hx1 b1 (abs_nonneg _) (by norm_num)
        linarith only [this, bc]

theorem poly_abs {x : Binary64} (hx : Fin64 x) :
    Fin64 (emAbs x) ∧ val (emAbs x) = |val x| := by
  rw [emAbs_eq]
  exact ⟨abs_fin hx, val_abs hx⟩

/-- The width of the path, above `|x|^3 2^-51 + |x| 2^-101`. -/
theorem width_spec (m : Mode) {x x2h : Binary64} (hx : Fin64 x) (f2 : Fin64 x2h)
    (ha0 : 1 / 2 ^ 60 ≤ |val x|) (ha1 : |val x| ≤ 1 / 16) (hP0 : 0 ≤ val x2h)
    (hPl : |val x| ^ 2 / 2 * (1 - 1 / 2 ^ 50) ≤ val x2h)
    (hPu : val x2h ≤ |val x| ^ 2 * (51 / 100)) :
    Fin64 (ExecFloat.Binary.mul (emAbs x)
        (ExecFloat.Binary.add (ExecFloat.Binary.mul x2h (d64 wPolW) m) (d64 wPolF) m) m) ∧
      |val x| ^ 3 / 2 ^ 51 * (1 - 1 / 2 ^ 46) + |val x| / 2 ^ 101 * (1 - 1 / 2 ^ 46) ≤
        val (ExecFloat.Binary.mul (emAbs x)
          (ExecFloat.Binary.add (ExecFloat.Binary.mul x2h (d64 wPolW) m) (d64 wPolF) m) m) ∧
      val (ExecFloat.Binary.mul (emAbs x)
          (ExecFloat.Binary.add (ExecFloat.Binary.mul x2h (d64 wPolW) m) (d64 wPolF) m) m) ≤
        |val x| ^ 3 / 2 ^ 48 + |val x| / 2 ^ 99 := by
  set X := val x with hXd
  set a := |X| with had
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : a ^ 2 ≤ a / 16 := by nlinarith only [hpos, ha1]
  have h3 : a ^ 3 ≤ a ^ 2 / 16 := by nlinarith only [hpos, ha1, sq_nonneg a]
  have h30 : 0 ≤ a ^ 3 := by positivity
  have h20 : 0 ≤ a ^ 2 := by positivity
  have h2' : a / 2 ^ 60 ≤ a ^ 2 := by nlinarith only [hpos, ha0]
  have ha2 : 1 / 2 ^ 120 ≤ a ^ 2 := by linarith only [h2', ha0]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have aP : |val x2h| ≤ a ^ 2 * (51 / 100) := by rw [abs_of_nonneg hP0]; exact hPu
  obtain ⟨fW, vW⟩ : Fin64 (d64 wPolW) ∧ val (d64 wPolW) = 1 / 2 ^ 50 := by
    obtain ⟨f, v⟩ := of_decodes (w := wPolW) (q := 1 / 2 ^ 50) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fF, vF⟩ : Fin64 (d64 wPolF) ∧ val (d64 wPolF) = 1 / 2 ^ 101 := by
    obtain ⟨f, v⟩ := of_decodes (w := wPolF) (q := 1 / 2 ^ 101) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hy : |val x2h * val (d64 wPolW)| = val x2h / 2 ^ 50 := by
    rw [vW, abs_of_nonneg (mul_nonneg hP0 (by positivity))]; ring
  obtain ⟨fy, vy⟩ := mulM_spec m f2 fW (by
    rw [hy]; linarith only [hPu, h2, ha1, big])
  set y := ExecFloat.Binary.mul x2h (d64 wPolW) m with hyd
  have ey := rndM vy hy.le
  rw [vW] at ey
  have ay : |val y| ≤ a ^ 2 / 2 ^ 50 := by
    have := abs_le_of_sub ey
    rw [show val x2h * (1 / 2 ^ 50) = val x2h / 2 ^ 50 by ring, 
      abs_of_nonneg (div_nonneg hP0 (by positivity))] at this
    linarith only [this, hPu, ha2, tiny]
  have hz : |val y + val (d64 wPolF)| ≤ a ^ 2 / 2 ^ 50 + 1 / 2 ^ 101 := by
    refine (abs_add_le _ _).trans ?_
    rw [vF, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 101)]
    linarith only [ay]
  obtain ⟨fz, vz⟩ := addM_spec m fy fF (by linarith only [hz, h2, ha1, big])
  set z := ExecFloat.Binary.add y (d64 wPolF) m with hzd
  have ez := rndM vz hz
  rw [vF] at ez
  have zlo : a ^ 2 / 2 ^ 51 * (1 - 1 / 2 ^ 48) + 1 / 2 ^ 101 * (1 - 1 / 2 ^ 48) ≤ val z := by
    have h1 := (abs_le.1 ez).1
    have h4 := (abs_le.1 ey).1
    rw [show val x2h * (1 / 2 ^ 50) = val x2h / 2 ^ 50 by ring] at h4
    linarith only [h1, h4, hPl, ha2, tiny]
  have zhi : val z ≤ a ^ 2 / 2 ^ 49 + 1 / 2 ^ 100 := by
    have h1 := (abs_le.1 ez).2
    have h4 := (abs_le.1 ay).2
    linarith only [h1, h4, ha2, tiny]
  have hz0 : 0 ≤ val z := by linarith only [zlo, h20]
  obtain ⟨fA, vA⟩ := poly_abs hx
  rw [← hXd, ← had] at vA
  have haz : |val (emAbs x) * val z| = a * val z := by
    rw [vA, abs_of_nonneg (mul_nonneg hpos.le hz0)]
  have haz' : a * val z ≤ a ^ 3 / 2 ^ 49 + a / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left zhi hpos.le
    linarith only [this]
  obtain ⟨fw, vw⟩ := mulM_spec m fA fz (by rw [haz]; linarith only [haz', h3, h2, ha1, big])
  set w := ExecFloat.Binary.mul (emAbs x) z m with hw
  have ew := rndM vw haz.le
  rw [vA] at ew
  have wlo : a ^ 3 / 2 ^ 51 * (1 - 1 / 2 ^ 46) + a / 2 ^ 101 * (1 - 1 / 2 ^ 46) ≤ val w := by
    have h1 := (abs_le.1 ew).1
    have h4 := mul_le_mul_of_nonneg_left zlo hpos.le
    have h5 : (1 : ℝ) / 2 ^ 400 ≤ a / 2 ^ 300 := by
      have h := div_le_div_of_nonneg_right ha0 (by positivity : (0 : ℝ) ≤ 2 ^ 300)
      refine le_trans ?_ h
      norm_num
    linarith only [h1, h4, haz', tiny, h5, h30, hpos]
  have whi : val w ≤ a ^ 3 / 2 ^ 48 + a / 2 ^ 99 := by
    have h1 := (abs_le.1 ew).2
    linarith only [h1, haz', tiny, ha0, h30]
  exact ⟨fw, wlo, whi⟩

end Mathri.Expm1
