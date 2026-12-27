/-
The polynomial path of `expm1` without FMA in any rounding mode `m` (`Mathri.Expm1.polyArm` with
Dekker's product for `x·hx - x2h`, exact as the FMA is, and each Horner step a product and a sum, whose
two roundings stay within the same `2^-52`): the same `PolyOK`, and so the same endings.
-/
module

public import Mathri.Expm1.F64.AnyMode.Poly
public import Mathri.F64.ProdM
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

/-- Horner's scheme without FMA in the mode `m`. -/
noncomputable def horNfM (m : Mode) (x : Binary64) : List Nat → Binary64
  | [] => d64 0
  | [c] => d64 c
  | c :: c' :: cs => ExecFloat.Binary.add (ExecFloat.Binary.mul x (horNfM m x (c' :: cs)) m) (d64 c) m

/-- The same, as a program. -/
def emHorNfIR {Γ : List Ty} : List Nat → Exp (.f64 :: Γ) .f64
  | [] => .f64 0
  | [c] => .f64 c
  | c :: c' :: cs => .add64 (.mul64 (v# 0) (emHorNfIR (c' :: cs))) (.f64 c)

theorem emHorNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    ∀ cs : List Nat, (emHorNfIR cs).evalM m pool (.cons x ρ) = horNfM m x cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
      simp only [emHorNfIR, horNfM, Exp.evalM, Env.get, emHorNfIR_evalM m pool x ρ (c' :: cs)]

/-- The polynomial path: `(s, l, w)`. -/
noncomputable def polyArmNf (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let hx := ExecFloat.Binary.mul x (d64 wHalfE) m
  let x2h := ExecFloat.Binary.mul x hx m
  let x2l := peM m false x hx x2h
  let s := ExecFloat.Binary.add x x2h m
  let e := ExecFloat.Binary.sub x2h (ExecFloat.Binary.sub s x m) m
  let n := ExecFloat.Binary.mul (ExecFloat.Binary.mul x x2h m) (horNfM m x emCs) m
  let l := ExecFloat.Binary.add e (ExecFloat.Binary.add x2l n m) m
  let w := ExecFloat.Binary.mul (emAbs x)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul x2h (d64 wPolW) m) (d64 wPolF) m) m
  (s, l, w)

theorem horNfM_err (m : Mode) {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16) :
    ∀ (cs : List Nat) (ts : List ℝ), cs ≠ [] → CoefOK cs ts →
      Fin64 (horNfM m x cs) ∧ |val (horNfM m x cs) - hR (val x) ts| ≤ 1 / 2 ^ 52 ∧
        |hR (val x) ts| ≤ 16 / 45
  | [], _, h, _ => (h rfl).elim
  | [_], [], _, hc => hc.elim
  | [_], [_], _, hc => by
      obtain ⟨⟨f, e, b⟩, -⟩ := hc
      refine ⟨f, ?_, by simp only [hR]; linarith only [b]⟩
      simp only [horNfM, hR]
      exact e.trans (by norm_num)
  | [_], _ :: _ :: _, _, hc => hc.2.elim
  | _ :: _ :: _, [], _, hc => hc.elim
  | _ :: _ :: _, [_], _, hc => hc.2.elim
  | c :: c' :: cs, t :: t' :: ts, _, hc => by
      obtain ⟨⟨fc, ec, bc⟩, hc'⟩ := hc
      obtain ⟨f1, e1, b1⟩ := horNfM_err m hx hx1 (c' :: cs) (t' :: ts) (by simp) hc'
      simp only [horNfM, hR]
      set P := hR (val x) (t' :: ts)
      set q := val (horNfM m x (c' :: cs)) with hq
      have hqa : |q| ≤ 16 / 45 + 1 / 2 ^ 52 := by
        have := abs_le_of_sub e1; linarith only [this, b1]
      have bc' : |val (d64 c)| ≤ 1 / 3 + 1 / 2 ^ 55 := by
        have := abs_le_of_sub ec; linarith only [this, bc]
      have hz : |val x * q + val (d64 c)| ≤ 36 / 100 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul hx1 hqa (abs_nonneg _) (by norm_num)
        linarith only [this, bc']
      have big : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [zpow_one] at big
      have hxq : |val x * q| ≤ 1 / 16 * (16 / 45 + 1 / 2 ^ 52) := by
        rw [abs_mul]; exact mul_le_mul hx1 hqa (abs_nonneg _) (by norm_num)
      obtain ⟨fm, vm⟩ := mulM_spec m hx f1 (by rw [← hq]; linarith only [hxq, big])
      rw [← hq] at vm
      have em := rndM vm hxq
      set M := ExecFloat.Binary.mul x (horNfM m x (c' :: cs)) m with hM
      have hMc : |val M + val (d64 c)| ≤ 36 / 100 := by
        refine (abs_add_le _ _).trans ?_
        have := abs_le_of_sub em
        linarith only [this, hxq, bc']
      obtain ⟨f, v⟩ := addM_spec m fm fc (by linarith only [hMc, big])
      have er := rndM v hMc
      refine ⟨f, ?_, ?_⟩
      · have e : val (ExecFloat.Binary.add M (d64 c) m) - (t + val x * P) =
            (val (ExecFloat.Binary.add M (d64 c) m) - (val M + val (d64 c))) +
              (val M - val x * q) + val x * (q - P) + (val (d64 c) - t) := by ring
        rw [e]
        have h1 := abs_add_le ((val (ExecFloat.Binary.add M (d64 c) m) - (val M + val (d64 c))) +
          (val M - val x * q) + val x * (q - P)) (val (d64 c) - t)
        have h2 := abs_add_le ((val (ExecFloat.Binary.add M (d64 c) m) - (val M + val (d64 c))) +
          (val M - val x * q)) (val x * (q - P))
        have h5 := abs_add_le (val (ExecFloat.Binary.add M (d64 c) m) - (val M + val (d64 c)))
          (val M - val x * q)
        have h3 : |val x * (q - P)| ≤ 1 / 16 * (1 / 2 ^ 52) := by
          rw [abs_mul]; exact mul_le_mul hx1 e1 (abs_nonneg _) (by norm_num)
        have h4 : (36 : ℝ) / 100 / 2 ^ 52 + 1 / 2 ^ 1000 + (1 / 16 * (16 / 45 + 1 / 2 ^ 52) / 2 ^ 52 +
            1 / 2 ^ 1000) + 1 / 16 * (1 / 2 ^ 52) + 1 / 2 ^ 55 ≤ 1 / 2 ^ 52 := by norm_num
        linarith only [h1, h2, h5, h3, h4, er, em, ec]
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul hx1 b1 (abs_nonneg _) (by norm_num)
        linarith only [this, bc]

theorem polyNf_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 60 ≤ |val x|)
    (ha1 : |val x| ≤ 1 / 16) : PolyOK (polyArmNf m x) (val x) := by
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
  have h3' : a ^ 2 / 2 ^ 60 ≤ a ^ 3 := by nlinarith only [hpos, ha0, sq_nonneg a]
  have hX2 : X ^ 2 = a ^ 2 := by rw [had, sq_abs]
  have ha2 : 1 / 2 ^ 120 ≤ a ^ 2 := by linarith only [h2', ha0]
  have ha3 : 1 / 2 ^ 180 ≤ a ^ 3 := by linarith only [h3', ha2]
  -- the underflow term is negligible
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `hx = x/2`
  obtain ⟨fH, vH⟩ := wHalfE_spec
  have g2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 61 := by
    rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ghx : OnGrid (X / 2) :=
    onGrid_half (onGrid_val hx) (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num] at ha0
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ha0) le_rfl)
  have hXH : X * val (d64 wHalfE) = X / 2 := by rw [vH]; ring
  have ahx : |X / 2| = a / 2 := by rw [abs_div, abs_two]
  obtain ⟨fh, vh⟩ := mulM_exact m hx fH
    (by rw [← hXd, hXH, ahx]; linarith only [ha1, big]) (by rw [← hXd, hXH]; exact ghx)
  rw [← hXd, hXH] at vh
  set hx' := ExecFloat.Binary.mul x (d64 wHalfE) m with hhx
  -- `x2h`
  have hz2 : X * val hx' = X ^ 2 / 2 := by rw [vh]; ring
  have az2 : |X ^ 2 / 2| = a ^ 2 / 2 := by rw [abs_div, abs_two, abs_pow, ← had]
  obtain ⟨f2, v2⟩ := mulM_spec m hx fh (by
    rw [← hXd, hz2, az2]; linarith only [h2, ha1, big])
  rw [← hXd, hz2] at v2
  set x2h := ExecFloat.Binary.mul x hx' m with hx2h
  have e2 := rndM v2 az2.le
  have aP : |val x2h| ≤ a ^ 2 * (51 / 100) := by
    have := abs_le_of_sub e2
    rw [az2] at this
    linarith only [this, tiny, ha2]
  have aP' : |val x2h| ≤ a / 30 := by linarith only [aP, h2, hpos]
  -- `x2l`
  have gP : OnGrid (X * val hx' + val (-x2h)) := by
    rw [val_neg f2, hz2, v2, ← sub_eq_add_neg]
    have h61 : (2 : ℝ) ^ (-61 : ℤ) ≤ |X / 2| := by
      rw [ahx, show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 60 / 2 by norm_num]
      linarith only [ha0]
    have h60 : (2 : ℝ) ^ (-60 : ℤ) ≤ |X| := by
      rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact ha0
    have := onGrid_neg (mul_err_onGridM m (onGrid_val hx) ghx h60 h61 (by norm_num))
    rw [neg_sub] at this
    rwa [show X * (X / 2) = X ^ 2 / 2 by ring] at this
  have ex2l : X * val hx' + val (-x2h) = X ^ 2 / 2 - val x2h := by
    rw [val_neg f2, hz2, ← sub_eq_add_neg]
  have aL : |X ^ 2 / 2 - val x2h| ≤ a ^ 2 / 2 ^ 53 + 1 / 2 ^ 1000 := by
    rw [abs_sub_comm]
    refine e2.trans_eq ?_
    ring
  have h61 : (2 : ℝ) ^ (-484 : ℤ) ≤ |X / 2| := by
    rw [ahx]
    have h1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 60 / 2 by norm_num] at h1
    linarith only [h1, ha0]
  have h60 : (2 : ℝ) ^ (-484 : ℤ) ≤ |X| := by
    have h1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at h1
    exact h1.trans ha0
  have h500 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨-, fc, vc⟩ := peM_spec m false hx fh (Or.inr (by rw [← hXd]; exact h60))
    (by rw [← hXd, ← had]; linarith only [ha1, h500]) (Or.inr (by rw [vh]; exact h61))
    (by rw [vh, ahx]; linarith only [ha1, h500])
  rw [← hx2h, ← hXd, vh, show X * (X / 2) = X ^ 2 / 2 by ring] at vc
  set x2l := peM m false x hx' x2h with hx2l
  -- `s` and `e`
  have hXP : |X + val x2h| ≤ a * (104 / 100) := by
    refine (abs_add_le _ _).trans ?_; rw [← had]; linarith only [aP', hpos]
  obtain ⟨fs, vs⟩ := addM_spec m hx f2 (by rw [← hXd]; linarith only [hXP, ha1, big])
  rw [← hXd] at vs
  set s := ExecFloat.Binary.add x x2h m with hs
  have es := rndM vs hXP
  have gsx : OnGrid (val s - X) := by
    have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ a :=
      le_trans (by
        rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ha0
    have := onGrid_neg (f2s_first_onGrid m (onGrid_val hx) (onGrid_val f2)
      (by rw [← hXd, ← had]; linarith only [aP', hpos]) (by rw [← hXd, ← had]; exact h1000))
    rw [neg_sub, ← hXd] at this
    rwa [vs]
  have asx : |val s - X| ≤ a := by
    have e : val s - X = (val s - (X + val x2h)) + val x2h := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [es, aP', hpos, tiny, ha0]
  obtain ⟨fd, vd⟩ := subM_exact m fs hx (by rw [← hXd]; linarith only [asx, ha1, big])
    (by rw [← hXd]; exact gsx)
  rw [← hXd] at vd
  set d := ExecFloat.Binary.sub s x m with hd
  have edx : val x2h - val d = X + val x2h - val s := by rw [vd]; ring
  have aE : |X + val x2h - val s| ≤ a * (104 / 100) / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [abs_sub_comm]; exact es
  obtain ⟨fe, ve⟩ := subM_spec m f2 fd (by rw [edx]; linarith only [aE, ha1, big, tiny])
  rw [edx] at ve
  set e := ExecFloat.Binary.sub x2h d m with he
  have ee := rndM ve aE
  have ae : |val e| ≤ a * (105 / 100) / 2 ^ 52 := by
    have := abs_le_of_sub ee
    linarith only [this, aE, ha0, tiny]
  -- `M`, `q`, `n`
  have hXx : |X * val x2h| ≤ a ^ 3 * (51 / 100) := by
    rw [abs_mul, ← had]
    have := mul_le_mul_of_nonneg_left aP hpos.le
    linarith only [this]
  obtain ⟨fM, vM⟩ := mulM_spec m hx f2 (by rw [← hXd]; linarith only [hXx, h3, h2, ha1, big])
  rw [← hXd] at vM
  set M := ExecFloat.Binary.mul x x2h m with hM
  have eM := rndM vM hXx
  have aM : |val M| ≤ a ^ 3 * (52 / 100) := by
    have := abs_le_of_sub eM
    linarith only [this, hXx, ha3, tiny]
  obtain ⟨fq, eq, bQ⟩ := horNfM_err m hx (by rw [← hXd]; exact had ▸ ha1) emCs emTs (by simp [emCs])
    emCs_ok
  rw [← hXd] at eq bQ
  set q := horNfM m x emCs with hq
  set Q := hR X emTs with hQ
  have aq : |val q| ≤ 357 / 1000 := by
    have := abs_le_of_sub eq
    have h : (16 : ℝ) / 45 + 1 / 2 ^ 52 ≤ 357 / 1000 := by norm_num
    linarith only [this, bQ, h]
  have hMq : |val M * val q| ≤ a ^ 3 * (19 / 100) := by
    rw [abs_mul]
    have := mul_le_mul aM aq (abs_nonneg _) (by positivity)
    linarith only [this, h30]
  obtain ⟨fn, vn⟩ := mulM_spec m fM fq (by linarith only [hMq, h3, h2, ha1, big])
  set n := ExecFloat.Binary.mul M q m with hn
  have en := rndM vn hMq
  have an : |val n| ≤ a ^ 3 * (20 / 100) := by
    have := abs_le_of_sub en
    linarith only [this, hMq, ha3, tiny]
  -- `t = x2l + n`, `l = e + t`
  have aX : |val x2l| ≤ a ^ 2 / 2 ^ 53 + 1 / 2 ^ 1000 := by rw [vc]; exact aL
  have hLn : |val x2l + val n| ≤ a ^ 2 / 2 ^ 53 + a ^ 3 * (20 / 100) + 1 / 2 ^ 1000 := by
    refine (abs_add_le _ _).trans ?_; linarith only [aX, an]
  obtain ⟨ft, vt⟩ := addM_spec m fc fn (by linarith only [hLn, h3, h2, ha1, big, tiny])
  set t := ExecFloat.Binary.add x2l n m with ht
  have et := rndM vt hLn
  have at' : |val t| ≤ a ^ 3 * (21 / 100) + a ^ 2 / 2 ^ 52 := by
    have := abs_le_of_sub et
    linarith only [this, hLn, ha3, ha2, h3, h30, h20, tiny]
  have het : |val e + val t| ≤ a * (105 / 100) / 2 ^ 52 + a ^ 3 * (21 / 100) + a ^ 2 / 2 ^ 52 := by
    refine (abs_add_le _ _).trans ?_; linarith only [ae, at']
  obtain ⟨fL, vL⟩ := addM_spec m fe ft (by linarith only [het, h3, h2, ha1, big])
  set l := ExecFloat.Binary.add e t m with hl
  have el := rndM vL het
  have al : |val l| ≤ a ^ 3 * (22 / 100) + a / 2 ^ 51 := by
    have := abs_le_of_sub el
    linarith only [this, het, ha3, h2, ha1, h30, h20, hpos, tiny, ha0]
  -- the width
  have hP0 : 0 ≤ val x2h := by
    have h0 : (0 : ℝ) ≤ X ^ 2 / 2 := by positivity
    have := Model.roundAt_mono fmt h0 m
    rwa [roundAtM_of_onGrid m onGrid_zero, ← v2] at this
  have hPl : a ^ 2 / 2 * (1 - 1 / 2 ^ 50) ≤ val x2h := by
    have := (abs_le.1 e2).1
    rw [hX2] at this
    linarith only [this, ha2, tiny]
  have hPu : val x2h ≤ a ^ 2 * (51 / 100) := (le_abs_self _).trans aP
  obtain ⟨fw, wlo, whi⟩ := width_spec m hx f2 ha0 ha1 hP0 hPl hPu
  set w := ExecFloat.Binary.mul (emAbs x)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul x2h (d64 wPolW) m) (d64 wPolF) m) m with hw
  rw [← hXd, ← had] at wlo whi
  have hw0 : 0 ≤ val w := by linarith only [wlo, h30, hpos]
  -- the value
  set V := Real.exp X - 1 with hVd
  have hVa : a / 2 ≤ |V| := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := X) (by rw [← had]; linarith only [ha1])
    rw [← hVd, hX2] at h
    have := abs_sub_abs_le_abs_sub X V
    rw [abs_sub_comm X, ← had] at this
    linarith only [this, h, h2, hpos]
  have hT := em_taylor (X := X) (by rw [← had]; exact ha1)
  rw [← had, ← hQ, show Real.exp X - 1 = V from rfl] at hT
  have herr : |val s + val l - V| ≤ polyD a := by
    have k1 : |(val M - X * val x2h) * val q| ≤
        (a ^ 3 * (51 / 100) / 2 ^ 52 + 1 / 2 ^ 1000) * (357 / 1000) := by
      rw [abs_mul]; exact mul_le_mul eM aq (abs_nonneg _) (by positivity)
    have k2 : |X * (val x2h - X ^ 2 / 2) * val q| ≤
        a * (a ^ 2 / 2 / 2 ^ 52 + 1 / 2 ^ 1000) * (357 / 1000) := by
      rw [abs_mul, abs_mul, ← had]
      exact mul_le_mul (mul_le_mul_of_nonneg_left e2 hpos.le) aq (abs_nonneg _) (by positivity)
    have k3 : |X ^ 3 / 2 * (val q - Q)| ≤ a ^ 3 / 2 * (1 / 2 ^ 52) := by
      rw [abs_mul, abs_div, abs_pow, ← had, abs_two]
      exact mul_le_mul_of_nonneg_left eq (by positivity)
    have hd : val n - X ^ 3 / 2 * Q = (val n - val M * val q) + (val M - X * val x2h) * val q +
        X * (val x2h - X ^ 2 / 2) * val q + X ^ 3 / 2 * (val q - Q) := by ring
    have kn : |val n - X ^ 3 / 2 * Q| ≤ a ^ 3 * (211 / 100) / 2 ^ 53 + 1 / 2 ^ 400 := by
      rw [hd]
      have t1 := abs_add_le ((val n - val M * val q) + (val M - X * val x2h) * val q +
        X * (val x2h - X ^ 2 / 2) * val q) (X ^ 3 / 2 * (val q - Q))
      have t2 := abs_add_le ((val n - val M * val q) + (val M - X * val x2h) * val q)
        (X * (val x2h - X ^ 2 / 2) * val q)
      have t3 := abs_add_le (val n - val M * val q) ((val M - X * val x2h) * val q)
      have m1 : a * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 1000 := by
        have := mul_le_mul_of_nonneg_right ha1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
        linarith only [this, show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity]
      linarith only [t1, t2, t3, en, k1, k2, k3, h30, m1, tiny,
        show (3 : ℝ) * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 400 by norm_num]
    have hd2 : val s + val l - V = (val l - (val e + val t)) + (val e - (X + val x2h - val s)) +
        (val t - (val x2l + val n)) + (val n - X ^ 3 / 2 * Q) -
        (V - (X + X ^ 2 / 2 + X ^ 3 / 2 * Q)) := by rw [vc]; ring
    rw [hd2]
    have t0 := abs_sub ((val l - (val e + val t)) + (val e - (X + val x2h - val s)) +
      (val t - (val x2l + val n)) + (val n - X ^ 3 / 2 * Q)) (V - (X + X ^ 2 / 2 + X ^ 3 / 2 * Q))
    have t1 := abs_add_le ((val l - (val e + val t)) + (val e - (X + val x2h - val s)) +
      (val t - (val x2l + val n))) (val n - X ^ 3 / 2 * Q)
    have t2 := abs_add_le ((val l - (val e + val t)) + (val e - (X + val x2h - val s)))
      (val t - (val x2l + val n))
    have t3 := abs_add_le (val l - (val e + val t)) (val e - (X + val x2h - val s))
    have h5 : a ^ 2 / 2 ^ 105 ≤ a / 2 ^ 109 := by linarith only [h2]
    have el' : |val l - (val e + val t)| ≤ a * (115 / 100) / 2 ^ 104 + a ^ 3 * (22 / 100) / 2 ^ 52 +
        1 / 2 ^ 400 := by
      refine el.trans ?_
      linarith only [h2, h3, hpos, h30, tiny]
    have ee' : |val e - (X + val x2h - val s)| ≤ a * (105 / 100) / 2 ^ 104 + 1 / 2 ^ 400 := by
      refine ee.trans ?_
      linarith only [tiny, hpos, ha0]
    have et' : |val t - (val x2l + val n)| ≤ a ^ 3 * (20 / 100) / 2 ^ 52 + a / 2 ^ 109 +
        1 / 2 ^ 400 := by
      refine et.trans ?_
      linarith only [h5, tiny, ha0]
    unfold polyD
    linarith only [t0, t1, t2, t3, el', ee', et', kn, hT, h30, hpos,
      show (4 : ℝ) * (1 / 2 ^ 400) ≤ 1 / 2 ^ 190 by norm_num]
  have hsa : a / 2 ≤ |val s| := by
    have h1 := abs_sub_abs_le_abs_sub X (val s)
    rw [abs_sub_comm X, ← had] at h1
    have h4 : |val s - X| ≤ a / 2 := by
      have e' : val s - X = (val s - (X + val x2h)) + val x2h := by ring
      rw [e']; refine (abs_add_le _ _).trans ?_
      linarith only [es, aP', hpos, tiny, ha0]
    linarith only [h1, h4]
  have hsle : |val s| ≤ 1 := by
    have h1 := abs_le_of_sub es
    linarith only [h1, hXP, ha1, tiny, hpos]
  have h190 : (1 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 130 := by
    have h := div_le_div_of_nonneg_right ha0 (by positivity : (0 : ℝ) ≤ 2 ^ 130)
    refine le_trans (le_of_eq ?_) h
    norm_num
  have key : polyArmNf m x = (s, l, w) := rfl
  rw [key]
  refine ⟨fs, fL, fw, hsa, hsle, ?_, ?_, ?_, ?_, hVa, herr, ?_, ?_⟩
  · dsimp only
    linarith only [al, h3, h2, hsa, hpos]
  · dsimp only
    linarith only [al, h30, hpos]
  · dsimp only
    rw [abs_of_nonneg hw0]
    linarith only [whi, h3, h2, ha1]
  · dsimp only
    linarith only [wlo, h30, hpos]
  · rw [← had]
    unfold polyD
    have h4 : a / 2 * (1 / 2 ^ 54 - 1 / 2 ^ 60) ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hVa (by norm_num)
    linarith only [h4, h2, h3, h190, hpos, ha1]
  · dsimp only
    unfold polyD
    have h4 := div_le_div_of_nonneg_right al (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have h5 := div_le_div_of_nonneg_right whi (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    rw [add_div]
    linarith only [h4, h5, wlo, h30, hpos, h190, tiny]

/-! ## The endings -/

theorem polyNfFix_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (ha0 : 1 / 2 ^ 60 ≤ |val x|) (ha1 : |val x| ≤ 1 / 16) :
    Fin64 (fixDD m (polyArmNf m x).1 (polyArmNf m x).2.1) ∧
      |val (fixDD m (polyArmNf m x).1 (polyArmNf m x).2.1) - (Real.exp (val x) - 1)| ≤
        ulp (Real.exp (val x) - 1) := by
  have H := polyNf_spec m hx ha0 ha1
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x| / 2 := by
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-61 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 60 / 2 by norm_num] at h1
    linarith only [h1, ha0]
  have big : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  exact fixDD_faithful hm H.fs H.fl (low.trans H.s_ge) (H.s_le.trans big) H.l_le
    (low.trans H.V_ge) (H.err.trans H.fix_err)

theorem polyNfZw_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 60 ≤ |val x|)
    (ha1 : |val x| ≤ 1 / 16) :
    zwF m (polyArmNf m x).1 (polyArmNf m x).2.1 (polyArmNf m x).2.2 id = altNaN64 ∨
      IsRound m (Real.exp (val x) - 1)
        (zwF m (polyArmNf m x).1 (polyArmNf m x).2.1 (polyArmNf m x).2.2 id) := by
  have H := polyNf_spec m hx ha0 ha1
  have h80 : (1 : ℝ) ≤ 2 ^ 80 := one_le_pow₀ (by norm_num)
  have h4 : |val (polyArmNf m x).2.1| ≤ 1 := by
    have := H.l_le.trans (div_le_div_of_nonneg_right H.s_le (by norm_num : (0 : ℝ) ≤ 4))
    linarith only [this]
  rcases zw_spec m id H.fs H.fl H.fw (H.s_le.trans h80) (h4.trans h80) (H.w_le.trans (by norm_num))
    H.err
    H.zw_err with h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  · refine Or.inr ?_
    rw [e]
    refine isRound_fin fy vy (le_trans ?_ H.V_ge)
    have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-61 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 60 / 2 by norm_num] at h1
    linarith only [h1, ha0]

/-! ## The program -/

/-- The values of `PolyCtx` without FMA. -/
noncomputable def polyNfEnv (m : Mode) (x : Binary64) {Γ : List Ty} (ρ : Env Γ) : Env (PolyCtx Γ) :=
  let hx := ExecFloat.Binary.mul x (d64 wHalfE) m
  let x2h := ExecFloat.Binary.mul x hx m
  let x2l := peM m false x hx x2h
  let s := ExecFloat.Binary.add x x2h m
  let e := ExecFloat.Binary.sub x2h (ExecFloat.Binary.sub s x m) m
  let q := horNfM m x emCs
  let M := ExecFloat.Binary.mul x x2h m
  let n := ExecFloat.Binary.mul M q m
  let t := ExecFloat.Binary.add x2l n m
  .cons (polyArmNf m x).2.2 (.cons (polyArmNf m x).2.1 (.cons t (.cons n (.cons M (.cons q (.cons x
    (.cons e (.cons s (.cons x2l (.cons x2h (.cons hx (.cons x ρ))))))))))))

/-- The faithful ending on this environment. -/
theorem polyNfFixIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    polyFixIR.evalM m pool (polyNfEnv m x ρ) = fixDD m (polyArmNf m x).1 (polyArmNf m x).2.1 := rfl

theorem polyNfZwIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    polyZwIR.evalM m pool (polyNfEnv m x ρ) =
      zwF m (polyArmNf m x).1 (polyArmNf m x).2.1 (polyArmNf m x).2.2 id := by
  simp only [polyZwIR, zwIR, Exp.evalM, Env.get, zwF, polyNfEnv, decide_eq_true_eq]
  rfl

/-- The path on `x` (variable 0), then `k`. -/
def polyNfIR {Γ : List Ty} {t : Ty} (k : Exp (PolyCtx Γ) t) : Exp (.f64 :: Γ) t :=
  .note (.rem "Polynomial path: e^x - 1 = x + x^2/2 + x^3/2*Q(x), two terms in two parts.") <|
    .let_ "hx" (.mul64 (v# 0) (.f64 wHalfE))
  (.let_ "x2h" (.mul64 (v# 1) (v# 0))
  (.let_ "x2l" (peIR false (v# 2) (v# 1) (v# 0))
  (.let_ "s" (.add64 (v# 3) (v# 1))
  (.let_ "e" (.sub64 (v# 2) (.sub64 (v# 0) (v# 4)))
  (.let_ "x" (v# 5)
  (.let_ "q" (emHorNfIR emCs)
  (.let_ "M" (.mul64 (v# 7) (v# 5))
  (.let_ "n" (.mul64 (v# 0) (v# 1))
  (.let_ "t" (.add64 (v# 6) (v# 0))
  (.let_ "l" (.add64 (v# 5) (v# 0))
  (.note (.rem "w is above the error of s + l.") <|
    .let_ "w" (.mul64 (.ofBits64 (.and (.bits64 (v# 11)) (.word 0x7fffffffffffffff#64)))
      (.add64 (.mul64 (v# 9) (.f64 wPolW)) (.f64 wPolF))) k)))))))))))

theorem polyNfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ)
    {t : Ty} (k : Exp (PolyCtx Γ) t) :
    (polyNfIR k).evalM m pool (.cons x ρ) = k.evalM m pool (polyNfEnv m x ρ) := by
  have e : emAbs x = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat := rfl
  unfold polyNfEnv polyArmNf
  rw [e]
  simp only [polyNfIR, Exp.evalM, Env.get, emHorNfIR_evalM, peIR_evalM]

end Mathri.Expm1
