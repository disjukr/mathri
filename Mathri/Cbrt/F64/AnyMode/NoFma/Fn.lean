/-
The `_p15` and `_p24` tiers of the binary64 `cbrt` outside round-to-nearest, without FMA and without a switch of
the mode: the table program of `mathri_cbrt_p15` (`Mathri.Cbrt.F64.tabFn` of degree 3) run in the caller's
mode, within `2^15` ulp in every mode (`anyFn_spec`), with the integer program of `_cr` on the inputs that
are not normal. It replaces the integer program on the normal ones.
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.F64.Any
public import Mathri.Cbrt.F64.P24.Gen
public import Mathri.Cbrt.F64.P15.Gen
public import Mathri.Cbrt.Promise
public import Mathri.Promise.Alt64
import Mathri.Cbrt.F64.Red
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Cbrt.F64.AnyMode.NoFma

open Mathri Mathri.IR Mathri.F64 Mathri.Cbrt Mathri.Cbrt.F64 Mathri.Real
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The program of the directed modes. -/
def anyFn : Fn1D := tabFn false .d3 fn "cbrt_p15_slow" "mathri_cbrt_p15_any"

/-- `t` in the mode `m`. -/
noncomputable def tM (m : Mode) (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (cbSig w) (cbR w) m) (d64 wNeg1) m

/-- `P` in the mode `m`, of `t`. -/
noncomputable def pM (m : Mode) (t : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.mul (ExecFloat.Binary.mul t t m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul (d64 TabPoly.w3_3) t m) (d64 TabPoly.w3_2) m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul (d64 TabPoly.w3_1) t m) (d64 TabPoly.w3_0) m) m

/-- The result in the mode `m` on the word `w` of a normal `x`. -/
noncomputable def vM (m : Mode) (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (dG w) (pM m (tM m w)) m) (dG w) m

theorem anyFn_runM (m : Mode) (x : Binary64) :
    anyFn.runM m x = if dNormal (bits64 x) then vM m (bits64 x) else fn.runM m x := by
  unfold anyFn tabFn dGLetsIR Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- A rounding in any mode of a value of at most `B`: within `B/2^52`, and the underflow term. -/
private theorem rnd (m : Mode) {z B : ℝ} (hz : |z| ≤ B) :
    |Model.roundAt fmt z m - z| ≤ B / 2 ^ 52 + 2 * η :=
  (roundAtM_err m z).trans (by
    have : 2 * u * |z| ≤ B / 2 ^ 52 := by
      rw [show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num]; linarith only [hz]
    linarith only [this])

private theorem cap {z B : ℝ} (hz : |z| ≤ B) (hB : B ≤ 2 ^ (1000 : ℤ)) : |z| ≤ 2 ^ (1023 : ℤ) :=
  hz.trans (hB.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

private theorem small (B : ℝ) (h : B ≤ 1000) : B ≤ 2 ^ (1000 : ℤ) :=
  h.trans ((show (1000 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num).trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- A product in any mode. -/
private theorem mulR (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a * val b| ≤ B) (hB : B ≤ 1000) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ B / 2 ^ 52 + 2 * η := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (cap h (small B hB))
  exact ⟨f, by rw [v]; exact rnd m h⟩

/-- A sum in any mode. -/
private theorem addR (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (h : |val a + val b| ≤ B) (hB : B ≤ 1000) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ B / 2 ^ 52 + 2 * η := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (cap h (small B hB))
  exact ⟨f, by rw [v]; exact rnd m h⟩

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) : Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  exact ⟨f, v⟩

private theorem near_abs {a b e : ℝ} {c : ℝ} (h : |a - b| ≤ e) (hb : |b| + e ≤ c) : |a| ≤ c := by
  have := abs_sub_abs_le_abs_sub a b
  linarith only [this, h, hb]

/-- `P` is within `2^-57` of `poly3`. -/
private theorem pM_err (m : Mode) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (pM m t) ∧ |val (pM m t) - TabPoly.poly3 (val t)| ≤ 1 / 2 ^ 57 := by
  obtain ⟨f0, e0⟩ := coef TabPoly.q3_0_ok
  obtain ⟨f1, e1⟩ := coef TabPoly.q3_1_ok
  obtain ⟨f2, e2⟩ := coef TabPoly.q3_2_ok
  obtain ⟨f3, e3⟩ := coef TabPoly.q3_3_ok
  have b0 : |val (d64 TabPoly.w3_0)| ≤ 1 / 2 ^ 30 := by
    rw [e0]; unfold TabPoly.q3_0; push_cast; norm_num [abs_le]
  have b1 : |val (d64 TabPoly.w3_1)| ≤ 1 / 2 := by
    rw [e1]; unfold TabPoly.q3_1; push_cast; norm_num [abs_le]
  have b2 : |val (d64 TabPoly.w3_2)| ≤ 1 / 8 := by
    rw [e2]; unfold TabPoly.q3_2; push_cast; norm_num [abs_le]
  have b3 : |val (d64 TabPoly.w3_3)| ≤ 1 / 8 := by
    rw [e3]; unfold TabPoly.q3_3; push_cast; norm_num [abs_le]
  have hη : 2 * η ≤ 1 / 2 ^ 80 := by unfold η; norm_num
  have ev : TabPoly.poly3 (val t) = val t * val t * (val (d64 TabPoly.w3_3) * val t +
      val (d64 TabPoly.w3_2)) + (val (d64 TabPoly.w3_1) * val t + val (d64 TabPoly.w3_0)) := by
    rw [e0, e1, e2, e3]; unfold TabPoly.poly3; ring
  rw [ev]
  unfold pM
  set c0 := d64 TabPoly.w3_0
  set c1 := d64 TabPoly.w3_1
  set c2 := d64 TabPoly.w3_2
  set c3 := d64 TabPoly.w3_3
  clear_value c0 c1 c2 c3
  have k3 : |val c3 * val t| ≤ 1 / 1600 := by
    rw [abs_mul]; exact (mul_le_mul b3 ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g1, h1⟩ := mulR m f3 ft k3 (by norm_num)
  have s1 : |val (ExecFloat.Binary.mul c3 t m) + val c2| ≤ 127 / 1000 := by
    have := near_abs h1 (c := 1 / 1000) (by linarith only [k3, hη])
    exact (abs_add_le _ _).trans (by linarith only [this, b2])
  obtain ⟨g2, h2⟩ := addR m g1 f2 s1 (by norm_num)
  have k1 : |val c1 * val t| ≤ 1 / 400 := by
    rw [abs_mul]; exact (mul_le_mul b1 ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g3, h3⟩ := mulR m f1 ft k1 (by norm_num)
  have s3 : |val (ExecFloat.Binary.mul c1 t m) + val c0| ≤ 26 / 10000 := by
    have := near_abs h3 (c := 251 / 100000) (by linarith only [k1, hη])
    exact (abs_add_le _ _).trans (by linarith only [this, b0])
  obtain ⟨g4, h4⟩ := addR m g3 f0 s3 (by norm_num)
  have k2 : |val t * val t| ≤ 1 / 40000 := by
    rw [abs_mul]; exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g5, h5⟩ := mulR m ft ft k2 (by norm_num)
  set c := ExecFloat.Binary.add (ExecFloat.Binary.mul c3 t m) c2 m with hc
  set d := ExecFloat.Binary.add (ExecFloat.Binary.mul c1 t m) c0 m with hd
  set t2 := ExecFloat.Binary.mul t t m with ht2
  have ec : |val c - (val c3 * val t + val c2)| ≤ 1 / 2 ^ 54 := by
    have e : val c - (val c3 * val t + val c2) =
        (val c - (val (ExecFloat.Binary.mul c3 t m) + val c2)) +
          (val (ExecFloat.Binary.mul c3 t m) - val c3 * val t) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [h1, h2, hη])
  have ed : |val d - (val c1 * val t + val c0)| ≤ 1 / 2 ^ 59 := by
    have e : val d - (val c1 * val t + val c0) =
        (val d - (val (ExecFloat.Binary.mul c1 t m) + val c0)) +
          (val (ExecFloat.Binary.mul c1 t m) - val c1 * val t) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [h3, h4, hη])
  clear_value c d t2
  have bc : |val c| ≤ 13 / 100 := by
    have s : |val c3 * val t + val c2| ≤ 126 / 1000 := (abs_add_le _ _).trans (by linarith only [k3, b2])
    exact near_abs ec (by linarith only [s])
  have bd : |val d| ≤ 27 / 10000 := by
    have s : |val c1 * val t + val c0| ≤ 26 / 10000 :=
      (abs_add_le _ _).trans (by linarith only [k1, b0])
    exact near_abs ed (by linarith only [s])
  have bt2 : |val t2| ≤ 26 / 1000000 := near_abs h5 (by linarith only [k2, hη])
  have k6 : |val t2 * val c| ≤ 1 / 200000 := by
    rw [abs_mul]; exact (mul_le_mul bt2 bc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g6, h6⟩ := mulR m g5 g2 k6 (by norm_num)
  have s7 : |val (ExecFloat.Binary.mul t2 c m) + val d| ≤ 3 / 1000 := by
    have := near_abs h6 (c := 1 / 100000) (by linarith only [k6, hη])
    exact (abs_add_le _ _).trans (by linarith only [this, bd])
  obtain ⟨g7, h7⟩ := addR m g6 g4 s7 (by norm_num)
  refine ⟨g7, ?_⟩
  set r := ExecFloat.Binary.add (ExecFloat.Binary.mul t2 c m) d m
  have m1 : |(val t2 - val t * val t) * val c| ≤ 1 / 2 ^ 66 := by
    have q : |val t2 - val t * val t| ≤ 1 / 2 ^ 66 := h5.trans (by linarith only [hη])
    rw [abs_mul]; exact (mul_le_mul q bc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have m2 : |val t * val t * (val c - (val c3 * val t + val c2))| ≤ 1 / 2 ^ 69 := by
    rw [abs_mul]; exact (mul_le_mul k2 ec (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e : val r - (val t * val t * (val c3 * val t + val c2) + (val c1 * val t + val c0)) =
      (val r - (val (ExecFloat.Binary.mul t2 c m) + val d)) +
      (val (ExecFloat.Binary.mul t2 c m) - val t2 * val c) + (val t2 - val t * val t) * val c +
      val t * val t * (val c - (val c3 * val t + val c2)) + (val d - (val c1 * val t + val c0)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_three _ _ _) le_rfl)) le_rfl) ?_)
  linarith only [h7, h6, m1, m2, ed, hη]

/-- **The result on a normal `x`** is within `2^15` ulp, in every mode. -/
private theorem vM_err (m : Mode) {x : Binary64} (h : dNormal (bits64 x)) :
    Fin64 (vM m (bits64 x)) ∧
      |val (vM m (bits64 x)) - Mathri.Real.cbrt (val x)| ≤ 2 ^ (15 : ℤ) * ulp (Mathri.Real.cbrt (val x)) := by
  obtain ⟨-, -, W, V, R⟩ := w_red h
  obtain ⟨fo, vo⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  have vo' : val (d64 wNeg1) = -1 := (show _ = _ from vo).trans (by norm_num)
  have hη : 2 * η ≤ 1 / 2 ^ 80 := by unfold η; norm_num
  have fg := R.fg
  have g1 := R.g1
  have g2 := R.g2
  have hW := R.w
  have hv := R.v
  -- `t`
  have k1 : |val (cbSig (bits64 x)) * val (cbR (bits64 x))| ≤ 101 / 100 := by
    have q := near_abs (b := 1) (c := 101 / 100) R.t (by norm_num)
    exact q
  obtain ⟨g3, h3⟩ := mulR m R.fs R.fr k1 (by norm_num)
  have s4 : |val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) + val (d64 wNeg1)| ≤
      1 / 200 := by
    rw [vo']
    have e : val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) + -1 =
        (val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) -
          val (cbSig (bits64 x)) * val (cbR (bits64 x))) +
        (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [h3, R.t, hη])
  obtain ⟨ft, h4⟩ := addR m g3 fo s4 (by norm_num)
  have et : |val (tM m (bits64 x)) - (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)| ≤
      1 / 2 ^ 50 := by
    unfold tM
    have e : val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m)
          (d64 wNeg1) m) - (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1) =
        (val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m)
          (d64 wNeg1) m) -
          (val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) + val (d64 wNeg1))) +
        (val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) -
          val (cbSig (bits64 x)) * val (cbR (bits64 x))) := by rw [vo']; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [h3, h4, hη])
  change Fin64 (tM m (bits64 x)) at ft
  have ht : |val (tM m (bits64 x))| ≤ 29901 / 6553600 := near_abs et (by linarith only [R.t])
  unfold vM
  set t := tM m (bits64 x)
  clear_value t
  -- `P`
  obtain ⟨fP, eP⟩ := pM_err m ft (ht.trans (by norm_num))
  have eW : |val (pM m t) - W| ≤ 24 / 10 / 10 ^ 12 := by
    have e2 : |TabPoly.poly3 (val t) - W| ≤ 2395 / 1000 / 10 ^ 12 := by
      have c := near_of_cube (A := 1 + TabPoly.poly3 (val t)) (B := 1 + W)
        (by rwa [add_sub_cancel_left]) (e := 713 / 100 / 10 ^ 12) (by
          have e : (1 + TabPoly.poly3 (val t)) ^ 3 - (1 + W) ^ 3 =
              ((1 + TabPoly.poly3 (val t)) ^ 3 - (1 + val t)) +
              (val t - (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)) +
              -((1 + W) ^ 3 - val (cbSig (bits64 x)) * val (cbR (bits64 x))) := by ring
          rw [e]
          refine (abs_add_three _ _ _).trans ?_
          rw [abs_neg]
          refine le_trans (add_le_add (add_le_add (TabPoly.cube3 ht) et) R.wc) (by norm_num))
        (by norm_num)
      rw [show 1 + TabPoly.poly3 (val t) - (1 + W) = TabPoly.poly3 (val t) - W by ring] at c
      exact c.trans (by norm_num)
    exact (abs_sub_le _ _ _).trans ((add_le_add eP e2).trans (by norm_num))
  set P := pM m t
  clear_value P
  -- the last two operations
  set g := dG (bits64 x) with hg
  clear_value g
  have g0 := abs_nonneg (val g)
  have ηg : 2 * η ≤ |val g| / 2 ^ 100 := by
    have : 2 * η ≤ (2 : ℝ) ^ (-900 : ℤ) / 2 ^ 100 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right g1 (by positivity))
  have bP : |val P| ≤ 1 / 500 := near_abs eW (by linarith only [hW])
  have k8 : |val g * val P| ≤ |val g| / 500 := by
    rw [abs_mul, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left bP g0
  have cg : |val g| / 500 ≤ 2 ^ (1000 : ℤ) := by
    refine (div_le_self g0 (by norm_num)).trans (g2.trans ?_)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f9, v9⟩ := mulM_spec m fg fP (cap k8 cg)
  have e9 := rnd m k8
  rw [← v9] at e9
  set a := ExecFloat.Binary.mul g P m
  clear_value a
  have s10 : |val a + val g| ≤ 1003 / 1000 * |val g| := by
    have q : |val a| ≤ 21 / 10000 * |val g| := near_abs e9 (by linarith only [k8, ηg, g0])
    exact (abs_add_le _ _).trans (by linarith only [q, g0])
  have cg2 : 1003 / 1000 * |val g| ≤ 2 ^ (1000 : ℤ) := by
    have : 1003 / 1000 * |val g| ≤ 2 ^ (401 : ℤ) := by
      rw [show (401 : ℤ) = 400 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      linarith only [g2, g0]
    exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fy, vy⟩ := addM_spec m f9 fg (cap s10 cg2)
  have ey := rnd m s10
  rw [← vy] at ey
  refine ⟨fy, ?_⟩
  set y := ExecFloat.Binary.add a g m
  clear_value y
  have eg : |val g * val P - val g * W| ≤ |val g| * (24 / 10 / 10 ^ 12) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left eW g0
  have tot : |val y - val g * (1 + W)| ≤ |val g| * (25 / 10 / 10 ^ 12) := by
    have e : val y - val g * (1 + W) = (val y - (val a + val g)) + (val a - val g * val P) +
        (val g * val P - val g * W) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [ey, e9, eg, ηg, g0]
  have hW' := abs_le.1 hW
  have h1 : 998 / 1000 * |val g| ≤ |Mathri.Real.cbrt (val x)| := by
    rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
    have := mul_le_mul_of_nonneg_left hW'.1 g0
    linarith only [this, g0]
  have hu := ulp_ge (Mathri.Real.cbrt (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [← hv] at tot
  refine tot.trans ?_
  rw [show (2 : ℝ) ^ (15 : ℤ) = 2 ^ 15 by norm_num]
  linarith only [hu, h1, g0]

/-- **The program keeps the promise within `2^p` ulp, `p ≥ 15`, in every mode.** -/
theorem anyFn_spec {p : ℤ} (hp : 15 ≤ p) (m : Mode) : CbrtSpec64 (anyFn.runM m) p := by
  obtain ⟨hin, e1, e2, e3, e4⟩ := CR.Any.any (p := p) (le_trans (by norm_num) hp) m
  have hslow : ∀ {x : Binary64}, ¬ (Fin64 x ∧ val x ≠ 0) → anyFn.runM m x = fn.runM m x := by
    intro x hx
    rw [anyFn_runM, ite_eq_right]
    intro h
    obtain ⟨fx, h0, -⟩ := w_red h
    exact hx ⟨fx, h0⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [anyFn_runM]
    split_ifs with h
    · obtain ⟨f, e⟩ := vM_err m h
      refine ⟨f, e.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) ?_)⟩
      exact le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
    · exact hin x hx
  · rw [hslow (fun h => absurd h.1 (by decide))]; exact e1
  · rw [hslow (fun h => absurd h.1 (by decide))]; exact e2
  · rw [hslow (fun h => sp64_nan_not_fin hx h.1)]; exact e3 x hx
  · rw [hslow (fun h => h.2 h0)]; exact e4 x hx h0

/-- The entry of a tier. -/
def alt (c : CertifiedCbrt) (hp : 15 ≤ c.p) (thm : String) : AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt c, anyFn,
    Any.finBound, fun m _ => Any.alt_spec c.sound (fun m' => anyFn_spec hp m') m, thm⟩

/-- For `mathri_cbrt_p24` without FMA, in place of `Mathri.Cbrt.F64.P24.Gen.altNoFma`. -/
def p24 : AltMode64 := alt P24.Gen.p24NoFma (by decide) "Mathri.Cbrt.F64.AnyMode.NoFma.p24"

/-- For `mathri_cbrt_p15` without FMA, in place of `Mathri.Cbrt.F64.P15.Gen.altNoFma`. -/
def p15 : AltMode64 := alt P15.Gen.p15NoFma (by decide) "Mathri.Cbrt.F64.AnyMode.NoFma.p15"

/-- For `mathri_cbrt_p24` with FMA. -/
def p24Fma : AltMode64 := alt P24.Gen.p24 (by decide) "Mathri.Cbrt.F64.AnyMode.NoFma.p24Fma"

/-- For `mathri_cbrt_p15` with FMA. -/
def p15Fma : AltMode64 := alt P15.Gen.p15 (by decide) "Mathri.Cbrt.F64.AnyMode.NoFma.p15Fma"

end Mathri.Cbrt.F64.AnyMode.NoFma
