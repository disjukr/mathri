/-
The reductions of the FMA-free `asinh`, `acosh` and `atanh` in any rounding mode:
`th + tl ~= a + sqrt(1 + a^2)`, `x + sqrt(x^2 - 1)` and `q + ql ~= (1 + a)/(1 - a)`. A product's error
is Dekker's (`Mathri.F64.peM`), so every residual has the value of the one with FMA.
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Fn
public import Mathri.Asinh.F64.AnyMode.AsinhFn
public import Mathri.Asinh.F64.AnyMode.AcoshFn
public import Mathri.Asinh.F64.AnyMode.AtanhFn
import Mathri.Asinh.F64.AnyMode.AsinhPath
import Mathri.Asinh.F64.AnyMode.AcoshPath
import Mathri.Asinh.F64.AnyMode.AtanhErr
import Mathri.Asinh.F64.RedSpec
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt

@[expose] public section

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `(th, tl) ~= a + sqrt(1 + a^2)`. -/
noncomputable def nsT (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let a2h := ExecFloat.Binary.mul a a m
  let a2l := peM m false a a a2h
  let s := asmOne m a2h
  let r := ExecFloat.Binary.sqrt s.1 m
  let p := ExecFloat.Binary.mul r r m
  let rl := ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub s.1 p m) (peM m false r r p) m)
      (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m
  let th := ExecFloat.Binary.add r a m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub a (ExecFloat.Binary.sub th r m) m) rl m)

/-- `sqrt(x^2 - 1)` as `(r, rl)`. -/
noncomputable def ncR (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.sub x (d64 wOne64) m
  let a2h := ExecFloat.Binary.mul u u m
  let a2l := peM m false u u a2h
  let s := acmTwo m a2h (ExecFloat.Binary.add u u m)
  let r := ExecFloat.Binary.sqrt s.1 m
  let p := ExecFloat.Binary.mul r r m
  (r, ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub s.1 p m) (peM m false r r p) m)
      (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m)

/-- `(th, tl) ~= x + sqrt(x^2 - 1)`. -/
noncomputable def ncT (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let th := ExecFloat.Binary.add x (ncR m x).1 m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub (ncR m x).1 (ExecFloat.Binary.sub th x m) m)
    (ncR m x).2 m)

/-- `(q, ql) ~= (1 + a)/(1 - a)`. -/
noncomputable def naT (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let nh := ExecFloat.Binary.add (d64 wOne64) a m
  let nl := ExecFloat.Binary.sub a (ExecFloat.Binary.sub nh (d64 wOne64) m) m
  let dh := ExecFloat.Binary.sub (d64 wOne64) a m
  let dl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wOne64) dh m) a m
  let q := ExecFloat.Binary.div nh dh m
  let p := ExecFloat.Binary.mul q dh m
  let r := ExecFloat.Binary.sub (ExecFloat.Binary.sub nh p m) (peM m false q dh p) m
  (q, ExecFloat.Binary.div
    (ExecFloat.Binary.sub (ExecFloat.Binary.add r nl m) (ExecFloat.Binary.mul q dl m) m) dh m)

theorem asnNfTIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    (asnNfTIR (Γ := Γ)).evalM m pool (.cons a ρ) = ((nsT m a).2, (nsT m a).1, ()) := by
  unfold nsT asmOne asnNfTIR
  simp only [Exp.evalM, Env.get, peIR_evalM, decide_eq_true_eq]

theorem acnNfTIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (acnNfTIR (Γ := Γ)).evalM m pool (.cons x ρ) = ((ncT m x).2, (ncT m x).1, ()) := by
  unfold ncT ncR acmTwo acnNfTIR
  simp only [Exp.evalM, Env.get, peIR_evalM, decide_eq_true_eq]

theorem atnNfTIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    (atnNfTIR (Γ := Γ)).evalM m pool (.cons a ρ) = ((naT m a).2, (naT m a).1, ()) := by
  unfold naT atnNfTIR
  simp only [Exp.evalM, Env.get, peIR_evalM]

/-! ## The residual -/

private theorem b1023' {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem w52 : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

/-- **The residual `s - ab` near `s`**, without FMA: rounded once, as `fma(-a, b, s)` is. -/
private theorem nf_resid (m : Mode) {s a b : Binary64} (fs : Fin64 s) (fa : Fin64 a) (fb : Fin64 b)
    (hs : 1 / 2 ^ 100 ≤ val s) (hs' : |val s| ≤ 2 ^ (1023 : ℤ)) (ha : |val a| ≤ 2 ^ (100 : ℤ))
    (hb : |val b| ≤ 2 ^ (100 : ℤ)) (ha0 : val a = 0 ∨ (2 : ℝ) ^ (-100 : ℤ) ≤ |val a|)
    (hb0 : val b = 0 ∨ (2 : ℝ) ^ (-100 : ℤ) ≤ |val b|)
    (hr : |val s - val a * val b| ≤ 1 / 2 ^ 40 * val s) :
    let p := ExecFloat.Binary.mul a b m
    Fin64 (ExecFloat.Binary.sub (ExecFloat.Binary.sub s p m) (peM m false a b p) m) ∧
      val (ExecFloat.Binary.sub (ExecFloat.Binary.sub s p m) (peM m false a b p) m) =
        Model.roundAt fmt (val s - val a * val b) m := by
  intro p
  have h100 : (2 : ℝ) ^ (100 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, fpe, vpe⟩ := peM_spec m false fa fb
    (ha0.imp_right (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))) (ha.trans h100)
    (hb0.imp_right (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))) (hb.trans h100)
  have hab : |val a * val b| ≤ 2 ^ 200 := by
    rw [abs_mul]
    have := mul_le_mul ha hb (abs_nonneg _) (by positivity)
    exact this.trans (by norm_num)
  obtain ⟨-, ep⟩ := mulM_err m fa fb (b1023' hab)
  have ep' := weakM ep
  rw [w52] at ep'
  change Fin64 p at fp
  change |val p - val a * val b| ≤ _ at ep'
  have hab' : |val a * val b - val s| ≤ 1 / 2 ^ 40 * val s := by rwa [abs_sub_comm]
  have hab2 : |val a * val b| ≤ 2 * val s := by
    have := abs_le.1 hab'
    exact abs_le.2 ⟨by linarith only [this.1, hs], by linarith only [this.2, hs]⟩
  have hp : |val p - val s| ≤ 1 / 2 ^ 38 * val s := by
    have h1 := abs_sub_le (val p) (val a * val b) (val s)
    linarith only [h1, ep', hab', hab2, hs]
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hsp : |val s - val p| ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ hs'
    rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by norm_num) hs : (0 : ℝ) < val s)]
    exact hp.trans (by linarith only [hs])
  obtain ⟨fd, vd⟩ := subM_spec m fs fp hsp
  have hg : OnGrid (val s - val p) := by
    rw [← sterbenz (onGrid_val fs) (onGrid_val fp) (by linarith only [p1, p2, hs])
      (by linarith only [p1, p2, hs])]
    exact onGrid_roundAt _
  have hst : Model.roundAt fmt (val s - val p) m = val s - val p := roundAtM_of_onGrid m hg
  rw [hst] at vd
  have e : val (ExecFloat.Binary.sub s p m) - val (peM m false a b p) = val s - val a * val b := by
    rw [vd]
    rw [show val (peM m false a b p) = val a * val b - val p from vpe]; ring
  have hsub : |val (ExecFloat.Binary.sub s p m) - val (peM m false a b p)| ≤ 2 ^ (1023 : ℤ) := by
    rw [e]
    refine hr.trans (le_trans ?_ hs')
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hs : (0 : ℝ) < val s)]
    linarith only [hs]
  obtain ⟨fr, vr⟩ := subM_spec m fd fpe hsub
  exact ⟨fr, by rw [vr, e]⟩

/-! ## `asinh` and `acosh`: the values of the reductions with FMA -/

private theorem bd {x : ℝ} (h : |x| ≤ 2 ^ 150) : |x| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

/-- A sum in the mode `m`, bounded. -/
private theorem nf_add (m : Mode) {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (h : A + B ≤ 2 ^ 140) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      val (ExecFloat.Binary.add a b m) = Model.roundAt fmt (val a + val b) m ∧
        |val (ExecFloat.Binary.add a b m)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add ha hb)
  have hp' : |val a + val b| ≤ 2 ^ (1023 : ℤ) := bd (hp.trans (h.trans (by norm_num)))
  obtain ⟨f, v⟩ := addM_spec m fa fb hp'
  obtain ⟨-, e⟩ := addM_err m fa fb hp'
  refine ⟨f, v, (abs_le_of_sub e).trans ?_⟩
  have h1 : 2 * u * |val a + val b| ≤ |val a + val b| := by
    have : 2 * u ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq (one_mul _)
  have h2 : 2 * η ≤ 1 := by norm_num
  linarith only [h1, h2, hp]

private theorem nf_sub (m : Mode) {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (h : A + B ≤ 2 ^ 140) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      val (ExecFloat.Binary.sub a b m) = Model.roundAt fmt (val a - val b) m ∧
        |val (ExecFloat.Binary.sub a b m)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add ha hb)
  have hp' : |val a - val b| ≤ 2 ^ (1023 : ℤ) := bd (hp.trans (h.trans (by norm_num)))
  obtain ⟨f, v⟩ := subM_spec m fa fb hp'
  obtain ⟨-, e⟩ := subM_err m fa fb hp'
  refine ⟨f, v, (abs_le_of_sub e).trans ?_⟩
  have h1 : 2 * u * |val a - val b| ≤ |val a - val b| := by
    have : 2 * u ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq (one_mul _)
  have h2 : 2 * η ≤ 1 := by norm_num
  linarith only [h1, h2, hp]

/-- **The square root of `sh` and its correction**: the values of the ones with FMA. -/
private theorem nf_sqrt (m : Mode) {sh sl e e' : Binary64} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fe : Fin64 e) (fe' : Fin64 e') (ee : val e = val e') (h1 : 1 / 2 ^ 51 ≤ val sh) (h2 : val sh ≤ 2 ^ 60)
    (hsl : |val sl| ≤ 2 ^ 62) (he : |val e| ≤ 2 ^ 62) :
    let r := ExecFloat.Binary.sqrt sh m
    let rl := ExecFloat.Binary.div
      (ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.sub sh
        (ExecFloat.Binary.mul r r m) m) (peM m false r r (ExecFloat.Binary.mul r r m)) m)
        (ExecFloat.Binary.add sl e m) m) (ExecFloat.Binary.add r r m) m
    let rl' := ExecFloat.Binary.div
      (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r sh m) (ExecFloat.Binary.add sl e' m) m)
      (ExecFloat.Binary.add r r m) m
    Fin64 r ∧ 1 / 2 ^ 26 ≤ val r ∧ val r ≤ 2 ^ 31 ∧ Fin64 rl ∧ Fin64 rl' ∧ val rl = val rl' ∧
      |val rl| ≤ 2 ^ 100 := by
  intro r rl rl'
  have h0 : 0 ≤ val sh := le_trans (by norm_num) h1
  obtain ⟨fr, vr⟩ := sqrtM_spec m fsh h0
  obtain ⟨-, er⟩ := sqrtM_err m fsh h0
  change Fin64 r at fr
  change val r = _ at vr
  change |val r - _| ≤ _ at er
  have g1 : OnGrid (1 / 2 ^ 26 : ℝ) := by
    have := onGrid_of_int 1 (-26) (by norm_num) (by norm_num)
    simpa using this
  have g25 : OnGrid (1 / 2 ^ 25 : ℝ) := by
    have := onGrid_of_int 1 (-25) (by norm_num) (by norm_num)
    simpa using this
  have hq1 : 1 / 2 ^ 26 ≤ Real.sqrt (val sh) := by
    rw [show (1 : ℝ) / 2 ^ 26 = Real.sqrt (1 / 2 ^ 52) by
      rw [show (1 : ℝ) / 2 ^ 52 = (1 / 2 ^ 26) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) h1)
  have q0 : 0 ≤ Real.sqrt (val sh) := Real.sqrt_nonneg _
  have r1 : 1 / 2 ^ 26 ≤ val r := by
    have := Model.roundAt_mono fmt hq1 m
    rwa [roundAtM_of_onGrid m g1, ← vr] at this
  set q := Real.sqrt (val sh) with hqd
  have qq : q * q = val sh := Real.mul_self_sqrt h0
  have q30 : q ≤ 2 ^ 30 := by
    rw [hqd, show (2 : ℝ) ^ 30 = Real.sqrt (2 ^ 60) by
      rw [show (2 : ℝ) ^ 60 = (2 ^ 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h2
  have er' : |val r - q| ≤ 1 / 2 ^ 50 * q := by
    rw [abs_of_nonneg q0, u_eq] at er
    have h3 : 2 * η ≤ 1 / 2 ^ 90 := by unfold η; norm_num
    linarith only [er, h3, hq1]
  have r2 : val r ≤ 2 ^ 31 := by
    have := (abs_le.1 er').2; linarith only [this, q30]
  have hres : |val sh - val r * val r| ≤ 1 / 2 ^ 40 * val sh := by
    have e1 : val sh - val r * val r = -(val r - q) * (val r + q) := by rw [← qq]; ring
    have b2 : |val r + q| ≤ 3 * q := by
      rw [abs_of_nonneg (by linarith only [r1, q0])]
      have := (abs_le.1 er').2; linarith only [this, q0]
    rw [e1, abs_mul, abs_neg, ← qq]
    have := mul_le_mul er' b2 (abs_nonneg _) (by linarith only [q0])
    have q2 := mul_nonneg q0 q0
    linarith only [this, q2]
  have hr100 : |val r| ≤ 2 ^ (100 : ℤ) := by
    rw [abs_of_nonneg (le_trans (by norm_num) r1)]; exact r2.trans (by norm_num)
  have hr14 : (2 : ℝ) ^ (-100 : ℤ) ≤ |val r| := by
    rw [abs_of_nonneg (le_trans (by norm_num) r1)]
    exact le_trans (by norm_num) r1
  obtain ⟨fres, vres⟩ := nf_resid m (s := sh) (a := r) (b := r) fsh fr fr
    (le_trans (by norm_num) h1) (bd (by rw [abs_of_nonneg h0]; exact h2.trans (by norm_num))) hr100
    hr100 (Or.inr hr14) (Or.inr hr14) hres
  obtain ⟨ff, vf⟩ := fmaM_val m (neg_fin fr) fr fsh (by
    rw [val_neg fr, show -val r * val r + val sh = val sh - val r * val r by ring]
    refine bd (hres.trans ?_); linarith only [h2, h0])
  rw [val_neg fr, show -val r * val r + val sh = val sh - val r * val r by ring] at vf
  set X := ExecFloat.Binary.sub (ExecFloat.Binary.sub sh (ExecFloat.Binary.mul r r m) m)
    (peM m false r r (ExecFloat.Binary.mul r r m)) m with hXd
  set Y := ExecFloat.Binary.fma (-r) r sh m with hYd
  have eXY : val X = val Y := by rw [vres, vf]
  have bX : |val X| ≤ 2 ^ 62 := by
    rw [vres]
    have h3 := roundAtM_err m (val sh - val r * val r)
    have h4 := abs_le_of_sub h3
    have h5 : 2 * u * |val sh - val r * val r| ≤ |val sh - val r * val r| := by
      have : 2 * u ≤ 1 := by norm_num
      exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq (one_mul _)
    have h6 : 2 * η ≤ 1 := by norm_num
    linarith only [h4, h5, h6, hres, h2, h0]
  obtain ⟨fs1, vs1, bs1⟩ := nf_add m fsl fe hsl he (by norm_num)
  obtain ⟨fs2, vs2, -⟩ := nf_add m (B := 2 ^ 62) fsl fe' hsl (ee ▸ he) (by norm_num)
  have es : val (ExecFloat.Binary.add sl e m) = val (ExecFloat.Binary.add sl e' m) := by
    rw [vs1, vs2, ee]
  obtain ⟨fn1, vn1, bn1⟩ := nf_add m fres fs1 bX bs1 (by norm_num)
  obtain ⟨fn2, vn2, -⟩ := nf_add m (A := 2 ^ 62) ff fs2 (eXY ▸ bX) (es ▸ bs1) (by norm_num)
  have en : val (ExecFloat.Binary.add X (ExecFloat.Binary.add sl e m) m) =
      val (ExecFloat.Binary.add Y (ExecFloat.Binary.add sl e' m) m) := by
    rw [vn1, vn2, eXY, es]
  have br : |val r| ≤ 2 ^ 31 := by rw [abs_of_nonneg (le_trans (by norm_num) r1)]; exact r2
  obtain ⟨fd, vd, -⟩ := nf_add m fr fr br br (by norm_num)
  have d1 : 1 / 2 ^ 25 ≤ val (ExecFloat.Binary.add r r m) := by
    have := Model.roundAt_mono fmt (show (1 / 2 ^ 25 : ℝ) ≤ val r + val r by
      have h : (1 : ℝ) / 2 ^ 25 = 1 / 2 ^ 26 + 1 / 2 ^ 26 := by norm_num
      linarith only [r1, h]) m
    rwa [roundAtM_of_onGrid m g25, ← vd] at this
  have dp : 0 < val (ExecFloat.Binary.add r r m) := lt_of_lt_of_le (by norm_num) d1
  have dne : val (ExecFloat.Binary.add r r m) ≠ 0 := dp.ne'
  have bq : |val (ExecFloat.Binary.add X (ExecFloat.Binary.add sl e m) m) /
      val (ExecFloat.Binary.add r r m)| ≤ 2 ^ 92 := by
    rw [abs_div, abs_of_pos dp, div_le_iff₀ dp]
    exact bn1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left d1 (by positivity)))
  obtain ⟨g1', w1⟩ := divM_spec m fn1 fd dne (bd (bq.trans (by norm_num)))
  obtain ⟨g2', w2⟩ := divM_spec m fn2 fd dne (bd (by rw [← en]; exact bq.trans (by norm_num)))
  have erl : val rl = val rl' := by
    change val (ExecFloat.Binary.div _ _ m) = val (ExecFloat.Binary.div _ _ m)
    rw [w1, w2, en]
  refine ⟨fr, r1, r2, g1', g2', erl, ?_⟩
  change |val (ExecFloat.Binary.div _ _ m)| ≤ _
  rw [w1]
  have h3 := abs_le_of_sub (roundAtM_err m (val (ExecFloat.Binary.add X
    (ExecFloat.Binary.add sl e m) m) / val (ExecFloat.Binary.add r r m)))
  have h5 : 2 * u * |val (ExecFloat.Binary.add X (ExecFloat.Binary.add sl e m) m) /
      val (ExecFloat.Binary.add r r m)| ≤ |val (ExecFloat.Binary.add X
        (ExecFloat.Binary.add sl e m) m) / val (ExecFloat.Binary.add r r m)| := by
    have : 2 * u ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq (one_mul _)
  have h6 : 2 * η ≤ 1 := by norm_num
  linarith only [h3, h5, h6, bq]

/-- The error of a square, without and with FMA. -/
private theorem nf_sq (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : val a = 0 ∨ 1 / 2 ^ 100 ≤ |val a|)
    (ha : |val a| ≤ 2 ^ 26) :
    let p := ExecFloat.Binary.mul a a m
    Fin64 p ∧ |val p| ≤ 2 ^ 54 ∧ Fin64 (peM m false a a p) ∧
      Fin64 (ExecFloat.Binary.fma a a (-p) m) ∧
      val (peM m false a a p) = val (ExecFloat.Binary.fma a a (-p) m) ∧
      |val (peM m false a a p)| ≤ 2 ^ 55 := by
  intro p
  have h500 : |val a| ≤ 2 ^ (500 : ℤ) := ha.trans (by
    rw [show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h484 : val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val a| := ha0.imp_right (le_trans (by
    rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fp, fpe, vpe⟩ := peM_spec m false fa fa h484 h500 h484 h500
  have haa : |val a * val a| ≤ 2 ^ 52 := by
    rw [abs_mul]
    exact (mul_le_mul ha ha (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨-, ep⟩ := mulM_err m fa fa (bd (haa.trans (by norm_num)))
  have bp : |val p| ≤ 2 ^ 54 := by
    refine (abs_le_of_sub ep).trans ?_
    have h1 : 2 * u * |val a * val a| ≤ |val a * val a| := by
      have : 2 * u ≤ 1 := by norm_num
      exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq (one_mul _)
    have h2 : 2 * η ≤ 1 := by norm_num
    linarith only [h1, h2, haa]
  have be : |val (peM m false a a p)| ≤ 2 ^ 55 := by
    change |val (peM m false a a (ExecFloat.Binary.mul a a m))| ≤ _
    rw [vpe]
    change |val a * val a - val p| ≤ _
    exact (abs_sub _ _).trans (by linarith only [haa, bp])
  obtain ⟨ff, vf⟩ := fmaM_val m fa fa (neg_fin fp) (by
    rw [val_neg fp, ← sub_eq_add_neg]
    refine bd ((abs_sub _ _).trans ?_); change _ + |val p| ≤ _; linarith only [haa, bp])
  refine ⟨fp, bp, fpe, ff, ?_, be⟩
  have e : val (peM m false a a p) = val a * val a - val p := vpe
  rw [e]
  change _ = val (ExecFloat.Binary.fma a a (-p) m)
  change val (ExecFloat.Binary.fma a a (-p) m) = _ at vf
  rw [vf, val_neg fp, ← sub_eq_add_neg, roundAtM_of_onGrid m]
  rw [← e]; exact onGrid_val fpe

/-- **The reduction of `asinh`** in the mode `m`: `th + tl` within `T/2^94` of `T = a + √(1 + a²)`. -/
theorem nsT_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (nsT m a).1 ∧ Fin64 (nsT m a).2 ∧ |val (nsT m a).2| ≤ val (nsT m a).1 / 2 ^ 47 ∧
      |val (nsT m a).1 + val (nsT m a).2 - (val a + √(1 + val a ^ 2))| ≤
        (val a + √(1 + val a ^ 2)) / 2 ^ 94 := by
  suffices h : Fin64 (nsT m a).1 ∧ Fin64 (nsT m a).2 ∧ val (nsT m a).1 = val (asmT m a).1 ∧
      val (nsT m a).2 = val (asmT m a).2 by
    obtain ⟨f1, f2, e1, e2⟩ := h
    obtain ⟨-, -, b1, b2⟩ := asmT_spec m fa ha0 ha1
    rw [e1, e2]; exact ⟨f1, f2, b1, b2⟩
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have ba : |val a| ≤ 2 ^ 26 := by
    rw [abs_of_pos hA]; exact ha1.trans (by norm_num)
  have ha100 : val a = 0 ∨ 1 / 2 ^ 100 ≤ |val a| := Or.inr (by
    rw [abs_of_pos hA]; exact le_trans (by norm_num) ha0)
  obtain ⟨fp, bp, fpe, ff, epe, bpe⟩ := nf_sq m fa ha100 ba
  set a2h := ExecFloat.Binary.mul a a m with ha2
  have p0 : 0 ≤ val a2h := by
    have := Model.roundAt_mono fmt (mul_self_nonneg (val a)) m
    rw [roundAtM_of_onGrid m onGrid_zero, ← (mulM_spec m fa fa (bd (by
      rw [abs_mul]
      exact (mul_le_mul ba ba (abs_nonneg _) (by positivity)).trans (by norm_num)))).2] at this
    exact this
  obtain ⟨f1, v1⟩ := w1_spec
  -- `sh + sl`
  have hbs : ∀ bg sm : Binary64, Fin64 bg → Fin64 sm → 1 ≤ val bg + val sm → 0 ≤ val bg →
      0 ≤ val sm → val bg ≤ 2 ^ 54 → val sm ≤ 2 ^ 54 →
      let sh := ExecFloat.Binary.add bg sm m
      let sl := ExecFloat.Binary.sub sm (ExecFloat.Binary.sub sh bg m) m
      Fin64 sh ∧ 1 ≤ val sh ∧ val sh ≤ 2 ^ 60 ∧ Fin64 sl ∧ |val sl| ≤ 2 ^ 62 := by
    intro bg sm fbg fsm h1 b0 s0 b1 s1 sh sl
    have abg : |val bg| ≤ 2 ^ 54 := by rwa [abs_of_nonneg b0]
    have asm' : |val sm| ≤ 2 ^ 54 := by rwa [abs_of_nonneg s0]
    obtain ⟨fsh, vsh, bsh⟩ := nf_add m fbg fsm abg asm' (by norm_num)
    have g1 : OnGrid (1 : ℝ) := by rw [← v1]; exact onGrid_val f1
    have sh1 : 1 ≤ val sh := by
      have := Model.roundAt_mono fmt h1 m
      rwa [roundAtM_of_onGrid m g1, ← vsh] at this
    obtain ⟨fd, -, bd'⟩ := nf_sub m fsh fbg bsh abg (by norm_num)
    obtain ⟨fsl, -, bsl⟩ := nf_sub m fsm fd asm' bd' (by norm_num)
    exact ⟨fsh, sh1, (le_abs_self _).trans (bsh.trans (by norm_num)), fsl, bsl.trans (by norm_num)⟩
  have hs : Fin64 (asmOne m a2h).1 ∧ 1 ≤ val (asmOne m a2h).1 ∧ val (asmOne m a2h).1 ≤ 2 ^ 60 ∧
      Fin64 (asmOne m a2h).2 ∧ |val (asmOne m a2h).2| ≤ 2 ^ 62 := by
    unfold asmOne
    dsimp only
    have p54 : val a2h ≤ 2 ^ 54 := (le_abs_self _).trans bp
    by_cases h : a2h < d64 wOne64
    · simp only [h, ite_true]
      exact hbs _ _ f1 fp (by rw [v1]; linarith only [p0]) (by rw [v1]; exact zero_le_one) p0
        (by rw [v1]; norm_num) p54
    · simp only [h, ite_false]
      exact hbs _ _ fp f1 (by rw [v1]; linarith only [p0]) p0 (by rw [v1]; exact zero_le_one) p54
        (by rw [v1]; norm_num)
  obtain ⟨fsh, sh1, sh2, fsl, bsl⟩ := hs
  obtain ⟨fr, r1, r2, frl, frl', erl, brl⟩ := nf_sqrt m fsh fsl fpe ff epe
    (le_trans (by norm_num) sh1) sh2 bsl (bpe.trans (by norm_num))
  have br : |val (ExecFloat.Binary.sqrt (asmOne m a2h).1 m)| ≤ 2 ^ 31 := by
    rw [abs_of_nonneg (le_trans (by norm_num) r1)]; exact r2
  have ba' : |val a| ≤ 2 ^ 31 := ba.trans (by norm_num)
  obtain ⟨fth, -, bth⟩ := nf_add m fr fa br ba' (by norm_num)
  obtain ⟨fd, -, bd'⟩ := nf_sub m fth fr bth br (by norm_num)
  obtain ⟨fe, -, be⟩ := nf_sub m fa fd ba' bd' (by norm_num)
  obtain ⟨g1, w1, -⟩ := nf_add m (B := 2 ^ 100) fe frl be brl (by norm_num)
  obtain ⟨-, w2, -⟩ := nf_add m (B := 2 ^ 100) fe frl' be (erl ▸ brl) (by norm_num)
  refine ⟨fth, g1, rfl, ?_⟩
  change val (ExecFloat.Binary.add _ _ m) = val (ExecFloat.Binary.add _ _ m)
  exact w1.trans ((by rw [erl]) : _ = _) |>.trans w2.symm

/-- **The reduction of `acosh`** in the mode `m`: `th + tl` within `T/2^94` of
`T = x + √(x² - 1)`. -/
theorem ncT_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hx1 : val x ≤ 2 ^ 25) :
    Fin64 (ncT m x).1 ∧ Fin64 (ncT m x).2 ∧ |val (ncT m x).2| ≤ val (ncT m x).1 / 2 ^ 47 ∧
      |val (ncT m x).1 + val (ncT m x).2 - (val x + √(val x ^ 2 - 1))| ≤
        (val x + √(val x ^ 2 - 1)) / 2 ^ 94 := by
  suffices h : Fin64 (ncT m x).1 ∧ Fin64 (ncT m x).2 ∧ val (ncT m x).1 = val (acmT m x).1 ∧
      val (ncT m x).2 = val (acmT m x).2 by
    obtain ⟨f1, f2, e1, e2⟩ := h
    obtain ⟨-, -, b1, b2⟩ := acmT_spec m fx hx0 hx1
    rw [e1, e2]; exact ⟨f1, f2, b1, b2⟩
  obtain ⟨f1, v1⟩ := w1_spec
  have hX : 0 ≤ val x := le_trans (by norm_num) hx0
  have bx : |val x| ≤ 2 ^ 26 := by rw [abs_of_nonneg hX]; exact hx1.trans (by norm_num)
  have b1 : |val (d64 wOne64)| ≤ 1 := by rw [v1, abs_one]
  obtain ⟨fu, vu, -⟩ := nf_sub m fx f1 bx b1 (by norm_num)
  set uu := ExecFloat.Binary.sub x (d64 wOne64) m with huu
  have g52 : OnGrid (1 / 2 ^ 52 : ℝ) := by
    have := onGrid_of_int 1 (-52) (by norm_num) (by norm_num)
    simpa using this
  have g25 : OnGrid (2 ^ 25 : ℝ) := by
    have := onGrid_of_int 1 25 (by norm_num) (by norm_num)
    simpa using this
  have u0 : 1 / 2 ^ 52 ≤ val uu := by
    have := Model.roundAt_mono fmt (show (1 / 2 ^ 52 : ℝ) ≤ val x - val (d64 wOne64) by
      rw [v1]; linarith only [hx0]) m
    rwa [roundAtM_of_onGrid m g52, ← vu] at this
  have u1 : val uu ≤ 2 ^ 25 := by
    have := Model.roundAt_mono fmt (show val x - val (d64 wOne64) ≤ (2 ^ 25 : ℝ) by
      rw [v1]; linarith only [hx1]) m
    rwa [roundAtM_of_onGrid m g25, ← vu] at this
  have up : 0 < val uu := lt_of_lt_of_le (by norm_num) u0
  have bu : |val uu| ≤ 2 ^ 26 := by rw [abs_of_pos up]; exact u1.trans (by norm_num)
  obtain ⟨fp, bp, fpe, ff, epe, bpe⟩ := nf_sq m fu
    (Or.inr (by rw [abs_of_pos up]; exact le_trans (by norm_num) u0)) bu
  set a2h := ExecFloat.Binary.mul uu uu m with ha2
  have p0 : 0 ≤ val a2h := by
    have := Model.roundAt_mono fmt (mul_self_nonneg (val uu)) m
    rw [roundAtM_of_onGrid m onGrid_zero, ← (mulM_spec m fu fu (bd (by
      rw [abs_mul]
      exact (mul_le_mul bu bu (abs_nonneg _) (by positivity)).trans (by norm_num)))).2] at this
    exact this
  obtain ⟨fv, vv, -⟩ := nf_add m fu fu bu bu (by norm_num)
  set v := ExecFloat.Binary.add uu uu m with hv
  have v51 : OnGrid (1 / 2 ^ 51 : ℝ) := by
    have := onGrid_of_int 1 (-51) (by norm_num) (by norm_num)
    simpa using this
  have v26 : OnGrid (2 ^ 26 : ℝ) := by
    have := onGrid_of_int 1 26 (by norm_num) (by norm_num)
    simpa using this
  have vlo : 1 / 2 ^ 51 ≤ val v := by
    have := Model.roundAt_mono fmt (show (1 / 2 ^ 51 : ℝ) ≤ val uu + val uu by
      have h : (1 : ℝ) / 2 ^ 51 = 1 / 2 ^ 52 + 1 / 2 ^ 52 := by norm_num
      linarith only [u0, h]) m
    rwa [roundAtM_of_onGrid m v51, ← vv] at this
  have vhi : val v ≤ 2 ^ 26 := by
    have := Model.roundAt_mono fmt (show val uu + val uu ≤ (2 ^ 26 : ℝ) by
      have h : (2 : ℝ) ^ 26 = 2 ^ 25 + 2 ^ 25 := by norm_num
      linarith only [u1, h]) m
    rwa [roundAtM_of_onGrid m v26, ← vv] at this
  have v0 : 0 ≤ val v := le_trans (by norm_num) vlo
  have p54 : val a2h ≤ 2 ^ 54 := (le_abs_self _).trans bp
  -- `sh + sl`
  have hbs : ∀ bg sm : Binary64, Fin64 bg → Fin64 sm → 1 / 2 ^ 51 ≤ val bg + val sm → 0 ≤ val bg →
      0 ≤ val sm → val bg ≤ 2 ^ 54 → val sm ≤ 2 ^ 54 →
      let sh := ExecFloat.Binary.add bg sm m
      let sl := ExecFloat.Binary.sub sm (ExecFloat.Binary.sub sh bg m) m
      Fin64 sh ∧ 1 / 2 ^ 51 ≤ val sh ∧ val sh ≤ 2 ^ 60 ∧ Fin64 sl ∧ |val sl| ≤ 2 ^ 62 := by
    intro bg sm fbg fsm h1 b0 s0 b1' s1 sh sl
    have abg : |val bg| ≤ 2 ^ 54 := by rwa [abs_of_nonneg b0]
    have asm' : |val sm| ≤ 2 ^ 54 := by rwa [abs_of_nonneg s0]
    obtain ⟨fsh, vsh, bsh⟩ := nf_add m fbg fsm abg asm' (by norm_num)
    have sh1 : 1 / 2 ^ 51 ≤ val sh := by
      have := Model.roundAt_mono fmt h1 m
      rwa [roundAtM_of_onGrid m v51, ← vsh] at this
    obtain ⟨fd, -, bd'⟩ := nf_sub m fsh fbg bsh abg (by norm_num)
    obtain ⟨fsl, -, bsl⟩ := nf_sub m fsm fd asm' bd' (by norm_num)
    exact ⟨fsh, sh1, (le_abs_self _).trans (bsh.trans (by norm_num)), fsl, bsl.trans (by norm_num)⟩
  have hs : Fin64 (acmTwo m a2h v).1 ∧ 1 / 2 ^ 51 ≤ val (acmTwo m a2h v).1 ∧
      val (acmTwo m a2h v).1 ≤ 2 ^ 60 ∧ Fin64 (acmTwo m a2h v).2 ∧
      |val (acmTwo m a2h v).2| ≤ 2 ^ 62 := by
    unfold acmTwo
    dsimp only
    have v54 : val v ≤ 2 ^ 54 := vhi.trans (by norm_num)
    by_cases h : a2h < v
    · simp only [h, ite_true]
      exact hbs _ _ fv fp (by linarith only [p0, vlo]) v0 p0 v54 p54
    · simp only [h, ite_false]
      exact hbs _ _ fp fv (by linarith only [p0, vlo]) p0 v0 p54 v54
  obtain ⟨fsh, sh1, sh2, fsl, bsl⟩ := hs
  obtain ⟨fr, r1, r2, frl, frl', erl, brl⟩ := nf_sqrt m fsh fsl fpe ff epe sh1 sh2 bsl
    (bpe.trans (by norm_num))
  have br : |val (ExecFloat.Binary.sqrt (acmTwo m a2h v).1 m)| ≤ 2 ^ 31 := by
    rw [abs_of_nonneg (le_trans (by norm_num) r1)]; exact r2
  have bx' : |val x| ≤ 2 ^ 31 := bx.trans (by norm_num)
  obtain ⟨fth, -, bth⟩ := nf_add m fx fr bx' br (by norm_num)
  obtain ⟨fd, -, bd'⟩ := nf_sub m fth fx bth bx' (by norm_num)
  obtain ⟨fe, -, be⟩ := nf_sub m fr fd br bd' (by norm_num)
  obtain ⟨g1, w1, -⟩ := nf_add m (B := 2 ^ 100) fe frl be brl (by norm_num)
  obtain ⟨-, w2, -⟩ := nf_add m (B := 2 ^ 100) fe frl' be (erl ▸ brl) (by norm_num)
  refine ⟨fth, g1, rfl, ?_⟩
  change val (ExecFloat.Binary.add _ _ m) = val (ExecFloat.Binary.add _ _ m)
  exact w1.trans ((by rw [erl]) : _ = _) |>.trans w2.symm

/-! ## The reduction of `atanh` -/

/-- The real bound of the reduction of `atanh`. -/
private theorem naT_div {A NH NL DH DL Q R S Tq P QL E : ℝ} (hA0 : 0 ≤ A)
    (hA1 : A ≤ 1 - 1 / 2 ^ 53)
    (hNH : |NH - (1 + A)| ≤ 1 / 2 ^ 52 * |1 + A| + E)
    (hNL : |NL - (A - (NH - 1))| ≤ 1 / 2 ^ 52 * |A - (NH - 1)| + E)
    (hDH : |DH - (1 - A)| ≤ 1 / 2 ^ 52 * |1 - A| + E)
    (hDL : |DL - (1 - DH - A)| ≤ 1 / 2 ^ 52 * |1 - DH - A| + E)
    (hQ : |Q - NH / DH| ≤ 1 / 2 ^ 52 * |NH / DH| + E)
    (hR : |R - (-Q * DH + NH)| ≤ 1 / 2 ^ 52 * |-Q * DH + NH| + E)
    (hS : |S - (R + NL)| ≤ 1 / 2 ^ 52 * |R + NL| + E)
    (hTq : |Tq - Q * DL| ≤ 1 / 2 ^ 52 * |Q * DL| + E)
    (hP : |P - (S - Tq)| ≤ 1 / 2 ^ 52 * |S - Tq| + E)
    (hQL : |QL - P / DH| ≤ 1 / 2 ^ 52 * |P / DH| + E)
    (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 199) :
    |Q + QL - (1 + A) / (1 - A)| ≤ (1 + A) / (1 - A) / 2 ^ 96 ∧ |QL| ≤ Q / 2 ^ 47 ∧ 0 < Q := by
  obtain ⟨n1, n2, bNL, eN, bDD, d0, d1, bDL, eDL⟩ := atm_nd hA0 hA1 hNH hNL hDH hDL hE
  obtain ⟨bX1, q1, q2, hQ0, -⟩ := atm_q n1 n2 d0 d1 hQ hE0 hE
  have hD : 0 < DH := lt_of_lt_of_le (by norm_num) d0
  have hDA : (1 : ℝ) / 2 ^ 53 ≤ 1 - A := by linarith only [hA1]
  obtain ⟨dd1, dd2⟩ := abs_le.1 bDD
  -- `R`, `S`
  rw [show -Q * DH + NH = NH - Q * DH by ring] at hR
  have eR : |R - (NH - Q * DH)| ≤ 22 / 10 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left bX1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hR, this, hE]
  have bR : |R| ≤ 22 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub R (NH - Q * DH); linarith only [this, eR, bX1]
  have bRN : |R + NL| ≤ 43 / 10 / 2 ^ 52 := by
    have := abs_add_le R NL; linarith only [this, bR, bNL]
  have eS : |S - (R + NL)| ≤ 44 / 10 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left bRN (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hS, this, hE]
  have bS : |S| ≤ 44 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub S (R + NL); linarith only [this, eS, bRN]
  -- `Q·DL`
  have hQD : Q * (1 - A) ≤ 205 / 100 := by
    have := mul_le_mul_of_nonneg_left dd1 hQ0.le
    have k : Q * (101 / 100 * (1 - A) / 2 ^ 52) ≤ 1 / 2 ^ 40 * (Q * (1 - A)) := by
      have : 0 ≤ Q * (1 - A) := mul_nonneg hQ0.le (by linarith only [hDA])
      nlinarith only [this]
    nlinarith only [this, q2, k]
  have bQDL : |Q * DL| ≤ 210 / 100 / 2 ^ 52 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul_of_nonneg_left bDL hQ0.le
    have e : Q * (102 / 100 * (1 - A) / 2 ^ 52) = 102 / 100 / 2 ^ 52 * (Q * (1 - A)) := by ring
    linarith only [this, hQD, e]
  have eQDL : |Q * (DL + (DH - (1 - A)))| ≤ 22 / 10 / 2 ^ 104 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul_of_nonneg_left eDL hQ0.le
    have e : Q * (102 / 100 * (1 - A) / 2 ^ 104) = 102 / 100 / 2 ^ 104 * (Q * (1 - A)) := by ring
    linarith only [this, hQD, e]
  -- `P`
  have bX3 : |S - Q * DL| ≤ 655 / 100 / 2 ^ 52 := by
    have := abs_sub S (Q * DL); linarith only [this, bS, bQDL]
  have eTq : |Tq - Q * DL| ≤ 22 / 10 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left bQDL (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hTq, this, hE]
  have bST : |S - Tq| ≤ 656 / 100 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (S - Tq) (S - Q * DL)
    rw [show S - Tq - (S - Q * DL) = -(Tq - Q * DL) by ring, abs_neg] at this
    linarith only [this, eTq, bX3]
  have eP : |P - (S - Q * DL)| ≤ 9 / 2 ^ 104 := by
    have h1 := mul_le_mul_of_nonneg_left bST (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h2 := abs_sub_le P (S - Tq) (S - Q * DL)
    rw [show S - Tq - (S - Q * DL) = -(Tq - Q * DL) by ring, abs_neg] at h2
    linarith only [hP, h1, h2, eTq, hE]
  have bP : |P| ≤ 67 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub P (S - Q * DL); linarith only [this, eP, bX3]
  -- `QL`
  have kQL := atm_rel_mul hD hQL
  have eQL : |QL * DH - P| ≤ 68 / 10 / 2 ^ 104 := by
    have k1 := mul_le_mul_of_nonneg_left bP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have k2 := mul_le_mul_of_nonneg_left d1 hE0
    linarith only [kQL, k1, k2, hE]
  have bQL : |QL| * DH ≤ 68 / 10 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (QL * DH) P
    rw [abs_mul, abs_of_pos hD] at this
    linarith only [this, eQL, bP]
  have hQL0 := abs_nonneg QL
  refine ⟨?_, ?_, hQ0⟩
  · have bQLD : |QL| * (1 - A) ≤ 69 / 10 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left dd1 hQL0
      have k : |QL| * (101 / 100 * (1 - A) / 2 ^ 52) ≤ 1 / 2 ^ 40 * (|QL| * (1 - A)) := by
        have : 0 ≤ |QL| * (1 - A) := mul_nonneg hQL0 (by linarith only [hDA])
        nlinarith only [this]
      nlinarith only [this, bQL, k]
    have eQLD : |QL * ((1 - A) - DH)| ≤ 7 / 2 ^ 104 := by
      rw [abs_mul, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left bDD hQL0
      have e : |QL| * (101 / 100 * (1 - A) / 2 ^ 52) = 101 / 100 / 2 ^ 52 * (|QL| * (1 - A)) := by
        ring
      linarith only [this, bQLD, e]
    have e : (Q + QL) * (1 - A) - (1 + A) = (QL * DH - P) + (P - (S - Q * DL)) +
        (S - (R + NL)) + (R - (NH - Q * DH)) + (NH + NL - (1 + A)) -
        Q * (DL + (DH - (1 - A))) + QL * ((1 - A) - DH) := by ring
    have k : |(Q + QL) * (1 - A) - (1 + A)| ≤ (1 + A) / 2 ^ 96 * 1 := by
      rw [e]
      have a1 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH)) + (NH + NL - (1 + A)) - Q * (DL + (DH - (1 - A))))
        (QL * ((1 - A) - DH))
      have a2 := abs_sub ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH)) + (NH + NL - (1 + A))) (Q * (DL + (DH - (1 - A))))
      have a3 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)) +
        (R - (NH - Q * DH))) (NH + NL - (1 + A))
      have a4 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL)) + (S - (R + NL)))
        (R - (NH - Q * DH))
      have a5 := abs_add_le ((QL * DH - P) + (P - (S - Q * DL))) (S - (R + NL))
      have a6 := abs_add_le (QL * DH - P) (P - (S - Q * DL))
      linarith only [a1, a2, a3, a4, a5, a6, eQL, eP, eS, eR, eN, eQDL, eQLD, hA0]
    have hD0 : 0 < 1 - A := by linarith only [hDA]
    have hD0' := hD0.ne'
    have e2 : (1 + A) / (1 - A) / 2 ^ 96 * (1 - A) = (1 + A) / 2 ^ 96 * 1 := by field_simp
    rw [show Q + QL - (1 + A) / (1 - A) = ((Q + QL) * (1 - A) - (1 + A)) / (1 - A) by
      rw [eq_div_iff hD0', sub_mul, div_mul_cancel₀ _ hD0'], abs_div, abs_of_pos hD0,
      div_le_iff₀ hD0, e2]
    exact k
  · have k : |QL| * DH ≤ Q / 2 ^ 47 * DH := by
      have : Q / 2 ^ 47 * DH = (Q * DH) / 2 ^ 47 := by ring
      rw [this]; linarith only [bQL, q1]
    exact le_of_mul_le_mul_right k hD

set_option maxHeartbeats 1000000 in
/-- **The reduction of `atanh`** in the mode `m`, without FMA: `q + ql` within `t/2^96` of `t = (1 + a)/(1 - a)`. -/
theorem naT_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 28 ≤ val a)
    (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (naT m a).1 ∧ Fin64 (naT m a).2 ∧ 0 < val (naT m a).1 ∧
      |val (naT m a).2| ≤ val (naT m a).1 / 2 ^ 47 ∧
      |val (naT m a).1 + val (naT m a).2 - (1 + val a) / (1 - val a)| ≤
        (1 + val a) / (1 - val a) / 2 ^ 96 := by
  obtain ⟨f1, v1⟩ := w1_spec
  set A := val a with hAd
  have hA : 0 ≤ A := le_trans (by norm_num) ha0
  have hA1' : |A| ≤ |(1 : ℝ)| := by rw [abs_of_nonneg hA, abs_one]; linarith only [ha1]
  have g1 : OnGrid (1 : ℝ) := by rw [← v1]; exact onGrid_val f1
  have ga := onGrid_val fa
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(1 : ℝ)| := by norm_num
  unfold naT
  dsimp only
  -- `nh`, `nh - 1`, `nl`
  obtain ⟨fnh, vnh⟩ := addM_spec m f1 fa (b1023' (by
    rw [v1, abs_le]; constructor <;> linarith only [hA, ha1]))
  rw [v1] at vnh
  set nh := ExecFloat.Binary.add (d64 wOne64) a m
  have eNH := weakM (show |val nh - (1 + A)| ≤ 2 * u * |1 + A| + 2 * η by
    rw [vnh]; exact roundAtM_err m _)
  rw [w52] at eNH
  have gn : OnGrid (val nh - 1) := by
    have := onGrid_neg (f2s_first_onGrid m g1 ga hA1' h1000)
    rwa [← vnh, neg_sub] at this
  have bnh : |val nh| ≤ 3 := by
    have := abs_le.1 eNH
    rw [abs_of_nonneg (by linarith only [hA] : (0 : ℝ) ≤ 1 + A)] at this
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hA, ha1]
  obtain ⟨fd1, vd1⟩ := subM_exact m fnh f1 (b1023' (by
    rw [v1]; have := abs_sub (val nh) 1; rw [abs_one] at this; linarith only [this, bnh]))
    (by rw [v1]; exact gn)
  rw [v1] at vd1
  obtain ⟨fnl, enl⟩ := subM_err m fa fd1 (b1023' (by
    rw [vd1]; have k1 := abs_sub (val a) (val nh - 1)
    have k2 := abs_sub (val nh) 1; rw [abs_one] at k2 hA1'
    linarith only [k1, k2, bnh, hA1']))
  rw [vd1] at enl
  have eNL := weakM enl
  rw [w52] at eNL
  -- `dh`, `1 - dh`, `dl`
  obtain ⟨fdh, vdh⟩ := subM_spec m f1 fa (b1023' (by
    rw [v1, abs_le]; constructor <;> linarith only [hA, ha1]))
  rw [v1] at vdh
  set dh := ExecFloat.Binary.sub (d64 wOne64) a m
  have eDH := weakM (show |val dh - (1 - A)| ≤ 2 * u * |1 - A| + 2 * η by
    rw [vdh]; exact roundAtM_err m _)
  rw [w52] at eDH
  have gd : OnGrid (1 - val dh) := by
    have := f2s_first_onGrid m g1 (onGrid_neg ga) (by rwa [abs_neg]) h1000
    rwa [← sub_eq_add_neg, ← vdh] at this
  have bdh : |val dh| ≤ 3 := by
    have := abs_le.1 eDH
    rw [abs_of_nonneg (by linarith only [ha1] : (0 : ℝ) ≤ 1 - A)] at this
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hA, ha1]
  obtain ⟨fd2, vd2⟩ := subM_exact m f1 fdh (b1023' (by
    rw [v1]; have := abs_sub 1 (val dh); rw [abs_one] at this; linarith only [this, bdh]))
    (by rw [v1]; exact gd)
  rw [v1] at vd2
  obtain ⟨fdl, edl⟩ := subM_err m fd2 fa (b1023' (by
    rw [vd2]; have k1 := abs_sub (1 - val dh) (val a)
    have k2 := abs_sub 1 (val dh); rw [abs_one] at k2 hA1'
    linarith only [k1, k2, bdh, hA1']))
  rw [vd2] at edl
  have eDL := weakM edl
  rw [w52] at eDL
  set nl := ExecFloat.Binary.sub a (ExecFloat.Binary.sub nh (d64 wOne64) m) m
  set dl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wOne64) dh m) a m
  have hE : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 199 := le_rfl
  obtain ⟨n1, n2, bNL, -, -, d0, d1, bDL, -⟩ := atm_nd hA ha1 eNH eNL eDH eDL hE
  have hD : 0 < val dh := lt_of_lt_of_le (by norm_num) d0
  -- `q`
  have bq : |val nh / val dh| ≤ 2 ^ 57 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left d0 (by norm_num : (0 : ℝ) ≤ 2 ^ 57)
    rw [abs_le] at bnh; rw [abs_of_nonneg (by linarith only [n1])]
    linarith only [this, n2]
  obtain ⟨fq, eq⟩ := divM_err m fnh fdh hD.ne' (bq.trans (by norm_num))
  have eQ := weakM eq
  rw [w52] at eQ
  set q := ExecFloat.Binary.div nh dh m
  obtain ⟨bX1, q1, q2, hQ0, hQ57⟩ := atm_q n1 n2 d0 d1 eQ (by norm_num) hE
  have qlo : 1 / 4 ≤ val q := by
    have := mul_le_mul_of_nonneg_left d1 hQ0.le
    linarith only [this, q1, hQ0]
  -- `r`
  have br : |-val q * val dh + val nh| ≤ 1 := by
    rw [show -val q * val dh + val nh = val nh - val q * val dh by ring]
    exact bX1.trans (by norm_num)
  obtain ⟨fr, vr⟩ := nf_resid m (s := nh) (a := q) (b := dh) fnh fq fdh
    (by linarith only [n1]) (b1023' (by linarith only [bnh])) (by
      have hq1' : |val q| ≤ 2 ^ 57 := by rw [abs_of_pos hQ0]; exact hQ57
      exact hq1'.trans (by norm_num)) (by
      exact bdh.trans (by norm_num)) (Or.inr (by rw [abs_of_pos hQ0]; exact le_trans (by norm_num) qlo)) (Or.inr (by
      rw [abs_of_pos hD]; exact le_trans (by norm_num) d0))
    (bX1.trans (by
      have := mul_le_mul_of_nonneg_left n1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 40)
      linarith only [this]))
  have eR := weakM (show |val (ExecFloat.Binary.sub (ExecFloat.Binary.sub nh
      (ExecFloat.Binary.mul q dh m) m) (peM m false q dh (ExecFloat.Binary.mul q dh m)) m) -
      (-val q * val dh + val nh)| ≤
    2 * u * |-val q * val dh + val nh| + 2 * η by
      rw [vr, show val nh - val q * val dh = -val q * val dh + val nh by ring]
      exact roundAtM_err m _)
  rw [w52] at eR
  set r := ExecFloat.Binary.sub (ExecFloat.Binary.sub nh (ExecFloat.Binary.mul q dh m) m)
    (peM m false q dh (ExecFloat.Binary.mul q dh m)) m
  -- `S`
  have bR : |val r| ≤ 2 := by
    have := abs_le_of_sub eR; linarith only [this, br]
  obtain ⟨fS, eS⟩ := addM_err m fr fnl (b1023' (by
    have := abs_add_le (val r) (val nl); linarith only [this, bR, bNL]))
  have eS' := weakM eS
  rw [w52] at eS'
  set S := ExecFloat.Binary.add r nl m
  -- `P`
  have bS : |val S| ≤ 3 := by
    have := abs_le_of_sub eS'; have := abs_add_le (val r) (val nl)
    linarith only [‹|val S| ≤ _›, this, bR, bNL]
  have bQDL : |val q * val dl| ≤ 2 ^ 6 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul hQ57 bDL (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ 57 * (102 / 100 * (1 - A) / 2 ^ 52) ≤ 2 ^ 6 := by
      nlinarith only [hA]
    linarith only [this, h2]
  have bP0 : |-val q * val dl + val S| ≤ 2 ^ 7 := by
    rw [show -val q * val dl + val S = -(val q * val dl) + val S by ring]
    have k := abs_add_le (-(val q * val dl)) (val S)
    rw [abs_neg] at k
    linarith only [k, bQDL, bS]
  have bqd : |val q * val dl| ≤ 2 ^ 6 := bQDL
  obtain ⟨fT, eT⟩ := mulM_err m fq fdl (b1023' (bqd.trans (by norm_num)))
  have eT' := weakM eT
  rw [w52] at eT'
  set Tq := ExecFloat.Binary.mul q dl m
  have bTq : |val Tq| ≤ 2 ^ 7 := by
    have := abs_le_of_sub eT'; linarith only [this, bqd]
  obtain ⟨fP, eP⟩ := subM_err m fS fT (b1023' (by
    have := abs_sub (val S) (val Tq); linarith only [this, bS, bTq]))
  have eP' := weakM eP
  rw [w52] at eP'
  set P := ExecFloat.Binary.sub S Tq m
  -- `ql`
  have bP : |val P| ≤ 2 ^ 8 := by
    have := abs_le_of_sub eP'
    have := abs_sub (val S) (val Tq)
    linarith only [‹|val P| ≤ _›, this, bS, bTq]
  have bPD : |val P / val dh| ≤ 2 ^ 62 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left d0 (by norm_num : (0 : ℝ) ≤ 2 ^ 62)
    linarith only [this, bP]
  obtain ⟨fql, eql⟩ := divM_err m fP fdh hD.ne' (bPD.trans (by norm_num))
  have eQL := weakM eql
  rw [w52] at eQL
  obtain ⟨k1, k2, k3⟩ := naT_div hA ha1 eNH eNL eDH eDL eQ eR eS' eT' eP' eQL (by norm_num) hE
  exact ⟨fq, fql, k3, k2, k1⟩

end Mathri.Asinh.NF
