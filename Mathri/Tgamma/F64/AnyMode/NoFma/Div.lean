/-
The quotient of the quick kernel of the binary64 `tgamma` (`Mathri.Tgamma.qDiv`) without FMA in any
rounding mode (`qDivM_spec`): `(h + l)/(D + Dl)` as `q` and its correction.
-/
module

public import Mathri.Tgamma.F64.AnyMode.NoFma.Steps
public import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Tgamma.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Lgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The quotient of `h + l` by `D + Dl`. -/
noncomputable def qDivM (m : Mode) (h l D Dl : Binary64) : Binary64 × Binary64 :=
  let r := ExecFloat.Binary.div (fw 0x3ff0000000000000) D m
  let q := ExecFloat.Binary.mul h r m
  let p := ExecFloat.Binary.mul q D m
  (q, ExecFloat.Binary.mul (ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub h p m) (dkPM m q D p) m)
    (maM m false (-q) Dl l) m) r m)

/-- One rounding in any mode of a value of size at least `2^-200`: within `2^-52(1 + 2^-800)`. -/
private theorem rel (m : Mode) {z : ℝ} (hz : 1 / 2 ^ 200 ≤ |z|) :
    |Model.roundAt fmt z m - z| ≤ (1 + 1 / 2 ^ 800) / 2 ^ 52 * |z| := by
  have h := roundAtM_err m z
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have e0 : 2 * η ≤ 1 / 2 ^ 800 / 2 ^ 52 * (1 / 2 ^ 200) := by norm_num [η]
  have m1 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 800 / 2 ^ 52 by positivity)
  rw [u0] at h
  have e : (1 + 1 / 2 ^ 800) / 2 ^ 52 * |z| = 1 / 2 ^ 52 * |z| + 1 / 2 ^ 800 / 2 ^ 52 * |z| := by ring
  linarith only [h, e0, m1, e]

theorem qDivM_spec (m : Mode) {h l D Dl : Binary64} {lam : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fD : Fin64 D) (fDl : Fin64 Dl) (hh : |val h| ≤ 4) (hh0 : 1 / 4 ≤ |val h|)
    (hD : |val D| ≤ 4) (hD0 : 1 / 2 ^ 60 ≤ |val D|) (hDl : |val Dl| ≤ (1 + 1 / 2 ^ 40) * |val D| / 2 ^ 52)
    (lam1 : lam ≤ 1 / 64) (hl : |val l| ≤ lam * |val h|) :
    let c := qDivM m h l D Dl
    let Q := |val h / val D|
    Fin64 c.1 ∧ Fin64 c.2 ∧ |val c.1 - val h / val D| ≤ 5 / 2 ^ 52 * Q ∧
      |val c.1 + val c.2 - (val h + val l) / (val D + val Dl)| ≤
        (53 / 10 * lam / 2 ^ 52 + 1 / 2 ^ 95) * Q ∧
      |val c.2| ≤ (101 / 100 * lam + 1 / 2 ^ 48) * Q := by
  intro c Q
  have H0 : 0 < |val h| := lt_of_lt_of_le (by norm_num) hh0
  have lam0 : 0 ≤ lam := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) H0
    linarith only [this, hl, abs_nonneg (val l)]
  have D0 : 0 < |val D| := lt_of_lt_of_le (by positivity) hD0
  have Dne : val D ≠ 0 := abs_pos.1 D0
  have big : ∀ x : ℝ, x ≤ 2 ^ 70 → x ≤ 2 ^ (1023 : ℤ) := fun x h => h.trans (by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have u0 : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  -- `r`
  obtain ⟨f1, v1⟩ : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by unfold fw; rw [v]; norm_num⟩
  have iD : |1 / val D| ≤ 2 ^ 60 := by
    rw [abs_div, abs_one, div_le_iff₀ D0]
    have := mul_le_mul_of_nonneg_left hD0 (show (0 : ℝ) ≤ 2 ^ 60 by positivity)
    have n : (2 : ℝ) ^ 60 * (1 / 2 ^ 60) = 1 := by norm_num
    linarith only [this, n]
  have iDl : 1 / 4 ≤ |1 / val D| := by
    rw [abs_div, abs_one]
    exact one_div_le_one_div_of_le D0 hD
  obtain ⟨fr, vr⟩ : Fin64 (ExecFloat.Binary.div (fw 0x3ff0000000000000) D m) ∧
      val (ExecFloat.Binary.div (fw 0x3ff0000000000000) D m) =
        Model.roundAt fmt (1 / val D) m := by
    have := Mathri.F64.divM_spec m f1 fD Dne (by
      rw [v1]; exact big _ (iD.trans (by norm_num)))
    rwa [v1] at this
  set r := ExecFloat.Binary.div (fw 0x3ff0000000000000) D m with hr
  have er := rel m (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4) iDl)
  rw [← vr] at er
  obtain ⟨d1, hd1⟩ : ∃ d : ℝ, (1 + 1 / 2 ^ 800 : ℝ) / 2 ^ 52 = d := ⟨_, rfl⟩
  rw [hd1] at er
  have rb : |val r| ≤ (1 + d1) * |1 / val D| := by
    have := abs_le_of_sub er; linarith only [this]
  have rl : (1 - d1) * |1 / val D| ≤ |val r| := by
    have := abs_sub_abs_le_abs_sub (1 / val D) (val r)
    rw [abs_sub_comm] at this
    linarith only [this, er]
  have d1s : d1 ≤ 1 / 2 ^ 51 := by rw [← hd1]; norm_num
  have d10 : 0 ≤ d1 := by rw [← hd1]; positivity
  have QQ : Q = |val h| * |1 / val D| := by
    change |val h / val D| = _
    rw [← abs_mul]; congr 1; ring
  have Ql : 1 / 16 ≤ Q := by
    rw [QQ]; exact le_trans (by norm_num) (mul_le_mul hh0 iDl (by norm_num) (abs_nonneg _))
  have Qu : Q ≤ 2 ^ 62 := by
    rw [QQ]; exact (mul_le_mul hh iD (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have Q0 : 0 < Q := lt_of_lt_of_le (by norm_num) Ql
  -- `q`
  have hr1 : |val h * val r| ≤ (1 + d1) * Q := by
    rw [abs_mul, QQ]
    exact (mul_le_mul_of_nonneg_left rb (abs_nonneg _)).trans (le_of_eq (by ring))
  have hr2 : (1 - d1) * Q ≤ |val h * val r| := by
    rw [abs_mul, QQ]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left rl (abs_nonneg _))
  have e70 : ∀ x : ℝ, 0 ≤ x → x ≤ 4 → x * Q ≤ 2 ^ 70 := fun x x0 x4 =>
    (mul_le_mul x4 Qu Q0.le (by norm_num)).trans (by norm_num)
  obtain ⟨fq, vq⟩ := mulM_spec m fh fr (big _ (hr1.trans (e70 _ (by linarith only [d10])
    (by linarith only [d1s, show (1 : ℝ) / 2 ^ 51 ≤ 1 by norm_num]))))
  set q := ExecFloat.Binary.mul h r m with hq
  have d1t : d1 ≤ 1 / 100 := d1s.trans (by norm_num)
  have eq0 := rel m (z := val h * val r) (le_trans (by
    have := mul_le_mul (show (99 : ℝ) / 100 ≤ 1 - d1 by linarith only [d1t]) Ql (by norm_num)
      (by linarith only [d1t])
    exact le_trans (by norm_num) this) hr2)
  rw [← vq, hd1] at eq0
  have eq1 : |val q - val h / val D| ≤ 21 / 10 / 2 ^ 52 * Q := by
    have hrD : |val h * val r - val h / val D| ≤ d1 * Q := by
      rw [show val h * val r - val h / val D = val h * (val r - 1 / val D) by ring, abs_mul, QQ]
      exact (mul_le_mul_of_nonneg_left er (abs_nonneg _)).trans (le_of_eq (by ring))
    have t := abs_sub_le (val q) (val h * val r) (val h / val D)
    have m1 := eq0.trans (mul_le_mul_of_nonneg_left hr1 d10)
    have n : d1 * (1 + d1) + d1 ≤ 21 / 10 / 2 ^ 52 := by rw [← hd1]; norm_num
    have m2 := mul_le_mul_of_nonneg_right n Q0.le
    linarith only [t, m1, hrD, m2]
  have qb : |val q| ≤ 101 / 100 * Q := by
    have h1 := abs_le_of_sub eq1
    change |val q| ≤ Q + _ at h1
    have m := mul_le_mul_of_nonneg_right (show (21 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 100 by norm_num) Q0.le
    linarith only [h1, m]
  have qlo : 99 / 100 * Q ≤ |val q| := by
    have h1 := abs_sub_abs_le_abs_sub (val h / val D) (val q)
    rw [abs_sub_comm (val h / val D)] at h1
    change Q - |val q| ≤ _ at h1
    have m := mul_le_mul_of_nonneg_right (show (21 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 100 by norm_num) Q0.le
    linarith only [h1, eq1, m]
  -- the residual
  have res : val h - val q * val D = -(val q - val h / val D) * val D := by field_simp; ring
  have QD : Q * |val D| = |val h| := by
    change |val h / val D| * _ = _
    rw [abs_div, div_mul_cancel₀ _ D0.ne']
  have res1 : |val h - val q * val D| ≤ 21 / 10 / 2 ^ 52 * |val h| := by
    rw [res, abs_mul, abs_neg]
    refine (mul_le_mul_of_nonneg_right eq1 (abs_nonneg _)).trans (le_of_eq ?_)
    rw [mul_assoc, QD]
  have res2 : |val h - val q * val D| ≤ 1 / 2 ^ 48 :=
    res1.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (by norm_num))
  have qD : |val q * val D| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val q * val D) (val h)
    rw [abs_sub_comm] at this
    have n : (1 : ℝ) / 2 ^ 48 ≤ 1 := by norm_num
    linarith only [this, res2, hh, n]
  obtain ⟨fp, ep⟩ := mulM_err m fq fD (big _ (qD.trans (by norm_num)))
  rw [u0] at ep
  set p := ExecFloat.Binary.mul q D m with hp
  have e0 : 2 * η ≤ 1 / 2 ^ 800 := by norm_num [η]
  have ep' : |val p - val q * val D| ≤ 6 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left qD (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have n : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [ep, this, n, e0]
  have hp1 : |val h - val p| ≤ 1 / 2 ^ 47 := by
    have := abs_sub_le (val h) (val q * val D) (val p)
    rw [abs_sub_comm (val q * val D)] at this
    have n : (1 : ℝ) / 2 ^ 48 + 6 / 2 ^ 52 ≤ 1 / 2 ^ 47 := by norm_num
    linarith only [this, res2, ep', n]
  have hg : OnGrid (val h - val p) := by
    obtain ⟨a1, a2⟩ := abs_le.1 hp1
    have n : (1 : ℝ) / 2 ^ 47 ≤ 1 / 100 := by norm_num
    rcases abs_cases (val h) with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at hh0
    · rw [← sterbenz (onGrid_val fh) (onGrid_val fp) (by linarith only [a2, n, hh0])
        (by linarith only [a1, n, hh0])]
      exact onGrid_roundAt _
    · rw [show val h - val p = -(-val h - -val p) by ring,
        ← sterbenz (onGrid_neg (onGrid_val fh)) (onGrid_neg (onGrid_val fp))
        (by linarith only [a1, n, hh0]) (by linarith only [a2, n, hh0])]
      exact onGrid_neg (onGrid_roundAt _)
  obtain ⟨fs1, vs1⟩ := subM_exact m fh fp (big _ (hp1.trans (by norm_num))) hg
  -- the error of the product
  have h500 : ∀ x : ℝ, x ≤ 2 ^ 70 → x ≤ 2 ^ (500 : ℤ) := fun x h => h.trans (by
    rw [show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have l484 : ∀ x : ℝ, 1 / 2 ^ 70 ≤ x → (2 : ℝ) ^ (-484 : ℤ) ≤ x := fun x h => le_trans (by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h
  obtain ⟨-, fe, ve⟩ := dkPM_spec m fq fD (.inr (l484 _ (le_trans (by norm_num)
      (le_trans (mul_le_mul_of_nonneg_left Ql (by norm_num : (0 : ℝ) ≤ 99 / 100)) qlo))))
    (h500 _ (qb.trans (e70 _ (by norm_num) (by norm_num))))
    (.inr (l484 _ (le_trans (by norm_num) hD0))) (h500 _ (hD.trans (by norm_num)))
  rw [← hp] at fe ve
  set e := dkPM m q D p with he
  have et : val (ExecFloat.Binary.sub h p m) - val e = val h - val q * val D := by
    rw [vs1, ve]; ring
  obtain ⟨ft, evt⟩ := subM_err m fs1 fe (by
    rw [et]; exact big _ (res2.trans (by norm_num)))
  rw [u0, et] at evt
  set t := ExecFloat.Binary.sub (ExecFloat.Binary.sub h p m) e m with ht
  have t1 : |val t - (val h - val q * val D)| ≤ 1 / 2 ^ 100 * |val h| := by
    have h1 := mul_le_mul_of_nonneg_left res1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 1 / 2 ^ 100 - 21 / 10 / 2 ^ 104 by norm_num)
    have n : (1 : ℝ) / 2 ^ 800 ≤ (1 / 2 ^ 100 - 21 / 10 / 2 ^ 104) * (1 / 4) := by norm_num
    linarith only [evt, h1, h2, n, e0]
  -- `w`
  have lh : |val l| ≤ 1 / 64 * |val h| := hl.trans (mul_le_mul_of_nonneg_right lam1 (abs_nonneg _))
  have nq : |val (-q)| ≤ 2 ^ 63 := by
    rw [val_neg fq, abs_neg]
    exact qb.trans ((mul_le_mul_of_nonneg_left Qu (by norm_num)).trans (by norm_num))
  have Dl4 : |val Dl| ≤ 1 / 2 ^ 49 :=
    hDl.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity))
      (by positivity)).trans (by norm_num))
  have l1 : |val l| ≤ 1 := lh.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by norm_num))
  have qb' : |val q| ≤ 1001 / 1000 * Q := by
    have h1 := abs_le_of_sub eq1
    change |val q| ≤ Q + _ at h1
    have m := mul_le_mul_of_nonneg_right (show (21 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 1000 by norm_num) Q0.le
    linarith only [h1, m]
  have qDl : |val q * val Dl| ≤ 101 / 100 / 2 ^ 52 * |val h| := by
    rw [abs_mul]
    refine (mul_le_mul qb' hDl (abs_nonneg _) (by positivity)).trans ?_
    have e : 1001 / 1000 * Q * ((1 + 1 / 2 ^ 40) * |val D| / 2 ^ 52) =
        1001 / 1000 * (1 + 1 / 2 ^ 40) / 2 ^ 52 * |val h| := by rw [← QD]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  obtain ⟨fw', ew, -⟩ := maM_err m false (neg_fin fq) fDl fl nq Dl4 l1
    (show 4 * ((2 : ℝ) ^ 63 * (1 / 2 ^ 49)) + 1 ≤ 2 ^ 63 by norm_num)
  rw [val_neg fq, neg_mul] at ew
  set w := maM m false (-q) Dl l with hw
  rw [abs_neg] at ew
  have qDl' : |(-(val q * val Dl))| ≤ 101 / 100 / 2 ^ 52 * |val h| := by rwa [abs_neg]
  have S0 : |(-(val q * val Dl)) + val l| ≤ (lam + 101 / 100 / 2 ^ 52) * |val h| := by
    exact (abs_add_le _ _).trans ((add_le_add qDl' hl).trans (le_of_eq (by ring)))
  have ew1 : |val w - (-(val q * val Dl) + val l)| ≤
      (lam / 2 ^ 52 + 1 / 2 ^ 101) * |val h| := by
    have h1 := mul_le_mul_of_nonneg_left S0 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have h2 := mul_le_mul_of_nonneg_left qDl (show (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hh0 (show (0 : ℝ) ≤ 1 / 2 ^ 101 -
      101 / 100 / 2 ^ 104 - 1001 / 1000 * (101 / 100) / 2 ^ 104 by norm_num)
    have n : (1 : ℝ) / 2 ^ 1000 ≤ (1 / 2 ^ 101 -
        101 / 100 / 2 ^ 104 - 1001 / 1000 * (101 / 100) / 2 ^ 104) * (1 / 4) := by norm_num
    linarith only [ew, h1, h2, h3, n]
  -- `s = t + w` against the residual `N`
  set N := (val h - val q * val D) + (-(val q * val Dl) + val l) with hN
  have Nb : |N| ≤ (lam + 4 / 2 ^ 52) * |val h| := by
    refine (abs_add_le _ _).trans ((add_le_add res1 S0).trans ?_)
    have := mul_nonneg (show (0 : ℝ) ≤ 4 / 2 ^ 52 - 21 / 10 / 2 ^ 52 - 101 / 100 / 2 ^ 52 by norm_num)
      (abs_nonneg (val h))
    linarith only [this]
  have tw : |val t + val w - N| ≤ (lam / 2 ^ 52 + 1 / 2 ^ 99) * |val h| := by
    have e : val t + val w - N = (val t - (val h - val q * val D)) +
        (val w - (-(val q * val Dl) + val l)) := by rw [hN]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t1 ew1).trans ?_)
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 99 - 1 / 2 ^ 100 - 1 / 2 ^ 101 by norm_num)
      (abs_nonneg (val h))
    linarith only [this]
  have lamH : lam * |val h| ≤ 1 / 16 := (mul_le_mul lam1 hh (abs_nonneg _) (by norm_num)).trans
    (by norm_num)
  have twb : |val t + val w| ≤ (101 / 100 * lam + 5 / 2 ^ 52) * |val h| := by
    have h1 := abs_le_of_sub tw
    have m1 := mul_nonneg (mul_nonneg lam0 (show (0 : ℝ) ≤ 1 / 100 - 1 / 2 ^ 52 by norm_num))
      (abs_nonneg (val h))
    have m2 := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 52 - 1 / 2 ^ 99 by norm_num)
      (abs_nonneg (val h))
    linarith only [h1, Nb, m1, m2]
  have twu : |val t + val w| ≤ 1 := by
    have m1 := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 5 / 2 ^ 52 by positivity)
    have n : (101 : ℝ) / 100 * (1 / 16) + 5 / 2 ^ 52 * 4 ≤ 1 := by norm_num
    linarith only [twb, lamH, m1, n]
  obtain ⟨fs, es⟩ := addM_err m ft fw' (big _ (twu.trans (by norm_num)))
  rw [u0] at es
  set sm := ExecFloat.Binary.add t w m with hsm
  have e1k : 2 * η ≤ 1 / 2 ^ 110 * (1 / 4) := by norm_num [η]
  have e1h : 2 * η ≤ 1 / 2 ^ 110 * |val h| :=
    e1k.trans (mul_le_mul_of_nonneg_left hh0 (by positivity))
  have sN : |val sm - N| ≤ (201 / 100 * lam / 2 ^ 52 + 1 / 2 ^ 98) * |val h| := by
    have t' := abs_sub_le (val sm) (val t + val w) N
    have h1 := es.trans (add_le_add (mul_le_mul_of_nonneg_left twb
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) e1h)
    have m2 := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 99 - 5 / 2 ^ 104 - 1 / 2 ^ 110 by norm_num)
      (abs_nonneg (val h))
    linarith only [t', h1, tw, m2]
  have smb : |val sm| ≤ (102 / 100 * lam + 6 / 2 ^ 52) * |val h| := by
    have h1 := abs_le_of_sub sN
    have m1 := mul_nonneg (mul_nonneg lam0
      (show (0 : ℝ) ≤ 1 / 100 - 201 / 100 / 2 ^ 52 by norm_num)) (abs_nonneg (val h))
    have m2 := mul_nonneg (show (0 : ℝ) ≤ 2 / 2 ^ 52 - 1 / 2 ^ 98 by norm_num) (abs_nonneg (val h))
    linarith only [h1, Nb, m1, m2]
  -- `o = s·r`
  have rb' : |val r| ≤ (1 + d1) / |val D| := by
    rw [abs_div, abs_one, mul_one_div] at rb
    exact rb
  have hD' : |val h| / |val D| = Q := by
    change _ = |val h / val D|
    rw [abs_div]
  have scale : ∀ k : ℝ, 0 ≤ k → ∀ x y : ℝ, |x| ≤ k * |val h| → |y| ≤ (1 + d1) / |val D| →
      |x * y| ≤ (1 + d1) * k * Q := by
    intro k k0 x y hx hy
    rw [abs_mul, ← hD']
    refine (mul_le_mul hx hy (abs_nonneg _) (mul_nonneg k0 (abs_nonneg _))).trans (le_of_eq ?_)
    ring
  have srb : |val sm * val r| ≤ (1 + d1) * (102 / 100 * lam + 6 / 2 ^ 52) * Q :=
    scale _ (add_nonneg (mul_nonneg (by norm_num) lam0) (by positivity)) _ _ smb rb'
  have lamu : (1 + d1) * (102 / 100 * lam + 6 / 2 ^ 52) ≤ 1 := by
    have h1 : 102 / 100 * lam + 6 / 2 ^ 52 ≤ 1 / 2 := by
      have n : (102 : ℝ) / 100 * (1 / 64) + 6 / 2 ^ 52 ≤ 1 / 2 := by norm_num
      linarith only [n, lam1]
    have h2 : 1 + d1 ≤ 2 := by linarith only [d1t, show (1 : ℝ) / 100 ≤ 1 by norm_num]
    exact (mul_le_mul h2 h1 (add_nonneg (mul_nonneg (by norm_num) lam0) (by positivity))
      (by norm_num)).trans (by norm_num)
  have srQ : |val sm * val r| ≤ Q := srb.trans ((mul_le_mul_of_nonneg_right lamu Q0.le).trans
    (le_of_eq (one_mul Q)))
  obtain ⟨fo, eo⟩ := mulM_err m fs fr (big _ (srQ.trans (Qu.trans (by norm_num))))
  rw [u0] at eo
  set o := ExecFloat.Binary.mul sm r m with ho
  have e1Q : 2 * η ≤ 1 / 2 ^ 110 * Q :=
    (show 2 * η ≤ 1 / 2 ^ 110 * (1 / 16) by norm_num [η]).trans
      (mul_le_mul_of_nonneg_left Ql (by positivity))
  -- against `N/(D + Dl)`
  have Dl' : |val Dl| ≤ (1 + 1 / 2 ^ 40) / 2 ^ 52 * |val D| := hDl.trans (le_of_eq (by ring))
  have DD : (1 - (1 + 1 / 2 ^ 40) / 2 ^ 52) * |val D| ≤ |val D + val Dl| := by
    have := abs_sub_abs_le_abs_sub (val D) (-val Dl)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith only [this, Dl']
  have DD0 : 0 < |val D + val Dl| := lt_of_lt_of_le (mul_pos (by norm_num) D0) DD
  have DDne : val D + val Dl ≠ 0 := abs_pos.1 DD0
  have rD : |val r - 1 / (val D + val Dl)| ≤ 201 / 100 / 2 ^ 52 / |val D| := by
    have h1 : |1 / val D - 1 / (val D + val Dl)| ≤ 1001 / 1000 / 2 ^ 52 / |val D| := by
      have e : 1 / val D - 1 / (val D + val Dl) = val Dl / (val D * (val D + val Dl)) := by
        field_simp; ring
      rw [e, abs_div, abs_mul, div_le_div_iff₀ (mul_pos D0 DD0) D0]
      have m1 := mul_le_mul_of_nonneg_right Dl' D0.le
      have m2 := mul_le_mul_of_nonneg_left DD
        (mul_nonneg (show (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 by positivity) D0.le)
      have m3 := mul_nonneg (mul_nonneg D0.le D0.le)
        (show (0 : ℝ) ≤ 1001 / 1000 / 2 ^ 52 * (1 - (1 + 1 / 2 ^ 40) / 2 ^ 52) - (1 + 1 / 2 ^ 40) / 2 ^ 52 by
          norm_num)
      linarith only [m1, m2, m3]
    have er' : |val r - 1 / val D| ≤ d1 / |val D| := by
      rw [abs_div, abs_one, mul_one_div] at er
      exact er
    refine (abs_sub_le _ (1 / val D) _).trans ((add_le_add er' h1).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by rw [← hd1]; norm_num) D0.le
  have key : (val h + val l) / (val D + val Dl) = val q + N / (val D + val Dl) := by
    rw [hN]; field_simp; ring
  have main : |val o - N / (val D + val Dl)| ≤ (53 / 10 * lam / 2 ^ 52 + 1 / 2 ^ 95) * Q := by
    have e : val o - N / (val D + val Dl) = (val o - val sm * val r) + (val sm - N) * val r +
        N * (val r - 1 / (val D + val Dl)) := by ring
    have a1 := eo.trans (add_le_add (mul_le_mul_of_nonneg_left srb
      (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)) e1Q)
    have a2 := scale _ (add_nonneg (div_nonneg (mul_nonneg (by norm_num) lam0) (by positivity))
      (by positivity)) _ _ sN rb'
    have a3 : |N * (val r - 1 / (val D + val Dl))| ≤
        (lam + 4 / 2 ^ 52) * (201 / 100 / 2 ^ 52) * Q := by
      rw [abs_mul, ← hD']
      refine (mul_le_mul Nb rD (abs_nonneg _) (mul_nonneg (add_nonneg lam0 (by positivity))
        (abs_nonneg _))).trans (le_of_eq ?_)
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3).trans ?_)
    have c1 : 1 / 2 ^ 52 * ((1 + d1) * (102 / 100)) + (1 + d1) * (201 / 100) / 2 ^ 52 +
        201 / 100 / 2 ^ 52 ≤ 53 / 10 / 2 ^ 52 := by rw [← hd1]; norm_num
    have c2 : 1 / 2 ^ 52 * ((1 + d1) * (6 / 2 ^ 52)) + 1 / 2 ^ 110 + (1 + d1) * (1 / 2 ^ 98) +
        4 / 2 ^ 52 * (201 / 100 / 2 ^ 52) ≤ 1 / 2 ^ 95 := by rw [← hd1]; norm_num
    have m1 := mul_le_mul_of_nonneg_right c1 (mul_nonneg lam0 Q0.le)
    have m2 := mul_le_mul_of_nonneg_right c2 Q0.le
    linarith only [m1, m2]
  have Nq : |N / (val D + val Dl)| ≤ (1001 / 1000 * lam + 5 / 2 ^ 52) * Q := by
    rw [abs_div, div_le_iff₀ DD0, ← hD']
    refine Nb.trans ?_
    have m1 := mul_le_mul_of_nonneg_left DD (mul_nonneg
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1001 / 1000) lam0)
        (by positivity : (0 : ℝ) ≤ 5 / 2 ^ 52))
      (div_nonneg (abs_nonneg (val h)) (abs_nonneg (val D))))
    refine le_trans ?_ m1
    have e : (1001 / 1000 * lam + 5 / 2 ^ 52) * (|val h| / |val D|) * ((1 - (1 + 1 / 2 ^ 40) / 2 ^ 52) * |val D|) =
        (1001 / 1000 * lam + 5 / 2 ^ 52) * (1 - (1 + 1 / 2 ^ 40) / 2 ^ 52) * |val h| := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have m2 := mul_nonneg lam0
      (show (0 : ℝ) ≤ 1001 / 1000 * (1 - (1 + 1 / 2 ^ 40) / 2 ^ 52) - 1 by norm_num)
    have n : (4 : ℝ) / 2 ^ 52 ≤ 5 / 2 ^ 52 * (1 - (1 + 1 / 2 ^ 40) / 2 ^ 52) := by norm_num
    linarith only [m2, n]
  have r1 : c = (q, o) := by
    change qDivM m h l D Dl = _
    unfold qDivM
    simp only [← hr, ← hq, ← hp, ← he, ← ht, ← hw, ← hsm, ← ho]
  rw [r1]
  refine ⟨fq, fo, eq1.trans (mul_le_mul_of_nonneg_right (by norm_num) Q0.le), ?_, ?_⟩
  · rw [key, show val q + val o - (val q + N / (val D + val Dl)) = val o - N / (val D + val Dl) by
      ring]
    exact main
  · refine (abs_le_of_sub main).trans ?_
    have c1 : 1001 / 1000 + 53 / 10 / 2 ^ 52 ≤ (101 : ℝ) / 100 := by norm_num
    have c2 : (5 : ℝ) / 2 ^ 52 + 1 / 2 ^ 95 ≤ 1 / 2 ^ 48 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right c1 (mul_nonneg lam0 Q0.le)
    have m2 := mul_le_mul_of_nonneg_right c2 Q0.le
    linarith only [Nq, m1, m2]

end Mathri.Tgamma.F64.AnyMode.NoFma
