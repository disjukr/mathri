/-
**The reduction of `asin` and `acos` without FMA** (`anfArK_spec`): `Mathri.Atan.arK_spec` for `anfArK`,
with `1 - a²` from a product and Dekker's error, and the cancelling residuals by `anfE`.
-/
module

import Mathri.Atan.F64.AnyMode.NoFma.ArcSqrt

public import Mathri.Atan.F64.AnyMode.NoFma.ArcFn
public import Mathri.Atan.F64.AnyMode.ArcRed
import Mathri.Atan.F64.AnyMode.ArcSqrt
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan.F64.AnyMode.NoFma.KernelSpec
import Mathri.Atan.F64.SpecWord
import Mathri.F64.TwoProdM
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.F64 Mathri.NoFma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The end of the quotient**: `qh + ql` within `2^-88` of `Q = N/D`, relatively. -/
private theorem ar_quot {N D R qh ql ρ : ℝ} (N0 : 0 < N) (D0 : 0 < D)
    (hR : |R * D - 1| ≤ 1 / 2 ^ 49)
    (hq : |qh - N / D| ≤ N / D / 2 ^ 49 * (11 / 10)) (hρ : |ρ - (N - qh * D)| ≤ N / 2 ^ 90)
    (hl : |ql - ρ * R| ≤ |ρ * R| / 2 ^ 52 + 1 / 2 ^ 1000) (hQ : 1 / 2 ^ 120 ≤ N / D) :
    |qh + ql - N / D| ≤ N / D / 2 ^ 88 ∧ |ql| ≤ qh / 2 ^ 48 := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = N / D := ⟨_, rfl⟩
  rw [← hQd] at hq hQ ⊢
  have Qp : 0 < Q := by rw [hQd]; exact div_pos N0 D0
  have NQ : N = Q * D := by rw [hQd, div_mul_cancel₀ _ D0.ne']
  have Ra := abs_le.1 hR
  have Rp : 0 < R := pos_of_mul_pos_left (show 0 < R * D by linarith only [Ra.1]) D0.le
  have RD : |R| ≤ 101 / 100 / D := by
    rw [abs_of_pos Rp, le_div_iff₀ D0]; linarith only [Ra.2]
  have δ : |(ρ - (N - qh * D)) * R| ≤ Q / 2 ^ 90 * (101 / 100) := by
    have := am_mul hρ RD
    have e : N / 2 ^ 90 * (101 / 100 / D) = Q / 2 ^ 90 * (101 / 100) := by
      rw [NQ]; field_simp
    linarith only [this, e]
  have main : |(qh - Q) * (1 - D * R)| ≤ Q / 2 ^ 49 * (11 / 10) * (1 / 2 ^ 49) :=
    am_mul hq (by rw [abs_sub_comm, mul_comm]; exact hR)
  have DR : |D * R| ≤ 101 / 100 := by
    rw [abs_of_pos (mul_pos D0 Rp), mul_comm]; linarith only [Ra.2]
  have big : |(qh - Q) * (D * R)| ≤ Q / 2 ^ 49 * (11 / 10) * (101 / 100) := am_mul hq DR
  have ρR : ρ * R = (ρ - (N - qh * D)) * R - (qh - Q) * (D * R) := by rw [NQ]; ring
  have bρR : |ρ * R| ≤ Q / 2 ^ 49 * (113 / 100) := by
    have := abs_sub ((ρ - (N - qh * D)) * R) ((qh - Q) * (D * R))
    rw [← ρR] at this
    linarith only [this, δ, big, Qp]
  have tQ : (1 : ℝ) / 2 ^ 1000 ≤ Q / 2 ^ 500 := ar_tiny hQ
  have el : |ql - ρ * R| ≤ Q / 2 ^ 100 := by linarith only [hl, bρR, tQ, Qp]
  refine ⟨?_, ?_⟩
  · have e : qh + ql - Q = (ql - ρ * R) + (ρ - (N - qh * D)) * R + (qh - Q) * (1 - D * R) := by
      rw [NQ]; ring
    have t1 := abs_add_le (ql - ρ * R + (ρ - (N - qh * D)) * R) ((qh - Q) * (1 - D * R))
    have t2 := abs_add_le (ql - ρ * R) ((ρ - (N - qh * D)) * R)
    rw [e]
    linarith only [t1, t2, el, δ, main, Qp]
  · have := abs_sub_abs_le_abs_sub ql (ρ * R)
    have qa := (abs_le.1 hq).1
    linarith only [this, el, bρR, qa, Qp]

/-- What `arQ` does with `y` and `z`, `z - y² = 1 - a²`. -/
private theorem anf_QB (m : Mode) (lo : Bool) {a y z : Binary64} (fa : Fin64 a) (fy : Fin64 y)
    (fz : Fin64 z) {S g1 g2 : ℝ} (a0 : 1 / 2 ^ 27 ≤ val a) (a1 : val a < 1)
    (S0 : 1 / 2 ^ 30 ≤ S) (S1 : S ≤ 1) (hW : val z - val y * val y = S * S) (_G1 : OnGrid g1)
    (_G2 : OnGrid g2) (_h1 : g1 ≤ S * S) (_h2 : S * S ≤ g2) (_z1 : val z ≤ 2 * g1)
    (_z2 : g2 ≤ 2 * val z) (zb : |val z| ≤ 2) (y0 : 1 / 2 ^ 60 ≤ val y) (yS : val y * val y ≤ 97 / 100 * (S * S))
    (gz : OnGrid (val z / 2)) {N D : ℝ} (hN : N = if lo then val a else S)
    (hD : D = if lo then S else val a) (Q0 : 1 / 2 ^ 120 ≤ N / D) (Q1 : N / D ≤ 2) :
    Fin64 (anfArQB m lo a y z).1 ∧ Fin64 (anfArQB m lo a y z).2 ∧
      |val (anfArQB m lo a y z).1 + val (anfArQB m lo a y z).2 - N / D| ≤ N / D / 2 ^ 88 ∧
      |val (anfArQB m lo a y z).2| ≤ val (anfArQB m lo a y z).1 / 2 ^ 48 ∧
      |val (anfArQB m lo a y z).1 - N / D| ≤ N / D / 2 ^ 49 * (11 / 10) := by
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) S0
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have W0 : 1 / 2 ^ 60 ≤ S * S := by
    have := mul_le_mul S0 S0 (by positivity) Sp.le
    linarith only [this]
  have W1 : S * S ≤ 1 := (mul_le_mul S1 S1 Sp.le zero_le_one).trans (mul_one 1).le
  obtain ⟨fwh, fwl, ew, esum, bwl⟩ := anf_w m fy fz hW y0 yS gz W0 W1 zb
  obtain ⟨fsh, fish, fsl, shS, ishS, shsl, bsl⟩ := anf_sqrt m fwh fwl S0 S1 ew esum bwl
  unfold anfArQB
  dsimp only
  generalize ExecFloat.Binary.sub z (ExecFloat.Binary.mul y y m) m = wh at *
  generalize ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub z wh m)
    (ExecFloat.Binary.mul y y m) m) (dkPM m y y (ExecFloat.Binary.mul y y m)) m = wl at *
  generalize ExecFloat.Binary.mul
      (ExecFloat.Binary.add (anfE m (-(ExecFloat.Binary.sqrt wh m))
        (ExecFloat.Binary.sqrt wh m) wh) wl m)
      (ExecFloat.Binary.mul (d64 wArHalf) (ExecFloat.Binary.mul (ExecFloat.Binary.sqrt wh m)
        (ExecFloat.Binary.div (d64 wOne64) wh m) m) m) m = sl at *
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.sqrt wh m)
      (ExecFloat.Binary.div (d64 wOne64) wh m) m = ish at *
  generalize ExecFloat.Binary.sqrt wh m = sh at *
  have sha := abs_le.1 shS
  have shp : 0 < val sh := by linarith only [sha.1, Sp]
  have bsh : |val sh| ≤ 2 := by rw [abs_of_pos shp]; linarith only [sha.2, S1, Sp]
  have ba : |val a| ≤ 1 := by rw [abs_of_pos ap]; exact a1.le
  -- `1/a`
  obtain ⟨f1, v1⟩ := wOne64_spec
  have iap : 0 < 1 / val a := by positivity
  have iab : 1 / val a ≤ 2 ^ 27 := by
    rw [div_le_iff₀ ap]; linarith only [a0]
  have big : (2 : ℝ) ^ 70 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 70 = 2 ^ (70 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fia, eia'⟩ := divM_err m f1 fa ap.ne' (by
    rw [v1, abs_of_pos iap]; exact iab.trans (le_trans (by norm_num) big))
  have eia := am_weaken eia'
  rw [v1] at eia
  have ia1 : 1 ≤ 1 / val a := by rw [le_div_iff₀ ap]; linarith only [a1]
  have eia2 := ar_rel (x := val (ExecFloat.Binary.div (d64 wOne64) a m)) (z := 1 / val a)
    (by rw [abs_of_pos iap]; exact le_trans (by norm_num) ia1) eia
  rw [abs_of_pos iap] at eia2
  generalize ExecFloat.Binary.div (d64 wOne64) a m = ia at *
  have iaa : |val ia * val a - 1| ≤ 1 / 2 ^ 52 * (101 / 100) := by
    have e : val ia * val a - 1 = (val ia - 1 / val a) * val a := by field_simp
    rw [e, abs_mul, abs_of_pos ap]
    refine (mul_le_mul_of_nonneg_right eia2 ap.le).trans (le_of_eq ?_)
    field_simp
  have bia : |val ia| ≤ 2 ^ 28 := by
    have := abs_sub_abs_le_abs_sub (val ia) (1 / val a)
    rw [abs_of_pos iap] at this
    linarith only [this, eia2, iab, iap]
  have ish2 := abs_le.1 ishS
  have ishp : 0 < val ish :=
    pos_of_mul_pos_left (show 0 < val ish * S by linarith only [ish2.1]) Sp.le
  have bish : |val ish| ≤ 2 ^ 31 := by
    rw [abs_of_pos ishp]
    have := mul_le_mul_of_nonneg_left S0 ishp.le
    linarith only [this, ish2.2]
  have bsl' : |val sl| ≤ 1 := bsl.trans (by linarith only [S1])
  cases lo
  · -- from `0.7`: `√(1-a²)/a`
    simp only [Bool.false_eq_true, ite_false] at hN hD ⊢
    subst N D
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = S / val a := ⟨_, rfl⟩
    rw [← hQ] at Q0 Q1 ⊢
    have Qp : 0 < Q := by rw [hQ]; exact div_pos Sp ap
    have SQ : S = Q * val a := by rw [hQ, div_mul_cancel₀ _ ap.ne']
    obtain ⟨fqh, eqh, -⟩ := am_mulM m fsh fia bsh bia (by norm_num)
    generalize ExecFloat.Binary.mul sh ia m = qh at *
    have shia : |val sh * val ia - Q| ≤ Q / 2 ^ 50 * (13 / 10) := by
      have e : val sh * val ia - Q = (val sh - S) * val ia + Q * (val ia * val a - 1) := by
        rw [SQ]; ring
      have h : |val ia| ≤ 101 / 100 / val a := by
        rw [le_div_iff₀ ap]
        have := (abs_le.1 iaa).2
        have p : 0 ≤ val ia :=
          (pos_of_mul_pos_left (show 0 < val ia * val a by
            linarith only [(abs_le.1 iaa).1]) ap.le).le
        rw [abs_of_nonneg p]; linarith only [this]
      have t1 := am_mul shS h
      have e1 : S / 2 ^ 50 * (101 / 100 / val a) = Q / 2 ^ 50 * (101 / 100) := by
        rw [SQ]; field_simp
      have t2 := am_mul (abs_of_pos Qp).le iaa
      have t3 := abs_add_le ((val sh - S) * val ia) (Q * (val ia * val a - 1))
      rw [e]
      linarith only [t1, e1, t2, t3, Qp]
    have pb : |val sh * val ia| ≤ Q * (101 / 100) := by
      have := abs_sub_abs_le_abs_sub (val sh * val ia) Q
      rw [abs_of_pos Qp] at this
      linarith only [this, shia, Qp]
    have tQ : (1 : ℝ) / 2 ^ 1000 ≤ Q / 2 ^ 500 := ar_tiny Q0
    have eq1 : |val qh - val sh * val ia| ≤ Q / 2 ^ 52 * (102 / 100) := by
      linarith only [eqh, pb, tQ, Qp]
    have hq : |val qh - Q| ≤ Q / 2 ^ 49 * (11 / 10) := by
      have := abs_sub_le (val qh) (val sh * val ia) Q
      linarith only [this, eq1, shia, Qp]
    have qa := abs_le.1 hq
    have qhp : 0 < val qh := by linarith only [qa.1, Qp]
    have bqh : |val qh| ≤ 3 := by
      rw [abs_of_pos qhp]; linarith only [qa.2, Q1, Qp]
    have nqh := neg_fin fqh
    have bnqh : |val (-qh)| ≤ 3 := by rw [val_neg fqh, abs_neg]; exact bqh
    have rb : |val sh - val qh * val a| ≤ S / 2 ^ 48 := by
      have e : val sh - val qh * val a = (val sh - S) - (val qh - Q) * val a := by rw [SQ]; ring
      have t1 := am_mul hq (abs_of_pos ap).le
      have e1 : Q / 2 ^ 49 * (11 / 10) * val a = S / 2 ^ 49 * (11 / 10) := by rw [SQ]; ring
      have t2 := abs_sub (val sh - S) ((val qh - Q) * val a)
      rw [e]
      linarith only [t1, e1, t2, shS, Sp]
    have h200 : (3 : ℝ) ≤ 2 ^ (200 : ℤ) := by
      refine le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (show (2 : ℤ) ≤ 200 by norm_num))
    have low : ∀ t : ℝ, 1 / 2 ^ 130 ≤ t → (2 : ℝ) ^ (-484 : ℤ) ≤ |t| := fun t ht => by
      refine le_trans ?_ (ht.trans (le_abs_self t))
      rw [show (1 : ℝ) / 2 ^ 130 = 2 ^ (-130 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have qlo : 1 / 2 ^ 130 ≤ val qh := by
      have := (abs_le.1 hq).1
      linarith only [this, Q0, Qp]
    have alo : 1 / 2 ^ 130 ≤ val a := le_trans (by norm_num) a0
    have shlo : 1 / 2 ^ 130 ≤ val sh := le_trans (by norm_num) (show 1 / 2 ^ 40 ≤ val sh by
      linarith only [sha.1, S0])
    have nearr : |val (-qh) * val a + val sh| ≤ |val sh| / 4 := by
      rw [val_neg fqh, show -val qh * val a + val sh = val sh - val qh * val a by ring,
        abs_of_pos (lt_of_lt_of_le (by positivity) shlo)]
      exact rb.trans (by linarith only [Sp, sha.1])
    obtain ⟨frem, vrem⟩ := anfE_spec m nqh fa fsh
      (.inr (by rw [val_neg fqh, abs_neg]; exact low _ qlo)) (bnqh.trans h200)
      (.inr (low _ alo)) (ba.trans (le_trans (by norm_num) h200))
      (.inr (le_trans (le_trans (by norm_num) shlo) (le_abs_self _)))
      (bsh.trans (by norm_num)) nearr
    have erem := am_weaken (roundAtM_err m (val (-qh) * val a + val sh))
    rw [← vrem] at erem
    have vr : val (-qh) * val a + val sh = val sh - val qh * val a := by
      rw [val_neg fqh]; ring
    rw [vr] at erem
    generalize anfE m (-qh) a sh = rem at *
    have tS : (1 : ℝ) / 2 ^ 1000 ≤ S / 2 ^ 500 := ar_tiny (le_trans (by norm_num) S0)
    have er : |val rem - (val sh - val qh * val a)| ≤ S / 2 ^ 99 := by
      linarith only [erem, rb, tS, Sp]
    have brem : |val rem| ≤ S / 2 ^ 47 := by
      have := abs_sub_abs_le_abs_sub (val rem) (val sh - val qh * val a)
      linarith only [this, er, rb, Sp]
    have brem' : |val rem| ≤ 1 := brem.trans (by linarith only [S1])
    obtain ⟨fc, ec, -⟩ := am_addM m frem fsl brem' bsl' (by norm_num)
    have s2 : |val rem + val sl| ≤ S / 2 ^ 46 :=
      ((abs_add_le _ _).trans (add_le_add brem bsl)).trans (by linarith only [Sp])
    generalize ExecFloat.Binary.add rem sl m = c at *
    have hρ : |val c - (S - val qh * val a)| ≤ S / 2 ^ 90 := by
      have d : |val c - (val rem + val sl)| ≤ S / 2 ^ 97 := by linarith only [ec, s2, tS, Sp]
      have e : val c - (S - val qh * val a) = (val c - (val rem + val sl)) +
          (val rem - (val sh - val qh * val a)) + (val sh + val sl - S) := by ring
      have t1 := abs_add_le (val c - (val rem + val sl) +
        (val rem - (val sh - val qh * val a))) (val sh + val sl - S)
      have t2 := abs_add_le (val c - (val rem + val sl)) (val rem - (val sh - val qh * val a))
      rw [e]
      linarith only [t1, t2, d, er, shsl, Sp]
    have bc : |val c| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val c) (val rem + val sl)
      have d : |val c - (val rem + val sl)| ≤ S / 2 ^ 97 := by linarith only [ec, s2, tS, Sp]
      linarith only [this, d, s2, S1, Sp]
    obtain ⟨fql, eql, -⟩ := am_mulM m fc fia bc bia (by norm_num)
    have r := ar_quot Sp ap (R := val ia) (qh := val qh) (ql := val (ExecFloat.Binary.mul c ia m))
      (ρ := val c) (iaa.trans (by norm_num)) (hQ ▸ hq) hρ eql (hQ ▸ Q0)
    rw [← hQ] at r
    exact ⟨fqh, fql, r.1, r.2, hq⟩
  · -- below `0.7`: `a/√(1-a²)`
    simp only [ite_true] at hN hD ⊢
    subst N D
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = val a / S := ⟨_, rfl⟩
    rw [← hQ] at Q0 Q1 ⊢
    have Qp : 0 < Q := by rw [hQ]; exact div_pos ap Sp
    have aQ : val a = Q * S := by rw [hQ, div_mul_cancel₀ _ Sp.ne']
    obtain ⟨fqh, eqh, -⟩ := am_mulM m fa fish ba bish (by norm_num)
    generalize ExecFloat.Binary.mul a ish m = qh at *
    have shia : |val a * val ish - Q| ≤ Q / 2 ^ 49 * (90 / 100) := by
      have e : val a * val ish - Q = Q * (val ish * S - 1) := by rw [aQ]; ring
      rw [e]
      exact (am_mul (abs_of_pos Qp).le ishS).trans (le_of_eq (by ring))
    have pb : |val a * val ish| ≤ Q * (101 / 100) := by
      have := abs_sub_abs_le_abs_sub (val a * val ish) Q
      rw [abs_of_pos Qp] at this
      linarith only [this, shia, Qp]
    have tQ : (1 : ℝ) / 2 ^ 1000 ≤ Q / 2 ^ 500 := ar_tiny Q0
    have eq1 : |val qh - val a * val ish| ≤ Q / 2 ^ 52 * (102 / 100) := by
      linarith only [eqh, pb, tQ, Qp]
    have hq : |val qh - Q| ≤ Q / 2 ^ 49 * (11 / 10) := by
      have := abs_sub_le (val qh) (val a * val ish) Q
      linarith only [this, eq1, shia, Qp]
    have qa := abs_le.1 hq
    have qhp : 0 < val qh := by linarith only [qa.1, Qp]
    have bqh : |val qh| ≤ 3 := by
      rw [abs_of_pos qhp]; linarith only [qa.2, Q1, Qp]
    have nqh := neg_fin fqh
    have bnqh : |val (-qh)| ≤ 3 := by rw [val_neg fqh, abs_neg]; exact bqh
    have rb : |val a - val qh * val sh| ≤ val a / 2 ^ 47 := by
      have e : val a - val qh * val sh = -((val qh - Q) * val sh) - Q * (val sh - S) := by
        rw [aQ]; ring
      have sb : |val sh| ≤ S * (101 / 100) := by
        rw [abs_of_pos shp]; linarith only [sha.2, Sp]
      have t1 := am_mul hq sb
      have t2 := am_mul (abs_of_pos Qp).le shS
      have t3 := abs_sub (-((val qh - Q) * val sh)) (Q * (val sh - S))
      rw [abs_neg] at t3
      have p := mul_pos Qp Sp
      rw [e, aQ]
      linarith only [t1, t2, t3, p]
    have h200 : (3 : ℝ) ≤ 2 ^ (200 : ℤ) := by
      refine le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (show (2 : ℤ) ≤ 200 by norm_num))
    have low : ∀ t : ℝ, 1 / 2 ^ 130 ≤ t → (2 : ℝ) ^ (-484 : ℤ) ≤ |t| := fun t ht => by
      refine le_trans ?_ (ht.trans (le_abs_self t))
      rw [show (1 : ℝ) / 2 ^ 130 = 2 ^ (-130 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have qlo : 1 / 2 ^ 130 ≤ val qh := by
      have := (abs_le.1 hq).1
      linarith only [this, Q0, Qp]
    have alo : 1 / 2 ^ 130 ≤ val a := le_trans (by norm_num) a0
    have shlo : 1 / 2 ^ 130 ≤ val sh := le_trans (by norm_num) (show 1 / 2 ^ 40 ≤ val sh by
      linarith only [sha.1, S0])
    have nearr : |val (-qh) * val sh + val a| ≤ |val a| / 4 := by
      rw [val_neg fqh, show -val qh * val sh + val a = val a - val qh * val sh by ring,
        abs_of_pos (lt_of_lt_of_le (by positivity) alo)]
      exact rb.trans (by linarith only [ap])
    obtain ⟨frem, vrem⟩ := anfE_spec m nqh fsh fa
      (.inr (by rw [val_neg fqh, abs_neg]; exact low _ qlo)) (bnqh.trans h200)
      (.inr (low _ shlo)) (bsh.trans (le_trans (by norm_num) h200))
      (.inr (le_trans (le_trans (by norm_num) alo) (le_abs_self _)))
      (ba.trans (by norm_num)) nearr
    have erem := am_weaken (roundAtM_err m (val (-qh) * val sh + val a))
    rw [← vrem] at erem
    have vr : val (-qh) * val sh + val a = val a - val qh * val sh := by
      rw [val_neg fqh]; ring
    rw [vr] at erem
    generalize anfE m (-qh) sh a = rem at *
    have ta : (1 : ℝ) / 2 ^ 1000 ≤ val a / 2 ^ 500 := ar_tiny (le_trans (by norm_num) a0)
    have er : |val rem - (val a - val qh * val sh)| ≤ val a / 2 ^ 98 := by
      linarith only [erem, rb, ta, ap]
    have brem : |val rem| ≤ val a / 2 ^ 46 := by
      have := abs_sub_abs_le_abs_sub (val rem) (val a - val qh * val sh)
      linarith only [this, er, rb, ap]
    have brem' : |val rem| ≤ 1 := brem.trans (by linarith only [a1])
    have qsl : |val qh * val sl| ≤ val a / 2 ^ 47 * (11 / 10) := by
      have q' : |val qh| ≤ Q * (101 / 100) := by
        rw [abs_of_pos qhp]; linarith only [qa.2, Qp]
      have t := am_mul q' bsl
      have p := mul_pos Qp Sp
      rw [aQ]
      linarith only [t, p]
    obtain ⟨fc, ec0, -⟩ := anf_maM m nqh fsl frem bnqh bsl' brem' (by norm_num)
    have ec : |val (maM m false (-qh) sl rem) - (val (-qh) * val sl + val rem)| ≤
        |val (-qh) * val sl + val rem| / 2 ^ 52 + 1 / 2 ^ 1000 + val a / 2 ^ 98 := by
      have q2 : |val (-qh) * val sl| ≤ val a / 2 ^ 47 * (11 / 10) := by
        rw [val_neg fqh, neg_mul, abs_neg]; exact qsl
      linarith only [ec0, q2, ap]
    have vc : val (-qh) * val sl + val rem = val rem - val qh * val sl := by
      rw [val_neg fqh]; ring
    rw [vc] at ec
    generalize maM m false (-qh) sl rem = c at *
    have s2 : |val rem - val qh * val sl| ≤ val a / 2 ^ 45 :=
      ((abs_sub _ _).trans (add_le_add brem qsl)).trans (by linarith only [ap])
    have d : |val c - (val rem - val qh * val sl)| ≤ val a / 2 ^ 96 := by
      linarith only [ec, s2, ta, ap]
    have hρ : |val c - (val a - val qh * S)| ≤ val a / 2 ^ 90 := by
      have t3 : |val qh * (val sh + val sl - S)| ≤ val a / 2 ^ 94 := by
        have q' : |val qh| ≤ Q * (101 / 100) := by
          rw [abs_of_pos qhp]; linarith only [qa.2, Qp]
        have t := am_mul q' shsl
        have p := mul_pos Qp Sp
        rw [aQ]
        linarith only [t, p]
      have e : val c - (val a - val qh * S) = (val c - (val rem - val qh * val sl)) +
          (val rem - (val a - val qh * val sh)) - val qh * (val sh + val sl - S) := by ring
      have t1 := abs_sub (val c - (val rem - val qh * val sl) +
        (val rem - (val a - val qh * val sh))) (val qh * (val sh + val sl - S))
      have t2 := abs_add_le (val c - (val rem - val qh * val sl))
        (val rem - (val a - val qh * val sh))
      rw [e]
      linarith only [t1, t2, d, er, t3, ap]
    have bc : |val c| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val c) (val rem - val qh * val sl)
      linarith only [this, d, s2, a1, ap]
    obtain ⟨fql, eql, -⟩ := am_mulM m fc fish bc bish (by norm_num)
    have r := ar_quot ap Sp (R := val ish) (qh := val qh) (ql := val (ExecFloat.Binary.mul c ish m))
      (ρ := val c) (ishS.trans (by norm_num)) (hQ ▸ hq) hρ eql (hQ ▸ Q0)
    rw [← hQ] at r
    exact ⟨fqh, fql, r.1, r.2, hq⟩

/-- The word of `0.7` as a value. -/
private theorem ar_wordMid : 6999 / 10000 ≤ wordAbs wArMid ∧ wordAbs wArMid ≤ 7001 / 10000 := by
  unfold wordAbs wArMid; norm_num

/-- **The reduction** `arK`, against `arctan (arQuot a)`. -/
theorem anfArK_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (a0 : 1 / 2 ^ 27 ≤ val a)
    (a1 : val a < 1) :
    Fin64 (anfArK m a).1 ∧ Fin64 (anfArK m a).2 ∧
      |val (anfArK m a).1 + val (anfArK m a).2 - arctan (arQuot a)| ≤
        arctan (arQuot a) * (33 / 32) / 2 ^ 63 ∧
      |val (anfArK m a).2| ≤ arctan (arQuot a) * (33 / 32) / 2 ^ 16 ∧
      1 / 2 ^ 33 ≤ arctan (arQuot a) ∧
      ((bits64 a).toNat < wArMid → val a ≤ 7001 / 10000 ∧ arQuot a ≤ 1) ∧
      (¬ (bits64 a).toNat < wArMid → 6999 / 10000 ≤ val a ∧ arQuot a ≤ 105 / 100) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨hn, hv⟩ := am_word fa (le_trans (by norm_num) a0)
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨S, hS⟩ : ∃ S, S = √(1 - val a * val a) := ⟨_, rfl⟩
  have Wp : 0 < 1 - val a * val a := by
    have := mul_lt_mul'' a1 a1 ap.le ap.le
    linarith only [this]
  have SS : S * S = 1 - val a * val a := by rw [hS]; exact Real.mul_self_sqrt Wp.le
  have Sp : 0 < S := hS ▸ Real.sqrt_pos.2 Wp
  have S1 : S ≤ 1 := by
    rw [hS]
    exact Real.sqrt_le_one.2 (by have := mul_self_nonneg (val a); linarith only [this])
  have w1 : wordAbs wOne64 = 1 := sp64_wa_one
  have am : val a ≤ 1 - 1 / 2 ^ 53 := by
    have hb : (bits64 a).toNat < wOne64 := by
      by_contra hc
      have := sp64_le (a := wOne64) (by unfold wOne64; norm_num) (not_lt.1 hc)
      rw [w1, ← hv] at this
      linarith only [this, a1]
    have := sp64_le (c := wOne64 - 1) hn (by omega)
    rw [← hv] at this
    refine this.trans (le_of_eq ?_)
    unfold wordAbs wOne64; norm_num
  have S0 : 1 / 2 ^ 30 ≤ S := by
    rw [hS]
    refine Real.le_sqrt_of_sq_le ?_
    have : val a * val a ≤ val a * 1 := mul_le_mul_of_nonneg_left a1.le ap.le
    have e : (1 / 2 ^ 30 : ℝ) ^ 2 ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [this, e, am]
  -- the two forms
  have key : ∃ N D : ℝ, arQuot a = N / D ∧
      (Fin64 (anfArQ m a).1 ∧ Fin64 (anfArQ m a).2 ∧
        |val (anfArQ m a).1 + val (anfArQ m a).2 - N / D| ≤ N / D / 2 ^ 88 ∧
        |val (anfArQ m a).2| ≤ val (anfArQ m a).1 / 2 ^ 48 ∧
        |val (anfArQ m a).1 - N / D| ≤ N / D / 2 ^ 49 * (11 / 10)) ∧
      1 / 2 ^ 30 ≤ N / D ∧ N / D ≤ 2 ∧
      ((bits64 a).toNat < wArMid → val a ≤ 7001 / 10000 ∧ N / D ≤ 1) ∧
      (¬ (bits64 a).toNat < wArMid → 6999 / 10000 ≤ val a ∧ N / D ≤ 105 / 100) := by
    have gh : OnGrid ((2 : ℝ) ^ (-1 : ℤ)) := by
      simpa using onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
    by_cases hb : (bits64 a).toNat < wArMid
    · have ha7 : val a ≤ 7001 / 10000 := by
        rw [hv]; exact (wordAbs_lt hn hb).le.trans ar_wordMid.2
      have aa : val a * val a ≤ 7001 / 10000 * (7001 / 10000) :=
        mul_le_mul ha7 ha7 ap.le (by norm_num)
      have S7 : 71 / 100 ≤ S := by
        rw [hS]
        refine Real.le_sqrt_of_sq_le ?_
        linarith only [aa]
      have Q1 : val a / S ≤ 1 := by
        rw [div_le_one Sp]; linarith only [ha7, S7]
      have Q0 : 1 / 2 ^ 30 ≤ val a / S := by
        rw [le_div_iff₀ Sp]; linarith only [a0, S1]
      have half : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      have r := anf_QB m true (a := a) (y := a) (z := d64 wOne64) (N := val a) (D := S) fa fa f1
        a0 a1 S0 S1 (g1 := (2 : ℝ) ^ (-1 : ℤ)) (g2 := 1) (by rw [v1, SS]) gh onGrid_one
        (by rw [half, SS]; linarith only [aa]) (by rw [SS]; have := mul_self_nonneg (val a)
                                                   linarith only [this])
        (by rw [v1, half]; norm_num) (by rw [v1]; norm_num) (by rw [v1]; norm_num)
        (le_trans (by norm_num) a0) (by rw [SS]; linarith only [aa]) (by rw [v1]; simpa only [half] using gh)
        rfl rfl (le_trans (by norm_num) Q0) (Q1.trans (by norm_num))
      have e : anfArQ m a = anfArQB m true a a (d64 wOne64) := by
        unfold anfArQ; exact ite_eq_left hb
      refine ⟨val a, S, ?_, e ▸ r, Q0, Q1.trans (by norm_num), fun _ => ⟨ha7, Q1⟩,
        fun h => absurd hb h⟩
      unfold arQuot; rw [ite_eq_left hb, hS]
    · have ha7 : 6999 / 10000 ≤ val a := by
        rw [hv]; exact ar_wordMid.1.trans (sp64_le (by unfold wArMid; norm_num) (not_lt.1 hb))
      have aa : 6999 / 10000 * (6999 / 10000) ≤ val a * val a :=
        mul_le_mul ha7 ha7 (by norm_num) ap.le
      have big : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have gu : OnGrid (1 - val a) := by
        have s := sterbenz onGrid_one (onGrid_val fa) (by linarith only [ha7])
          (by linarith only [a1])
        rw [← s]; exact onGrid_roundAtM .nearest _
      obtain ⟨fu, vu⟩ := subM_exact m f1 fa (by
        rw [v1, abs_of_nonneg (by linarith only [a1])]; linarith only [ap, big])
        (by rw [v1]; exact gu)
      rw [v1] at vu
      generalize hu : ExecFloat.Binary.sub (d64 wOne64) a m = u at *
      have u0 : 0 < val u := by rw [vu]; linarith only [a1]
      have u1 : val u ≤ 31 / 100 := by rw [vu]; linarith only [ha7]
      have g2u : OnGrid (2 * val u) := onGrid_two_mul (onGrid_val fu)
      have sm : |val u + val u| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_pos (by linarith only [u0])]; linarith only [u1, big]
      obtain ⟨fuu, vuu⟩ := addM_spec m fu fu sm
      rw [show val u + val u = 2 * val u by ring, roundAtM_of_onGrid m g2u] at vuu
      generalize huu : ExecFloat.Binary.add u u m = uu at *
      have hW : val uu - val u * val u = S * S := by rw [vuu, SS, vu]; ring
      have W1 : val u ≤ S * S := by
        rw [← hW, vuu]
        have := mul_le_mul_of_nonneg_left (show val u ≤ 1 by linarith only [u1]) u0.le
        linarith only [this]
      have W2 : S * S ≤ 2 * val u := by
        rw [← hW, vuu]; have := mul_self_nonneg (val u); linarith only [this]
      have S72 : S ≤ 7143 / 10000 := by
        rw [hS, Real.sqrt_le_left (by norm_num)]; linarith only [aa]
      have Q1 : S / val a ≤ 105 / 100 := by
        rw [div_le_iff₀ ap]; linarith only [S72, ha7]
      have Q0 : 1 / 2 ^ 30 ≤ S / val a := by
        rw [le_div_iff₀ ap]
        have := mul_le_mul_of_nonneg_left a1.le (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)
        linarith only [this, S0]
      have r := anf_QB m false (a := a) (y := u) (z := uu) (N := S) (D := val a) fa fu fuu a0 a1
        S0 S1 (g1 := val u) (g2 := 2 * val u) hW (onGrid_val fu) g2u W1 W2 (le_of_eq vuu)
        (by rw [vuu]; linarith only [u0])
        (by rw [vuu, abs_of_pos (by linarith only [u0])]; linarith only [u1])
        (by rw [vu]; exact le_trans (by norm_num) (show 1 / 2 ^ 53 ≤ 1 - val a by linarith only [am]))
        (by
          have := mul_le_mul_of_nonneg_left (show val u ≤ 31 / 100 from u1) u0.le
          rw [← hW, vuu]; linarith only [this, u0])
        (by rw [vuu, mul_div_cancel_left₀ _ (two_ne_zero)]; exact onGrid_val fu)
        rfl rfl (le_trans (by norm_num) Q0) (Q1.trans (by norm_num))
      have e : anfArQ m a = anfArQB m false a u uu := by
        unfold anfArQ; rw [ite_eq_right hb, hu, huu]
      refine ⟨S, val a, ?_, e ▸ r, Q0, Q1.trans (by norm_num), fun h => absurd h hb,
        fun _ => ⟨ha7, Q1⟩⟩
      unfold arQuot; rw [ite_eq_right hb, hS]
  obtain ⟨N, D, eQ, ⟨fqh, fql, eq, el, ehq⟩, Q0, Q2, c1, c2⟩ := key
  rw [eQ]
  unfold anfArK
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N / D := ⟨_, rfl⟩
  rw [← hQ] at eq ehq Q0 Q2 c1 c2 ⊢
  generalize (anfArQ m a).1 = qh at *
  generalize (anfArQ m a).2 = ql at *
  have Qp : 0 < Q := lt_of_lt_of_le (by positivity) Q0
  have qa := abs_le.1 ehq
  have qhp : 0 < val qh := by linarith only [qa.1, Qp]
  have qh0 : 1 / 2 ^ 500 ≤ val qh := by
    have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 31 := by norm_num
    linarith only [this, qa.1, Q0]
  have qh1 : val qh < 255 := by linarith only [qa.2, Q2, Qp]
  obtain ⟨fh, fl, e, le⟩ := anfK_spec m fqh fql qh0 qh1 el
  have ea := abs_le.1 eq
  have s0 : 0 < val qh + val ql := by linarith only [ea.1, Qp]
  have Alo : Q / 5 ≤ arctan Q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan Qp.le)
    have : Q * Q ≤ 2 * 2 := mul_le_mul Q2 Q2 Qp.le (by norm_num)
    refine div_le_div_of_nonneg_left Qp.le (by positivity) ?_
    nlinarith only [this]
  have Ap : 0 < arctan Q := lt_of_lt_of_le (by linarith only [Qp]) Alo
  have dA : |arctan (val qh + val ql) - arctan Q| ≤ arctan Q / 2 ^ 85 := by
    have p : 0 ≤ (val qh + val ql) * Q := (mul_pos s0 Qp).le
    refine (Mathri.Real.abs_arctan_sub_le (by linarith only [p])).trans ?_
    refine (div_le_self (abs_nonneg _) (by linarith only [p])).trans (eq.trans ?_)
    linarith only [Alo, Qp]
  have dAa := abs_le.1 dA
  refine ⟨fh, fl, ?_, ?_, ?_, c1, c2⟩
  · have := abs_sub_le (val (anfK m qh ql).1 + val (anfK m qh ql).2)
      (arctan (val qh + val ql)) (arctan Q)
    linarith only [this, e, dA, dAa.2, Ap]
  · linarith only [le, dAa.2, Ap]
  · refine le_trans ?_ Alo
    linarith only [Q0]

end Mathri.Atan
