/-
The `_pN` tiers of the binary64 `rsqrt` outside round-to-nearest: `1 / √x` in the arithmetic of the caller's
mode (`Mathri.Rsqrt.F64.P2.fn`'s program under another C name), within `2^2` ulp in every mode, without FMA
and without a switch of the mode. It replaces the integer program of `_cr` there.
-/
module

public import Mathri.Rsqrt.F64.P2.Fn
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.Alt64
public import Mathri.Rsqrt.F64.CR.Any
public import Mathri.Rsqrt.F64.P2.Gen
public import Mathri.Rsqrt.F64.P2.GenDiv
public import Mathri.Rsqrt.F64.P43.Gen
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Rsqrt.F64.AnyMode.NoFma

open Mathri Mathri.F64 Mathri.Rsqrt.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The program of the directed modes: `1 / √x`. -/
def anyFn : Mathri.IR.Fn1D := ⟨"mathri_rsqrt_p2_any", P2.fn.body⟩

theorem anyFn_runM (m : Mode) (x : Binary64) : anyFn.runM m x = rsShell64 (P2.p2K m) x :=
  P2.fn_runM m x

private theorem onGrid_pow {E : ℤ} (h : -1074 ≤ E) : OnGrid ((2 : ℝ) ^ E) :=
  ⟨1, E, by rw [Int.cast_one, one_mul], by norm_num, h⟩

/-- `ulp v ≤ 2^-52·v` for `v` in the normal range. -/
private theorem ulp_le_rel {v : ℝ} (hv : (2 : ℝ) ^ (-600 : ℤ) ≤ v) : ulp v ≤ v / 2 ^ 52 := by
  have v0 : 0 < v := (two_zpow_pos _).trans_le hv
  have h1 : (2 : ℝ) ^ Int.log 2 v ≤ v := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) one_lt_two v0
    exact_mod_cast this
  have h2 : v < (2 : ℝ) ^ (Int.log 2 v + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) one_lt_two v
    exact_mod_cast this
  have h3 : (-600 : ℤ) < Int.log 2 v + 1 :=
    (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (hv.trans_lt h2)
  refine (ulp_le_of_lt v0.ne' (E := Int.log 2 v + 1) (by omega) (by rwa [abs_of_pos v0])).trans ?_
  rw [show Int.log 2 v + 1 - 53 = Int.log 2 v - 52 by ring, zpow_sub₀ (by norm_num),
    show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- **`1 / √x` in any mode is within `4` ulp**, of a finite `x > 0`. -/
theorem p2K_near (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (P2.p2K m x) ∧ |val (P2.p2K m x) - rsqrtR (val x)| ≤ 2 ^ (2 : ℤ) * ulp (rsqrtR (val x)) := by
  obtain ⟨xl, -⟩ := val_range hx hpos
  obtain ⟨vl, vh⟩ := rsqrt_range hx hpos
  have one : Fin64 (ExecFloat.Binary.ofNatBits P2.oneW : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits P2.oneW : Binary64) = 1 := by
    have := of_decodes (w := P2.oneW) (q := 1) (by decide +kernel)
    push_cast at this; exact this
  set q := Real.sqrt (val x) with hqd
  set v := rsqrtR (val x) with hvd
  have q0 : 0 < q := Real.sqrt_pos.2 hpos
  have v0 : 0 < v := (two_zpow_pos _).trans_le vl
  have hvq : v = q⁻¹ := by rw [hvd, rsqrtR]
  have ql : (2 : ℝ) ^ (-537 : ℤ) ≤ q := by
    rw [hqd, Real.le_sqrt (by positivity) hpos.le]
    refine le_trans (le_of_eq (by rw [← zpow_natCast, ← zpow_mul]; norm_num)) xl
  obtain ⟨fs, vs⟩ := sqrtM_spec m hx hpos.le
  rw [← hqd] at vs
  unfold P2.p2K
  set s := ExecFloat.Binary.sqrt x m with hsd
  clear_value s
  have s1 : (2 : ℝ) ^ (-537 : ℤ) ≤ val s := by
    have g : OnGrid ((2 : ℝ) ^ (-537 : ℤ)) := onGrid_pow (by omega)
    rw [vs, ← roundAtM_of_onGrid m g]; exact Model.roundAt_mono fmt ql m
  have s0 : 0 < val s := (two_zpow_pos _).trans_le s1
  have eqs : |val s - q| ≤ q / 2 ^ 52 := by
    rw [vs, Model.roundAt_eq_round]
    refine (round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _).trans ?_
    exact ulp_le_rel ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ql)
  have hbig : |1 / val s| ≤ 2 ^ (537 : ℤ) := by
    rw [abs_of_pos (one_div_pos.2 s0), one_div]
    refine (inv_anti₀ (two_zpow_pos _) s1).trans (le_of_eq ?_)
    rw [← zpow_neg]; norm_num
  obtain ⟨fy, vy⟩ := divM_spec m one.1 fs s0.ne' (by
    rw [one.2]; exact hbig.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [one.2] at vy
  refine ⟨fy, ?_⟩
  -- the binade of `v`
  set E := Int.log 2 v + 1 with hE
  have h1 : (2 : ℝ) ^ (E - 1) ≤ v := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) one_lt_two v0
    rw [hE, add_sub_cancel_right]; exact_mod_cast this
  have h2 : v < (2 : ℝ) ^ E := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) one_lt_two v
    rw [hE]; exact_mod_cast this
  have E1 : (-512 : ℤ) < E := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (vl.trans_lt h2)
  have E2 : E - 1 ≤ 537 := (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (h1.trans vh)
  have uv : (2 : ℝ) ^ (E - 53) ≤ ulp v := by
    have := ulp_ge_pow (v := v) (E := E - 1) (by rwa [abs_of_pos v0])
    rwa [show E - 1 - 52 = E - 53 by ring] at this
  have u0 : 0 ≤ ulp v := (two_zpow_pos _).le.trans uv
  have vu : v ≤ 2 ^ 53 * ulp v := by
    refine h2.le.trans ?_
    have e : (2 : ℝ) ^ E = 2 ^ 53 * 2 ^ (E - 53) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_left uv (by positivity)
  -- `1/s` is near `v`
  have near : |1 / val s - v| ≤ 21 / 10 * ulp v := by
    have sl : q * (1 - 1 / 2 ^ 52) ≤ val s := by
      have := (abs_le.1 eqs).1
      rw [mul_sub, mul_one, mul_one_div]; linarith only [this]
    have e : 1 / val s - v = (q - val s) / val s * v := by
      rw [hvq]; field_simp
    rw [e, abs_mul, abs_div, abs_sub_comm, abs_of_pos s0, abs_of_pos v0]
    have h3 : |val s - q| / val s ≤ 21 / 20 / 2 ^ 52 := by
      rw [div_le_iff₀ s0]
      refine eqs.trans ?_
      have h4 : q ≤ 21 / 20 * val s := by
        have h5 : (20 / 21 : ℝ) ≤ 1 - 1 / 2 ^ 52 := by norm_num
        have := mul_le_mul_of_nonneg_left h5 q0.le
        linarith only [this, sl]
      linarith only [h4]
    refine (mul_le_mul_of_nonneg_right h3 v0.le).trans ?_
    linarith only [vu]
  have ey : |val (ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits P2.oneW) s m) - 1 / val s| ≤
      ulp v := by
    rw [vy]
    by_cases c : 1 / val s < 2 ^ E
    · rw [Model.roundAt_eq_round]
      refine (round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ _).trans ?_
      refine (ulp_le_of_lt (E := E) (one_div_pos.2 s0).ne' (by omega) (by
        rwa [abs_of_pos (one_div_pos.2 s0)])).trans uv
    · have g : OnGrid ((2 : ℝ) ^ (-E)) := onGrid_pow (by omega)
      have le1 : val s ≤ 2 ^ (-E) := by
        have := inv_anti₀ (two_zpow_pos E) (not_lt.1 c)
        rwa [one_div, inv_inv, ← zpow_neg] at this
      have le2 : (2 : ℝ) ^ (-E) ≤ val s := by
        have h6 : (2 : ℝ) ^ (-E) ≤ q := by
          have := inv_anti₀ v0 h2.le
          rwa [← zpow_neg, hvq, inv_inv] at this
        rw [vs, ← roundAtM_of_onGrid m g]; exact Model.roundAt_mono fmt h6 m
      have es : val s = 2 ^ (-E) := le_antisymm le1 le2
      have eq1 : 1 / val s = 2 ^ E := by rw [es, one_div, ← zpow_neg, neg_neg]
      have gE : OnGrid ((2 : ℝ) ^ E) := onGrid_pow (by omega)
      rw [eq1, roundAtM_of_onGrid m gE, sub_self, abs_zero]; exact u0
  refine (abs_sub_le _ (1 / val s) v).trans ?_
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  linarith only [ey, near, u0]

/-- **`1 / √x` keeps the promise within `2^2` ulp in every mode.** -/
theorem any (m : Mode) : RsqrtSpec64 (anyFn.runM m) 2 := by
  have e : anyFn.runM m = rsShell64 (P2.p2K m) := funext (anyFn_runM m)
  rw [e]
  exact rsShell64_spec _ _ fun x hx hpos => p2K_near m hx hpos

/-- **A tier within `2^p` ulp in every mode of C**: `f` in round-to-nearest, `anyFn` outside it on the
finite inputs. -/
theorem alt_spec {f : Mathri.IR.Fn1D} {p : ℤ} (hp : 2 ≤ p) (hf : RsqrtSpec64 f.run p) (m : Mode) :
    RsqrtSpec64 (f.runAlt64 anyFn CR.Any.finBound m) p := by
  by_cases hn : m = .nearest
  · have e : f.runAlt64 anyFn CR.Any.finBound m = f.run := by
      funext x; unfold Mathri.IR.Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd hn h.1)]
    rw [e]; exact hf
  have hfin : ∀ x, Fin64 x → f.runAlt64 anyFn CR.Any.finBound m x = anyFn.runM m x := fun x hx => by
    unfold Mathri.IR.Fn1D.runAlt64
    rw [ite_eq_left_iff.2 (fun h => absurd ⟨hn, (CR.Any.cond_iff x).2 hx⟩ h)]
  have hnf : ∀ x, ¬ Fin64 x → f.runAlt64 anyFn CR.Any.finBound m x = f.run x := fun x hx => by
    unfold Mathri.IR.Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd ((CR.Any.cond_iff x).1 h.2) hx)]
  obtain ⟨hf1, e1, e2, e3, e4, e5, e6⟩ := hf
  obtain ⟨hg1, g1, g2, g3, g4, g5, g6⟩ := any m
  have z1 : Fin64 zero64 := by unfold zero64 Fin64; decide
  have z2 : Fin64 Mathri.Rsqrt.nzero64 := by unfold Mathri.Rsqrt.nzero64 Fin64; decide
  have n1 : ¬ Fin64 inf64 := by unfold inf64 Fin64; decide
  have n2 : ¬ Fin64 ninf64 := by unfold ninf64 Fin64; decide
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · rw [hfin x hx]
    obtain ⟨hf', he⟩ := hg1 x hx hpos
    refine ⟨hf', he.trans (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) hp) ?_)⟩
    exact le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
  · rw [hfin _ z1]; exact g1
  · rw [hfin _ z2]; exact g2
  · rw [hnf _ n1]; exact e3
  · rw [hfin x hx]; exact g4 x hx hneg
  · rw [hnf _ n2]; exact e5
  · rw [hnf x (fun h => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans h))]
    exact e6 x hx

/-- The entry of a tier. -/
def alt (c : CertifiedRsqrt) (hp : 2 ≤ c.p) (thm : String) : AltMode64 :=
  ⟨rsqrt, rsqrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofRsqrt c, anyFn, CR.Any.finBound,
    fun m _ => alt_spec hp c.sound m, thm⟩

/-- For `mathri_rsqrt_p2`, in place of `Mathri.Rsqrt.F64.P2.Gen.alt`. -/
def p2 : AltMode64 := alt P2.Gen.p2 (by decide) "Mathri.Rsqrt.F64.AnyMode.NoFma.p2"

/-- For `mathri_rsqrt_p2_div`, in place of `Mathri.Rsqrt.F64.P2.GenDiv.alt`. -/
def p2Div : AltMode64 := alt P2.GenDiv.p2 (by decide) "Mathri.Rsqrt.F64.AnyMode.NoFma.p2Div"

/-- For `mathri_rsqrt_p43`, in place of `Mathri.Rsqrt.F64.P43.Gen.alt`. -/
def p43 : AltMode64 := alt P43.Gen.p43 (by decide) "Mathri.Rsqrt.F64.AnyMode.NoFma.p43"

end Mathri.Rsqrt.F64.AnyMode.NoFma
