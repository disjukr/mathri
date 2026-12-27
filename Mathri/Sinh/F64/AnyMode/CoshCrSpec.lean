/-
`Mathri.Sinh.chaCR` in any rounding mode `m` returns NaN or `cosh x` rounded in `m`, on
`2^-26 ≤ |x| < 708` (`chaCR_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.CoshCrFn
public import Mathri.Sinh.F64.AnyMode.CrEnd
public import Mathri.Sinh.F64.AnyMode.CrBig
import Mathri.Sinh.F64.AnyMode.CrSmall
import Mathri.Sinh.F64.AnyMode.CoshCrReal
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer)
open Mathri.Expm1 (zwF zw_spec isRound_fin)

set_option exponentiation.threshold 2000

/-! ## The small path -/

private theorem cha_small (m : Mode) {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a)
    (h2 : val a ≤ 1 / 2 ^ 11) :
    zwF m (chaCRSmall m a).1 (chaCRSmall m a).2.1 (chaCRSmall m a).2.2 id = altNaN64 ∨
      IsRound m (Real.cosh (val a))
        (zwF m (chaCRSmall m a).1 (chaCRSmall m a).2.1 (chaCRSmall m a).2.2 id) := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOneC) ∧ val (d64 wOneC) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := wOneC) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fh, vh⟩ : Fin64 (d64 wHalfC) ∧ val (d64 wHalfC) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := wHalfC) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fc, vc⟩ : Fin64 (d64 wC24) ∧ val (d64 wC24) = 6004799503160661 / 2 ^ 57 := by
    obtain ⟨f, v⟩ := of_decodes (w := wC24) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fS, vS⟩ : Fin64 (d64 wChS) ∧ val (d64 wChS) = 1 / 2 ^ 49 := by
    obtain ⟨f, v⟩ := of_decodes (w := wChS) (q := 1 / 2 ^ 49) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fF, vF⟩ : Fin64 (d64 wChF) ∧ val (d64 wChF) = 1 / 2 ^ 100 := by
    obtain ⟨f, v⟩ := of_decodes (w := wChF) (q := 1 / 2 ^ 100) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have ha1 : |val a| ≤ 1 := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2]
  obtain ⟨g2, e2, b2⟩ := rm_mul m ha ha ha1 ha1 (by norm_num)
  have b2' := b2.trans (by norm_num : 2 * (1 * 1) + 1 ≤ (3 : ℝ))
  have bc : |val (d64 wC24)| ≤ 1 := by rw [vc]; norm_num
  have bh : |val (d64 wHalfC)| ≤ 1 := by rw [vh]; norm_num
  have bS : |val (d64 wChS)| ≤ 1 := by rw [vS]; norm_num
  have bF : |val (d64 wChF)| ≤ 1 := by rw [vF]; norm_num
  obtain ⟨gq, eq, bq⟩ := rm_fma m g2 fc fh b2' bc bh (by norm_num)
  obtain ⟨gl, el, -⟩ := rm_mul m g2 gq b2'
    (bq.trans (by norm_num : 2 * (3 * 1 + 1) + 1 ≤ (9 : ℝ))) (by norm_num)
  obtain ⟨gw, ew, -⟩ := rm_fma m g2 fS fF b2' bS bF (by norm_num)
  have hC : |val (d64 wC24) - 1 / 24| ≤ 1 / 2 ^ 56 := by rw [vc]; norm_num
  have e2' := weakM e2
  have eq' := weakM eq
  have el' := weakM el
  have ew' := weakM ew
  rw [vh] at eq'
  rw [vS, vF] at ew'
  obtain ⟨hV, hl, hw, hc⟩ := chaCR_small_real h1 h2 hC e2' eq' el' ew'
  have c1 := Real.one_le_cosh (val a)
  have ht : val a * val a ≤ 1 := by
    have := mul_le_mul h2 h2 (le_trans (by positivity) h1) (by norm_num)
    linarith only [this]
  refine small_end m f1 gl gw (by change |val (d64 wOneC)| ≤ 1; rw [v1]; norm_num) (hl.trans ht) hw
    (δ := 5 / 4 * (val a * val a) / 2 ^ 50) ?_ hc ?_
  · change |val (d64 wOneC) + _ - _| ≤ _
    rw [v1]; exact hV
  · rw [abs_of_pos (by linarith only [c1])]
    exact le_trans (by norm_num) c1

/-! ## The programs -/

private theorem t22 : Fin64 (d64 wT22) ∧ val (d64 wT22) = 22 := t22_spec'

private theorem lt22 {a : Binary64} (ha : Fin64 a) : (d64 wT22 : Binary64) < a ↔ 22 < val a := by
  rw [lt_iff t22.1 ha, t22.2]

/-- **`cosh` rounded, or NaN**, on `2^-26 ≤ |x| < 708`. -/
theorem chaCR_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 1 / 2 ^ 26 ≤ |val x|) (hxa : |val x| < 708) :
    chaCR E m x = altNaN64 ∨ IsRound m (Real.cosh (val x)) (chaCR E m x) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  have hc : Real.cosh (val x) = Real.cosh (val (ExecFloat.Binary.abs x)) := by
    rw [va, Real.cosh_abs]
  unfold chaCR
  dsimp only
  simp only [wAbsMask] at *
  simp only [hw, haeq]
  rw [hc]
  rw [← va] at h0 hxa
  generalize ExecFloat.Binary.abs x = a at *
  have hw11 : wordAbs 0x3f40000000000000 = 1 / 2 ^ 11 := by unfold wordAbs; norm_num
  have cmp := word_cmp hx (c := 0x3f40000000000000) (by norm_num)
  by_cases h11 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT11.toNat
  · rw [ite_eq_left h11]
    have := cmp.1 h11
    rw [hw11, ← va] at this
    exact cha_small m fa h0 this.le
  rw [ite_eq_right h11]
  have g11 := ge_of_word hx (c := 0x3f40000000000000) (by norm_num) h11
  rw [hw11, ← va] at g11
  by_cases h22 : (d64 wT22 : Binary64) < a
  · rw [ite_eq_left h22]
    rw [lt22 fa] at h22
    obtain ⟨ie, A, B, hsc, i1, i2, fth, ffl, t1, t2, hfl, hp, -, -, V8, hV, -⟩ :=
      big_ker hI m fa h22 hxa rfl
    generalize acKer E m a = k at *
    obtain ⟨th, fl, sb⟩ := k
    dsimp only at *
    obtain ⟨f2, v2⟩ := chaTwo_spec hsc i1 i2
    unfold chaCREnd
    exact ker_end m fth ffl fth f2 v2 i1 i2 t1 (by linarith only [t2])
      (by rw [sub_self, abs_zero]; exact div_nonneg (by linarith only [t1]) (by positivity))
      (by rw [abs_of_pos (by linarith only [t1])]; linarith only [t2])
      (hfl.trans (by linarith only [t1])) (hfl.trans (by linarith only [t2])) hp
      (le_trans (by norm_num) (le_trans V8 (le_abs_self _))) hV.symm
  rw [ite_eq_right h22]
  have h22' : val a ≤ 22 := not_lt.1 fun h => h22 ((lt22 fa).2 h)
  have h11' : 1 / 2 ^ 11 ≤ val a := g11
  obtain ⟨ie, A, B, hsc, i1, i2, fth, ffl, ffl2, t1, t2, u1, u2, hfl, hfl2, hA, hB, fD, hD0, hD2,
    Ar1, -, B0, -, fN, vN, hN, hV, -⟩ := two_ker hI m fa h11' h22' rfl rfl
  generalize acKer E m a = k at *
  generalize acKer E m (-a) = k2 at *
  obtain ⟨th, fl, sb⟩ := k
  obtain ⟨th2, fl2, sb2⟩ := k2
  dsimp only at *
  unfold chaCREnd chaMidHL
  dsimp only
  set D := chaD sb sb2
  set N := ExecFloat.Binary.mul th2 D m with hNd
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := by rw [vN]; exact hN
  have bth : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [t1])]; exact t2
  have bN : |val N| ≤ 2 := by rw [abs_of_nonneg hN0]; linarith only [hNle, t2]
  obtain ⟨gh, eh, -⟩ := rm_add m fth fN bth bN (by norm_num)
  have s4 : |val th + val N| ≤ 4 := (abs_add_le _ _).trans (by linarith only [bth, bN])
  obtain ⟨-, vh⟩ := addM_spec m fth fN (s4.trans (by norm_num))
  set h := ExecFloat.Binary.add th N m
  set c := val th + val th2 * val D with hcd
  have hcN : c = val th + val N := by rw [hcd, vN]
  have c1 : 1 ≤ c := by linarith only [hcN, t1, hN0]
  have c4 : c ≤ 4 := by linarith only [hcN, hNle, t2]
  obtain ⟨gl, r1, r2, r3, r4⟩ := mid_fl m (σ := 1) (Or.inl rfl) fth ffl ffl2 fD fN t1 t2 u1 u2
    hfl hfl2 hA hB hD0 hD2 vN hN hcd (Nσ := N) (fl2σ := fl2) (h := h) fN (by rw [one_mul]) ffl2
    (adde := fun d => ExecFloat.Binary.add d N m) (by rw [one_mul]) gh (weakM eh) vh
    (fun d fd bd => by
      obtain ⟨g, e, -⟩ := rm_add m fd fN bd bN (by norm_num)
      exact ⟨g, weakM e⟩) rfl rfl
  rw [one_mul] at r1
  have hhc : |val h - c| ≤ c / 2 ^ 51 := by
    rw [hcN]
    have e := weakM eh
    rw [abs_of_nonneg (show 0 ≤ val th + val N by linarith only [t1, hN0])] at e
    linarith only [e, t1, hN0]
  obtain ⟨f2, v2⟩ := chaTwo_spec hsc i1 (by omega)
  have hV16 : 1 / 16 ≤ |A + B * val D| := by
    refine le_trans ?_ (le_abs_self _)
    linarith only [Ar1, mul_nonneg B0 hD0.le]
  exact ker_end m gh gl gh f2 v2 i1 (by omega) c1 c4 hhc r3 r2 r4 r1 hV16 hV.symm

end Mathri.Sinh
