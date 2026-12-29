/-
The kernels of the binary32 Hurwitz zeta function, with FMA and without: the tail of the logarithm
(`tl_ok`), the logarithm of `powf` (`lg_spec`) and its exponential (`ex_spec`).
-/
module

public import Mathri.Special.Zeta.F32.Fn
import Mathri.Pow.F32.P0.Cert
import Mathri.Pow.F32.P0.Core
import Mathri.Pow.F32.P0.Kernel
import Mathri.Pow.F32.Kernel
import Mathri.Pow.F32.Red

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.F64 Mathri.Pow Mathri.Pow.F32.P0.Cert Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The kernels -/

/-- The Estrin tail of `powf`'s logarithm without FMA. -/
private theorem pwTail_ok {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7) :
    L2TailOK (pwLogTail W) (35 / 10 / 2 ^ 53) := by
  intro w ll hwf hw hllf hll
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hL.bnd
  have hdec := hL.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨f7, v7⟩ := of_decodes d7
  have cast_le : ∀ {q c : ℚ}, |q| ≤ c → |(q : ℝ)| ≤ c := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have r1 := cast_le hc1; have r2 := cast_le hc2; have r3 := cast_le hc3
  have r4 := cast_le hc4; have r5 := cast_le hc5; have r6 := cast_le hc6; have r7 := cast_le hc7
  push_cast at r1 r2 r3 r4 r5 r6 r7
  have b1 : |val (f64w W.wC1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 73 / 100 := by rw [v2]; exact r2
  have b3 : |val (f64w W.wC3)| ≤ 49 / 100 := by rw [v3]; exact r3
  have b4 : |val (f64w W.wC4)| ≤ 37 / 100 := by rw [v4]; exact r4
  have b5 : |val (f64w W.wC5)| ≤ 29 / 100 := by rw [v5]; exact r5
  have b6 : |val (f64w W.wC6)| ≤ 1 / 4 := by rw [v6]; exact r6
  have b7 : |val (f64w W.wC7)| ≤ 21 / 100 := by rw [v7]; exact r7
  obtain ⟨fw2, ew2, aw2⟩ := rn_mul hwf hwf hw hw (by norm_num)
  obtain ⟨fm3, em3, am3⟩ := rn_mul hwf f3 hw b3 (by norm_num)
  obtain ⟨fp23, ep23, ap23⟩ := rn_add f2 fm3 b2 am3 (by norm_num)
  obtain ⟨fm5, em5, am5⟩ := rn_mul hwf f5 hw b5 (by norm_num)
  obtain ⟨fp45, ep45, ap45⟩ := rn_add f4 fm5 b4 am5 (by norm_num)
  obtain ⟨fm7, em7, am7⟩ := rn_mul hwf f7 hw b7 (by norm_num)
  obtain ⟨fp67, ep67, ap67⟩ := rn_add f6 fm7 b6 am7 (by norm_num)
  obtain ⟨fm67, em67, am67⟩ := rn_mul fw2 fp67 aw2 ap67 (by norm_num)
  obtain ⟨fq47, eq47, aq47⟩ := rn_add fp45 fm67 ap45 am67 (by norm_num)
  obtain ⟨fm47, em47, am47⟩ := rn_mul fw2 fq47 aw2 aq47 (by norm_num)
  obtain ⟨fq27, eq27, aq27⟩ := rn_add fp23 fm47 ap23 am47 (by norm_num)
  obtain ⟨fm27, em27, am27⟩ := rn_mul hwf fq27 hw aq27 (by norm_num)
  obtain ⟨fa1, ea1, aa1⟩ := rn_add f1 fm27 b1 am27 (by norm_num)
  obtain ⟨fp, ep, -⟩ := rn_mul hwf fa1 hw aa1 (by norm_num)
  rw [v1, v2, v3, v4, v5, v6, v7] at *
  obtain ⟨hi1, hi2⟩ := pwLogInner_real hw r1 r2 r3 r4 r5 r6 r7 ew2 em3 ep23 em5 ep45 em7 ep67
    em67 eq47 em47 eq27 em27 ea1
  have hq : |val (pwLogPoly W w) - val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)| ≤
      292 / 100 / 2 ^ 53 * |val w| + η := Mathri.Log2.l2Q_real hi1 hi2 ep
  have happ := Mathri.Log2.l2Approx (Mathri.Log2.l2PolyOK_spec hL.poly) hw
  have hp : |val (pwLogPoly W w) - Real.logb 2 (1 + val w)| ≤ 35 / 10 / 2 ^ 53 * |val w| + η := by
    have e : val (pwLogPoly W w) - Real.logb 2 (1 + val w) =
        (val (pwLogPoly W w) - val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)) +
          (val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w) - Real.logb 2 (1 + val w)) := by ring
    rw [e]
    have := abs_add_le (val (pwLogPoly W w) - val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w))
      (val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w) - Real.logb 2 (1 + val w))
    have hw0 := abs_nonneg (val w)
    linarith only [this, hq, happ, hw0]
  have hpa : |val (pwLogPoly W w)| ≤ 1 / 2 := by
    have h1 := abs_le_of_sub hq
    have h2 : |val w * Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)| ≤ 1 / 100 := by
      rw [abs_mul]
      have hi : |Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w)| ≤ 146 / 100 := by
        have := abs_sub_abs_le_abs_sub (Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w))
          (val (f64w W.wC1 + w * (f64w W.wC2 + w * f64w W.wC3 +
            w * w * (f64w W.wC4 + w * f64w W.wC5 + w * w * (f64w W.wC6 + w * f64w W.wC7)))))
        rw [abs_sub_comm] at this
        linarith only [this, hi1, hi2]
      have := mul_le_mul hw hi (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hη := η_le
    linarith only [h1, h2, hw, hη]
  obtain ⟨ft, et, at1⟩ := rn_add fp hllf hpa hll (by norm_num)
  refine ⟨ft, ?_, val (pwLogPoly W w), ?_, et⟩
  · have h1 := abs_le_of_sub et
    have h2 := abs_add_le (val (pwLogPoly W w)) (val ll)
    have hu : u = 1 / 2 ^ 53 := by norm_num
    have hη := η_le
    rw [hu] at h1
    change |val (pwLogPoly W w + ll)| ≤ 1
    unfold pwLogPoly at h2 hpa ⊢
    linarith only [h1, h2, hpa, hll, hη]
  · have hη0 : (0 : ℝ) ≤ η := by positivity
    linarith only [hp, hη0]

theorem tl_ok (b : Bool) : L2TailOK (tlF b) (1 / 2 ^ 36) := by
  cases b
  · intro w ll h1 h2 h3 h4
    obtain ⟨k1, k2, p, k3, k4⟩ := pwTail_ok Log2.F32.Inst.inst w ll h1 h2 h3 h4
    refine ⟨k1, k2, p, k3.trans ?_, k4⟩
    have := mul_le_mul_of_nonneg_right (show (35 / 10 / 2 ^ 53 : ℝ) ≤ 1 / 2 ^ 36 by norm_num) (abs_nonneg (val w))
    linarith only [this]
  · exact pqTail_ok linst

theorem lg_spec (b : Bool) {q : Binary32} (hq : F32.Fin32 q) (h0 : 0 < F32.val q) :
    Fin64 (lgF b q) ∧
      |val (lgF b q) - Real.logb 2 (F32.val q)| ≤ 1 / 2 ^ 35 * |Real.logb 2 (F32.val q)| + 8 * η := by
  cases b
  · obtain ⟨h1, h2⟩ := pwLog_spec Log2.F32.Inst.inst hq h0
    refine ⟨h1, h2.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (show (7 * u : ℝ) ≤ 1 / 2 ^ 35 by rw [u_eq]; norm_num)
      (abs_nonneg (Real.logb 2 (F32.val q)))
    linarith only [this]
  · exact pqLog_spec linst hq h0

theorem ex_spec (b : Bool) {t : Binary64} (ft : Fin64 t) (h1 : -151 ≤ val t) (h2 : val t < 128) :
    Fin64 (exF b t) ∧ |val (exF b t) - (2 : ℝ) ^ val t| ≤ 1 / 2 ^ 35 * (2 : ℝ) ^ val t := by
  cases b
  · obtain ⟨k1, k2⟩ := pwE_spec Exp2.F32.Inst.inst ft h1 h2
    refine ⟨k1, k2.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by norm_num) _))⟩
  · exact pqE_spec einst ft h1 h2

end Mathri.Special.Zeta.F32
