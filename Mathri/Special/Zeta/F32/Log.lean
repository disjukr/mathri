/-
`log2 X` of a binary64 `X` in `[1/2, 2^130]` (`dLog`): the kernel of `log2f` (`Mathri.Log2.l2KerG`, its
tables) on a full significand, where `w = z·R - 1` is rounded, so that the error is absolute: `2^-43`
(`dLog_spec`).
-/
module

public import Mathri.Log2.F32.Fn
public import Mathri.Log2.F32.Kernel
public import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel, with the tail `tl w Ll[j] ≈ log2(1 + w) + Ll[j]`. -/
def dLog (W : L2Words) (tl : Binary64 → Binary64 → Binary64) (X : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - (kk <<< 52) + 0x4000000000000000#64).toNat
  let w := z * l2Tab W.R iw - f64w wOne
  (cvt64F kk - f64w w1024 + l2Tab W.Lh iw) + tl w (l2Tab W.Ll iw)

theorem logb_lip {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.logb 2 a - Real.logb 2 b| ≤ 3 * |a - b| := by
  have key : ∀ {a b : ℝ}, 1 / 2 ≤ a → 1 / 2 ≤ b → Real.logb 2 a - Real.logb 2 b ≤ 3 * |a - b| := by
    intro a b ha hb
    have b0 : 0 < b := by linarith only [hb]
    have a0 : 0 < a := by linarith only [ha]
    have h1 := Real.log_le_sub_one_of_pos (div_pos a0 b0)
    rw [Real.log_div a0.ne' b0.ne'] at h1
    have h2 : a / b - 1 ≤ 2 * |a - b| := by
      rw [show a / b - 1 = (a - b) / b by field_simp, div_le_iff₀ b0]
      have h3 := le_abs_self (a - b)
      have h4 := mul_le_mul_of_nonneg_left hb (abs_nonneg (a - b))
      linarith only [h3, h4]
    have hL := Mathri.Real.log2_gt
    have hL0 := Mathri.Real.log2_pos
    rw [Mathri.Real.logb2_eq, Mathri.Real.logb2_eq, ← sub_div, div_le_iff₀ hL0]
    have h5 := mul_le_mul_of_nonneg_left hL.le (abs_nonneg (a - b))
    linarith only [h1, h2, h5, abs_nonneg (a - b)]
  rw [abs_le]
  have h1 := key ha hb
  have h2 := key hb ha
  rw [abs_sub_comm] at h2
  constructor <;> linarith only [h1, h2]

/-- The word of `X`. -/
private theorem word_of {X : Binary64} (fX : Fin64 X) (h1 : 1 / 2 ≤ val X) (h2 : val X ≤ 2 ^ 130) :
    1022 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X ∧ ExecFloat.Binary.toNatBits X < 1154 * 2 ^ 52 ∧
      wordAbs (ExecFloat.Binary.toNatBits X) = val X := by
  have X0 : 0 < val X := by linarith only [h1]
  have hs : ExecFloat.Binary.toNatBits X < 2 ^ 63 := by
    by_contra h
    exact absurd ((val_word_sign X fX).2.1 (not_lt.1 h)) (not_le.2 X0)
  have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X % 2 ^ 63 := by
    by_contra hc
    have := le_of_not_gt fun h => hc ((Nat.le_of_not_lt fun h' => absurd ((word_cmp fX (c := 2 ^ 52) le_rfl).1 h') (not_lt.2 h.le)))
    have e : wordAbs (2 ^ 52) ≤ 1 / 4 := by
      refine (wordAbs_bounds _).2.le.trans ?_
      refine (zpow_le_zpow_right₀ (by norm_num) (show _ ≤ (-2 : ℤ) by norm_num)).trans (by norm_num)
    rw [abs_of_pos X0] at this
    have h3 := this.trans e
    linarith only [h3, h1]
  have hv := (sp64_abs fX hw).2.2.2
  rw [abs_of_pos X0, Nat.mod_eq_of_lt hs] at hv
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits X)
  rw [← hv] at b1 b2
  refine ⟨?_, ?_, hv.symm⟩
  · by_contra h
    have : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits X / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    linarith only [this, b2, h1, e]
  · by_contra h
    have : (2 : ℝ) ^ (131 : ℤ) ≤ 2 ^ (((ExecFloat.Binary.toNatBits X / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (130 : ℕ) < 2 ^ (131 : ℤ) := by norm_num
    linarith only [this, b1, h2, e]

/-- `w`: the product is rounded, the difference exact. -/
private theorem w_err {Z RR : Binary64} {z r : ℝ} (fZ : Fin64 Z) (vZ : val Z = z) (fR : Fin64 RR) (vR : val RR = r)
    (hw : |z * r - 1| ≤ 1 / 256) :
    Fin64 (Z * RR - f64w wOne) ∧ |val (Z * RR - f64w wOne)| ≤ 1 / 256 ∧
      |val (Z * RR - f64w wOne) - (z * r - 1)| ≤ 1 / 2 ^ 51 := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have zr : |z * r| ≤ 257 / 256 := by rw [abs_le]; constructor <;> linarith only [w1, w2]
  have fP : Fin64 (Z * RR) := mul_fin fZ fR (by
    rw [vZ, vR]; exact zr.trans ((by norm_num : (257 : ℝ) / 256 ≤ 2 ^ (1 : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  have eP := rn_err (z * r)
  have vP : val (Z * RR) = _ := mul_val fP
  rw [vZ, vR] at vP
  have g1 : OnGrid (257 / 256) := by
    have := onGrid_of_int 257 (-8) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have g2 : OnGrid (255 / 256) := by
    have := onGrid_of_int 255 (-8) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have h1 : val (Z * RR) ≤ 257 / 256 := by
    have := Model.roundAt_mono fmt (show z * r ≤ 257 / 256 by linarith only [w2])
    rwa [roundAt_of_onGrid g1, ← vP] at this
  have h2 : 255 / 256 ≤ val (Z * RR) := by
    have := Model.roundAt_mono fmt (show 255 / 256 ≤ z * r by linarith only [w1])
    rwa [roundAt_of_onGrid g2, ← vP] at this
  rw [← vP] at eP
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  push_cast at v1
  have v1' : val (f64w wOne) = 1 := v1
  obtain ⟨fS, vS⟩ := sub_sterb fP f1 (by change val (Z * RR) ≤ 2 * val (f64w wOne); rw [v1']; linarith only [h1])
    (by change val (f64w wOne) ≤ _; rw [v1']; linarith only [h2]) (h1.trans (by norm_num))
  change val (Z * RR - f64w wOne) = val (Z * RR) - val (f64w wOne) at vS
  rw [v1'] at vS
  refine ⟨fS, ?_, ?_⟩ <;> rw [vS]
  · rw [abs_le]; constructor <;> linarith only [h1, h2]
  · rw [show val (Z * RR) - 1 - (z * r - 1) = val (Z * RR) - z * r by ring]
    refine eP.trans ?_
    linarith only [zr]

set_option maxRecDepth 4000 in
/-- **The kernel** within `2^-43` of `log2 X`. -/
theorem dLog_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {tl : Binary64 → Binary64 → Binary64} {A : ℝ}
    (hA : A ≤ 1 / 2 ^ 36) (htl : L2TailOK tl A) {X : Binary64} (fX : Fin64 X) (h1 : 1 / 2 ≤ val X)
    (h2 : val X ≤ 2 ^ 130) :
    Fin64 (dLog W tl X) ∧ |val (dLog W tl X) - Real.logb 2 (val X)| ≤ 1 / 2 ^ 43 := by
  obtain ⟨n1, n2, hv⟩ := word_of fX h1 h2
  obtain ⟨q, j, zw, hq1, hq2, hj, hz1, hz2, hk, hjj, hzw, hx⟩ :=
    l2_red_word _ (n2.trans (by norm_num))
  rw [hv] at hx
  obtain ⟨k, hkq⟩ : ∃ k : ℤ, k = (q : ℤ) - 1024 := ⟨_, rfl⟩
  rw [← hkq] at hx
  have hk1 : -2 ≤ k ∧ k ≤ 132 := by omega
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2Tab_spec htab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, -, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, -, -⟩ := l2Entry_spec hE
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l2Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l2Tab; rw [hTl, hjj]
  unfold dLog
  dsimp only
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  generalize (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) + wAdd) >>> 52 = kk at hk
  generalize (ExecFloat.Binary.ofNatBits (W.R.getD j 0).toNat : Binary64) = RR at *
  generalize (ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat : Binary64) = LH at *
  generalize (ExecFloat.Binary.ofNatBits (W.Ll.getD j 0).toNat : Binary64) = LL at *
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  have hzlo : (zLo j : ℝ) ≤ wordAbs zw := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : wordAbs zw ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  generalize (ExecFloat.Binary.ofNatBits zw : Binary64) = Z at *
  generalize wordAbs zw = z at *
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  -- `k`
  obtain ⟨fkd, vkd⟩ := cvt_small (a := kk) (by omega)
  have vkd' : val (cvt64F kk) = (k : ℝ) + 1024 := by
    rw [vkd, hk, hkq]; push_cast; ring
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at v1024
  have kR : |(k : ℝ)| ≤ 132 := by
    rw [abs_le]; constructor <;> exact_mod_cast (by omega)
  have kd : val (cvt64F kk) - val (f64w w1024) = k := by
    rw [vkd', show val (f64w w1024) = 1024 from v1024]; ring
  have hkf : Fin64 (cvt64F kk - f64w w1024) := (sub_ok fkd f1024 (by
    change |val (cvt64F kk) - val (f64w w1024)| ≤ _
    rw [kd]; exact kR.trans (by norm_num))).1
  have hkv : val (cvt64F kk - f64w w1024) = k := by
    rw [sub_exact hkf (by
      rw [kd]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))]
    exact kd
  obtain ⟨hs0f, hs0v⟩ := l2_s0 hkf hkv (K := 150) (G := 44) (kR.trans (by norm_num)) (by norm_num) fLh vLh hlh hnl
  have hw0 : |z * r - 1| ≤ 1 / 256 := hwb z hzlo hzhi
  obtain ⟨fw, hw256, ew⟩ := w_err fZ vZ fR vR hw0
  obtain ⟨ft, at', p, hP, et⟩ := htl _ _ fw hw256 fLl (by rw [vLl]; exact hll)
  have hs0a : |val (cvt64F kk - f64w w1024 + LH)| ≤ 151 := by
    rw [hs0v]; exact (abs_add_le _ _).trans (by linarith only [kR, hlh])
  obtain ⟨fy, ey, -⟩ := rn_add hs0f ft hs0a at' (by norm_num)
  refine ⟨fy, ?_⟩
  have hℓ := l2_decomp (by linarith only [hz7] : 0 < z) hr0 hx (w := z * r - 1) rfl
  have ww := abs_le.1 hw0
  have ww' := abs_le.1 hw256
  have hlip := logb_lip (a := 1 + val (Z * RR - f64w wOne)) (b := 1 + (z * r - 1)) (by linarith only [ww'.1])
    (by linarith only [ww.1])
  rw [show 1 + val (Z * RR - f64w wOne) - (1 + (z * r - 1)) = val (Z * RR - f64w wOne) - (z * r - 1) by ring] at hlip
  have hlog := Mathri.Real.abs_logb2_one_add_le hw256
  rw [vLl] at et
  rw [hs0v] at ey hs0a
  generalize val (Z * RR - f64w wOne) = w at *
  generalize val (tl (Z * RR - f64w wOne) LL) = t at *
  generalize val (cvt64F kk - f64w w1024 + LH + tl (Z * RR - f64w wOne) LL) = y at *
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  rw [u_eq] at et ey
  generalize η = E at *
  have hAw : A * |w| ≤ 1 / 2 ^ 36 * (1 / 256) := mul_le_mul hA hw256 (abs_nonneg _) (by positivity)
  have hy1 : |(k : ℝ) + lh + t| ≤ 152 := (abs_add_le _ _).trans (by linarith only [hs0a, at'])
  have hp1 : |p + (ll : ℝ)| ≤ 2 := by
    have a1 := abs_le.1 et
    have a2 := abs_le.1 at'
    have a3 := abs_add_le p (ll : ℝ)
    have a4 := abs_le_of_sub hP
    have a5 : |Real.logb 2 (1 + w)| ≤ 1 := hlog.trans (by linarith only [hw256])
    linarith only [a3, a4, a5, hAw, hη1, hll]
  rw [hℓ]
  have a1 := abs_le.1 ey
  have a2 := abs_le.1 et
  have a3 := abs_le.1 hP
  have a4 := abs_le.1 (hlip.trans (mul_le_mul_of_nonneg_left ew (by norm_num)))
  have a5 := abs_le.1 hlam
  rw [abs_le]
  constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, hAw, hy1, hp1, hη0, hη1]

end Mathri.Special.Zeta.F32
