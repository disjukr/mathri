/-
`Mathri.Sinh.shaCR` in any rounding mode `m` returns NaN or `sinh x` rounded in `m`, on
`2^-26 ≤ |x| < 708` (`shaCR_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhCrFn
public import Mathri.Sinh.F64.AnyMode.CrEnd
public import Mathri.Sinh.F64.AnyMode.CrBig
import Mathri.Sinh.F64.AnyMode.CrSmall
import Mathri.Sinh.F64.AnyMode.SinhCrReal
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

private theorem sha_small (m : Mode) {x a : Binary64} (hx : Fin64 x) (ha : Fin64 a)
    (va : val a = |val x|) (h1 : 1 / 2 ^ 26 ≤ |val x|) (h2 : |val x| ≤ 1 / 8) :
    zwF m (shaCRSmall m x a).1 (shaCRSmall m x a).2.1 (shaCRSmall m x a).2.2 id = altNaN64 ∨
      IsRound m (Real.sinh (val x))
        (zwF m (shaCRSmall m x a).1 (shaCRSmall m x a).2.1 (shaCRSmall m x a).2.2 id) := by
  obtain ⟨f3, v3⟩ : Fin64 (d64 wK3) ∧ val (d64 wK3) = 6004799503160661 / 2 ^ 55 := by
    obtain ⟨f, v⟩ := of_decodes (w := wK3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨f5, v5⟩ : Fin64 (d64 wK5) ∧ val (d64 wK5) = 4803839602528529 / 2 ^ 59 := by
    obtain ⟨f, v⟩ := of_decodes (w := wK5) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨f7, v7⟩ : Fin64 (d64 wK7) ∧ val (d64 wK7) = 3660068268593165 / 2 ^ 64 := by
    obtain ⟨f, v⟩ := of_decodes (w := wK7) (q := 3660068268593165 / 2 ^ 64) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨f9, v9⟩ : Fin64 (d64 wK9) ∧ val (d64 wK9) = 1626697008263629 / 2 ^ 69 := by
    obtain ⟨f, v⟩ := of_decodes (w := wK9) (q := 1626697008263629 / 2 ^ 69) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨f11, v11⟩ : Fin64 (d64 wK11) ∧ val (d64 wK11) = 1892883791434041 / 2 ^ 76 := by
    obtain ⟨f, v⟩ := of_decodes (w := wK11) (q := 1892883791434041 / 2 ^ 76) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fS, vS⟩ : Fin64 (d64 wShS) ∧ val (d64 wShS) = 5 / 2 ^ 54 := by
    obtain ⟨f, v⟩ := of_decodes (w := wShS) (q := 5 / 2 ^ 54) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fF, vF⟩ : Fin64 (d64 wShF) ∧ val (d64 wShF) = 1 / 2 ^ 101 := by
    obtain ⟨f, v⟩ := of_decodes (w := wShF) (q := 1 / 2 ^ 101) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hx1 : |val x| ≤ 1 := h2.trans (by norm_num)
  have ba : |val a| ≤ 1 := by rw [va, abs_abs]; exact hx1
  obtain ⟨gs, es, bs⟩ := rm_mul m hx hx hx1 hx1 (by norm_num)
  have bs' := bs.trans (by norm_num : 2 * (1 * 1) + 1 ≤ (3 : ℝ))
  have b11 : |val (d64 wK11)| ≤ 1 := by rw [v11]; norm_num
  have b9 : |val (d64 wK9)| ≤ 1 := by rw [v9]; norm_num
  have b7 : |val (d64 wK7)| ≤ 1 := by rw [v7]; norm_num
  have b5 : |val (d64 wK5)| ≤ 1 := by rw [v5]; norm_num
  have b3 : |val (d64 wK3)| ≤ 1 := by rw [v3]; norm_num
  have bS : |val (d64 wShS)| ≤ 1 := by rw [vS]; norm_num
  have bF : |val (d64 wShF)| ≤ 1 := by rw [vF]; norm_num
  obtain ⟨g9, e9, c9⟩ := rm_fma m gs f11 f9 bs' b11 b9 (by norm_num)
  have c9' := c9.trans (by norm_num : 2 * (3 * 1 + 1) + 1 ≤ (9 : ℝ))
  obtain ⟨g7, e7, c7⟩ := rm_fma m gs g9 f7 bs' c9' b7 (by norm_num)
  have c7' := c7.trans (by norm_num : 2 * (3 * 9 + 1) + 1 ≤ (57 : ℝ))
  obtain ⟨g5, e5, c5⟩ := rm_fma m gs g7 f5 bs' c7' b5 (by norm_num)
  have c5' := c5.trans (by norm_num : 2 * (3 * 57 + 1) + 1 ≤ (345 : ℝ))
  obtain ⟨g3, e3, c3⟩ := rm_fma m gs g5 f3 bs' c5' b3 (by norm_num)
  have c3' := c3.trans (by norm_num : 2 * (3 * 345 + 1) + 1 ≤ (2073 : ℝ))
  obtain ⟨gp, ep, cp⟩ := rm_mul m gs g3 bs' c3' (by norm_num)
  have cp' := cp.trans (by norm_num : 2 * (3 * 2073) + 1 ≤ (12439 : ℝ))
  obtain ⟨gl, el, -⟩ := rm_mul m hx gp hx1 cp' (by norm_num)
  obtain ⟨gr, er, cr⟩ := rm_fma m gs fS fF bs' bS bF (by norm_num)
  have cr' := cr.trans (by norm_num : 2 * (3 * 1 + 1) + 1 ≤ (9 : ℝ))
  obtain ⟨gw, ew, -⟩ := rm_mul m ha gr ba cr' (by norm_num)
  have e3' := weakM e3
  have er' := weakM er
  have ew' := weakM ew
  rw [vS, vF] at er'
  rw [va] at ew'
  have h3 : |val (d64 wK3) - 1 / 6| ≤ 1 / 2 ^ 56 := by rw [v3]; norm_num
  have h5 : |val (d64 wK5) - 1 / 120| ≤ 1 / 2 ^ 60 := by rw [v5]; norm_num
  have h7 : |val (d64 wK7) - 1 / 5040| ≤ 1 / 2 ^ 65 := by rw [v7]; norm_num
  have h9 : |val (d64 wK9) - 1 / 362880| ≤ 1 / 2 ^ 70 := by rw [v9]; norm_num
  have h11 : |val (d64 wK11) - 1 / 39916800| ≤ 1 / 2 ^ 75 := by rw [v11]; norm_num
  obtain ⟨hV, hl, hw, hc⟩ := shaCR_small_real h1 h2 h3 h5 h7 h9 h11 (weakM es) (weakM e9)
    (weakM e7) (weakM e5) e3' (weakM ep) (weakM el) er' ew'
  refine small_end m hx gl gw hx1 hl hw hV hc ?_
  have h := Real.self_le_sinh_iff.2 (abs_nonneg (val x))
  rw [Real.abs_sinh]
  exact le_trans (le_trans (by norm_num) h1) h

/-! ## The programs -/

private theorem t22 : Fin64 (d64 wT22) ∧ val (d64 wT22) = 22 := t22_spec'

private theorem lt22 {a : Binary64} (ha : Fin64 a) : (d64 wT22 : Binary64) < a ↔ 22 < val a := by
  rw [lt_iff t22.1 ha, t22.2]

/-- `shaSign` with the sign bit of `x`: multiplication by the sign `σ` of `x`. -/
private theorem sign_spec {x a : Binary64} (hx : Fin64 x) (va : val a = |val x|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ val x = σ * val a ∧ ∀ y : Binary64, Fin64 y →
      Fin64 (shaSign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) y) ∧
      val (shaSign (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) y) =
        σ * val y := by
  have hs := val_word_sign x hx
  have hlt := toNatBits_lt64 x
  have hbit : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
    have h : ∀ w : BitVec 64, w &&& 0x8000000000000000#64 =
        if w.toNat < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
      intro w
      rw [show (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 by decide,
        BitVec.and_twoPow, show w.getLsbD 63 = w.msb from (BitVec.msb_eq_getLsbD_last w).symm,
        BitVec.msb_eq_decide]
      by_cases h : w.toNat < 2 ^ 63
      · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
      · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hbit]
  split
  · rename_i h
    refine ⟨1, Or.inl rfl, by rw [one_mul, va, abs_of_nonneg (hs.1 h)], fun y fy => ?_⟩
    have e : shaSign 0#64 y = y := by
      unfold shaSign
      rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y),
        ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e, one_mul]; exact ⟨fy, rfl⟩
  · rename_i h
    refine ⟨-1, Or.inr rfl,
      by rw [neg_one_mul, va, abs_of_nonpos (hs.2.1 (not_lt.1 h)), neg_neg], fun y fy => ?_⟩
    have e : shaSign 0x8000000000000000#64 y = -y := sp64_xor_neg y
    rw [e, neg_one_mul]
    exact ⟨neg_fin fy, val_neg fy⟩

/-- **`sinh` rounded, or NaN**, on `2^-26 ≤ |x| < 708`. -/
theorem shaCR_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 1 / 2 ^ 26 ≤ |val x|) (hxa : |val x| < 708) :
    shaCR E m x = altNaN64 ∨ IsRound m (Real.sinh (val x)) (shaCR E m x) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  unfold shaCR
  dsimp only
  simp only [wAbsMask] at *
  simp only [hw, haeq]
  generalize ExecFloat.Binary.abs x = a at *
  have hw8 : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
  have cmp := word_cmp hx (c := 0x3fc0000000000000) (by norm_num)
  by_cases h8 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT3.toNat
  · rw [ite_eq_left h8]
    have := cmp.1 h8
    rw [hw8] at this
    exact sha_small m hx fa va h0 this.le
  rw [ite_eq_right h8]
  have g8 := ge_of_word hx (c := 0x3fc0000000000000) (by norm_num) h8
  rw [hw8, ← va] at g8
  rw [← va] at hxa
  obtain ⟨σ, hσ, vx, sg⟩ := sign_spec hx va
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hsinh : Real.sinh (val x) = σ * Real.sinh (val a) := by
    rw [vx]
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.sinh_neg]
  rw [hsinh]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 = sb0 at *
  -- the test on `±(h, l)`
  have fin : ∀ {h l c two : Binary64} {C V : ℝ} {ie : ℤ}, Fin64 h → Fin64 l → Fin64 c →
      Fin64 two → val two = 2 ^ (ie - 1) → -2 ≤ ie → ie ≤ 1021 → 1 ≤ C → C ≤ 4 →
      |val c - C| ≤ C / 2 ^ 51 → |val h| ≤ 5 → |val l| ≤ 9 / 8 * C / 2 ^ 12 → |val l| ≤ 1 →
      |val h + val l - V| ≤ 5 / 4 * C / 2 ^ 61 → 1 / 16 ≤ |V| →
      V * 2 ^ (ie - 1) = Real.sinh (val a) →
      zwF m (shaSign sb0 h) (shaSign sb0 l) (ExecFloat.Binary.mul c (d64 wChW) m)
          (fun y => ExecFloat.Binary.mul y two m) = altNaN64 ∨
        IsRound m (σ * Real.sinh (val a)) (zwF m (shaSign sb0 h) (shaSign sb0 l)
          (ExecFloat.Binary.mul c (d64 wChW) m) (fun y => ExecFloat.Binary.mul y two m)) := by
    intro h l c two C V ie gh gl gc f2 v2 i1 i2 c1 c4 hc bh bl bl1 hV hV16 hv
    obtain ⟨g1, w1⟩ := sg h gh
    obtain ⟨g2, w2⟩ := sg l gl
    have ab : ∀ y : ℝ, |σ * y| = |y| := fun y => by rw [abs_mul, hσ1, one_mul]
    refine ker_end m g1 g2 gc f2 v2 i1 i2 c1 c4 hc (by rw [w1, ab]; exact bh)
      (by rw [w2, ab]; exact bl) (by rw [w2, ab]; exact bl1) (V := σ * V)
      (by rw [w1, w2, ← mul_add, ← mul_sub, ab]; exact hV) (by rw [ab]; exact hV16)
      (by rw [mul_assoc, hv])
  by_cases h22 : (d64 wT22 : Binary64) < a
  · rw [ite_eq_left h22]
    rw [lt22 fa] at h22
    obtain ⟨ie, A, B, hsc, i1, i2, fth, ffl, t1, t2, hfl, -, hp, V8, -, -, hV⟩ :=
      big_ker hI m fa h22 hxa rfl
    generalize acKer E m a = k at *
    obtain ⟨th, fl, sb⟩ := k
    dsimp only at *
    obtain ⟨f2, v2⟩ := chaTwo_spec hsc i1 i2
    unfold shaCREnd
    exact fin fth ffl fth f2 v2 i1 i2 t1 (by linarith only [t2])
      (by rw [sub_self, abs_zero]; exact div_nonneg (by linarith only [t1]) (by positivity))
      (by rw [abs_of_pos (by linarith only [t1])]; linarith only [t2])
      (hfl.trans (by linarith only [t1])) (hfl.trans (by linarith only [t2])) hp
      (le_trans (by norm_num) (le_trans V8 (le_abs_self _))) hV
  rw [ite_eq_right h22]
  have h22' : val a ≤ 22 := not_lt.1 fun h => h22 ((lt22 fa).2 h)
  have h11' : 1 / 2 ^ 11 ≤ val a := le_trans (by norm_num) g8
  obtain ⟨ie, A, B, hsc, i1, i2, fth, ffl, ffl2, t1, t2, u1, u2, hfl, hfl2, hA, hB, fD, hD0, hD2,
    Ar1, -, B0, -, fN, vN, hN, hVc, hV⟩ := two_ker hI m fa h11' h22' rfl rfl
  generalize acKer E m a = k at *
  generalize acKer E m (-a) = k2 at *
  obtain ⟨th, fl, sb⟩ := k
  obtain ⟨th2, fl2, sb2⟩ := k2
  dsimp only at *
  unfold shaCREnd shaMidHL
  dsimp only
  set D := chaD sb sb2
  set N := ExecFloat.Binary.mul th2 D m with hNd
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := by rw [vN]; exact hN
  have bth : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [t1])]; exact t2
  have bN : |val N| ≤ 2 := by rw [abs_of_nonneg hN0]; linarith only [hNle, t2]
  have s4 : |val th + val N| ≤ 4 := (abs_add_le _ _).trans (by linarith only [bth, bN])
  have s2 : |val th - val N| ≤ 4 := (abs_sub _ _).trans (by linarith only [bth, bN])
  obtain ⟨gc, ec, -⟩ := rm_add m fth fN bth bN (by norm_num)
  obtain ⟨gh, eh⟩ := subM_err m fth fN (s2.trans (by norm_num))
  obtain ⟨-, vh⟩ := subM_spec m fth fN (s2.trans (by norm_num))
  set h := ExecFloat.Binary.sub th N m
  set c := val th + val th2 * val D with hcd
  have hcN : c = val th + val N := by rw [hcd, vN]
  have c1 : 1 ≤ c := by linarith only [hcN, t1, hN0]
  have c4 : c ≤ 4 := by linarith only [hcN, hNle, t2]
  have eneg : val (-N) = -1 * val N := by rw [neg_one_mul]; exact val_neg fN
  have esub : val th - val N = val th + val (-N) := by rw [eneg]; ring
  have eh' := weakM eh
  rw [esub] at eh' vh
  obtain ⟨gl, r1, r2, r3, r4⟩ := mid_fl m (σ := -1) (Or.inr rfl) fth ffl ffl2 fD fN t1 t2 u1 u2
    hfl hfl2 hA hB hD0 hD2 vN hN hcd (Nσ := -N) (fl2σ := -fl2) (h := h) (neg_fin fN) eneg
    (adde := fun d => ExecFloat.Binary.sub d N m)
    (neg_fin ffl2) (by rw [neg_one_mul]; exact val_neg ffl2) gh eh' vh
    (fun d fd bd => by
      have s5 : |val d - val N| ≤ 2 ^ 64 :=
        (abs_sub _ _).trans ((add_le_add bd bN).trans (by norm_num))
      obtain ⟨g, e⟩ := subM_err m fd fN (s5.trans (by norm_num))
      rw [show val d + val (-N) = val d - val N by rw [eneg]; ring]
      exact ⟨g, weakM e⟩) rfl rfl
  rw [neg_one_mul] at r1
  have hhc : |val (ExecFloat.Binary.add th N m) - c| ≤ c / 2 ^ 51 := by
    rw [hcN]
    have e := weakM ec
    rw [abs_of_nonneg (show 0 ≤ val th + val N by linarith only [t1, hN0])] at e
    linarith only [e, t1, hN0]
  obtain ⟨f2, v2⟩ := chaTwo_spec hsc i1 (by omega)
  -- `A - B·D = A·(1 - e^(-2a))`
  have hV16 : 1 / 16 ≤ |A + B * -val D| := by
    refine le_trans ?_ (le_abs_self _)
    have hcs : Real.sinh (val a) * 9 ≥ Real.cosh (val a) := by
      have e1 : 5 / 4 ≤ Real.exp (2 * val a) := by
        have := Real.add_one_le_exp (2 * val a)
        linarith only [this, g8]
      have e2 : Real.exp (val a) = Real.exp (-val a) * Real.exp (2 * val a) := by
        rw [← Real.exp_add]; ring_nf
      have := mul_le_mul_of_nonneg_left e1 (Real.exp_pos (-val a)).le
      rw [← e2] at this
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith only [this, Real.exp_pos (-val a)]
    have hp : (0 : ℝ) < 2 ^ (ie - 1) := by positivity
    rw [← hVc, ← hV] at hcs
    have : A + B * val D ≤ (A + B * -val D) * 9 := by
      refine le_of_mul_le_mul_right ?_ hp
      linarith only [hcs]
    have h0' : 0 ≤ B * val D := mul_nonneg B0 hD0.le
    have A34 : 3 / 4 ≤ A := by
      have a := (abs_le.1 hA).2
      have b := (abs_le.1 hfl).1
      linarith only [a, b, t1, t2]
    linarith only [this, A34, h0']
  exact fin gh gl gc f2 v2 i1 (by omega) c1 c4 hhc r3 r2 r4 r1 hV16 hV

end Mathri.Sinh
