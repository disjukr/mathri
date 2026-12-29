/-
`ellint_1f` is within one ulp (`ell1F_spec`): the core of `Mathri.Special.Ellint1.F32.Core` in the program of
`Mathri.Special.Ellint1.F32.Fn`; at `|k| = 1` the same below `π/2` and `±∞` beyond (`one1`).
-/
module

public import Mathri.Special.Ellint1.F32.Fn
public import Mathri.Special.Ellint1.Spec
import Mathri.Special.Real.EllRed
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Sin FloatLib.Floats

/-- `±∞` with the sign of `x`. -/
def sgInf (x : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32) ||| 0x7f800000#32).toNat)

/-- `|k| = 1`. -/
def one1 (b : Bool) : One := fun x s c m m1 => if ax x < 0x3fc90fdb#32 then shF (corF b) x s c m m1 else sgInf x

def core1 (b : Bool) : CorIR (corF b) := ⟨if b then "ellint_1f_core" else "ellint_1f_nofma_core", corBody b, fun pool c q s2 m m1 => corBody_eval pool b c q s2 m m1⟩

def one1IR (b : Bool) (nm : String) : OneIR (one1 b) where
  body := .ite (.ult (.and (.bits (v# 4)) (.word 0x7fffffff#32)) (.word 0x3fc90fdb#32))
    (shCall nm (core1 b) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))
    (.flag .divByZero (.f64 0) (.ofBits (.or (.and (.bits (v# 4)) (.word 0x80000000#32)) (.word 0x7f800000#32))))
  ok pool x s c m m1 := by
    simp only [Exp.evalP, Env.get, shCall_eval, decide_eq_true_eq]
    rfl

theorem cor1_ok (b : Bool) : CorOK incF (corF b) := fun m σ c q s2 mf m1 h s0 => by
  obtain ⟨F, a, l, u, f, e⟩ := corF_spec b h s0
  exact ⟨F, a, f, l, u, e⟩

theorem ampF {m : ℝ} (m0 : 0 ≤ m) (h : m < 1) : Amp (incF m) where
  shift := incF_shift h
  neg := incF_neg m
  mono r r0 r1 := incF_mono ⟨m0, h.le, by positivity, le_rfl, by rw [Real.sin_pi_div_two]; linarith only [h]⟩ r0 r1

/-- Near 0 `F(φ) = φ` within `2^-24`. -/
theorem incF_tiny {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) {x : ℝ} (hx : |x| < 1 / 2 ^ 12) : |x - incF m x| ≤ 1 / 2 ^ 24 * |incF m x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 ^ 12 → y ≤ incF m y ∧ incF m y ≤ y * (1 + 1 / 2 ^ 24) := fun y y0 y1 => by
    have p := Real.pi_gt_three
    have s1 : ∀ θ ∈ Set.Icc (0 : ℝ) y, m * Real.sin θ ^ 2 ≤ 1 / 2 ^ 24 := fun θ hθ => by
      have a := Real.sin_le hθ.1
      have b := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2, y1, p, show (1 : ℝ) / 2 ^ 12 ≤ 1 by norm_num])
      have c := pow_le_pow_left₀ b (a.trans (hθ.2.trans y1.le)) 2
      have d := mul_le_mul m1 c (sq_nonneg _) zero_le_one
      norm_num at d ⊢; linarith only [d]
    have ha : Ang m y := ⟨m0, m1, y0, by linarith only [y1, p, show (1 : ℝ) / 2 ^ 12 ≤ 1 by norm_num], by
      have := s1 y ⟨y0, le_rfl⟩; norm_num at this ⊢; linarith only [this]⟩
    refine ⟨le_incF ha, ?_⟩
    have := intervalIntegral.integral_mono_on (a := 0) (b := y) y0 (incF_integrable ha) (g := fun _ => (1 + 1 / 2 ^ 24 : ℝ)) (by simp) fun θ hθ => by
      have t := s1 θ hθ
      have t0 : 0 ≤ m * Real.sin θ ^ 2 := by positivity
      set u := m * Real.sin θ ^ 2
      have r : (1 + 1 / 2 ^ 24 : ℝ)⁻¹ ≤ √(1 - u) := by
        refine Real.le_sqrt_of_sq_le ?_
        norm_num at t ⊢; linarith only [t]
      exact (inv_anti₀ (by positivity) r).trans (inv_inv _).le
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    obtain ⟨a, b⟩ := key x h hx
    rw [abs_of_nonpos (by linarith only [a]), abs_of_nonneg (h.trans a)]
    linarith only [a, b]
  · rw [abs_of_nonpos h] at hx
    obtain ⟨a, b⟩ := key (-x) (by linarith only [h]) hx
    rw [incF_neg] at a b
    rw [abs_of_nonneg (by linarith only [a]), abs_of_nonpos (by linarith only [a, h])]
    linarith only [a, b]

private theorem and_sign (w : BitVec 32) : w &&& 0x80000000#32 = if 2 ^ 31 ≤ w.toNat then 0x80000000#32 else 0#32 := by
  have l := w.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  split
  · rw [show w.toNat / 2 ^ 31 % 2 = 1 by omega]; rfl
  · rw [show w.toNat / 2 ^ 31 % 2 = 0 by omega]; rfl

theorem sgInf_eq {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : sgInf x = Pow.infOf32 (F32.val x) := by
  obtain ⟨a, b, -, -⟩ := F32.val_word_sign x hx
  have hw := F32.bits32_lt x
  unfold sgInf Pow.infOf32
  congr 1
  have e : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32) ||| 0x7f800000#32) =
      if F32.val x < 0 then 0xff800000#32 else 0x7f800000#32 := by
    generalize hv : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = w
    have hw' : w.toNat = ExecFloat.Binary.toNatBits x := by rw [← hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    by_cases s : F32.val x < 0
    · have : 2 ^ 31 ≤ w.toNat := by rw [hw']; by_contra h; exact absurd (a (not_le.1 h)) (not_le.2 s)
      rw [ite_eq_left s, and_sign, ite_eq_left this]; rfl
    · have : w.toNat < 2 ^ 31 := by
        rw [hw']; by_contra h; exact h0 (le_antisymm (b (not_lt.1 h)) (not_lt.1 s))
      rw [ite_eq_right s, and_sign, ite_eq_right (not_le.2 this)]; rfl
  rw [e]; split <;> rfl

variable {sinD cosD : Binary64 → Binary64} {p q : ℤ}

/-- **`ellint_1f`** is within one ulp. -/
theorem ell1F_spec (b b' : Bool) (hs : SinSpec64 sinD p) (hc : Cos.CosSpec64 cosD q) (hp : p ≤ 9) (hq : q ≤ 9) :
    Spec32 (ellF b (corF b') (one1 b') sinD cosD) 0 := by
  have big : ∀ k x : Binary32, F32.Fin32 k → |F32.val k| = 1 → F32.Fin32 x → 1 / 2 ^ 12 ≤ |F32.val x| →
      (|F32.val x| < Real.pi / 2 → Pow.Close32 (ellF b (corF b') (one1 b') sinD cosD k x) (incF (F32.val k ^ 2) (F32.val x)) 0) ∧
      (Real.pi / 2 ≤ |F32.val x| → ellF b (corF b') (one1 b') sinD cosD k x = Pow.infOf32 (F32.val x)) := fun k x hk h1 hx hx1 => by
    obtain ⟨s, c, h, e⟩ := ellF_one (cor := corF b') (one := one1 b') hs hc hp hq b hk h1 hx hx1
    rw [e]
    obtain ⟨l1, l2⟩ := ax_pi hx
    constructor <;> intro hX
    · have w : ax x < 0x3fc90fdb#32 := by by_contra h; exact absurd (l2 h) hX.not_gt
      rw [one1, ite_eq_left w]
      exact shF_small (cor1_ok b') (incF_neg _) hx h (mm_of hk h1.le).1 w
    · have w : ¬ax x < 0x3fc90fdb#32 := fun h => by have := l1 h; norm_num at this; linarith only [this, hX]
      rw [one1, ite_eq_right w]
      exact sgInf_eq hx fun h0 => by rw [h0, abs_zero] at hx1; norm_num at hx1
  have sq1 : ∀ k : Binary32, |F32.val k| ≤ 1 → F32.val k ^ 2 ≤ 1 := fun k h => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  refine ⟨fun k x hk hx h => ?_, fun k x hk h1 hx hX => ?_, fun k x hk h1 hx => ?_, fun k x h => ellF_nan b h⟩
  · have h1 : |F32.val k| ≤ 1 := by rcases h with h | h; exacts [h.le, h.1.le]
    by_cases hx1 : |F32.val x| < 1 / 2 ^ 12
    · rw [ellF_id b hk h1 (.inl ⟨hx, hx1⟩)]
      exact close_id hx (incF_tiny (sq_nonneg _) (sq1 k h1) hx1)
    · rcases h with h | h
      · exact ellF_reg (G := incF) hs hc hp hq b (cor1_ok b') (fun m m0 m1 => ampF m0 m1) hk h hx (not_lt.1 hx1)
      · exact (big k x hk h.1 hx (not_lt.1 hx1)).1 h.2
  · exact (big k x hk h1 hx (by have := Real.pi_gt_three; norm_num; linarith only [this, hX])).2 hX
  · refine ellF_id b hk h1 ?_
    rcases hx with hx | hx | hx
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)
    · exact .inl ⟨hx.1, by rw [hx.2, abs_zero]; positivity⟩

end Mathri.Special.Ellint1.F32
