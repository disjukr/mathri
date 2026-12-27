/-
`mathri_comp_ellint_1_p5` outside round-to-nearest (`Mathri.AltMode64`): its own program
(`Mathri.Special.CompEllint1.kFnIR`), in the caller's mode, on every finite input, within `32` ulp,
without FMA and without an axiom. The errors: the complementary modulus `5`, the seven steps and the
mean `24`, `π/2` `1` and the quotient `2` units of `2^-53`.
-/
module

public import Mathri.Special.CompEllint1.F64.P5.Gen
public import Mathri.Special.CompEllint1.Spec
public import Mathri.Special.CompEllint1.Promise
public import Mathri.Special.Agm.Mode
public import Mathri.Promise.Alt64
import Mathri.Special.CompEllint1.F64.Spec
import Mathri.Special.Asech.F64.Spec
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.Class
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.CompEllint1.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Agm Mathri.Special.CompEllint1 Mathri.Real FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The complementary modulus in the mode. -/
noncomputable def compM (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (mul64M m (sub64M m (d64 0x3ff0000000000000) x)
    (add64M m (d64 0x3ff0000000000000) x)) m

/-- `K(x)` for `|x| < 1` in the mode. -/
noncomputable def kM (m : Mode) (x : Binary64) : Binary64 :=
  div64M m (d64 0x3ff921fb54442d18) (itM m 7 (d64 0x3ff0000000000000) (compM m x))

theorem kIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    kIR.evalM m pool (.cons x ρ) = kM m x := by
  unfold kIR kM compIR compM
  simp only [Exp.evalM, Env.get, itIR_evalM]

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem m900 {v : ℝ} (h : 1 / 2 ^ 60 ≤ v) : (2 : ℝ) ^ (-900 : ℤ) ≤ |v| := by
  refine (le_trans ?_ h).trans (le_abs_self v)
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The complementary modulus. -/
theorem comp_near (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (compM m x) ∧ NearU (5 + 1 / 2 ^ 9) (val (compM m x)) (√(1 - val x ^ 2)) ∧
      1 / 2 ^ 27 ≤ √(1 - val x ^ 2) ∧ √(1 - val x ^ 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have l1 := Mathri.Special.Asech.lt_one_le (onGrid_val hx) h2
  have l2 : -val x ≤ 1 - 1 / 2 ^ 53 := by
    have := Mathri.Special.Asech.lt_one_le (onGrid_val (neg_fin hx)) (by rw [val_neg hx]; linarith only [h1])
    rwa [val_neg hx] at this
  have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big
  have s1 := subM_spec m w1.1 hx (by
    rw [w1.2, abs_of_pos (by linarith only [h2])]; linarith only [h1, two])
  have s2 := addM_spec m w1.1 hx (by
    rw [w1.2, abs_of_pos (by linarith only [h1])]; linarith only [h2, two])
  rw [w1.2] at s1 s2
  have e60 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53 := by norm_num
  have n1 := near_rm m (z := 1 - val x) (m900 (by linarith only [l1, e60]))
  have n2 := near_rm m (z := 1 + val x) (m900 (by linarith only [l2, e60]))
  rw [← s1.2] at n1
  rw [← s2.2] at n2
  have n3 := n1.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2
  have ht : 1 / 2 ^ 53 ≤ (1 - val x) * (1 + val x) := by
    rcases le_total 0 (val x) with h0 | h0
    · have := mul_le_mul (show 1 / 2 ^ 53 ≤ 1 - val x by linarith only [l1])
        (show 1 ≤ 1 + val x by linarith only [h0]) (by norm_num) (by linarith only [h2])
      rwa [mul_one] at this
    · have := mul_le_mul (show 1 ≤ 1 - val x by linarith only [h0])
        (show 1 / 2 ^ 53 ≤ 1 + val x by linarith only [l2]) (by positivity) (by linarith only [h2])
      rwa [one_mul] at this
  have ht1 : (1 - val x) * (1 + val x) ≤ 1 := by
    have := sq_nonneg (val x); linarith only [this]
  have hp : 0 < (1 - val x) * (1 + val x) := lt_of_lt_of_le (by positivity) ht
  set a := sub64M m (d64 0x3ff0000000000000) x with ha
  set b := add64M m (d64 0x3ff0000000000000) x with hb
  set p := val a * val b with hpd
  have b3 : (1 - val x) * (1 + val x) / 2 ≤ p ∧ p ≤ 2 := by
    have n3' : |p - (1 - val x) * (1 + val x)| ≤ (2 + 2 + 1 / 2 ^ 40) / 2 ^ 53 * ((1 - val x) * (1 + val x)) := by
      have := n3; unfold NearU at this; rwa [abs_of_pos hp] at this
    have k := mul_le_mul_of_nonneg_right (show (2 + 2 + 1 / 2 ^ 40) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) hp.le
    obtain ⟨a1, a2⟩ := abs_le.1 n3'
    constructor <;> linarith only [a1, a2, k, hp, ht1]
  have e54 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53 / 2 := by norm_num
  have hp0 : 1 / 2 ^ 60 ≤ p := by linarith only [b3.1, ht, e54]
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp0
  have s3 := mulM_spec m s1.1 s2.1 (show |val a * val b| ≤ 2 ^ (1023 : ℤ) by
    rw [← hpd, abs_of_pos pp]; exact b3.2.trans two)
  have n4 := near_rm m (z := p) (m900 hp0)
  rw [show Model.roundAt fmt p m = val (mul64M m a b) from s3.2.symm] at n4
  have n5 := n3.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4
  have q0 : 1 / 2 ^ 60 ≤ val (mul64M m a b) := by
    have n4' : |val (mul64M m a b) - p| ≤ 2 / 2 ^ 53 * p := by
      have := n4; unfold NearU at this; rwa [abs_of_pos pp] at this
    have k := mul_le_mul_of_nonneg_right (show (2 : ℝ) / 2 ^ 53 ≤ 1 / 2 by norm_num) pp.le
    have a1 := (abs_le.1 n4').1
    have e : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53 / 4 := by norm_num
    linarith only [a1, k, pp, b3.1, ht, e]
  have q0' : 0 ≤ val (mul64M m a b) := le_trans (by positivity) q0
  have n6 := near_sqrt_half (by norm_num) (by norm_num) hp.le n5
  have s4 := sqrtM_spec m (a := mul64M m a b) s3.1 q0'
  have n7 := near_rm m (z := √(val (mul64M m a b))) (m900 (by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ q0); norm_num))
  rw [← s4.2] at n7
  rw [show 1 - val x ^ 2 = (1 - val x) * (1 + val x) by ring]
  refine ⟨s4.1, (n6.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7).mono
    (by norm_num), ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) ht)
  · exact Real.sqrt_le_one.2 ht1

/-- The iteration from `1` and a complementary modulus. -/
private theorem itK_ok (m : Mode) {b : Binary64} {c : ℝ} (fb : Fin64 b)
    (n : NearU (5 + 1 / 2 ^ 9) (val b) c) (c0 : 1 / 2 ^ 27 ≤ c) (c1 : c ≤ 1) :
    Fin64 (itM m 7 (d64 0x3ff0000000000000) b) ∧
      |val (itM m 7 (d64 0x3ff0000000000000) b) - agmR 1 c| ≤ (28 + 1 / 2 ^ 4) / 2 ^ 53 * agmR 1 c := by
  have pc : 0 < c := lt_of_lt_of_le (by positivity) c0
  unfold NearU at n
  rw [abs_of_pos pc] at n
  have k := mul_le_mul_of_nonneg_right (show (5 + 1 / 2 ^ 9) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) pc.le
  obtain ⟨a1, a2⟩ := abs_le.1 n
  have b0 : 1 / 2 ^ 28 ≤ val b := by linarith only [a1, k, c0]
  have b1 : val b ≤ 2 := by linarith only [a2, k, c1]
  have e1 : (2 : ℝ) ^ (-(28 : ℤ)) = 1 / 2 ^ 28 := by norm_num
  have hv := w1.2
  obtain ⟨f, h⟩ := it_okM (m := m) (τ := 1 / 2 ^ 60) (by positivity) (by norm_num) chK (2 ^ 28)
    28 1 (d64 0x3ff0000000000000) b (by simp [chK]) chK_ok (by simp [chK, Lim]) (by norm_num)
    (by norm_num) ⟨w1.1, by rw [hv, e1]; norm_num, by rw [hv]; norm_num⟩
    ⟨fb, by rw [e1]; exact b0, b1.trans (by norm_num)⟩
    (by rw [hv]; linarith only [b0]) (by rw [hv]; linarith only [b1])
  rw [show chK.length = 7 from rfl, hv] at h
  rw [show chK.length = 7 from rfl] at f
  refine ⟨f, ?_⟩
  have p := agmR_perturb (x := 1) (x' := 1) (δ := (5 + 1 / 2 ^ 9) / 2 ^ 53) (by positivity)
    (by norm_num) (by norm_num) n
  have hF : 0 ≤ agmR 1 c := NNReal.coe_nonneg _
  simp only [stepM] at h
  push_cast at h
  have p2 := (abs_le.1 p).2
  have hG : agmR 1 (val b) ≤ (1 + 1 / 2 ^ 40) * agmR 1 c := by
    have := mul_le_mul_of_nonneg_right (show (5 + 1 / 2 ^ 9) / 2 ^ 53 ≤ (1 / 2 ^ 40 : ℝ) by norm_num) hF
    linarith only [p2, this]
  have h' := h.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  have h1 := abs_sub_le (val (itM m 7 (d64 0x3ff0000000000000) b)) (agmR 1 (val b)) (agmR 1 c)
  linarith only [h', p, h1, hF]

/-- A quotient of nearby reals. -/
private theorem quot {C P m F : ℝ} (hP : 0 < P) (hF : 0 < F) (hC : |C - P| ≤ 1 / 2 ^ 53 * P)
    (hm : |m - F| ≤ (28 + 1 / 2 ^ 4) / 2 ^ 53 * F) :
    |C / m - P / F| ≤ (29 + 1 / 2 ^ 3) / 2 ^ 53 * (P / F) := by
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have pm : 0 < m := by linarith only [m1, hF]
  have hK : 0 < P / F := div_pos hP hF
  rw [show C / m - P / F = ((C - P) - P / F * (m - F)) / m by field_simp; ring, abs_div, abs_of_pos pm,
    div_le_iff₀ pm]
  have h1 := abs_sub (C - P) (P / F * (m - F))
  rw [abs_mul, abs_of_pos hK] at h1
  have h2 := mul_le_mul_of_nonneg_left hm hK.le
  have e : P / F * F = P := div_mul_cancel₀ _ hF.ne'
  have h3 := mul_le_mul_of_nonneg_left (show (1 - (28 + 1 / 2 ^ 4) / 2 ^ 53) * F ≤ m by
    linarith only [m1]) (show 0 ≤ (29 + 1 / 2 ^ 3) / 2 ^ 53 * (P / F) by positivity)
  have e2 : P / F * ((28 + 1 / 2 ^ 4) / 2 ^ 53 * F) = (28 + 1 / 2 ^ 4) / 2 ^ 53 * P := by
    rw [show P / F * ((28 + 1 / 2 ^ 4) / 2 ^ 53 * F) = (28 + 1 / 2 ^ 4) / 2 ^ 53 * (P / F * F) by ring, e]
  have e3 : (29 + 1 / 2 ^ 3) / 2 ^ 53 * (P / F) * ((1 - (28 + 1 / 2 ^ 4) / 2 ^ 53) * F) =
      (29 + 1 / 2 ^ 3) / 2 ^ 53 * (1 - (28 + 1 / 2 ^ 4) / 2 ^ 53) * P := by
    rw [show (29 + 1 / 2 ^ 3) / 2 ^ 53 * (P / F) * ((1 - (28 + 1 / 2 ^ 4) / 2 ^ 53) * F) =
      (29 + 1 / 2 ^ 3) / 2 ^ 53 * (1 - (28 + 1 / 2 ^ 4) / 2 ^ 53) * (P / F * F) by ring, e]
  rw [e2] at h2
  rw [e3] at h3
  linarith only [h1, h2, h3, hC, hP]

/-- **The kernel in any mode**, relative. -/
theorem kM_rel (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (kM m x) ∧ |val (kM m x) - ellK (val x)| ≤ 32 / 2 ^ 53 * ellK (val x) ∧
      1 ≤ ellK (val x) := by
  obtain ⟨fb, n, c0, c1⟩ := comp_near m hx h
  obtain ⟨fm, hm⟩ := itK_ok m fb n c0 c1
  obtain ⟨fC, hC⟩ := half_pi
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have pc : 0 < √(1 - val x ^ 2) := lt_of_lt_of_le (by positivity) c0
  have F1 : agmR 1 (√(1 - val x ^ 2)) ≤ 1 := by
    have := agmR_le_max zero_le_one pc.le; rwa [max_eq_left c1] at this
  have F0 : 1 / 2 ^ 27 ≤ agmR 1 (√(1 - val x ^ 2)) := by
    have := min_le_agmR zero_le_one pc.le; rw [min_eq_right c1] at this; exact c0.trans this
  rw [ellK_eq h, show Real.pi / (2 * agmR 1 (√(1 - val x ^ 2))) =
    Real.pi / 2 / agmR 1 (√(1 - val x ^ 2)) by rw [div_div]]
  unfold kM
  generalize agmR 1 (√(1 - val x ^ 2)) = F at hm F0 F1 ⊢
  generalize itM m 7 (d64 0x3ff0000000000000) (compM m x) = w at fm hm ⊢
  have hF : 0 < F := lt_of_lt_of_le (by positivity) F0
  have hP : 0 < Real.pi / 2 := by linarith only [pi3]
  have q := quot hP hF hC hm
  have K1 : 1 ≤ Real.pi / 2 / F := by rw [le_div_iff₀ hF]; linarith only [F1, pi3]
  have K2 : Real.pi / 2 / F ≤ 2 ^ 28 := by rw [div_le_iff₀ hF]; linarith only [F0, pi4]
  have pm : 0 < val w := by
    have a1 := (abs_le.1 hm).1
    have := mul_le_mul_of_nonneg_right
      (show (28 + 1 / 2 ^ 4) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) hF.le
    linarith only [a1, this, hF]
  generalize Real.pi / 2 / F = K at q K1 K2 ⊢
  obtain ⟨q1, q2⟩ := abs_le.1 q
  have k30 := mul_le_mul_of_nonneg_right
    (show (29 + 1 / 2 ^ 3) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) (le_trans zero_le_one K1)
  have z0 : 1 / 2 ≤ val (d64 0x3ff921fb54442d18) / val w := by linarith only [q1, K1, k30]
  have zu : val (d64 0x3ff921fb54442d18) / val w ≤ 2 ^ 29 := by
    have : (2 : ℝ) ^ 28 + 2 ^ 28 ≤ 2 ^ 29 := by norm_num
    linarith only [q2, K2, k30, K1, this]
  have zp : 0 < val (d64 0x3ff921fb54442d18) / val w := lt_of_lt_of_le (by norm_num) z0
  have d := divM_spec m fC fm pm.ne' (by
    rw [abs_of_pos zp]
    exact zu.trans (le_trans (by norm_num) big))
  refine ⟨d.1, ?_, K1⟩
  have r := near_rm m (z := val (d64 0x3ff921fb54442d18) / val w) (m900 (by
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
    linarith only [z0, this]))
  rw [← d.2] at r
  unfold NearU at r
  rw [abs_of_pos zp] at r
  have t := abs_sub_le (val (div64M m (d64 0x3ff921fb54442d18) w))
    (val (d64 0x3ff921fb54442d18) / val w) K
  have k1 : |val (div64M m (d64 0x3ff921fb54442d18) w) - K| ≤ 32 / 2 ^ 53 * K := by
    have r2 := r.trans (mul_le_mul_of_nonneg_left
      (show val (d64 0x3ff921fb54442d18) / val w ≤ (1 + (29 + 1 / 2 ^ 3) / 2 ^ 53) * K by
        linarith only [q2]) (by positivity))
    have r3 : 2 / 2 ^ 53 * ((1 + (29 + 1 / 2 ^ 3) / 2 ^ 53) * K) ≤ (2 + 1 / 2 ^ 8) / 2 ^ 53 * K := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one K1)
    linarith only [t, r2, r3, q, K1]
  exact k1

/-- **The kernel in any mode**, within `32` ulp. -/
theorem kM_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (kM m x) ∧ |val (kM m x) - ellK (val x)| ≤ 2 ^ (5 : ℤ) * ulp (ellK (val x)) := by
  obtain ⟨f, k, k1⟩ := kM_rel m hx h
  refine ⟨f, k.trans ?_⟩
  have u := ulp_ge (ellK (val x))
  rw [abs_of_pos (by linarith only [k1]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
  linarith only [u, k1]

/-- The program in the mode: the kernel below `1`, else what it returns in round-to-nearest. -/
private theorem run_evalM (m : Mode) (name : String) (x : Binary64) :
    (⟨name, kFnIR⟩ : Fn1D).runM m x =
      if d64 (absW x).toNat < d64 0x3ff0000000000000 then kM m x else kF x := by
  unfold Fn1D.runM kFnIR abs64 kF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, kIR_evalM, nan64]
  split_ifs <;> rfl

/-- The word of `+∞`: the alternative runs on every finite `x`. -/
def wFin : BitVec 64 := 0x7ff0000000000000#64

private theorem fin_cond {x : Binary64} : alt64Cond wFin x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wFin.toNat = 2047 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  exact ⟨fun h => (fin_iff_word64 x).2 (by omega), fun h => by have := (fin_iff_word64 x).1 h; omega⟩

/-- The program of `mathri_comp_ellint_1_p5` outside round-to-nearest. -/
def anyFn : Fn1D := ⟨"mathri_comp_ellint_1_p5_any", kFnIR⟩

/-- The entry for `Mathri.Registry.altModes64`. -/
def p5 : AltMode64 where
  F := CompEllint1.k
  onRun g := fun | .cr => False | .p n => CompEllint1.KSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := CompEllint1.ofK CompEllint1.F64.P5.Gen.certified
  alt := anyFn
  bound := wFin
  anyMode m hm := by
    have hf := CompEllint1.F64.P5.Gen.certified.sound
    have e : CompEllint1.F64.P5.Gen.certified.fn.run = kF := funext (kFn_run _)
    have key : ∀ x : Binary64, Fin64 x → ∀ g : Fn1D, g.run = kF →
        (|val x| < 1 → Fin64 (g.runAlt64 anyFn wFin m x) ∧
          |val (g.runAlt64 anyFn wFin m x) - ellK (val x)| ≤ 2 ^ (5 : ℤ) * ulp (ellK (val x))) ∧
        (¬ |val x| < 1 → g.runAlt64 anyFn wFin m x = kF x) := by
      intro x hx g hg
      unfold Fn1D.runAlt64
      split_ifs with h
      · unfold anyFn
        rw [run_evalM]
        obtain ⟨fa, va⟩ := absW_fin hx
        have c : d64 (absW x).toNat < d64 0x3ff0000000000000 ↔ |val x| < 1 := by
          rw [lt_iff fa w1.1, w1.2, va]
        exact ⟨fun hl => by rw [ite_eq_left (c.2 hl)]; exact kM_spec m hx hl,
          fun hl => ite_eq_right (mt c.1 hl)⟩
      · have hn : m = .nearest := Classical.byContradiction fun c => h ⟨c, fin_cond.2 hx⟩
        rw [hg]
        rw [e] at hf
        exact ⟨fun hl => hf.1 x hx hl, fun _ => rfl⟩
    rw [e] at hf
    refine ⟨fun x hx h => (key x hx _ e).1 h, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_⟩
    · show Fn1D.runAlt64 CompEllint1.F64.P5.Gen.certified.fn anyFn wFin m x = _
      rw [(key x hx _ e).2 (by rw [h]; exact lt_irrefl _)]
      exact hf.2.1 x hx h
    · show ExecFloat.Binary.isNaN (Fn1D.runAlt64 CompEllint1.F64.P5.Gen.certified.fn anyFn wFin m x) = true
      rw [(key x hx _ e).2 (not_lt.2 h.le)]
      exact hf.2.2.1 x hx h
    · show ExecFloat.Binary.isNaN (Fn1D.runAlt64 CompEllint1.F64.P5.Gen.certified.fn anyFn wFin m x) = true
      unfold Fn1D.runAlt64
      rw [ite_eq_right (fun h => hx (fin_cond.1 h.2)), e]
      exact hf.2.2.2 x hx
  theorem_ := "Mathri.Special.CompEllint1.F64.AnyMode.p5"

end Mathri.Special.CompEllint1.F64.AnyMode
