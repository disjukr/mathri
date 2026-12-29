/-
The accurate path of the binary64 `logaddexp`, as a model on naturals: `S = e^x + e^y - 1` where that is small
against `a = -max(x, y)`, `0 < a ≤ 3/4`.

With `a = A·2^(e - 1139)`, `2^52 ≤ A < 2^53`, and `-min(x, y) = I/2^54`:

    e^min = N·2^(ie - 2304)          N = 2^256 + `paExp`, by the exponential of `pow`'s accurate path, on
                                     Toff = 2048·2^256 - ⌊I·C/2^86⌋, C ≈ 2^288/log 2
    1 - e^-a = a·Q/2^256             Q = `laQ`
    V = ⌊N·2^s/2^64⌋ - ⌊A·Q/2^64⌋    s = ie - e - 909, so that S ≈ V·2^(e - 1331)

and `|V| ≈ w·2^k`, `w < 2^64` its leading bits. `acc_real` bounds the error of `S` by `2^-62·|S| + 2^-190·a`.
-/
module

public import Mathri.Special.Logaddexp.F64.AccSeries
public import Mathri.Pow.F64.CR.AccSpec
import Mathri.Real.Log2
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.Pow

set_option exponentiation.threshold 2500
set_option maxRecDepth 100000

/-- `Toff`. -/
def laOff (C I : ℕ) : ℕ := 2048 * 2 ^ 256 - I * C / 2 ^ 86

/-- `N`. -/
def laN (D : PAccData) (I : ℕ) : ℕ := 2 ^ 256 + paExp D (laOff (D.C.getD 0 0) I)

/-- `s`. -/
def laS (D : PAccData) (I e : ℕ) : ℕ := laOff (D.C.getD 0 0) I / 2 ^ 256 - (e + 909)

/-- `⌊a·2^256⌋`. -/
def laFix (A e : ℕ) : ℕ := A * 2 ^ (e - 800) / 2 ^ 83

/-- `V`. -/
def laV (D : PAccData) (I A e : ℕ) : ℤ :=
  ((laN D I * 2 ^ laS D I e / 2 ^ 64 : ℕ) : ℤ) - ((A * laQ (laFix A e) / 2 ^ 64 : ℕ) : ℤ)

/-- `k`. -/
def laK (V : ℕ) : ℕ := Nat.log2 V - 63

/-- `S` from the three words. -/
noncomputable def laR (V : ℤ) (e : ℕ) : ℝ :=
  (if V < 0 then -1 else 1) * ((V.natAbs / 2 ^ laK V.natAbs : ℕ) : ℝ) * 2 ^ ((laK V.natAbs : ℤ) + e - 1331)

private theorem fl {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℕ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ hb']
  exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb

/-- `Toff` against `2048 - m/log 2`. -/
private theorem off_err {D : PAccData} (hD : PAccOK D) {I : ℕ} (hI : I < 2 ^ 64) :
    I * D.C.getD 0 0 / 2 ^ 86 ≤ 2048 * 2 ^ 256 ∧
      |(laOff (D.C.getD 0 0) I : ℝ) - (2048 + -(I / 2 ^ 54) / Real.log 2) * 2 ^ 256| ≤ 3 := by
  have hc := (paCoefOK_spec hD.coef).2.1 0 (by norm_num)
  simp only [zero_add, Nat.cast_one, one_mul] at hc
  have l0 := Mathri.Real.log2_pos
  have l1 := Real.log_two_gt_d9
  set L := Real.log 2
  set C := D.C.getD 0 0
  obtain ⟨f1, f2⟩ := fl (a := I * C) (b := 2 ^ 86) (by positivity)
  have hIr : (I : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hI.le
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have k1 := mul_le_mul_of_nonneg_left c1 hI0
  have k2 := mul_le_mul_of_nonneg_left c2 hI0
  have hq : (I : ℝ) * (2 ^ 288 / L) = I / 2 ^ 54 / L * 2 ^ 256 * 2 ^ 86 := by
    rw [show (2 : ℝ) ^ 288 = 2 ^ 256 * 2 ^ 86 / 2 ^ 54 by norm_num]; ring
  rw [show ((2 ^ 86 : ℕ) : ℝ) = 2 ^ 86 by norm_cast, Nat.cast_mul] at f1 f2
  set X := (I : ℝ) / 2 ^ 54 / L * 2 ^ 256 with hX
  have hdiv : (I : ℝ) * C / 2 ^ 86 ≤ X + 1 ∧ X - 1 ≤ I * C / 2 ^ 86 := by
    constructor
    · rw [div_le_iff₀ (by positivity)]
      rw [mul_sub, hq] at k2; linarith only [k2, hIr]
    · rw [le_div_iff₀ (by positivity)]
      rw [mul_sub, hq] at k1; linarith only [k1, hIr]
  have hXle : X + 1 ≤ 2048 * 2 ^ 256 := by
    have h1 : (I : ℝ) / 2 ^ 54 / L ≤ 1500 := by
      rw [div_le_iff₀ l0, div_le_iff₀ (by positivity)]; linarith only [hIr, l1]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    linarith only [this, hX, show (1 : ℝ) ≤ 2 ^ 256 by norm_num]
  have hT : I * C / 2 ^ 86 ≤ 2048 * 2 ^ 256 := by
    have := f1.trans (hdiv.1.trans hXle)
    rw [show (2048 : ℝ) * 2 ^ 256 = ((2048 * 2 ^ 256 : ℕ) : ℝ) by rw [Nat.cast_mul, Nat.cast_pow]; norm_cast] at this
    exact Nat.cast_le.1 this
  refine ⟨hT, ?_⟩
  unfold laOff
  rw [Nat.cast_sub hT, neg_div, show (2048 + -((I : ℝ) / 2 ^ 54 / L)) * 2 ^ 256 = 2048 * 2 ^ 256 - X by rw [hX]; ring]
  rw [show ((2048 * 2 ^ 256 : ℕ) : ℝ) = 2048 * 2 ^ 256 by rw [Nat.cast_mul, Nat.cast_pow]; norm_cast]
  rw [abs_le]; constructor <;> linarith only [f1, f2, hdiv.1, hdiv.2]

private theorem z_pos (n : ℤ) : (0 : ℝ) < 2 ^ n := by positivity

private theorem fix_ok {A e : ℕ} (hA : A < 2 ^ 53) :
    (laFix A e : ℝ) ≤ A * 2 ^ ((e : ℤ) - 1139) * 2 ^ 256 ∧
      A * 2 ^ ((e : ℤ) - 1139) * 2 ^ 256 < (laFix A e : ℝ) + 1 := by
  have h : (A : ℝ) * 2 ^ ((e : ℤ) - 1139) * 2 ^ 256 = A * 2 ^ ((e : ℤ) - 883) := by
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) 256, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  rw [h]
  unfold laFix
  rcases Nat.lt_or_ge e 800 with he | he
  · rw [show e - 800 = 0 by omega, pow_zero, mul_one, Nat.div_eq_of_lt (by omega)]
    refine ⟨by push_cast; positivity, ?_⟩
    have h1 : (2 : ℝ) ^ ((e : ℤ) - 883) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (A : ℝ) < 2 ^ 53 := by exact_mod_cast hA
    have := mul_lt_mul_of_nonneg_of_pos h2 h1 (Nat.cast_nonneg A) (z_pos _)
    refine this.trans_le ?_; norm_num
  · obtain ⟨f1, f2⟩ := fl (a := A * 2 ^ (e - 800)) (b := 2 ^ 83) (by positivity)
    have e1 : ((A * 2 ^ (e - 800) : ℕ) : ℝ) / (2 ^ 83 : ℕ) = A * 2 ^ ((e : ℤ) - 883) := by
      rw [show (e : ℤ) - 883 = ((e - 800 : ℕ) : ℤ) - (83 : ℕ) by omega, zpow_sub₀ (by norm_num), zpow_natCast,
        zpow_natCast]
      push_cast; ring
    rw [e1] at f1 f2
    exact ⟨f1, f2⟩

/-- What the word program needs, and what its words are worth. -/
structure AccOK (D : PAccData) (I A e : ℕ) (S a : ℝ) : Prop where
  r : paExp D (laOff (D.C.getD 0 0) I) < 2 ^ 256
  off : I * D.C.getD 0 0 / 2 ^ 86 ≤ 2048 * 2 ^ 256
  ie : e + 909 ≤ laOff (D.C.getD 0 0) I / 2 ^ 256
  s : laS D I e < 60
  n : laN D I < 2 ^ 257
  fix : laFix A e < 2 ^ 256
  v : |laV D I A e| < 2 ^ 254
  err : |laR (laV D I A e) e - S| ≤ |S| / 2 ^ 62 + a / 2 ^ 190

private theorem trunc {V : ℕ} : ((V / 2 ^ laK V : ℕ) : ℝ) * 2 ^ laK V ≤ V ∧
    (V : ℝ) - V / 2 ^ 63 ≤ ((V / 2 ^ laK V : ℕ) : ℝ) * 2 ^ laK V := by
  obtain ⟨f1, f2⟩ := fl (a := V) (b := 2 ^ laK V) (by positivity)
  have p : (0 : ℝ) < 2 ^ laK V := by positivity
  push_cast at f1 f2
  rw [le_div_iff₀ p] at f1
  refine ⟨f1, ?_⟩
  rcases Nat.lt_or_ge (Nat.log2 V) 63 with h | h
  · have : laK V = 0 := by unfold laK; omega
    simp only [this, pow_zero, Nat.div_one, mul_one]
    have : (0 : ℝ) ≤ V / 2 ^ 63 := by positivity
    linarith only [this]
  · rw [div_lt_iff₀ p] at f2
    have hV : V ≠ 0 := by rintro rfl; simp at h
    have h2 : 2 ^ (laK V + 63) ≤ V := by
      rw [show laK V + 63 = Nat.log2 V by unfold laK; omega]; exact Nat.log2_self_le hV
    have h3 : (2 : ℝ) ^ laK V ≤ V / 2 ^ 63 := by
      rw [le_div_iff₀ (by positivity), ← pow_add]; exact_mod_cast h2
    linarith only [f2, h3]

/-- The sum of the errors: `P`, `B` the two sides in units `U`, `u = 2^64·U`. -/
private theorem v_real {P B U a E S : ℝ} {p b : ℕ} (hU : 0 < U)
    (hp : (p : ℝ) ≤ P / 2 ^ 64 ∧ P / 2 ^ 64 < p + 1) (hb : (b : ℝ) ≤ B / 2 ^ 64 ∧ B / 2 ^ 64 < b + 1)
    (hP : |E - P * U| ≤ a / 2 ^ 192) (hB : |B * U - (E - S)| ≤ a / 2 ^ 196) (hUa : 2 ^ 64 * U ≤ a / 2 ^ 240) : |((p : ℝ) - b) * (2 ^ 64 * U) - S| ≤ a / 2 ^ 191 := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨b1, b2⟩ := hb
  have hu : 0 < 2 ^ 64 * U := by positivity
  have q1 := mul_le_mul_of_nonneg_right p1 hu.le
  have q2 := mul_le_mul_of_nonneg_right p2.le hu.le
  have q3 := mul_le_mul_of_nonneg_right b1 hu.le
  have q4 := mul_le_mul_of_nonneg_right b2.le hu.le
  have e1 : P / 2 ^ 64 * (2 ^ 64 * U) = P * U := by ring
  have e2 : B / 2 ^ 64 * (2 ^ 64 * U) = B * U := by ring
  rw [e1] at q1 q2
  rw [e2] at q3 q4
  generalize 2 ^ 64 * U = u at *
  obtain ⟨h1, h2⟩ := abs_le.1 hP
  obtain ⟨h3, h4⟩ := abs_le.1 hB
  rw [abs_le]
  constructor <;> linarith only [q1, q2, q3, q4, h1, h2, h3, h4, hUa, hu]

/-- **The model of the accurate path.** -/
theorem acc_real {D : PAccData} (hD : PAccOK D) {I A e : ℕ} {a : ℝ} (hI : I < 2 ^ 64) (hA1 : 2 ^ 52 ≤ A)
    (hA2 : A < 2 ^ 53) (ha : a = A * 2 ^ ((e : ℤ) - 1139)) (ha1 : a ≤ 3 / 4)
    (h1 : a / 2 ≤ Real.exp (-(I / 2 ^ 54))) (h2 : Real.exp (-(I / 2 ^ 54)) ≤ 2 * a) :
    AccOK D I A e (Real.exp (-(I / 2 ^ 54)) - (1 - Real.exp (-a))) a := by
  obtain ⟨hT, hO⟩ := off_err hD hI
  obtain ⟨hR, hN⟩ := paAcc_near_t hD (t := -(I / 2 ^ 54) / Real.log 2) hO
  have eE : (2 : ℝ) ^ (-((I : ℝ) / 2 ^ 54) / Real.log 2) = Real.exp (-(I / 2 ^ 54)) :=
    (Mathri.Real.exp_eq_two_rpow _).symm
  rw [eE] at hN
  set E := Real.exp (-((I : ℝ) / 2 ^ 54))
  set ie := laOff (D.C.getD 0 0) I / 2 ^ 256 with hie
  have hNd : 2 ^ 256 + paExp D (laOff (D.C.getD 0 0) I) = laN D I := rfl
  rw [hNd] at hN
  have hN1 : 2 ^ 256 ≤ laN D I := by unfold laN; omega
  have hN2 : laN D I < 2 ^ 257 := by unfold laN; omega
  set c : ℝ := 2 ^ ((ie : ℤ) - 2304) with hc
  have c0 : 0 < c := z_pos _
  have hAr1 : (2 : ℝ) ^ 52 ≤ A := by exact_mod_cast hA1
  have hAr2 : (A : ℝ) < 2 ^ 53 := by exact_mod_cast hA2
  set d : ℝ := 2 ^ ((e : ℤ) - 1139) with hd
  have d0 : 0 < d := z_pos _
  have a1 : 2 ^ 52 * d ≤ a := by rw [ha]; exact mul_le_mul_of_nonneg_right hAr1 d0.le
  have a2 : a < 2 ^ 53 * d := by rw [ha]; exact mul_lt_mul_of_pos_right hAr2 d0
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) a1
  obtain ⟨n1, n2⟩ := abs_lt.1 hN
  have m1 : (2 : ℝ) ^ 256 * c ≤ (laN D I : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN1) c0.le
  have m2 : (laN D I : ℝ) * c ≤ 2 ^ 257 * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN2.le) c0.le
  have hsd : laS D I e = ie - (e + 909) := rfl
  clear_value ie
  -- the exponents
  have zl : ∀ {x y : ℤ}, (2 : ℝ) ^ x < 2 ^ y → x < y := fun h => (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h
  have s1 : e + 959 ≤ ie := by
    have : (2 : ℝ) ^ ((e : ℤ) - 1139 + 51) < 2 ^ ((ie : ℤ) - 2304 + 258) := by
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← hd, ← hc]
      norm_num
      linarith only [n2, m2, a1, h1, c0, d0]
    have := zl this; omega
  have s2 : ie ≤ e + 963 := by
    have : (2 : ℝ) ^ ((ie : ℤ) - 2304 + 255) < 2 ^ ((e : ℤ) - 1139 + 54) := by
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), ← hd, ← hc]
      norm_num
      linarith only [n1, m1, a2, h2, c0, d0]
    have := zl this; omega
  have cd : c ≤ 2 ^ ((-202 : ℤ)) * d := by
    rw [hc, hd, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  -- the fixed point of `a`
  obtain ⟨x1, x2⟩ := fix_ok (e := e) hA2
  rw [← hd, ← ha] at x1 x2
  have hx : laFix A e < 2 ^ 256 := by
    have : (laFix A e : ℝ) < 2 ^ 256 := by linarith only [x1, ha1, show (0 : ℝ) < 2 ^ 256 by positivity]
    exact_mod_cast this
  have hQ := laQ_spec a0.le ha1 x1 x2
  -- the unit
  set U : ℝ := 2 ^ ((e : ℤ) - 1395) with hU
  have U0 : 0 < U := z_pos _
  have Ud : d = 2 ^ 256 * U := by
    rw [hd, hU, ← zpow_natCast (2 : ℝ) 256, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have eP : ((laN D I * 2 ^ laS D I e : ℕ) : ℝ) * U = laN D I * c := by
    push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) (laS D I e), hU, hc, ← zpow_add₀ (by norm_num)]
    congr 2; rw [hsd]; omega
  have eB : ((A * laQ (laFix A e) : ℕ) : ℝ) * U = a * (laQ (laFix A e) / 2 ^ 256) := by
    rw [ha, Ud]; push_cast; ring
  have fp := fl (a := laN D I * 2 ^ laS D I e) (b := 2 ^ 64) (by positivity)
  have fb := fl (a := A * laQ (laFix A e)) (b := 2 ^ 64) (by positivity)
  rw [show ((2 ^ 64 : ℕ) : ℝ) = 2 ^ 64 by norm_cast] at fp fb
  have key := v_real (S := E - (1 - Real.exp (-a))) (a := a) (E := E) U0 fp fb (by
      rw [eP]; refine hN.le.trans ?_
      have : (2 : ℝ) ^ (-202 : ℤ) = 1 / 2 ^ 202 := by norm_num
      rw [this] at cd
      linarith only [cd, a1, a0]) (by
      rw [eB, sub_sub_cancel]; exact hQ) (by rw [Ud] at a1; linarith only [a1, a0])
  have hVd : ((laV D I A e : ℤ) : ℝ) = ((laN D I * 2 ^ laS D I e / 2 ^ 64 : ℕ) : ℝ) -
      ((A * laQ (laFix A e) / 2 ^ 64 : ℕ) : ℝ) := by unfold laV; push_cast; rfl
  rw [← hVd] at key
  set S := E - (1 - Real.exp (-a)) with hSd
  set V := laV D I A e
  set u := 2 ^ 64 * U with hu
  have u0 : 0 < u := by positivity
  have S1 : |S| ≤ 2 * a := by
    have := Real.add_one_le_exp (-a)
    have p : 0 < E := Real.exp_pos _
    have p2 := Real.exp_le_exp.2 (show -a ≤ 0 by linarith only [a0])
    rw [Real.exp_zero] at p2
    rw [abs_le]; constructor <;> linarith only [this, p, p2, h2, hSd, a0]
  have hau : a < 2 ^ 245 * u := by rw [hu]; rw [Ud] at a2; linarith only [a2]
  have hVa : |(V : ℝ)| * u ≤ |S| + a / 2 ^ 191 := by
    have := abs_sub_abs_le_abs_sub ((V : ℝ) * u) S
    rw [abs_mul, abs_of_pos u0] at this
    linarith only [this, key]
  refine ⟨hR, hT, by omega, by rw [hsd]; omega, hN2, hx, ?_, ?_⟩
  · have : |(V : ℝ)| * u < 2 ^ 254 * u := by linarith only [hVa, S1, hau, a0]
    have := lt_of_mul_lt_mul_right this u0.le
    exact_mod_cast this
  · -- the leading bits
    obtain ⟨t1, t2⟩ := trunc (V := V.natAbs)
    have hn : ((V.natAbs : ℕ) : ℝ) = |(V : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hn] at t1 t2
    have eR : laR V e = (if V < 0 then -1 else 1) * ((V.natAbs / 2 ^ laK V.natAbs : ℕ) : ℝ) *
        2 ^ laK V.natAbs * u := by
      unfold laR
      rw [hu, hU, ← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num), ← zpow_natCast (2 : ℝ) (laK V.natAbs),
        mul_assoc _ ((2 : ℝ) ^ ((laK V.natAbs : ℕ) : ℤ)), ← zpow_add₀ (by norm_num)]
      congr 2; push_cast; ring
    have hs : (V : ℝ) = (if V < 0 then -1 else 1) * |(V : ℝ)| := by
      split_ifs with h
      · rw [abs_of_neg (by exact_mod_cast h)]; ring
      · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]; ring
    have hsg : |(if V < 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    set w : ℝ := ((V.natAbs / 2 ^ laK V.natAbs : ℕ) : ℝ) * 2 ^ laK V.natAbs
    have g : |laR V e - V * u| ≤ |(V : ℝ)| / 2 ^ 63 * u := by
      have hs' : (V : ℝ) * u = (if V < 0 then -1 else 1) * |(V : ℝ)| * u := congrArg (· * u) hs
      rw [eR, hs']
      rw [show (if V < 0 then (-1 : ℝ) else 1) * ((V.natAbs / 2 ^ laK V.natAbs : ℕ) : ℝ) * 2 ^ laK V.natAbs * u -
        (if V < 0 then -1 else 1) * |(V : ℝ)| * u = (if V < 0 then -1 else 1) * ((w - |(V : ℝ)|) * u) by ring,
        abs_mul, hsg, one_mul, abs_mul, abs_of_pos u0]
      refine mul_le_mul_of_nonneg_right ?_ u0.le
      rw [abs_le]; constructor <;> linarith only [t1, t2, abs_nonneg (V : ℝ)]
    have tri := abs_sub_le (laR V e) (V * u) S
    have q : |(V : ℝ)| / 2 ^ 63 * u = |(V : ℝ)| * u / 2 ^ 63 := by ring
    rw [q] at g
    linarith only [tri, g, hVa, key, a0, abs_nonneg S]

end Mathri.Special.Logaddexp.F64
