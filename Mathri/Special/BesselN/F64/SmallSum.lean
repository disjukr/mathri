/-
`J_n` and `Y_n` for small `x` by the values of `powB`, up to the last scaling (`powJ_ok`, `powY_ok`).
-/
module

public import Mathri.Special.BesselN.F64.SmallLog
public import Mathri.Special.BesselN.F64.SmallScale
public import Mathri.Special.BesselN.F64.SmallJ
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.BesselN Mathri.Special.BesselJ FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 3000

/-- The kernel of `J_n` on `x` and `P ≈ t^n`. -/
def jkV (b : Bool) (n : ℕ) (x : Binary64) (P : Binary64 × Binary64) : Binary64 × Binary64 :=
  pjV b x P (word (smJ n 0), word (smJ n 1)) (word (smJ n 2), word (smJ n 3)) (word (smJ n 4), word (smJ n 5)) ((tailJ n).map word) (word (smJ n 21)) (word (smJ n 22))

/-- The kernel of `Y_n`. -/
def ykV (b : Bool) (n : ℕ) (x : Binary64) (P : Binary64 × Binary64) : Binary64 × Binary64 :=
  pyV b x P (word (smY n 1)) ((tailY n).map word) (word (smJ n 23)) (word (smJ n 24))

private theorem af {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) : Fin64 (a + b) :=
  add_fin fa fb (h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

private theorem lim_of {a v K : ℝ} (h : |a - v| ≤ 99 / 100 * K) : |a - v| ≤ 99 / 100 * rlim v K :=
  h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

/-- **`J_n`.** -/
theorem powJ_ok (b : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 32) (hx : val x ^ 2 * val (word (smJ n 21)) ≤ 2)
    {P : Binary64 × Binary64} {X : ℝ} (hP : RelP P X 40) (hX : X ≤ 2 ^ 16) {E : ℤ} (hE : E ≤ 62) (hn : val x ^ n = X * 2 ^ E) {k : BitVec 64} (hk : (k.toNat : ℤ) = max (E + 2000) 0) :
    F64.CondClose (sc2V k ((jkV b n x P).1 + (jkV b n x P).2)) (jR n (val x)) |val x * deriv (jR n) (val x)| 0 := by
  obtain ⟨p, g0, e0, g1, eg⟩ := pj_ok b h2 h15 fx h0.le h1 hx hP hX
  change Pb (jkV b n x P) _ _ _ _ at p
  have hv : jR n (val x) = X * 2 ^ E * gR n (val x ^ 2) := by rw [jR_g, hn]
  have hD : |val x * deriv (jR n) (val x)| = X * 2 ^ E * eR n (val x ^ 2) := by
    rw [deriv_jR n h0.ne', dj_e, hn, abs_of_nonneg]
    have := hP.1; positivity
  rw [hv, hD]
  have X1 := hP.1
  generalize gR n (val x ^ 2) = g at *
  generalize eR n (val x ^ 2) = e at *
  have X0 : 0 < X := by linarith only [X1]
  have pe : (0 : ℝ) < 2 ^ E := by positivity
  have r := p.e
  have j1 := tri2 p.h p.l
  set A := val (jkV b n x P).1 + val (jkV b n x P).2
  have Xe : X * e ≤ 2 ^ 10 * (X * g) := by have := mul_le_mul_of_nonneg_left eg X0.le; linarith only [this]
  have Xg : 1 / 2 ^ 145 ≤ X * g := g1.trans (le_mul_of_one_le_left g0 X1)
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 62 ∧ (2 : ℝ) ^ 62 ≤ 2 ^ 1000 := by constructor <;> norm_num
  have A1 : |A| ≤ 2 ^ 62 := j1.trans (by linarith only [hX, X1, big.1])
  have fa := af p.fh p.fl (A1.trans big.2)
  refine sc2_dn hk fa (add_val fa) hE ?_ (A1.trans_eq (by norm_num)) (by positivity) (lim_of ?_) ?_
  · have a := abs_sub_abs_le_abs_sub (X * g) A
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [Xg, show (0 : ℝ) < 1 / 2 ^ 145 by positivity])] at a
    refine le_trans (by norm_num : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 2 * (1 / 2 ^ 145)) ?_
    linarith only [a, r, Xe, Xg, show (0 : ℝ) < 1 / 2 ^ 145 by positivity]
  · rw [show 2 ^ E * A - X * 2 ^ E * g = 2 ^ E * (A - X * g) by ring, abs_mul, abs_of_pos pe]
    refine (mul_le_mul_of_nonneg_left r pe.le).trans ?_
    have : 0 ≤ X * 2 ^ E * e := by positivity
    linarith only [this]
  · rcases le_or_gt E 0 with q | q
    · exact .inl q
    · right
      refine le_trans ?_ (ulp_ge _)
      rw [abs_of_nonneg (by positivity)]
      have a := mul_le_mul_of_nonneg_left Xg (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) * 2 ^ E)
      rw [show X * 2 ^ E * g = 2 ^ E * (X * g) by ring, ← mul_assoc]
      refine le_trans ?_ a
      rw [show (1 : ℝ) / 2 ^ 145 = 2 ^ (-145 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `Y_n` and its derivative in the functions of the kernels, `x^n = X·2^E`. -/
private theorem y_forms {n : ℕ} (h2 : 2 ≤ n) {x X : ℝ} {E : ℤ} (h0 : 0 < x) (X0 : 0 < X) (e0 : 0 ≤ eR n (x ^ 2)) (hn : x ^ n = X * 2 ^ E) :
    yR n x = 2 ^ (-E) * (-(tYR n (x ^ 2) / (Real.pi * X)) + (x ^ 2) ^ (n - 1) * (x ^ 2 * Real.log (x ^ 2 / 4) * gR n (x ^ 2)) / (Real.pi * X)) ∧
      2 ^ (-E) * (hR (n + 1) (x ^ 2) - n * hR n (x ^ 2) - (x ^ 2) ^ (n - 1) * (|x ^ 2 * Real.log (x ^ 2)| * eR n (x ^ 2))) ≤ Real.pi * X * (x * deriv (yR n) x) := by
  have pe : (0 : ℝ) < 2 ^ E := by positivity
  have xn : 0 < x ^ n := by positivity
  have pp := Real.pi_pos
  have ly : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have l4 : Real.log (x ^ 2 / 4) = 2 * Real.log x - 2 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), ly, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have yy : (x ^ 2) ^ (n - 1) * x ^ 2 = (x ^ 2) ^ n := by rw [← pow_succ]; congr 1; omega
  have en : (2 : ℝ) ^ (-E) = X / x ^ n := by rw [hn, zpow_neg]; field_simp
  have a1 := yR_h n h0
  have a2 := yR_h (n + 1) h0
  constructor
  · have : yR n x = (2 * Real.log x * (x ^ 2) ^ n * gR n (x ^ 2) - hR n (x ^ 2)) / Real.pi / x ^ n := by rw [← a1]; field_simp
    rw [this, en, l4, tYR, show (x ^ 2) ^ (n - 1) * (x ^ 2 * (2 * Real.log x - 2 * Real.log 2) * gR n (x ^ 2)) =
      (x ^ 2) ^ (n - 1) * x ^ 2 * ((2 * Real.log x - 2 * Real.log 2) * gR n (x ^ 2)) by ring, yy]
    field_simp; ring
  · have d : x ^ n * (x * deriv (yR n) x) = (2 * Real.log x * (x ^ 2) ^ n * eR n (x ^ 2) + (hR (n + 1) (x ^ 2) - n * hR n (x ^ 2))) / Real.pi := by
      rw [deriv_yR n h0, show x ^ n * (n * yR n x - x * yR (n + 1) x) = n * (x ^ n * yR n x) - x ^ (n + 1) * yR (n + 1) x by ring, a1, a2, eR]
      field_simp; ring
    have d' : Real.pi * X * (x * deriv (yR n) x) = X / x ^ n * (2 * Real.log x * (x ^ 2) ^ n * eR n (x ^ 2) + (hR (n + 1) (x ^ 2) - n * hR n (x ^ 2))) := by
      rw [show x * deriv (yR n) x = x ^ n * (x * deriv (yR n) x) / x ^ n by field_simp, d]; field_simp
    rw [d', en]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (neg_abs_le (x ^ 2 * Real.log (x ^ 2))) e0) (by positivity : 0 ≤ (x ^ 2) ^ (n - 1))
    rw [show (x ^ 2) ^ (n - 1) * (x ^ 2 * Real.log (x ^ 2) * eR n (x ^ 2)) = (x ^ 2) ^ (n - 1) * x ^ 2 * (Real.log (x ^ 2) * eR n (x ^ 2)) by ring, yy] at w
    rw [← ly]
    linarith only [w]

/-- **`Y_n`.** -/
theorem powY_ok (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x ≤ 32) (hx : val x ^ 2 * val (word (smJ n 21)) ≤ 2) (hy : val x ^ 2 * val (word (smJ n 23)) ≤ 1)
    {P : Binary64 × Binary64} {X : ℝ} (hP : RelP P X 40) (hX : X ≤ 2 ^ 16) {E : ℤ} (hE : E ≤ 62) (hn : val x ^ n = X * 2 ^ E) (hs : 1 / 2 ^ 30 ≤ val x → -1000 ≤ 2 * E)
    (hs' : E < 0 → val x ≤ 1) {k : BitVec 64} (hk : (k.toNat : ℤ) = min (-E + 2000) 4000) {p : Binary64} (fp : Fin64 p) (vp : val p = 2 ^ (max (2 * E) (-1000))) :
    F64.CondClose (sc2V k ((ykV b n x P).1 + ((ykV b n x P).2 + clV b W x (jkV b n x P) * p))) (yR n (val x)) |val x * deriv (yR n) (val x)| 0 := by
  obtain ⟨pj, g0, e0, g1, eg⟩ := pj_ok b h2 h15 fx h0.le h1 hx hP hX
  change Pb (jkV b n x P) _ _ _ _ at pj
  obtain ⟨fh, fl, b1, b2, ⟨t0, t1⟩, m⟩ := py_ok b h2 h15 fx h0 h1 hy g0 e0 hP hX
  change Fin64 (ykV b n x P).1 at fh; change Fin64 (ykV b n x P).2 at fl; change |val (ykV b n x P).1| ≤ _ at b1; change |val (ykV b n x P).2| ≤ _ at b2
  change Real.pi * X * (|val (ykV b n x P).1 + val (ykV b n x P).2 + _| + |val (ykV b n x P).2| / 2 ^ 50) + _ + _ ≤ _ at m
  have X1 := hP.1
  have X0 : 0 < X := by linarith only [X1]
  obtain ⟨fr, r1, l⟩ := term_ok b hI fx h0 h1 h2 X1 hX g0 e0 eg pj hE (by rw [← pow_mul, mul_comm 2 n, pow_mul, hn, mul_pow, two_mul, zpow_add₀ two_ne_zero, pow_two (2 ^ E)]) hs fp vp
  obtain ⟨v1, v2⟩ := y_forms h2 h0 X0 e0 hn
  have pp := Real.pi_pos
  have π4 : Real.pi < 4 := by have := Real.pi_lt_d2; linarith only [this]
  have πX : 0 < Real.pi * X := by positivity
  have πX1 : Real.pi * X ≤ 2 ^ 18 := (mul_le_mul π4.le hX X0.le (by norm_num)).trans (by norm_num)
  have L0 : 0 ≤ (val x ^ 2) ^ (n - 1) * (|val x ^ 2 * Real.log (val x ^ 2 / 4)| * (8 * gR n (val x ^ 2) + eR n (val x ^ 2))) := by positivity
  have L1 : 0 ≤ (val x ^ 2) ^ (n - 1) * (|val x ^ 2 * Real.log (val x ^ 2)| * eR n (val x ^ 2)) := by positivity
  have sg : E < 0 → (val x ^ 2) ^ (n - 1) * (val x ^ 2 * Real.log (val x ^ 2 / 4) * gR n (val x ^ 2)) / (Real.pi * X) ≤ 0 := fun h => by
    have x1 := hs' h
    have : Real.log (val x ^ 2 / 4) ≤ 0 := Real.log_nonpos (by positivity) (by
      have := pow_le_pow_left₀ h0.le x1 2
      linarith only [this])
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) this) g0)) πX.le
  rw [v1]
  set r := clV b W x (jkV b n x P) * p
  set Yh := (ykV b n x P).1
  set Yl := (ykV b n x P).2
  generalize (val x ^ 2) ^ (n - 1) * (val x ^ 2 * Real.log (val x ^ 2 / 4) * gR n (val x ^ 2)) / (Real.pi * X) = Λ at *
  generalize (val x ^ 2) ^ (n - 1) * (|val x ^ 2 * Real.log (val x ^ 2 / 4)| * (8 * gR n (val x ^ 2) + eR n (val x ^ 2))) = L at *
  generalize (val x ^ 2) ^ (n - 1) * (|val x ^ 2 * Real.log (val x ^ 2)| * eR n (val x ^ 2)) = L' at *
  generalize hR (n + 1) (val x ^ 2) - n * hR n (val x ^ 2) = H at *
  generalize tYR n (val x ^ 2) = T at *
  have big : (2 : ℝ) ^ 60 + 2 ^ 201 ≤ 2 ^ 300 ∧ (2 : ℝ) ^ 300 ≤ 2 ^ 1000 ∧ (2 : ℝ) ^ 60 + 2 ^ 200 ≤ 2 ^ 201 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have b3 := tri2 b2 r1
  have ft := af fl fr (b3.trans (by linarith only [big.2.2, big.1, big.2.1, show (0 : ℝ) < 2 ^ 60 by positivity]))
  have er := rerr (val Yl + val r)
  rw [← add_val ft] at er
  have η : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have et : |val (Yl + r) - (val Yl + val r)| ≤ 1 / 2 ^ 53 * (|val Yl| + |val r|) + 1 / 2 ^ 100 :=
    er.trans (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) η)
  have m0 : (0 : ℝ) < 2 ^ (-E) := by positivity
  have t100 : Real.pi * X * (1 / 2 ^ 100) ≤ 2 ^ 18 * (1 / 2 ^ 100) := mul_le_mul_of_nonneg_right πX1 (by positivity)
  have key : Real.pi * X * |val Yh + val (Yl + r) - (-(T / (Real.pi * X)) + Λ)| ≤ 98 / 100 * (1 / 2 ^ 53 * (H - L')) - 1 / 2 ^ 59 := by
    have a := mul_le_mul_of_nonneg_left (tri3 (le_refl |val Yh + val Yl + T / (Real.pi * X)|) (le_refl |val r - Λ|) et) πX.le
    rw [show val Yh + val Yl + T / (Real.pi * X) + (val r - Λ) + (val (Yl + r) - (val Yl + val r)) = val Yh + val (Yl + r) - (-(T / (Real.pi * X)) + Λ) by ring] at a
    have c : 0 ≤ Real.pi * X * |val Yl| := by positivity
    linarith only [a, l, m, t100, c]
  have M0 : 1 / 2 ^ 57 ≤ 98 / 100 * (1 / 2 ^ 53 * (H - L')) := by
    have : 0 ≤ Real.pi * X * (|val Yh + val Yl + T / (Real.pi * X)| + |val Yl| / 2 ^ 50) := by positivity
    linarith only [this, m, L0]
  obtain ⟨V, hV⟩ : ∃ V, V = -(T / (Real.pi * X)) + Λ := ⟨_, rfl⟩
  rw [← hV] at key ⊢
  have dD := v2.trans (mul_le_mul_of_nonneg_left (le_abs_self (val x * deriv (yR n) (val x))) πX.le)
  generalize |val x * deriv (yR n) (val x)| = D at *
  have D0 : 0 ≤ D := by
    refine nonneg_of_mul_nonneg_right (le_trans ?_ dD) πX
    refine mul_nonneg m0.le ?_
    linarith only [M0, show (0 : ℝ) < 1 / 2 ^ 57 by positivity]
  have A1 : |val Yh + val (Yl + r)| ≤ 2 ^ 300 := by
    have := tri2 (le_refl |val Yl + val r|) et
    rw [add_sub_cancel] at this
    have := tri2 b1 this
    have e1 : (1 : ℝ) / 2 ^ 53 * 2 ^ 201 ≤ 2 ^ 200 := by norm_num
    linarith only [this, b3, b2, r1, big.2.2, big.1, e1, show (1 : ℝ) / 2 ^ 100 ≤ 2 ^ 60 by norm_num, show (4 : ℝ) * 2 ^ 201 ≤ 2 ^ 300 by norm_num]
  have fa := af fh ft (A1.trans big.2.1)
  refine sc2_up hk fa (add_val fa) (by omega) (A1.trans_eq (by norm_num)) D0 (lim_of ?_) ?_ fun h => ?_
  · refine le_of_mul_le_mul_left ?_ πX
    rw [← mul_sub, abs_mul, abs_of_pos m0]
    have a := mul_le_mul_of_nonneg_left key m0.le
    have : 0 ≤ (2 : ℝ) ^ (-E) * (1 / 2 ^ 59) := by positivity
    have : 0 ≤ Real.pi * X * D := by positivity
    linarith only [a, dD, ‹0 ≤ (2 : ℝ) ^ (-E) * (1 / 2 ^ 59)›, this]
  · rcases lt_or_ge 0 (-E) with h | h
    · exact .inr h
    · left
      have a := (mul_le_mul_of_nonneg_left M0 m0.le)
      have e1 : (2 : ℝ) ^ (-62 : ℤ) ≤ 2 ^ (-E) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e2 := mul_le_mul_of_nonneg_right e1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 57)
      have e3 := mul_le_mul_of_nonneg_right πX1 D0
      have e4 : (2 : ℝ) ^ (-262 : ℤ) ≤ 1 / 2 ^ 18 * (2 ^ (-62 : ℤ) * (1 / 2 ^ 57)) := by norm_num
      linarith only [a, e2, e3, dD, e4]
  · have Λ0 := sg (by omega)
    have T1 : 1 / 2 ^ 15 ≤ T := by
      have e1 : (1 : ℝ) / 2 ^ 57 = 1 / 2 ^ 53 * (1 / 2 ^ 4) := by norm_num
      linarith only [M0, t1, L1, e1]
    have q : T / 2 / 2 ^ 18 ≤ T / 2 / (Real.pi * X) := div_le_div_of_nonneg_left (by linarith only [T1, show (0 : ℝ) < 1 / 2 ^ 15 by positivity]) πX πX1
    have V1 : V ≤ -(T / 2 / (Real.pi * X)) - T / 2 / (Real.pi * X) := by
      rw [hV, show T / (Real.pi * X) = T / 2 / (Real.pi * X) + T / 2 / (Real.pi * X) by field_simp; ring]; linarith only [Λ0]
    have a : |val Yh + val (Yl + r) - V| ≤ T / 2 / (Real.pi * X) := by
      rw [le_div_iff₀ πX, mul_comm]
      refine key.trans ?_
      linarith only [t1, L1, T1, show (0 : ℝ) < 1 / 2 ^ 59 by positivity, show (0 : ℝ) < 1 / 2 ^ 15 by positivity]
    have t2 : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 2 ^ 15 / 2 / 2 ^ 18 := by norm_num
    have q2 : (2 : ℝ) ^ (-100 : ℤ) ≤ T / 2 / (Real.pi * X) :=
      t2.trans ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right T1 (by norm_num)) (by positivity)).trans q)
    have q3 : (0 : ℝ) < 2 ^ (-100 : ℤ) := by positivity
    generalize T / 2 / (Real.pi * X) = Q at *
    have V2 : V ≤ -2 ^ (-100 : ℤ) := by
      generalize (2 : ℝ) ^ (-100 : ℤ) = z at *
      linarith only [V1, q2, q3]
    refine ⟨?_, ?_⟩
    · generalize (2 : ℝ) ^ (-100 : ℤ) = z at *
      linarith only [V1, (abs_le.1 a).2, q2]
    have := mul_le_mul_of_nonneg_left V2 m0.le
    refine this.trans (le_of_eq ?_)
    rw [mul_neg, ← zpow_add₀ two_ne_zero]; rfl

end Mathri.Special.BesselN.F64
