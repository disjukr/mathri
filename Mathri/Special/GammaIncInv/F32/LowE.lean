/-
Path L of the program: `x = b·R(b/(a+1), a)`, `b = (p·Γ(a+1))^(1/a)` (`low_ok`). With `t = b/(a+1)` as it is computed, `P` at the `x` of `t` is
`pOf a t`, near `p`.
-/
module

public import Mathri.Special.GammaIncInv.F32.RatErr
public import Mathri.Special.GammaIncInv.F32.Rnd
public import Mathri.Special.GammaIncInv.Range
import Mathri.Special.GammaIncInv.Exist
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaIncInv.F32

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data Mathri.Special.GammaInc
open Mathri.Erf (dq)

/-- The words of `log Γ(a+1)/a` for the row `r`. -/
def lws (r : BitVec 32) : List ℕ := (List.range 12).map (tw (r >>> 2 + 704#32))

/-- `log Γ(a+1)/a`. -/
noncomputable def lga (a : ℝ) : ℝ := Real.log (Real.Gamma (a + 1)) / a

/-- What is known of a row of `a` in `[lo, hi]`, with `t` in `(0, T]`. -/
structure LRow (r : BitVec 32) (F : RatP) (T lo hi : ℝ) : Prop where
  ok : rowOK F r = true
  rb : rowB F = true
  sq : ∃ c, F.sq 20000 c = true
  T0 : 1 / 4 ≤ T
  lo0 : 0 ≤ lo
  hi1 : hi ≤ 16
  cov : ∀ a t p x : ℝ, 0 < a → lo ≤ a → a ≤ hi → 0 < t → t ≤ T → |p - pOf a t| ≤ 1 / 2 ^ 32 * (a * pOf a t) → 0 < x → igamma a x = p →
    |x - (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))| ≤
      57 / 2 ^ 32 * ((a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)))
  xr : ∀ t, 0 ≤ t → t ≤ T → |F.argx t| ≤ 1 ∧ |t * (F.C0 / 2 ^ F.h)| ≤ 2
  vr : ∀ a, lo ≤ a → a ≤ hi → |F.argv a| ≤ 1 ∧ |a * (F.E0 / 2 ^ F.h)| ≤ 8
  lw : (wsOK 8 (lws r) && decide (pabs ((lws r).map dq) 1 ≤ 4)) = true
  lg : ∀ a, 0 < a → lo ≤ a → a ≤ hi → |pv ((lws r).map dq) (F.argv a) - lga a| ≤ 9 / 10 / 2 ^ 32

section
variable {r : BitVec 32} {F : RatP} {T lo hi a : ℝ} {A : Binary64}

theorem LRow.v_ab (R : LRow r F T lo hi) (fA : Fin64 A) (eA : val A = a) (h0 : lo ≤ a) (h1 : a ≤ hi) :
    Ab 9 (A * tbF r 2 + tbF r 3) (F.argv a) 1 := by
  obtain ⟨-, -, ⟨f2, v2⟩, f3, v3⟩ := row_scal R.ok
  obtain ⟨b1, b2⟩ := R.vr a h0 h1
  exact aff_ab (B := 8) fA f2 f3 (by rw [eA, v2]; exact_mod_cast b2) (by norm_num) (by rw [eA, v2, v3, RatP.argv]; ring) b1

theorem LRow.lga_near (R : LRow r F T lo hi) (fA : Fin64 A) (eA : val A = a) (hr : rowF A = r) (a0 : 0 < a) (h0 : lo ≤ a) (h1 : a ≤ hi) :
    Fin64 (lgaF A) ∧ |val (lgaF A) - lga a| ≤ 9 / 10 / 2 ^ 32 + 1 / 2 ^ 42 ∧ |lga a| ≤ 5 := by
  have V := R.v_ab fA eA h0 h1
  have w := R.lw
  rw [Bool.and_eq_true, decide_eq_true_eq] at w
  have k := est_words (l := 4) (W := 1) w.1 (by simp [lws]) (by simp [lws]) (by simpa using V) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [estC]; norm_num) (by norm_num)
  have e : lgaF A = estF (sqs (A * tbF r 2 + tbF r 3) 4) ((lws r).map fun w => ExecFloat.Binary.ofNatBits w) := by
    rw [lgaF, hr, lws, List.map_map]; rfl
  rw [← e] at k
  have w2 : ((pabs ((lws r).map dq) 1 : ℚ) : ℝ) ≤ 4 := by exact_mod_cast w.2
  obtain ⟨f, b1, b2⟩ := k
  have n : ((estC 4 0 9 : ℕ) : ℝ) ≤ 200 := by simp only [estC]; norm_num
  have b0 : (0 : ℝ) ≤ ((pabs ((lws r).map dq) 1 : ℚ) : ℝ) := (abs_nonneg _).trans b1
  have b3 : ((estC 4 0 9 : ℕ) : ℝ) / 2 ^ 52 * ((pabs ((lws r).map dq) 1 : ℚ) : ℝ) ≤ 200 / 2 ^ 52 * 4 := by gcongr
  have b4 := R.lg a a0 h0 h1
  have b5 := abs_sub_le (val (lgaF A)) (pv ((lws r).map dq) (F.argv a)) (lga a)
  refine ⟨f, by linarith only [b2, b3, b4, b5], ?_⟩
  obtain ⟨c1, c2⟩ := abs_le.1 b1
  obtain ⟨c3, c4⟩ := abs_le.1 b4
  rw [abs_le]; constructor <;> linarith only [c1, c2, c3, c4, w2]

/-- From the exponent `S` on: `t` is the value computed. -/
theorem LRow.core (R : LRow r F T lo hi) {K : Ker} (hK : KerOK K) (fA : Fin64 A) (eA : val A = a) (hr : rowF A = r) (a0 : 0 < a) (h0 : lo ≤ a)
    (h1 : a ≤ hi) {S : Binary64} (fS : Fin64 S) (s0 : -200 ≤ val S) (s1 : val S ≤ 10) :
    ∃ t : ℝ, 0 < t ∧ |(a + 1) * t - Real.exp (val S)| ≤ 1 / 2 ^ 45 * Real.exp (val S) ∧
      (t ≤ T → Fin64 (K.ex.run S * ratF (K.ex.run S / (A + cN 1)) A (rowF A)) ∧
        |val (K.ex.run S * ratF (K.ex.run S / (A + cN 1)) A (rowF A)) -
          (a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a))| ≤
          9 / 2 / 2 ^ 32 * ((a + 1) * t * (F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)))) := by
  obtain ⟨em, hK⟩ := hK
  have a16 : a ≤ 16 := h1.trans R.hi1
  obtain ⟨fB, -, eB⟩ := Mathri.Special.GammaInc.F32.ex_rt hK (T := S) (t := val S) (d := 0) fS (by simp) (by positivity) (by linarith only [s1])
  set B := K.ex.run S
  set e := Real.exp (val S) with he
  have e0 : 1 / 2 ^ 300 ≤ e := by
    have l2 := Real.log_two_gt_d9
    rw [he, ← Real.log_le_iff_le_exp (by positivity), one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [s0, l2]
  have ep : 0 < e := Real.exp_pos _
  have e1 : e ≤ 2 ^ 20 := by
    have l2 := Real.log_two_gt_d9
    rw [he, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]; push_cast; linarith only [s1, l2]
  have n0 : eta 0 ≤ 1 / 2 ^ 48 * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e0 (by positivity))
    unfold eta; rw [one_div_mul_one_div, ← pow_add, mul_zero, pow_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [zero_add] at eB
  have eB' : |val B - e| ≤ 1 / 2 ^ 47 * e := by linarith only [eB, n0]
  obtain ⟨b1, b2⟩ := abs_le.1 eB'
  have B0 : 0 < val B := by linarith only [b1, ep]
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e0 (by positivity))
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have sm1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- `a + 1`
  obtain ⟨f1, v1⟩ := one64
  obtain ⟨fC, eC⟩ := add_r fA f1 (by rw [eA, v1, abs_of_pos (by linarith only [a0])]; linarith only [a16, big])
  rw [eA, v1, abs_of_pos (by linarith only [a0] : 0 < a + 1)] at eC
  obtain ⟨c1, c2⟩ := abs_le.1 eC
  set C := A + cN 1
  have C1 : 1 / 2 < val C := by linarith only [c1, a0, a16, sm1]
  have C0 : 0 < val C := by linarith only [C1]
  -- `t`
  have q1 : val B / val C ≤ 2 * val B := by rw [div_le_iff₀ C0]; have := mul_le_mul_of_nonneg_left C1.le B0.le; linarith only [this]
  have q0 : 0 < val B / val C := div_pos B0 C0
  obtain ⟨fT, eT⟩ := div_r fB fC C0.ne' (by rw [abs_of_pos q0]; linarith only [q1, b2, e1, big, ep])
  rw [abs_of_pos q0] at eT
  obtain ⟨t1, t2⟩ := abs_le.1 eT
  set t := val (B / C) with ht
  have q2 : e / 32 ≤ val B / val C := by
    rw [le_div_iff₀ C0]
    have : val C ≤ 18 := by linarith only [c2, a16, sm1]
    have := mul_le_mul_of_nonneg_left this ep.le
    linarith only [this, b1, ep]
  have q3 : val B / val C * val C = val B := div_mul_cancel₀ _ C0.ne'
  have t0 : 0 < t := by linarith only [t1, q2, sm, q0, ep]
  have w1 : |(a + 1) * t - val B| ≤ 1 / 2 ^ 48 * val B := by
    set q := val B / val C
    have u1 : |t - q| ≤ 1 / 2 ^ 52 * q := by
      refine eT.trans ?_; linarith only [sm, q2, q0, ep]
    have u2 : |a + 1 - val C| ≤ 1 / 2 ^ 51 * val C := by
      rw [abs_sub_comm]; refine eC.trans ?_; linarith only [c1, a0, a16, sm1, C1]
    have u3 : (a + 1) * t - val B = (a + 1 - val C) * t + val C * (t - q) := by rw [← q3]; ring
    have u4 := abs_add_le ((a + 1 - val C) * t) (val C * (t - q))
    rw [abs_mul, abs_mul, abs_of_pos t0, abs_of_pos C0] at u4
    have u5 := mul_le_mul_of_nonneg_right u2 t0.le
    have u6 := mul_le_mul_of_nonneg_left u1 C0.le
    have u7 := mul_le_mul_of_nonneg_left (abs_le.1 u1).2 C0.le
    rw [u3]; linarith only [u4, u5, u6, u7, q3, B0]
  obtain ⟨w2, w3⟩ := abs_le.1 w1
  refine ⟨t, t0, ?_, fun hT => ?_⟩
  · rw [abs_le]; constructor <;> linarith only [w2, w3, b1, b2, ep]
  -- the rational
  obtain ⟨c, hs⟩ := R.sq
  obtain ⟨⟨f2, v2⟩, ⟨f3, v3⟩, -⟩ := row_scal R.ok
  obtain ⟨x1, x2⟩ := R.xr t t0.le hT
  have hX : Ab 3 (B / C * tbF r 0 + tbF r 1) (F.argx t) 1 :=
    aff_ab (B := 2) fT f2 f3 (by rw [v2]; exact_mod_cast x2) (by norm_num) (by rw [v2, v3, RatP.argx]; ring) x1
  have hR := rat_nr R.ok R.rb hs hX (R.v_ab fA eA h0 h1) (by norm_num) (by norm_num) (n := estC 3 (estC 3 0 9) 3) rfl (by simp only [estC]; norm_num)
  obtain ⟨⟨n1, n2⟩, d1, d2⟩ := nd_range R.rb hs x1 (R.vr a h0 h1).1
  have d0 : 0 < F.den (F.argx t) (F.argv a) := by linarith only [d1]
  have g0 : 0 < F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) := div_pos (by linarith only [n1]) d0
  have g1 : F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) ≤ 2 ^ 25 := by
    rw [div_le_iff₀ d0]; linarith only [n2, d1]
  have g2 : 1 / 2 ^ 25 ≤ F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a) := by
    rw [le_div_iff₀ d0]; linarith only [n1, d2]
  rw [hr]
  obtain ⟨fR, -, eR⟩ := hR
  set g := F.num (F.argx t) (F.argv a) / F.den (F.argx t) (F.argv a)
  set G := ratF (B / C) A r
  have eR' : |val G - g| ≤ 17 / 4 / 2 ^ 32 * g := by
    refine eR.trans (mul_le_mul_of_nonneg_right ?_ g0.le)
    simp only [estC]; norm_num
  obtain ⟨r1, r2⟩ := abs_le.1 eR'
  have G0 : 0 < val G := by linarith only [r1, g0]
  have p0 : 0 < val B * val G := mul_pos B0 G0
  have p1 : val B * val G ≤ 2 ^ 60 := by
    have := mul_le_mul (by linarith only [b2, e1, ep] : val B ≤ 2 ^ 21) (by linarith only [r2, g1] : val G ≤ 2 ^ 26) G0.le (by positivity)
    norm_num at this ⊢; linarith only [this]
  obtain ⟨fX, eX⟩ := mul_r fB fR (by rw [abs_of_pos p0]; exact p1.trans big)
  refine ⟨fX, ?_⟩
  rw [abs_of_pos p0] at eX
  set y := (a + 1) * t
  have y0 : 0 < y := by linarith only [w2, B0]
  have yg : 0 < y * g := mul_pos y0 g0
  have z1 : |val B * val G - y * g| ≤ (17 / 4 / 2 ^ 32 + 1 / 2 ^ 40) * (y * g) := by
    have m1 : |val B - y| ≤ 1 / 2 ^ 47 * y := by rw [abs_sub_comm]; linarith only [w1, w2, B0]
    have m3 : val B * val G - y * g = (val B - y) * val G + y * (val G - g) := by ring
    have m4 := abs_add_le ((val B - y) * val G) (y * (val G - g))
    rw [abs_mul, abs_mul, abs_of_pos G0, abs_of_pos y0] at m4
    have m5 := mul_le_mul_of_nonneg_right m1 G0.le
    have m6 := mul_le_mul_of_nonneg_left eR' y0.le
    have m7 := mul_le_mul_of_nonneg_left r2 y0.le
    rw [m3]; linarith only [m4, m5, m6, m7, yg]
  have z2 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 40 * (y * g) := by
    have m1 : e / 2 ≤ y := by linarith only [w2, b1, ep]
    have m2 := mul_le_mul m1 g2 (by positivity) y0.le
    have m3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 66 * e := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left e0 (by positivity))
      rw [one_div_mul_one_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [m2, m3]
  have z3 := abs_sub_le (val (B * G)) (val B * val G) (y * g)
  obtain ⟨z4, z5⟩ := abs_le.1 z1
  linarith only [z1, z2, z3, eX, z5, yg]

end

end Mathri.Special.GammaIncInv.F32
