/-
The rounding errors of the exponent of `etaK` (`Mathri.Special.BesselN.F64.ExpFn`): `η = n·log X - r` as a pair, within `4.03·10⁻³·(η + r)` units of `2^-53`
(`et_ok`).
-/
module

public import Mathri.Special.BesselN.F64.ExpRel
public import Mathri.Special.BesselN.F64.PairErr
public import Mathri.Special.F64.LnPair
import Mathri.Special.RelEntr.F64.LnAll
import Mathri.F64.TwoSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- `η` from `n`, `r`, `X` and the pair of its logarithm. -/
def etV (b : Bool) (n : Binary64) (r X l : Binary64 × Binary64) : Binary64 × Binary64 :=
  let c := l.2 + X.2 / X.1
  let p := prdD b l.1 n
  let e := t2s p.1 (-r.1)
  nrmD (e.1, e.2 + (p.2 + c * n - r.2))

private theorem ng {a M : ℝ} (h : |a| ≤ M) : |-a| ≤ M := by rwa [abs_neg]

/-- The logarithm of a pair by that of its head. -/
private theorem log_pair {h l X : ℝ} (h0 : 0 < h) (X0 : 0 < X) (hl : |l| ≤ h / 2 ^ 52) (he : |h + l - X| ≤ X / 2 ^ 93) : |Real.log h + l / h - Real.log X| ≤ 1 / 2 ^ 91 := by
  have y : |l / h| ≤ 1 / 2 ^ 52 := by rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact hl.trans (le_of_eq (by ring))
  have y' := abs_le.1 y
  have e' := abs_le.1 he
  have s0 : 0 < h + l := by linarith only [e'.1, X0]
  have p0 : 0 < 1 + l / h := by linarith only [y'.1]
  have lx : ∀ {z : ℝ}, 0 < z → 1 - 1 / z ≤ Real.log z ∧ Real.log z ≤ z - 1 := fun {z} hz => by
    refine ⟨?_, Real.log_le_sub_one_of_pos hz⟩
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hz)
    rw [one_div, Real.log_inv] at this; rw [one_div]; linarith only [this]
  have a := lx p0
  have q0 : 0 < (h + l) / X := div_pos s0 X0
  have c := lx q0
  have e1 : Real.log (h + l) = Real.log h + Real.log (1 + l / h) := by rw [← Real.log_mul h0.ne' p0.ne']; congr 1; field_simp
  rw [Real.log_div s0.ne' X0.ne', e1] at c
  -- `log(1 + y)` against `y`
  have b1 : l / h - 1 / 2 ^ 103 ≤ 1 - 1 / (1 + l / h) := by
    rw [show 1 - 1 / (1 + l / h) = l / h / (1 + l / h) by field_simp; ring, le_div_iff₀ p0]
    have s : (l / h) ^ 2 ≤ (1 / 2 ^ 52) ^ 2 := sq_le_sq' (by linarith only [y'.1]) y'.2
    norm_num at s y' ⊢
    linarith only [s, y'.1, y'.2]
  -- the sum against `X`
  have b2 : (h + l) / X - 1 ≤ 1 / 2 ^ 93 := by rw [sub_le_iff_le_add, div_le_iff₀ X0]; linarith only [e'.2]
  have b3 : -(1 / 2 ^ 92) ≤ 1 - 1 / ((h + l) / X) := by
    rw [one_div_div, neg_le_sub_iff_le_add, div_le_iff₀ s0]; linarith only [e'.1, X0]
  rw [abs_le]; constructor <;> linarith only [a.1, a.2, b1, b2, b3, c.1, c.2, (by norm_num : (1 : ℝ) / 2 ^ 103 + 1 / 2 ^ 92 ≤ 1 / 2 ^ 91), (by norm_num : (1 : ℝ) / 2 ^ 93 ≤ 1 / 2 ^ 91)]

/-- The sums, in units of `ε = 2^-53`; `P = n·log X = η + r`. -/
private theorem eta_real {N Λ lam r P y l h c0 c cn p1 p2 r1 r2 s1 s2 e1 e2 s3 ε τ : ℝ} (hε : ε = 1 / 2 ^ 53) (N1 : 1 ≤ N) (N0 : N ≤ 2 ^ 31) (hP : P = N * Λ) (P1 : 1 ≤ P) (NP' : N ≤ 2 ^ 14 * P)
    (rP : r ≤ P) (τε : τ ≤ ε / 2 ^ 80) (hy : |y| ≤ 101 / 100 * ε) (hlam : |lam + y - Λ| ≤ ε / 2 ^ 38) (lam0 : 0 ≤ lam)
    (h1 : |h + l - lam| ≤ 118 / 2 ^ 16 * ε * lam) (h2 : |l| ≤ 3 / 2 ^ 13 * lam) (h3 : |c0 - y| ≤ ε * |y| + τ) (h4 : |c - (l + c0)| ≤ ε * |l + c0| + τ)
    (h5 : |cn - c * N| ≤ ε * |c * N| + τ) (h6 : |p1 + p2 - h * N| ≤ τ) (h7 : |p2| ≤ 1002 / 1000 * ε * P) (hr : |r1 + r2 - r| ≤ ε / 2 ^ 40 * r) (hr2 : |r2| ≤ 101 / 100 * ε * r)
    (h8 : |s1 - (p2 + cn)| ≤ ε * |p2 + cn| + τ) (h9 : |s2 - (s1 - r2)| ≤ ε * |s1 - r2| + τ) (h10 : e1 + e2 = p1 - r1) (h11 : |e2| ≤ 5 * ε * P)
    (h12 : |s3 - (e2 + s2)| ≤ ε * |e2 + s2| + τ) : |s3| ≤ 304 / 100 / 2 ^ 13 * P ∧ |e1 + s3 - (P - r)| ≤ 365 / 100000 * ε * P := by
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 / 2 ^ 53 := hε.le
  have εN : ε * N ≤ P / 2 ^ 22 := by rw [hε]; linarith only [N0, P1]
  have τ1 : τ ≤ ε * P / 2 ^ 80 := by have := mul_le_mul_of_nonneg_left P1 ε0.le; linarith only [this, τε]
  have εP : ε * P ≤ P / 2 ^ 53 := by rw [hε]; linarith only
  have εP0 : 0 < ε * P := mul_pos ε0 (by linarith only [P1])
  have NP : 0 < N := by linarith only [N1]
  -- the logarithm of the head
  have q := abs_le.1 hlam
  have y' := abs_le.1 hy
  have lamN : N * lam ≤ P * (1 + 1 / 2 ^ 20) := by
    have := mul_le_mul_of_nonneg_left (by linarith only [q.2, y'.1, ε0] : lam ≤ Λ + 102 / 100 * ε) NP.le
    rw [mul_add, ← hP] at this; linarith only [this, εN, P1]
  have lamN0 : 0 ≤ N * lam := mul_nonneg NP.le lam0
  have mN : ∀ {z e : ℝ}, |z| ≤ e → |N * z| ≤ N * e := fun h => by rw [abs_mul, abs_of_pos NP]; exact mul_le_mul_of_nonneg_left h NP.le
  -- the products by `n`
  have a1 := mN h1
  have a2 := mN h2
  have ay := mN hy
  have eP : ε * P = P / 2 ^ 53 := by rw [hε]; ring
  have a3 : |N * (c0 - y)| ≤ ε * P / 2 ^ 20 := by
    have b : |c0 - y| ≤ 2 * ε * (1 / 2 ^ 53) + τ := h3.trans (by have := mul_le_mul_of_nonneg_left (hy.trans (by linarith only [ε1] : _ ≤ 2 * (1 / (2 : ℝ) ^ 53))) ε0.le; linarith only [this])
    refine (mN b).trans ?_
    have t := mul_le_mul_of_nonneg_left (by linarith only [τε] : τ ≤ ε * (1 / 2 ^ 80)) NP.le
    rw [mul_add, show N * (2 * ε * (1 / 2 ^ 53)) = 2 * (ε * N) / 2 ^ 53 by ring, eP]
    rw [show N * (ε * (1 / 2 ^ 80)) = ε * N / 2 ^ 80 by ring] at t
    linarith only [εN, t, P1]
  have a4 : |N * (l + c0)| ≤ 3003 / 1000 / 2 ^ 13 * P := by
    have := tri3 a2 ay a3
    rw [show N * l + N * y + N * (c0 - y) = N * (l + c0) by ring] at this
    have k : N * (101 / 100 * ε) = 101 / 100 * (ε * N) := by ring
    have k2 : N * (3 / 2 ^ 13 * lam) = 3 / 2 ^ 13 * (N * lam) := by ring
    rw [k, k2] at this
    linarith only [this, εN, lamN, P1, εP]
  have a5 : |N * (c - (l + c0))| ≤ 3004 / 1000 / 2 ^ 13 * (ε * P) := by
    have e : N * (ε * |l + c0| + τ) = ε * |N * (l + c0)| + N * τ := by rw [abs_mul, abs_of_pos NP]; ring
    refine (mN h4).trans ?_
    rw [e]
    have t := mul_le_mul_of_nonneg_left τε NP.le
    have k := mul_le_mul_of_nonneg_left a4 ε0.le
    have s : N * (ε / 2 ^ 80) ≤ ε * P / 2 ^ 40 := by
      have := mul_le_mul_of_nonneg_left (N0.trans (le_mul_of_one_le_right (by positivity) P1)) ε0.le
      linarith only [this, εP0]
    linarith only [t, k, s, εP0]
  have a6 : |c * N| ≤ 3004 / 1000 / 2 ^ 13 * P := by
    have := tri2 a5 a4
    rw [show N * (c - (l + c0)) + N * (l + c0) = c * N by ring] at this
    linarith only [this, εP, P1]
  have b1 := mul_le_mul_of_nonneg_left a6 ε0.le
  have a7 : |p2 + cn| ≤ 3005 / 1000 / 2 ^ 13 * P := by
    have := tri3 h7 h5 a6
    rw [show p2 + (cn - c * N) + c * N = p2 + cn by ring] at this
    linarith only [this, b1, εP, P1, τ1, εP0]
  have b2 := mul_le_mul_of_nonneg_left a7 ε0.le
  have rε := mul_le_mul_of_nonneg_left rP ε0.le
  have a8 : |s1 - r2| ≤ 3006 / 1000 / 2 ^ 13 * P := by
    have := tri3 h8 a7 (ng hr2)
    rw [show s1 - (p2 + cn) + (p2 + cn) + -r2 = s1 - r2 by ring] at this
    linarith only [this, b2, εP, P1, τ1, εP0, rε]
  have b3 := mul_le_mul_of_nonneg_left a8 ε0.le
  have a9 : |e2 + s2| ≤ 3007 / 1000 / 2 ^ 13 * P := by
    have := tri3 h11 h9 a8
    rw [show e2 + (s2 - (s1 - r2)) + (s1 - r2) = e2 + s2 by ring] at this
    linarith only [this, b3, εP, P1, τ1, εP0]
  have b4 := mul_le_mul_of_nonneg_left a9 ε0.le
  constructor
  · have := tri2 h12 a9
    rw [sub_add_cancel] at this
    linarith only [this, b4, εP, P1, τ1, εP0]
  · have t1 := tri3 (tri3 h12 h9 h8) h5 a5
    have t2 := tri3 a1 a3 (mN hlam)
    have t3 := tri2 h6 (ng hr)
    have t4 := tri3 t1 t2 t3
    rw [show s3 - (e2 + s2) + (s2 - (s1 - r2)) + (s1 - (p2 + cn)) + (cn - c * N) + N * (c - (l + c0)) + (N * (h + l - lam) + N * (c0 - y) + N * (lam + y - Λ)) +
      (p1 + p2 - h * N + -(r1 + r2 - r)) = e1 + s3 - (P - r) by rw [hP]; linear_combination -h10] at t4
    have k1 : N * (118 / 2 ^ 16 * ε * lam) = 118 / 2 ^ 16 * (ε * (N * lam)) := by ring
    have k2 := mul_le_mul_of_nonneg_left lamN ε0.le
    have k3 := mul_le_mul_of_nonneg_left NP' ε0.le
    rw [k1] at t4
    linarith only [t4, b1, b2, b3, b4, k2, k3, rε, τ1, εP0]

/-- **The exponent**, `P = n·log X = η + r`. -/
theorem et_ok (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {n : Binary64} {R Z : Binary64 × Binary64} {r X P : ℝ} (fn : Fin64 n) (n1 : 1 ≤ val n) (n0 : val n ≤ 2 ^ 31) (r0 : 0 < r)
    (hR : Pb R r (r * (1 + 1 / 2 ^ 47)) (r * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (r / 2 ^ 96)) (X1 : 1 ≤ X) (X2 : X ≤ 2 ^ 107)
    (hX : Pb Z X (X * (1 + 1 / 2 ^ 51)) (X * (1 / 2 ^ 53 + 1 / 2 ^ 90)) (X / 2 ^ 93)) (hP : P = val n * Real.log X) (P1 : 1 ≤ P) (nP : val n ≤ 2 ^ 14 * P) (rP : r ≤ P) :
    Fin64 (etV b n R Z (lnPair b W Z.1)).1 ∧ Fin64 (etV b n R Z (lnPair b W Z.1)).2 ∧ |val (etV b n R Z (lnPair b W Z.1)).2| ≤ 2 / 2 ^ 53 * P ∧
      |val (etV b n R Z (lnPair b W Z.1)).1 + val (etV b n R Z (lnPair b W Z.1)).2 - (P - r)| ≤ 403 / 100000 / 2 ^ 53 * P := by
  have N : 0 < val n := by linarith only [n1]
  have X0 : 0 < X := by linarith only [X1]
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 299 ∧ (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 299 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 53 / 2 ^ 80 ∧ (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 299 ∧ (1 : ℝ) / 2 ^ 299 ≤ 1 / 2 ^ 200 := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨T1, T2, T3, T4, T5⟩ := T
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 900 ≤ 2 ^ 1000 := by constructor <;> norm_num
  -- the head of `X` and its logarithm
  have zl := hX.l
  have ze := abs_le.1 hX.e
  have zl' := abs_le.1 zl
  have z0 : X * (1 - 1 / 2 ^ 52) ≤ val Z.1 := by linarith only [ze.1, zl'.2, X0]
  have zp : 0 < val Z.1 := lt_of_lt_of_le (mul_pos X0 (by norm_num)) z0
  have hy : |val Z.2 / val Z.1| ≤ 101 / 100 * (1 / 2 ^ 53) := by rw [abs_div, abs_of_pos zp, div_le_iff₀ zp]; linarith only [zl, z0, X0]
  have hl := log_pair zp X0 (zl.trans (by linarith only [z0, X0])) hX.e
  obtain ⟨g1, g2, e1, e2⟩ := RelEntr.F64.lnPair_all b hI hX.fh (le_trans (by norm_num) (z0.trans' (by linarith only [X1] : (1 / 2 : ℝ) ≤ X * (1 - 1 / 2 ^ 52))))
  have y' := abs_le.1 hy
  have hl' := abs_le.1 hl
  have L75 : Real.log X ≤ 75 := by
    have a := Real.log_le_log X0 X2
    rw [Real.log_pow] at a; push_cast at a
    have := Real.log_two_lt_d9
    linarith only [this, a]
  have L0 : 1 / 2 ^ 31 ≤ Real.log X := by
    refine le_of_mul_le_mul_left ?_ N
    rw [← hP]; linarith only [P1, n0]
  have lp : 0 < Real.log (val Z.1) := by linarith only [hl'.1, y'.2, L0]
  rw [abs_of_pos lp] at e1 e2
  have l76 : Real.log (val Z.1) ≤ 76 := by linarith only [hl'.2, y'.1, L75]
  set lam := Real.log (val Z.1)
  have hb : |val (lnPair b W Z.1).1| ≤ 1001 / 1000 * lam := by
    have := tri3 e1 (ng e2) (abs_of_pos lp).le
    rw [show val (lnPair b W Z.1).1 + val (lnPair b W Z.1).2 - lam + -val (lnPair b W Z.1).2 + lam = val (lnPair b W Z.1).1 by ring] at this
    linarith only [this, lp]
  set h := (lnPair b W Z.1).1
  set l := (lnPair b W Z.1).2
  unfold etV
  dsimp only
  have ofz : ∀ {z e : ℝ}, |z| ≤ e → e ≤ 2 ^ 200 → |z| ≤ 2 ^ 1000 := fun h h' => h.trans (h'.trans (big.1.trans big.2))
  have P2 : P ≤ 2 ^ 38 := by rw [hP]; exact (mul_le_mul n0 L75 (by linarith only [L0]) (by norm_num)).trans (by norm_num)
  have τb : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 10 := by linarith only [T1, T5, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 10)]
  -- the operations
  have fd := div_fin hX.fl hX.fh zp.ne' ((ofz hy (by norm_num)).trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have ed := Mathri.F64.rerr (val Z.2 / val Z.1)
  rw [← div_val hX.fh fd] at ed
  have b0 : |val (Z.2 / Z.1)| ≤ 1 := by have := tri2 ed hy; rw [sub_add_cancel] at this; linarith only [this, hy, τb]
  have m1 := tri2 (e2.trans (by linarith only [l76] : _ ≤ (1 : ℝ))) b0
  obtain ⟨fc, -, ec⟩ := op_add g2 fd (ofz m1 (by norm_num))
  have b1 : |val (l + Z.2 / Z.1)| ≤ 4 := by have := tri2 ec m1; rw [sub_add_cancel] at this; linarith only [this, m1, τb]
  have m2 := mul_le' b1 ((abs_of_pos N).le.trans n0)
  obtain ⟨fm, -, em⟩ := op_mul fc fn (ofz m2 (by norm_num))
  have b2 : |val ((l + Z.2 / Z.1) * n)| ≤ 2 ^ 34 := by have := tri2 em m2; rw [sub_add_cancel] at this; linarith only [this, m2, τb]
  have p := prd_err b g1 fn hb (abs_of_pos N).le (by linarith only [l76]) (by linarith only [n0])
  have lN : lam * val n ≤ P * (1 + 1 / 2 ^ 20) := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hl'.2, y'.1] : lam ≤ Real.log X + 1 / 2 ^ 52) N.le
    rw [add_mul, mul_comm (Real.log X), ← hP] at this; linarith only [this, n0, P1]
  have pl := p.l
  have ph := p.h
  have pe := p.e
  have p1f := p.fh
  have p2f := p.fl
  set p1 := (prdD b h n).1
  set p2 := (prdD b h n).2
  have hP2 : |val p2| ≤ 1002 / 1000 * (1 / 2 ^ 53) * P := by linarith only [pl, lN, P1, T5, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100)]
  have hP1 : |val p1| ≤ 11 / 10 * P := by linarith only [ph, lN, P1, τb]
  have m3 := tri2 (hP2.trans (by linarith only [P2] : _ ≤ (1 : ℝ))) b2
  obtain ⟨f1, -, d1⟩ := op_add p2f fm (ofz m3 (by norm_num))
  have b3 : |val (p2 + (l + Z.2 / Z.1) * n)| ≤ 2 ^ 36 := by have := tri2 d1 m3; rw [sub_add_cancel] at this; linarith only [this, m3, τb]
  have r2 := hR.l
  have rh := hR.h
  have m4 := tri2 b3 (ng (r2.trans (by linarith only [rP, P2] : _ ≤ (1 : ℝ)))); rw [← sub_eq_add_neg] at m4
  obtain ⟨f2, -, d2⟩ := op_sub f1 hR.fl (ofz m4 (by norm_num))
  have b4 : |val (p2 + (l + Z.2 / Z.1) * n - R.2)| ≤ 2 ^ 38 := by have := tri2 d2 m4; rw [sub_add_cancel] at this; linarith only [this, m4, τb]
  have fR := neg_fin hR.fh
  have vR := val_neg hR.fh
  have m5 : |val p1 + val (-R.1)| ≤ 3 * P := by rw [vR]; exact (tri2 hP1 (ng rh)).trans (by linarith only [rP, r0])
  obtain ⟨f3, f4, -, d3⟩ := t2s_spec p1f fR (hP1.trans (by linarith only [P2, big.1])) (by rw [vR, abs_neg]; exact rh.trans (by linarith only [rP, P2, big.1, r0]))
  have t := two_err p1f fR (hP1.trans (by linarith only [P2, big.1])) (by rw [vR, abs_neg]; exact rh.trans (by linarith only [rP, P2, big.1, r0])) m5
  have t2 := t.l
  have t1 := t.h
  rw [vR, ← sub_eq_add_neg] at d3
  set E1 := (t2s p1 (-R.1)).1
  set E2 := (t2s p1 (-R.1)).2
  have hE2 : |val E2| ≤ 5 * (1 / 2 ^ 53) * P := by linarith only [t2, P1, T1, T5, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100)]
  have m6 := tri2 (hE2.trans (by linarith only [P2] : _ ≤ (1 : ℝ))) b4
  obtain ⟨f5, -, d5⟩ := op_add f4 f2 (ofz m6 (by norm_num))
  obtain ⟨c1, c2⟩ := eta_real (ε := 1 / 2 ^ 53) (τ := 1 / 2 ^ 299) (y := val Z.2 / val Z.1) rfl n1 n0 hP P1 nP rP T3 hy (hl.trans (by norm_num)) lp.le (e1.trans (by linarith only [lp])) e2
    (ed.trans (add_le_add_right T1 _)) (ec.trans (add_le_add_right T1 _)) (em.trans (add_le_add_right T1 _)) (pe.trans T2) hP2 (hR.e.trans (by linarith only [r0]))
    (r2.trans (by linarith only [r0])) (d1.trans (add_le_add_right T1 _)) (d2.trans (add_le_add_right T1 _)) d3 hE2 (d5.trans (add_le_add_right T1 _))
  have c3 : |val E1 + val (E2 + (p2 + (l + Z.2 / Z.1) * n - R.2))| ≤ P * (1 + 1 / 2 ^ 50) := by
    have := tri2 c2 (show |P - r| ≤ P by rw [abs_of_nonneg (by linarith only [rP])]; linarith only [r0])
    rw [sub_add_cancel] at this; linarith only [this, P1]
  have F := fast_err2 f3 f5 (t1.trans (by linarith only [P2, big.1, τb])) c1 (by linarith only [P2, big.1]) c3
  have F' := F.near c2
  refine ⟨F'.fh, F'.fl, F'.l.trans ?_, F'.e.trans ?_⟩
  · linarith only [P1, T4, T5, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100)]
  · linarith only [P1, T4, T5, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100)]

end Mathri.Special.BesselN.F64
