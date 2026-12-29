/-
The parts of the binary64 `Y₀`, `Y₁` below 1/2, with FMA (`b`) or without: `M = gK - log x` as a pair (`lgP_spec`), and the
polynomials of `Mathri.Special.BesselJ.F64.NearSer`, `m·A + B` (`polJ_spec`).
-/
module

public import Mathri.Special.BesselJ.F64.NearSer
public import Mathri.Special.BesselK.F64.Near
public import Mathri.Pow.F64.CR.DdMul
import Mathri.Special.BesselK.F64.NearErr
import Mathri.Special.BesselK.F64.NearOps
import Mathri.IR.SL.Sound
import Mathri.Special.F64.NearU
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Tight
import Mathri.F64.TwoSum
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Special.BesselK (gK)
open Mathri.Special.BesselK.F64 (sm)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The words of the coefficients, with what they stand for. -/
def cJA0 : List (ℕ × ℚ) := [(0x3fd0000000000000, ja0 0), (0xbf9c71c71c71c71c, ja0 1), (0x3f5c71c71c71c71c, ja0 2), (0xbf123456789abcdf, ja0 3), (0x3ec02e85c0898b71, ja0 4), (0xbe6522a43f65486a, ja0 5)]
def cJB0 : List (ℕ × ℚ) := [(0x3fd8000000000000, jb0 0), (0xbfaa12f684bda12f, jb0 1), (0x3f6da12f684bda13, jb0 2), (0xbf24c88d634a424b, jb0 3), (0x3ed3d2970bdbb137, jb0 4), (0xbe7b6682a64d5cf7, jb0 5)]
def cJA1 : List (ℕ × ℚ) := [(0xbfe0000000000000, ja1 0), (0x3fb5555555555555, ja1 1), (0xbf7c71c71c71c71c, ja1 2), (0x3f36c16c16c16c17, ja1 3), (0xbee845c8a0ce5129, ja1 4), (0x3e927e4fb7789f5c, ja1 5), (0xbe3522a43f65486a, ja1 6)]
def cJB1 : List (ℕ × ℚ) := [(0xbfe4000000000000, jb1 0), (0x3fc1c71c71c71c72, jb1 1), (0xbf8bda12f684bda1, jb1 2), (0x3f48d76b54932710, jb1 3), (0xbefcb8fa35c0f11c, jb1 4), (0x3ea7509d2f888715, jb1 5), (0xbe4c0f97c848873a, jb1 6)]

/-- Seven coefficients. -/
def e7Ops : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5, c6] {
  s2 := s * s;
  s4 := s2 * s2;
  p0 := fma(c1, s, c0);
  p1 := fma(c3, s, c2);
  p2 := fma(c5, s, c4);
  q0 := fma(p1, s2, p0);
  q1 := fma(c6, s2, p2);
  r := fma(q1, s4, q0); }

def e7OpsN : List SL.Op := sl% [s, c0, c1, c2, c3, c4, c5, c6] {
  s2 := s * s;
  s4 := s2 * s2;
  m0 := c1 * s;
  p0 := m0 + c0;
  m1 := c3 * s;
  p1 := m1 + c2;
  m2 := c5 * s;
  p2 := m2 + c4;
  m3 := p1 * s2;
  q0 := m3 + p0;
  m4 := c6 * s2;
  q1 := m4 + p2;
  m5 := q1 * s4;
  r := m5 + q0; }

/-- Their operations, `A` and `B`. -/
def jOps (b : Bool) : ℕ → List SL.Op
  | 0 => if b then BesselK.F64.e6Ops else BesselK.F64.e6OpsN
  | _ => if b then e7Ops else e7OpsN
def cJA : ℕ → List (ℕ × ℚ)
  | 0 => cJA0
  | _ => cJA1
def cJB : ℕ → List (ℕ × ℚ)
  | 0 => cJB0
  | _ => cJB1

/-- What they stand for. -/
noncomputable def sJA : ℕ → ℝ → ℝ
  | 0 => sm ja0 6
  | _ => sm ja1 7
noncomputable def sJB : ℕ → ℝ → ℝ
  | 0 => sm jb0 6
  | _ => sm jb1 7

/-- `m·A(z) + B(z)`. -/
def polJ (b : Bool) (n : ℕ) (m z : Binary64) : Binary64 := ma b m (kRun (jOps b n) (cJA n) [z]) (kRun (jOps b n) (cJB n) [z])

/-- `G + Gl - log x` as a pair. -/
def lgP (b : Bool) (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let L := lnPair b W x
  let S := -L.1 + d64 BesselK.F64.wGH
  (S, (d64 BesselK.F64.wGH - (S - -L.1)) + (d64 BesselK.F64.wGL - L.2))

/-! ## The polynomials -/

private theorem id6 (b : Bool) (w0 w1 w2 w3 w4 w5 : ℕ) (f : ℕ → ℚ) (x : Binary64) (X : ℝ) :
    kIdeal (if b then BesselK.F64.e6Ops else BesselK.F64.e6OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5)] [x] [X] = sm f 6 X := by
  have h : kIdeal (if b then BesselK.F64.e6Ops else BesselK.F64.e6OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5)] [x] [X] =
      ((f 5 : ℝ) * X + f 4) * (X * X * (X * X)) + (((f 3 : ℝ) * X + f 2) * (X * X) + ((f 1 : ℝ) * X + f 0)) := by cases b <;> rfl
  rw [h]; simp only [sm, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private theorem id7 (b : Bool) (w0 w1 w2 w3 w4 w5 w6 : ℕ) (f : ℕ → ℚ) (x : Binary64) (X : ℝ) :
    kIdeal (if b then e7Ops else e7OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5), (w6, f 6)] [x] [X] = sm f 7 X := by
  have h : kIdeal (if b then e7Ops else e7OpsN) [(w0, f 0), (w1, f 1), (w2, f 2), (w3, f 3), (w4, f 4), (w5, f 5), (w6, f 6)] [x] [X] =
      ((f 6 : ℝ) * (X * X) + ((f 5 : ℝ) * X + f 4)) * (X * X * (X * X)) + (((f 3 : ℝ) * X + f 2) * (X * X) + ((f 1 : ℝ) * X + f 0)) := by cases b <;> rfl
  rw [h]; simp only [sm, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private def avZ : SL.AV := absAV (2 ^ 252) (2 ^ 198)

private theorem ok0 (b : Bool) : kOK (jOps b 0) (cJA 0) (2 ^ 200) [avZ] (2 ^ 203) = true ∧ kOK (jOps b 0) (cJB 0) (2 ^ 200) [avZ] (2 ^ 203) = true := by
  cases b <;> decide +kernel
private theorem ok1 (b : Bool) : kOK (jOps b 1) (cJA 1) (2 ^ 200) [avZ] (2 ^ 204) = true ∧ kOK (jOps b 1) (cJB 1) (2 ^ 200) [avZ] (2 ^ 204) = true := by
  cases b <;> decide +kernel

/-- The errors of the polynomials and of `polJ` in `2^-53`, and the bounds of `A` and `B`. -/
def dJ (n : ℕ) : ℕ := n + 1
def eJ (n : ℕ) : ℕ := 2 * n + 2
def aJ : ℕ → ℚ
  | 0 => 26 / 100
  | _ => 55 / 100
def bJ' : ℕ → ℚ
  | 0 => 40 / 100
  | _ => 70 / 100

private theorem run_ok {ops : List SL.Op} {cs : List (ℕ × ℚ)} {a : SL.AV} {z : Binary64} {Z I : ℝ} {d E : ℕ}
    (h : kOK ops cs (2 ^ 200) [a] E = true) (g : a.Good 1 z Z) (hI : kIdeal ops cs [z] [Z] = I) (hE : E = d * 2 ^ 203) :
    Fin64 (kRun ops cs [z]) ∧ |val (kRun ops cs [z]) - I| ≤ d / 2 ^ 53 := by
  obtain ⟨f, k⟩ := kRun_spec h (xs := [z]) (Xs := [Z]) ⟨g, trivial⟩
  rw [hI, hE] at k
  refine ⟨f, k.trans (le_of_eq ?_)⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 256 = 2 ^ 53 * 2 ^ 203 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]

/-- `z = h²`, `h = x/2`. -/
theorem sq_quarter {x : Binary64} (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val x) (h1 : val x ≤ 1 / 2) :
    let h := x * d64 0x3fe0000000000000
    Fin64 h ∧ val h = val x / 2 ∧ Fin64 (h * h) ∧ |val (h * h) - val x ^ 2 / 4| ≤ val x ^ 2 / 4 / 2 ^ 53 + 1 / 2 ^ 1000 ∧
      |val (h * h) - val x ^ 2 / 4| ≤ 1 / 2 ^ 58 := by
  have x0 : 0 < val x := (two_zpow_pos _).trans_le h0
  obtain ⟨f, v⟩ := half_exact fx (by rwa [abs_of_pos x0]) (by rw [abs_of_pos x0]; exact h1.trans (by norm_num))
  have s1 : val x ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ x0.le h1 2).trans (by norm_num)
  have e : val (x * d64 0x3fe0000000000000) * val (x * d64 0x3fe0000000000000) = val x ^ 2 / 4 := by rw [v]; ring
  have a : |val x ^ 2 / 4| = val x ^ 2 / 4 := abs_of_nonneg (by positivity)
  obtain ⟨g, w, d⟩ := op_mul f f (by rw [e, a]; exact le_trans (by linarith only [s1]) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 1000))
  rw [e, a] at d
  refine ⟨f, v, g, d.trans (le_of_eq (by ring)), ?_⟩
  rw [w, e]
  exact (rn_half (-4) (by norm_num) (by rw [a]; norm_num; linarith only [s1])).trans (by norm_num)

private theorem sm_bnd (f : ℕ → ℚ) (N : ℕ) {c : ℚ} (h : ∑ k ∈ Finset.range N, |f k| * (1 / 16) ^ k ≤ c) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 16) :
    |sm f N s| ≤ c := BesselK.F64.sm_abs f N h0 (by push_cast; exact h1) h

private theorem pol_real {m M A B A' B' w a c d K : ℝ} (M0 : 0 ≤ M) (hm : |m - M| ≤ (M + 1) * (1 + 1 / 50) / 2 ^ 53)
    (hA : |A' - A| ≤ d / 2 ^ 53) (hB : |B' - B| ≤ d / 2 ^ 53) (hA0 : |A| ≤ a) (hB0 : |B| ≤ c) (a1 : a ≤ 1) (d1 : d ≤ 4)
    (hK : 1 / 20 + d + (3 + 1 / 50) * a ≤ K) (hK' : 1 / 20 + d + (1 + 1 / 50) * a + c ≤ K)
    (hw : |w - (m * A' + B')| ≤ |m * A' + B'| / 2 ^ 53 + |m * A'| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + 1 / 2 ^ 998) :
    |w - (M * A + B)| ≤ (M + 1) * K / 2 ^ 53 := by
  have a0 := (abs_nonneg _).trans hA0
  have d0 : 0 ≤ d / 2 ^ 53 := (abs_nonneg _).trans hA
  have ti : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have u1 : |M * (A' - A)| ≤ M * (d / 2 ^ 53) := by rw [abs_mul, abs_of_nonneg M0]; exact mul_le_mul_of_nonneg_left hA M0
  have u2 : |(m - M) * A| ≤ (M + 1) * (1 + 1 / 50) / 2 ^ 53 * a := by rw [abs_mul]; exact mul_le_mul hm hA0 (abs_nonneg _) (by positivity)
  have u3 : |(m - M) * (A' - A)| ≤ (M + 1) * (1 + 1 / 50) / 2 ^ 53 * (4 / 2 ^ 53) := by
    rw [abs_mul]; exact mul_le_mul hm (hA.trans (div_le_div_of_nonneg_right d1 (by positivity))) (abs_nonneg _) (by positivity)
  have t2 : |M * A| ≤ M * a := by rw [abs_mul, abs_of_nonneg M0]; exact mul_le_mul_of_nonneg_left hA0 M0
  have t1 : |m * A' - M * A| ≤ (M + 1) * ((d + (1 + 1 / 50) * a) / 2 ^ 53 + 1 / 2 ^ 70) - d / 2 ^ 53 := by
    rw [show m * A' - M * A = M * (A' - A) + (m - M) * A + (m - M) * (A' - A) by ring]
    have v1 := abs_add_le (M * (A' - A) + (m - M) * A) ((m - M) * (A' - A))
    have v2 := abs_add_le (M * (A' - A)) ((m - M) * A)
    norm_num [-abs_mul] at u1 u2 u3 ⊢; linarith only [u1, u2, u3, v1, v2, M0]
  have t3 := abs_le_of_sub t1
  have t4 := abs_add_le (m * A') B'
  have t5 := abs_le_of_sub hB
  have Ma := mul_le_mul_of_nonneg_left a1 M0
  have Md := mul_le_mul_of_nonneg_left d1 M0
  have Mk := mul_le_mul_of_nonneg_left hK M0
  rw [show w - (M * A + B) = (w - (m * A' + B')) + (m * A' - M * A) + (B' - B) by ring]
  have v1 := abs_add_le (w - (m * A' + B') + (m * A' - M * A)) (B' - B)
  have v2 := abs_add_le (w - (m * A' + B')) (m * A' - M * A)
  generalize (1 : ℝ) / 2 ^ 998 = η at *
  clear u1 u2 u3
  norm_num [-abs_mul] at t1 t3 t5 hw v1 v2 ti hK' hB Mk ⊢
  linarith only [t1, t2, t3, t4, t5, hw, v1, v2, ti, Ma, Md, Mk, M0, hB, hB0, a1, a0, d1, hK']

/-- **`m·A + B`.** -/
theorem polJ_spec (b : Bool) {n : ℕ} (hn : n ≤ 1) {z m : Binary64} {s M : ℝ} (fz : Fin64 z) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 16) (ez : |val z - s| ≤ 1 / 2 ^ 58)
    (fm : Fin64 m) (M0 : 0 ≤ M) (M1 : M ≤ 720) (em : |val m - M| ≤ (M + 1) * (1 + 1 / 50) / 2 ^ 53) :
    Fin64 (polJ b n m z) ∧ |val (polJ b n m z) - (M * sJA n s + sJB n s)| ≤ (M + 1) * eJ n / 2 ^ 53 ∧ |sJA n s| ≤ aJ n ∧ |sJB n s| ≤ bJ' n := by
  have g : avZ.Good 1 z s := absAV_good fz (by rw [abs_of_nonneg h0]; refine h1.trans (le_of_eq ?_); norm_num) (ez.trans (le_of_eq (by norm_num)))
  have k : (Fin64 (kRun (jOps b n) (cJA n) [z]) ∧ |val (kRun (jOps b n) (cJA n) [z]) - sJA n s| ≤ dJ n / 2 ^ 53) ∧
      (Fin64 (kRun (jOps b n) (cJB n) [z]) ∧ |val (kRun (jOps b n) (cJB n) [z]) - sJB n s| ≤ dJ n / 2 ^ 53) ∧ |sJA n s| ≤ aJ n ∧ |sJB n s| ≤ bJ' n := by
    interval_cases n
    · exact ⟨run_ok (ok0 b).1 g (id6 b _ _ _ _ _ _ ja0 z s) (by decide +kernel), run_ok (ok0 b).2 g (id6 b _ _ _ _ _ _ jb0 z s) (by decide +kernel),
        sm_bnd ja0 6 (by decide +kernel) h0 h1, sm_bnd jb0 6 (by decide +kernel) h0 h1⟩
    · exact ⟨run_ok (ok1 b).1 g (id7 b _ _ _ _ _ _ _ ja1 z s) (by decide +kernel), run_ok (ok1 b).2 g (id7 b _ _ _ _ _ _ _ jb1 z s) (by decide +kernel),
        sm_bnd ja1 7 (by decide +kernel) h0 h1, sm_bnd jb1 7 (by decide +kernel) h0 h1⟩
  obtain ⟨⟨fA, eA⟩, ⟨fB, eB⟩, bA, bB⟩ := k
  refine ⟨?_, ?_, bA, bB⟩ <;> unfold polJ <;> generalize kRun (jOps b n) (cJA n) [z] = A' at * <;> generalize kRun (jOps b n) (cJB n) [z] = B' at *
  all_goals
    have q : (aJ n : ℝ) ≤ 1 ∧ (bJ' n : ℝ) ≤ 1 ∧ (dJ n : ℝ) ≤ 4 ∧ (1 : ℝ) / 20 + dJ n + (3 + 1 / 50) * aJ n ≤ eJ n ∧
        (1 : ℝ) / 20 + dJ n + (1 + 1 / 50) * aJ n + bJ' n ≤ eJ n := by interval_cases n <;> simp only [aJ, bJ', dJ, eJ] <;> norm_num
    obtain ⟨q1, q2, q3, q4, q5⟩ := q
    have a1 := abs_le_of_sub eA
    have b1 := abs_le_of_sub eB
    have m1 := abs_le_of_sub em
    rw [abs_of_nonneg M0] at m1
    have b900 : (2000 : ℝ) ≤ 2 ^ 900 := by norm_num
    have a2 : |val A'| ≤ 2 := by norm_num at a1 ⊢; linarith only [a1, bA, q1, q3]
    have b2 : |val B'| ≤ 2 := by norm_num at b1 ⊢; linarith only [b1, bB, q2, q3]
    have m2 : |val m| ≤ 1000 := by norm_num at m1 ⊢; linarith only [m1, M1]
    obtain ⟨f, e⟩ := ma_wide b fm fA fB (by
        rw [abs_mul]; exact (mul_le_mul m2 a2 (abs_nonneg _) (by norm_num)).trans (le_trans (by norm_num) b900))
      (b2.trans (le_trans (by norm_num) b900))
  · exact f
  · exact pol_real M0 em eA eB bA bB q1 q3 q4 q5 e

/-! ## The logarithm -/

private theorem kH : Fin64 (d64 BesselK.F64.wGH) ∧ Fin64 (d64 BesselK.F64.wGL) := ⟨BesselK.F64.gK_near.2.2.2.1, BesselK.F64.gK_near.2.2.2.2.1⟩

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`M` as a pair**, and its rounded value. -/
theorem lgP_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x)
    (h1 : val x ≤ 1 / 2) {M : ℝ} (hM : M = gK - Real.log (val x)) :
    Fin64 (lgP b W x).1 ∧ Fin64 (lgP b W x).2 ∧ |val (lgP b W x).1 + val (lgP b W x).2 - M| ≤ (M + 1) / 2 ^ 60 ∧ |val (lgP b W x).2| ≤ M / 2 ^ 10 ∧
      Fin64 ((lgP b W x).1 + (lgP b W x).2) ∧ |val ((lgP b W x).1 + (lgP b W x).2) - M| ≤ (M + 1) * (1 + 1 / 50) / 2 ^ 53 ∧ 809 / 1000 ≤ M ∧ M ≤ 710 := by
  obtain ⟨g0, g1, gg, fG, fg, gl, G0, G1⟩ := BesselK.F64.gK_near
  have x0 := (two_zpow_pos _).trans_le h0
  obtain ⟨m1, m2, m3, m4⟩ := BesselK.F64.m_size h0 (h1.trans (by norm_num))
  obtain ⟨m5, -⟩ := m_half x0 h1 g0 g1
  rw [m4] at m1 m2
  rw [← hM] at m5
  have ll : 69 / 100 ≤ |Real.log (val x)| := by
    have a := Real.log_le_log x0 h1
    rw [one_div, Real.log_inv] at a
    refine le_trans ?_ (neg_le_abs _); linarith only [a, Mathri.Real.log2_gt]
  have ln : |Real.log (val x)| = -Real.log (val x) := abs_of_nonpos (Real.log_nonpos x0.le (h1.trans (by norm_num)))
  obtain ⟨f1, f2, e, d⟩ := BesselK.F64.lnPair_near b hI fx h0 (le_trans (by norm_num) ll)
  unfold lgP
  dsimp only
  set L := lnPair b W x
  rw [ln] at ll m1 d e
  generalize Real.log (val x) = ℓ at *
  have M2 : M ≤ 710 := by linarith only [m2, hM]
  have k1 := abs_le.1 e; have k2 := abs_le.1 d
  have a1 : |val L.1| ≤ -ℓ * (1 + 1 / 2 ^ 10) := by rw [abs_le]; norm_num at k1 k2 ⊢; constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, ll]
  have a0 : 1 / 2 ≤ |val L.1| := by
    refine le_trans ?_ (neg_le_abs _); norm_num at k1 k2 ⊢; linarith only [k1.2, k2.1, ll]
  have nv : val (-L.1) = -val L.1 := val_neg f1
  obtain ⟨fS, vS, fE, sE⟩ := Mathri.Pow.F64.Dd.f2sum (neg_fin f1) fG (by rw [nv, abs_neg, abs_of_nonneg G0]; linarith only [G1, a0])
    (by rw [nv, abs_neg]; exact le_trans (one_div_le_one_div_of_le (by norm_num) (by norm_num) : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2) a0)
    (by rw [nv, abs_neg]; norm_num at a1 ⊢; linarith only [a1, m2, M2, hM, g0])
  rw [nv] at vS sE
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have big' : (4000 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have eS := rerr (-val L.1 + val (d64 BesselK.F64.wGH))
  rw [← vS] at eS
  set S := -L.1 + d64 BesselK.F64.wGH
  set E := d64 BesselK.F64.wGH - (S - -L.1)
  have k3 := abs_add_le (-val L.1) (val (d64 BesselK.F64.wGH))
  rw [abs_neg, abs_of_nonneg G0] at k3
  have bE : |val E| ≤ 1 / 2 ^ 53 * |-val L.1 + val (d64 BesselK.F64.wGH)| + 1 / 2 ^ 1000 := by
    rw [sE, abs_sub_comm]; exact eS
  have k4 := abs_sub (val (d64 BesselK.F64.wGL)) (val L.2)
  obtain ⟨f3, -, e3⟩ := op_sub fg f2 (k4.trans (by norm_num at gl d ⊢; linarith only [gl, d, m2, big', g0]))
  have e3' := abs_le_of_sub e3
  have k5 := abs_add_le (val E) (val (d64 BesselK.F64.wGL - L.2))
  obtain ⟨f4, -, e4⟩ := op_add fE f3 (k5.trans (by
    norm_num at bE k3 k4 e3' gl d a1 G1 ti ⊢; linarith only [bE, k3, k4, e3', gl, d, a1, G1, m2, big', ti, g0]))
  have e4' := abs_le_of_sub e4
  generalize (1 : ℝ) / 2 ^ 1000 = η at *
  set R := E + (d64 BesselK.F64.wGL - L.2)
  have r1 : |val S + val R - M| ≤ (M + 1) / 2 ^ 60 := by
    rw [show val S + val R - M = (val R - (val E + val (d64 BesselK.F64.wGL - L.2))) +
      (val (d64 BesselK.F64.wGL - L.2) - (val (d64 BesselK.F64.wGL) - val L.2)) + (val (d64 BesselK.F64.wGH) + val (d64 BesselK.F64.wGL) - gK) -
        (val L.1 + val L.2 - ℓ) by linear_combination sE - hM]
    have b1 := abs_le.1 e4; have b2 := abs_le.1 e3; have b3 := abs_le.1 gg; have b4 := abs_le.1 e
    rw [abs_le]
    norm_num at b1 b2 b3 b4 bE k3 k4 k5 e3' gl d a1 G1 ti ⊢
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, bE, k3, k4, k5, e3', gl, d, a1, G1, ti, hM, g0, m5]
  have r2 : |val R| ≤ M / 2 ^ 10 := by
    norm_num at e4' bE k3 k4 k5 e3' gl d a1 G1 ti ⊢
    linarith only [e4', bE, k3, k4, k5, e3', gl, d, a1, G1, ti, hM, g0, m5]
  have r1' := abs_le_of_sub r1
  rw [abs_of_nonneg (by linarith only [m5] : 0 ≤ M)] at r1'
  obtain ⟨f5, -, e5⟩ := op_add fS f4 (r1'.trans (by norm_num; linarith only [M2, big']))
  refine ⟨fS, f4, r1, r2, f5, ?_, m5, M2⟩
  rw [show val (S + R) - M = (val (S + R) - (val S + val R)) + (val S + val R - M) by ring]
  refine (abs_add_le _ _).trans ?_
  norm_num at e5 r1 r1' ti ⊢; linarith only [e5, r1, r1', ti, m5]

end Mathri.Special.BesselJ.F64
