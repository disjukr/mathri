/-
The FMA-free binary64 `sinh` program of every directed mode (`Mathri.Sinh.shaNfF`) on every finite `x`
(`shaNf_spec`): faithful below the overflow threshold, `±∞` above. The paths are those of the program
with FMA (`Mathri.Sinh.sha_spec`) on `exp`'s kernel without FMA; no TMD axiom is used.
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.SinhFn
import Mathri.Sinh.F64.AnyMode.NoFma.Huge
import Mathri.Sinh.F64.AnyMode.NoFma.SmallReal
import Mathri.Sinh.F64.AnyMode.SinhPath
import Mathri.Sinh.F64.AnyMode.CoshSpec
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Sinh.F64.AnyMode.SinhErr
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Real.Sinh
import Mathri.Real.Exp
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (acKerNf acKerNf_spec wExpAny)

set_option exponentiation.threshold 2000

/-- The kernel without FMA, as `chaKer`. -/
theorem chaKerNf (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 708) :
    ∃ ie : ℤ, ((acKerNf m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (acKerNf m x).1 ∧ Fin64 (acKerNf m x).2.1 ∧
      1 ≤ val (acKerNf m x).1 ∧ val (acKerNf m x).1 ≤ 2 ∧
      |val (acKerNf m x).2.1| ≤ val (acKerNf m x).1 / 2 ^ 12 ∧
      |val (acKerNf m x).1 + val (acKerNf m x).2.1 - Real.exp (val x) * 2 ^ (-ie)| ≤
        13 * val (acKerNf m x).1 / 2 ^ 65 := by
  obtain ⟨ie, -, -, a3, a4, a5, a6, a7, a8, a9⟩ := acKerNf_spec m hx hxa
  refine ⟨ie, a3, a4, a5, a6, a7, a8, ?_⟩
  have e : (2 : ℝ) ^ (val x / Real.log 2 - ie) = Real.exp (val x) * 2 ^ (-ie) := by
    rw [Real.rpow_sub (by norm_num), ← Mathri.Real.exp_eq_two_rpow, Real.rpow_intCast, zpow_neg,
      div_eq_mul_inv]
  rwa [e] at a9

/-- A product and a sum within `2^-51` of the exact value, for a product small beside the addend. -/
private theorem two_rnd {x y c p q : ℝ} (hp : |p - x * y| ≤ 2 * u * |x * y| + 2 * η)
    (hq : |q - (p + c)| ≤ 2 * u * |p + c| + 2 * η) (hs : |x * y| ≤ |c| / 4) :
    |q - (x * y + c)| ≤ 1 / 2251799813685248 * |x * y + c| + 1 / 2 ^ 199 := by
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  rw [hu] at hp hq
  have h0 := abs_nonneg (x * y)
  have h1 : |c| - |x * y| ≤ |x * y + c| := by
    have := abs_sub_abs_le_abs_add c (x * y)
    rwa [add_comm c] at this
  have h2 : |p + c| ≤ |x * y + c| + |p - x * y| := by
    have := abs_add_le (x * y + c) (p - x * y)
    rwa [show x * y + c + (p - x * y) = p + c by ring] at this
  have h3 : |q - (x * y + c)| ≤ |q - (p + c)| + |p - x * y| := by
    have := abs_add_le (q - (p + c)) (p - x * y)
    rwa [show q - (p + c) + (p - x * y) = q - (x * y + c) by ring] at this
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have t' : 8 * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 199 := by norm_num
  have t2 : 2 * (1 / 2 ^ 53 : ℝ) = 1 / 4503599627370496 := by norm_num
  have t3 : (1 : ℝ) / 2251799813685248 = 2 * (1 / 4503599627370496) := by norm_num
  rw [t2] at hp hq
  rw [t3]
  have hp' : |p - x * y| ≤ 1 / 4503599627370496 * |x * y| + 2 * (1 / 2 ^ 300) := by
    linarith only [hp, hη, t]
  have hxy : |x * y| ≤ |x * y + c| / 3 := by linarith only [h1, hs]
  have hpx : |p - x * y| ≤ 1 / 4503599627370496 * (|x * y + c| / 3) + 2 * (1 / 2 ^ 300) :=
    hp'.trans (by linarith only [hxy])
  have hz := abs_nonneg (x * y + c)
  have hpc : |p + c| ≤ |x * y + c| * (101 / 100) + 2 * (1 / 2 ^ 300) := by
    linarith only [h2, hpx, hz]
  have hq' : |q - (p + c)| ≤
      1 / 4503599627370496 * (|x * y + c| * (101 / 100) + 2 * (1 / 2 ^ 300)) +
        2 * (1 / 2 ^ 300) := by
    have := mul_le_mul_of_nonneg_left hpc (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hq, this, hη, t]
  have t4 : (0 : ℝ) ≤ 1 / 2 ^ 300 := by positivity
  linarith only [h3, hq', hpx, t', hz, t4]

/-- A product by `2^k`, `-100 ≤ k ≤ 2`, of a small number is exact when it is not tiny. -/
theorem mul_pow2_exact (m : Mode) {y D : Binary64} {k : ℤ} (_hk : -100 ≤ k) (fy : Fin64 y)
    (fD : Fin64 D) (vD : val D = 2 ^ k) (hy : |val y| ≤ 1) (hk1 : k ≤ 2)
    (h : 1 / 2 ^ 900 ≤ |val y * 2 ^ k|) : val (ExecFloat.Binary.mul y D m) = val y * 2 ^ k := by
  obtain ⟨M, E, hv, hM, hE⟩ := onGrid_val fy
  have hEk : -1074 ≤ E + k := by
    by_contra c
    have h1 : |val y * 2 ^ k| ≤ 2 ^ (53 : ℤ) * 2 ^ (E + k) := by
      rw [hv, mul_assoc, ← zpow_add₀ (by norm_num), abs_mul,
        abs_of_pos (two_zpow_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
      rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) by norm_num, ← Int.cast_abs]
      exact Int.cast_le.2 hM.le
    have h2 : (2 : ℝ) ^ (53 : ℤ) * 2 ^ (E + k) ≤ 2 ^ (-1000 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (-1000 : ℤ) < 1 / 2 ^ 900 := by
      rw [show (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) by norm_num]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    exact absurd (h.trans (h1.trans h2)) (not_le.2 h3)
  have big : |val y * val D| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, vD, abs_of_pos (two_zpow_pos _)]
    refine (mul_le_mul hy (zpow_le_zpow_right₀ (by norm_num) hk1) (two_zpow_pos _).le
      (by norm_num)).trans ?_
    rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨-, v⟩ := mulM_exact m fy fD big (by
    rw [vD]
    exact ⟨M, E + k, by rw [hv, zpow_add₀ (by norm_num), mul_assoc], hM, hEk⟩)
  rw [v, vD]

/-- `fl + q` for `q` the product `-fl2·2^k` in the mode: within `2^-52` of `-fl2·2^k + fl`. -/
theorem addmul_pow2 (_m : Mode) {f q fl fl2 : Binary64} {k : ℤ} (_h0k : -100 ≤ k)
    (_hk1 : k ≤ 2) (_ffl2 : Fin64 fl2) (_fq : Fin64 q)
    (ep : |val q - -val fl2 * 2 ^ k| ≤ 2 * u * |-val fl2 * 2 ^ k| + 2 * η)
    (ex : 1 / 2 ^ 900 ≤ |val fl2 * 2 ^ k| → val q = -val fl2 * 2 ^ k)
    (ef : |val f - (val q + val fl)| ≤ 2 * u * |val q + val fl| + 2 * η) :
    |val f - (-val fl2 * 2 ^ k + val fl)| ≤
      1 / 4503599627370496 * |-val fl2 * 2 ^ k + val fl| + 1 / 2 ^ 199 := by
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
  have t2 : 2 * (1 / 2 ^ 53 : ℝ) = 1 / 4503599627370496 := by norm_num
  rw [hu, t2] at ef ep
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 := by norm_num
  have t' : 8 * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 199 := by norm_num
  have t4 : (0 : ℝ) ≤ 1 / 2 ^ 300 := by positivity
  by_cases h : 1 / 2 ^ 900 ≤ |val fl2 * 2 ^ k|
  · rw [ex h] at ef
    refine ef.trans ?_
    linarith only [hη, t, t', t4]
  · have h' : |-val fl2 * 2 ^ k| ≤ 1 / 2 ^ 900 := by
      rw [neg_mul, abs_neg]; exact (not_le.1 h).le
    have t5 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 300 := by norm_num
    have hq : |val q - -val fl2 * 2 ^ k| ≤ 3 * (1 / 2 ^ 300) := by
      have := mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
      linarith only [ep, this, hη, t, t5, t4]
    have h2 : |val q + val fl| ≤ |-val fl2 * 2 ^ k + val fl| + 3 * (1 / 2 ^ 300) := by
      have := abs_add_le (-val fl2 * 2 ^ k + val fl) (val q - -val fl2 * 2 ^ k)
      rw [show -val fl2 * 2 ^ k + val fl + (val q - -val fl2 * 2 ^ k) = val q + val fl by
        ring] at this
      linarith only [this, hq]
    have h3 : |val f - (-val fl2 * 2 ^ k + val fl)| ≤
        |val f - (val q + val fl)| + |val q - -val fl2 * 2 ^ k| := by
      have := abs_add_le (val f - (val q + val fl)) (val q - -val fl2 * 2 ^ k)
      rwa [show val f - (val q + val fl) + (val q - -val fl2 * 2 ^ k) =
        val f - (-val fl2 * 2 ^ k + val fl) by ring] at this
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have t6 : (1 : ℝ) / 4503599627370496 * (3 * (1 / 2 ^ 300)) ≤ 1 / 2 ^ 300 := by norm_num
    linarith only [h3, ef, this, hq, hη, t, t', t4, t6]

private theorem s3_spec : Fin64 (d64 wS3d) ∧ val (d64 wS3d) = 6004799503160661 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS3d) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem s5_spec : Fin64 (d64 wS5d) ∧ val (d64 wS5d) = 4803839602528529 / 2 ^ 59 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS5d) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem s7_spec : Fin64 (d64 wS7d) ∧ val (d64 wS7d) = 3660068268593165 / 2 ^ 64 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS7d) (q := 3660068268593165 / 2 ^ 64) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem s9_spec : Fin64 (d64 wS9d) ∧ val (d64 wS9d) = 1626697008263629 / 2 ^ 69 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS9d) (q := 1626697008263629 / 2 ^ 69) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wordAbs_t3 : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num

/-- `(e^a·2^-ie - e^-a·2^-ie)·2^(ie - 1) = sinh a`. -/
private theorem sinh_scale (t : ℝ) (ie : ℤ) :
    (Real.exp t * 2 ^ (-ie) - Real.exp (-t) * 2 ^ (-ie)) * 2 ^ (ie - 1) = Real.sinh t := by
  rw [Real.sinh_eq, ← sub_mul, mul_assoc, ← zpow_add₀ (by norm_num),
    show -ie + (ie - 1) = (-1 : ℤ) by ring, zpow_neg_one]
  ring

/-- Below `2^-26`, `a` is within an ulp of `sinh a`. -/
private theorem sinh_tiny' {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 26) :
    |a - Real.sinh a| ≤ ulp (Real.sinh a) := by
  have hs := Real.self_le_sinh_iff.2 h0
  have ht := abs_le.1 (Mathri.Real.sinh_taylor9 h0 (h1.trans (by norm_num)))
  have h2 : a ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ h0 h1 2; norm_num at this ⊢; linarith only [this]
  have h3 : a ^ 3 ≤ a / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left h2 h0
    rw [show a ^ 3 = a * a ^ 2 by ring]; linarith only [this]
  have hk : ∀ n : ℕ, a ^ (n + 2) ≤ a ^ n := fun n => by
    have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1))
      (pow_nonneg h0 n)
    rw [show a ^ (n + 2) = a ^ n * a ^ 2 by ring]; linarith only [this]
  have h5 := hk 3
  have h7 := hk 5
  have h9 := hk 7
  have h11 := hk 9
  have h30 : 0 ≤ a ^ 3 := by positivity
  have hu := ulp_ge (Real.sinh a)
  rw [abs_of_nonneg (h0.trans hs), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_of_nonpos (by linarith only [hs])]
  norm_num at h5 h7 h9 h11
  linarith only [ht.2, h3, h5, h7, h9, h11, hu, hs, h30]

/-- An odd function's bound at `|v|` gives it at `v`, with the sign put back. -/
private theorem sinh_odd' {v r : ℝ} (h : |r - Real.sinh (|v|)| ≤ ulp (Real.sinh (|v|))) :
    (0 ≤ v → |r - Real.sinh v| ≤ ulp (Real.sinh v)) ∧
      (v ≤ 0 → |-r - Real.sinh v| ≤ ulp (Real.sinh v)) := by
  refine ⟨fun hv => by rwa [abs_of_nonneg hv] at h, fun hv => ?_⟩
  rw [abs_of_nonpos hv, Real.sinh_neg, ulp_neg] at h
  rwa [show -r - Real.sinh v = -(r - -Real.sinh v) by ring, abs_neg]

/-! ## The paths -/

private theorem tinyNf {x : Binary64} (hxa : |val x| ≤ 1 / 2 ^ 26) :
    |val x - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  have h := sinh_tiny' (abs_nonneg (val x)) hxa
  rcases le_total 0 (val x) with h0 | h0
  · exact (sinh_odd' (r := |val x|) h).1 h0 |>.trans_eq' (by rw [abs_of_nonneg h0])
  · have := (sinh_odd' (r := |val x|) h).2 h0
    rwa [abs_of_nonpos h0, neg_neg] at this

set_option maxHeartbeats 1000000 in
/-- The low part of the small path: its distance from `sinh a - a`, to the faithful bound and, below
`1/16`, to `2^-57`. -/
theorem shaSmallNf_low (m : Mode) {a : Binary64}
    (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a) (h2 : val a ≤ 1 / 8) {l : Binary64}
    (hl : l = (ExecFloat.Binary.mul a (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
        (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
          (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m) (d64 wS9d) m)
            (d64 wS7d) m) m) (d64 wS5d) m) m) (d64 wS3d) m) m) m)) :
    Fin64 l ∧
      (|val a + val l - Real.sinh (val a)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.sinh (val a)| ∧
        |val l| ≤ |val a| / 4) ∧
      (val a ≤ 1 / 16 →
        |val a + val l - Real.sinh (val a)| ≤ val a / 2 ^ 57 ∧ |val l| ≤ val a / 2 ^ 9) ∧
      (val a ≤ 1 / 16 → |val a + val l - Real.sinh (val a)| ≤
        val a * (val a * val a) / 2 ^ 49 + val a / 2 ^ 65) := by
  obtain ⟨f3, v3⟩ := s3_spec
  obtain ⟨f5, v5⟩ := s5_spec
  obtain ⟨f7, v7⟩ := s7_spec
  obtain ⟨f9, v9⟩ := s9_spec
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have ha1 : |val a| ≤ 1 := by rw [abs_of_pos ha0]; linarith only [h2]
  have b3 : |val (d64 wS3d)| ≤ 1 := by rw [v3]; norm_num
  have b5 : |val (d64 wS5d)| ≤ 1 := by rw [v5]; norm_num
  have b7 : |val (d64 wS7d)| ≤ 1 := by rw [v7]; norm_num
  have b9 : |val (d64 wS9d)| ≤ 1 := by rw [v9]; norm_num
  obtain ⟨gs, es, bs⟩ := rm_mul m ha ha ha1 ha1 (by norm_num)
  have bs' : |val (ExecFloat.Binary.mul a a m)| ≤ 3 := bs.trans (by norm_num)
  have bsm : |val (ExecFloat.Binary.mul a a m)| ≤ 1 / 32 := by
    have h1 := abs_le_of_sub (weakM es)
    have h2 : |val a * val a| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_pos ha0]
      exact (mul_le_mul h2 h2 ha0.le (by norm_num)).trans (by norm_num)
    refine h1.trans (le_trans (add_le_add h2 (add_le_add (mul_le_mul_of_nonneg_left h2
      (by norm_num)) le_rfl)) (by norm_num))
  obtain ⟨p3, f3p, b3p⟩ := rm_mul m gs f9 bs' b9 (by norm_num)
  obtain ⟨g3, a3, c3⟩ := rm_add m p3 f7 (b3p.trans (by norm_num : 2 * (3 * 1) + 1 ≤ (7 : ℝ))) b7
    (by norm_num)
  have e3 := two_rnd (x := val (ExecFloat.Binary.mul a a m)) f3p a3 (by
    rw [abs_mul, v9, v7]
    have h9 : |val (ExecFloat.Binary.mul a a m)| * |(1626697008263629 : ℝ) / 2 ^ 69| ≤
        1 / 32 * |(1626697008263629 : ℝ) / 2 ^ 69| := mul_le_mul_of_nonneg_right bsm (abs_nonneg _)
    refine h9.trans ?_
    norm_num)
  obtain ⟨p2, f2p, b2p⟩ := rm_mul m gs g3 bs'
    (c3.trans (by norm_num : 2 * (7 + 1) + 1 ≤ (17 : ℝ))) (by norm_num)
  obtain ⟨g2, a2, c2⟩ := rm_add m p2 f5 (b2p.trans (by norm_num : 2 * (3 * 17) + 1 ≤ (103 : ℝ))) b5
    (by norm_num)
  have bq3 : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
      (d64 wS9d) m) (d64 wS7d) m)| ≤ 1 / 2 ^ 11 := by
    have h1 := abs_le_of_sub e3
    have h2 : |val (ExecFloat.Binary.mul a a m) * val (d64 wS9d) + val (d64 wS7d)| ≤ 1 / 2 ^ 16 +
        1 / 2 ^ 12 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [v7]; norm_num))
      rw [abs_mul, v9]
      refine (mul_le_mul_of_nonneg_right bs' (abs_nonneg _)).trans ?_
      norm_num
    refine h1.trans ?_
    have : (1 / 2 ^ 16 + 1 / 2 ^ 12 : ℝ) + (1 / 2251799813685248 * (1 / 2 ^ 16 + 1 / 2 ^ 12) +
        1 / 2 ^ 199) ≤ 1 / 2 ^ 11 := by norm_num
    refine le_trans (add_le_add h2 (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
      le_rfl)) this
  have e2 := two_rnd (x := val (ExecFloat.Binary.mul a a m)) f2p a2 (by
    rw [abs_mul]
    refine (mul_le_mul bsm bq3 (abs_nonneg _) (by norm_num)).trans ?_
    rw [v5]; norm_num)
  obtain ⟨p1, f1p, b1p⟩ := rm_mul m gs g2 bs'
    (c2.trans (by norm_num : 2 * (103 + 1) + 1 ≤ (209 : ℝ))) (by norm_num)
  obtain ⟨gq, a1, cq⟩ := rm_add m p1 f3 (b1p.trans (by norm_num : 2 * (3 * 209) + 1 ≤ (1255 : ℝ))) b3
    (by norm_num)
  have bq2 : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m) (d64 wS9d) m)
        (d64 wS7d) m) m) (d64 wS5d) m)| ≤ 1 / 2 ^ 6 := by
    have h1 := abs_le_of_sub e2
    have h2 : |val (ExecFloat.Binary.mul a a m) * val (ExecFloat.Binary.add (ExecFloat.Binary.mul
        (ExecFloat.Binary.mul a a m) (d64 wS9d) m) (d64 wS7d) m) + val (d64 wS5d)| ≤
        1 / 2 ^ 7 + 1 / 2 ^ 10 + 3 / 2 ^ 11 := by
      rw [add_comm]
      refine (abs_add_le _ _).trans (add_le_add (by rw [v5]; norm_num) ?_)
      rw [abs_mul]
      exact (mul_le_mul bs' bq3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    refine h1.trans ?_
    refine le_trans (add_le_add h2 (add_le_add (mul_le_mul_of_nonneg_left h2
      (by norm_num : (0 : ℝ) ≤ 1 / 2251799813685248)) le_rfl)) (by norm_num)
  have eq := two_rnd (x := val (ExecFloat.Binary.mul a a m)) f1p a1 (by
    rw [abs_mul]
    refine (mul_le_mul bsm bq2 (abs_nonneg _) (by norm_num)).trans ?_
    rw [v3]; norm_num)
  obtain ⟨gt, et, ct⟩ := rm_mul m gs gq bs'
    (cq.trans (by norm_num : 2 * (1255 + 1) + 1 ≤ (2513 : ℝ))) (by norm_num)
  obtain ⟨gl, el, -⟩ := rm_mul m ha gt ha1
    (ct.trans (by norm_num : 2 * (3 * 2513) + 1 ≤ (15079 : ℝ))) (by norm_num)
  have hC3 : |val (d64 wS3d) - 1 / 6| ≤ 1 / 2 ^ 56 := by rw [v3]; norm_num
  have hC5 : |val (d64 wS5d) - 1 / 120| ≤ 1 / 2 ^ 62 := by rw [v5]; norm_num
  have hC7 : |val (d64 wS7d) - 1 / 5040| ≤ 1 / 2 ^ 72 := by rw [v7]; norm_num
  have hC9 : |val (d64 wS9d) - 1 / 362880| ≤ 1 / 2 ^ 72 := by rw [v9]; norm_num
  subst hl
  exact ⟨gl, shaSmallNf_real h1 h2 hC3 hC5 hC7 hC9 (weakM es) e3 e2 eq (weakM et) (weakM el),
    fun h => shaSmallNf_cr_real h1 h hC3 hC5 hC7 hC9 (weakM es) e3 e2 eq (weakM et) (weakM el),
    fun h => shaSmallNf_fine_real h1 h hC3 hC5 hC7 hC9 (weakM es) e3 e2 eq (weakM et) (weakM el)⟩

theorem shaSmallNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64}
    (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a) (h2 : val a ≤ 1 / 8) :
    Fin64 (shaNfSmall m a) ∧ |val (shaNfSmall m a) - Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨gl, ⟨hV, hl⟩, -⟩ := shaSmallNf_low m ha h1 h2 rfl
  have hs0 : val a ≤ Real.sinh (val a) := Real.self_le_sinh_iff.2 ha0.le
  unfold shaNfSmall
  dsimp only
  exact fixDD_faithful hm ha gl (by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h1)
    (by rw [abs_of_pos ha0]; exact h2.trans (by norm_num)) hl
    (by rw [abs_of_pos (by linarith only [hs0, ha0])]; exact le_trans (by norm_num) (h1.trans hs0))
    hV

set_option maxHeartbeats 1000000 in
theorem shaNfBig_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h1 : 22 < val a) (h2 : val a < 700) :
    Fin64 (ExecFloat.Binary.mul (scaleF (fixDD m (acKerNf m a).1 (acKerNf m a).2.1)
      (acKerNf m a).2.2) (d64 wHalfC) m) ∧
    |val (ExecFloat.Binary.mul (scaleF (fixDD m (acKerNf m a).1 (acKerNf m a).2.1)
      (acKerNf m a).2.2) (d64 wHalfC) m) - Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKerNf m ha (by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2])
  generalize acKerNf m a = k at *
  obtain ⟨th, fl, sb⟩ := k
  dsimp only at *
  have hp : (0 : ℝ) < 2 ^ (-ie) := by positivity
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie) with hBd
  have hB0 : 0 ≤ B := by positivity
  have h63 : (2 : ℝ) ^ 63 ≤ Real.exp (2 * val a) := by
    rw [two_pow_exp]; exact Real.exp_le_exp.2 (by push_cast; linarith only [log2_lt', h1])
  have hBA : B ≤ A / 2 ^ 63 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : Real.exp (val a) = Real.exp (-val a) * Real.exp (2 * val a) := by
      rw [← Real.exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left h63 (Real.exp_pos (-val a)).le
    rw [← e] at this
    have := mul_le_mul_of_nonneg_right this hp.le
    rw [hAd, hBd]; linarith only [this]
  obtain ⟨hV, hl4, hpos, hpos3⟩ := shaBig_real t1 t2 hfl hA hB0 hBA
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  have hth : |val th| = val th := abs_of_pos (by linarith only [t1])
  obtain ⟨fy, ey⟩ := fixDD_faithful hm fth ffl (by rw [hth]; exact le_trans (by norm_num) t1)
    (by rw [hth]; exact t2.trans (by norm_num)) hl4
    (by rw [abs_of_pos (by linarith only [hpos])]; exact le_trans (by norm_num) hpos) hV
  obtain ⟨ie1, ie2⟩ := ie_range (by linarith only [h1]) h2.le Ar1 Ar2
  have := chaOut m fy hsc (v := A - B) (by linarith only [hpos]) (by linarith only [hpos3])
    ie1 ie2 ey
  rwa [hAd, hBd, sinh_scale] at this

set_option maxHeartbeats 2000000 in
theorem shaNfMid_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 8 ≤ val a) (h2 : val a ≤ 22) :
    Fin64 (ExecFloat.Binary.mul (scaleF (fixDD m (shaNfMidHL m (acKerNf m a) (acKerNf m (-a))).1
      (shaNfMidHL m (acKerNf m a) (acKerNf m (-a))).2) (acKerNf m a).2.2) (d64 wHalfC) m) ∧
    |val (ExecFloat.Binary.mul (scaleF (fixDD m (shaNfMidHL m (acKerNf m a) (acKerNf m (-a))).1
      (shaNfMidHL m (acKerNf m a) (acKerNf m (-a))).2) (acKerNf m a).2.2) (d64 wHalfC) m) -
      Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have fn := neg_fin ha
  have vn : val (-a) = -val a := val_neg ha
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKerNf m ha (by rw [abs_of_pos ha0]; linarith only [h2])
  obtain ⟨ie2, hsc2, fth2, ffl2, u1, u2, hfl2, hB⟩ :=
    chaKerNf m fn (by rw [vn, abs_neg, abs_of_pos ha0]; linarith only [h2])
  rw [vn] at hB
  generalize acKerNf m a = k at *
  generalize acKerNf m (-a) = k2 at *
  obtain ⟨th, fl, sb⟩ := k
  obtain ⟨th2, fl2, sb2⟩ := k2
  dsimp only at *
  unfold shaNfMidHL
  dsimp only
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie2) with hBd
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  obtain ⟨Br1, Br2⟩ := ker_range u1 u2 hfl2 hB
  obtain ⟨ie1, ie1'⟩ := ie_range ha0.le (by linarith only [h2]) Ar1 Ar2
  have hP : B * 2 ^ (ie2 - ie) = Real.exp (-val a) * 2 ^ (-ie) := by
    rw [hBd, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hPA : Real.exp (-val a) * 2 ^ (-ie) * Real.exp (2 * val a) = A := by
    rw [hAd, mul_comm (Real.exp (-val a)), mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨k1, k2⟩ := chaK_range h2 Ar1 Ar2 Br1 Br2 hP hPA ha0.le
  obtain ⟨fD, vD⟩ := chaD_spec hsc hsc2 (by omega) k2
  set D := chaD sb sb2
  have hD0 : 0 < val D := by rw [vD]; positivity
  have hBD0 : 0 ≤ B * val D := mul_nonneg (by linarith only [Br1]) hD0.le
  have hAB4 : (1 + 1 / 4) * (B * val D) ≤ A := by
    rw [vD, hP, ← hPA]
    have := Real.add_one_le_exp (2 * val a)
    have hq : (0 : ℝ) ≤ Real.exp (-val a) * 2 ^ (-ie) := by positivity
    have := mul_le_mul_of_nonneg_left (show 1 + 1 / 4 ≤ Real.exp (2 * val a) by
      linarith only [this, h1]) hq
    linarith only [this]
  have hAB : (1 + 1 / 2 ^ 10) * (B * val D) ≤ A := by linarith only [hAB4, hBD0]
  have hNth := cha_order t1 u1 hfl hfl2 hA hB hD0 hAB
  have hD2 : val D ≤ 2 := by
    have := mul_le_mul_of_nonneg_right u1 hD0.le; linarith only [this, hNth, t2]
  -- `N = th2·D`, exact
  have hth2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2| :=
    by rw [abs_of_pos (by linarith only [u1])]; exact le_trans (by norm_num) u1
  have hN1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2 * 2 ^ (ie2 - ie)| := by
    rw [abs_of_pos (by positivity)]
    have : (2 : ℝ) ^ (-67 : ℤ) ≤ 2 ^ (ie2 - ie) := zpow_le_zpow_right₀ (by norm_num) k1
    have := mul_le_mul u1 this (by norm_num) (by linarith only [u1])
    exact le_trans (by norm_num) this
  obtain ⟨fN, vN⟩ := mulM_spec m fth2 fD (by
    rw [abs_mul, abs_of_pos (by linarith only [u1]), abs_of_pos hD0]
    exact le_trans (mul_le_mul u2 hD2 hD0.le (by norm_num)) (by norm_num))
  rw [vD, roundAtM_mul_two_zpow m (ie2 - ie) hth2 hN1, roundAtM_of_onGrid m (onGrid_val fth2),
    ← vD] at vN
  set N := ExecFloat.Binary.mul th2 D m
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := by rw [vN]; exact hNth
  -- `h = th - N`
  have bth : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [t1])]; exact t2
  have bN : |val N| ≤ 2 := by rw [abs_of_nonneg hN0]; linarith only [hNle, t2]
  have s4 : |val th - val N| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hNle])]; linarith only [t2, hN0]
  obtain ⟨gh, eh⟩ := subM_err m fth fN (s4.trans (by norm_num))
  obtain ⟨-, vh⟩ := subM_spec m fth fN (s4.trans (by norm_num))
  set h := ExecFloat.Binary.sub th N m
  have eh' := weakM eh
  rw [vN] at eh'
  -- `th - h`, exact
  have hthb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val th| :=
    by rw [abs_of_pos (by linarith only [t1])]; exact le_trans (by norm_num) t1
  have gd : OnGrid (val th - val h) := by
    rw [vh, sub_eq_add_neg (val th) (val N)]
    exact f2s_first_onGrid m (onGrid_val fth) (onGrid_neg (onGrid_val fN))
      (by rw [abs_neg, abs_of_nonneg hN0, abs_of_pos (by linarith only [t1])]; exact hNle) hthb
  have dh : |val h - (val th - val N)| ≤ 1 := by
    have := weakM eh
    linarith only [this, s4]
  have bd : |val th - val h| ≤ 3 := by
    have := abs_le.1 dh
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hN0, hNle, t2]
  obtain ⟨fd, vd⟩ := subM_exact m fth gh (bd.trans (by norm_num)) gd
  set d := ExecFloat.Binary.sub th h m
  -- `e = (th - h) - N`
  have s5 : |val d - val N| ≤ 5 := by
    rw [vd]; exact (abs_sub _ _).trans (by linarith only [bd, bN])
  obtain ⟨ge, ee⟩ := subM_err m fd fN (s5.trans (by norm_num))
  set e := ExecFloat.Binary.sub d N m
  have ee' := weakM ee
  rw [vd, vN] at ee'
  have be : |val e| ≤ 6 := by
    have := abs_le_of_sub ee'
    have := mul_le_mul_of_nonneg_left (show |val th - val h - val th2 * val D| ≤ 5 by
      rw [← vN, ← vd]; exact s5) (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have h5 : |val th - val h - val th2 * val D| ≤ 5 := by rw [← vN, ← vd]; exact s5
    linarith only [‹|val e| ≤ _›, this, h5]
  -- `f = fma(-fl2, D, fl)`
  have ffl2' := neg_fin ffl2
  have vfl2' : val (-fl2) = -val fl2 := val_neg ffl2
  have bfl : |val fl| ≤ 1 := hfl.trans (by linarith only [t2])
  have bfl2 : |val (-fl2)| ≤ 1 := by rw [vfl2', abs_neg]; exact hfl2.trans (by linarith only [u2])
  have bD : |val D| ≤ 2 := by rw [abs_of_pos hD0]; exact hD2
  obtain ⟨gp, ep, bp⟩ := rm_mul m ffl2' fD bfl2 bD (by norm_num)
  set q := ExecFloat.Binary.mul (-fl2) D m with hq
  obtain ⟨gf, ef0, bf⟩ := rm_add m gp ffl (bp.trans (by norm_num : 2 * (1 * 2) + 1 ≤ (5 : ℝ))) bfl
    (by norm_num)
  set f := ExecFloat.Binary.add q fl m
  have ef' : |val f - (-val fl2 * val D + val fl)| ≤
      1 / 4503599627370496 * |-val fl2 * val D + val fl| + 1 / 2 ^ 199 := by
    rw [vD]
    exact addmul_pow2 m (by omega) (by omega) ffl2 gp (by rw [vfl2', vD] at ep; exact ep)
      (fun h => by
        have h' := mul_pow2_exact m (k := ie2 - ie) (by omega) ffl2' fD (by rw [vD])
          (by rw [vfl2', abs_neg]; exact hfl2.trans (by
            rw [div_le_iff₀ (by positivity)]; exact u2.trans (by norm_num))) (by omega)
          (by rw [vfl2', neg_mul, abs_neg]; exact h)
        rw [hq, h', vfl2'])
      ef0
  -- `l = f + e`
  obtain ⟨gl, el, -⟩ := rm_add m gf ge (bf.trans (by norm_num : 2 * (5 + 1) + 1 ≤ (13 : ℝ))) be (by norm_num)
  set l := ExecFloat.Binary.add f e m
  have el' := weakM el
  obtain ⟨hV, hl4, hh1, hh2, hVpos, hV3⟩ :=
    shaMid_real t1 t2 u1 hfl hfl2 hA hB hD0 hNth hAB4 eh' ee' ef' el'
  have hhabs : |val h| = val h := abs_of_pos (by linarith only [hh1])
  obtain ⟨fy, ey⟩ := fixDD_faithful hm gh gl (by rw [hhabs]; exact le_trans (by norm_num) hh1)
    (by rw [hhabs]; exact hh2.trans (by norm_num)) hl4
    (by rw [abs_of_pos (by linarith only [hVpos])]; exact le_trans (by norm_num) hVpos) hV
  have := chaOut m fy hsc (v := A - B * val D) (by linarith only [hVpos])
    (by linarith only [hV3]) ie1 ie1' ey
  rwa [vD, hP, hAd, sinh_scale] at this

/-! ## The program -/

/-- `sinh a` on `[2^-26, 690)`. -/
private theorem shaNfR_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690)
    (g26 : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (shaNfR m (ExecFloat.Binary.abs x)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) ∧
    |val (shaNfR m (ExecFloat.Binary.abs x)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) - Real.sinh (|val x|)| ≤
      ulp (Real.sinh (|val x|)) := by
  have hw := word64_abs_toNat x
  have fa := abs_fin hx
  have va := val_abs hx
  unfold shaNfR
  simp only [wAbsMask] at *
  rw [hw, ← va]
  by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT3.toNat
  · rw [ite_eq_left h3]
    have := (word_cmp hx (c := 0x3fc0000000000000) (by norm_num)).1 h3
    rw [wordAbs_t3] at this
    exact shaSmallNf_spec hm fa (by rw [va]; exact g26) (by rw [va]; exact this.le)
  rw [ite_eq_right h3]
  have g3 := ge_of_word hx (c := 0x3fc0000000000000) (by norm_num) h3
  rw [wordAbs_t3] at g3
  obtain ⟨f22, v22⟩ := t22_spec'
  by_cases h22 : (d64 wT22 : Binary64) < ExecFloat.Binary.abs x
  · rw [ite_eq_left h22]
    have := (lt_iff f22 fa).1 h22
    rw [v22] at this
    exact shaNfBig_spec hm fa this (by rw [va]; exact hxa.trans (by norm_num))
  · rw [ite_eq_right h22]
    have := (lt_iff f22 fa).not.1 h22
    rw [v22, not_lt] at this
    exact shaNfMid_spec hm fa (by rw [va]; exact g3) this

/-- `sinh a` on every `a = |x|` from `2^-26` up, with the overflow. -/
private theorem shaNfAbs_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (g26 : 1 / 2 ^ 26 ≤ |val x|) {r : Binary64}
    (hr : r = if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat < wExpAny.toNat
      then shaNfR m (ExecFloat.Binary.abs x)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)
      else shNfHuge m (ExecFloat.Binary.abs x)) :
    (Real.sinh |val x| < 2 ^ 1024 ∧ Fin64 r ∧
        |val r - Real.sinh (|val x|)| ≤ ulp (Real.sinh (|val x|))) ∨
      (2 ^ 1024 ≤ Real.sinh |val x| ∧ r = inf64) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have fa := abs_fin hx
  have va := val_abs hx
  have e690 : wordAbs 0x4085900000000000 = 690 := by unfold wordAbs; norm_num
  have h690 := Mathri.Expm1.abs_cmp hx (c := 0x4085900000000000) (by norm_num) e690
  have e2 : (2 : ℝ) ^ (1025 : ℤ) = 2 * 2 ^ 1024 := by
    rw [show (1025 : ℤ) = ((1025 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ']
  rw [hw, show wExpAny.toNat = 0x4085900000000000 from rfl] at hr
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4085900000000000
  · rw [ite_eq_left h] at hr
    have hxa := h690.1 h
    obtain ⟨f, e⟩ := shaNfR_spec hm hx hxa g26
    rw [← hr] at f e
    refine Or.inl ⟨?_, f, e⟩
    have h1 : Real.sinh |val x| ≤ Real.exp |val x| := by
      rw [Real.sinh_eq]
      have h1 := Real.exp_pos (-|val x|)
      have h2 := Real.exp_pos |val x|
      linarith only [h1, h2]
    have h2 : Real.exp |val x| < Real.exp ((1024 : ℕ) * Real.log 2) := Real.exp_lt_exp.2 (by
      have := Real.log_two_gt_d9
      push_cast; linarith only [this, hxa])
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
    exact h1.trans_lt h2
  · rw [ite_eq_right h] at hr
    have a690 : 690 ≤ val (ExecFloat.Binary.abs x) := va ▸ h690.2 h
    have hs : Real.sinh |val x| = (Real.exp (val (ExecFloat.Binary.abs x)) +
        -Real.exp (-val (ExecFloat.Binary.abs x))) / 2 := by
      rw [va, Real.sinh_eq, sub_eq_add_neg]
    have he1 : Real.exp (-val (ExecFloat.Binary.abs x)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith only [a690])
    have he0 := Real.exp_pos (-val (ExecFloat.Binary.abs x))
    rcases shNfHuge_spec hm fa a690 with ⟨hlt, H⟩ | ⟨hge, H⟩
    · rw [hr, hs]
      rw [e2] at hlt
      refine Or.inl ⟨?_, H _ (by rw [abs_neg, abs_of_pos he0]; exact he1)⟩
      generalize (2 : ℝ) ^ 1024 = P at hlt ⊢
      linarith only [hlt, he0]
    · rw [e2] at hge
      refine Or.inr ⟨?_, hr.trans H⟩
      rw [hs]
      generalize (2 : ℝ) ^ 1024 = P at hge ⊢
      linarith only [hge, he1]

/-- **`sinh` on every finite `x`** in the directed modes: faithful below the overflow threshold,
`±∞` above, and `±0` kept. -/
theorem shaNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) :
    (|Real.sinh (val x)| < 2 ^ 1024 → Fin64 (shaNfF m x) ∧
        |val (shaNfF m x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x))) ∧
      (2 ^ 1024 ≤ Real.sinh (val x) → shaNfF m x = inf64) ∧
      (Real.sinh (val x) ≤ -2 ^ 1024 → shaNfF m x = ninf64) ∧
      (val x = 0 → shaNfF m x = x) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    simp only [wAbsMask]; exact word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have e26 : wordAbs 0x3e50000000000001 = 1 / 2 ^ 26 * (1 + 1 / 2 ^ 52) := by
    unfold wordAbs; norm_num
  have h26 := Mathri.Expm1.abs_cmp hx (c := 0x3e50000000000001) (by norm_num) e26
  have big : (2 : ℝ) < 2 ^ 1024 := by
    have := pow_lt_pow_right₀ (one_lt_two : (1 : ℝ) < 2) (show 1 < 1024 by norm_num)
    rwa [pow_one] at this
  unfold shaNfF
  dsimp only
  rw [hw, show wNfT26.toNat = 0x3e50000000000001 from rfl]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000001
  · rw [ite_eq_left ht]
    have hx26 : |val x| ≤ 1 / 2 ^ 26 := by
      have c := word_cmp hx (c := 0x3e50000000000000) (by norm_num)
      rw [wordAbs_t26'] at c
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with d | d
      · exact (c.1 d).le
      · exact (c.2.1 d).le
    have hsmall : |Real.sinh (val x)| < 2 ^ 1024 := by
      refine lt_of_le_of_lt ?_ big
      rw [Real.abs_sinh]
      have h1 : |val x| ≤ 1 / 2 := hx26.trans (by norm_num)
      have h2 := Real.sinh_le_sinh.2 h1
      have h3 : Real.sinh (1 / 2) ≤ 2 := by
        rw [Real.sinh_eq]
        have h4 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
        have h5 := Real.exp_one_lt_d9
        have h6 := Real.exp_pos (-(1 / 2 : ℝ))
        linarith only [h4, h5, h6]
      exact h2.trans h3
    have h1 := abs_lt.1 hsmall
    exact ⟨fun _ => ⟨hx, tinyNf hx26⟩, fun c => absurd c (not_le.2 h1.2),
      fun c => absurd c (not_le.2 h1.1), fun _ => rfl⟩
  rw [ite_eq_right ht]
  have g26 : 1 / 2 ^ 26 ≤ |val x| := le_trans (by norm_num) (h26.2 ht)
  have hx0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) g26)
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  have hsg : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := word64_toNat x
  rw [haeq, hsg, show wSignB.toNat = 2 ^ 63 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs]
    have h0 := s0 hs
    have A := shaNfAbs_spec hm hx g26 rfl
    rw [hw] at A
    rw [abs_of_nonneg h0] at A
    have hp : 0 ≤ Real.sinh (val x) := Real.sinh_nonneg_iff.2 h0
    have neg : ¬ Real.sinh (val x) ≤ -2 ^ 1024 := fun c => by
      linarith only [c, hp, big]
    rcases A with ⟨lt, f, e⟩ | ⟨ge, e⟩
    · exact ⟨fun _ => ⟨f, e⟩, fun c => absurd c (not_le.2 lt), fun c => absurd c neg,
        fun z => absurd z hx0⟩
    · refine ⟨fun c => ?_, fun _ => e, fun c => absurd c neg, fun z => absurd z hx0⟩
      rw [abs_of_nonneg hp] at c
      exact absurd ge (not_le.2 c)
  · rw [ite_eq_right hs]
    have h0 := s1 (not_lt.1 hs)
    have A := shaNfAbs_spec hm hx g26 rfl
    rw [hw] at A
    rw [abs_of_nonpos h0, Real.sinh_neg] at A
    have hp : Real.sinh (val x) ≤ 0 := Real.sinh_nonpos_iff.2 h0
    have pos : ¬ 2 ^ 1024 ≤ Real.sinh (val x) := fun c => by linarith only [c, hp, big]
    rcases A with ⟨lt, f, e⟩ | ⟨ge, e⟩
    · rw [ulp_neg] at e
      refine ⟨fun _ => ⟨neg_fin f, ?_⟩, fun c => absurd c pos,
        fun c => absurd c (not_le.2 (by linarith only [lt])), fun z => absurd z hx0⟩
      rw [val_neg f, show -val _ - Real.sinh (val x) = -(val _ - -Real.sinh (val x)) by ring,
        abs_neg]
      exact e
    · refine ⟨fun c => ?_, fun c => absurd c pos, fun _ => ?_, fun z => absurd z hx0⟩
      · rw [abs_of_nonpos hp] at c
        exact absurd ge (not_le.2 c)
      · rw [e]; decide +kernel

end Mathri.Sinh
