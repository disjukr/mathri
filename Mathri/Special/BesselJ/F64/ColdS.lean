/-
The sine of the pair of the cold path of the binary64 Bessel functions, next to `0`: `coldS`.
-/
module

public import Mathri.Special.BesselJ.F64.ColdP
import Mathri.Special.BesselJ.F64.FarKer
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.SinTaylor
import Mathri.Sin.OddPolyApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Special.Beta.F64

set_option exponentiation.threshold 2000

/-- `sin(w + w')`, for `|w'|` small against `|w|`. -/
def coldS (b : Bool) (w : Binary64 × Binary64) : Binary64 × Binary64 :=
  let rh := w.1 + w.2
  let z := rh * rh
  (rh, rh * z * ma b z (ma b z (SL.word 0xbf2a01a01a01a01a) (SL.word 0x3f81111111111111)) (SL.word 0xbfc5555555555555) + (w.1 - rh + w.2))

private theorem consts :
    (Fin64 (SL.word 0xbf2a01a01a01a01a) ∧ |val (SL.word 0xbf2a01a01a01a01a) + 1 / 5040| ≤ 1 / 2 ^ 60) ∧
    (Fin64 (SL.word 0x3f81111111111111) ∧ |val (SL.word 0x3f81111111111111) - 1 / 120| ≤ 1 / 2 ^ 57) ∧
    (Fin64 (SL.word 0xbfc5555555555555) ∧ |val (SL.word 0xbfc5555555555555) + 1 / 6| ≤ 1 / 2 ^ 54) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbf2a01a01a01a01a) (q := -(0x1a01a01a01a01a / 2 ^ 65)) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3f81111111111111) (q := 0x11111111111111 / 2 ^ 59) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0xbfc5555555555555) (q := -(0x15555555555555 / 2 ^ 55)) (by decide +kernel)
  refine ⟨⟨f1, ?_⟩, ⟨f2, ?_⟩, ⟨f3, ?_⟩⟩
  · show |val (ExecFloat.Binary.ofNatBits _) + _| ≤ _
    rw [v1, abs_le]; norm_num
  · show |val (ExecFloat.Binary.ofNatBits _) - _| ≤ _
    rw [v2, abs_le]; norm_num
  · show |val (ExecFloat.Binary.ofNatBits _) + _| ≤ _
    rw [v3, abs_le]; norm_num

private theorem sin_poly {r : ℝ} (h : |r| ≤ 1 / 47) : |Real.sin r - (r + r * (r * r) * (-1 / 6 + r * r / 120 - r * r * (r * r) / 5040))| ≤ 1 / 2 ^ 62 * |r| := by
  have k := Mathri.Real.abs_sin_sub_taylor_le r 8
  rw [Finset.sum_range_succ, show 8 = 2 * 3 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at k
  have h8 : iteratedDeriv (2 * 3 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h8] at k
  have e : ∑ j ∈ Finset.range (3 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * r ^ (2 * j + 1) + 0 * r ^ (2 * 3 + 2) / ((2 * 3 + 2).factorial : ℝ) =
      r + r * (r * r) * (-1 / 6 + r * r / 120 - r * r * (r * r) / 5040) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; push_cast; ring
  rw [e] at k
  refine k.trans ?_
  have p := pow_le_pow_left₀ (abs_nonneg r) h 8
  have m := mul_le_mul_of_nonneg_right p (abs_nonneg r)
  have f : ((2 * 3 + 2 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [f, div_le_iff₀ (by norm_num), show |r| ^ (2 * 3 + 2 + 1) = |r| ^ 8 * |r| by ring]
  have c : ((1 : ℝ) / 47) ^ 8 ≤ 1 / 2 ^ 62 * 362880 := by norm_num
  have c := mul_le_mul_of_nonneg_right c (abs_nonneg r)
  linarith only [m, c]

private theorem near {a a₀ b b₀ α β A B : ℝ} (h1 : |a - a₀| ≤ α) (h2 : |b - b₀| ≤ β) (h3 : |a₀| ≤ A) (h4 : |b| ≤ B) :
    |a * b - a₀ * b₀| ≤ α * B + A * β := by
  rw [show a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1)) (mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3))

/-- The two sums. -/
private theorem poly_err (b : Bool) {z : Binary64} (fz : Fin64 z) {R : ℝ} (R0 : 0 ≤ R) (R1 : R ≤ 1 / 2209) (hz : |val z - R| ≤ 1 / 2 ^ 52 * R) :
    let q := ma b z (ma b z (SL.word 0xbf2a01a01a01a01a) (SL.word 0x3f81111111111111)) (SL.word 0xbfc5555555555555)
    Fin64 q ∧ |val q| ≤ 1 / 5 ∧ |val q - (-1 / 6 + R / 120 - R * R / 5040)| ≤ 1 / 2 ^ 52 := by
  obtain ⟨⟨f7, c7⟩, ⟨f5, c5⟩, ⟨f3, c3⟩⟩ := consts
  dsimp only
  generalize SL.word 0xbf2a01a01a01a01a = S7 at *
  generalize SL.word 0x3f81111111111111 = S5 at *
  generalize SL.word 0xbfc5555555555555 = S3 at *
  have t9 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  have t8 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have hR : |R| ≤ 1 / 2209 := by rwa [abs_of_nonneg R0]
  have z1 : |val z| ≤ 1 / 2208 := by have := abs_le_of_sub hz; rw [abs_of_nonneg R0] at this; linarith only [this, R1]
  -- the inner sum
  have a7 : |val S7| ≤ 1 / 5000 := by obtain ⟨a, b⟩ := abs_le.1 c7; rw [abs_le]; constructor <;> linarith only [a, b]
  have m7 := near hz (show |val S7 - -(1 / 5040)| ≤ 1 / 2 ^ 60 by rw [sub_neg_eq_add]; exact c7) hR a7
  have p7 : |val z * val S7| ≤ 1 / 10000000 := by
    rw [abs_mul]; exact (mul_le_mul z1 a7 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a5 : |val S5| ≤ 1 / 119 := by obtain ⟨a, b⟩ := abs_le.1 c5; rw [abs_le]; constructor <;> linarith only [a, b]
  obtain ⟨g1, e1⟩ := ma_wide b fz f7 f5 (by linarith only [p7, t9]) (by linarith only [a5, t9])
  generalize ma b z S7 S5 = q1 at *
  generalize (1 : ℝ) / 2 ^ 998 = ζ at *
  have s1 := abs_add_le (val z * val S7) (val S5)
  have E1 : |val q1 - (1 / 120 - R / 5040)| ≤ 1 / 2 ^ 55 := by
    have k := (abs_add_le (val q1 - (val z * val S7 + val S5)) (val z * val S7 - R * -(1 / 5040))).trans (add_le_add e1 m7)
    have k := (abs_add_le _ _).trans (add_le_add k c5)
    rw [show val q1 - (val z * val S7 + val S5) + (val z * val S7 - R * -(1 / 5040)) + (val S5 - 1 / 120) = val q1 - (1 / 120 - R / 5040) by ring] at k
    refine k.trans ?_
    linarith only [s1, p7, a5, R1, t8]
  clear e1 m7 s1
  have b1 : |1 / 120 - R / 5040| ≤ 1 / 120 := by rw [abs_le]; constructor <;> linarith only [R0, R1]
  have a1 : |val q1| ≤ 1 / 119 := by have := abs_le_of_sub E1; linarith only [this, b1]
  have m1 := near hz E1 hR a1
  have p1 : |val z * val q1| ≤ 1 / 200000 := by
    rw [abs_mul]; exact (mul_le_mul z1 a1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a3 : |val S3| ≤ 17 / 100 := by obtain ⟨a, b⟩ := abs_le.1 c3; rw [abs_le]; constructor <;> linarith only [a, b]
  have t9 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  obtain ⟨g2, e2⟩ := ma_wide b fz g1 f3 (by linarith only [p1, t9]) (by linarith only [a3, t9])
  have t8 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 100 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  generalize ma b z q1 S3 = q2 at *
  generalize (1 : ℝ) / 2 ^ 998 = ζ' at *
  have s1 := abs_add_le (val z * val q1) (val S3)
  have E2 : |val q2 - (-1 / 6 + R / 120 - R * R / 5040)| ≤ 1 / 2 ^ 52 := by
    have k := (abs_add_le (val q2 - (val z * val q1 + val S3)) (val z * val q1 - R * (1 / 120 - R / 5040))).trans (add_le_add e2 m1)
    have k := (abs_add_le _ _).trans (add_le_add k c3)
    rw [show val q2 - (val z * val q1 + val S3) + (val z * val q1 - R * (1 / 120 - R / 5040)) + (val S3 + 1 / 6) =
      val q2 - (-1 / 6 + R / 120 - R * R / 5040) by ring] at k
    refine k.trans ?_
    linarith only [s1, p1, a3, R1, t8]
  refine ⟨g2, ?_, E2⟩
  have r2 := mul_le_mul_of_nonneg_left R1 R0
  have r3 := mul_nonneg R0 R0
  have b2 : |-1 / 6 + R / 120 - R * R / 5040| ≤ 1 / 6 := by rw [abs_le]; constructor <;> linarith only [R0, R1, r2, r3]
  have := abs_le_of_sub E2
  linarith only [this, b2]

/-- The polynomial of the pair. -/
private theorem ps_err (b : Bool) {h : Binary64} (fh : Fin64 h) (h1 : |val h| ≤ 1 / 47) (h0 : 1 / 2 ^ 100 ≤ |val h|) :
    let z := h * h
    let p := h * z * ma b z (ma b z (SL.word 0xbf2a01a01a01a01a) (SL.word 0x3f81111111111111)) (SL.word 0xbfc5555555555555)
    Fin64 p ∧ |val p| ≤ 1 / 2 ^ 13 * |val h| ∧ |val h + val p - Real.sin (val h)| ≤ 1 / 2 ^ 60 * |val h| := by
  dsimp only
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have T : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have a0 := abs_nonneg (val h)
  have hR : val h * val h = |val h| * |val h| := (abs_mul_abs_self _).symm
  have R0 : 0 ≤ val h * val h := mul_self_nonneg _
  have R1 : val h * val h ≤ 1 / 2209 := by rw [hR]; exact (mul_le_mul h1 h1 a0 (by norm_num)).trans (by norm_num)
  have R2 : 1 / 2 ^ 200 ≤ val h * val h := by
    rw [hR]; refine le_trans (le_of_eq ?_) (mul_le_mul h0 h0 (by positivity) a0); norm_num
  have η1 : η ≤ 1 / 2 ^ 700 * (val h * val h) := by
    have := mul_le_mul_of_nonneg_left R2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 700)
    refine hη.trans (le_trans ?_ this)
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have η2 : η ≤ 1 / 2 ^ 600 * (|val h| * (val h * val h)) := by
    have m := mul_le_mul h0 R2 (by positivity) a0
    have := mul_le_mul_of_nonneg_left m (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600)
    refine hη.trans (le_trans ?_ this)
    rw [one_div_mul_one_div, one_div_mul_one_div, ← pow_add, ← pow_add]
    exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have w1 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have w2 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have η1 := η1.trans (mul_le_mul_of_nonneg_right w1 R0)
  have η2 := η2.trans (mul_le_mul_of_nonneg_right w2 (mul_nonneg a0 R0))
  clear w1 w2 hη R2 h0
  have fz := mul_fin fh fh (by rw [abs_of_nonneg R0]; linarith only [R1, T])
  have ez := roundAt_err (val h * val h)
  rw [← mul_val fz, u_val, abs_of_nonneg R0] at ez
  have ez : |val (h * h) - val h * val h| ≤ 1 / 2 ^ 52 * (val h * val h) := by linarith only [ez, η1, R0]
  obtain ⟨fq, bq, eq⟩ := poly_err b fz R0 R1 ez
  generalize ma b (h * h) (ma b (h * h) (SL.word 0xbf2a01a01a01a01a) (SL.word 0x3f81111111111111)) (SL.word 0xbfc5555555555555) = q at *
  generalize h * h = z at *
  have hs := sin_poly h1
  generalize val h * val h = R at *
  have q0 : |-1 / 6 + R / 120 - R * R / 5040| ≤ 1 / 5 := by
    have r2 := mul_le_mul_of_nonneg_left R1 R0
    have r3 := mul_nonneg R0 R0
    rw [abs_le]; constructor <;> linarith only [R0, R1, r2, r3]
  rw [show -1 / 6 + R / 120 - R * R / 5040 = -1 / 6 + R / 120 - R * R / 5040 from rfl] at hs
  generalize -1 / 6 + R / 120 - R * R / 5040 = Q at *
  have az := abs_le_of_sub ez
  rw [abs_of_nonneg R0] at az
  -- `h·z`
  have m1 : |val h * val z - val h * R| ≤ 1 / 2 ^ 52 * (|val h| * R) := by
    rw [← mul_sub, abs_mul]; have := mul_le_mul_of_nonneg_left ez a0; linarith only [this]
  have b1 : |val h * val z| ≤ (1 + 1 / 2 ^ 52) * (|val h| * R) := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left az a0; linarith only [this]
  have hhR : |val h| * R ≤ 1 / 2209 * |val h| := by have := mul_le_mul_of_nonneg_left R1 a0; linarith only [this]
  have hR0 : 0 ≤ |val h| * R := mul_nonneg a0 R0
  have f1 := mul_fin fh fz (by linarith only [b1, hhR, h1, T, hR0])
  have e1 := roundAt_err (val h * val z)
  rw [← mul_val f1, u_val] at e1
  generalize h * z = p3 at *
  have E1 : |val p3 - val h * R| ≤ 13 / 2 ^ 55 * (|val h| * R) := by
    have := abs_sub_le (val p3) (val h * val z) (val h * R)
    linarith only [this, e1, m1, b1, η2, hR0]
  -- times `q`
  have m2 := near E1 eq (show |val h * R| ≤ |val h| * R by rw [abs_mul, abs_of_nonneg R0]) bq
  have b2 : |val p3 * val q| ≤ 21 / 100 * (|val h| * R) := by
    have k := abs_le_of_sub m2
    have k2 : |val h * R * Q| ≤ |val h| * R * (1 / 5) := by
      rw [abs_mul, abs_mul, abs_of_nonneg R0]; exact mul_le_mul_of_nonneg_left q0 hR0
    linarith only [k, k2, hR0]
  have f2 := mul_fin f1 fq (by linarith only [b2, hhR, h1, T, hR0])
  have e2 := roundAt_err (val p3 * val q)
  rw [← mul_val f2, u_val] at e2
  refine ⟨f2, ?_, ?_⟩
  · have := abs_le_of_sub e2
    linarith only [this, b2, hhR, η2, hR0, a0]
  · rw [show val h + val (p3 * q) - Real.sin (val h) = (val (p3 * q) - val p3 * val q) + (val p3 * val q - val h * R * Q) -
      (Real.sin (val h) - (val h + val h * R * Q)) by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [e2, m2, b2, hhR, η2, hR0, a0, hs]

/-- **The sine of the pair.** -/
theorem coldS_spec (b : Bool) {w : Binary64 × Binary64} (f1 : Fin64 w.1) (f2 : Fin64 w.2) {W : ℝ} (h0 : 1 / 2 ^ 90 ≤ |W|) (h1 : |W| ≤ 1 / 48)
    (hl : |val w.2| ≤ 1 / 16 * |W|) (he : |val w.1 + val w.2 - W| ≤ 18 / 2 ^ 59 * |W|) :
    Fin64 (coldS b w).1 ∧ Fin64 (coldS b w).2 ∧ |val (coldS b w).1 + val (coldS b w).2 - Real.sin W| ≤ 39 / 2 ^ 60 * |Real.sin W| ∧
      |val (coldS b w).2| ≤ 1 / 2 ^ 7 * |Real.sin W| := by
  have T : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have hη' : η ≤ 1 / 2 ^ 600 * |W| := by
    have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 600)
    refine hη.trans (le_trans ?_ this)
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have w0 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 70 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have hη := hη'.trans (mul_le_mul_of_nonneg_right w0 (abs_nonneg W))
  clear hη' w0
  have W0 : 0 < |W| := lt_of_lt_of_le (by positivity) h0
  -- `rh` and the rest of the sum, exact
  set M := val w.1 + val w.2 with hM
  have aM := abs_le_of_sub he
  have fh := add_fin f1 f2 (by rw [← hM]; linarith only [aM, h1, T, W0])
  have vh := add_val fh
  rw [← hM] at vh
  have eh := roundAt_err M
  rw [← vh, u_val] at eh
  have k1 : 15 / 16 * |W| ≤ |val w.1| + 18 / 2 ^ 59 * |W| := by
    have a := abs_add_le (W - M + val w.1) (val w.2)
    rw [show W - M + val w.1 + val w.2 = W by rw [hM]; ring] at a
    have a' := abs_add_le (W - M) (val w.1)
    rw [abs_sub_comm] at he
    linarith only [a, a', he, hl]
  have g1 : OnGrid (val w.1 - val (w.1 + w.2)) := by
    rw [vh, hM]
    refine f2s_first_onGrid .nearest (onGrid_val f1) (onGrid_val f2) (by linarith only [k1, hl, W0]) (le_trans ?_ (by linarith only [k1, W0] : 1 / 2 * |W| ≤ |val w.1|))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by norm_num)); norm_num
  have k2 : |val w.1| ≤ 2 * |W| := by
    have a := abs_sub M (val w.2)
    rw [show M - val w.2 = val w.1 by rw [hM]; ring] at a
    linarith only [a, aM, hl, W0]
  have ah := abs_le_of_sub eh
  have f3 := sub_fin f1 fh (by
    have := abs_sub (val w.1) (val (w.1 + w.2)); linarith only [this, k2, ah, aM, h1, T, W0, hη])
  have v3 := sub_exact f3 g1
  have g2 : OnGrid (val (w.1 - (w.1 + w.2)) + val w.2) := by
    have := add_err_onGrid (onGrid_val f1) (onGrid_val f2)
    rw [v3, vh]; convert this using 1; ring
  have e3 : val (w.1 - (w.1 + w.2)) + val w.2 = M - val (w.1 + w.2) := by rw [v3, hM]; ring
  have f4 := add_fin f3 f2 (by rw [e3, abs_sub_comm]; linarith only [eh, aM, h1, T, W0, hη])
  have v4 := add_exact f4 g2
  rw [e3] at v4
  -- the polynomial
  have r1 : |val (w.1 + w.2)| ≤ 1 / 47 := by linarith only [ah, aM, h1, W0, hη]
  have r0 : |M| ≤ |val (w.1 + w.2)| + (1 / 2 ^ 53 * |M| + η) := by
    have := abs_sub_abs_le_abs_sub M (val (w.1 + w.2)); rw [abs_sub_comm] at this; linarith only [this, eh]
  have r0' : 1 / 2 ^ 100 ≤ |val (w.1 + w.2)| := by
    have a := abs_sub_abs_le_abs_sub W M
    rw [abs_sub_comm] at a
    have h0' : (1 : ℝ) / 2 ^ 100 = 1 / 2 ^ 10 * (1 / 2 ^ 90) := by norm_num
    linarith only [a, he, r0, aM, h0, h0', hη, W0]
  obtain ⟨fp, bp, ep⟩ := ps_err b fh r1 r0'
  unfold coldS
  dsimp only at fp bp ep ⊢
  generalize (w.1 + w.2) * ((w.1 + w.2) * (w.1 + w.2)) * ma b ((w.1 + w.2) * (w.1 + w.2)) (ma b ((w.1 + w.2) * (w.1 + w.2)) (SL.word 0xbf2a01a01a01a01a)
    (SL.word 0x3f81111111111111)) (SL.word 0xbfc5555555555555) = P at *
  generalize w.1 - (w.1 + w.2) + w.2 = L at *
  generalize w.1 + w.2 = H at *
  -- the sum of the low parts
  have bL : |val L| ≤ 1 / 2 ^ 52 * |W| := by rw [v4, abs_sub_comm]; linarith only [eh, aM, hη, W0]
  have aH : |val H| ≤ 1001 / 1000 * |W| := by linarith only [ah, aM, hη, W0]
  have k5 := abs_add_le (val P) (val L)
  have f5 := add_fin fp f4 (by linarith only [k5, bp, bL, aH, h1, T, W0])
  have e5 := roundAt_err (val P + val L)
  rw [← add_val f5, u_val] at e5
  -- against the sine
  have s1 : |Real.sin M - Real.sin (val H) - val L| ≤ 1 / 2 ^ 62 * |W| := by
    have := sin_l (z := val H) (l := val L) (by linarith only [bL, h1, W0])
    rw [show val H + val L = M by rw [v4]; ring] at this
    refine this.trans ?_
    have q1 : |val H| ^ 2 ≤ (1 / 47) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) r1 2
    have := mul_le_mul bL (show |val H| ^ 2 / 2 + |val L| ≤ 1 / 2 ^ 10 by linarith only [q1, bL, h1, W0]) (by positivity) (by positivity)
    linarith only [this]
  have s2 : |Real.sin M - Real.sin W| ≤ |M - W| := by
    have := Real.abs_sin_sub_sin_le M W
    exact this
  have sW : 999 / 1000 * |W| ≤ |Real.sin W| := by
    have a := Real.sin_bound (x := W) (h1.trans (by norm_num))
    have p2 := pow_le_pow_left₀ (abs_nonneg W) h1 2
    have p4 := pow_le_pow_left₀ (abs_nonneg W) h1 4
    have q2 := mul_le_mul_of_nonneg_left p2 (abs_nonneg W)
    have q4 := mul_le_mul_of_nonneg_left p4 (abs_nonneg W)
    have c := abs_sub_abs_le_abs_sub W (Real.sin W)
    have d := abs_add_le (Real.sin W - (W - W ^ 3 / 6)) (-(W ^ 3 / 6))
    rw [show Real.sin W - (W - W ^ 3 / 6) + -(W ^ 3 / 6) = -(W - Real.sin W) by ring, abs_neg, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at d
    rw [show |W| ^ 5 = |W| * |W| ^ 4 by ring] at a
    rw [show |W| ^ 3 = |W| * |W| ^ 2 by ring] at d
    linarith only [a, c, d, q2, q4, W0]
  have fin : |val H + val (P + L) - Real.sin W| ≤ 77 / 2 ^ 61 * |W| := by
    rw [show val H + val (P + L) - Real.sin W = (val (P + L) - (val P + val L)) + (val H + val P - Real.sin (val H)) - (Real.sin M - Real.sin (val H) - val L) +
      (Real.sin M - Real.sin W) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith only [e5, ep, s1, s2, he, k5, bp, bL, aH, hη, W0]
  refine ⟨fh, f5, fin.trans (by linarith only [sW, W0]), ?_⟩
  have := abs_le_of_sub e5
  linarith only [this, k5, bp, bL, aH, hη, W0, sW]

end Mathri.Special.BesselJ.F64
