/-
The polynomial of `Mathri.Pow.F32.AnyMode.Poly` on the reduction of `compoundn`, whose bounds are
weaker than those of `powf` (`Mathri.Compoundn.F32.Any.InC`):

    |g - L| ≤ 240·2^-53·|L|   (`gC_spec`), and `logX_spec` for `L = log2(1 + x)`.
-/
module

public import Mathri.Compoundn.F32.AnyMode.Log
import Mathri.Real.Log2
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Compoundn.F32.Any

open Mathri.IR Mathri.F64 Mathri.Pow.F32.Any Mathri.Pow.F32.Fast FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)

set_option exponentiation.threshold 2000

/-- **`g` in any mode** is within `200·2^-53·|L|` of `L`. -/
theorem gC_spec (nf : Bool) (m : Mode) {L : ℝ} {w kt : Binary64} (H : InC L w kt) :
    Fin64 (gM nf m w kt) ∧ |val (gM nf m w kt) - L| ≤ 240 / 2 ^ 53 * |L| := by
  obtain ⟨fw, fk, hw, wL, L0, hL, err⟩ := H
  obtain ⟨fQ, eQ, bQ⟩ := qM_spec nf m fw hw
  obtain ⟨-, eQn, -⟩ := qM_spec nf .nearest fw hw
  rw [qM_nearest] at eQn
  obtain ⟨-, bQn, aQ⟩ := (FRed.tC_ok nf).q w fw hw
  obtain ⟨fC, vC⟩ := dec (w := wC1) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  push_cast at vC
  have l0 := abs_nonneg L
  have w0 := abs_nonneg (val w)
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e0 : η ≤ 1 / 2 ^ 150 * |L| := by
    have e9 : (η : ℝ) ≤ 1 / 2 ^ 300 := eta_small.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have l9 := mul_le_mul_of_nonneg_left L0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150)
    refine e9.trans (le_trans (by norm_num) l9)
  have el := Mathri.Real.abs_logb2_one_add_le hw
  have bk : |val kt| ≤ 200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    linarith only [a, b, el, hw, hL]
  obtain ⟨fs, es, bs⟩ := rm_mul m fw fw hw hw (by norm_num)
  change Fin64 (mul64M m w w) at fs
  change |val (mul64M m w w) - val w * val w| ≤ 2 * u * |val w * val w| + 2 * η at es
  change |val (mul64M m w w)| ≤ 2 * (1 / 256 * (1 / 256)) + 1 at bs
  have w2 : |val w * val w| ≤ 1 / 200 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul hw wL w0 (by norm_num)).trans (by linarith only [l0])
  have w2s : |val w * val w| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul hw hw w0 (by norm_num)).trans (by norm_num)
  have es' : |val (mul64M m w w) - val w * val w| ≤ 1 / 2 ^ 52 * |val w * val w| + 2 * η := by
    rw [hu] at es; linarith only [es]
  have bs' : |val (mul64M m w w)| ≤ 1 / 65535 := by
    have ab := abs_le_of_sub es'
    have e9 := eta_small
    linarith only [ab, e9, es, w2s, es', hu]
  -- `w·C1 + kt`
  have hC : |val (d64 wC1)| ≤ 1443 / 1000 := by
    rw [vC, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fp, ep⟩ := maM_spec nf m fw fC fk hw hC bk (by norm_num)
  have wc : |val w * val (d64 wC1)| ≤ 17 / 10 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul wL hC (abs_nonneg _) (by positivity)).trans (by linarith only [l0])
  unfold gM
  generalize maM nf m w (d64 wC1) kt = p at *
  generalize qM nf m w (mul64M m w w) = q at *
  generalize val ((FRed.tC nf).Q w (w * w)) = qn at *
  generalize mul64M m w w = s at *
  rw [sq] at aQ
  -- the sizes
  have dq : |val q - qn| ≤ 1 / 2 ^ 48 := by
    have t := abs_sub_le (val q) (qR (val w)) qn
    rw [abs_sub_comm (qR _)] at t
    linarith only [t, eQ, eQn]
  have wq : |val w * val w * (val q - qn)| ≤ 1 / 200 * |L| * (1 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul w2 dq (abs_nonneg _) (by positivity)
  have wQ : |val w * val w * val q| ≤ 1 / 200 * |L| * (76 / 100) := by
    rw [abs_mul]; exact mul_le_mul w2 bQ (abs_nonneg _) (by positivity)
  have aQ' : |val w * (3248660424278399 / 2251799813685248) + val w * val w * qn -
      Real.logb 2 (1 + val w)| ≤ 148 / 2 ^ 53 * (112 / 100 * |L|) :=
    aQ.trans (mul_le_mul (by norm_num) wL w0 (by norm_num))
  rw [← vC] at aQ'
  have main : |val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w)| ≤
      170 / 2 ^ 53 * |L| := by
    have t := abs_add_le (val w * val (d64 wC1) + val w * val w * qn - Real.logb 2 (1 + val w))
      (val w * val w * (val q - qn))
    rw [show val w * val (d64 wC1) + val w * val w * qn - Real.logb 2 (1 + val w) +
      val w * val w * (val q - qn) =
      val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) by ring] at t
    linarith only [t, aQ', wq, l0]
  have pa : |val w * val (d64 wC1) + val kt| ≤ 101 / 100 * |L| := by
    have t1 := abs_add_le (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w))
      (val kt + Real.logb 2 (1 + val w) - L)
    have t2 := abs_add_le (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) +
      (val kt + Real.logb 2 (1 + val w) - L)) L
    have t3 := abs_sub (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) +
      (val kt + Real.logb 2 (1 + val w) - L) + L) (val w * val w * val q)
    rw [show val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) +
      (val kt + Real.logb 2 (1 + val w) - L) + L - val w * val w * val q =
      val w * val (d64 wC1) + val kt by ring] at t3
    linarith only [t1, t2, t3, main, err, wQ, l0]
  have bp : |val p| ≤ 200 := by
    have a := abs_le_of_sub ep
    have := eta_small
    rw [hu] at a
    linarith only [a, pa, wc, hL, l0, this]
  obtain ⟨fg, eg⟩ := maM_spec nf m fs fQ fp bs' (B := 1) (by linarith only [bQ]) bp (by norm_num)
  refine ⟨fg, ?_⟩
  -- `s·q` against `w²·q`
  have sq : |(val s - val w * val w) * val q| ≤
    (1 / 2 ^ 52 * |val w * val w| + 2 * η) * (76 / 100) := by
    rw [abs_mul]
    refine mul_le_mul es' bQ (abs_nonneg _) ?_
    have : (0 : ℝ) ≤ η := by unfold η; positivity
    positivity
  have sQ : |val s * val q| ≤ 1 / 200 * |L| := by
    have t := abs_add_le ((val s - val w * val w) * val q) (val w * val w * val q)
    rw [show (val s - val w * val w) * val q + val w * val w * val q = val s * val q by ring] at t
    linarith only [t, sq, wQ, w2, e0, l0]
  have pb : |val p| ≤ 102 / 100 * |L| := by
    have a := abs_le_of_sub ep
    rw [hu] at a
    linarith only [a, pa, wc, e0, l0]
  have sp : |val s * val q + val p| ≤ 103 / 100 * |L| :=
    (abs_add_le _ _).trans (by linarith only [sQ, pb, l0])
  rw [hu] at eg ep
  have t1 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p))
    ((val s - val w * val w) * val q)
  have t2 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p) +
    (val s - val w * val w) * val q) (val p - (val w * val (d64 wC1) + val kt))
  have t3 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p) +
    (val s - val w * val w) * val q + (val p - (val w * val (d64 wC1) + val kt)))
    (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w))
  have t4 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p) +
    (val s - val w * val w) * val q + (val p - (val w * val (d64 wC1) + val kt)) +
    (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w)))
    (val kt + Real.logb 2 (1 + val w) - L)
  rw [show val (maM nf m s q p) - (val s * val q + val p) + (val s - val w * val w) * val q +
    (val p - (val w * val (d64 wC1) + val kt)) +
    (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w)) +
    (val kt + Real.logb 2 (1 + val w) - L) = val (maM nf m s q p) - L by ring] at t4
  linarith only [t1, t2, t3, t4, eg, ep, sp, sQ, sq, pa, wc, main, err, w2, e0, l0]

/-- `g ≈ log2(1 + x)` in the mode `m`. -/
def logX (nf : Bool) (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  gM nf m (wC nf m T x) (ktC m T x)

variable {R Lh Ll : List (BitVec 64)}

theorem logX_spec (nf : Bool) (m : Mode) (hT : l64TabOK R Lh Ll = true) {x : Binary32}
    (fx : F32.Fin32 x) (h : -1 < F32.val x) (x0 : F32.val x ≠ 0) :
    Fin64 (logX nf m (fkTab R Lh Ll) x) ∧
      |val (logX nf m (fkTab R Lh Ll) x) - Real.logb 2 (1 + F32.val x)| ≤
        240 / 2 ^ 53 * |Real.logb 2 (1 + F32.val x)| ∧
      1 / 2 ^ 150 ≤ |Real.logb 2 (1 + F32.val x)| ∧ |Real.logb 2 (1 + F32.val x)| ≤ 131 := by
  have I := redX_spec nf m hT fx h x0
  obtain ⟨f, e⟩ := gC_spec nf m I
  exact ⟨f, e, I.L0, I.hL⟩

end Mathri.Compoundn.F32.Any
