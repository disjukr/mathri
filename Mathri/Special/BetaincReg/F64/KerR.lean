/-
Small exact steps of the kernel: a pair times a power of two (`scU_spec`), and `B` as `c + (B - c)` and as `m + b` with integers `c`, `m` (`cR_spec`, `uR_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerS
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.Special.BesselN.F64.ExpRed
import Mathri.Special.F64.RootScale
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A pair times a double. -/
def pSd (p : Pair) (s : Binary64) : Pair := (p.1 * s, p.2 * s)

theorem mul_up {z s : Binary64} {n : ℕ} (fz : Fin64 z) (fs : Fin64 s) (vs : val s = 2 ^ n) (h : |val z| * 2 ^ n ≤ 2 ^ 1000) : Fin64 (z * s) ∧ val (z * s) =
    val z * 2 ^ n := by
  have g : OnGrid (val z * val s) := by
    rw [vs, ← zpow_natCast]; exact Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fz) (Int.natCast_nonneg n)
  obtain ⟨f, -, -⟩ := op_mul fz fs (by rw [abs_mul, vs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]; exact h)
  exact ⟨f, by rw [mul_exact f g, vs]⟩

/-- **Scaling up is exact.** -/
theorem pSd_up {p : Pair} {s : Binary64} {n : ℕ} {k X : ℝ} (hp : Dw k p X) (np : Nm p) (fs : Fin64 s) (vs : val s = 2 ^ n) (h : |val p.1| * 2 ^ n ≤ 2 ^ 1000) :
    Dw k (pSd p s) (X * 2 ^ n) ∧ Nm (pSd p s) := by
  have P0 : (0 : ℝ) < 2 ^ n := by positivity
  have np' : |val p.2| ≤ |val p.1| / 2 ^ 53 := np
  have h2 : |val p.2| ≤ |val p.1| := np'.trans (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num)))
  obtain ⟨f1, v1⟩ := mul_up hp.fh fs vs h
  obtain ⟨f2, v2⟩ := mul_up hp.fl fs vs ((mul_le_mul_of_nonneg_right h2 P0.le).trans h)
  have n1 : Nm (pSd p s) := by
    change |val (p.2 * s)| ≤ |val (p.1 * s)| / 2 ^ 53
    rw [v1, v2, abs_mul, abs_mul, abs_of_pos P0]
    have := mul_le_mul_of_nonneg_right np' P0.le
    linarith only [this]
  refine ⟨⟨f1, f2, n1.sh, ?_⟩, n1⟩
  change |val (p.1 * s) + val (p.2 * s) - _| ≤ _
  rw [v1, v2, ← add_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos P0]
  have := mul_le_mul_of_nonneg_right hp.err P0.le
  linarith only [this]

/-- `2^300` or 1, as a double. -/
def w300 (t : Bool) : Binary64 := if t then d64 0x52b0000000000000 else d64 0x3ff0000000000000

theorem w300_ok (t : Bool) : Fin64 (w300 t) ∧ val (w300 t) = 2 ^ (if t then 300 else 0) ∧ s300 t = 2 ^ (if t then 300 else 0) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x52b0000000000000) (q := 2 ^ 300) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  cases t
  · exact ⟨f2, by change val (d64 0x3ff0000000000000) = _; rw [v2]; norm_num, by simp [s300]⟩
  · exact ⟨f1, by change val (d64 0x52b0000000000000) = _; rw [v1]; norm_num, by simp [s300]⟩

/-- **`y` or `x` times `2^300`, or not.** -/
theorem scU_spec (t : Bool) {p : Pair} {k X : ℝ} (hp : Dw k p X) (np : Nm p) (h : |val p.1| ≤ 2 ^ 600) : Dw k (pSd p (w300 t)) (X * s300 t) ∧ Nm (pSd p (w300 t)) := by
  obtain ⟨f, v, e⟩ := w300_ok t
  rw [e]
  refine pSd_up hp np f v ((mul_le_mul_of_nonneg_right h (by positivity)).trans ?_)
  rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by split_ifs <;> norm_num)

/-! ## The integers next to `B` -/

/-- The nearest integer. -/
def rR (B : Binary64) : Binary64 := B + d64 0x4338000000000000 - d64 0x4338000000000000

/-- `⌊B⌋`. -/
def cR (B : Binary64) : Binary64 := if B < rR B then rR B - d64 0x3ff0000000000000 else rR B

/-- `⌊B⌋` as an index. -/
def cN (B : Binary64) : ℕ := ExecFloat.Binary.toNatBits (cR B + d64 0x4338000000000000) % 8

/-- `⌈B⌉ - 1`. -/
def uR (B : Binary64) : Binary64 := if rR B < B then rR B else rR B - d64 0x3ff0000000000000

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by rw [v]; norm_num⟩

private theorem rR_ok {B : Binary64} (fB : Fin64 B) (B0 : 0 < val B) (B8 : val B < 8) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 8 ∧ |(k : ℝ) - val B| ≤ 1 / 2 ∧ Fin64 (rR B) ∧ val (rR B) = k ∧
      (0 < k → Fin64 (rR B - d64 0x3ff0000000000000) ∧ val (rR B - d64 0x3ff0000000000000) = (k - 1 : ℤ)) := by
  obtain ⟨k, h, f, v, -⟩ := Mathri.Special.BesselN.F64.shift_ok fB (by rw [abs_of_pos B0]; linarith only [B8, (by norm_num : (8 : ℝ) ≤ 2 ^ 40)])
  have h' := abs_le.1 h
  have k0 : 0 ≤ k := by
    have : (-1 : ℝ) < k := by linarith only [h'.1, B0]
    have : (-1 : ℤ) < k := by exact_mod_cast this
    omega
  have k8 : k ≤ 8 := by
    have : (k : ℝ) < 9 := by linarith only [h'.2, B8]
    have : k < 9 := by exact_mod_cast this
    omega
  refine ⟨k, k0, k8, h, f, v, fun _ => ?_⟩
  obtain ⟨f1, v1⟩ := w1
  have v' : val (rR B) = k := v
  have r0 : (0 : ℝ) ≤ k := by exact_mod_cast k0
  have r8 : (k : ℝ) ≤ 8 := by exact_mod_cast k8
  obtain ⟨g, w⟩ := sub_ex (x := rR B) f f1 (by rw [v', v1]; have := onGrid_int (k - 1) (by rw [abs_lt]; constructor <;> omega); push_cast at this; exact this)
    (by rw [v', v1, abs_le]; constructor <;> linarith only [r0, r8, (by norm_num : (9 : ℝ) ≤ 2 ^ 64)])
  exact ⟨g, by rw [w, v', v1]; push_cast; ring⟩

theorem cR_spec {B : Binary64} (fB : Fin64 B) (B0 : 0 < val B) (B8 : val B < 8) :
    cN B < 8 ∧ Fin64 (cR B) ∧ val (cR B) = cN B ∧ (cN B : ℝ) ≤ val B ∧ val B < cN B + 1 := by
  obtain ⟨k, k0, k8, h, f, v, g⟩ := rR_ok fB B0 B8
  have h' := abs_le.1 h
  have key : ∃ j : ℤ, 0 ≤ j ∧ j < 8 ∧ Fin64 (cR B) ∧ val (cR B) = j ∧ (j : ℝ) ≤ val B ∧ val B < j + 1 := by
    unfold cR
    have lt := lt_iff fB f
    rw [v] at lt
    split_ifs with c
    · have c := lt.1 c
      have kp : 0 < k := by exact_mod_cast (by linarith only [c, B0] : (0 : ℝ) < k)
      obtain ⟨g1, g2⟩ := g kp
      exact ⟨k - 1, by omega, by omega, g1, g2, by push_cast; linarith only [h'.2], by push_cast; linarith only [c]⟩
    · have c := not_lt.1 (fun h => c (lt.2 h))
      refine ⟨k, k0, ?_, f, v, c, by linarith only [h'.1]⟩
      exact_mod_cast (by linarith only [c, B8] : (k : ℝ) < 8)
  obtain ⟨j, j0, j8, f', v', a, b⟩ := key
  obtain ⟨i, hi, -, -, m⟩ := Mathri.Special.BesselN.F64.shift_ok f' (by
    rw [v', abs_of_nonneg (by exact_mod_cast j0)]
    exact le_trans (by exact_mod_cast j8.le : (j : ℝ) ≤ 8) (by norm_num))
  rw [v'] at hi
  have hi := abs_le.1 hi
  have e : i = j := by
    have a1 : (i : ℝ) < j + 1 := by linarith only [hi.2]
    have a2 : (j : ℝ) < i + 1 := by linarith only [hi.1]
    have a1 : i < j + 1 := by exact_mod_cast a1
    have a2 : j < i + 1 := by exact_mod_cast a2
    omega
  have cj : (cN B : ℤ) = j := by
    unfold cN
    change (ExecFloat.Binary.toNatBits (cR B + d64 0x4338000000000000) : ℤ) % 2 ^ 52 = 2 ^ 51 + i at m
    push_cast
    omega
  have cj' : (cN B : ℝ) = j := by exact_mod_cast cj
  rw [cj']
  exact ⟨by omega, f', v', a, b⟩

/-- **`B = b + m`**, `0 < b ≤ 1`. -/
theorem uR_spec {B : Binary64} (fB : Fin64 B) (B0 : 0 < val B) (B8 : val B < 8) :
    ∃ m : ℕ, m ≤ 7 ∧ Fin64 (B - uR B) ∧ 0 < val (B - uR B) ∧ val (B - uR B) ≤ 1 ∧ val B = val (B - uR B) + m ∧ (0 < m → 1 / 2 ^ 52 ≤ val (B - uR B)) := by
  obtain ⟨k, k0, k8, h, f, v, g⟩ := rR_ok fB B0 B8
  have h' := abs_le.1 h
  have key : ∃ j : ℤ, 0 ≤ j ∧ j < 8 ∧ Fin64 (uR B) ∧ val (uR B) = j ∧ (j : ℝ) < val B ∧ val B ≤ j + 1 := by
    unfold uR
    have lt := lt_iff f fB
    rw [v] at lt
    split_ifs with c
    · have c := lt.1 c
      refine ⟨k, k0, ?_, f, v, c, by linarith only [h'.1]⟩
      exact_mod_cast (by linarith only [c, B8] : (k : ℝ) < 8)
    · have c := not_lt.1 (fun h => c (lt.2 h))
      have kp : 0 < k := by exact_mod_cast (by linarith only [c, B0] : (0 : ℝ) < k)
      obtain ⟨g1, g2⟩ := g kp
      exact ⟨k - 1, by omega, by omega, g1, g2, by push_cast; linarith only [h'.2], by push_cast; linarith only [c]⟩
  obtain ⟨j, j0, j8, f', v', a, b⟩ := key
  have j0' : (0 : ℝ) ≤ j := by exact_mod_cast j0
  have jm : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast (Int.toNat_of_nonneg j0 : ((j.toNat : ℕ) : ℤ) = j)
  by_cases z : j = 0
  · subst z
    rw [Int.cast_zero] at v' a b
    obtain ⟨g1, g2⟩ := sub_ex fB f' (by rw [v', sub_zero]; exact onGrid_val fB) (by
      rw [v', sub_zero, abs_of_pos B0]; linarith only [B8, (by norm_num : (9 : ℝ) ≤ 2 ^ 64)])
    rw [v', sub_zero] at g2
    exact ⟨0, by norm_num, g1, by rw [g2]; exact B0, by rw [g2]; linarith only [b], by rw [g2]; norm_num, fun h => absurd h (lt_irrefl _)⟩
  · have j1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    obtain ⟨g1, g2⟩ := sub_sterb fB f' (by rw [v']; linarith only [b, j1]) (by rw [v']; linarith only [a, j0']) (by linarith only [B8, (by norm_num : (9 : ℝ) ≤ 2 ^ 62)])
    rw [v'] at g2
    refine ⟨j.toNat, by omega, g1, by rw [g2]; linarith only [a], by rw [g2]; linarith only [b], by rw [g2, jm]; ring, fun _ => ?_⟩
    -- both are multiples of `2^-52`
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fB) 0 (by rw [zpow_zero, abs_of_pos B0]; linarith only [a, j1])
    have p : (2 : ℝ) ^ (0 - 52 : ℤ) = 1 / 2 ^ 52 := by norm_num
    rw [p] at hn
    rw [g2]
    have q : 0 < n - j * 2 ^ 52 := by
      have : (0 : ℝ) < ((n - j * 2 ^ 52 : ℤ) : ℝ) := by push_cast; linarith only [hn, a]
      exact_mod_cast this
    have q : (1 : ℝ) ≤ ((n - j * 2 ^ 52 : ℤ) : ℝ) := by exact_mod_cast q
    push_cast at q
    linarith only [hn, q]

end Mathri.Special.BetaincReg.F64
