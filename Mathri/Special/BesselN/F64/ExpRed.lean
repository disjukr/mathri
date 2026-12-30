/-
The reduction of the exponent in `etaK` (`Mathri.Special.BesselN.F64.ExpFn`): `±η = k·log(2)/64 + d` with `k` in the low bits of a double (`shift_ok`, `dl_ok`),
and the amplitude `√(2u/π)` or `√(u/(2π))` (`am_ok`).
-/
module

public import Mathri.Special.BesselN.F64.ExpRel
public import Mathri.Special.BesselN.F64.Run
import Mathri.F64.TwoSum
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Exp2
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

private theorem shW : Fin64 (word 0x4338000000000000) ∧ val (word 0x4338000000000000) = 6755399441055744 := by
  have k := of_decodes (w := 0x4338000000000000) (q := 6755399441055744) (by decide +kernel)
  exact ⟨k.1, by have := k.2; push_cast at this; exact this⟩

/-- `p + 1.5·2^52` holds the nearest integer to `p` in its low bits. -/
theorem shift_ok {p : Binary64} (fp : Fin64 p) (hp : |val p| ≤ 2 ^ 40) :
    ∃ k : ℤ, |(k : ℝ) - val p| ≤ 1 / 2 ∧ Fin64 (p + word 0x4338000000000000 - word 0x4338000000000000) ∧ val (p + word 0x4338000000000000 - word 0x4338000000000000) = k ∧
      (ExecFloat.Binary.toNatBits (p + word 0x4338000000000000) : ℤ) % 2 ^ 52 = 2 ^ 51 + k := by
  obtain ⟨hSf, hSv⟩ := shW
  set s := word 0x4338000000000000
  have hp' := abs_le.1 hp
  obtain ⟨fs, vs, -⟩ := op_add fp hSf (by
    rw [hSv]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)]
    linarith only [hp, (by norm_num : (2 : ℝ) ^ 60 ≤ 2 ^ 1000)])
  rw [hSv] at vs
  set k0 : ℤ := ⌊val p + 1 / 2⌋
  have a := Int.floor_le (val p + 1 / 2)
  have b := Int.lt_floor_add_one (val p + 1 / 2)
  have l1 : -(2 ^ 40 + 2 : ℤ) < k0 := by
    have : (-(2 ^ 40 + 2) : ℝ) < k0 := by linarith only [b, hp'.1]
    exact_mod_cast this
  have l2 : k0 < (2 ^ 40 + 2 : ℤ) := by
    have : (k0 : ℝ) < 2 ^ 40 + 2 := by linarith only [a, hp'.2]
    exact_mod_cast this
  have g : OnGrid ((6755399441055744 : ℝ) + k0) := by
    have := onGrid_int (6755399441055744 + k0) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  have near := round_nearest g (val p + 6755399441055744)
  have gz : |(6755399441055744 : ℝ) + k0 - (val p + 6755399441055744)| ≤ 1 / 2 := by
    rw [show (6755399441055744 : ℝ) + k0 - (val p + 6755399441055744) = k0 - val p by ring, abs_le]
    constructor <;> linarith only [a, b]
  rw [← vs] at near
  have s1 := near.trans gz
  have s2 := abs_le.1 s1
  have big : (2 : ℝ) ^ (52 : ℤ) ≤ |val (p + s)| := by
    rw [show (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 by norm_num, abs_of_nonneg (by linarith only [s2.1, hp'.1])]
    linarith only [s2.1, hp'.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (vs ▸ onGrid_roundAt (val p + 6755399441055744)) 52 big
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  have hk : ((n - 6755399441055744 : ℤ) : ℝ) = val (p + s) - 6755399441055744 := by rw [hn]; push_cast; ring
  have kp : |((n - 6755399441055744 : ℤ) : ℝ) - val p| ≤ 1 / 2 := by rw [hk]; rw [show val (p + s) - (val p + 6755399441055744) = val (p + s) - 6755399441055744 - val p by ring] at s1; exact s1
  have kp' := abs_le.1 kp
  have k1 : -(2 ^ 40 + 1 : ℤ) ≤ n - 6755399441055744 := by
    have : (-(2 ^ 40 + 1) : ℝ) ≤ ((n - 6755399441055744 : ℤ) : ℝ) := by linarith only [kp'.1, hp'.1]
    exact_mod_cast this
  have k2 : n - 6755399441055744 ≤ (2 ^ 40 + 1 : ℤ) := by
    have : ((n - 6755399441055744 : ℤ) : ℝ) ≤ 2 ^ 40 + 1 := by linarith only [kp'.2, hp'.2]
    exact_mod_cast this
  have e : val (p + s) - val s = ((n - 6755399441055744 : ℤ) : ℝ) := by rw [hSv, hk]
  have f := sub_fin fs hSf (by
    rw [e]; refine (abs_le.2 ⟨by linarith only [kp'.1, hp'.1], by linarith only [kp'.2, hp'.2]⟩ : _ ≤ (2 : ℝ) ^ 40 + 1).trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  refine ⟨n - 6755399441055744, kp, f, ?_, ?_⟩
  · rw [sub_exact f (by rw [e]; exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)), e]
  · have := toNatBits_mod_normal (p + s) fs n 0 (by rw [hn, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
    norm_num at this ⊢
    omega

/-- The word with `k` in its low bits. -/
def kwV (eh : Binary64) : Binary64 := eh * word 0x40571547652b82fe + word 0x4338000000000000

def dlV (b : Bool) (eh el : Binary64) : Binary64 :=
  let j := kwV eh - word 0x4338000000000000
  maD b j (word 0xbf862e42fefa0000) eh + (el - j * word 0x3d1cf79abc9e3b3a)

private theorem cW : (Fin64 (word 0x40571547652b82fe) ∧ val (word 0x40571547652b82fe) = 3248660424278399 / 2 ^ 45) ∧
    (Fin64 (word 0xbf862e42fefa0000) ∧ val (word 0xbf862e42fefa0000) = -47632711549 / 2 ^ 42) ∧
    Fin64 (word 0x3d1cf79abc9e3b3a) ∧ val (word 0x3d1cf79abc9e3b3a) = 4076771654704541 / 2 ^ 97 := by
  have k1 := of_decodes (w := 0x40571547652b82fe) (q := 3248660424278399 / 2 ^ 45) (by decide +kernel)
  have k2 := of_decodes (w := 0xbf862e42fefa0000) (q := -47632711549 / 2 ^ 42) (by decide +kernel)
  have k3 := of_decodes (w := 0x3d1cf79abc9e3b3a) (q := 4076771654704541 / 2 ^ 97) (by decide +kernel)
  exact ⟨⟨k1.1, by have := k1.2; push_cast at this; exact this⟩, ⟨k2.1, by have := k2.2; push_cast at this; exact this⟩, k3.1, by have := k3.2; push_cast at this; exact this⟩

/-- The step with the upper word of `log(2)/64`: `j` times it is exact. -/
private theorem hi_ok (b : Bool) {j eh : Binary64} {k : ℤ} (fj : Fin64 j) (vj : val j = k) (kr : |(k : ℝ)| ≤ 92334) (fh : Fin64 eh)
    (m1 : |val eh - k * (47632711549 / 2 ^ 42)| ≤ 544 / 100000) :
    Fin64 (maD b j (word 0xbf862e42fefa0000) eh) ∧ |val (maD b j (word 0xbf862e42fefa0000) eh) - (val eh - k * (47632711549 / 2 ^ 42))| ≤ 1 / 100 / 2 ^ 53 := by
  obtain ⟨-, ⟨f1, v1⟩, -⟩ := cW
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num
  have kz : |k| ≤ 92334 := by exact_mod_cast kr
  have ez : val j * val (word 0xbf862e42fefa0000) + val eh = val eh - k * (47632711549 / 2 ^ 42) := by rw [vj, v1]; ring
  cases b
  · have e : val j * val (word 0xbf862e42fefa0000) = ((-47632711549 * k : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by rw [vj, v1]; push_cast; norm_num; ring
    have f := mul_fin fj f1 (by
      rw [show val (ExecFloat.Binary.ofNatBits 0xbf862e42fefa0000) = _ from v1, vj, abs_mul]
      refine (mul_le_mul kr (by rw [abs_of_neg (by norm_num)]; norm_num : |(-47632711549 / 2 ^ 42 : ℝ)| ≤ 1) (abs_nonneg _) (by norm_num)).trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
    have ex : val (j * word 0xbf862e42fefa0000) = val j * val (word 0xbf862e42fefa0000) := by
      refine mul_exact f ?_
      rw [show val j * val (ExecFloat.Binary.ofNatBits 0xbf862e42fefa0000) = _ from e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      rw [abs_mul, show |(-47632711549 : ℤ)| = 47632711549 by norm_num]; omega
    obtain ⟨g, -, e⟩ := op_add (a := j * word 0xbf862e42fefa0000) f fh (by rw [ex, ez]; exact m1.trans (by linarith only [big]))
    rw [ex, ez] at e
    exact ⟨g, e.trans (by linarith only [m1, T])⟩
  · have f : Fin64 (ExecFloat.Binary.fma j (word 0xbf862e42fefa0000) eh) := fma_fin fj f1 fh (by
      rw [show val j * val (ExecFloat.Binary.ofNatBits 0xbf862e42fefa0000) + val eh = _ from ez]; refine m1.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
    have e := Mathri.F64.rerr (val j * val (word 0xbf862e42fefa0000) + val eh)
    rw [← fma_val f, ez] at e
    exact ⟨f, e.trans (by linarith only [m1, T])⟩

/-- **The reduction**: `E` within `δ` of `eh + el`. -/
theorem dl_ok (b : Bool) {eh el : Binary64} (fh : Fin64 eh) (fl : Fin64 el) (hh : |val eh| ≤ 1000) (hl : |val el| ≤ 1 / 2 ^ 12) :
    ∃ k : ℤ, |k| ≤ 92334 ∧ (ExecFloat.Binary.toNatBits (kwV eh) : ℤ) % 2 ^ 52 = 2 ^ 51 + k ∧ Fin64 (dlV b eh el) ∧ |(k : ℝ) - val eh * 64 / Real.log 2| ≤ 51 / 100 ∧
      |val (dlV b eh el)| ≤ 58 / 10000 ∧ |val (dlV b eh el) - (val eh + val el - k * (Real.log 2 / 64))| ≤ 3 / 100 / 2 ^ 53 := by
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, f2, v2⟩ := cW
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  have l1 : (235865763225513294137944142764154484399 : ℝ) / 2 ^ 128 ≤ Real.log 2 := by rw [Mathri.Real.ln2Lo] at l1; push_cast at l1; exact l1
  have l2 : Real.log 2 ≤ (235865763225513294137944142764154484401 : ℝ) / 2 ^ 128 := by rw [Mathri.Real.ln2Hi] at l2; push_cast at l2; exact l2
  have l0 : (0 : ℝ) < Real.log 2 := by linarith only [l1]
  have hh' := abs_le.1 hh
  have m0 : |val eh * val (word 0x40571547652b82fe)| ≤ 92333 := by
    rw [abs_mul, v0, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2 ^ 45)]
    exact (mul_le_mul_of_nonneg_right hh (by norm_num)).trans (by norm_num)
  obtain ⟨fp, -, ep⟩ := op_mul fh f0 (m0.trans (by linarith only [big]))
  have bp : |val (eh * word 0x40571547652b82fe)| ≤ 92334 := by have := abs_add_le (val (eh * word 0x40571547652b82fe) - val eh * val (word 0x40571547652b82fe)) (val eh * val (word 0x40571547652b82fe)); rw [sub_add_cancel] at this; linarith only [this, ep, m0, T]
  obtain ⟨k, k1, fj, vj, kb⟩ := shift_ok fp (bp.trans (by norm_num))
  have kr : |(k : ℝ)| ≤ 184669 / 2 := by have := abs_add_le ((k : ℝ) - val (eh * word 0x40571547652b82fe)) (val (eh * word 0x40571547652b82fe)); rw [sub_add_cancel] at this; linarith only [this, k1, bp]
  have kz : |k| ≤ 92334 := by
    have : |(k : ℝ)| < 92335 := by linarith only [kr]
    have : |k| < 92335 := by exact_mod_cast this
    omega
  have kr : |(k : ℝ)| ≤ 92334 := by exact_mod_cast kz
  -- `k` against `64 eh/log 2`
  have inv : |val eh * val (word 0x40571547652b82fe) - val eh * 64 / Real.log 2| ≤ 1 / 2 ^ 20 := by
    have : |val (word 0x40571547652b82fe) - 64 / Real.log 2| ≤ 1 / 2 ^ 30 := by
      rw [v0, show (3248660424278399 : ℝ) / 2 ^ 45 - 64 / Real.log 2 = (3248660424278399 / 2 ^ 45 * Real.log 2 - 64) / Real.log 2 by field_simp, abs_div, abs_of_pos l0, div_le_iff₀ l0, abs_le]
      constructor <;> linarith only [l1, l2]
    rw [show val eh * val (word 0x40571547652b82fe) - val eh * 64 / Real.log 2 = val eh * (val (word 0x40571547652b82fe) - 64 / Real.log 2) by ring, abs_mul]
    exact (mul_le_mul hh this (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have kq : |(k : ℝ) - val eh * 64 / Real.log 2| ≤ 501 / 1000 := by
    have := abs_add_le ((k : ℝ) - val (eh * word 0x40571547652b82fe)) (val (eh * word 0x40571547652b82fe) - val eh * val (word 0x40571547652b82fe) + (val eh * val (word 0x40571547652b82fe) - val eh * 64 / Real.log 2))
    have t := abs_add_le (val (eh * word 0x40571547652b82fe) - val eh * val (word 0x40571547652b82fe)) (val eh * val (word 0x40571547652b82fe) - val eh * 64 / Real.log 2)
    rw [show ∀ u v w z : ℝ, u - v + (v - w + (w - z)) = u - z from fun u v w z => by ring] at this
    linarith only [this, t, k1, ep, m0, inv, T]
  have rq : |val eh - k * (Real.log 2 / 64)| ≤ 543 / 100000 := by
    have e : val eh - k * (Real.log 2 / 64) = -((k - val eh * 64 / Real.log 2) * (Real.log 2 / 64)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < Real.log 2 / 64)]
    exact (mul_le_mul kq (by linarith only [l2] : Real.log 2 / 64 ≤ 10831 / 1000000) (by positivity) (by norm_num)).trans (by norm_num)
  have ks := abs_le.1 kr
  -- the two words of `log 2/64`
  have c12 : |(k : ℝ) * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64)| ≤ 1 / 2 ^ 80 := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul kr (?_ : _ ≤ 1 / (2 : ℝ) ^ 98) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [abs_le]; constructor <;> linarith only [l1, l2]
  have m2 : |val (kwV eh - word 0x4338000000000000) * val (word 0x3d1cf79abc9e3b3a)| ≤ 1 / 2 ^ 28 := by
    rw [kwV, vj, v2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4076771654704541 / 2 ^ 97)]
    exact (mul_le_mul_of_nonneg_right kr (by norm_num)).trans (by norm_num)
  obtain ⟨g2, -, e2⟩ := op_mul (a := kwV eh - word 0x4338000000000000) fj f2 (m2.trans (by linarith only [big]))
  have m3 : |val el - val ((kwV eh - word 0x4338000000000000) * word 0x3d1cf79abc9e3b3a)| ≤ 1 / 2 ^ 11 := by
    have a := abs_add_le (val ((kwV eh - word 0x4338000000000000) * word 0x3d1cf79abc9e3b3a) - val (kwV eh - word 0x4338000000000000) * val (word 0x3d1cf79abc9e3b3a)) (val (kwV eh - word 0x4338000000000000) * val (word 0x3d1cf79abc9e3b3a))
    rw [sub_add_cancel] at a
    have := abs_sub (val el) (val ((kwV eh - word 0x4338000000000000) * word 0x3d1cf79abc9e3b3a))
    linarith only [this, a, e2, m2, hl, T]
  obtain ⟨g3, -, e3⟩ := op_sub fl g2 (m3.trans (by linarith only [big]))
  -- the first step
  have h1 : Fin64 (maD b (kwV eh - word 0x4338000000000000) (word 0xbf862e42fefa0000) eh) ∧
      |val (maD b (kwV eh - word 0x4338000000000000) (word 0xbf862e42fefa0000) eh) - (val eh - k * (47632711549 / 2 ^ 42))| ≤ 1 / 100 / 2 ^ 53 := by
    refine hi_ok b fj vj kr fh ?_
    have a := abs_add_le (val eh - k * (Real.log 2 / 64)) (k * (4076771654704541 / 2 ^ 97) - (k * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64)))
    have c := abs_sub ((k : ℝ) * (4076771654704541 / 2 ^ 97)) (k * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64))
    rw [show val eh - k * (Real.log 2 / 64) + (k * (4076771654704541 / 2 ^ 97) - (k * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64))) =
      val eh - k * (47632711549 / 2 ^ 42) by ring] at a
    have m2 : |(k : ℝ) * (4076771654704541 / 2 ^ 97)| ≤ 1 / 2 ^ 28 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4076771654704541 / 2 ^ 97)]
      exact (mul_le_mul_of_nonneg_right kr (by norm_num)).trans (by norm_num)
    linarith only [a, c, rq, c12, m2]
  obtain ⟨g1, e1⟩ := h1
  -- the sum
  set A := maD b (kwV eh - word 0x4338000000000000) (word 0xbf862e42fefa0000) eh
  set B := (kwV eh - word 0x4338000000000000) * word 0x3d1cf79abc9e3b3a
  have vj : val (kwV eh - word 0x4338000000000000) = k := vj
  rw [vj, v2] at e2 m2
  have S : |val A + val (el - B) - (val eh + val el - k * (Real.log 2 / 64))| ≤ 2 / 100 / 2 ^ 53 := by
    have a1 := abs_add_le (val A - (val eh - k * (47632711549 / 2 ^ 42)) + (val (el - B) - (val el - val B)))
      (-(val B - k * (4076771654704541 / 2 ^ 97)) + -(k * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64)))
    have a2 := abs_add_le (val A - (val eh - k * (47632711549 / 2 ^ 42))) (val (el - B) - (val el - val B))
    have a3 := abs_add_le (-(val B - k * (4076771654704541 / 2 ^ 97))) (-(k * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64)))
    rw [abs_neg, abs_neg] at a3
    rw [show val A - (val eh - k * (47632711549 / 2 ^ 42)) + (val (el - B) - (val el - val B)) + (-(val B - k * (4076771654704541 / 2 ^ 97)) + -(k * (47632711549 / 2 ^ 42 + 4076771654704541 / 2 ^ 97) - k * (Real.log 2 / 64))) =
      val A + val (el - B) - (val eh + val el - k * (Real.log 2 / 64)) by ring] at a1
    linarith only [a1, a2, a3, e1, e2, e3, m2, m3, c12, T]
  have S0 : |val A + val (el - B)| ≤ 57 / 10000 := by
    have a := abs_add_le (val A + val (el - B) - (val eh + val el - k * (Real.log 2 / 64))) (val eh - k * (Real.log 2 / 64) + val el)
    have c := abs_add_le (val eh - k * (Real.log 2 / 64)) (val el)
    rw [show val A + val (el - B) - (val eh + val el - k * (Real.log 2 / 64)) + (val eh - k * (Real.log 2 / 64) + val el) = val A + val (el - B) by ring] at a
    linarith only [a, c, S, rq, hl]
  obtain ⟨g4, -, e4⟩ := op_add g1 g3 (S0.trans (by linarith only [big]))
  refine ⟨k, kz, kb, g4, kq.trans (by norm_num), ?_, ?_⟩
  · change |val (A + (el - B))| ≤ _
    have a := abs_add_le (val (A + (el - B)) - (val A + val (el - B))) (val A + val (el - B))
    rw [sub_add_cancel] at a; linarith only [a, e4, S0, T]
  · change |val (A + (el - B)) - _| ≤ _
    have a := abs_sub_le (val (A + (el - B))) (val A + val (el - B)) (val eh + val el - k * (Real.log 2 / 64))
    linarith only [a, e4, S, S0, T]

def amV (y : Bool) (u : Binary64) : Binary64 := ExecFloat.Binary.sqrt u * word (if y then 0xbfe9884533d43651 else 0x3fd9884533d43651)

/-- `√(2/π)` or `1/√(2π)`. -/
noncomputable def cam (y : Bool) : ℝ := if y then √(2 / Real.pi) else 1 / √(2 * Real.pi)

private theorem cam_ok : Rl (word 0x3fe9884533d43651) (cam true) (57 / 100) ∧ Rl (word 0x3fd9884533d43651) (cam false) (57 / 100) := by
  have k1 := of_decodes (w := 0x3fe9884533d43651) (q := 7186705221432913 / 2 ^ 53) (by decide +kernel)
  have k2 := of_decodes (w := 0x3fd9884533d43651) (q := 7186705221432913 / 2 ^ 54) (by decide +kernel)
  have v1 : val (word 0x3fe9884533d43651) = 7186705221432913 / 2 ^ 53 := by have := k1.2; push_cast at this; exact this
  have v2 : val (word 0x3fd9884533d43651) = 7186705221432913 / 2 ^ 54 := by have := k2.2; push_cast at this; exact this
  obtain ⟨p0, p1⟩ := Mathri.Real.pi_mem96
  have pp := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 / Real.pi) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c2 : c ^ 2 * Real.pi = 2 := by rw [hc, Real.sq_sqrt (by positivity)]; field_simp
  have half : 1 / √(2 * Real.pi) = c / 2 := by
    have : √(2 * Real.pi) * c = 2 := by rw [hc, ← Real.sqrt_mul (by positivity), show 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
    have s : 0 < √(2 * Real.pi) := by positivity
    field_simp; linarith only [this]
  have B : |(7186705221432913 : ℝ) / 2 ^ 53 - c| ≤ 57 / 100 / 2 ^ 53 * c := by
    have lo : (7186705221432913 : ℝ) / 2 ^ 53 ≤ c * (1 + 57 / 100 / 2 ^ 53) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (le_of_mul_le_mul_right ?_ pp)
      rw [mul_pow, mul_right_comm, c2]; norm_num at p0 p1 ⊢; linarith only [p0, p1]
    have hi : c * (1 - 57 / 100 / 2 ^ 53) ≤ (7186705221432913 : ℝ) / 2 ^ 53 := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (le_of_mul_le_mul_right ?_ pp)
      rw [mul_pow, mul_right_comm, c2]; norm_num at p0 p1 ⊢; linarith only [p0, p1]
    rw [abs_le]; constructor <;> linarith only [lo, hi]
  have B' := abs_le.1 B
  refine ⟨⟨k1.1, by simpa only [cam, ite_true, ← hc] using c0, ?_⟩, ⟨k2.1, by simp only [cam, Bool.false_eq_true, ite_false]; positivity, ?_⟩⟩
  · simp only [cam, ite_true, ← hc]; rw [v1]; exact B
  · simp only [cam, Bool.false_eq_true, ite_false]; rw [v2, half, abs_le]; constructor <;> linarith only [B'.1, B'.2]

private theorem neg_c {a : Binary64} {A e : ℝ} (h : Rl (a * word 0x3fe9884533d43651) A e) (fa : Fin64 a) (h2 : |val a| ≤ 2) :
    Fin64 (a * word 0xbfe9884533d43651) ∧ val (a * word 0xbfe9884533d43651) = -val (a * word 0x3fe9884533d43651) := by
  have k1 := of_decodes (w := 0x3fe9884533d43651) (q := 7186705221432913 / 2 ^ 53) (by decide +kernel)
  have k2 := of_decodes (w := 0xbfe9884533d43651) (q := -7186705221432913 / 2 ^ 53) (by decide +kernel)
  have v : val (word 0xbfe9884533d43651) = -val (word 0x3fe9884533d43651) := by
    have a := k1.2; have b := k2.2; push_cast at a b
    refine b.trans ?_; rw [show val (word 0x3fe9884533d43651) = _ from a]; ring
  have f : Fin64 (a * word 0xbfe9884533d43651) := by
    refine mul_fin fa k2.1 ?_
    rw [show val (ExecFloat.Binary.ofNatBits 0xbfe9884533d43651) = _ from v, mul_neg, abs_neg, abs_mul, show val (word 0x3fe9884533d43651) = _ from k1.2]
    push_cast
    refine (mul_le_mul h2 (by rw [abs_of_pos (by norm_num)]; norm_num : |(7186705221432913 / 2 ^ 53 : ℝ)| ≤ 1) (abs_nonneg _) (by norm_num)).trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num
  exact ⟨f, by rw [mul_val f, mul_val h.f, v, mul_neg, Model.roundAt_neg_nearest]⟩

/-- **The amplitude.** -/
theorem am_ok (y : Bool) {u : Binary64} {U : ℝ} (h : Rl u U (201 / 100)) (h0 : 1 / 2 ^ 32 ≤ U) (h1 : U ≤ 1) :
    Fin64 (amV y u) ∧ |val (amV y u) - (if y then -1 else 1) * (√U * cam y)| ≤ 358 / 100 / 2 ^ 53 * (√U * cam y) ∧ 1 / 2 ^ 18 ≤ √U * cam y ∧ √U * cam y ≤ 1 := by
  obtain ⟨c1, c2⟩ := cam_ok
  have s := h.sqrt (γ := 2006 / 1000) (by norm_num) (le_trans (by norm_num) h0) (by norm_num)
  have s0 : 1 / 2 ^ 16 ≤ √U := Real.le_sqrt_of_sq_le (le_trans (by norm_num) h0)
  have s1 : √U ≤ 1 := Real.sqrt_le_one.2 h1
  have s2 : |val (ExecFloat.Binary.sqrt u)| ≤ 2 := by rw [abs_of_pos (s.pos (by norm_num))]; linarith only [(s.bd (by norm_num)).2, s1, s0]
  have cb : 1 / 4 ≤ cam y ∧ cam y ≤ 1 := by
    obtain ⟨p0, p1⟩ : 3 < Real.pi ∧ Real.pi < 4 := ⟨Real.pi_gt_three, Real.pi_lt_four⟩
    cases y
    · simp only [cam, Bool.false_eq_true, ite_false]
      have s : 0 < √(2 * Real.pi) := by positivity
      constructor
      · rw [div_le_div_iff₀ (by norm_num) s, one_mul, one_mul]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [p1]⟩
      · rw [div_le_one₀ s]; exact Real.le_sqrt_of_sq_le (by linarith only [p0])
    · simp only [cam, ite_true]
      constructor
      · refine Real.le_sqrt_of_sq_le ?_; rw [le_div_iff₀ Real.pi_pos]; linarith only [p1]
      · refine Real.sqrt_le_one.2 ?_; rw [div_le_one₀ Real.pi_pos]; linarith only [p0]
  have l := mul_le_mul s0 cb.1 (by norm_num) (Real.sqrt_nonneg _)
  have u := mul_le_mul s1 cb.2 (by linarith only [cb.1]) (by norm_num)
  have L := le_trans (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ _) l
  have U' : √U * cam y ≤ 2 ^ 900 := u.trans (by norm_num)
  refine ⟨?_, ?_, le_trans (by norm_num) l, u.trans (by norm_num)⟩
  all_goals cases y
  · exact (s.mul c2 (γ := 358 / 100) (by norm_num) (by norm_num) L U' (by norm_num)).f
  · exact (neg_c (s.mul c1 (γ := 358 / 100) (by norm_num) (by norm_num) L U' (by norm_num)) s.f s2).1
  · have m := s.mul c2 (γ := 358 / 100) (by norm_num) (by norm_num) L U' (by norm_num)
    simpa only [amV, Bool.false_eq_true, ite_false, one_mul] using m.e
  · have m := s.mul c1 (γ := 358 / 100) (by norm_num) (by norm_num) L U' (by norm_num)
    have q := (neg_c m s.f s2).2
    simp only [amV, ite_true]
    rw [q, show ∀ v w : ℝ, -v - -1 * w = -(v - w) from fun v w => by ring, abs_neg]
    exact m.e

end Mathri.Special.BesselN.F64
