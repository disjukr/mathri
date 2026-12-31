/-
`sincpif` correctly rounded in round-to-nearest on the row kernel of `sinpif` (`Mathri.Pi.rowF`), with
FMA (`srowFn`). With `a = |x|`:

    0 < a < 2^16      kf = a + 1.5·2^17, r = a - (kf - 1.5·2^17), j = bits(kf) mod 128     (binary32)
                      rnd(ksin(j, r)/(a·π))                                              (binary64)
    2^23 ≤ a ≤ ∞      +0: an integer, or the limit
    otherwise         the program `g` (`Fn1.cold`): `±0`, the integers and the rest from 2^16, NaN

The quotient is within `2^-49` of `sincpi x`, relatively, for `|x| ≥ 2^-14` (`quot_close`), the margin of
`Mathri.TMD.sincpif_tmd`, whose listed inputs are run (`rowHard`). Below `2^-14` it rounds to 1, and at an
integer it is `+0`.
-/
module

public import Mathri.Special.Sincpi.Spec
public import Mathri.Special.Sincpi.F32.CR.TMD
public import Mathri.Pi.F32.CR.Row
public import Mathri.IR.Cold
public import Mathri.Special.F64.CallD
import Mathri.Special.Sincpi.F32.CR.Fn
import Mathri.Special.Sinc.Real
import Mathri.Pi.F64.Red
import Mathri.Special.F32.WideCR
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Hard
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.CR

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.Sin.Row FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.TMD (sincpiM SincpiTMD)

/-! ## The program -/

/-- `ksin(j, r)/(a·π)`, `j` and `r` the reduction of `sinpif` on `a`. -/
def quotA (a : Binary32) : Binary64 :=
  ksin (rowI .sin a) (extF (rowR .sin a)) / (extF a * d64 0x400921fb54442d18)

/-- `quotA` with `a` at variable 0. -/
def quotIR {Γ : List Ty} : Exp (.f32 :: Γ) .f64 :=
  .note (.rem "kf = a + C, r = a - (kf - C) exactly, |r| <= 2^-7: a = j/64 + r modulo 2,") <|
  .note (.rem "j = bits(kf) mod 128.") <|
  -- [kf, a]
  .let_ "kf" (.add (v# 0) (.f32 0x48400000))
  -- [r, kf, a]
  (.let_ "r" (.sub (v# 1) (.sub (v# 0) (.f32 0x48400000)))
  -- [rd, r, kf, a]
  (.let_ "rd" (.ext (v# 0))
  -- [i, rd, r, kf, a]
  (.let_ "i" (.shl (.and (.bits (v# 2)) (.word 127#32)) 3)
  -- [y, i, rd, r, kf, a]
  (.let_ "y" ksinIR
    (.note (.rem "sin(pi*a)/(pi*a) in binary64.") <|
      .div64 (v# 0) (.mul64 (.ext (v# 5)) (.f64 0x400921fb54442d18)))))))

theorem quotIR_eval {Γ : List Ty} (a : Binary32) (ρ : Env Γ) :
    quotIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = quotA a := by
  unfold quotIR quotA
  simp only [Exp.evalP, Env.get, ksinIR_eval]
  rfl

/-- The program, `g` its slow path. -/
def srowIR (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .note (.rem "Fast path: 0 < |x| < 2^16, sin(pi*|x|) by the row kernel of sinpif, over pi*|x|.") <|
  -- [w, x]
  .let_ "w" (.and (.bits (v# 0)) (.word (0x7fffffff#32)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word (0x477fffff#32))) true)
    (.let_ "a" (.abs (v# 1)) (.rnd quotIR))
  (.note (.rem "+0 from 2^23 (integers) to infinity; else the cold call.") <|
   .ite (.ult (.isub (v# 0) (.word (0x4b000000#32))) (.word (0x34800001#32))) (.ofBits (.word (0#32)))
    (g.cold cold (v# 1))))

/-- The model of `srowIR`. -/
def srowF (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x477fffff#32).toNat then
    rndF (quotA (ExecFloat.Binary.abs x))
  else if ((F32.wordOf x &&& 0x7fffffff#32) - 0x4b000000#32).toNat < (0x34800001#32).toNat then
    F32.zero32
  else g x

/-- The program. -/
def srowFn (name cold : String) (g : Fn1) : Fn1 := ⟨name, srowIR g cold⟩

theorem srowFn_run (name cold : String) (g : Fn1) : (srowFn name cold g).run = srowF g.run := by
  funext x
  unfold Fn1.run srowFn srowIR srowF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, quotIR_eval, Fn1.cold_eval]
  split_ifs <;> rfl

/-! ## The quotient -/

private theorem pi_word : Fin64 (d64 0x400921fb54442d18) ∧
    |val (d64 0x400921fb54442d18) - Real.pi| ≤ 1 / 2 ^ 52 := by
  obtain ⟨fp, ep⟩ := of_decodes (w := 0x400921fb54442d18) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  push_cast at ep
  refine ⟨fp, ?_⟩
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [ep, abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-- The quotient of `Y ≈ s` by `RN(a·π)`, against `s/(πa)`. -/
theorem div_close {Y X : Binary64} (fY : Fin64 Y) (fX : Fin64 X) {a s α : ℝ} (hX : val X = a)
    (ha : 1 / 2 ^ 149 ≤ a) (haM : a ≤ 2 ^ 16) (hs : |s| ≤ Real.pi * a)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2 ^ 40) (hY : |val Y - s| ≤ α * |s|) (hs0 : 1 / 2 ^ 149 ≤ |s|) :
    Fin64 (Y / (X * d64 0x400921fb54442d18)) ∧
      |val (Y / (X * d64 0x400921fb54442d18)) - s / (Real.pi * a)| ≤
        (α + 31 / (10 * 2 ^ 53)) * |s / (Real.pi * a)| := by
  obtain ⟨fp, hd⟩ := pi_word
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have d0 : 0 < Real.pi * a := mul_pos Real.pi_pos a0
  have hpp : |val (d64 0x400921fb54442d18)| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val (d64 0x400921fb54442d18)) Real.pi
    rw [abs_of_pos Real.pi_pos] at this
    have e : (1 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
    linarith only [this, hd, hpi4, e]
  have fD : Fin64 (X * d64 0x400921fb54442d18) := mul_fin fX fp (by
    rw [hX, abs_mul, abs_of_pos a0]
    calc a * |val (d64 0x400921fb54442d18)| ≤ 2 ^ 16 * 5 := by gcongr
      _ ≤ 2 ^ (20 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have rn : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 800 := fun z =>
    (rn64 z).trans (by linarith only [b1])
  -- the denominator
  have hD : |val (X * d64 0x400921fb54442d18) - Real.pi * a| ≤ 1 / 2 ^ 52 * (Real.pi * a) := by
    rw [mul_val fD, hX]
    have h3 := rn (a * val (d64 0x400921fb54442d18))
    have h5 : |a * val (d64 0x400921fb54442d18) - Real.pi * a| ≤ a * (1 / 2 ^ 52) := by
      rw [show a * val (d64 0x400921fb54442d18) - Real.pi * a =
        a * (val (d64 0x400921fb54442d18) - Real.pi) by ring, abs_mul, abs_of_pos a0]
      gcongr
    have h6 : |a * val (d64 0x400921fb54442d18)| ≤ a * (Real.pi + 1 / 2 ^ 52) := by
      rw [abs_mul, abs_of_pos a0]
      have := abs_sub_abs_le_abs_sub (val (d64 0x400921fb54442d18)) Real.pi
      rw [abs_of_pos Real.pi_pos] at this
      gcongr; linarith only [this, hd]
    have h4 := abs_sub_le (Model.roundAt fmt (a * val (d64 0x400921fb54442d18)))
      (a * val (d64 0x400921fb54442d18)) (Real.pi * a)
    have t : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 600 * a := by
      have : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 600 * (1 / 2 ^ 149) := by norm_num
      exact this.trans (by gcongr)
    have e : (1 : ℝ) / 2 ^ 53 * (a * (Real.pi + 1 / 2 ^ 52)) + 1 / 2 ^ 600 * a + a * (1 / 2 ^ 52) ≤
        1 / 2 ^ 52 * (Real.pi * a) := by
      have : (1 : ℝ) / 2 ^ 53 * (Real.pi + 1 / 2 ^ 52) + 1 / 2 ^ 600 + 1 / 2 ^ 52 ≤
          1 / 2 ^ 52 * Real.pi := by
        have c : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 52) + 1 / 2 ^ 600 ≤ 1 / 2 ^ 100 := by norm_num
        have c' : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 52 ≤ 1 / 2 ^ 53 * 3 := by norm_num
        have : 1 / 2 ^ 53 * 3 ≤ 1 / 2 ^ 53 * Real.pi := by gcongr
        have two : (1 : ℝ) / 2 ^ 52 * Real.pi = 1 / 2 ^ 53 * Real.pi + 1 / 2 ^ 53 * Real.pi := by ring
        linarith only [c, c', this, two]
      have := mul_le_mul_of_nonneg_right this a0.le
      linarith only [this]
    have h7 : 1 / 2 ^ 53 * |a * val (d64 0x400921fb54442d18)| ≤
        1 / 2 ^ 53 * (a * (Real.pi + 1 / 2 ^ 52)) := by gcongr
    linarith only [h3, h4, h5, h7, t, e]
  set D := val (X * d64 0x400921fb54442d18) with hDd
  set d := Real.pi * a with hdd
  set v := s / d with hvd
  have hsv : s = v * d := by rw [hvd]; field_simp
  have v1 : |v| ≤ 1 := by rw [hvd, abs_div, abs_of_pos d0, div_le_one d0]; exact hs
  have v0 : 1 / 2 ^ 170 ≤ |v| := by
    rw [hvd, abs_div, abs_of_pos d0, le_div_iff₀ d0]
    have : d ≤ 4 * 2 ^ 16 := by rw [hdd]; gcongr
    have e : (1 : ℝ) / 2 ^ 170 * (4 * 2 ^ 16) ≤ 1 / 2 ^ 149 := by norm_num
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (e.trans hs0)
  have hDl := (abs_le.1 hD).1
  have Dp : 0 < D := by
    have : (1 : ℝ) / 2 ^ 52 * d ≤ 1 / 2 * d := by gcongr; norm_num
    linarith only [hDl, this, d0]
  have hDl' : (1 - 1 / 2 ^ 52) * d ≤ D := by linarith only [hDl]
  -- the exact quotient
  have ht : |val Y / D - v| ≤ (α + 201 / (100 * 2 ^ 53)) * |v| := by
    have e : val Y / D - v = ((val Y - s) - v * (D - d)) / D := by
      rw [hsv]; field_simp; ring
    rw [e, abs_div, abs_of_pos Dp, div_le_iff₀ Dp]
    have h1 := abs_sub (val Y - s) (v * (D - d))
    rw [abs_mul] at h1
    have h2 : |v| * |D - d| ≤ |v| * (1 / 2 ^ 52 * d) := by gcongr
    have h3 : |s| = |v| * d := by rw [hsv, abs_mul, abs_of_pos d0]
    have h4 : (α + 1 / 2 ^ 52) ≤ (α + 201 / (100 * 2 ^ 53)) * (1 - 1 / 2 ^ 52) := by
      have : α * (1 / 2 ^ 52) ≤ 1 / 2 ^ 40 * (1 / 2 ^ 52) := by gcongr
      have c : (1 : ℝ) / 2 ^ 40 * (1 / 2 ^ 52) + 201 / (100 * 2 ^ 53) * (1 / 2 ^ 52) + 1 / 2 ^ 52 ≤
        201 / (100 * 2 ^ 53) := by norm_num
      linarith only [this, c]
    have h5 : (α + 1 / 2 ^ 52) * (|v| * d) ≤ (α + 201 / (100 * 2 ^ 53)) * |v| * D := by
      calc (α + 1 / 2 ^ 52) * (|v| * d)
          ≤ (α + 201 / (100 * 2 ^ 53)) * (1 - 1 / 2 ^ 52) * (|v| * d) := by gcongr
        _ = (α + 201 / (100 * 2 ^ 53)) * |v| * ((1 - 1 / 2 ^ 52) * d) := by ring
        _ ≤ (α + 201 / (100 * 2 ^ 53)) * |v| * D := by gcongr
    have h6 : α * |s| = α * (|v| * d) := by rw [h3]
    linarith only [h1, h2, h5, h6, hY]
  have av := abs_nonneg v
  have htl : |val Y / D| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val Y / D) v
    have c : (α + 201 / (100 * 2 ^ 53)) * |v| ≤ 1 * 1 := by
      have : α + 201 / (100 * 2 ^ 53) ≤ 1 := by
        have : (1 : ℝ) / 2 ^ 40 + 201 / (100 * 2 ^ 53) ≤ 1 := by norm_num
        linarith only [this, hα]
      gcongr
    linarith only [this, ht, c, v1]
  have fq : Fin64 (Y / (X * d64 0x400921fb54442d18)) := div_fin fY fD Dp.ne' (by
    refine htl.trans ?_
    calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine ⟨fq, ?_⟩
  rw [div_val fD fq, ← hDd]
  have h1 := rn (val Y / D)
  have h2 := abs_sub_le (Model.roundAt fmt (val Y / D)) (val Y / D) v
  have h3 : |val Y / D| ≤ (1 + 1 / 2 ^ 39) * |v| := by
    have := abs_sub_abs_le_abs_sub (val Y / D) v
    have : (α + 201 / (100 * 2 ^ 53)) * |v| ≤ 1 / 2 ^ 39 * |v| := by
      have c : (1 : ℝ) / 2 ^ 40 + 201 / (100 * 2 ^ 53) ≤ 1 / 2 ^ 39 := by norm_num
      exact mul_le_mul_of_nonneg_right (by linarith only [c, hα]) av
    linarith only [this, ht, abs_sub_abs_le_abs_sub (val Y / D) v]
  have h4 : 1 / 2 ^ 53 * |val Y / D| ≤ 1 / 2 ^ 53 * ((1 + 1 / 2 ^ 39) * |v|) := by gcongr
  have t : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 600 * |v| := by
    have : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 600 * (1 / 2 ^ 170) := by norm_num
    exact this.trans (by gcongr)
  have e : (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 39) + 1 / 2 ^ 600 + 201 / (100 * 2 ^ 53) ≤
      31 / (10 * 2 ^ 53) := by norm_num
  have e' := mul_le_mul_of_nonneg_right e av
  linarith only [h1, h2, h4, t, e', ht]

/-- The kernel on `0 ≤ x < 2^16`: its value near `sin(πx)`, and a zero at the integers. -/
theorem ker_row {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 ≤ F32.val x) (hb : F32.val x < 65536) :
    Fin64 (ksin (rowI .sin x) (extF (rowR .sin x))) ∧
      |val (ksin (rowI .sin x) (extF (rowR .sin x))) - Real.sin (Real.pi * F32.val x)| ≤
        25 / 2 ^ 54 * |Real.sin (Real.pi * F32.val x)| + 1 / 2 ^ 190 := by
  have h := rowKsin_spec (fn := .sin) hx (by
    rw [abs_of_nonneg h0, ite_eq_right (by decide)]; exact hb)
  rwa [rowV, ite_eq_right (by decide), add_zero] at h

private theorem ksin_zeros : [0, 2 ^ 63].all (fun z => [0#32, 512#32].all fun i =>
    ExecFloat.Binary.toNatBits (ksin i (ExecFloat.Binary.ofNatBits z)) == 0) = true := by
  decide +kernel

/-- **At the integers** the quotient is a zero. -/
theorem quot_int {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x) (hb : F32.val x < 65536)
    {n : ℤ} (hn : F32.val x = n) : Fin64 (quotA x) ∧ val (quotA x) = 0 := by
  have h1 : 1 ≤ F32.val x := by
    rw [hn] at h0 ⊢
    have : (0 : ℤ) < n := by exact_mod_cast h0
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  obtain ⟨K, j, rf, rv, -, hK, hi, hj, hjK⟩ := rowRed_spec (fn := .sin) hx (by
    rw [abs_of_nonneg h0.le, ite_eq_right (by decide)]; exact hb)
  have e : K = n * 64 := by
    have a : |((n * 64 - K : ℤ) : ℝ)| ≤ 1 / 2 := by push_cast; rw [← hn]; exact hK
    have b : ((|n * 64 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
    have c : |n * 64 - K| < 1 := by exact_mod_cast b
    have := abs_lt.1 c; omega
  have hr0 : F32.val (rowR .sin x) = 0 := by rw [rv, hn, e]; push_cast; ring
  obtain ⟨ef, ev⟩ := ext_spec rf
  rw [hr0] at ev
  have hI : rowI .sin x = 0#32 ∨ rowI .sin x = 512#32 := by
    rw [ite_eq_right (by decide : ¬ PiFn.sin = .cos), add_zero] at hjK
    have : (rowI .sin x).toNat = 0 ∨ (rowI .sin x).toNat = 512 := by omega
    rcases this with h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq h)
  have hy : ExecFloat.Binary.toNatBits (ksin (rowI .sin x) (extF (rowR .sin x))) = 0 := by
    have z := ksin_zeros
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at z
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := z
    rcases eq_zero_word ef ev with e | e <;> rcases hI with i | i <;> rw [e, i]
    exacts [z1, z2, z3, z4]
  obtain ⟨fY, vY⟩ := zero_of_magword (x := ksin (rowI .sin x) (extF (rowR .sin x))) (by rw [hy]; rfl)
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨fp, hd⟩ := pi_word
  have pp : 3 ≤ val (d64 0x400921fb54442d18) := by
    have := (abs_le.1 hd).1
    have h3 := Real.pi_gt_d2
    have e : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100 := by norm_num
    linarith only [this, h3, e]
  have pp' : val (d64 0x400921fb54442d18) ≤ 5 := by
    have := (abs_le.1 hd).2
    have h3 := Real.pi_le_four
    have e : (1 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
    linarith only [this, h3, e]
  have p0 : 0 ≤ F32.val x * val (d64 0x400921fb54442d18) := mul_nonneg h0.le (by linarith only [pp])
  have fD : Fin64 (extF x * d64 0x400921fb54442d18) := mul_fin fX fp (by
    rw [vX, abs_of_nonneg p0]
    calc F32.val x * val (d64 0x400921fb54442d18) ≤ 65536 * 5 := by
          exact mul_le_mul hb.le pp' (by linarith only [pp]) (by norm_num)
      _ ≤ 2 ^ (20 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have Dp : 0 < val (extF x * d64 0x400921fb54442d18) := by
    rw [mul_val fD, vX]
    have g1 : OnGrid (1 : ℝ) := by
      obtain ⟨f1, e1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      push_cast at e1
      rw [← e1]; exact onGrid_val f1
    have m : (1 : ℝ) ≤ F32.val x * val (d64 0x400921fb54442d18) := by
      have := mul_le_mul h1 pp (by norm_num) h0.le
      linarith only [this]
    have := Model.roundAt_mono fmt m
    rw [roundAt_of_onGrid g1] at this
    linarith only [this]
  have z : val (ksin (rowI .sin x) (extF (rowR .sin x))) / val (extF x * d64 0x400921fb54442d18) = 0 := by
    rw [vY, zero_div]
  have fq : Fin64 (quotA x) := div_fin fY fD Dp.ne' (by
    rw [z, abs_zero]; positivity)
  refine ⟨fq, ?_⟩
  unfold quotA at fq ⊢
  rw [div_val fD fq, z]
  exact roundAt_of_onGrid onGrid_zero

/-- **The quotient** off the integers: within `2^-40` of `sincpi x`, and within the margin of the
axioms from `2^-14` on. -/
theorem quot_close {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x) (hb : F32.val x < 65536)
    (hn : ∀ n : ℤ, F32.val x ≠ n) : Fin64 (quotA x) ∧ sincpiR (F32.val x) ≠ 0 ∧
      |val (quotA x) - sincpiR (F32.val x)| ≤ 1 / 2 ^ 39 * |sincpiR (F32.val x)| ∧
      (1 / 2 ^ 14 ≤ F32.val x →
        |val (quotA x) - sincpiR (F32.val x)| ≤ sincpiM * |sincpiR (F32.val x)|) := by
  set a := F32.val x with had
  obtain ⟨fY, hY⟩ := ker_row hx h0.le hb
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← had] at hY vX
  -- every positive binary32 is at least `2^-149`
  have a149 : 1 / 2 ^ 149 ≤ a := by
    obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
    rw [← had] at hv
    have m0 : 0 < m := by
      have : (0 : ℝ) < m := by
        by_contra hc
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (two_zpow_pos e).le
        linarith only [this, hv, h0]
      exact_mod_cast this
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have p : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have q : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
    have := mul_le_mul m1 p (two_zpow_pos _).le (by positivity)
    rw [hv, ← q]; rwa [one_mul] at this
  have hsle : |Real.sin (Real.pi * a)| ≤ Real.pi * a := by
    have := Real.abs_sin_le_abs (x := Real.pi * a)
    rwa [abs_of_pos (mul_pos Real.pi_pos h0)] at this
  have hbig : 1 / 2 ^ 60 ≤ a → 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * a)| := fun h => by
    have hg := onGrid_val fX
    rw [vX] at hg
    refine Mathri.Pi.sin_pi_lower64 hg (le_trans ?_ h) hn
    norm_num
  have hs0 : 1 / 2 ^ 149 ≤ |Real.sin (Real.pi * a)| := by
    rcases le_or_gt (1 / 2 ^ 60) a with h | h
    · exact le_trans (by norm_num) (hbig h)
    · have h2 : a ≤ 1 / 2 := h.le.trans (by norm_num)
      have := Mathri.Pi.sin_pi_ge (r := a) (by rw [abs_of_pos h0]; exact h2)
      rw [abs_of_pos h0] at this
      linarith only [this, a149]
  have key : ∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 ^ 40 →
      1 / 2 ^ 190 ≤ (α - 25 / 2 ^ 54) * |Real.sin (Real.pi * a)| →
      Fin64 (quotA x) ∧ |val (quotA x) - Real.sin (Real.pi * a) / (Real.pi * a)| ≤
        (α + 31 / (10 * 2 ^ 53)) * |Real.sin (Real.pi * a) / (Real.pi * a)| := by
    intro α α0 α1 hα
    exact div_close fY fX vX a149 (hb.le.trans (by norm_num)) hsle α0 α1 (by
      linarith only [hY, hα]) hs0
  have hv : sincpiR a = Real.sin (Real.pi * a) / (Real.pi * a) :=
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h0.ne')
  have v0 : sincpiR a ≠ 0 := by
    rw [hv]
    refine div_ne_zero (fun e => ?_) (mul_pos Real.pi_pos h0).ne'
    rw [e, abs_zero] at hs0; norm_num at hs0
  have gen := key (25 / 2 ^ 54 + 1 / 2 ^ 41) (by positivity) (by norm_num) (by
    rw [show (25 : ℝ) / 2 ^ 54 + 1 / 2 ^ 41 - 25 / 2 ^ 54 = 1 / 2 ^ 41 by ring]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs0 (by positivity)))
  rw [← hv] at gen
  refine ⟨gen.1, v0, gen.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), fun h => ?_⟩
  have s61 := hbig (le_trans (by norm_num) h)
  have big := key (25 / 2 ^ 54 + 1 / 2 ^ 120) (by positivity) (by norm_num) (by
    rw [show (25 : ℝ) / 2 ^ 54 + 1 / 2 ^ 120 - 25 / 2 ^ 54 = 1 / 2 ^ 120 by ring]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left s61 (by positivity)))
  rw [← hv] at big
  exact big.2.trans (mul_le_mul_of_nonneg_right (by norm_num [sincpiM]) (abs_nonneg _))

/-! ## Correct rounding -/

/-- The fast path at the listed inputs of its range, `|x| < 2^16`. -/
def rowHard (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (0x47800000 ≤ p.1) ||
    ExecFloat.Binary.toNatBits (rndF (quotA (ExecFloat.Binary.ofNatBits p.1))) == p.2

/-- The test of the fast path: `0 < |x| < 2^16`. -/
theorem fast_iff {x : Binary32} (hx : F32.Fin32 x) :
    ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x477fffff#32).toNat →
      0 < |F32.val x| ∧ |F32.val x| < 65536 := by
  intro h
  have hw : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x47800000 := by
    rw [BitVec.toNat_sub, F32.ax_toNat, show (1#32).toNat = 1 from rfl,
      show (0x477fffff#32).toNat = 0x477fffff from rfl] at h
    omega
  refine ⟨abs_pos.2 ((F32.val_word_sign x hx).2.2.1 (by omega)), ?_⟩
  have := (F32.word_cmp32 hx (c := 0x47800000) (by norm_num)).1 hw.2
  rwa [show F32.wordAbs32 0x47800000 = 65536 by rw [F32.wordAbs32]; norm_num] at this

/-- The test of the `+0` path: an integer from `2^23` on, or an infinity. -/
theorem big_int {x : Binary32} (hx : F32.Fin32 x)
    (h : ((F32.wordOf x &&& 0x7fffffff#32) - 0x4b000000#32).toNat < (0x34800001#32).toNat) :
    ∃ n : ℤ, n ≠ 0 ∧ F32.val x = n := by
  have hf := F32.fin_ax hx
  rw [F32.ax_toNat] at hf
  have hw : 0x4b000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rw [BitVec.toNat_sub, F32.ax_toNat, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
      show (0x34800001#32).toNat = 0x34800001 from rfl] at h
    omega
  obtain ⟨-, h2, h3⟩ := F32.word_cmp32 hx (c := 0x4b000000) (by norm_num)
  have e : F32.wordAbs32 0x4b000000 = 2 ^ 23 := by rw [F32.wordAbs32]; norm_num
  rw [e] at h2 h3
  have big : 2 ^ 23 ≤ |F32.val x| := by
    rcases Nat.lt_or_eq_of_le hw with h' | h'
    · exact (h3 h').le
    · exact (h2 h'.symm).ge
  obtain ⟨n, hn⟩ := int_of_big hx big
  refine ⟨n, ?_, hn⟩
  rintro rfl
  rw [hn] at big
  norm_num at big

/-- **The fast path rounds correctly.** -/
theorem quot_rn {hard : List (ℕ × ℕ)}
    (htmd : SincpiTMD sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff) hard)
    (hH : rowHard hard = true) {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < |F32.val x|)
    (hb : |F32.val x| < 65536) :
    F32.Fin32 (rndF (quotA (ExecFloat.Binary.abs x))) ∧
      F32.val (rndF (quotA (ExecFloat.Binary.abs x))) =
        Model.roundAt F32.fmt (sincpiR (F32.val x)) := by
  have fa := F32.abs_fin hx
  have va := F32.val_abs hx
  rw [← va] at h0 hb
  rw [← sincpiR_abs, ← va]
  by_cases hn : ∃ n : ℤ, F32.val (ExecFloat.Binary.abs x) = n
  · obtain ⟨n, hn⟩ := hn
    obtain ⟨fq, vq⟩ := quot_int fa h0 hb hn
    have n0 : n ≠ 0 := by
      rintro rfl; rw [hn, Int.cast_zero] at h0; exact lt_irrefl _ h0
    obtain ⟨g, e⟩ := rnd_zero fq vq
    exact ⟨g, by rw [e, sincpiR_int n0 hn, F32.roundAt_of_onGrid F32.onGrid_zero]⟩
  replace hn : ∀ n : ℤ, F32.val (ExecFloat.Binary.abs x) ≠ n := fun n e => hn ⟨n, e⟩
  obtain ⟨fq, v0, loose, tight⟩ := quot_close fa h0 hb hn
  have v1 := le_one (F32.val (ExecFloat.Binary.abs x))
  have hq : |val (quotA (ExecFloat.Binary.abs x))| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val (quotA (ExecFloat.Binary.abs x)))
      (sincpiR (F32.val (ExecFloat.Binary.abs x)))
    have c : 1 / 2 ^ 39 * |sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left v1 (show (0 : ℝ) ≤ 1 / 2 ^ 39 by positivity)
      exact this.trans (by norm_num)
    exact le_trans (by linarith only [this, c, v1, loose] : _ ≤ (2 : ℝ)) (by norm_num)
  obtain ⟨g, e⟩ := Mathri.F64.rnd_spec fq hq
  refine ⟨g, ?_⟩
  rcases lt_or_ge (F32.val (ExecFloat.Binary.abs x)) (1 / 2 ^ 14) with h | h
  · have lo : 1 - 1 / 2 ^ 27 ≤ sincpiR (F32.val (ExecFloat.Binary.abs x)) := by
      have h5 : |Real.pi * F32.val (ExecFloat.Binary.abs x)| ≤ 315 / 100 * (1 / 2 ^ 14) := by
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h0]
        have := Real.pi_lt_d2
        exact mul_le_mul (by linarith only [this]) h.le h0.le (by norm_num)
      have h6 := (abs_le.1 (Sinc.sinc_small (h5.trans (by norm_num)))).2
      have h7 := mul_self_le_mul_self (abs_nonneg _) h5
      rw [← sq_abs] at h6
      unfold sincpiR
      norm_num at h6 h7 ⊢
      linarith only [h6, h7]
    have up := (le_abs_self _).trans v1
    have av : |sincpiR (F32.val (ExecFloat.Binary.abs x))| =
        sincpiR (F32.val (ExecFloat.Binary.abs x)) :=
      abs_of_nonneg (le_trans (by norm_num) lo)
    rw [av] at loose
    have l := abs_le.1 loose
    have c : 1 / 2 ^ 39 * sincpiR (F32.val (ExecFloat.Binary.abs x)) ≤ 1 / 2 ^ 39 := by
      have := mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 1 / 2 ^ 39 by positivity)
      rwa [mul_one] at this
    have r1 : Model.roundAt F32.fmt (sincpiR (F32.val (ExecFloat.Binary.abs x))) = 1 :=
      F32.round_one_lo (le_trans (by norm_num) lo) up
    rw [e, r1]
    have c0 : (1 : ℝ) - 1 / 2 ^ 26 ≤ 1 - 1 / 2 ^ 27 - 1 / 2 ^ 39 := by norm_num
    have c1 : (1 : ℝ) + 1 / 2 ^ 39 ≤ 1 + 1 / 2 ^ 26 := by norm_num
    rcases le_or_gt (val (quotA (ExecFloat.Binary.abs x))) 1 with k | k
    · exact F32.round_one_lo (by linarith only [l.1, c, c0, lo]) k
    · exact F32.round_one k.le (by linarith only [l.2, c, c1, up])
  rw [e]
  have ha := htmd _ fa (by
    have w1 : ¬ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) % 2 ^ 31 < 0x38800000 := fun w =>
      absurd ((side fa).1 w) (by rw [abs_of_pos h0]; exact not_lt.2 h)
    have w2 := word_small fa hn
    rw [F32.toNatBits_abs32] at w1 w2 ⊢
    omega)
  cases hc : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
  | none =>
    rw [hc] at ha
    exact F32.round_eq_of_tmd32 (mul_nonneg (by norm_num [sincpiM]) (abs_nonneg _)) ha (tight h)
  | some y =>
    rw [hc] at ha
    have k := List.all_eq_true.1 hH _ (F32.lookup_mem hc)
    have w : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 0x47800000 := by
      have e47 : F32.wordAbs32 0x47800000 = 65536 := by rw [F32.wordAbs32]; norm_num
      obtain ⟨-, h2, h3⟩ := F32.word_cmp32 fa (c := 0x47800000) (by norm_num)
      rw [e47, F32.toNatBits_abs32 x, Nat.mod_mod] at h2 h3
      rw [F32.toNatBits_abs32]
      rw [abs_of_pos h0] at h2 h3
      by_contra hc
      rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h' | h'
      · exact lt_asymm hb (h3 h')
      · exact hb.ne (h2 h'.symm)
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at k
    replace k := k.resolve_left (not_le.2 w)
    dsimp only at ha k
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at k
    rw [← e, ha, ← k, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **`sincpif` correctly rounded** by the row kernel, `g` its slow path. -/
theorem srowF_spec {g : Binary32 → Binary32} (hg : SincpiSpec32CR g) {hard : List (ℕ × ℕ)}
    (htmd : SincpiTMD sincpiR (fun w => 0x38800000 ≤ w ∧ w ≤ 0x4affffff) hard)
    (hH : rowHard hard = true) : SincpiSpec32CR (srowF g) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  have z0 : F32.Fin32 F32.zero32 ∧ F32.val F32.zero32 = 0 := F32.zero_of_magword (by decide +kernel)
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx n hn hv => ?_, fun x hx => ?_⟩
  · unfold srowF
    split_ifs with h1 h2
    · obtain ⟨a, b⟩ := fast_iff hx h1
      exact quot_rn htmd hH hx a b
    · obtain ⟨n, n0, hn⟩ := big_int hx h2
      exact ⟨z0.1, by rw [z0.2, sincpiR_int n0 hn, F32.roundAt_of_onGrid F32.onGrid_zero]⟩
    · exact g1 x hx
  · unfold srowF
    have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra hc
      exact (F32.val_word_sign x hx).2.2.1 hc h0
    have w : F32.wordOf x &&& 0x7fffffff#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [F32.ax_toNat, hw]; rfl
    rw [w, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact g2 x hx h0
  · unfold srowF
    rw [show F32.wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide,
      ite_eq_right (by decide), ite_eq_left (by decide)]
  · unfold srowF
    rw [show F32.wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 by decide,
      ite_eq_right (by decide), ite_eq_left (by decide)]
  · unfold srowF
    split_ifs with h1 h2
    · obtain ⟨a, b⟩ := fast_iff hx h1
      have va := F32.val_abs hx
      rw [← va] at a b
      obtain ⟨fq, vq⟩ := quot_int (F32.abs_fin hx) a b (n := |n|) (by rw [va, hv]; push_cast; rfl)
      exact (rnd_zero fq vq).2
    · exact z0.2
    · exact g5 x hx n hn hv
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have hb : (F32.wordOf x &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
      rw [F32.ax_toNat]; exact Nat.mod_lt _ (by norm_num)
    unfold srowF
    rw [ite_eq_right (by
        rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl,
          show (0x477fffff#32).toNat = 0x477fffff from rfl]; omega),
      ite_eq_right (by
        rw [BitVec.toNat_sub, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
          show (0x34800001#32).toNat = 0x34800001 from rfl]; omega)]
    exact g6 x hx

end Mathri.Special.Sincpi.F32.CR
