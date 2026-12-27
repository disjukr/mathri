/-
`mathri_trigammaf_p0_any` (`anyFn`): `trigammaf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_trigammaf_p0` runs outside round-to-nearest: the sums of the `p0` program
in binary64 in the caller's mode (`ApM`: errors in units of `2^-51`), rounded to nearest on its words
(`rndNW` where the result is surely normal).
-/
module

public import Mathri.Special.Trigamma.Promise
public import Mathri.Special.Trigamma.F32.P0.Gen
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv
import Mathri.Special.Trigamma.Real
import Mathri.F32.Cmp
import Mathri.F32.Ends
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Trigamma.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Trigamma
open Mathri.Special.F32 (rndW_faithful_max)

/-! ## Errors in a mode -/

/-- `a` is finite and within `k·2^-52·A` of `A > 0`, and `A` is far from the ends of the range. -/
structure ApM (k : ℕ) (a : Binary64) (A : ℝ) : Prop where
  fin : Fin64 a
  lo : 1 / 2 ^ 600 ≤ A
  hi : A ≤ 2 ^ 600
  err : |val a - A| ≤ k / 2 ^ 51 * A

set_option exponentiation.threshold 2000

variable {k j : ℕ} {a b : Binary64} {A B : ℝ}

theorem ApM.pos (h : ApM k a A) : 0 < A := lt_of_lt_of_le (by positivity) h.lo

theorem ApM.mono (h : ApM k a A) (hk : k ≤ j) : ApM j a A :=
  ⟨h.fin, h.lo, h.hi, h.err.trans (by
    have : (k : ℝ) ≤ j := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) h.pos.le)⟩

theorem apm_exact (f : Fin64 a) (hv : val a = A) (lo : 1 / 2 ^ 600 ≤ A) (hi : A ≤ 2 ^ 600) :
    ApM 0 a A := ⟨f, lo, hi, by rw [hv]; simp⟩

theorem apm_const {w : ℕ} {q : ℚ} (h : decodes w q = true) (hA : |(q : ℝ) - A| ≤ 1 / 2 ^ 51 * A)
    (lo : 1 / 2 ^ 600 ≤ A) (hi : A ≤ 2 ^ 600) : ApM 1 (ExecFloat.Binary.ofNatBits w) A := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, lo, hi, by rw [v]; simpa using hA⟩

/-- One rounding. -/
private theorem rnd_ap (m : Mode) {z R n : ℝ} (hm : n ≤ 4096) (hz : |z - R| ≤ n / 2 ^ 51 * R)
    (lo : 1 / 2 ^ 600 ≤ R) : |Model.roundAt fmt z m - R| ≤ (n + 1) / 2 ^ 51 * R := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) lo
  have h := roundAtM_err m z
  have hη : η ≤ 1 / 2 ^ 60 * R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [show (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 600) = 2 ^ (-660 : ℤ) by
      rw [one_div_mul_one_div, ← pow_add, zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hz2 : |z| ≤ 5 / 4 * R := by
    have h1 := abs_sub_abs_le_abs_sub z R
    rw [abs_of_pos hR] at h1
    have h2 : n / 2 ^ 51 * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right (by linarith only [hm]) hR.le
    linarith only [h1, h2, hz]
  rw [show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num] at h
  have h3 := abs_add_le (Model.roundAt fmt z m - z) (z - R)
  rw [show Model.roundAt fmt z m - z + (z - R) = Model.roundAt fmt z m - R by ring] at h3
  have e : (n + 1) / 2 ^ 51 * R = n / 2 ^ 51 * R + 1 / 2 ^ 51 * R := by ring
  rw [e]
  linarith only [h, h3, hη, hz2, hz, hR]

private theorem fin_bd {z R n : ℝ} (hm : n ≤ 4096) (hz : |z - R| ≤ n / 2 ^ 51 * R)
    (lo : 1 / 2 ^ 600 ≤ R) (hi : R ≤ 2 ^ 600) : |z| ≤ 2 ^ (1023 : ℤ) := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) lo
  have h1 := abs_sub_abs_le_abs_sub z R
  rw [abs_of_pos hR] at h1
  have h2 : n / 2 ^ 51 * R ≤ 1 * R := mul_le_mul_of_nonneg_right (by linarith only [hm]) hR.le
  have h3 : |z| ≤ 2 ^ 601 := by rw [pow_succ]; linarith only [h1, h2, hz, hi]
  refine h3.trans ?_
  rw [show (2 : ℝ) ^ 601 = 2 ^ (601 : ℤ) from rfl]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem ApM.add (m : Mode) (h : ApM k a A) (h' : ApM k b B) (hk : k ≤ 1000) (hi : A + B ≤ 2 ^ 600) :
    ApM (k + 1) (add64M m a b) (A + B) := by
  have hk' : (k : ℝ) ≤ 4096 := by exact_mod_cast hk.trans (by norm_num)
  have lo : 1 / 2 ^ 600 ≤ A + B := by linarith only [h.lo, h'.pos]
  have hz : |val a + val b - (A + B)| ≤ (k : ℝ) / 2 ^ 51 * (A + B) := by
    have := abs_add_le (val a - A) (val b - B)
    rw [show val a - A + (val b - B) = val a + val b - (A + B) by ring] at this
    linarith only [this, h.err, h'.err]
  obtain ⟨f, v⟩ := addM_spec m h.fin h'.fin (fin_bd hk' hz lo hi)
  exact ⟨f, lo, hi, by
    change |val (ExecFloat.Binary.add a b m) - _| ≤ _
    rw [v]; push_cast; exact rnd_ap m hk' hz lo⟩

theorem ApM.mul (m : Mode) (h : ApM k a A) (h' : ApM j b B) (hk : k ≤ 1000) (hj : j ≤ 1000)
    (lo : 1 / 2 ^ 600 ≤ A * B) (hi : A * B ≤ 2 ^ 600) : ApM (k + j + 2) (mul64M m a b) (A * B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ 1000 := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hA := h.pos
  have hB := h'.pos
  have hz : |val a * val b - A * B| ≤ ((k : ℝ) + j + 1) / 2 ^ 51 * (A * B) := by
    have e : val a * val b - A * B = (val a - A) * (val b - B) + (val a - A) * B + A * (val b - B) := by
      ring
    have t1 : |(val a - A) * (val b - B)| ≤ (k / 2 ^ 51 * A) * (j / 2 ^ 51 * B) := by
      rw [abs_mul]; exact mul_le_mul h.err h'.err (abs_nonneg _) (by positivity)
    have t2 : |(val a - A) * B| ≤ k / 2 ^ 51 * A * B := by
      rw [abs_mul, abs_of_pos hB]; exact mul_le_mul_of_nonneg_right h.err hB.le
    have t3 : |A * (val b - B)| ≤ A * (j / 2 ^ 51 * B) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left h'.err hA.le
    have t4 : ((k : ℝ) / 2 ^ 51 * A) * (j / 2 ^ 51 * B) ≤ 1 / 2 ^ 51 * (A * B) := by
      have hkj : (k : ℝ) * j ≤ 1000 * 1000 := mul_le_mul hk' hj' hj0 (by norm_num)
      have : (k : ℝ) / 2 ^ 51 * (j / 2 ^ 51) ≤ 1 / 2 ^ 51 := by
        have e2 : (k : ℝ) / 2 ^ 51 * (j / 2 ^ 51) = k * j / 2 ^ 102 := by ring
        rw [e2]; linarith only [hkj]
      have := mul_le_mul_of_nonneg_right this (mul_pos hA hB).le
      linarith only [this]
    rw [e]
    have a1 := abs_add_le ((val a - A) * (val b - B) + (val a - A) * B) (A * (val b - B))
    have a2 := abs_add_le ((val a - A) * (val b - B)) ((val a - A) * B)
    have e3 : ((k : ℝ) + j + 1) / 2 ^ 51 * (A * B) =
      k / 2 ^ 51 * A * B + A * (j / 2 ^ 51 * B) + 1 / 2 ^ 51 * (A * B) := by ring
    rw [e3]
    linarith only [a1, a2, t1, t2, t3, t4]
  have hm : (k : ℝ) + j + 1 ≤ 4096 := by linarith only [hk', hj']
  obtain ⟨f, v⟩ := mulM_spec m h.fin h'.fin (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  change |val (ExecFloat.Binary.mul a b m) - _| ≤ _
  rw [v]
  have := rnd_ap m hm hz lo
  push_cast
  rwa [show (k : ℝ) + j + 2 = k + j + 1 + 1 by ring]

/-- A difference with `B ≤ A/2`. -/
theorem ApM.sub (m : Mode) (h : ApM k a A) (h' : ApM k b B) (hk : k ≤ 1000) (hB : 2 * B ≤ A) :
    ApM (3 * k + 1) (sub64M m a b) (A - B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have lo : 1 / 2 ^ 600 ≤ A - B := by linarith only [h'.lo, hB]
  have hi : A - B ≤ 2 ^ 600 := by linarith only [h.hi, h'.pos]
  have hz : |val a - val b - (A - B)| ≤ (3 * (k : ℝ)) / 2 ^ 51 * (A - B) := by
    have := abs_sub (val a - A) (val b - B)
    rw [show val a - A - (val b - B) = val a - val b - (A - B) by ring] at this
    have h2 : (k : ℝ) / 2 ^ 51 * (A + B) ≤ k / 2 ^ 51 * (3 * (A - B)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB]) (by positivity)
    have e : 3 * (k : ℝ) / 2 ^ 51 * (A - B) = k / 2 ^ 51 * (3 * (A - B)) := by ring
    rw [e]
    linarith only [this, h.err, h'.err, h2]
  have hm : 3 * (k : ℝ) ≤ 4096 := by linarith only [hk']
  obtain ⟨f, v⟩ := subM_spec m h.fin h'.fin (fin_bd hm hz lo hi)
  exact ⟨f, lo, hi, by
    change |val (ExecFloat.Binary.sub a b m) - _| ≤ _
    rw [v]; push_cast; exact rnd_ap m hm hz lo⟩

/-- A reciprocal. -/
theorem ApM.inv (m : Mode) (h : ApM k b B) (hk : k ≤ 1000) (h1 : Fin64 a) (v1 : val a = 1) :
    ApM (k + 2) (ExecFloat.Binary.div a b m) (1 / B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hB := h.pos
  have lo : 1 / 2 ^ 600 ≤ 1 / B := one_div_le_one_div_of_le hB h.hi
  have hi : 1 / B ≤ 2 ^ 600 := by
    rw [div_le_iff₀ hB]
    have := mul_le_mul_of_nonneg_left h.lo (by positivity : (0 : ℝ) ≤ 2 ^ 600)
    rwa [mul_one_div_cancel (by positivity)] at this
  obtain ⟨e1, e2⟩ := abs_le.1 h.err
  have hs : (k : ℝ) / 2 ^ 51 ≤ 1000 / 2 ^ 51 := by linarith only [hk']
  have hs2 := mul_le_mul_of_nonneg_right hs hB.le
  have hb : (1 - 1000 / 2 ^ 51) * B ≤ val b := by linarith only [e1, hs2]
  have hb0 : 0 < val b := lt_of_lt_of_le (mul_pos (by norm_num) hB) hb
  have hz : |val a / val b - 1 / B| ≤ ((k : ℝ) + 1) / 2 ^ 51 * (1 / B) := by
    have e : val a / val b - 1 / B = (B - val b) / val b * (1 / B) := by rw [v1]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / B), abs_div, abs_of_pos hb0]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hb0, abs_sub_comm]
    have h3 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ 51)
    refine h.err.trans (le_trans ?_ h3)
    have e3 : ((k : ℝ) + 1) / 2 ^ 51 * ((1 - 1000 / 2 ^ 51) * B) =
        k / 2 ^ 51 * B + (1 - (k + 1) * 1000 / 2 ^ 51) / 2 ^ 51 * B := by ring
    rw [e3]
    have : 0 ≤ (1 - ((k : ℝ) + 1) * 1000 / 2 ^ 51) / 2 ^ 51 * B :=
      mul_nonneg (by linarith only [hk']) hB.le
    linarith only [this]
  have hm : (k : ℝ) + 1 ≤ 4096 := by linarith only [hk']
  obtain ⟨f, v⟩ := divM_spec m h1 h.fin hb0.ne' (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  rw [v]
  have := rnd_ap m hm hz lo
  push_cast
  rwa [show (k : ℝ) + 2 = k + 1 + 1 by ring]

/-! ## Rounding where the result is normal -/

/-- The word of the binary32 nearest to a positive binary64 of at least `2^-126`. -/
def nrmW (b : BitVec 64) : BitVec 32 :=
  (((b + ((b >>> 29) &&& 1#64)) + 0xc80000000fffffff#64) >>> 29).setWidth 32

def rndNW (y : Binary64) : Binary32 :=
  ExecFloat.Binary.ofNatBits (nrmW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).toNat

private theorem nrmW_eq {b : BitVec 64} (h1 : b.toNat < 2 ^ 63) (h2 : 897 * 2 ^ 52 ≤ b.toNat) :
    nrmW b = F32.rndWB b := by
  have m : b &&& 0x7fffffffffffffff#64 = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h1]
  have s0 : (b >>> 63) <<< 31 = 0#64 := by
    have : b >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1]
      rfl
    rw [this]; rfl
  have e : ¬(b >>> 52).toNat < (897#64).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (897#64).toNat = 897 from rfl]
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 52)).2 h2
    omega
  have c : ∀ a : BitVec 64, (a + 0xfffffff#64 + ((b >>> 29) &&& 1#64)) - 0x3800000000000000#64 =
      (a + ((b >>> 29) &&& 1#64)) + 0xc80000000fffffff#64 := by
    intro a
    rw [show (0xc80000000fffffff#64) = 0xfffffff#64 + -0x3800000000000000#64 by decide,
      BitVec.sub_eq_add_neg]
    ac_rfl
  unfold nrmW F32.rndWB
  dsimp only
  rw [m, s0, ite_eq_right (by rwa [decide_eq_true_iff]), c, BitVec.add_zero]

private theorem rndNW_eq {y : Binary64} (fy : Fin64 y) (h : 1 / 2 ^ 126 ≤ val y) :
    rndNW y = F32.rndWF y := by
  have hb := toNatBits_lt64 y
  have pos : (0 : ℝ) < 1 / 2 ^ 126 := by positivity
  have h1 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra c
    exact absurd ((val_word_sign y fy).2.1 (not_lt.1 c)) (not_le.2 (pos.trans_le h))
  have h2 : 897 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y := by
    by_contra c
    have c := not_le.1 c
    have : val y < 1 / 2 ^ 126 := by
      by_cases e : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 = 0
      · have n : ExecFloat.Binary.toNatBits y < 2 ^ 52 := by omega
        have v := (val_sub_word n).2
        rw [ExecFloat.Binary.ofNatBits_toNatBits] at v
        rw [v]
        have : ((ExecFloat.Binary.toNatBits y : ℕ) : ℝ) ≤ 2 ^ 52 := by exact_mod_cast n.le
        refine (mul_le_mul_of_nonneg_right this (two_zpow_pos _).le).trans_lt ?_
        norm_num
      · rw [val_of_word y fy e, ite_eq_right (by omega), one_mul]
        have E : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 896 := by omega
        have m : ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
          have : 2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 53 := by omega
          exact_mod_cast this
        have p : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) ≤
            2 ^ (-179 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        refine (mul_lt_mul_of_pos_right m (two_zpow_pos _)).trans_le
          ((mul_le_mul_of_nonneg_left p (by positivity)).trans ?_)
        norm_num
    exact absurd h (not_le.2 this)
  have n : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  unfold rndNW F32.rndWF
  rw [nrmW_eq (by rw [n]; exact h1) (by rw [n]; exact h2)]

/-- `rndNW` of a sum whose value is at least `2^-125`. -/
private theorem rndNW_ap {y : Binary64} {Y : ℝ} (hy : ApM 185 y Y) (h : 1 / 2 ^ 125 ≤ Y) :
    rndNW y = F32.rndWF y := by
  refine rndNW_eq hy.fin ?_
  have he := (abs_le.1 hy.err).1
  push_cast at he
  have := mul_le_mul_of_nonneg_right (by norm_num : (185 : ℝ) / 2 ^ 51 ≤ 1 / 2) hy.pos.le
  linarith only [he, this, h, show (1 : ℝ) / 2 ^ 125 = 2 * (1 / 2 ^ 126) by norm_num]

/-- `nrmW` of the `f64` expression. -/
def nrmWIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32 :=
  .note (.rem "The float nearest to a >= 2^-126, on the bits.") <|
  .let_ "b" (.bits64 a)
    (.ofBits (.trunc (.shr (.iadd (.iadd (v# 0) (.and (.shr (v# 0) 29) (.word 1#64)))
      (.word 0xc80000000fffffff#64)) 29)))

private theorem nrmWIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (nrmWIR a).evalM m pool ρ = rndNW (a.evalM m pool ρ) := by
  simp only [nrmWIR, Exp.evalM, Env.get]
  rfl

/-! ## The model in a mode -/

section
variable (m : Mode)

/-- `polF` in the mode `m`. -/
def polM (w q : Binary64) : Binary64 :=
  mul64M m w (add64M m (c64 k1) (mul64M m w (add64M m (c64 k2) (mul64M m w
    (sub64M m (c64 k6) (mul64M m q (sub64M m (c64 k30) (mul64M m q (c64 k42)))))))))

def asyM (z : Binary64) : Binary64 :=
  polM m (ExecFloat.Binary.div (c64 k1) z m)
    (mul64M m (ExecFloat.Binary.div (c64 k1) z m) (ExecFloat.Binary.div (c64 k1) z m))

/-- `termF` in the mode `m`. -/
def termM (x : Binary64) (c : Nat) : Binary64 :=
  ExecFloat.Binary.div (c64 k1) (mul64M m (add64M m x (c64 c)) (add64M m x (c64 c))) m

/-- `sumF` in the mode `m`. -/
def sumM (x : Binary64) : Binary64 :=
  add64M m (termM m x 0) (add64M m (termM m x k1) (add64M m (termM m x 0x4000000000000000)
    (add64M m (termM m x 0x4008000000000000) (add64M m (termM m x 0x4010000000000000)
      (add64M m (termM m x 0x4014000000000000) (add64M m (termM m x 0x4018000000000000)
        (add64M m (termM m x 0x401c000000000000) (asyM m (add64M m x (c64 k8))))))))))

/-- The program in the mode `m`. -/
noncomputable def anyF (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then
    if ux.toNat < (0x1f800001#32).toNat then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux.toNat < (0x41000000#32).toNat then rndNW (sumM m (extM m x))
    else if ux.toNat < (0x7e000000#32).toNat then rndNW (asyM m (extM m x))
    else F32.rndWF (asyM m (extM m x))
  else if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The program -/

/-- The program: `fn` with the last rounding on the words. -/
def anyIR : Exp [.f32] .f32 :=
  .note (.rem "The sum of fn in binary64 in the current mode, rounded to nearest on its words.") <|
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.ult (v# 0) (.word 0x1f800001#32))
      (.flag .overflow (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
      (.ite (.ult (v# 0) (.word 0x41000000#32))
        (.let_ "r" (.let_ "" (.ext (v# 1)) sumIR) (nrmWIR (v# 0)))
        (.let_ "r" (.let_ "" (.ext (v# 1)) asyIR)
          (.ite (.ult (v# 1) (.word 0x7e000000#32)) (nrmWIR (v# 0))
            (.note (.rem "From 2^125 on the float may be subnormal.") (F32.rndWIR (v# 0)))))))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

def anyFn : Fn1 := ⟨"mathri_trigammaf_p0_any", anyIR⟩

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF sumM asyM termM polM
  simp only [sumIR, asyIR, termIR, Exp.evalM, Env.get, F32.rndWIR_evalM, nrmWIR_evalM,
    decide_eq_true_eq]
  rfl

private theorem one64 : Fin64 (c64 k1) ∧ val (c64 k1) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := k1) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem small600 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 300 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big600 : (2 : ℝ) ^ 300 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **The series**, for `z` between `8` and `2^129`. -/
private theorem asy_ap (m : Mode) {z : Binary64} {Z : ℝ} (h : ApM 2 z Z) (h8 : 8 ≤ Z) (hi : Z ≤ 2 ^ 129) :
    ApM 177 (asyM m z) (G Z) := by
  obtain ⟨f1, v1⟩ := one64
  have hZ : 0 < Z := h.pos
  have hw := h.inv m (by norm_num) f1 v1
  have w1 : 1 / Z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
  have w0 : 1 / 2 ^ 129 ≤ 1 / Z := one_div_le_one_div_of_le hZ hi
  have eG : G Z = 1 / Z * (1 + 1 / Z * (1 / 2 + 1 / Z * (1 / 6 - 1 / Z * (1 / Z) *
      (1 / 30 - 1 / Z * (1 / Z) * (1 / 42))))) := by
    unfold G; field_simp; ring
  rw [eG]
  unfold asyM polM
  generalize 1 / Z = W at hw w1 w0 ⊢
  generalize ExecFloat.Binary.div (c64 k1) z m = w at hw ⊢
  have hW : 0 < W := hw.pos
  have s6 := small600
  have b6 := big600
  have q1 : W * W ≤ 1 / 64 := by
    have := mul_le_mul w1 w1 hW.le (by norm_num); linarith only [this]
  have q0 : 1 / 2 ^ 258 ≤ W * W := by
    have := mul_le_mul w0 w0 (by positivity) hW.le
    rwa [one_div_mul_one_div, ← pow_add] at this
  have b300 : (2 : ℝ) ≤ 2 ^ 300 := by norm_num
  have hq := hw.mul m hw (by norm_num) (by norm_num)
    (by linarith only [s6, q0, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 by norm_num])
    (by linarith only [b6, q1, b300])
  generalize W * W = Q at hq q1 q0 ⊢
  generalize mul64M m w w = q at hq ⊢
  have hQ : 0 < Q := hq.pos
  have lo0 : ∀ {r : ℝ}, 1 / 1000 ≤ r → 1 / 2 ^ 600 ≤ r := fun h =>
    s6.trans (le_trans (by norm_num) h)
  have hi0 : ∀ {r : ℝ}, r ≤ 2 → r ≤ 2 ^ 600 := fun h => h.trans (b300.trans b6)
  have c42 : ApM 1 (c64 k42) (1 / 42) := apm_const (q := 6862628003612184 / 2 ^ 58)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c30 : ApM 1 (c64 k30) (1 / 30) := apm_const (q := 4803839602528529 / 2 ^ 57)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c6 : ApM 1 (c64 k6) (1 / 6) := apm_const (q := 6004799503160661 / 2 ^ 55)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c2 : ApM 1 (c64 k2) (1 / 2) := apm_const (q := 1 / 2)
    (by decide +kernel) (by push_cast; norm_num) (lo0 (by norm_num)) (hi0 (by norm_num))
  have c1 : ApM 1 (c64 k1) 1 := apm_const (q := 1)
    (by decide +kernel) (by push_cast; norm_num) (lo0 (by norm_num)) (hi0 (by norm_num))
  have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 42) := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 40) := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 129 * (1 / 10) := by norm_num
  -- `Q/42 ≤ 1/2688`
  have a1 := hq.mul m c42 (by norm_num) (by norm_num) (by linarith only [q0, s6, t])
    (hi0 (by linarith only [q1]))
  have a2 := (c30.mono (show 1 ≤ 13 by norm_num)).sub m (a1.mono (by norm_num)) (by norm_num)
    (by linarith only [q1])
  have b2 : 1 / 40 ≤ 1 / 30 - Q * (1 / 42) ∧ 1 / 30 - Q * (1 / 42) ≤ 1 / 30 :=
    ⟨by linarith only [q1], by linarith only [hQ]⟩
  generalize 1 / 30 - Q * (1 / 42) = B at a2 b2 ⊢
  generalize sub64M m (c64 k30) (mul64M m q (c64 k42)) = b at a2 ⊢
  have m1 : 1 / 2 ^ 258 * (1 / 40) ≤ Q * B := mul_le_mul q0 b2.1 (by norm_num) hQ.le
  have m2 : Q * B ≤ 1 / 64 * (1 / 30) := mul_le_mul q1 b2.2 (by linarith only [b2.1]) (by norm_num)
  have a3 := hq.mul m a2 (by norm_num) (by norm_num) (by linarith only [m1, s6, t2])
    (hi0 (by linarith only [m2]))
  have a4 := (c6.mono (show 1 ≤ 52 by norm_num)).sub m (a3.mono (by norm_num)) (by norm_num)
    (by linarith only [m2])
  have b4 : 1 / 8 ≤ 1 / 6 - Q * B ∧ 1 / 6 - Q * B ≤ 1 / 6 := by
    have : 0 < Q * B := lt_of_lt_of_le (by positivity) m1
    exact ⟨by linarith only [m2], by linarith only [this]⟩
  generalize 1 / 6 - Q * B = C at a4 b4 ⊢
  generalize sub64M m (c64 k6) (mul64M m q b) = c at a4 ⊢
  have n1 : 1 / 2 ^ 129 * (1 / 8) ≤ W * C := mul_le_mul w0 b4.1 (by norm_num) hW.le
  have n2 : W * C ≤ 1 / 8 * (1 / 6) := mul_le_mul w1 b4.2 (by linarith only [b4.1]) (by norm_num)
  have a5 := hw.mul m a4 (by norm_num) (by norm_num) (by linarith only [n1, s6, t3]) (hi0 (by linarith only [n2]))
  have a6 := (c2.mono (show 1 ≤ 163 by norm_num)).add m (a5.mono (by norm_num)) (by norm_num)
    (hi0 (by linarith only [n2]))
  have b6' : 1 / 2 ≤ 1 / 2 + W * C ∧ 1 / 2 + W * C ≤ 1 := by
    have : 0 < W * C := lt_of_lt_of_le (by positivity) n1
    exact ⟨by linarith only [this], by linarith only [n2]⟩
  generalize 1 / 2 + W * C = D at a6 b6' ⊢
  generalize add64M m (c64 k2) (mul64M m w c) = d at a6 ⊢
  have p1 : 1 / 2 ^ 129 * (1 / 2) ≤ W * D := mul_le_mul w0 b6'.1 (by norm_num) hW.le
  have p2 : W * D ≤ 1 / 8 * 1 := mul_le_mul w1 b6'.2 (by linarith only [b6'.1]) (by norm_num)
  have a7 := hw.mul m a6 (by norm_num) (by norm_num) (by linarith only [p1, s6, t3]) (hi0 (by linarith only [p2]))
  have a8 := (c1.mono (show 1 ≤ 170 by norm_num)).add m (a7.mono (by norm_num)) (by norm_num)
    (hi0 (by linarith only [p2]))
  have b8 : 1 ≤ 1 + W * D ∧ 1 + W * D ≤ 2 := by
    have : 0 < W * D := lt_of_lt_of_le (by positivity) p1
    exact ⟨by linarith only [this], by linarith only [p2]⟩
  generalize 1 + W * D = F at a8 b8 ⊢
  generalize add64M m (c64 k1) (mul64M m w d) = f at a8 ⊢
  have r1 : 1 / 2 ^ 129 * 1 ≤ W * F := mul_le_mul w0 b8.1 (by norm_num) hW.le
  have r2 : W * F ≤ 1 / 8 * 2 := mul_le_mul w1 b8.2 (by linarith only [b8.1]) (by norm_num)
  exact (hw.mul m a8 (by norm_num) (by norm_num) (by linarith only [r1, s6, t3])
    (hi0 (by linarith only [r2]))).mono (by norm_num)

/-! ## The sum below `8` -/

private theorem shift_ap (m : Mode) {x : Binary64} {X : ℝ} (hx : ApM 0 x X) (h8 : X ≤ 8) {w n : ℕ}
    (hw : decodes w n = true) (hn : n ≤ 8) : ApM 2 (add64M m x (c64 w)) (X + n) := by
  obtain ⟨f, v⟩ := of_decodes hw
  have hX := hx.pos
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have b6 := big600
  have hi : X + n ≤ 2 ^ 600 := by linarith only [h8, hn', b6, show (16 : ℝ) ≤ 2 ^ 300 by norm_num]
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · -- `x + 0`: the bound of one rounding, from the grid
    have hvx : val x = X := by have := hx.err; simp at this; linarith only [this]
    have v0 : val (c64 w) = 0 := by rw [v]; norm_num
    have hs : val x + val (c64 w) = val x := by rw [v0, add_zero]
    obtain ⟨fs, av⟩ := addM_spec m hx.fin f (by
      rw [hs, hvx, abs_of_pos hX]
      exact (h8.trans (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℤ))).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    refine ⟨fs, by push_cast; linarith only [hx.lo], hi, ?_⟩
    have hv : val (add64M m x (c64 w)) = X := by
      change val (ExecFloat.Binary.add x (c64 w) m) = X
      rw [av, hs, roundAtM_of_onGrid m (onGrid_val hx.fin), hvx]
    rw [hv]; push_cast; simp; positivity
  · have hc : ApM 0 (c64 w) (n : ℝ) := apm_exact f (by rw [v]; norm_num)
      (by have : (1 : ℝ) ≤ n := by exact_mod_cast h0
          exact le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) this)
      (by linarith only [hi, hX])
    exact (hx.add m hc (by norm_num) hi).mono (by norm_num)

/-- One term added to a sum. -/
private theorem step_ap (m : Mode) {x t : Binary64} {X T U : ℝ} {k : ℕ} (hx : ApM 0 x X) (h8 : X ≤ 8)
    (hlo : 1 / 2 ^ 64 ≤ X) {w n : ℕ} (hw : decodes w n = true) (hn : n ≤ 8) (ht : ApM k t T)
    (hk : 8 ≤ k) (hk' : k ≤ 1000) (hT : T ≤ U) (hU : U ≤ 2 ^ 200) :
    ApM (k + 1) (add64M m (termM m x w) t) (1 / (X + n) ^ 2 + T) ∧ 1 / (X + n) ^ 2 + T ≤ 2 ^ 128 + U := by
  obtain ⟨f1, v1⟩ := one64
  have a := shift_ap m hx h8 hw hn
  have s6 := small600
  have b6 := big600
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have l : 1 / 2 ^ 64 ≤ X + n := by linarith only [hlo, hn0]
  have u' : X + n ≤ 16 := by linarith only [h8, hn']
  have l2 : 1 / 2 ^ 128 ≤ (X + n) * (X + n) := by
    have := mul_le_mul l l (by positivity) a.pos.le
    linarith only [this, show (1 : ℝ) / 2 ^ 64 * (1 / 2 ^ 64) = 1 / 2 ^ 128 by norm_num]
  have u2 : (X + n) * (X + n) ≤ 16 * 16 := mul_le_mul u' u' a.pos.le (by norm_num)
  have mm := a.mul m a (by norm_num) (by norm_num)
    (by linarith only [l2, s6, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 128 by norm_num])
    (by linarith only [u2, b6, show (256 : ℝ) ≤ 2 ^ 300 by norm_num])
  have i := mm.inv m (by norm_num) f1 v1
  have e : 1 / (X + n) ^ 2 = 1 / ((X + n) * (X + n)) := by rw [sq]
  have hb : 1 / ((X + n) * (X + n)) ≤ 2 ^ 128 := by
    rw [div_le_iff₀ mm.pos]
    have := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    linarith only [this, show (2 : ℝ) ^ 128 * (1 / 2 ^ 128) = 1 by norm_num]
  rw [e]
  have hs : 1 / ((X + n) * (X + n)) + T ≤ 2 ^ 128 + U := by linarith only [hb, hT]
  exact ⟨(i.mono (by omega)).add m ht hk' (by
    linarith only [hs, hU, b6, show (2 : ℝ) ^ 128 + 2 ^ 200 ≤ 2 ^ 300 by norm_num]), hs⟩

/-- **The sum below `8`** and the bound of its truncation. -/
private theorem sum_ap (m : Mode) {x : Binary64} {X : ℝ} (hx : ApM 0 x X) (h8 : X ≤ 8) (hlo : 1 / 2 ^ 64 ≤ X) :
    ∃ Y, ApM 185 (sumM m x) Y ∧ psi1 X ≤ Y ∧ Y ≤ psi1 X + 1 / 2 ^ 28 * psi1 X := by
  have hX := hx.pos
  have hz := shift_ap m hx h8 (w := k8) (n := 8) (by decide +kernel) le_rfl
  have hL := psi1_large (z := X + (8 : ℕ)) (by push_cast; linarith only [hX])
  have a0 := asy_ap m hz (by push_cast; linarith only [hX])
    (by push_cast; linarith only [h8, show (16 : ℝ) ≤ 2 ^ 129 by norm_num])
  obtain ⟨a1, u1⟩ := step_ap m hx h8 hlo (w := 0x401c000000000000) (n := 7) (by decide +kernel)
    (by norm_num) a0 (by norm_num) (by norm_num) hL.2.2.2 (by norm_num)
  obtain ⟨a2, u2⟩ := step_ap m hx h8 hlo (w := 0x4018000000000000) (n := 6) (by decide +kernel)
    (by norm_num) a1 (by norm_num) (by norm_num) u1 (by norm_num)
  obtain ⟨a3, u3⟩ := step_ap m hx h8 hlo (w := 0x4014000000000000) (n := 5) (by decide +kernel)
    (by norm_num) a2 (by norm_num) (by norm_num) u2 (by norm_num)
  obtain ⟨a4, u4⟩ := step_ap m hx h8 hlo (w := 0x4010000000000000) (n := 4) (by decide +kernel)
    (by norm_num) a3 (by norm_num) (by norm_num) u3 (by norm_num)
  obtain ⟨a5, u5⟩ := step_ap m hx h8 hlo (w := 0x4008000000000000) (n := 3) (by decide +kernel)
    (by norm_num) a4 (by norm_num) (by norm_num) u4 (by norm_num)
  obtain ⟨a6, u6⟩ := step_ap m hx h8 hlo (w := 0x4000000000000000) (n := 2) (by decide +kernel)
    (by norm_num) a5 (by norm_num) (by norm_num) u5 (by norm_num)
  obtain ⟨a7, u7⟩ := step_ap m hx h8 hlo (w := k1) (n := 1) (by decide +kernel)
    (by norm_num) a6 (by norm_num) (by norm_num) u6 (by norm_num)
  obtain ⟨a8, -⟩ := step_ap m hx h8 hlo (w := 0) (n := 0) (by decide +kernel)
    (by norm_num) a7 (by norm_num) (by norm_num) u7 (by norm_num)
  refine ⟨_, a8, ?_⟩
  -- the recurrence, eight times
  have r0 := psi1_step hX
  have r1 := psi1_step (x := X + 1) (by linarith only [hX])
  have r2 := psi1_step (x := X + 2) (by linarith only [hX])
  have r3 := psi1_step (x := X + 3) (by linarith only [hX])
  have r4 := psi1_step (x := X + 4) (by linarith only [hX])
  have r5 := psi1_step (x := X + 5) (by linarith only [hX])
  have r6 := psi1_step (x := X + 6) (by linarith only [hX])
  have r7 := psi1_step (x := X + 7) (by linarith only [hX])
  rw [show X + 1 + 1 = X + 2 by ring] at r1
  rw [show X + 2 + 1 = X + 3 by ring] at r2
  rw [show X + 3 + 1 = X + 4 by ring] at r3
  rw [show X + 4 + 1 = X + 5 by ring] at r4
  rw [show X + 5 + 1 = X + 6 by ring] at r5
  rw [show X + 6 + 1 = X + 7 by ring] at r6
  rw [show X + 7 + 1 = X + 8 by ring] at r7
  have p : ∀ {y : ℝ}, 0 ≤ 1 / y ^ 2 := fun {y} => by positivity
  have g0 := p (y := X)
  have g1 := p (y := X + 1)
  have g2 := p (y := X + 2)
  have g3 := p (y := X + 3)
  have g4 := p (y := X + 4)
  have g5 := p (y := X + 5)
  have g6 := p (y := X + 6)
  have g7 := p (y := X + 7)
  push_cast at hL ⊢
  rw [add_zero]
  obtain ⟨l1, l2, l3, -⟩ := hL
  have hle : psi1 (X + 8) ≤ psi1 X := by
    linarith only [r0, r1, r2, r3, r4, r5, r6, r7, g0, g1, g2, g3, g4, g5, g6, g7]
  have h28 : 1 / 2 ^ 28 * (1 / (X + 8)) ≤ 1 / 2 ^ 28 * psi1 X :=
    mul_le_mul_of_nonneg_left (l1.trans hle) (by positivity)
  exact ⟨by linarith only [r0, r1, r2, r3, r4, r5, r6, r7, l2],
    by linarith only [r0, r1, r2, r3, r4, r5, r6, r7, l3, h28]⟩

/-! ## The function -/

/-- The last rounding. -/
private theorem last {y : Binary64} {Y v : ℝ} (hy : ApM 185 y Y) (h1 : v ≤ Y)
    (h2 : Y ≤ v + 1 / 2 ^ 28 * v) (hv : 0 < v) (hm : v ≤ 2 ^ 128 - 2 ^ 105) :
    F32.Fin32 (F32.rndWF y) ∧ |F32.val (F32.rndWF y) - v| ≤ F32.ulp v := by
  have he := hy.err
  push_cast at he
  have hd2 : |val y - v| ≤ 1 / 2 ^ 26 * v := by
    have := abs_add_le (val y - Y) (Y - v)
    rw [show val y - Y + (Y - v) = val y - v by ring, abs_of_nonneg (sub_nonneg.2 h1)] at this
    linarith only [this, he, h2, hv]
  have hr : |val y| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]
    have := abs_sub_abs_le_abs_sub (val y) v
    rw [abs_of_pos hv] at this
    linarith only [this, hd2, hm, show (2 : ℝ) ^ 128 - 2 ^ 105 + 1 / 2 ^ 26 * (2 ^ 128 - 2 ^ 105) ≤
      16777215 * 2 ^ 104 by norm_num]
  refine rndW_faithful_max hy.fin hr (hd2.trans ?_)
  rw [abs_of_pos hv]
  exact mul_le_mul_of_nonneg_right (by norm_num) hv.le

private theorem word_nat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
  F32.word32_toNat x

private theorem test_nat {w : ℕ} (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ w ∧ w < 0x7f800000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (1 : ℕ) % 2 ^ 32 = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

private theorem not_pos_nan (m : Mode) {x : Binary32} (h31 : 2 ^ 31 < ExecFloat.Binary.toNatBits x ∨
    2 ^ 31 - 2 ^ 23 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ExecFloat.Binary.isNaN (anyF m x) = true := by
  have hw := F32.bits32_lt x
  unfold anyF
  dsimp only
  rw [ite_eq_right (fun h => by have := (test_nat hw).1 h; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [F32.word_abs_toNat _ hw] at this
      simp at this; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [word_nat] at this
      simp at this; omega)]
  decide

/-- **`trigammaf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : TrigammaSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  refine ⟨fun x hx h0 => ?_, by cases m <;> decide +kernel, by cases m <;> decide +kernel,
    by cases m <;> decide +kernel,
    fun x hx h0 => ?_, by cases m <;> decide +kernel, fun x hx => ?_⟩
  · have hw := F32.bits32_lt x
    obtain ⟨w1, w2⟩ := F32.word_pos hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := by omega
    have ha : |F32.val x| = F32.val x := abs_of_pos h0
    have hpsi := psi1_pos h0
    have hv0 : 0 < psi1 (F32.val x) := lt_trans (by positivity) hpsi
    have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    rw [abs_of_pos hv0, zpow_zero, one_mul]
    unfold anyF
    dsimp only
    rw [ite_eq_left ((test_nat hw).2 (by omega)), word_nat,
      show (0x1f800001#32).toNat = 0x1f800001 from rfl, show (0x41000000#32).toNat = 0x41000000 from rfl,
      show (0x7e000000#32).toNat = 0x7e000000 from rfl]
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x1f800001
    · -- the overflow
      rw [ite_eq_left hs]
      have hle : F32.val x ≤ 1 / 2 ^ 64 := by
        have hc := F32.word_cmp32 hx (c := 0x1f800000) (by norm_num)
        rw [show F32.wordAbs32 0x1f800000 = 1 / 2 ^ 64 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x1f800000 with h | h
        · exact (hc.1 h).le
        · exact (hc.2.1 (by omega)).le
      have hbig : 2 ^ 128 ≤ 1 / F32.val x ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ h0.le hle 2
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 128)
        linarith only [h2, show (2 : ℝ) ^ 128 * (1 / 2 ^ 64) ^ 2 = 1 by norm_num]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · exfalso; rw [hmax] at h; linarith only [h, hpsi, hbig, show (0 : ℝ) < 2 ^ 104 by norm_num]
      · unfold Mathri.Tgamma.Ovf
        rw [ite_eq_left hv0]
        exact Or.inl (by decide +kernel)
    rw [ite_eq_right hs]
    have hlo : (1 + 1 / 2 ^ 23) / 2 ^ 64 ≤ F32.val x := by
      have hc := F32.word_cmp32 hx (c := 0x1f800001) (by norm_num)
      rw [show F32.wordAbs32 0x1f800001 = (1 + 1 / 2 ^ 23) / 2 ^ 64 by unfold F32.wordAbs32; norm_num,
        hm, ha] at hc
      rcases Nat.lt_or_ge 0x1f800001 (ExecFloat.Binary.toNatBits x) with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨fx, vx⟩ := extM_spec m hx
    have hx128 : F32.val x ≤ 2 ^ 128 := by
      have := F32.abs_val_lt x hx; rw [ha] at this; exact_mod_cast this.le
    have hap : ApM 0 (extM m x) (F32.val x) := apm_exact fx vx
      (small600.trans (le_trans (by norm_num) hlo))
      (hx128.trans ((by norm_num : (2 : ℝ) ^ 128 ≤ 2 ^ 300).trans big600))
    -- no overflow
    have hno : psi1 (F32.val x) ≤ 2 ^ 128 - 2 ^ 105 := by
      have h1 : 1 / F32.val x ^ 2 ≤ 2 ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 := by
        have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
        refine this.trans (le_of_eq ?_)
        field_simp
      have h2 : (2 : ℝ) ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 ≤ 2 ^ 128 - 2 ^ 105 - 1000 := by
        rw [div_le_iff₀ (by positivity)]; norm_num
      have h3 : psi1 (F32.val x + 1) ≤ 1000 := by
        have h4 : 1 ≤ F32.val x + 1 := by linarith only [h0]
        have hp : ∀ n : ℕ, 1 / (F32.val x + 1) ^ n ≤ 1 := fun n =>
          (div_le_one (by positivity)).2 (one_le_pow₀ h4)
        have hG := psi1_le (z := F32.val x + 1) (by linarith only [h4])
        have e : G (F32.val x + 1) = 1 / (F32.val x + 1) ^ 1 + 1 / 2 * (1 / (F32.val x + 1) ^ 2) +
            1 / 6 * (1 / (F32.val x + 1) ^ 3) - 1 / 30 * (1 / (F32.val x + 1) ^ 5) +
              1 / 42 * (1 / (F32.val x + 1) ^ 7) := by unfold G; field_simp
        have h5 : 0 ≤ 1 / (F32.val x + 1) ^ 5 := by positivity
        rw [e] at hG
        linarith only [hG, hp 1, hp 2, hp 3, hp 7, h5]
      rw [psi1_step h0]
      linarith only [h1, h2, h3]
    have key : F32.Fin32 (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndNW (sumM m (extM m x))
          else if ExecFloat.Binary.toNatBits x < 0x7e000000 then rndNW (asyM m (extM m x))
          else F32.rndWF (asyM m (extM m x))) ∧
        |F32.val (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndNW (sumM m (extM m x))
          else if ExecFloat.Binary.toNatBits x < 0x7e000000 then rndNW (asyM m (extM m x))
          else F32.rndWF (asyM m (extM m x))) - psi1 (F32.val x)| ≤ F32.ulp (psi1 (F32.val x)) := by
      have hc := F32.word_cmp32 hx (c := 0x41000000) (by norm_num)
      rw [show F32.wordAbs32 0x41000000 = 8 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
      by_cases h8 : ExecFloat.Binary.toNatBits x < 0x41000000
      · rw [ite_eq_left h8]
        obtain ⟨Y, y1, y2, y3⟩ := sum_ap m hap (hc.1 h8).le (le_trans (by norm_num) hlo)
        have big : 1 / 2 ^ 125 ≤ Y := by
          refine le_trans ?_ (hpsi.le.trans y2)
          have := one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ h0.le (hc.1 h8).le 2)
          exact le_trans (by norm_num) this
        rw [rndNW_ap y1 big]
        exact last y1 y2 y3 hv0 hno
      · rw [ite_eq_right h8]
        have h8' : 8 ≤ F32.val x := by
          rcases (not_lt.1 h8).eq_or_lt with h | h
          · exact (hc.2.1 h.symm).ge
          · exact (hc.2.2 h).le
        obtain ⟨l1, l2, l3, -⟩ := psi1_large h8'
        have a := asy_ap m (hap.mono (by norm_num)) h8' (hx128.trans (by norm_num))
        have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 28)
        have l := last (a.mono (by norm_num : 177 ≤ 185)) l2 (by linarith only [l3, this]) hv0 hno
        by_cases hb : ExecFloat.Binary.toNatBits x < 0x7e000000
        · rw [ite_eq_left hb]
          have c := F32.word_cmp32 hx (c := 0x7e000000) (by norm_num)
          rw [show F32.wordAbs32 0x7e000000 = 2 ^ 125 by unfold F32.wordAbs32; norm_num, hm, ha] at c
          have big : 1 / 2 ^ 125 ≤ G (F32.val x) :=
            (one_div_le_one_div_of_le h0 (c.1 hb).le).trans (l1.trans l2)
          rw [rndNW_ap (a.mono (by norm_num)) big]
          exact l
        · rw [ite_eq_right hb]; exact l
    exact ⟨fun _ => key, fun h => absurd h (not_lt.2 (by
      rw [hmax]; linarith only [hno, show (2 : ℝ) ^ 104 ≤ 2 ^ 105 by norm_num]))⟩
  · refine not_pos_nan m (Or.inl ?_)
    have h1 := F32.word_neg hx h0
    rcases h1.eq_or_lt with h | h
    · exact absurd ((F32.val_word_sign x hx).2.2.2 (by rw [← h]; rfl)) h0.ne
    · exact h
  · have hn := F32.nan_ax hx
    have hw := F32.bits32_lt x
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    exact not_pos_nan m (by omega)

/-! ## The registrations -/

def certified : CertifiedTrigammaf where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := trigammaf
  onRun f a := match a with
    | .cr => False
    | .p n => TrigammaSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofTrigammaf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Any.anyFn_spec"

theorem trigammaf_alt_any (p : CertifiedTrigammaf) (hp : (0 : ℤ) = p.p) (m : Mode) :
    TrigammaSpec32 (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of both ladders. -/
def altP0 : AltMode32 where
  F := trigammaf
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofTrigammaf Trigamma.F32.P0.Gen.certified
  alt := alt
  anyMode := trigammaf_alt_any Trigamma.F32.P0.Gen.certified rfl
  theorem_ := "Mathri.Special.Trigamma.F32.P0.Any.trigammaf_alt_any"

end Mathri.Special.Trigamma.F32.P0.Any
