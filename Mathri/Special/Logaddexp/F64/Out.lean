/-
The accurate path of the binary64 `logaddexp` as one C function of `(m, M, o)` (`coldIR`), for `M = max(x, y) < 0`,
`m = min(x, y)`, where `e^m + e^M - 1 = S` is small against `|M|`: the words of `Mathri.Special.Logaddexp.F64.AccLin`,
then

    hi + lo ~= 2^400·S,    s + r = hi + lo        exactly (2Sum)
    P = 2^-400·s                                  the result below 2^-64
    P + (2^-400·r + (log(1 + P) - P))             from there on, with `log1pmx`'s kernel

`M` is `2^400` times the maximum for `o = -336`, itself for `o = 64`. The result is within an ulp and
`2^-184·|max(x, y)|` of `log(1 + S)` (`out_spec`).
-/
module

public import Mathri.Special.Logaddexp.F64.AccLin
public import Mathri.Special.Log1pmx.F64.Near
public import Mathri.F64.TwoSum
public import Mathri.F64.Word
public import Mathri.F64.Cvt
import Mathri.Special.Logaddexp.F64.Round
import Mathri.Special.Log1pmx.F64.NearErr
import Mathri.Special.Log1pmx.Real
import Mathri.Log1p.Real
import Mathri.Special.F64.UlpRel
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.Sin.F64.PHR

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Log1pmx (log1pmxR)
open Mathri.Special.Log1pmx.F64 (nearF nearIR)

set_option exponentiation.threshold 2500

/-- The words of `2^-400` and `2^-64`. -/
def wM400 : Nat := 0x26f0000000000000
def wM64 : BitVec 64 := 0x3bf0000000000000#64

/-- `2^(n - 1023)`. -/
def powW (n : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (n <<< 52).toNat

/-- The result from the words of the accurate path. -/
def outF (b : Bool) (sg w0 w1 k e : BitVec 64) : Binary64 :=
  let ke := k + e
  let s := t2s (cvt64F w1 * powW (ke + 124#64)) (cvt64F w0 * powW (ke + 92#64))
  let c := if sg = 0#64 then d64 wM400 else -d64 wM400
  let P := s.1 * c
  if (absW P).toNat < wM64.toNat then P else P + (s.2 * c + nearF b P)

/-- The end of the names of the C functions that depend on `b`. -/
def sfx (b : Bool) : String := if b then "" else "_nofma"

/-- `outF` on `[k, w1, w0, sg, i, a, e]`. -/
def outIR (b : Bool) : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .u64] .f64 :=
  .let_ "ke" (.iadd (v# 0) (v# 6))
  -- [ke, k, w1, w0, sg, i, a, e]
  (.note (.rem "2^400*(e^min + e^max - 1) = hi + lo = s + r, but for the sign.")
  <| .let_ "hi" (.mul64 (.cvt64 (v# 2)) (.ofBits64 (.shl (.iadd (v# 0) (.word 124#64)) 52)))
  -- [lo, hi, ke, k, w1, w0, sg, …]
  (.let_ "lo" (.mul64 (.cvt64 (v# 4)) (.ofBits64 (.shl (.iadd (v# 1) (.word 92#64)) 52)))
  -- [s, lo, hi, …], [t, s, lo, hi, …], [r, t, s, lo, hi, ke, k, w1, w0, sg, …]
  (.let_ "s" (.add64 (v# 1) (v# 0))
  (.let_ "t" (.sub64 (v# 0) (v# 2))
  (.let_ "r" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
  -- [c, r, t, s, …], [P, c, r, t, s, …]
  (.let_ "c" (.ite (.eq (v# 9) (.word 0#64)) (.f64 wM400) (.neg64 (.f64 wM400)))
  (.let_ "P" (.mul64 (v# 3) (v# 0))
  (.let_ "w" (.bits64 (v# 0))
  (.let_ "aP" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wM64)) (v# 2)
    (.note (.rem "log(1 + P + r) = P + (r + (log(1 + P) - P)).")
    <| .add64 (v# 2) (.add64 (.mul64 (v# 4) (v# 3))
      (.call (ps := [.f64, .u64, .u64]) ("logaddexp_near" ++ sfx b) .cold (nearIR b)
        (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))))))))))))

theorem outIR_eval (b : Bool) (pool : Nat → Binary32) (i a e sg w0 w1 k : BitVec 64) :
    (outIR b).evalP pool (.cons k (.cons w1 (.cons w0 (.cons sg (.cons i (.cons a (.cons e .nil))))))) =
      outF b sg w0 w1 k e := by
  have h := fun x : Binary64 => Mathri.Special.Log1pmx.F64.nearIR_eval b pool (absW x) x
  simp only [absW, bits64] at h
  unfold outIR outF
  simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, h, decide_eq_true_eq]
  rfl

/-! ## The bound -/

/-- The words `n·2^52`. -/
private theorem pow_word {n m : ℕ} (hm : m = n * 2 ^ 52) (h1 : 1 ≤ n) (h2 : n ≤ 2046) :
    Fin64 (ExecFloat.Binary.ofNatBits m : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits m : Binary64) = 2 ^ ((n : ℤ) - 1023) := by
  have b := toNatBits_ofNatBits64 m (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits m : Binary64) := fin_ofNatBits m (by omega) (by omega)
  refine ⟨f, ?_⟩
  have m1 : m < 2 ^ 63 := by omega
  have v := val_word f (by rw [b, Nat.mod_eq_of_lt m1]; omega)
  rw [b, ite_eq_left m1, one_mul, Nat.mod_eq_of_lt m1] at v
  rw [v]
  unfold wordAbs
  have d1 : m % 2 ^ 52 = 0 := by omega
  have d2 : m / 2 ^ 52 = n := by omega
  rw [d1, d2, Nat.add_zero, show ((2 ^ 52 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

private theorem powW_spec {w : BitVec 64} {n : ℕ} (hw : w.toNat = n) (h1 : 1 ≤ n) (h2 : n ≤ 2046) :
    Fin64 (powW w) ∧ val (powW w) = 2 ^ ((n : ℤ) - 1023) := by
  refine pow_word ?_ h1 h2
  rw [BitVec.toNat_shiftLeft, hw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

/-- `log(1 + S)` from `P + r + near(P)`. -/
private theorem out_real {S P r n q t : ℝ} (hS : |S| ≤ 1 / 40) (hP : |P + r - S| ≤ |S| / 2 ^ 61 + t)
    (hr : |r| ≤ |P| / 2 ^ 51) (hn : |n - log1pmxR P| ≤ 1 / 2 ^ 52 * |log1pmxR P| + 1 / 2 ^ 500)
    (h64 : 1 / 2 ^ 64 ≤ |P|) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 100) (hq : |q - (r + n)| ≤ |r + n| / 2 ^ 53 + 1 / 2 ^ 200) :
    |P + q - Real.log (1 + S)| ≤ |Real.log (1 + S)| / 2 ^ 55 + 2 * t := by
  have h500 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have p0 := abs_nonneg P
  have dP : |S - P| ≤ |P| * (9 / 16) / 2 ^ 50 + 2 * t := by
    have a := abs_sub_abs_le_abs_sub S P
    have b := abs_sub (P + r - S) r
    rw [show P + r - S - r = -(S - P) by ring, abs_neg] at b
    linarith only [a, b, hP, hr, p0, ht]
  have SP := abs_sub_abs_le_abs_sub S P
  have PS := abs_sub_abs_le_abs_sub P S
  rw [abs_sub_comm P S] at PS
  have hP1 : |P| ≤ 1 / 39 := by linarith only [PS, dP, hS, ht1, p0]
  have hp1 : 38 / 39 ≤ 1 + P := by linarith only [neg_abs_le P, hP1]
  -- `log(1 + S) = log(1 + P) + log(1 + ε)`
  set ε := (S - P) / (1 + P) with hε
  have e1 : |ε - (S - P)| ≤ |S - P| / 37 := by
    rw [show ε - (S - P) = -((S - P) * P / (1 + P)) by rw [hε]; field_simp; ring, abs_neg, abs_div,
      abs_of_pos (by linarith only [hp1] : 0 < 1 + P), div_le_iff₀ (by linarith only [hp1]), abs_mul]
    have := mul_le_mul_of_nonneg_left hP1 (abs_nonneg (S - P))
    have := mul_le_mul_of_nonneg_left hp1 (abs_nonneg (S - P))
    linarith only [this, mul_le_mul_of_nonneg_left hP1 (abs_nonneg (S - P)), abs_nonneg (S - P)]
  have e1' : |ε - (S - P)| ≤ |P| * (9 / 16) / 2 ^ 50 / 37 + 2 * t / 37 := by linarith only [e1, dP]
  have e2 : |ε| ≤ 1 / 2 ^ 54 := by
    have := abs_sub_abs_le_abs_sub ε (S - P); linarith only [this, e1, dP, hP1, ht1]
  have e3 := Mathri.Log1p.log1p_lin (x := ε) (e2.trans (by norm_num))
  have e4 : 2 * ε ^ 2 ≤ |ε| / 2 ^ 53 := by
    rw [← sq_abs]; have := mul_le_mul_of_nonneg_left e2 (abs_nonneg ε); linarith only [this]
  have e5 : |ε| ≤ |P| / 2 ^ 49 + 4 * t := by
    have := abs_sub_abs_le_abs_sub ε (S - P); linarith only [this, e1', dP, p0, ht]
  have hL : Real.log (1 + S) = Real.log (1 + P) + Real.log (1 + ε) := by
    rw [← Real.log_mul (by linarith only [hp1]) (by have := (abs_le.1 e2).1; intro h; linarith only [this, h])]
    congr 1; rw [hε]; field_simp; ring
  -- the kernel
  have n1 := Mathri.Special.Log1pmx.sq_near (x := P) (hP1.trans (by norm_num))
  have n2 : P ^ 2 ≤ |P| / 39 := by
    rw [← sq_abs]; have := mul_le_mul_of_nonneg_left hP1 p0; linarith only [this]
  have n3 : |log1pmxR P| ≤ |P| / 75 := by
    have a : P ^ 2 * (|P| / 2) ≤ |P| / 39 * (1 / 78) :=
      mul_le_mul n2 (by linarith only [hP1]) (by linarith only [p0]) (by linarith only [p0])
    have := abs_le.1 n1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, a, n2, p0, sq_nonneg P]
  have hlp : log1pmxR P = Real.log (1 + P) - P := rfl
  have hLS := Mathri.Log1p.log1p_lin (x := S) (hS.trans (by norm_num))
  have hLS2 : 2 * S ^ 2 ≤ |S| / 20 := by
    rw [← sq_abs]; have := mul_le_mul_of_nonneg_left hS (abs_nonneg S); linarith only [this]
  have hSL : |S| ≤ 20 / 19 * |Real.log (1 + S)| := by
    have := abs_sub_abs_le_abs_sub S (Real.log (1 + S))
    rw [abs_sub_comm S] at this; linarith only [this, hLS, hLS2]
  have hrn : |r + n| ≤ |P| / 74 := by
    have a := abs_add_le r n
    have b := abs_sub_abs_le_abs_sub n (log1pmxR P)
    linarith only [a, b, hn, n3, hr, h64, h500, p0, show (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 64 * (1 / 2 ^ 136) by norm_num]
  have s200 : (1 : ℝ) / 2 ^ 200 ≤ |P| / 2 ^ 136 := by
    rw [show (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 64 / 2 ^ 136 by norm_num]
    exact div_le_div_of_nonneg_right h64 (by positivity)
  have key : P + q - Real.log (1 + S) = (P + r - S) + (n - log1pmxR P) + (q - (r + n)) -
      (ε - (S - P)) - (Real.log (1 + ε) - ε) := by rw [hL, hlp]; ring
  rw [key]
  have t1 := abs_sub ((P + r - S) + (n - log1pmxR P) + (q - (r + n)) - (ε - (S - P))) (Real.log (1 + ε) - ε)
  have t2 := abs_sub ((P + r - S) + (n - log1pmxR P) + (q - (r + n))) (ε - (S - P))
  have t3 := abs_add_le ((P + r - S) + (n - log1pmxR P)) (q - (r + n))
  have t4 := abs_add_le (P + r - S) (n - log1pmxR P)
  have hPS : |P| ≤ |S| * (1 + 1 / 2 ^ 40) + 3 * t := by linarith only [PS, dP, p0, ht]
  linarith only [t1, t2, t3, t4, hP, hn, n3, hq, hrn, e1', e3, e4, e5, hPS, hSL, s200, h500, ht, p0]

/-- `L = log(1 + S)` below `2^-63`. -/
private theorem small_real {S z t : ℝ} (hS : |S| ≤ 1 / 2 ^ 62) (hz : |z - S| ≤ |S| / 2 ^ 62 + t) :
    |z - Real.log (1 + S)| ≤ |Real.log (1 + S)| / 2 ^ 58 + t := by
  have hLS := Mathri.Log1p.log1p_lin (x := S) (hS.trans (by norm_num))
  have hLS2 : 2 * S ^ 2 ≤ |S| / 2 ^ 61 := by
    rw [← sq_abs]; have := mul_le_mul_of_nonneg_left hS (abs_nonneg S); linarith only [this]
  have a := abs_sub_abs_le_abs_sub S (Real.log (1 + S))
  have b := abs_sub_le z S (Real.log (1 + S))
  rw [abs_sub_comm S] at a b
  linarith only [a, b, hLS, hLS2, hz, abs_nonneg S]

/-- One half of the output's word, scaled. -/
private theorem half_spec {n m : ℕ} {w v : BitVec 64} (hw : w.toNat = n) (hn : n < 2 ^ 32) (hv : v.toNat = m)
    (h1 : 1 ≤ m) (h2 : m ≤ 1800) :
    Fin64 (cvt64F w * powW v) ∧ val (cvt64F w * powW v) = n * 2 ^ ((m : ℤ) - 1023) ∧
      |val (cvt64F w * powW v)| ≤ 2 ^ (900 : ℕ) := by
  obtain ⟨c1, c2⟩ := Mathri.Sin.cvt_nat (a := w) (by omega)
  obtain ⟨p1, p2⟩ := powW_spec hv h1 (by omega)
  rw [hw] at c2
  have g : OnGrid ((n : ℝ) * 2 ^ ((m : ℤ) - 1023)) := by
    have := onGrid_of_int (n : ℤ) ((m : ℤ) - 1023) (by rw [abs_lt]; constructor <;> omega) (by omega)
    exact_mod_cast this
  have hb : |(n : ℝ) * 2 ^ ((m : ℤ) - 1023)| ≤ 2 ^ (900 : ℕ) := by
    rw [abs_of_nonneg (by positivity)]
    have a : (n : ℝ) ≤ 2 ^ (32 : ℤ) := by
      have : (n : ℝ) ≤ ((2 ^ 32 : ℕ) : ℝ) := by exact_mod_cast hn.le
      exact this.trans (le_of_eq (by norm_num))
    refine (mul_le_mul_of_nonneg_right a (two_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ (by norm_num), ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have f : Fin64 (cvt64F w * powW v) := mul_fin c1 p1 (by
    rw [c2, p2]; refine hb.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have v := mul_exact f (by rw [c2, p2]; exact g)
  rw [c2, p2] at v
  exact ⟨f, v, by rw [v]; exact hb⟩

/-- The words of the output, worth `hi + lo = W·2^(k + e - 1331)·2^400`. -/
private theorem words_spec {W K e : ℕ} (he : e < 1200) (hW : W < 2 ^ 64) (hK : K < 192) :
    let hi := cvt64F (ow (W / 2 ^ 32)) * powW (ow K + ow e + 124#64)
    let lo := cvt64F (ow (W % 2 ^ 32)) * powW (ow K + ow e + 92#64)
    Fin64 hi ∧ Fin64 lo ∧ |val hi| ≤ 2 ^ (900 : ℕ) ∧ |val lo| ≤ 2 ^ (900 : ℕ) ∧
      val hi + val lo = (W : ℝ) * 2 ^ ((K : ℤ) + e - 1331) * 2 ^ (400 : ℤ) := by
  have tn : ∀ n : ℕ, n < 2 ^ 64 → (ow n).toNat = n := fun n h => by
    unfold ow; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have w1 : (ow K + ow e + 124#64).toNat = K + e + 124 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, tn K (by omega), tn e (by omega)]; simp; omega
  have w2 : (ow K + ow e + 92#64).toNat = K + e + 92 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, tn K (by omega), tn e (by omega)]; simp; omega
  obtain ⟨a1, a2, a3⟩ := half_spec (tn (W / 2 ^ 32) (by omega)) (by omega) w1 (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := half_spec (tn (W % 2 ^ 32) (by omega)) (by omega) w2 (by omega) (by omega)
  refine ⟨a1, b1, a3, b3, ?_⟩
  have hWd : (W : ℝ) = ((W / 2 ^ 32 : ℕ) : ℝ) * 2 ^ (32 : ℤ) + ((W % 2 ^ 32 : ℕ) : ℝ) := by
    have := Nat.div_add_mod W (2 ^ 32)
    have h := congrArg (fun n : ℕ => (n : ℝ)) this
    simp only [Nat.cast_add, Nat.cast_mul] at h
    rw [← h, show ((2 ^ 32 : ℕ) : ℝ) = 2 ^ (32 : ℤ) by norm_num]; ring
  generalize W / 2 ^ 32 = q at *
  generalize W % 2 ^ 32 = r at *
  rw [a2, b2, mul_assoc, ← zpow_add₀ (by norm_num),
    show ((K + e + 124 : ℕ) : ℤ) - 1023 = 32 + ((K : ℤ) + e - 1331 + 400) by push_cast; ring,
    show ((K + e + 92 : ℕ) : ℤ) - 1023 = (K : ℤ) + e - 1331 + 400 by push_cast; ring, zpow_add₀ (by norm_num) 32,
    hWd]
  ring

private theorem rnd_neg (x : ℝ) : Model.roundAt fmt (-x) = -Model.roundAt fmt x := by
  rw [Model.roundAt_neg]; rfl

/-- `±2^-400`. -/
private theorem c_spec (n : Bool) :
    let c := if ow (if n then 1 else 0) = 0#64 then d64 wM400 else -d64 wM400
    Fin64 c ∧ val c = (if n then -1 else 1) * 2 ^ (-400 : ℤ) := by
  have h : Fin64 (d64 wM400) ∧ val (d64 wM400) = 2 ^ (-400 : ℤ) := by
    have := of_decodes (w := wM400) (q := 1 / 2 ^ 400) (by decide +kernel)
    refine ⟨this.1, this.2.trans ?_⟩
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, one_div, zpow_neg]; rfl
  cases n
  · intro c
    have : c = d64 wM400 := ite_eq_left (by decide)
    rw [this, h.2]; exact ⟨h.1, by simp⟩
  · intro c
    have : c = -d64 wM400 := ite_eq_right (by decide)
    rw [this, val_neg h.1, h.2]; exact ⟨neg_fin h.1, by simp⟩

private theorem err53 (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 500 := by
  refine (round_err z).trans ?_
  have h : η ≤ 1 / 2 ^ 500 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 500 = 2 ^ (-500 : ℤ) by rw [zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u * |z| = |z| / 2 ^ 53 := by unfold u; norm_num; ring
  linarith only [h, hu]

/-- The words' sum `s + r`, back at its own scale: `X` the leading part, `Z - X` the rest. -/
private theorem out_parts {hi lo c : Binary64} {σ R : ℝ} (fh : Fin64 hi) (fl : Fin64 lo)
    (hh : |val hi| ≤ 2 ^ 900) (hl : |val lo| ≤ 2 ^ 900) (hc : val c = σ * 2 ^ (-400 : ℤ))
    (hσ : σ = 1 ∨ σ = -1) (hs : val hi + val lo = R * 2 ^ (400 : ℤ)) :
    ∃ X, Fin64 (t2s hi lo).1 ∧ Fin64 (t2s hi lo).2 ∧ val (t2s hi lo).1 * val c = X ∧
      val (t2s hi lo).2 * val c = σ * R - X ∧ X = Model.roundAt fmt (σ * R * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) ∧
      |X - σ * R| ≤ |σ * R| / 2 ^ 53 + 1 / 2 ^ 500 := by
  obtain ⟨fs, fr, vs, sr⟩ := t2s_spec fh fl hh hl
  have e4 : (2 : ℝ) ^ (400 : ℤ) * 2 ^ (-400 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
  have k0 := two_zpow_pos (-400)
  have k1 : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  rw [hs] at vs sr
  have hX : val (t2s hi lo).1 * val c = Model.roundAt fmt (σ * R * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) := by
    rw [hc, vs]
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [show -1 * R * 2 ^ (400 : ℤ) = -(R * 2 ^ (400 : ℤ)) by ring, rnd_neg]; ring
  refine ⟨_, fs, fr, rfl, ?_, hX, ?_⟩
  · linear_combination σ * (2 : ℝ) ^ (-400 : ℤ) * sr + σ * R * e4 +
      (val (t2s hi lo).1 + val (t2s hi lo).2) * hc - (val (t2s hi lo).1 + val (t2s hi lo).2) * hc +
      val (t2s hi lo).2 * hc + val (t2s hi lo).1 * hc
  · have h := mul_le_mul_of_nonneg_right (err53 (σ * R * 2 ^ (400 : ℤ))) k0.le
    rw [hX, show Model.roundAt fmt (σ * R * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) - σ * R =
      (Model.roundAt fmt (σ * R * 2 ^ (400 : ℤ)) - σ * R * 2 ^ (400 : ℤ)) * 2 ^ (-400 : ℤ) by
        linear_combination σ * R * e4, abs_mul, abs_of_pos k0]
    refine h.trans ?_
    rw [abs_mul (σ * R), abs_of_pos (two_zpow_pos 400), add_mul,
      show |σ * R| * 2 ^ (400 : ℤ) / 2 ^ 53 * 2 ^ (-400 : ℤ) = |σ * R| / 2 ^ 53 by
        linear_combination |σ * R| / 2 ^ 53 * e4]
    have := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 / 2 ^ 500 by positivity)
    linarith only [this]

private theorem one_le_big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

/-- The last two additions. -/
private theorem out_tail {P r' n : Binary64} {X Z S t : ℝ} (fP : Fin64 P) (vP : val P = X) (fr : Fin64 r')
    (er : |val r' - (Z - X)| ≤ |Z - X| / 2 ^ 53 + 1 / 2 ^ 500) (fn : Fin64 n)
    (en : |val n - log1pmxR X| ≤ 1 / 2 ^ 52 * |log1pmxR X| + 1 / 2 ^ 500) (hS : |S| ≤ 1 / 40)
    (hp : 1 / 2 ^ 64 ≤ |X|) (hX1 : |X| ≤ 1 / 39) (hY : |Z - X| ≤ |X| / 2 ^ 52)
    (hR : |Z - S| ≤ |S| / 2 ^ 62 + t) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 190) :
    Fin64 (P + (r' + n)) ∧
      |val (P + (r' + n)) - Real.log (1 + S)| ≤ ulp (Real.log (1 + S)) + 80 * t := by
  have aX := abs_nonneg X
  have uL := ulp_ge (Real.log (1 + S))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at uL
  have p5 : (1 : ℝ) / 2 ^ 500 ≤ |X| / 2 ^ 236 := by
    refine (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num : 300 ≤ 500)).trans ?_
    rw [show (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 64 / 2 ^ 236 by norm_num]
    exact div_le_div_of_nonneg_right hp (by positivity)
  have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have r1 := abs_sub_abs_le_abs_sub (val r') (Z - X)
  have hr : |val r'| ≤ |X| / 2 ^ 51 := by linarith only [r1, er, hY, p5, aX]
  have n1 := Mathri.Special.Log1pmx.sq_near (x := X) (hX1.trans (by norm_num))
  have n3 : |log1pmxR X| ≤ 1 / 8 := by
    have a : X ^ 2 ≤ 1 / 39 := by
      rw [← sq_abs]; have := mul_le_mul_of_nonneg_left hX1 aX; linarith only [this, hX1, aX]
    have c : X ^ 2 * (|X| / 2) ≤ 1 / 39 * 1 :=
      mul_le_mul a (by linarith only [hX1]) (by linarith only [aX]) (by norm_num)
    have := abs_le.1 n1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, a, c, sq_nonneg X]
  have n4 := abs_sub_abs_le_abs_sub (val n) (log1pmxR X)
  have hn : |val n| ≤ 1 / 4 := by linarith only [n4, en, n3, p5, hX1]
  have hrn := abs_add_le (val r') (val n)
  have hrn1 : |val r' + val n| ≤ 1 / 2 := by linarith only [hrn, hr, hn, hX1]
  obtain ⟨fq, -, eq⟩ := op_add fr fn (hrn1.trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans big))
  have q1 := abs_sub_abs_le_abs_sub (val (r' + n)) (val r' + val n)
  have p10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have p20 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 8 := by norm_num
  have hP1 := abs_add_le (val P) (val (r' + n))
  rw [vP] at hP1
  have hP2 : |X + val (r' + n)| ≤ 1 := by linarith only [hP1, q1, eq, hrn1, hX1, p10, p20]
  obtain ⟨fz, vz, -⟩ := op_add fP fq (by rw [vP]; exact hP2.trans big)
  refine ⟨fz, ?_⟩
  rw [vz, vP]
  have hXS : |X + val r' - S| ≤ |S| / 2 ^ 61 + t := by
    have a := abs_add_le (Z - S) (val r' - (Z - X))
    rw [show Z - S + (val r' - (Z - X)) = X + val r' - S by ring] at a
    have b := abs_sub_abs_le_abs_sub X S
    have c := abs_sub (X + val r' - S) (val r')
    rw [show X + val r' - S - val r' = X - S by ring] at c
    have p19 : (1 : ℝ) / 2 ^ 190 ≤ |X| / 2 ^ 126 := by
      rw [show (1 : ℝ) / 2 ^ 190 = 1 / 2 ^ 64 / 2 ^ 126 by norm_num]
      exact div_le_div_of_nonneg_right hp (by positivity)
    linarith only [a, b, c, hR, er, hY, p5, hr, ht, ht1, p19, aX, abs_nonneg S]
  have k := out_real hS hXS hr en hp ht (ht1.trans (by norm_num)) (eq.trans (by linarith only [p10]))
  refine (rn_near (t := 2 * t) k ?_ (by linarith only [ht])).trans (by linarith only [ht])
  linarith only [uL, abs_nonneg (Real.log (1 + S))]

/-- The output from `hi`, `lo`, `±2^-400`. -/
private theorem out_core (b : Bool) {hi lo c : Binary64} {σ R S t : ℝ} (fh : Fin64 hi) (fl : Fin64 lo)
    (hh : |val hi| ≤ 2 ^ 900) (hl : |val lo| ≤ 2 ^ 900) (fc : Fin64 c) (hc : val c = σ * 2 ^ (-400 : ℤ))
    (hσ : σ = 1 ∨ σ = -1) (hs : val hi + val lo = R * 2 ^ (400 : ℤ)) (hR : |σ * R - S| ≤ |S| / 2 ^ 62 + t)
    (hS : |S| ≤ 1 / 40) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2 ^ 190) :
    let s := t2s hi lo
    let P := s.1 * c
    let r := if (absW P).toNat < wM64.toNat then P else P + (s.2 * c + nearF b P)
    Fin64 r ∧ |val r - Real.log (1 + S)| ≤ ulp (Real.log (1 + S)) + 80 * t := by
  obtain ⟨X, fs, fr, hX, hY, eX, hZ⟩ := out_parts fh fl hh hl hc hσ hs
  intro s P
  generalize σ * R = Z at *
  have p5 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 300 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have z1 := abs_sub_abs_le_abs_sub Z S
  have x1 := abs_sub_abs_le_abs_sub X Z
  have aS := abs_nonneg S
  have hX1 : |X| ≤ 1 / 39 := by linarith only [z1, x1, hR, hZ, hS, ht1, p5]
  have fP : Fin64 P := mul_fin fs fc (by rw [hX]; exact (hX1.trans (by norm_num)).trans one_le_big)
  have vP : val P = Model.roundAt fmt X := by rw [← hX]; exact mul_val fP
  have w64 : wordAbs wM64.toNat = 1 / 2 ^ 64 := by
    rw [show wM64.toNat = 959 * 2 ^ 52 by decide]
    unfold wordAbs
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by positivity)]
    norm_num
  have uL := ulp_ge (Real.log (1 + S))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at uL
  have aL := abs_nonneg (Real.log (1 + S))
  have ePX := err53 X
  rw [← vP] at ePX
  rcases Nat.lt_or_ge (absW P).toNat wM64.toNat with hc' | hc'
  · intro r
    have hr : r = P := ite_eq_left hc'
    rw [hr]
    have hp := (word_cmp fP (c := wM64.toNat) (by decide)).1 (by rw [← sp64_absW]; exact hc')
    rw [w64] at hp
    have a1 := abs_sub_abs_le_abs_sub X (val P)
    rw [abs_sub_comm] at a1
    have a2 := abs_sub_abs_le_abs_sub Z X
    rw [abs_sub_comm] at a2
    have a3 := abs_sub_abs_le_abs_sub S Z
    rw [abs_sub_comm] at a3
    have hS2 : |S| ≤ 1 / 2 ^ 62 := by
      have k : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 100 := by norm_num
      have k' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 := by norm_num
      linarith only [a1, a2, a3, hp, ePX, hZ, hR, ht1, p5, k, k', aS]
    have h := small_real hS2 hR
    have h2 := rn_scaled h (by linarith only [uL, aL]) ht
    rw [← eX, ← vP] at h2
    exact ⟨fP, h2.trans (by linarith only [ht])⟩
  · intro r
    have hr : r = P + (s.2 * c + nearF b P) := ite_eq_right (Nat.not_lt.2 hc')
    rw [hr]
    clear_value r
    have hp := word_ge fP (c := wM64.toNat) (by decide) (by rw [← sp64_absW]; exact Nat.not_lt.2 hc')
    rw [w64] at hp
    have e4 : (2 : ℝ) ^ (400 : ℤ) * 2 ^ (-400 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; norm_num
    have hX2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |X| := by
      have a1 := abs_sub_abs_le_abs_sub (val P) X
      have k : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 := by norm_num
      have k2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-65 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have k3 : (2 : ℝ) ^ (-65 : ℤ) = 1 / 2 ^ 65 := by norm_num
      refine k2.trans ?_
      rw [k3]
      linarith only [a1, ePX, hp, p5, k]
    have xP : val P = X := by
      rw [vP]
      generalize hy : Model.roundAt fmt (Z * 2 ^ (400 : ℤ)) = y at eX
      have gy : OnGrid y := by rw [← hy]; exact onGrid_roundAt _
      rw [eX] at hX2 ⊢
      rw [roundAt_mul_two_zpow (-400) (hX2.trans (by
        rw [abs_mul, abs_of_pos (two_zpow_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))) hX2,
        roundAt_of_onGrid gy]
    rw [xP] at hp
    have x2 := abs_sub_abs_le_abs_sub Z X
    rw [abs_sub_comm] at x2
    have p6 : (1 : ℝ) / 2 ^ 300 ≤ |X| / 2 ^ 236 := by
      rw [show (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 64 / 2 ^ 236 by norm_num]
      exact div_le_div_of_nonneg_right hp (by positivity)
    have aX := abs_nonneg X
    have hYb : |Z - X| ≤ |X| / 2 ^ 52 := by
      rw [abs_sub_comm]; rw [abs_sub_comm] at x2; linarith only [hZ, x2, p5, p6, aX, abs_sub_comm X Z]
    have fr' : Fin64 (s.2 * c) := mul_fin fr fc (by
      rw [hY]; exact (hYb.trans (by linarith only [hX1, aX])).trans one_le_big)
    have vr : val (s.2 * c) = Model.roundAt fmt (Z - X) := by rw [← hY]; exact mul_val fr'
    have er := err53 (Z - X)
    rw [← vr] at er
    obtain ⟨fn, en⟩ := Mathri.Special.Log1pmx.F64.near_spec b fP (by rw [xP]; exact hp)
      (by rw [xP]; exact hX1.trans (by norm_num))
    rw [xP] at en
    exact out_tail fP xP fr' er fn (en.trans (Mathri.F64.ulp_le_add _)) hS hp hX1 hYb hR ht ht1

/-- **The output step**: within an ulp and `2^-183·a` of `log(1 + S)`. -/
theorem out_spec (b : Bool) {D : PAccData} {I A e : ℕ} {S a : ℝ} (h : AccOK D I A e S a) (he : e < 1200)
    (hS : |S| ≤ 1 / 40) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let V := laV D I A e
    let r := outF b (ow (if decide (V < 0) then 1 else 0)) (ow (V.natAbs / 2 ^ laK V.natAbs % 2 ^ 32))
      (ow (V.natAbs / 2 ^ laK V.natAbs / 2 ^ 32)) (ow (laK V.natAbs)) (ow e)
    Fin64 r ∧ |val r - Real.log (1 + S)| ≤ ulp (Real.log (1 + S)) + a / 2 ^ 183 := by
  intro V r
  have hV : |V| < 2 ^ 254 := h.v
  have hE : |laR V e - S| ≤ |S| / 2 ^ 62 + a / 2 ^ 190 := h.err
  clear_value V
  have hK : laK V.natAbs < 192 := by
    have hna : V.natAbs < 2 ^ 254 := by rw [Int.abs_eq_natAbs] at hV; exact_mod_cast hV
    unfold laK
    rcases Nat.eq_zero_or_pos V.natAbs with h0 | h0
    · rw [h0]; norm_num [Nat.log2]
    · have := (Nat.log2_lt (by omega)).2 hna; omega
  obtain ⟨w1, w2, w3, w4, w5⟩ := words_spec he (laK_bits (n := V.natAbs)) hK
  obtain ⟨c1, c2⟩ := c_spec (decide (V < 0))
  have hσ : (if decide (V < 0) then (-1 : ℝ) else 1) = 1 ∨ (if decide (V < 0) then (-1 : ℝ) else 1) = -1 := by
    split
    · exact .inr rfl
    · exact .inl rfl
  have hR : laR V e = (if decide (V < 0) then (-1 : ℝ) else 1) *
      (((V.natAbs / 2 ^ laK V.natAbs : ℕ) : ℝ) * 2 ^ ((laK V.natAbs : ℤ) + e - 1331)) := by
    unfold laR; rw [mul_assoc]; simp only [decide_eq_true_eq]
  rw [hR] at hE
  have p190 : a / 2 ^ 190 ≤ 1 / 2 ^ 190 := div_le_div_of_nonneg_right ha1 (by positivity)
  obtain ⟨o1, o2⟩ := out_core b w1 w2 w3 w4 c1 c2 hσ w5 hE hS (by positivity) p190
  exact ⟨o1, o2.trans (by linarith only [ha0])⟩

end Mathri.Special.Logaddexp.F64
