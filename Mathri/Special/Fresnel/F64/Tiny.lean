/-
The binary64 `S(a)` for `2^-360 ≤ a < 2^-40`: `(π/6)·m³`, `m` the mantissa of `a`, times the power of two, rounded once
more if the result is subnormal (`tiny_spec`).
-/
module

public import Mathri.Special.Fresnel.F64.Small
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

set_option exponentiation.threshold 2000

/-! ## The scaling -/

private theorem ulp_min (v : ℝ) : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp v := by
  obtain ⟨c, h, e, -⟩ := ulp_spec v
  rw [e]; exact zpow_le_zpow_right₀ (by norm_num) h

/-- Below `2^-1022` the rounding moves by at most `2^-1075`. -/
private theorem rn_sub {z : ℝ} (h : |z| ≤ 2 ^ (-1022 : ℤ)) : |Model.roundAt fmt z - z| ≤ 2 ^ (-1075 : ℤ) := by
  have p := two_zpow_pos (-1074)
  have r := abs_sub_round (z / 2 ^ (-1074 : ℤ))
  set n := round (z / 2 ^ (-1074 : ℤ))
  have hz : |z / 2 ^ (-1074 : ℤ)| ≤ 2 ^ 52 := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; exact h
  have hn : |n| < 2 ^ 53 := by
    have : |(n : ℝ)| ≤ 2 ^ 52 + 1 := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (z / 2 ^ (-1074 : ℤ))
      rw [abs_sub_comm (n : ℝ)] at this; linarith only [this, r, hz]
    have h2 : |(n : ℝ)| < 2 ^ 53 := this.trans_lt (by norm_num)
    exact_mod_cast h2
  refine (round_nearest (onGrid_of_int n (-1074) hn le_rfl) z).trans ?_
  rw [show (n : ℝ) * 2 ^ (-1074 : ℤ) - z = -((z / 2 ^ (-1074 : ℤ) - n) * 2 ^ (-1074 : ℤ)) by rw [sub_mul, div_mul_cancel₀ _ p.ne']; ring,
    abs_neg, abs_mul, abs_of_pos p]
  refine (mul_le_mul_of_nonneg_right r p.le).trans (le_of_eq ?_)
  rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]; ring

/-- **A value rounded, scaled by a power of two and rounded again** is within an ulp, also when it becomes subnormal. -/
theorem scale_err {Z T : ℝ} {k : ℤ} (hk : k ≤ -1) (h0 : 13 / 25 ≤ T) (h1 : T ≤ 5) (h : |Z - T| ≤ 1 / 2 ^ 55 * (9 / 10 + T)) :
    |Model.roundAt fmt (Model.roundAt fmt Z * 2 ^ k) - T * 2 ^ k| ≤ ulp (T * 2 ^ k) := by
  have pk := two_zpow_pos k
  have T0 : 0 < T := by linarith only [h0]
  -- the first rounding
  have hu : 1 / 2 ^ 55 * (9 / 10 + T) ≤ ulp T / 2 := by
    rcases le_or_gt T 1 with t | t
    · have := ulp_ge_pow (v := T) (E := -1) (by rw [abs_of_pos T0]; norm_num; linarith only [h0])
      norm_num at this ⊢; linarith only [this, t]
    · have a := ulp_ge_pow (v := T) (E := 0) (by rw [abs_of_pos T0, zpow_zero]; exact t.le)
      have b := ulp_ge T
      rw [abs_of_pos T0] at b
      norm_num at a b ⊢; linarith only [a, b, t]
  have hf := faithful (h.trans hu)
  set R := Model.roundAt fmt Z with hR
  have err : |R - T| ≤ 1 / 2 ^ 49 := by
    have := ulp_le_of_lt (v := T) (E := 3) T0.ne' (by norm_num) (by rw [abs_of_pos T0]; norm_num; linarith only [h1])
    refine hf.trans (this.trans (by norm_num))
  have R0 : 1 / 2 ≤ R := by have := (abs_le.1 err).1; norm_num at this; linarith only [this, h0]
  have Rp : 0 < R := by linarith only [R0]
  have e : R * 2 ^ k - T * 2 ^ k = (R - T) * 2 ^ k := by ring
  have cancel : ∀ i : ℤ, (2 : ℝ) ^ (-1022 - k + i) * 2 ^ k = 2 ^ (-1022 + i) := fun i => by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have lt_E : ∀ {v : ℝ}, v * 2 ^ k < 2 ^ (-1022 : ℤ) → v < 2 ^ (-1022 - k) := fun {v} hv => by
    have := cancel 0
    rw [add_zero, add_zero] at this
    rw [← this] at hv
    exact lt_of_mul_lt_mul_right hv pk.le
  by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ R * 2 ^ k
  · have x : Model.roundAt fmt (R * 2 ^ k) = R * 2 ^ k := by
      rw [roundAt_mul_two_zpow k (by rw [abs_of_pos Rp]; exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 / 2)) R0)
        (by rw [abs_of_pos (mul_pos Rp pk)]; exact c), roundAt_of_onGrid (onGrid_roundAt Z)]
    rw [x, e, abs_mul, abs_of_pos pk]
    refine (mul_le_mul_of_nonneg_right hf pk.le).trans ?_
    by_cases c' : (2 : ℝ) ^ (-1022 : ℤ) ≤ T * 2 ^ k
    · rw [ulp_mul_two_zpow k (by rw [abs_of_pos T0]; exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 / 2)) (by linarith only [h0]))
        (by rw [abs_of_pos (mul_pos T0 pk)]; exact c')]
    · have := ulp_le_of_lt (E := -1022 - k) T0.ne' (by omega) (by rw [abs_of_pos T0]; exact lt_E (not_le.1 c'))
      refine ((mul_le_mul_of_nonneg_right this pk.le).trans ?_).trans (ulp_min _)
      rw [show -1022 - k - 53 = -1022 - k + (-53) by ring, cancel]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · have c1 := lt_E (not_le.1 c)
    set E := -1022 - k with hE
    have E0 : 0 ≤ E := by
      by_contra hn
      have : (2 : ℝ) ^ E ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith only [this, c1, R0]
    have pE : (1 : ℝ) ≤ 2 ^ E := one_le_zpow₀ (by norm_num) E0
    have hRT : |R - T| ≤ 2 ^ (E - 53) := by
      rcases lt_or_ge T (2 ^ E) with t | t
      · exact hf.trans (ulp_le_of_lt T0.ne' (by omega) (by rw [abs_of_pos T0]; exact t))
      · have gE : OnGrid ((2 : ℝ) ^ E) := by simpa using onGrid_of_int 1 E (by norm_num) (by omega)
        have n := round_nearest gE Z
        rw [← hR] at n
        have Zl : Z < 2 ^ E := by
          by_contra hz
          have n' : |(2 : ℝ) ^ E - Z| = Z - 2 ^ E := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith only [not_lt.1 hz])
          rw [n'] at n
          have := (abs_le.1 n).1; linarith only [this, c1]
        have n' : |(2 : ℝ) ^ E - Z| = 2 ^ E - Z := abs_of_pos (by linarith only [Zl])
        rw [n'] at n
        have d := (abs_le.1 h).1
        have s := abs_add_le (R - Z) (Z - T)
        rw [sub_add_sub_cancel] at s
        have w : (2 : ℝ) ^ (E - 53) = 2 ^ E * (1 / 2 ^ 53) := by
          rw [zpow_sub₀ (by norm_num), show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num, div_eq_mul_one_div]
        rw [w]
        generalize (2 : ℝ) ^ E = P at n Zl pE t
        norm_num at d h ⊢
        linarith only [s, n, d, h, t, Zl, pE, h1]
    have r1 := rn_sub (z := R * 2 ^ k) (by rw [abs_of_pos (mul_pos Rp pk)]; exact (not_le.1 c).le)
    refine le_trans ?_ (ulp_min _)
    rw [show Model.roundAt fmt (R * 2 ^ k) - T * 2 ^ k = (Model.roundAt fmt (R * 2 ^ k) - R * 2 ^ k) + (R - T) * 2 ^ k by ring]
    refine (abs_add_le _ _).trans ((add_le_add r1 ?_).trans (le_of_eq (?_ : (2 : ℝ) ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) = _)))
    · rw [abs_mul, abs_of_pos pk]
      refine (mul_le_mul_of_nonneg_right hRT pk.le).trans (le_of_eq ?_)
      rw [show E - 53 = E + (-53) by ring, cancel]; norm_num
    · rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring

/-! ## The kernel -/

private theorem c_word : |val (SL.word 0x3f982a4705ae6cb1) - (cS' 0 : ℚ)| ≤ 1 / 2 ^ 59 := by
  have v := (of_decodes (decodes_dq (w := 0x3f982a4705ae6cb1) (by decide +kernel))).2
  have h : ((|dq 0x3f982a4705ae6cb1 - cS' 0| : ℚ) : ℝ) ≤ ((1 / 2 ^ 59 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  rw [v]; push_cast at h; exact h

private theorem c_val : |((cS' 0 : ℚ) : ℝ) - 23599 / 10 ^ 6| ≤ 1 / 10 ^ 6 := by
  have h : ((|cS' 0 - 23599 / 10 ^ 6| : ℚ) : ℝ) ≤ ((1 / 10 ^ 6 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  push_cast at h; exact h

/-- `q/2 + t` against `π/6·m³`. -/
private theorem man_err {c w q t : ℝ} (hc : 1 ≤ c) (hw : |w - (cS' 0 : ℚ)| ≤ 1 / 2 ^ 59) (hq : |q - c| ≤ c * (203 / 100 / 2 ^ 53))
    (ht : |t - (q * w + (c - q) / 2)| ≤ 1025 / 1024 / 2 ^ 55) :
    |q / 2 + t - c * (1 / 2 + (cS' 0 : ℚ))| ≤ 1 / 2 ^ 55 * (1002 / 1000 + 26 / 100 * c) := by
  have hv := abs_le.1 c_val
  have h0 : |((cS' 0 : ℚ) : ℝ)| ≤ 236 / 10 ^ 4 := by rw [abs_le]; constructor <;> linarith only [hv.1, hv.2]
  generalize ((cS' 0 : ℚ) : ℝ) = z at *
  have q8 : |q| ≤ c * (1 + 1 / 2 ^ 50) := by
    have := abs_add_le (q - c) c
    rw [sub_add_cancel, abs_of_pos (by linarith only [hc] : 0 < c)] at this; norm_num at this hq ⊢; linarith only [this, hq, hc]
  rw [show q / 2 + t - c * (1 / 2 + z) = (t - (q * w + (c - q) / 2)) + q * (w - z) + (q - c) * z by ring]
  have k1 : |q * (w - z)| ≤ c * (1 + 1 / 2 ^ 50) * (1 / 2 ^ 59) := by
    rw [abs_mul]; exact mul_le_mul q8 hw (abs_nonneg _) (mul_nonneg (by linarith only [hc]) (by norm_num))
  have k2 : |(q - c) * z| ≤ c * (203 / 100 / 2 ^ 53) * (236 / 10 ^ 4) := by
    rw [abs_mul]; exact mul_le_mul hq h0 (abs_nonneg _) (mul_nonneg (by linarith only [hc]) (by norm_num))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ht k1)) k2).trans ?_)
  norm_num; linarith only [hc]

/-- `q/2 + t` for the mantissa `m`. -/
private theorem man_spec (b : Bool) {m : Binary64} (fm : Fin64 m) (h0 : 1 ≤ val m) (h1 : val m < 2) :
    ∃ q t : Binary64, halfF b (out (if b then tinySOps else tinySOpsN) [m] (if b then 4 else 6)) (out (if b then tinySOps else tinySOpsN) [m] 0) =
      halfF b q t ∧ Fin64 q ∧ Fin64 t ∧ |val q - val m ^ 3| ≤ val m ^ 3 * (203 / 100 / 2 ^ 53) ∧
      |val q / 2 + val t - val m ^ 3 * (1 / 2 + (cS' 0 : ℚ))| ≤ 1 / 2 ^ 55 * (1002 / 1000 + 26 / 100 * val m ^ 3) := by
  have m0 : 0 < val m := by linarith only [h0]
  have g : SL.Goods 1 [tiAV] [m] [val m] := by
    refine ⟨good_of fm ?_ ?_ ?_ (fun _ => ?_), trivial⟩
    · rw [abs_of_pos m0]; push_cast; norm_num; linarith only [h1]
    · rw [abs_of_pos m0]; push_cast; norm_num; linarith only [h0]
    · rw [sub_self, abs_zero, zero_mul]; exact Nat.cast_nonneg _
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fm) 0 (by rw [abs_of_pos m0, zpow_zero]; exact h0)
      refine ⟨n, ?_⟩
      rw [hn, mul_assoc, show (2 : ℝ) ^ (0 - 52 : ℤ) * 2 ^ 52 = 1 by norm_num, mul_one]
  obtain ⟨-, fq, eq⟩ := sq_cube fm (le_trans (by norm_num) h0) h1.le
  have c1 : 1 ≤ val m ^ 3 := one_le_pow₀ h0
  have c8 : val m ^ 3 ≤ 8 := (pow_le_pow_left₀ m0.le h1.le 3).trans (by norm_num)
  have e1 : ((1025 * 2 ^ 191 : ℕ) : ℝ) / 2 ^ 256 * 1 ^ 0 ≤ 1025 / 1024 / 2 ^ 55 := by push_cast; norm_num
  cases b
  · obtain ⟨f1, v1⟩ := ex_spec oneCfg_ok run_t.2.1 g
    obtain ⟨f2, v2⟩ := er_spec oneCfg_ok run_t.2.2.2 g
    rw [(idT m (val m)).2.1] at v1
    rw [(idT m (val m)).2.2] at v2
    refine ⟨out tinySOpsN [m] 6, out tinySOpsN [m] 0, by simp only [Bool.false_eq_true, ite_false], f1, f2, by rw [v1]; exact eq, ?_⟩
    rw [v1]
    exact man_err c1 c_word eq (v2.trans e1)
  · obtain ⟨f1, v1⟩ := ex_spec oneCfg_ok run_t.1 g
    obtain ⟨f2, v2⟩ := er_spec oneCfg_ok run_t.2.2.1 g
    rw [(idT m (val m)).1.1] at v1
    rw [(idT m (val m)).1.2] at v2
    refine ⟨out tinySOps [m] 4, out tinySOps [m] 0, by simp only [ite_true], f1, f2, by rw [v1]; exact eq, ?_⟩
    rw [v1]
    exact man_err c1 c_word eq (v2.trans e1)

/-! ## The words -/

private theorem or_low {a b : ℕ} (h : a < 2 ^ 52) : a ||| 2 ^ 52 * b = 2 ^ 52 * b + a := by
  rw [Nat.or_comm, Nat.two_pow_add_eq_or_of_lt h]

/-- The mantissa of a word under an exponent. -/
theorem man_word (ax : BitVec 64) {e : ℕ} (w : BitVec 64) (hw : w.toNat = 2 ^ 52 * e) :
    ((ax &&& wM) ||| w).toNat = 2 ^ 52 * e + ax.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_or, BitVec.toNat_and, show wM.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hw]
  exact or_low (Nat.mod_lt _ (by norm_num))

theorem ofBits_val {w : ℕ} (h0 : 2 ^ 52 ≤ w) (h1 : w < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧ val (ExecFloat.Binary.ofNatBits w : Binary64) = wordAbs w := by
  have t := toNatBits_ofNatBits_lt w (by omega)
  have f : Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) := by
    show ExecFloat.Binary.isFinite _ = true
    rw [fin_iff_word64, t]; omega
  refine ⟨f, ?_⟩
  rw [val_word f (by rw [t]; omega), t, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]

/-- `S(a)` by the mantissa `m` and the exponent `x`. -/
private theorem scaled_s {m : ℝ} {x : ℤ} (h0 : 1 ≤ m) (h1 : m < 2) (hx : x ≤ -41) :
    |fresnelS (m * 2 ^ x) / 2 ^ (3 * x) - m ^ 3 * (1 / 2 + (cS' 0 : ℚ))| ≤ 1 / 2 ^ 70 * m ^ 3 := by
  have px := two_zpow_pos x
  have hx' : (2 : ℝ) ^ x ≤ 1 / 2 ^ 41 := (zpow_le_zpow_right₀ (by norm_num) hx).trans (by norm_num)
  have m0 : 0 < m := by linarith only [h0]
  set a := m * 2 ^ x with ha
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 / 2 ^ 40 := (mul_le_mul h1.le hx' px.le (by norm_num)).trans (by norm_num)
  have w1 : a ^ 4 ≤ 1 / 2 ^ 160 := (pow_le_pow_left₀ a0 a1 4).trans (by norm_num)
  have w0 : 0 ≤ a ^ 4 := by positivity
  have hs := (small_ser a0 (a1.trans (by norm_num))).1
  rw [ser_s] at hs
  have hl := poly_lip lip_s (s := a ^ 4) (t := 0) (by rw [abs_of_nonneg w0]; push_cast; exact w1.trans (by norm_num)) (by simp)
  have z : ∑ j ∈ range 11, (cS' j : ℝ) * (0 : ℝ) ^ j = (cS' 0 : ℚ) := by
    rw [sum_range_succ', sum_eq_zero (fun k _ => by simp)]; simp
  rw [z, sub_zero, abs_of_nonneg w0] at hl
  have e3 : a ^ 3 = m ^ 3 * 2 ^ (3 * x) := by rw [ha, mul_pow, ← zpow_natCast (2 ^ x : ℝ), ← zpow_mul]; congr 2; push_cast; ring
  have p3 := two_zpow_pos (3 * x)
  have c0 : 0 < m ^ 3 := by positivity
  set A := ∑ k ∈ range 11, (cS' k : ℝ) * (a ^ 4) ^ k
  rw [show fresnelS a / 2 ^ (3 * x) - m ^ 3 * (1 / 2 + (cS' 0 : ℚ)) = (fresnelS a - a ^ 3 * (1 / 2 + A)) / 2 ^ (3 * x) + m ^ 3 * (A - (cS' 0 : ℚ)) by
    rw [e3]; field_simp; ring]
  have k1 : |(fresnelS a - a ^ 3 * (1 / 2 + A)) / 2 ^ (3 * x)| ≤ m ^ 3 / 2 ^ 80 := by
    rw [abs_div, abs_of_pos p3, div_le_iff₀ p3]
    refine hs.trans (le_of_eq ?_); rw [e3]; ring
  have k2 : |m ^ 3 * (A - (cS' 0 : ℚ))| ≤ m ^ 3 * (1 / 10 * (1 / 2 ^ 160)) := by
    rw [abs_mul, abs_of_pos c0]
    refine mul_le_mul_of_nonneg_left (hl.trans ?_) c0.le
    push_cast; exact mul_le_mul_of_nonneg_left w1 (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  norm_num; linarith only [c0]

/-- A power of two by its exponent field. -/
theorem pow_val {n : ℕ} (h1 : 1 ≤ n) (h2 : n < 2047) :
    Fin64 (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64) ∧ val (ExecFloat.Binary.ofNatBits (n * 2 ^ 52) : Binary64) = 2 ^ ((n : ℤ) - 1023) := by
  obtain ⟨f, v⟩ := ofBits_val (w := n * 2 ^ 52) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [v, wordAbs, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    ← zpow_add₀ (by norm_num)]
  exact congrArg (fun z : ℤ => (2 : ℝ) ^ z) (by push_cast; ring)

/-- A mantissa under the exponent of `1`. -/
theorem mant_val {f : ℕ} (hf : f < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (2 ^ 52 * 1023 + f) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (2 ^ 52 * 1023 + f) : Binary64) = ((2 ^ 52 + f : ℕ) : ℝ) / 2 ^ 52 := by
  obtain ⟨fm, vm⟩ := ofBits_val (w := 2 ^ 52 * 1023 + f) (by omega) (by omega)
  refine ⟨fm, ?_⟩
  rw [vm, wordAbs, show (2 ^ 52 * 1023 + f) % 2 ^ 52 = f by omega, show (2 ^ 52 * 1023 + f) / 2 ^ 52 = 1023 by omega, div_eq_mul_inv]
  exact congrArg _ (by norm_num)

private theorem sc_word : Fin64 (d64 wSc) ∧ val (d64 wSc) = 2 ^ (-540 : ℤ) := by
  have h := pow_val (n := 483) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The two last products. -/
private theorem scale_two {R p : Binary64} {Z T : ℝ} {K : ℤ} (fR : Fin64 R) (vR : val R = Model.roundAt fmt Z) (fp : Fin64 p)
    (vp : val p = 2 ^ (K + 540)) (K0 : K ≤ -1) (Tl : 13 / 25 ≤ T) (T5 : T ≤ 5) (hZ : |Z - T| ≤ 1 / 2 ^ 55 * (9 / 10 + T)) :
    Fin64 (R * d64 wSc * p) ∧ |val (R * d64 wSc * p) - T * 2 ^ K| ≤ ulp (T * 2 ^ K) := by
  have pK := two_zpow_pos K
  obtain ⟨fs, vs⟩ := sc_word
  have bR : 1 / 2 ≤ val R ∧ val R ≤ 6 := by
    have e := rn_err (Z)
    rw [← vR] at e
    have a := abs_add_le (val R - (Z)) (Z - T)
    rw [sub_add_sub_cancel] at a
    have b' := abs_add_le (Z - T) T
    rw [sub_add_cancel, abs_of_pos (by linarith only [Tl] : 0 < T)] at b'
    have k : |val R - T| ≤ 1 / 100 := by norm_num at e hZ ⊢; linarith only [a, b', e, hZ, T5]
    obtain ⟨k1, k2⟩ := abs_le.1 k
    constructor <;> linarith only [k1, k2, Tl, T5]
  have pR : 0 < val R := by linarith only [bR.1]
  have p5 : (2 : ℝ) ^ (-540 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have p5' := two_zpow_pos (-540)
  obtain ⟨f1, v1⟩ := mul_ok fR fs (by
    rw [vs, abs_mul, abs_of_pos pR, abs_of_pos p5']
    exact (mul_le_mul bR.2 p5 p5'.le (by norm_num)).trans (by norm_num))
  rw [vs, roundAt_mul_two_zpow (-540)
    (by rw [abs_of_pos pR]; exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 / 2)) bR.1)
    (by
      rw [abs_mul, abs_of_pos pR, abs_of_pos p5']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right bR.1 p5'.le)
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)), roundAt_of_onGrid (onGrid_val fR)] at v1
  have e2 : val (R * d64 wSc) * 2 ^ (K + 540) = val R * 2 ^ K := by
    rw [v1, mul_assoc, ← zpow_add₀ (by norm_num)]; exact congrArg (fun z : ℤ => val R * (2 : ℝ) ^ z) (by ring)
  obtain ⟨f2, v2⟩ := mul_ok f1 fp (by
    rw [vp, e2, abs_mul, abs_of_pos pR, abs_of_pos pK]
    exact (mul_le_mul bR.2 (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) pK.le (by norm_num)).trans (by norm_num))
  refine ⟨f2, ?_⟩
  rw [v2, vp, e2, vR]
  exact scale_err (k := K) K0 Tl T5 hZ

/-- **`S(a)`** for `2^-360 ≤ a < 2^-40`. -/
theorem tiny_spec (b : Bool) {ax : BitVec 64} (h0 : wT0.toNat ≤ ax.toNat) (h1 : ax.toNat < wLS.toNat) :
    Fin64 (tinyF b ax) ∧ |val (tinyF b ax) - fresnelS (wordAbs ax.toNat)| ≤ ulp (fresnelS (wordAbs ax.toNat)) := by
  have n0 : wT0.toNat = 663 * 2 ^ 52 := by decide
  have n1 : wLS.toNat = 983 * 2 ^ 52 := by decide
  rw [n0] at h0; rw [n1] at h1
  set A := ax.toNat with hA
  obtain ⟨E, f, hf, e1, hE⟩ : ∃ E f : ℕ, f < 2 ^ 52 ∧ A = E * 2 ^ 52 + f ∧ A / 2 ^ 52 = E :=
    ⟨A / 2 ^ 52, A % 2 ^ 52, Nat.mod_lt _ (by norm_num), by omega, rfl⟩
  have hf' : A % 2 ^ 52 = f := by omega
  have E0 : 663 ≤ E := by omega
  have E1 : E ≤ 982 := by omega
  -- the mantissa
  have mw := man_word ax (e := 1023) wO (by decide)
  rw [← hA, hf'] at mw
  obtain ⟨fm, vm'⟩ := mant_val hf
  -- the power of two
  have pw : ((((ax >>> 52) * 3#64 - 1506#64) <<< 52).toNat) = (3 * E - 1506) * 2 ^ 52 := by
    have s1 : (ax >>> 52).toNat = E := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hA, hE]
    have s2 : ((ax >>> 52) * 3#64 - 1506#64).toNat = 3 * E - 1506 := by
      rw [BitVec.toNat_sub, BitVec.toNat_mul, s1]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_shiftLeft, s2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨fp, vp⟩ := pow_val (n := 3 * E - 1506) (by omega) (by omega)
  have vp' : val (ExecFloat.Binary.ofNatBits ((3 * E - 1506) * 2 ^ 52) : Binary64) = 2 ^ (3 * ((E : ℤ) - 1023) + 540) := by
    rw [vp]; exact congrArg (fun z : ℤ => (2 : ℝ) ^ z) (by omega)
  set m : Binary64 := ExecFloat.Binary.ofNatBits (2 ^ 52 * 1023 + f) with hm
  have m0 : 1 ≤ val m := by rw [vm', le_div_iff₀ (by positivity)]; push_cast; linarith only [(Nat.cast_nonneg f : (0 : ℝ) ≤ f)]
  have m1 : val m < 2 := by
    rw [vm', div_lt_iff₀ (by positivity)]
    have : ((2 ^ 52 + f : ℕ) : ℝ) < ((2 * 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ 52 + f < 2 * 2 ^ 52)
    push_cast at this ⊢; linarith only [this]
  -- `a`
  have va : wordAbs A = val m * 2 ^ ((E : ℤ) - 1023) := by
    unfold wordAbs
    rw [hf', hE, vm', show (E : ℤ) - 1075 = ((E : ℤ) - 1023) - 52 by ring, zpow_sub₀ (by norm_num)]
    norm_num; ring
  obtain ⟨q, t, e, fq, ft, eq, et⟩ := man_spec b fm m0 m1
  have hS := scaled_s (m := val m) (x := (E : ℤ) - 1023) m0 m1 (by omega)
  rw [← va] at hS
  have hdef : tinyF b ax = halfF b q t * d64 wSc * ExecFloat.Binary.ofNatBits ((3 * E - 1506) * 2 ^ 52) := by
    unfold tinyF; rw [mw, pw, ← hm, ← e]
  rw [hdef]
  set K := 3 * ((E : ℤ) - 1023) with hK
  have pK := two_zpow_pos K
  set V := fresnelS (wordAbs A) with hV
  set T := V / 2 ^ K with hT
  have c1 : 1 ≤ val m ^ 3 := one_le_pow₀ m0
  have c8 : val m ^ 3 ≤ 8 := (pow_le_pow_left₀ (by linarith only [m0]) m1.le 3).trans (by norm_num)
  obtain ⟨v1, v2⟩ := abs_le.1 c_val
  generalize ((cS' 0 : ℚ) : ℝ) = z at hS et v1 v2
  have z1 : val m ^ 3 * (523 / 1000) ≤ val m ^ 3 * (1 / 2 + z) := mul_le_mul_of_nonneg_left (by linarith only [v1]) (by linarith only [c1])
  have z2 : val m ^ 3 * (1 / 2 + z) ≤ val m ^ 3 * (524 / 1000) := mul_le_mul_of_nonneg_left (by linarith only [v2]) (by linarith only [c1])
  obtain ⟨d1, d2⟩ := abs_le.1 hS
  generalize val m ^ 3 = c at *
  have T0 : c * (522 / 1000) ≤ T := by norm_num at d1; linarith only [d1, z1, c1]
  have T1 : T ≤ c * (525 / 1000) := by norm_num at d2; linarith only [d2, z2, c1]
  have hZ : |val q / 2 + val t - T| ≤ 1 / 2 ^ 55 * (9 / 10 + T) := by
    rw [show val q / 2 + val t - T = (val q / 2 + val t - c * (1 / 2 + z)) - (T - c * (1 / 2 + z)) by ring]
    refine (abs_sub _ _).trans ((add_le_add et hS).trans ?_)
    norm_num; linarith only [T0, c1]
  have hq8 : |val q| ≤ 8 * (1 + 1 / 2 ^ 50) := by
    have := abs_add_le (val q - c) c
    rw [sub_add_cancel, abs_of_pos (by linarith only [c1] : 0 < c)] at this; norm_num at this eq ⊢; linarith only [this, eq, c1, c8]
  have ht8 : |val t| ≤ 11 := by
    have a := abs_add_le (val q / 2 + val t - T) (T - val q / 2)
    rw [show val q / 2 + val t - T + (T - val q / 2) = val t by ring] at a
    have b1 : |val q / 2| ≤ 5 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num at hq8 ⊢; linarith only [hq8]
    have b2 : |T| ≤ 21 / 5 := by rw [abs_of_nonneg (by linarith only [T0, c1])]; linarith only [T1, c8]
    have b' := abs_sub T (val q / 2)
    have b3 : |val q / 2 + val t - T| ≤ 1 := hZ.trans (by norm_num; linarith only [T1, c8])
    linarith only [a, b', b1, b2, b3]
  obtain ⟨fR, vR⟩ := half_spec b fq ft (by
    have := abs_sub_abs_le_abs_sub c (val q)
    rw [abs_sub_comm c, abs_of_pos (by linarith only [c1] : 0 < c)] at this; norm_num at this eq ⊢; linarith only [this, eq, c1])
    (hq8.trans' le_rfl |>.trans (by norm_num : (8 : ℝ) * (1 + 1 / 2 ^ 50) ≤ 9)) ht8
  exact scale_two fR vR fp vp' (by omega) (by linarith only [T0, c1]) (by linarith only [T1, c8]) hZ |>.imp id fun h => by
    rwa [hT, div_mul_cancel₀ _ pK.ne'] at h

end Mathri.Special.Fresnel.F64
