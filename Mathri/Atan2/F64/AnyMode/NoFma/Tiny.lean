/-
The tiny branch of `Mathri.Atan2.a2TinyInIR` run in any rounding mode: only its quotient rounds, and
the exact test `a > q·b` holds for any `q` within an ulp of `a/b`, so the ends of `arctan(a/b)` stay
strict (`a2TinyInM_spec`).
-/
module

public import Mathri.Atan2.F64.IN.Tiny
public import Mathri.IR.LinMode
import all Mathri.Atan2.F64.IN.Tiny
import all Mathri.Atan2.F64.IN.TinyGrid
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan2.F64.Word
import Mathri.F64.ModeDiv
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.Atan2.F64.CR.Tiny

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## The exact test -/

/-- **The word test is `a > q·b`**: with `A`, `B`, `K` the significands and `ea`, `eb`, `ek` the
exponents of `a`, `b`, `q`, `q` within an ulp of `a/b` and `K ≥ 1`. -/
theorem tinyM_test_iff {A B K ea eb ek : ℕ} (hA : A < 2 ^ 53) (hB1 : 2 ^ 52 ≤ B) (hB2 : B < 2 ^ 53)
    (hK1 : 1 ≤ K) (hK2 : K < 2 ^ 53) (hea : ea < 2 ^ 11) (heb : 1 ≤ eb) (heb2 : eb < 2 ^ 11) (hek : 1 ≤ ek)
    (hek2 : ek < 2 ^ 11)
    (hr : |(A : ℝ) * 2 ^ ((ea : ℤ) - 1075) / ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) -
      (K : ℝ) * 2 ^ ((ek : ℤ) - 1075)| ≤ 2 ^ ((ek : ℤ) - 1075)) :
    let s : BitVec 64 := BitVec.ofNat 64 ea + 1077#64 - BitVec.ofNat 64 ek - BitVec.ofNat 64 eb
    let t : BitVec 64 :=
      if s.toNat < (64#64).toNat then BitVec.ofNat 64 A <<< (s.toNat % 64) else 0#64
    let D := t - ((BitVec.ofNat 64 K * BitVec.ofNat 64 B) <<< 2)
    ((D - 1#64).toNat < (0x7fffffffffffffff#64).toNat ↔
      (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) <
        (A : ℝ) * 2 ^ ((ea : ℤ) - 1075)) := by
  intro s t D
  -- the integer `X = A·2^σ - 4KB`, `σ = ea + 1077 - ek - eb`, times `2^(ek+eb-2152)`
  set σ : ℤ := (ea : ℤ) + 1077 - ek - eb with hσ
  have pB : (0 : ℝ) < B := by have : (2 : ℝ) ^ 52 ≤ B := by exact_mod_cast hB1
                              linarith only [this]
  set u : ℝ := 2 ^ ((ek : ℤ) + eb - 2152) with hu
  have hu0 : 0 < u := two_zpow_pos _
  have hka : (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) = A * 2 ^ σ * u := by
    rw [hu, mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; rw [hσ]; ring
  have hkb : (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) =
      4 * K * B * u := by
    rw [hu, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    rw [show (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) =
      K * B * (2 ^ ((ek : ℤ) - 1075) * 2 ^ ((eb : ℤ) - 1075)) by ring, ← zpow_add₀ two_ne_zero]
    rw [show (2 : ℝ) ^ (2 : ℤ) * K * B * 2 ^ ((ek : ℤ) + eb - 2152) =
      K * B * (2 ^ (2 : ℤ) * 2 ^ ((ek : ℤ) + eb - 2152)) by ring, ← zpow_add₀ two_ne_zero]
    congr 2; ring
  -- `|A·2^σ - 4KB| ≤ 4B`
  have hX : |(A : ℝ) * 2 ^ σ - 4 * K * B| ≤ 4 * B := by
    have hbv : (0 : ℝ) < (B : ℝ) * 2 ^ ((eb : ℤ) - 1075) := mul_pos pB (two_zpow_pos _)
    have e1 : (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) / ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) -
        (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) =
        ((A : ℝ) * 2 ^ σ - 4 * K * B) * u / ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) := by
      rw [sub_mul, ← hka, ← hkb]; field_simp
    rw [e1, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hbv,
      div_le_iff₀ hbv] at hr
    have e2 : 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) = 4 * B * u := by
      rw [hu, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
      rw [show 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) =
        B * (2 ^ ((ek : ℤ) - 1075) * 2 ^ ((eb : ℤ) - 1075)) by ring, ← zpow_add₀ two_ne_zero]
      rw [show (2 : ℝ) ^ (2 : ℤ) * B * 2 ^ ((ek : ℤ) + eb - 2152) =
        B * (2 ^ (2 : ℤ) * 2 ^ ((ek : ℤ) + eb - 2152)) by ring, ← zpow_add₀ two_ne_zero]
      congr 2; ring
    rw [e2] at hr
    exact le_of_mul_le_mul_right hr hu0
  have hB' : (B : ℝ) < 2 ^ 53 := by exact_mod_cast hB2
  have hA' : (A : ℝ) < 2 ^ 53 := by exact_mod_cast hA
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  -- a negative `σ`: `A·2^σ < 4KB`, and the word `s` is `64` or more
  by_cases hneg : σ < 0
  · have hp : (2 : ℝ) ^ σ ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hA2 : (A : ℝ) * 2 ^ σ ≤ A * 2 ^ (-1 : ℤ) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    have hB52 : (2 : ℝ) ^ 52 ≤ B := by exact_mod_cast hB1
    have hlt : (A : ℝ) * 2 ^ σ < 4 * K * B := by
      have : (4 : ℝ) * B ≤ 4 * K * B := by nlinarith only [hK', pB]
      norm_num at hA2
      linarith only [hA2, this, hA', hB52]
    have hsv : 64 ≤ s.toNat := by
      simp only [s, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have ht : t = 0#64 := by
      simp only [t]
      rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    have hP : ((BitVec.ofNat 64 K * BitVec.ofNat 64 B) <<< 2).toNat = 4 * K * B % 2 ^ 64 := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega),
        Nat.mod_mul_mod, show K * B * 2 ^ 2 = 4 * K * B by ring]
    have hKB : 4 * K * B < 2 ^ 63 := by
      have hXl := (abs_le.1 hX).1
      have hAp : (A : ℝ) * 2 ^ σ ≤ 2 ^ 53 := by
        have : (A : ℝ) * 2 ^ (-1 : ℤ) ≤ 2 ^ 53 := by norm_num; linarith only [hA']
        exact hA2.trans this
      have : (4 : ℝ) * K * B < 2 ^ 63 := by
        have h1 : (2 : ℝ) ^ 53 + 4 * 2 ^ 53 < 2 ^ 63 := by norm_num
        linarith only [hXl, hAp, hB', h1]
      exact_mod_cast this
    have hKB1 : 1 ≤ 4 * K * B := by
      have : 0 < K * B := Nat.mul_pos (by omega) (by omega)
      rw [mul_assoc]; omega
    have hD : D.toNat = 2 ^ 64 - 4 * K * B := by
      simp only [D, BitVec.toNat_sub, ht, hP, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 4 * K * B < 2 ^ 64 by omega)]
      omega
    have l : ¬ (D - 1#64).toNat < (0x7fffffffffffffff#64).toNat := by
      rw [BitVec.toNat_sub, hD]; simp only [BitVec.toNat_ofNat]; omega
    have r : ¬ (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) <
        (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) := by
      rw [hka, hkb]
      exact not_lt.2 (mul_le_mul_of_nonneg_right hlt.le hu0.le)
    exact ⟨fun h => absurd h l, fun h => absurd h r⟩
  have hσ0 : 0 ≤ σ := not_lt.1 hneg
  obtain ⟨σn, hσn⟩ : ∃ σn : ℕ, σ = σn := ⟨σ.toNat, by omega⟩
  have hsv : s.toNat = σn := by
    have : (ea + 1077 : ℕ) = σn + ek + eb := by omega
    simp only [s, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  -- the integer `X = T0 - P0` and its word
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℕ, T0 = A * 2 ^ σn := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ, P0 = 4 * K * B := ⟨_, rfl⟩
  have hXr : ((T0 : ℝ) - P0) = (A : ℝ) * 2 ^ σ - 4 * K * B := by
    rw [hT0, hP0, hσn, zpow_natCast]; push_cast; ring
  have hXb : (T0 : ℤ) - P0 ≤ 4 * B ∧ -(4 * (B : ℤ)) ≤ (T0 : ℤ) - P0 := by
    have h := abs_le.1 hX
    rw [← hXr] at h
    constructor
    · have : ((T0 : ℝ) - P0) ≤ 4 * B := h.2
      exact_mod_cast this
    · have : -(4 * (B : ℝ)) ≤ (T0 : ℝ) - P0 := h.1
      exact_mod_cast this
  have ht : t.toNat = T0 % 2 ^ 64 := by
    simp only [t, hsv, BitVec.toNat_ofNat, hT0]
    split_ifs with h
    · rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show σn < 64 by omega), Nat.shiftLeft_eq]
    · rw [show σn = 64 + (σn - 64) by omega, pow_add, ← mul_assoc, Nat.mul_comm A, mul_assoc,
        Nat.mul_mod_right]
      rfl
  have hP : ((BitVec.ofNat 64 K * BitVec.ofNat 64 B) <<< 2).toNat = P0 % 2 ^ 64 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega),
      Nat.mod_mul_mod, hP0, show K * B * 2 ^ 2 = 4 * K * B by ring]
  have hDt : D.toNat = (2 ^ 64 - P0 % 2 ^ 64 + T0 % 2 ^ 64) % 2 ^ 64 := by
    simp only [D, BitVec.toNat_sub, ht, hP]
  have hXr2 : (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) <
      (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) ↔ P0 < T0 := by
    rw [hka, hkb]
    constructor
    · intro h
      have h' : (4 : ℝ) * K * B < A * 2 ^ σ := lt_of_mul_lt_mul_right h hu0.le
      have : (P0 : ℝ) < T0 := by linarith only [h', hXr]
      exact_mod_cast this
    · intro h
      have h' : (P0 : ℝ) < T0 := by exact_mod_cast h
      exact mul_lt_mul_of_pos_right (by linarith only [h', hXr]) hu0
  rw [hXr2, BitVec.toNat_sub, hDt, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
  omega

/-! ## The model -/

/-- `a2TinyIn` with the quotient rounded in the mode `m`. -/
def a2TinyInM (m : Mode) (a b : Binary64) : Binary64 × Binary64 :=
  let k := bits64 (ExecFloat.Binary.div a b m) &&& mask63
  if k.toNat < (1#64).toNat then (d64 (0#64).toNat, d64 (1#64).toNat)
  else
    let aw := bits64 a &&& mask63
    let bw := bits64 b &&& mask63
    let s := wExp aw + 1077#64 - wExp k - wExp bw
    let t := if s.toNat < (64#64).toNat then wMan aw <<< (s.toNat % 64) else 0#64
    let D := t - ((wMan k * wMan bw) <<< 2)
    if (D - 1#64).toNat < (0x7fffffffffffffff#64).toNat then (d64 k.toNat, d64 (k + 1#64).toNat)
    else (d64 (k - 1#64).toNat, d64 k.toNat)

/-- The program in the mode `m`. -/
theorem a2TinyInIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a b : Binary64)
    (ρ : Env Γ) :
    a2TinyInIR.evalM m pool (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) =
      ((a2TinyInM m a b).1, (a2TinyInM m a b).2, ()) := by
  simp only [a2TinyInIR, a2PairIR, wManIR, wExpIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold a2TinyInM wMan wExp
  dsimp only
  split_ifs <;> rfl

private theorem one_grid : OnGrid 1 := by
  have h := onGrid_of_int 1 0 (by decide) (by decide)
  rwa [zpow_zero, mul_one, Int.cast_one] at h

/-! ## The branch -/

/-- **The tiny branch of `atan2_in` encloses `arctan(a/b)` strictly.** -/
theorem a2TinyInM_spec (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) (h54 : val a / val b ≤ 1 / 2 ^ 54) :
    EnclX (a2TinyInM m a b).1 (a2TinyInM m a b).2 (Real.arctan (val a / val b)) := by
  have hb0 : 0 < val b := lt_of_lt_of_le (two_zpow_pos _) hb
  have hQ0 : 0 < val a / val b := div_pos ha hb0
  obtain ⟨hv1, hv2⟩ := atan_tiny109 hQ0 h54
  have r1 : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos hQ0]
    exact (h54.trans (by norm_num : (1 : ℝ) / 2 ^ 54 ≤ 1)).trans
      (one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨fq, vq⟩ := divM_spec m fa fb hb0.ne' r1
  have Q1 : val a / val b ≤ 1 := h54.trans (by norm_num)
  have hq0 : 0 ≤ val (ExecFloat.Binary.div a b m) := by
    rw [vq]; exact (roundAtM_between m onGrid_zero one_grid hQ0.le Q1).1
  obtain ⟨-, -, vqa⟩ := w64_abs fq
  rw [abs_of_nonneg hq0] at vqa
  have wq := mask_toNat (ExecFloat.Binary.div a b m)
  have wqf := w64_fin fq
  set Q := val a / val b with hQd
  set v := Real.arctan Q
  -- no grid point in `[Q - Q/2^109, Q)`
  have gap : ∀ z : Binary64, Fin64 z → val z < Q → val z < Q - Q / 2 ^ 109 := by
    intro z fz hz
    by_contra hc; push Not at hc
    exact tinyIn_grid_gap (onGrid_val fa) (onGrid_val fb) hb0 rfl hQ0 (onGrid_val fz) hc hz
  unfold a2TinyInM
  dsimp only
  generalize hk : bits64 (ExecFloat.Binary.div a b m) &&& mask63 = k at wq
  set kq := ExecFloat.Binary.toNatBits (ExecFloat.Binary.div a b m) % 2 ^ 63 with hkq
  have hkn : k.toNat = kq := wq
  -- `Q` lies between the word below `q` and the one above, in every mode
  have above : ∀ w : ℕ, w + 1 < 0x7ff0000000000000 → val (d64 w) = val (ExecFloat.Binary.div a b m) →
      val (d64 (w + 1)) ≤ 1 → Q < val (d64 (w + 1)) := by
    intro w hw ew h1
    by_contra hc; push Not at hc
    have h := (roundAtM_between m (onGrid_val (tinyIn_dec_val hw).1) one_grid hc Q1).1
    rw [← vq, ← ew, tinyIn_succ_val hw] at h
    have := two_zpow_pos ((wE w : ℤ) - 1075)
    linarith only [h, this]
  have wone : val (d64 0x3ff0000000000000) = 1 := by
    rw [(tinyIn_dec_val (w := 0x3ff0000000000000) (by norm_num)).2]; norm_num [wM, wE]
  have small : ∀ w : ℕ, w ≤ 0x3ff0000000000000 → val (d64 w) ≤ 1 := by
    intro w hw
    rcases hw.lt_or_eq with h | h
    · exact (wone ▸ (w64_lt h (by norm_num)).le)
    · rw [h, wone]
  have hkq1 : kq < 0x3ff0000000000000 := by
    by_contra hc; push Not at hc
    have h2 : val (d64 0x3ff0000000000000) ≤ val (d64 kq) := by
      rcases hc.lt_or_eq with h | h
      · exact (w64_lt h wqf).le
      · rw [h]
    have h3 := (roundAtM_between m onGrid_zero (onGrid_val (tinyIn_dec_val
      (w := 0x3fe0000000000000) (by norm_num)).1) hQ0.le (show Q ≤ val (d64 0x3fe0000000000000) by
        rw [(tinyIn_dec_val (w := 0x3fe0000000000000) (by norm_num)).2]
        exact h54.trans (by norm_num [wM, wE]))).2
    rw [← vq, (tinyIn_dec_val (w := 0x3fe0000000000000) (by norm_num)).2, ← vqa] at h3
    rw [wone] at h2
    norm_num [wM, wE] at h3
    linarith only [h2, h3]
  have hsucc := tinyIn_succ_val (w := kq) (by omega)
  rw [vqa] at hsucc
  set q := val (ExecFloat.Binary.div a b m) with hqd
  set u : ℝ := 2 ^ ((wE kq : ℤ) - 1075) with hud
  have hu1 : 0 < u := two_zpow_pos _
  have hQs : Q < q + u := by
    rw [← hsucc]
    exact above kq (by omega) vqa (small _ (by omega))
  by_cases h0 : k.toNat < (1#64).toNat
  · -- `q = 0`
    rw [ite_eq_left h0]
    simp only [BitVec.toNat_ofNat] at h0 ⊢
    have hk0 : kq = 0 := by omega
    obtain ⟨-, z0⟩ := tinyIn_dec_val (w := 0) (by norm_num)
    obtain ⟨-, z1⟩ := tinyIn_dec_val (w := 1) (by norm_num)
    have e0 : val (d64 0) = 0 := by rw [z0]; simp [wM]
    have e1 : val (d64 1) = 2 ^ (-1074 : ℤ) := by rw [z1]; simp [wM, wE]
    refine encl_adj (w := 0) (by norm_num) ?_ ?_
    · have : Q / 2 ^ 109 < Q := div_lt_self hQ0 (by norm_num)
      rw [e0]; linarith only [hv2, this]
    rw [show (0 + 1 : ℕ) = 1 from rfl]
    have h := above 0 (by norm_num) (by rw [e0, ← vqa, hk0, e0])
      (small 1 (by norm_num))
    linarith only [h, hv1]
  rw [ite_eq_right h0]
  have hk1 : 1 ≤ kq := by simp only [BitVec.toNat_ofNat] at h0; omega
  have hpred := tinyIn_succ_val (w := kq - 1) (by omega)
  rw [Nat.sub_add_cancel hk1, vqa] at hpred
  set u' : ℝ := 2 ^ ((wE (kq - 1) : ℤ) - 1075) with hu'd
  have hu0 : 0 < u' := two_zpow_pos _
  have huu : u' ≤ u := zpow_le_zpow_right₀ (by norm_num) (by unfold wE; omega)
  set p := val (d64 (kq - 1)) with hpd
  have fp : Fin64 (d64 (kq - 1)) := (tinyIn_dec_val (w := kq - 1) (by omega)).1
  have hpQ : p < Q := by
    by_contra h; push Not at h
    have h' := (roundAtM_between m onGrid_zero (onGrid_val fp) hQ0.le h).2
    rw [← vq] at h'
    linarith only [h', hpred, hu0]
  have hhalf : |Q - q| ≤ u := by
    rw [abs_le]
    constructor <;> linarith only [hQs, hpQ, hpred, huu]
  -- the test is `q·b < a`
  have haw := mask_toNat a
  have hbw := mask_toNat b
  obtain ⟨-, -, va⟩ := w64_abs fa
  obtain ⟨-, -, vb⟩ := w64_abs fb
  rw [abs_of_pos ha] at va
  rw [abs_of_pos hb0] at vb
  have wa := w64_fin fa
  have wb := w64_fin fb
  set aw := ExecFloat.Binary.toNatBits a % 2 ^ 63
  set bw := ExecFloat.Binary.toNatBits b % 2 ^ 63
  rw [(tinyIn_dec_val wa).2] at va
  rw [(tinyIn_dec_val wb).2] at vb
  have hbn : 2 ^ 52 ≤ bw := by
    by_contra hc; push Not at hc
    have e1 : wE bw = 1 := by unfold wE; omega
    have e2 : wM bw = bw := by unfold wM wE; omega
    rw [e1, e2] at vb
    have h3 : (bw : ℝ) < 2 ^ 52 := by exact_mod_cast hc
    have h4 : val b < 2 ^ (-1022 : ℤ) := by
      rw [← vb, show ((1 : ℕ) : ℤ) - 1075 = -1074 by norm_num,
        show (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num]
      exact mul_lt_mul_of_pos_right h3 (two_zpow_pos _)
    linarith only [h4, hb]
  have hT := tinyM_test_iff (A := wM aw) (B := wM bw) (K := wM kq) (ea := wE aw) (eb := wE bw)
    (ek := wE kq) (wM_lt aw (by omega)) (by unfold wM wE; omega) (wM_lt bw (by omega))
    (by unfold wM wE; omega) (wM_lt kq (by omega)) (by unfold wE; omega) (by unfold wE; omega)
    (by unfold wE; omega) (by unfold wE; omega) (by unfold wE; omega) (by
      rw [va, vb, ← (tinyIn_dec_val (w := kq) (by omega)).2, vqa]; exact hhalf)
  have ewe : ∀ w : ℕ, w < 2 ^ 63 → ∀ x : BitVec 64, x.toNat = w →
      wExp x = BitVec.ofNat 64 (wE w) := by
    intro w hw x hx
    apply BitVec.eq_of_toNat_eq
    rw [wExp_toNat, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold wE; omega)]
  have ewm : ∀ w : ℕ, w < 2 ^ 63 → ∀ x : BitVec 64, x.toNat = w →
      wMan x = BitVec.ofNat 64 (wM w) := by
    intro w hw x hx
    apply BitVec.eq_of_toNat_eq
    rw [wMan_toNat (by omega), hx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans (wM_lt w hw) (by norm_num))]
  rw [ewe aw (by omega) _ haw, ewe kq (by omega) _ hkn, ewe bw (by omega) _ hbw,
    ewm aw (by omega) _ haw, ewm kq (by omega) _ hkn, ewm bw (by omega) _ hbw] at *
  have hqv : val (d64 kq) = q := vqa
  have hk1' : (k + 1#64).toNat = kq + 1 := by
    rw [BitVec.toNat_add, hkn]; simp only [BitVec.toNat_ofNat]; omega
  have hkm : (k - 1#64).toNat = kq - 1 := by
    rw [BitVec.toNat_sub, hkn]; simp only [BitVec.toNat_ofNat]; omega
  dsimp only at hT
  by_cases hR : (wM kq : ℝ) * 2 ^ ((wE kq : ℤ) - 1075) * ((wM bw : ℝ) * 2 ^ ((wE bw : ℤ) - 1075)) <
      (wM aw : ℝ) * 2 ^ ((wE aw : ℤ) - 1075)
  · -- `q < Q`: `[q, q⁺]`
    rw [ite_eq_left (hT.2 hR)]
    have hqQ : q < Q := by
      have := hR
      rw [← (tinyIn_dec_val (w := kq) (by omega)).2, hqv, va, vb] at this
      rw [hQd, lt_div_iff₀ hb0]; exact this
    dsimp only
    rw [hkn, hk1']
    refine encl_adj (by omega) ?_ ?_
    · rw [hqv]
      have := gap (d64 kq) ((tinyIn_dec_val (w := kq) (by omega)).1) (by rw [hqv]; exact hqQ)
      rw [hqv] at this
      linarith only [this, hv2]
    · rw [hsucc]; linarith only [hv1, hQs]
  · -- `Q ≤ q`: `[q⁻, q]`
    rw [ite_eq_right (fun h => hR (hT.1 h))]
    have hQq : Q ≤ q := by
      by_contra hc; push Not at hc
      apply hR
      rw [← (tinyIn_dec_val (w := kq) (by omega)).2, hqv, va, vb]
      rw [hQd, lt_div_iff₀ hb0] at hc; exact hc
    dsimp only
    rw [hkn, hkm]
    have e : kq - 1 + 1 = kq := Nat.sub_add_cancel hk1
    have h := encl_adj (w := kq - 1) (v := v) (by omega) ?_ ?_
    · rwa [e] at h
    · have := gap (d64 (kq - 1)) fp hpQ
      linarith only [this, hv2]
    · rw [e, hqv]; linarith only [hv1, hQq]

end Mathri.Atan2.F64.AnyMode
