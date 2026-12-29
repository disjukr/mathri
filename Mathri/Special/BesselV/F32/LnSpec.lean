/-
`lnV` is within `(23/20 + (1 + 1/1000)·|log x|)·2^-53` of `log x` for every normal `x > 0` (`lnV_ok`).
-/
module

public import Mathri.Special.BesselV.F32.Elem
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Log2.F64.Red
import Mathri.Log2.Table
import Mathri.Real.Log2
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN.F32
open Mathri.Log (wAdd9 wOff9 lnKf lnKf_spec ln_red)
open Mathri.Log2 (wordAbsQ wordAbs_eq logE of_toRat? f64_word)

set_option exponentiation.threshold 2000
set_option maxRecDepth 4000

/-! ## The table -/

private def zl (i : ℕ) : ℚ := wordAbsQ (wOff9 + i * 2 ^ 46)
private def zh (i : ℕ) : ℚ := wordAbsQ (wOff9 + (i + 1) * 2 ^ 46)

/-- What the row `i` has to satisfy: `R = r`, `-log R = t`, `1/R = c`. -/
private def entOK (i : ℕ) (r t c : ℚ) : Bool :=
  decide (7 / 10 ≤ zl i) && decide (zh i ≤ 141 / 100) && decide (0 < r) && decide (|t| ≤ 36 / 100) &&
  decide (|t + (logE 30 r).lo| ≤ 1 / 2 ^ 59) && decide (|t + (logE 30 r).hi| ≤ 1 / 2 ^ 59) &&
  decide (|zl i * r - 1| ≤ 1 / 120) && decide (|zh i * r - 1| ≤ 1 / 120) && decide (|c * r - 1| ≤ 1 / 2 ^ 59) &&
  decide (zh i ≤ 2 * c) && decide (c ≤ 2 * zl i)

private def rowOK (i : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i) 0).toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i + 1) 0).toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Data.LC.getD i 0).toNat : Binary64) with
  | some r, some t, some c => entOK i r t c
  | _, _, _ => false

private theorem tabOK : ((List.range 64).all rowOK && decide (Data.LT.length = 128) && decide (Data.LC.length = 64)) = true := by decide +kernel

private structure Row (i : ℕ) (R T C : Binary64) : Prop where
  fR : Fin64 R
  fT : Fin64 T
  fC : Fin64 C
  z0 : (7 / 10 : ℝ) ≤ zl i
  z1 : (zh i : ℝ) ≤ 141 / 100
  r0 : 0 < val R
  t1 : |val T| ≤ 36 / 100
  tl : |val T + Real.log (val R)| ≤ 1 / 2 ^ 59
  w0 : |zl i * val R - 1| ≤ 1 / 120
  w1 : |zh i * val R - 1| ≤ 1 / 120
  cr : |val C * val R - 1| ≤ 1 / 2 ^ 59
  c0 : (zh i : ℝ) ≤ 2 * val C
  c1 : val C ≤ 2 * zl i

private theorem row_ok {i : ℕ} (hi : i < 64) : Row i (ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i) 0).toNat)
    (ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i + 1) 0).toNat) (ExecFloat.Binary.ofNatBits (Data.LC.getD i 0).toNat) := by
  have h := tabOK
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.1.1 i (List.mem_range.2 hi)
  unfold rowOK at h
  split at h
  · rename_i r t c hr ht hc
    obtain ⟨f1, v1⟩ := of_toRat? hr
    obtain ⟨f2, v2⟩ := of_toRat? ht
    obtain ⟨f3, v3⟩ := of_toRat? hc
    simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩ := h
    have l := Mathri.Real.log_mem_logSeries r a3 30
    have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
    replace a1 := cast a1; replace a2 := cast a2; replace a4 := cast a4; replace a5 := cast a5; replace a6 := cast a6
    replace a7 := cast a7; replace a8 := cast a8; replace a9 := cast a9; replace a10 := cast a10; replace a11 := cast a11
    push_cast at a1 a2 a4 a5 a6 a7 a8 a9 a10 a11
    refine ⟨f1, f2, f3, a1, a2, by rw [v1]; exact_mod_cast a3, by rw [v2]; exact a4, ?_, by rw [v1]; exact a7, by rw [v1]; exact a8,
      by rw [v1, v3]; exact a9, by rw [v3]; exact a10, by rw [v3]; exact a11⟩
    rw [v1, v2]
    unfold logE at a5 a6
    exact abs_le.2 ⟨by linarith only [(abs_le.1 a5).1, l.1], by linarith only [(abs_le.1 a6).2, l.2]⟩
  · exact absurd h (by decide)

/-! ## The reduction -/

private theorem idx {i : ℕ} {b : BitVec 32} (hb : b.toNat = i) (hi : i < 64) :
    rwF Data.LC b 0 = ExecFloat.Binary.ofNatBits (Data.LC.getD i 0).toNat ∧
    rwF Data.LT (b <<< 1) 0 = ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i) 0).toNat ∧
    rwF Data.LT (b <<< 1) 1 = ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i + 1) 0).toNat := by
  have h := tabOK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have s : (b <<< 1).toNat = 2 * i := by rw [BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [rwF, h.2, BitVec.toNat_add, hb]; congr 3; simp; omega
  · rw [rwF, h.1.2, BitVec.toNat_add, s]; congr 3; simp; omega
  · rw [rwF, h.1.2, BitVec.toNat_add, s]; congr 3; simp; omega

private theorem wlo (n : ℕ) : 2 ^ 52 ≤ wOff9 + n := by unfold wOff9; omega

private theorem red {x : Binary64} (hx : Fin64 x) (h : 2 ^ (-1022 : ℤ) ≤ val x) :
    ∃ i < 64, (lnI x).toNat = i ∧ ∃ k : ℤ, |k| ≤ 1024 ∧
      Fin64 (lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)) ∧
      val (lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)) = k ∧
      Fin64 (lnZ x) ∧ (zl i : ℝ) ≤ val (lnZ x) ∧ val (lnZ x) ≤ zh i ∧ val (lnZ x) * 2 ^ k = val x := by
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := ln_red hx h
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff9 at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff9 at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  have eZ : lnZ x = ExecFloat.Binary.ofNatBits zw := by simp only [lnZ]; rw [hzw]
  obtain ⟨k1, k2⟩ := lnKf_spec (kk := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) (by rw [hkk]; exact hq3)
  have mono : ∀ {a b : ℕ}, 2 ^ 52 ≤ a → a ≤ b → wordAbs a ≤ wordAbs b := fun {a b} h1 h2 => by
    rcases Nat.lt_or_ge a b with h | h
    · exact (wordAbs_lt h1 h).le
    · rw [show a = b by omega]
  refine ⟨j / 8, by omega, ?_, (q : ℤ) - 1024, by rw [abs_le]; omega, k1, by rw [k2, hkk], by rw [eZ]; exact fZ, ?_, ?_, by rw [eZ, vZ]; exact hzx⟩
  · rw [← hjj, lnI, BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  · rw [eZ, vZ, zl, ← wordAbs_eq]
    have e : j / 8 * 2 ^ 46 ≤ j * 2 ^ 43 := by clear * -; omega
    exact mono (wlo _) (Nat.le_trans (Nat.add_le_add_left e _) hz1)
  · rw [eZ, vZ, zh, ← wordAbs_eq]
    exact mono hzwlo (by omega)

/-! ## The errors -/

private theorem cN : Fin64 (f64w 0x3fe62e42fefa3800) ∧ val (f64w 0x3fe62e42fefa3800) = 3048493539143 / 2 ^ 42 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe62e42fefa3800) (q := 3048493539143 / 2 ^ 42) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; push_cast; ring⟩
private theorem cL : Fin64 (f64w 0x3d2ef35793c76730) ∧ |3048493539143 / 2 ^ 42 + val (f64w 0x3d2ef35793c76730) - Real.log 2| ≤ 1 / 2 ^ 95 ∧
    |val (f64w 0x3d2ef35793c76730)| ≤ 1 / 2 ^ 43 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3d2ef35793c76730) (q := 544487923021427 / 2 ^ 93) (by decide +kernel)
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  refine ⟨f, ?_, ?_⟩
  · rw [f64w, v, abs_le]
    unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
    norm_num at l1 l2 ⊢
    constructor <;> linarith only [l1, l2]
  · rw [f64w, v]; norm_num [abs_le]

private theorem lnW_ok : wordsOK 120 lnW (lnW.map (wz 120)) = true := by decide +kernel

private theorem taylor {w : ℝ} (hw : |w| ≤ 1 / 119) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7)| ≤ 28 / 10 ^ 18 := by
  refine (Mathri.Real.log_one_add_taylor7 (hw.trans_lt (by norm_num))).trans ?_
  have h8 : |w| ^ 8 ≤ (1 / 119) ^ 8 := pow_le_pow_left₀ (abs_nonneg w) hw 8
  rw [div_le_iff₀ (by linarith only [hw])]
  linarith only [h8, hw]

private theorem coefs {w y : ℝ} (hw : |w| ≤ 1 / 119) (h : 2 ^ 120 * y = ev (lnW.map (wz 120)) w) :
    |w ^ 2 * y - (-w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7)| ≤ 1 / 10 ^ 20 := by
  rw [show lnW.map (wz 120) = [-664613997892457936451903530140172288, 443075998594971933038943588480712704, -332306998946228968225951765070086144, 265845599156983189338156671023710208, -221537999297485966519471794240356352, 189889713683559399873832966491734016] by decide +kernel] at h
  simp only [ev] at h
  have p : ∀ n : ℕ, 2 ≤ n → |w ^ n| ≤ 1 / 14000 := fun n hn => by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg w) hw n).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num))
  have e : w ^ 2 * y = w ^ 2 * (2 ^ 120 * y) / 2 ^ 120 := by field_simp
  rw [e, h]
  push_cast
  have p3 := abs_le.1 (p 3 (by norm_num)); have p5 := abs_le.1 (p 5 (by norm_num))
  have p6 := abs_le.1 (p 6 (by norm_num)); have p7 := abs_le.1 (p 7 (by norm_num))
  rw [abs_le]
  constructor <;> ring_nf <;> linarith only [p3.1, p3.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2]

private theorem coefs1 {w y : ℝ} (hw : |w| ≤ 1 / 119) (h : 2 ^ 120 * y = ev (lnW.map (wz 120)) w) : |y| ≤ 9 / 10 := by
  rw [show lnW.map (wz 120) = [-664613997892457936451903530140172288, 443075998594971933038943588480712704, -332306998946228968225951765070086144, 265845599156983189338156671023710208, -221537999297485966519471794240356352, 189889713683559399873832966491734016] by decide +kernel] at h
  simp only [ev] at h
  have p : ∀ n : ℕ, 1 ≤ n → |w ^ n| ≤ 1 / 119 := fun n hn => by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg w) hw n).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num))
  have e : y = (2 ^ 120 * y) / 2 ^ 120 := by field_simp
  rw [e, h]
  push_cast
  have p1 := abs_le.1 hw
  have p2 := abs_le.1 (p 2 (by norm_num)); have p3 := abs_le.1 (p 3 (by norm_num))
  have p4 := abs_le.1 (p 4 (by norm_num)); have p5 := abs_le.1 (p 5 (by norm_num))
  rw [abs_le]
  constructor <;> ring_nf <;> linarith only [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2]

private theorem poly_ok (fma : Bool) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 119) :
    Fin64 (poF fma 3 lnW w) ∧ |val (poF fma 3 lnW w)| ≤ 1 ∧
      |val w ^ 2 * val (poF fma 3 lnW w) - (Real.log (1 + val w) - val w)| ≤ 31 / 10 ^ 18 := by
  obtain ⟨hc, hv, ha⟩ := wordsOK_spec lnW_ok
  have l1e : l1 (lnW.map (wz 120)) ≤ 16 * 2 ^ 117 := by decide +kernel
  have A : absF (fls lnW) ≤ 2 := by
    have : (l1 (lnW.map (wz 120)) : ℝ) ≤ 16 * 2 ^ 117 := by exact_mod_cast l1e
    rw [← ha] at this
    linarith only [this]
  have hw1 : |val w| ≤ 1 := hw.trans (by norm_num)
  obtain ⟨f, e⟩ := est5 fma fw hw1 (k := 3) (by norm_num) hc (by simp [fls, lnW]) (A.trans (by norm_num))
  have e' : |val (poF fma 3 lnW w) - pvF (fls lnW) (val w)| ≤ 1 / 2 ^ 45 := by
    refine e.trans ?_
    have t : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := by
      rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [t, A]
  have c := coefs hw (hv (val w))
  have t := taylor hw
  have s2 : val w ^ 2 ≤ 1 / 14000 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans (by norm_num)
  have s0 := sq_nonneg (val w)
  refine ⟨f, ?_, ?_⟩
  · have q0 := coefs1 hw (hv (val w))
    have := abs_sub_abs_le_abs_sub (val (poF fma 3 lnW w)) (pvF (fls lnW) (val w))
    linarith only [this, e', q0]
  · have m : |val w ^ 2 * (val (poF fma 3 lnW w) - pvF (fls lnW) (val w))| ≤ 1 / 14000 * (1 / 2 ^ 45) := by
      rw [abs_mul, abs_of_nonneg s0]; exact mul_le_mul s2 e' (abs_nonneg _) (by norm_num)
    rw [mul_sub] at m
    obtain ⟨m1, m2⟩ := abs_le.1 m
    obtain ⟨c1, c2⟩ := abs_le.1 c
    obtain ⟨t1, t2⟩ := abs_le.1 t
    norm_num at m1 m2 c1 c2 t1 t2 ⊢
    exact abs_le.2 ⟨by linarith only [m1, m2, c1, c2, t1, t2], by linarith only [m1, m2, c1, c2, t1, t2]⟩

/-- `log` near `1`. -/
private theorem log_lip {a b d : ℝ} (ha : 118 / 119 ≤ a) (hb : 118 / 119 ≤ b) (h : |a - b| ≤ d) : |Real.log a - Real.log b| ≤ 119 / 118 * d := by
  have key : ∀ {a b : ℝ}, 118 / 119 ≤ a → 118 / 119 ≤ b → a - b ≤ d → 0 ≤ d → Real.log a - Real.log b ≤ 119 / 118 * d := fun {a b} ha hb h d0 => by
    have a0 : 0 < a := by linarith only [ha]
    have b0 : 0 < b := by linarith only [hb]
    rw [← Real.log_div a0.ne' b0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [show a / b - 1 = (a - b) / b by field_simp, div_le_iff₀ b0]
    have := mul_le_mul_of_nonneg_left hb d0
    linarith only [this, h]
  have d0 := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact abs_le.2 ⟨by linarith only [key hb ha (by linarith only [h1]) d0], key ha hb h2 d0⟩

private theorem rb {e a B : ℝ} (h : |e| ≤ |a| / 2 ^ 53 + 1 / 2 ^ 200) (hB : |a| ≤ B) : |e| ≤ B / 2 ^ 53 + 1 / 2 ^ 200 :=
  h.trans (by gcongr)

private theorem comb {k R T C Z w q ww kl l s y v L2 X : ℝ} {kk : ℤ} (hk : k = kk) (k1 : |k| ≤ 1024) (R0 : 0 < R) (Z0 : 0 < Z) (hX : Z * 2 ^ kk = X)
    (tl : |T + Real.log R| ≤ 1 / 2 ^ 59) (T1 : |T| ≤ 36 / 100) (cr : |C * R - 1| ≤ 1 / 2 ^ 59) (hw : |Z * R - 1| ≤ 1 / 120)
    (L2e : |3048493539143 / 2 ^ 42 + L2 - Real.log 2| ≤ 1 / 2 ^ 95) (L21 : |L2| ≤ 1 / 2 ^ 43)
    (ew : |w - (Z - C) * R| ≤ |(Z - C) * R| / 2 ^ 53 + 1 / 2 ^ 200)
    (hq : |w| ≤ 1 / 119 → |q| ≤ 1 ∧ |w ^ 2 * q - (Real.log (1 + w) - w)| ≤ 31 / 10 ^ 18)
    (eww : |ww - w * w| ≤ |w * w| / 2 ^ 53 + 1 / 2 ^ 200) (ekl : |kl - k * L2| ≤ |k * L2| / 2 ^ 53 + 1 / 2 ^ 200)
    (el : ∀ M, |ww * q| + |kl| ≤ M → M ≤ 1 → |l - (ww * q + kl)| ≤ 1 / 2 ^ 51 * M + 1 / 2 ^ 198)
    (es : |s - (T + w)| ≤ |T + w| / 2 ^ 53 + 1 / 2 ^ 200) (ey : |y - (s + l)| ≤ |s + l| / 2 ^ 53 + 1 / 2 ^ 200)
    (ev : |v - (k * (3048493539143 / 2 ^ 42) + y)| ≤ |k * (3048493539143 / 2 ^ 42) + y| / 2 ^ 53 + 1 / 2 ^ 200) :
    |v - Real.log X| ≤ (23 / 20 + (1 + 1 / 1000) * |Real.log X|) / 2 ^ 53 := by
  have hW : |w - (Z * R - 1)| ≤ 1 / 40 / 2 ^ 53 := by
    obtain ⟨a1, a2⟩ := abs_le.1 cr
    obtain ⟨b1, b2⟩ := abs_le.1 hw
    have n : |(Z - C) * R| ≤ 1 / 119 := by
      rw [show (Z - C) * R = (Z * R - 1) - (C * R - 1) by ring]
      norm_num at a1 a2 ⊢; exact abs_le.2 ⟨by linarith only [a1, a2, b1, b2], by linarith only [a1, a2, b1, b2]⟩
    obtain ⟨c1, c2⟩ := abs_le.1 (rb ew n)
    norm_num at a1 a2 c1 c2 ⊢
    exact abs_le.2 ⟨by linarith only [a1, a2, c1, c2], by linarith only [a1, a2, c1, c2]⟩
  have w1 : |w| ≤ 1 / 119 := by
    have := abs_sub_abs_le_abs_sub w (Z * R - 1)
    linarith only [this, hW, hw]
  obtain ⟨q1, eq⟩ := hq w1
  obtain ⟨w2, w3⟩ := abs_le.1 w1
  obtain ⟨z2, z3⟩ := abs_le.1 hw
  have lw := log_lip (a := 1 + w) (b := Z * R) (d := 1 / 40 / 2 ^ 53) (by linarith only [w2]) (by linarith only [z2]) (by
    rw [show 1 + w - Z * R = w - (Z * R - 1) by ring]; exact hW)
  have lX : Real.log X = k * Real.log 2 + (Real.log (Z * R) - Real.log R) := by
    rw [← hX, Real.log_mul Z0.ne' (by positivity), Real.log_zpow, Real.log_mul Z0.ne' R0.ne', hk]; ring
  -- `k·L2`
  have kL : |k * L2| ≤ 1 / 2 ^ 33 := by
    rw [abs_mul]; exact (mul_le_mul k1 L21 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have kE : |k * (3048493539143 / 2 ^ 42 + L2 - Real.log 2)| ≤ 1 / 2 ^ 85 := by
    rw [abs_mul]; exact (mul_le_mul k1 L2e (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ekl' := rb ekl kL
  have w2b : |w * w| ≤ 1 / 14000 := by
    rw [abs_mul]; exact (mul_le_mul w1 w1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have eww' := rb eww w2b
  have eq2 : |(ww - w * w) * q| ≤ 1 / 14000 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [abs_mul]; exact (mul_le_mul eww' q1 (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
  have wq : |w * w * q| ≤ 1 / 14000 := by
    rw [abs_mul]; exact (mul_le_mul w2b q1 (abs_nonneg _) (by norm_num)).trans (le_of_eq (mul_one _))
  have el' := el (1 / 13000) (by
    have a := abs_sub_abs_le_abs_sub (ww * q) (w * w * q)
    rw [← sub_mul] at a
    have b := abs_sub_abs_le_abs_sub kl (k * L2)
    linarith only [a, b, eq2, ekl', kL, wq]) (by norm_num)
  -- the sums
  have Tw : |T + w| ≤ 3685 / 10000 := (abs_add_le _ _).trans (by linarith only [T1, w1])
  have es' := rb es Tw
  obtain ⟨e1, e2⟩ := abs_le.1 es'
  obtain ⟨f1, f2⟩ := abs_le.1 el'
  obtain ⟨g1, g2⟩ := abs_le.1 eq2
  obtain ⟨h1, h2⟩ := abs_le.1 ekl'
  obtain ⟨i1, i2⟩ := abs_le.1 kL
  obtain ⟨j1, j2⟩ := abs_le.1 wq
  obtain ⟨n1, n2⟩ := abs_le.1 Tw
  have sl : |s + l| ≤ 369 / 1000 := by
    norm_num at e1 e2 f1 f2 g1 g2 h1 h2 i1 i2 j1 j2 n1 n2 ⊢
    exact abs_le.2 ⟨by linarith only [e1, f1, g1, h1, i1, j1, n1], by linarith only [e2, f2, g2, h2, i2, j2, n2]⟩
  obtain ⟨o1, o2⟩ := abs_le.1 (rb ey sl)
  obtain ⟨p1, p2⟩ := abs_le.1 eq
  obtain ⟨r1, r2⟩ := abs_le.1 lw
  obtain ⟨t1, t2⟩ := abs_le.1 tl
  obtain ⟨u1, u2⟩ := abs_le.1 kE
  have key : |k * (3048493539143 / 2 ^ 42) + y - Real.log X| ≤ 114 / 100 / 2 ^ 53 := by
    have id : k * (3048493539143 / 2 ^ 42) + y - Real.log X = (y - (s + l)) + (s - (T + w)) + (l - (ww * q + kl)) + (ww - w * w) * q + (kl - k * L2) +
        (w ^ 2 * q - (Real.log (1 + w) - w)) + (Real.log (1 + w) - Real.log (Z * R)) + (T + Real.log R) +
        k * (3048493539143 / 2 ^ 42 + L2 - Real.log 2) := by rw [lX]; ring
    rw [id]
    norm_num at e1 e2 f1 f2 g1 g2 h1 h2 o1 o2 p1 p2 r1 r2 t1 t2 u1 u2 ⊢
    exact abs_le.2 ⟨by linarith only [e1, f1, g1, h1, o1, p1, r1, t1, u1], by linarith only [e2, f2, g2, h2, o2, p2, r2, t2, u2]⟩
  have a := abs_sub_abs_le_abs_sub (k * (3048493539143 / 2 ^ 42) + y) (Real.log X)
  have b := abs_sub_le v (k * (3048493539143 / 2 ^ 42) + y) (Real.log X)
  have c := abs_nonneg (Real.log X)
  linarith only [key, ev, a, b, c]

theorem lnV_ok (fma : Bool) {x : Binary64} (hx : Fin64 x) (h : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lnV fma x) ∧ |val (lnV fma x) - Real.log (val x)| ≤ (23 / 20 + (1 + 1 / 1000) * |Real.log (val x)|) / 2 ^ 53 := by
  obtain ⟨i, hi, hI, k, k1, fk, vk, fZ, Z0, Z1, hX⟩ := red hx h
  obtain ⟨fR, fT, fC, z0, z1, r0, t1, tl, w0, w1, cr, c0, c1⟩ := row_ok hi
  obtain ⟨i1, i2, i3⟩ := idx hI hi
  unfold lnV
  simp only []
  rw [i1, i2, i3]
  generalize (ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i) 0).toNat : Binary64) = R at *
  generalize (ExecFloat.Binary.ofNatBits (Data.LT.getD (2 * i + 1) 0).toNat : Binary64) = T at *
  generalize (ExecFloat.Binary.ofNatBits (Data.LC.getD i 0).toNat : Binary64) = C at *
  generalize lnZ x = Z at *
  generalize lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) = K at *
  obtain ⟨fN, vN⟩ := cN
  obtain ⟨fL, eL, bL⟩ := cL
  generalize f64w 0x3fe62e42fefa3800 = N at *
  generalize f64w 0x3d2ef35793c76730 = L at *
  have K1 : |val K| ≤ 1024 := by rw [vk, ← Int.cast_abs]; exact_mod_cast k1
  have Zp : 0 < val Z := by linarith only [z0, Z0]
  have hw : |val Z * val R - 1| ≤ 1 / 120 := (Mathri.Log2.abs_mul_sub_one_le_ends r0.le Z0 Z1).trans (max_le w0 w1)
  have Zh : val Z ≤ 141 / 100 := Z1.trans z1
  have Cb : |val Z - val C| ≤ 3 := abs_le.2 ⟨by linarith only [c1, z0, Zh, Z0, Zp], by linarith only [c0, Zh, Zp, Z1, z0, Z0]⟩
  have gZ : Model.roundAt fmt (val Z - val C) = val Z - val C :=
    sterbenz (onGrid_val fZ) (onGrid_val fC) (by linarith only [c0, Z1]) (by linarith only [c1, Z0])
  obtain ⟨f1, v1⟩ := sub_ok fZ fC (Cb.trans (by norm_num))
  rw [gZ] at v1
  have nb : |(val Z - val C) * val R| ≤ 1 / 100 := by
    rw [show (val Z - val C) * val R = (val Z * val R - 1) - (val C * val R - 1) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [cr, hw]
  obtain ⟨f2, v2⟩ := mul_ok f1 fR (by rw [v1]; exact nb.trans (by norm_num))
  rw [v1] at v2
  have ew := rn_err ((val Z - val C) * val R)
  rw [← v2] at ew
  generalize (Z - C) * R = w at *
  have w2 : |val w| ≤ 1 / 50 := by
    have := abs_sub_abs_le_abs_sub (val w) ((val Z - val C) * val R)
    have e := rb ew nb
    linarith only [this, e, nb]
  have l59 : |val T + val w| ≤ 1 := (abs_add_le _ _).trans (by linarith only [t1, w2])
  obtain ⟨f3, v3⟩ := add_ok fT f2 (l59.trans (by norm_num))
  have es := rn_err (val T + val w)
  rw [← v3] at es
  generalize T + w = S at *
  have ww1 : |val w * val w| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul w2 w2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f4, v4⟩ := mul_ok f2 f2 (ww1.trans (by norm_num))
  have eww := rn_err (val w * val w)
  rw [← v4] at eww
  have kl1 : |val K * val L| ≤ 1 / 2 ^ 33 := by rw [abs_mul]; exact (mul_le_mul K1 bL (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f5, v5⟩ := mul_ok fk fL (kl1.trans (by norm_num))
  have ekl := rn_err (val K * val L)
  rw [← v5] at ekl
  generalize K * L = Y at *
  -- `w` is small
  have w3 : |val w| ≤ 1 / 119 := by
    have := abs_sub_abs_le_abs_sub (val w) ((val Z - val C) * val R)
    have n : |(val Z - val C) * val R| ≤ 1 / 120 + 1 / 2 ^ 59 := by
      rw [show (val Z - val C) * val R = (val Z * val R - 1) - (val C * val R - 1) by ring]
      exact (abs_sub _ _).trans (add_le_add hw cr)
    have e := rb ew nb
    linarith only [this, e, n]
  obtain ⟨f6, q1, q2⟩ := poly_ok fma f2 w3
  generalize poF fma 3 lnW w = Q at *
  generalize w * w = W at *
  have a3 : |val w * val w| ≤ 1 / 14000 := by rw [abs_mul]; exact (mul_le_mul w3 w3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have b1 : |val W * val Q| + |val Y| ≤ 1 := by
    have a1 := abs_sub_abs_le_abs_sub (val W) (val w * val w)
    have a2 := abs_sub_abs_le_abs_sub (val Y) (val K * val L)
    have a4 := rb eww a3
    have a5 := rb ekl kl1
    have a6 : |val W * val Q| ≤ |val W| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) q1
    linarith only [a1, a2, a3, a4, a5, a6, kl1]
  obtain ⟨f7, e7⟩ := ma_ok fma f4 f6 f5 b1 (one_le_pow₀ (by norm_num))
  have e8 : ∀ M, |val W * val Q| + |val Y| ≤ M → M ≤ 1 → |val (maM .nearest fma W Q Y) - (val W * val Q + val Y)| ≤ 1 / 2 ^ 51 * M + 1 / 2 ^ 198 :=
    fun M hM h1 => (ma_ok fma f4 f6 f5 hM (h1.trans (one_le_pow₀ (by norm_num)))).2
  generalize maM .nearest fma W Q Y = l at *
  have l2 : |val l| ≤ 2 := by
    have a1 := abs_sub_abs_le_abs_sub (val l) (val W * val Q + val Y)
    have a2 := (abs_add_le (val W * val Q) (val Y)).trans b1
    linarith only [a1, a2, e7]
  have S2 : |val S| ≤ 2 := by
    have a1 := abs_sub_abs_le_abs_sub (val S) (val T + val w)
    have a2 := rb es l59
    linarith only [a1, a2, l59]
  have sl := (abs_add_le (val S) (val l)).trans (add_le_add S2 l2)
  obtain ⟨f8, v8⟩ := add_ok f3 f7 (sl.trans (by norm_num))
  have ey := rn_err (val S + val l)
  rw [← v8] at ey
  generalize S + l = y at *
  have y5 : |val y| ≤ 5 := by
    have a1 := abs_sub_abs_le_abs_sub (val y) (val S + val l)
    have a2 := rb ey sl
    linarith only [a1, a2, sl]
  have kn : |val K * val N| ≤ 1024 := by
    rw [abs_mul, vN]; exact (mul_le_mul K1 (by norm_num [abs_le] : |(3048493539143 : ℝ) / 2 ^ 42| ≤ 1) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f9, v9⟩ := mul_ok fk fN (kn.trans (by norm_num))
  have two : (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 := by norm_num
  have ei : (k : ℝ) * (3048493539143 / 2 ^ 42) = ((k * 3048493539143 : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by rw [two]; push_cast; ring
  have v9' : val (K * N) = val K * (3048493539143 / 2 ^ 42) := by
    rw [v9, vN, vk, ei]
    refine roundAt_of_onGrid (onGrid_of_int _ _ ?_ (by norm_num))
    rw [abs_mul, show |(3048493539143 : ℤ)| = 3048493539143 by norm_num]; omega
  have kn' : |val (K * N)| ≤ 1024 := by rw [v9', ← vN]; exact kn
  obtain ⟨f10, v10⟩ := add_ok f9 f8 (((abs_add_le _ _).trans (add_le_add kn' y5)).trans (by norm_num))
  have ev := rn_err (val (K * N) + val y)
  rw [← v10, v9'] at ev
  exact ⟨f10, comb vk K1 r0 Zp hX tl t1 cr hw eL bL ew (fun _ => ⟨q1, q2⟩) eww ekl e8 es ey ev⟩

end Mathri.Special.BesselV.F32
