/-
The binary64 `riemann_zeta` from `-269` down (`far_spec`): `+0` at the even integers, and elsewhere the
infinity of the sign of `ζ`, whose magnitude is above `2^1025` there: the distance of `s` from the even
integers is at least `2^-44`.
-/
module

public import Mathri.Special.RiemannZeta.F64.Fn
public import Mathri.Special.RiemannZeta.EulerMac
public import Mathri.F64.Result
import Mathri.Special.RiemannZeta.Reflect
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open scoped Nat

set_option exponentiation.threshold 2000

/-! ## The size of `ζ` -/

private theorem fac_big : ∀ n : ℕ, (2 : ℝ) ^ 1068 * 6.2832 ^ (n + 271) ≤ ((n + 269)! : ℕ)
  | 0 => by
    have h : 2 ^ 1068 * 62832 ^ 271 ≤ (269)! * 10000 ^ 271 := by decide +kernel
    have h : (2 : ℝ) ^ 1068 * 62832 ^ 271 ≤ ((269)! : ℕ) * 10000 ^ 271 := by exact_mod_cast h
    rw [show (6.2832 : ℝ) = 62832 / 10000 by norm_num, Nat.zero_add, Nat.zero_add, div_pow, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    exact h
  | n + 1 => by
    have h := fac_big n
    rw [show n + 1 + 269 = (n + 269) + 1 by ring, Nat.factorial_succ, show n + 1 + 271 = (n + 271) + 1 by ring,
      pow_succ (6.2832 : ℝ)]
    push_cast
    have h1 : (6.2832 : ℝ) ≤ n + 269 + 1 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 := mul_le_mul h1 h (by positivity) (by positivity)
    linarith only [h2]

theorem zetaR_big64 {s : ℝ} (hs : s ≤ -269) (h : 1 / 2 ^ 44 ≤ |Real.sin (Real.pi * s / 2)|) :
    2 ^ 1025 ≤ |zetaR s| := by
  have hs0 : s < 0 := by linarith only [hs]
  have h1 : 0 < 2 * (2 * Real.pi) ^ (-(1 - s)) * Real.Gamma (1 - s) :=
    mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith only [hs]))
  have h2 : 1 ≤ zetaR (1 - s) := one_le_zetaR (by linarith only [hs])
  rw [zetaR_reflect hs0, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos (by linarith only [h2] : 0 < zetaR (1 - s))]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊1 - s⌋₊ = n + 270 := by
    have : 270 ≤ ⌊1 - s⌋₊ := Nat.le_floor (by push_cast; linarith only [hs])
    exact ⟨⌊1 - s⌋₊ - 270, by omega⟩
  have b1 : ((n + 270 : ℕ) : ℝ) ≤ 1 - s := by rw [← hn]; exact Nat.floor_le (by linarith only [hs0])
  have b2 : 1 - s < ((n + 270 : ℕ) : ℝ) + 1 := by rw [← hn]; exact Nat.lt_floor_add_one _
  have hG : ((n + 269)! : ℝ) ≤ Real.Gamma (1 - s) := by
    have e : Real.Gamma ((n + 270 : ℕ) : ℝ) = (n + 269)! := by
      have := Real.Gamma_nat_eq_factorial (n + 269)
      rw [← this]; congr 1; push_cast; ring
    rw [← e]
    refine Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ b1 <;> simp only [Set.mem_Ici]
    · push_cast; linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · linarith only [hs]
  have h7 : 2 * Real.pi ≤ 6.2832 := by linarith only [Real.pi_lt_d4]
  have hP : 1 / (6.2832 : ℝ) ^ (n + 271) ≤ (2 * Real.pi) ^ (-(1 - s)) := by
    rw [Real.rpow_neg (by positivity), ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine (Real.rpow_le_rpow (by positivity) h7 (by linarith only [hs0])).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast at b2 ⊢; linarith only [b2])
  have hF := fac_big n
  have k1 : (2 : ℝ) ^ 1068 ≤ (2 * Real.pi) ^ (-(1 - s)) * Real.Gamma (1 - s) := by
    have := mul_le_mul hP (hF.trans hG) (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have k2 : (2 : ℝ) ^ 1069 ≤ 2 * (2 * Real.pi) ^ (-(1 - s)) * Real.Gamma (1 - s) := by
    rw [show (2 : ℝ) ^ 1069 = 2 * 2 ^ 1068 by rw [← pow_succ']]
    linarith only [k1]
  have k3 := mul_le_mul k2 h (by positivity) h1.le
  have k4 := mul_le_mul k3 h2 (by norm_num) (mul_nonneg h1.le (abs_nonneg _))
  refine le_trans (le_of_eq ?_) k4
  rw [mul_one, show (2 : ℝ) ^ 1069 = 2 ^ 1025 * 2 ^ 44 by rw [← pow_add]]
  field_simp

private theorem sin_shift (s : ℝ) : Real.sin (Real.pi * s / 2) = -Real.sin (Real.pi * (s - 2) / 2) := by
  rw [show Real.pi * s / 2 = Real.pi * (s - 2) / 2 + Real.pi by ring, Real.sin_add_pi]

/-- The sign and the size of `sin(πs/2)` at `s = 2n + 2h`. -/
private theorem sin_sign {s h : ℝ} {n : ℤ} (hs : s = 2 * n + 2 * h) (h0 : 1 / 2 ^ 45 ≤ |h|) (h1 : |h| ≤ 1 / 2) :
    1 / 2 ^ 44 ≤ |Real.sin (Real.pi * s / 2)| ∧
      ((n % 2 = 0 ↔ 0 < h) → 0 < Real.sin (Real.pi * s / 2)) ∧
      (¬ (n % 2 = 0 ↔ 0 < h) → Real.sin (Real.pi * s / 2) < 0) := by
  have p44 : (0 : ℝ) < 1 / 2 ^ 44 := by positivity
  have pos : ∀ {q : ℝ}, 1 / 2 ^ 44 ≤ q → q = Real.sin (Real.pi * s / 2) → (n % 2 = 0 ↔ 0 < h) →
      1 / 2 ^ 44 ≤ |Real.sin (Real.pi * s / 2)| ∧
      ((n % 2 = 0 ↔ 0 < h) → 0 < Real.sin (Real.pi * s / 2)) ∧
      (¬ (n % 2 = 0 ↔ 0 < h) → Real.sin (Real.pi * s / 2) < 0) := fun hq e hc => by
    rw [← e, abs_of_pos (by linarith only [hq, p44])]
    exact ⟨hq, fun _ => by linarith only [hq, p44], fun k => absurd hc k⟩
  have neg : ∀ {q : ℝ}, 1 / 2 ^ 44 ≤ q → q = Real.sin (Real.pi * (s - 2) / 2) → ¬ (n % 2 = 0 ↔ 0 < h) →
      1 / 2 ^ 44 ≤ |Real.sin (Real.pi * s / 2)| ∧
      ((n % 2 = 0 ↔ 0 < h) → 0 < Real.sin (Real.pi * s / 2)) ∧
      (¬ (n % 2 = 0 ↔ 0 < h) → Real.sin (Real.pi * s / 2) < 0) := fun hq e hc => by
    rw [sin_shift, ← e, abs_neg, abs_of_pos (by linarith only [hq, p44])]
    exact ⟨hq, fun k => absurd k hc, fun _ => by linarith only [hq, p44]⟩
  have hn : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + ((n % 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2) + n % 2)
  generalize n / 2 = a at hn
  rcases le_or_gt h 0 with hh | hh
  · rw [abs_of_nonpos hh] at h0 h1
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with e | e
    · rw [e, Int.cast_zero, add_zero] at hn
      refine neg (q := _) ?_ rfl (by rw [e]; exact fun k => absurd (k.1 rfl) (not_lt.2 hh))
      exact le_trans (by linarith only [h0]) (sin_ge (t := -(2 * h)) (a := a - 1) (by linarith only [hh])
        (by linarith only [h1]) (.inr (by rw [hs, hn]; push_cast; ring)))
    · rw [e, Int.cast_one] at hn
      refine pos (q := _) ?_ rfl (by rw [e]; exact ⟨fun k => absurd k (by norm_num), fun k => absurd hh (not_le.2 k)⟩)
      exact le_trans (by linarith only [h0]) (sin_ge (t := -(2 * h)) (a := a) (by linarith only [hh])
        (by linarith only [h1]) (.inr (by rw [hs, hn]; ring)))
  · rw [abs_of_pos hh] at h0 h1
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with e | e
    · rw [e, Int.cast_zero, add_zero] at hn
      refine pos (q := _) ?_ rfl (by rw [e]; exact ⟨fun _ => hh, fun _ => rfl⟩)
      exact le_trans (by linarith only [h0]) (sin_ge (t := 2 * h) (a := a) (by linarith only [hh])
        (by linarith only [h1]) (.inl (by rw [hs, hn]; ring)))
    · rw [e, Int.cast_one] at hn
      refine neg (q := _) ?_ rfl (by rw [e]; exact fun k => absurd (k.2 hh) (by norm_num))
      exact le_trans (by linarith only [h0]) (sin_ge (t := 2 * h) (a := a) (by linarith only [hh])
        (by linarith only [h1]) (.inl (by rw [hs, hn]; ring)))

/-! ## The words -/

/-- The low bit of the word of an integer from `2^52` up to `2^53`, in magnitude. -/
private theorem low_bit {t : Binary64} (ft : Fin64 t) {n : ℤ} (vt : val t = -(n : ℝ)) (h1 : 2 ^ 52 ≤ n) (h2 : n ≤ 2 ^ 53) :
    ((ExecFloat.Binary.toNatBits t % 2 : ℕ) : ℤ) = n % 2 := by
  have n0 : (2 : ℝ) ^ 52 ≤ n := by exact_mod_cast h1
  have ha : |val t| = n := by rw [vt, abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) n0)]
  have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp ft (c := 2 ^ 52) le_rfl).1 (not_le.1 hc)
    have e : wordAbs (2 ^ 52) ≤ 1 := by
      refine (wordAbs_bounds _).2.le.trans ?_
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    rw [ha] at this
    linarith only [this, e, n0]
  obtain ⟨g1, g2, g3, g4⟩ := sp64_abs ft hw
  rw [← g4, ha] at g3
  rcases h2.lt_or_eq with h | h
  · have := toNatBits_mod_normal _ g1 n 0 (by rw [g3, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
    rw [g2] at this
    omega
  · have := toNatBits_mod_normal _ g1 (2 ^ 52) 1 (by rw [g3, h]; push_cast; norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [g2] at this
    omega

private theorem inf_word (a b : BitVec 64) :
    ((((a ^^^ (b <<< 63)) &&& 0x8000000000000000#64) ||| wInf).toNat) =
      if (a.toNat < 2 ^ 63 ↔ b.toNat % 2 = 0) then 0x7ff0000000000000 else 0xfff0000000000000 := by
  have h : (a ^^^ (b <<< 63)) &&& 0x8000000000000000#64 =
      if (a.toNat < 2 ^ 63 ↔ b.toNat % 2 = 0) then 0#64 else 0x8000000000000000#64 := by
    have ha := a.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.and_two_pow, BitVec.toNat_xor,
      Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    have e1 : (a.toNat / 2 ^ 63 % 2 = 1) ↔ ¬ a.toNat < 2 ^ 63 := by omega
    have e2 : (b.toNat * 2 ^ 63 % 2 ^ 64 / 2 ^ 63 % 2 = 1) ↔ ¬ b.toNat % 2 = 0 := by omega
    have d1 : decide (a.toNat / 2 ^ 63 % 2 = 1) = decide (¬ a.toNat < 2 ^ 63) := decide_eq_decide.2 e1
    have d2 : decide (b.toNat * 2 ^ 63 % 2 ^ 64 / 2 ^ 63 % 2 = 1) = decide (¬ b.toNat % 2 = 0) := decide_eq_decide.2 e2
    rw [d1, d2]
    by_cases k1 : a.toNat < 2 ^ 63 <;> by_cases k2 : b.toNat % 2 = 0 <;>
      simp only [k1, k2, not_true, not_false_iff, decide_true, decide_false, iff_true, iff_false,
        ite_true, ite_false] <;> rfl
  rw [h]; split_ifs <;> rfl

private theorem wH_val : Fin64 (d64 wH) ∧ val (d64 wH) = 1 / 2 := by
  have := of_decodes (w := wH) (q := 1 / 2) (by decide +kernel)
  push_cast at this; exact this

private theorem w52_val : Fin64 (d64 w52) ∧ val (d64 w52) = 2 ^ 52 := by
  have := of_decodes (w := w52) (q := 2 ^ 52) (by decide +kernel)
  push_cast at this; exact this

/-- The steps of `farF` on `-2^53 < x ≤ -269`. -/
private theorem far_steps {x : Binary64} (fx : Fin64 x) (h1 : val x ≤ -269) (h2 : -(2 : ℝ) ^ 53 < val x) :
    let y := x * d64 wH
    let t := y - d64 w52
    let h := y - (t + d64 w52)
    ∃ n : ℤ, val x = 2 * n + 2 * val h ∧ Fin64 h ∧ |val h| ≤ 1 / 2 ∧ (val h = 0 ∨ 1 / 2 ^ 45 ≤ |val h|) ∧
      ((ExecFloat.Binary.toNatBits t % 2 : ℕ) : ℤ) = n % 2 := by
  intro y t h
  obtain ⟨fH, vH⟩ := wH_val
  obtain ⟨fC, vC⟩ := w52_val
  have big : (2 : ℝ) ^ 54 ≤ 2 ^ 64 := by norm_num
  obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) 8 (by
    rw [abs_of_neg (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (2 : ℝ) ^ ((8 : ℤ) - 52) = 1 / 2 ^ 44 by norm_num] at hk
  -- `y`
  have gy : OnGrid (val x * val (d64 wH)) := by
    obtain ⟨m, e, hx, hm, he⟩ := onGrid_val fx
    by_cases he' : -1073 ≤ e
    · rw [vH, hx, show (m : ℝ) * 2 ^ e * (1 / 2) = m * 2 ^ (e - 1) by rw [zpow_sub_one₀ (by norm_num)]; ring]
      exact onGrid_of_int m _ hm (by omega)
    · exfalso
      have hm' : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm.le
      have hp : (2 : ℝ) ^ e ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hm' hp (by positivity) (by positivity)
      have e1 : |val x| = |(m : ℝ)| * 2 ^ e := by rw [hx, abs_mul, abs_of_pos (two_zpow_pos e)]
      rw [← e1, abs_of_neg (by linarith only [h1])] at this
      norm_num at this
      linarith only [this, h1]
  have fy : Fin64 y := (mul_ok fx fH (by
    rw [vH, abs_le]; constructor <;> linarith only [h1, h2, big])).1
  have vy : val y = val x / 2 := by rw [show val y = val x * val (d64 wH) from mul_exact fy gy, vH]; ring
  -- `t`
  obtain ⟨ft, vt⟩ := sub_ok fy fC (by rw [vy, vC, abs_le]; constructor <;> linarith only [h1, h2, big])
  rw [vy, vC] at vt
  have hv : val x / 2 - 2 ^ 52 < 0 := by linarith only [h1]
  obtain ⟨hd, N, hN⟩ := round_near (val x / 2 - 2 ^ 52) 52 (by norm_num)
    (by rw [abs_of_neg hv]; norm_num; linarith only [h1]) (by rw [abs_of_neg hv]; norm_num; linarith only [h2])
  rw [← vt] at hd hN
  rw [show (2 : ℝ) ^ ((52 : ℤ) - 53) = 1 / 2 by norm_num] at hd
  rw [show (2 : ℝ) ^ ((52 : ℤ) - 52) = 1 by norm_num, mul_one] at hN
  have hd' := abs_le.1 hd
  have N1 : -(2 : ℤ) ^ 53 ≤ N := by
    have : (-(2 : ℝ) ^ 53) - 1 < N := by rw [← hN]; linarith only [hd'.1, h2]
    have : (-(2 : ℤ) ^ 53) - 1 < N := by exact_mod_cast this
    omega
  have N2 : N ≤ -(2 : ℤ) ^ 52 := by
    have : (N : ℝ) < -(2 : ℝ) ^ 52 := by rw [← hN]; linarith only [hd'.2, h1]
    exact (by exact_mod_cast this : N < -(2 : ℤ) ^ 52).le
  have N1R : -(2 : ℝ) ^ 53 ≤ N := by exact_mod_cast N1
  have N2R : (N : ℝ) ≤ -(2 : ℝ) ^ 52 := by exact_mod_cast N2
  -- `t + 2^52`
  obtain ⟨fs, vs⟩ := add_ex ft fC (by
      rw [show val t = N from hN, vC, show (N : ℝ) + 2 ^ 52 = ((N + 2 ^ 52 : ℤ) : ℝ) * 2 ^ (0 : ℤ) by push_cast; ring]
      exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
    (by rw [show val t = N from hN, vC, abs_le]; constructor <;> linarith only [N1R, N2R, big])
  rw [show val t = N from hN, vC] at vs
  -- `h`
  have kX : val x * 2 ^ 44 = k := by rw [hk]; field_simp
  have hq : val y - val (t + d64 w52) = ((k - (N + 2 ^ 52) * 2 ^ 45 : ℤ) : ℝ) * (1 / 2 ^ 45) := by
    rw [vy, vs, hk]; push_cast; ring
  have hh : |val y - val (t + d64 w52)| ≤ 1 / 2 := by
    rw [vy, vs, abs_le]
    rw [show val t = N from hN] at hd'
    constructor <;> linarith only [hd'.1, hd'.2]
  generalize k - (N + 2 ^ 52) * 2 ^ 45 = q at hq
  have hq1 : |q| < 2 ^ 53 := by
    rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 45)] at hh
    have : |(q : ℝ)| < 2 ^ 53 := by linarith only [hh]
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  obtain ⟨fh, vh⟩ := sub_ex fy fs (by
      rw [hq, show (1 : ℝ) / 2 ^ 45 = 2 ^ (-45 : ℤ) by norm_num]; exact onGrid_of_int q _ hq1 (by norm_num))
    (hh.trans (by norm_num))
  change val h = _ at vh
  refine ⟨N + 2 ^ 52, by rw [vh, vy, vs]; push_cast; ring, fh, by rw [vh]; exact hh, ?_, ?_⟩
  · rcases eq_or_ne q 0 with h0 | h0
    · left; rw [vh, hq, h0, Int.cast_zero, zero_mul]
    · right
      have : (1 : ℝ) ≤ |(q : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      rw [vh, hq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 45)]
      linarith only [this]
  · have hb : ((ExecFloat.Binary.toNatBits t % 2 : ℕ) : ℤ) = _ := low_bit ft (n := -N) (by rw [show val t = N from hN]; push_cast; ring) (by omega) (by omega)
    omega

/-- **From `-269` down.** -/
theorem far_spec {x : Binary64} (fx : Fin64 x) (h1 : val x ≤ -269) :
    ((∃ n : ℕ, val x = -(2 * (n + 1))) ∧ farF x = d64 0) ∨
      ((¬ ∃ n : ℕ, val x = -(2 * (n + 1))) ∧ farF x = infOf64 (zetaR (val x)) ∧ 2 ^ 1025 ≤ |zetaR (val x)|) := by
  have even_of : ∀ m : ℤ, val x = 2 * m → ∃ n : ℕ, val x = -(2 * (n + 1)) := by
    intro m hm
    have : m < 0 := by
      have : (m : ℝ) < 0 := by linarith only [hm, h1]
      exact_mod_cast this
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n + 1) := ⟨(-m - 1).toNat, by omega⟩
    exact ⟨n, by rw [hm]; push_cast; ring⟩
  have hc := word_cmp fx (c := 0x4340000000000000) (by norm_num)
  rw [show wordAbs 0x4340000000000000 = 2 ^ 53 by norm_num [wordAbs], abs_of_neg (by linarith only [h1])] at hc
  unfold farF
  have hi : (absW x).toNat < w53.toNat ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by
    rw [sp64_absW]; rfl
  by_cases hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000
  · rw [ite_eq_left (hi.2 hw)]
    have h2 := hc.1 hw
    obtain ⟨n, hx, fh, a1, a2, hb⟩ := far_steps fx h1 (by linarith only [h2])
    dsimp only at hx fh a1 a2 hb ⊢
    generalize x * d64 wH - d64 w52 = t at *
    generalize x * d64 wH - (t + d64 w52) = h at *
    have hz : absW h = 0#64 ↔ val h = 0 := by
      rw [← BitVec.toNat_inj, sp64_absW]
      obtain ⟨-, -, s3, s4⟩ := val_word_sign h fh
      exact ⟨s4, fun k => by_contra fun j => s3 j k⟩
    by_cases h0 : val h = 0
    · left
      rw [ite_eq_left (hz.2 h0)]
      exact ⟨even_of n (by rw [hx, h0]; ring), rfl⟩
    · right
      rw [ite_eq_right (fun k => h0 (hz.1 k)), inf_word, sp64_bits, sp64_bits]
      have a2 := a2.resolve_left h0
      obtain ⟨s1, s2, s3⟩ := sin_sign hx a2 a1
      have hs0 : val x < 0 := by linarith only [h1]
      have hsg : ExecFloat.Binary.toNatBits h < 2 ^ 63 ↔ 0 < val h := by
        obtain ⟨k1, k2, -, -⟩ := val_word_sign h fh
        exact ⟨fun k => lt_of_le_of_ne (k1 k) (Ne.symm h0), fun k => by
          by_contra j; exact absurd (k2 (not_lt.1 j)) (not_le.2 k)⟩
      have hpar : ExecFloat.Binary.toNatBits t % 2 = 0 ↔ n % 2 = 0 := by omega
      refine ⟨?_, ?_, zetaR_big64 h1 s1⟩
      · rintro ⟨m, hm⟩
        have e : ((n + m + 1 : ℤ) : ℝ) = -val h := by push_cast; linarith only [hx, hm]
        have : |((n + m + 1 : ℤ) : ℝ)| < 1 := by rw [e, abs_neg]; linarith only [a1]
        rw [← Int.cast_abs] at this
        have : |n + m + 1| < 1 := by exact_mod_cast this
        have : n + m + 1 = 0 := by rw [abs_lt] at this; omega
        rw [this, Int.cast_zero] at e
        exact h0 (by linarith only [e])
      · unfold infOf64
        by_cases hg : n % 2 = 0 ↔ 0 < val h
        · rw [ite_eq_left (by rw [hsg, hpar]; exact hg.symm), ite_eq_right (not_lt.2 (zetaR_sign_pos hs0 (s2 hg)).le)]
        · rw [ite_eq_right (by rw [hsg, hpar]; exact fun k => hg k.symm), ite_eq_left (zetaR_sign_neg hs0 (s3 hg))]
  · left
    rw [ite_eq_right (fun k => hw (hi.1 k))]
    have h2 : (2 : ℝ) ^ 53 ≤ -val x := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x4340000000000000 ∨
        0x4340000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63) with h | h
      · exact (hc.2.1 h).ge
      · exact (hc.2.2 h).le
    refine ⟨?_, rfl⟩
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fx) 53 (by
      rw [abs_of_neg (by linarith only [h1])]; exact_mod_cast h2)
    refine even_of k ?_
    rw [hk]; norm_num; ring

end Mathri.Special.RiemannZeta.F64
