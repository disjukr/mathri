/-
**The binary64 `riemann_zeta` is within one ulp of `ζ(s)` at every input**, on a good
kernel of `exp`, with FMA and without (`fn_spec`).
-/
module

public import Mathri.Special.RiemannZeta.F64.Fn
public import Mathri.Special.RiemannZeta.F64.Data
public import Mathri.Special.RiemannZeta.Spec
import Mathri.Special.RiemannZeta.F64.Main
import Mathri.Special.RiemannZeta.F64.Far
import Mathri.Special.RiemannZeta.F64.Tiny
import Mathri.Special.RiemannZeta.Reflect
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem a_lo : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by norm_num [wordAbs]
private theorem a_top : wordAbs 0x404b800000000000 = 55 := by norm_num [wordAbs]
private theorem a_bot : wordAbs 0x4070d00000000000 = 269 := by norm_num [wordAbs]
private theorem a_one : wordAbs 0x3ff0000000000000 = 1 := by norm_num [wordAbs]

/-- The test of the main range, on the word `b` of `x`. -/
def inMain (b : ℕ) : Prop :=
  0x3c30000000000000 ≤ b % 2 ^ 63 ∧ b % 2 ^ 63 < if b < 2 ^ 63 then 0x404b800000000000 else 0x4070d00000000000

private theorem main_iff (x : Binary64) :
    (absW x - wLo).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wTop - wLo else wBot - wLo).toNat ↔
      inMain (ExecFloat.Binary.toNatBits x) := by
  have h := sp64_absW x
  unfold inMain
  rw [sp64_bits, BitVec.toNat_sub, h]
  generalize ExecFloat.Binary.toNatBits x = b
  change (2 ^ 64 - 0x3c30000000000000 + b % 2 ^ 63) % 2 ^ 64 < (if b < 2 ^ 63 then wTop - wLo else wBot - wLo).toNat ↔ _
  split_ifs
  · change _ < 0x404b800000000000 - 0x3c30000000000000 ↔ _
    omega
  · change _ < 0x4070d00000000000 - 0x3c30000000000000 ↔ _
    omega

/-- The words of a finite `x` and its value. -/
private theorem cases_word {x : Binary64} (hx : Fin64 x) :
    let b := ExecFloat.Binary.toNatBits x
    (inMain b ↔ 1 / 2 ^ 60 ≤ |val x| ∧ -269 < val x ∧ val x < 55) ∧
      (b = 0x3ff0000000000000 ↔ val x = 1) ∧
      (b % 2 ^ 63 < 0x3c30000000000000 ↔ |val x| < 1 / 2 ^ 60) ∧
      (b % 2 ^ 63 ≥ 0x3c30000000000000 → (b < 2 ^ 63 ↔ 0 < val x)) := by
  intro b
  have hb : b < 2 ^ 64 := toNatBits_lt64 x
  have hf : b % 2 ^ 63 < 0x7ff0000000000000 := word_fin hx
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  have c0 := word_cmp hx (c := 0x3c30000000000000) (by norm_num)
  have c1 := word_cmp hx (c := 0x404b800000000000) (by norm_num)
  have c2 := word_cmp hx (c := 0x4070d00000000000) (by norm_num)
  have c3 := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
  rw [a_lo] at c0
  rw [a_top] at c1
  rw [a_bot] at c2
  rw [a_one] at c3
  change (b % 2 ^ 63 < _ → _) ∧ (b % 2 ^ 63 = _ → _) ∧ (_ < b % 2 ^ 63 → _) at c0 c1 c2 c3
  change b < 2 ^ 63 → _ at s1
  change 2 ^ 63 ≤ b → _ at s2
  unfold inMain
  clear_value b
  generalize val x = X at *
  have iff_of : ∀ {c : ℕ} {r : ℝ}, (b % 2 ^ 63 < c → |X| < r) ∧ (b % 2 ^ 63 = c → |X| = r) ∧ (c < b % 2 ^ 63 → r < |X|) →
      (b % 2 ^ 63 < c ↔ |X| < r) ∧ (b % 2 ^ 63 = c ↔ |X| = r) := by
    intro c r ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun h => ?_⟩, ⟨h2, fun h => ?_⟩⟩
    · by_contra hc
      rcases (by omega : b % 2 ^ 63 = c ∨ c < b % 2 ^ 63) with k | k
      · exact absurd h (by rw [h2 k]; exact lt_irrefl _)
      · exact absurd h (h3 k).le.not_gt
    · rcases lt_trichotomy (b % 2 ^ 63) c with k | k | k
      · exact absurd h (h1 k).ne
      · exact k
      · exact absurd h (h3 k).ne'
  have i0 := (iff_of c0).1
  have i1 := (iff_of c1).1
  have i2 := (iff_of c2).1
  have i3 := (iff_of c3).2
  have p60 : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
  have pos_of : b % 2 ^ 63 ≥ 0x3c30000000000000 → (b < 2 ^ 63 ↔ 0 < X) := fun hm => by
    have hX : ¬ |X| < 1 / 2 ^ 60 := fun h => absurd (i0.2 h) (by omega)
    have hX0 : X ≠ 0 := fun h => hX (by rw [h, abs_zero]; exact p60)
    exact ⟨fun h => lt_of_le_of_ne (s1 h) (Ne.symm hX0), fun h => by
      by_contra k; exact absurd (s2 (not_lt.1 k)) (not_le.2 h)⟩
  have ge : 0x3c30000000000000 ≤ b % 2 ^ 63 ↔ 1 / 2 ^ 60 ≤ |X| := by rw [← not_lt, ← not_lt, i0]
  refine ⟨?_, ?_, i0, pos_of⟩
  · rw [ge]
    refine and_congr_right fun hm => ?_
    have hs := pos_of (ge.2 hm)
    split_ifs with h
    · have h0 := hs.1 h
      rw [i1, abs_of_pos h0]
      exact ⟨fun k => ⟨by linarith only [h0], k⟩, fun k => k.2⟩
    · have h0 : X ≤ 0 := s2 (not_lt.1 h)
      rw [i2, abs_of_nonpos h0]
      exact ⟨fun k => ⟨by linarith only [k], by linarith only [h0]⟩, fun k => by linarith only [k.1]⟩
  · constructor
    · intro h
      have k := i3.1 (by omega)
      rwa [abs_of_nonneg (s1 (by omega))] at k
    · intro h
      have k := i3.2 (by rw [h, abs_one])
      have := (pos_of (by omega)).2 (by rw [h]; exact one_pos)
      omega

private theorem nh_val : Fin64 (d64 wNH) ∧ val (d64 wNH) = -(1 / 2) := by
  have := of_decodes (w := wNH) (q := -(1 / 2)) (by decide +kernel)
  push_cast at this; exact this

private theorem zero_val : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at this; exact this

section
variable (b : Bool) {K : Ker64} (hK : ChKerGood K)

include hK in
/-- The main range. -/
private theorem main_spec {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|) (h1 : -269 < val x) (h2 : val x < 55)
    (h3 : val x ≠ 1) :
    Close64 (mainF b K tab x) (zetaR (val x)) 0 ∧
      ((∃ n : ℕ, val x = -(2 * (n + 1))) → Fin64 (mainF b K tab x) ∧ val (mainF b K tab x) = 0) := by
  obtain ⟨m, m1, m2, hk, hh, fh, vh, hh0⟩ := red fx h0 h1 h2
  have hh1 : |val (hF x)| ≤ 1 := by rw [vh]; exact hh
  have hX : 2 * (m : ℝ) + val (hF x) = val x := by rw [vh]; ring
  unfold mainF
  by_cases hm : 0 ≤ m
  · have hlt : (kF x).toNat < (0x80000000#32).toNat := by
      change _ < 2 ^ 31
      omega
    have hb : ¬ bits64 x = 0x3ff0000000000000#64 := fun h => h3 (((cases_word fx).2.1).1 (by
      rw [← sp64_bits, h]; rfl))
    rw [ite_eq_left hlt, ite_eq_right hb]
    obtain ⟨f, e⟩ := posF_spec b hm m2 hk fx h3 fh vh hh1 hh0
    refine ⟨.inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩, fun ⟨n, hn⟩ => ?_⟩
    exfalso
    have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := (abs_le.1 hh1).1
    linarith only [this, hX, hn, hmR, n0]
  · have hlt : ¬ (kF x).toNat < (0x80000000#32).toNat := by
      change ¬ _ < 2 ^ 31
      omega
    rw [ite_eq_right hlt]
    obtain ⟨c, z⟩ := negF_spec b hK m1 (not_le.1 hm) hk fh hh1 hh0
    rw [hX] at c
    refine ⟨c, fun ⟨n, hn⟩ => z ?_⟩
    have hq : ((m + n + 1 : ℤ) : ℝ) * 2 = -val (hF x) := by push_cast; linarith only [hX, hn]
    have ha : |((m + n + 1 : ℤ) : ℝ)| * 2 ≤ 1 := by
      have := hh1
      rwa [← abs_neg, ← hq, abs_mul, abs_two] at this
    rw [← Int.cast_abs] at ha
    have : |m + n + 1| * 2 ≤ 1 := by exact_mod_cast ha
    have : m + n + 1 = 0 := by
      have := abs_nonneg (m + n + 1)
      exact abs_eq_zero.1 (by omega)
    rw [this, Int.cast_zero, zero_mul] at hq
    linarith only [hq]

/-- A NaN's word. -/
private theorem nan_word {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra h
  rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 ∨
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000) with h | h
  · exact nan_not_fin hx (fin_of_magword h)
  · rw [(inf_of_magword h).2] at hx; exact absurd hx (by decide)

/-- The branches of `slowF`. -/
private theorem slow_cases (x : Binary64) :
    let w := ExecFloat.Binary.toNatBits x
    (w % 2 ^ 63 < 0x3c30000000000000 → slowF x = d64 wNH) ∧
      (0x3c30000000000000 ≤ w % 2 ^ 63 → w ≤ 0x7ff0000000000000 → slowF x = d64 w1) ∧
      (0x3c30000000000000 ≤ w % 2 ^ 63 → 2 ^ 63 ≤ w → w % 2 ^ 63 < 0x7ff0000000000000 → slowF x = farF x) ∧
      (0x7ff0000000000000 < w % 2 ^ 63 ∨ w = 0xfff0000000000000 → slowF x = d64 wNaN64) := by
  intro w
  have hw : w < 2 ^ 64 := toNatBits_lt64 x
  have k1 : (absW x).toNat < wLo.toNat ↔ w % 2 ^ 63 < 0x3c30000000000000 := by rw [sp64_absW]; rfl
  have k2 : (bits64 x).toNat < (0x7ff0000000000001#64).toNat ↔ w < 0x7ff0000000000001 := by rw [sp64_bits]; rfl
  have k3 : (bits64 x - 0x8000000000000000#64).toNat < wInf.toNat ↔ (w + 2 ^ 63) % 2 ^ 64 < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
      show 2 ^ 64 - 2 ^ 63 + ExecFloat.Binary.toNatBits x = w + 2 ^ 63 by omega]
    rfl
  unfold slowF
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' h'' => ?_, fun h => ?_⟩
  · rw [ite_eq_left (k1.2 h)]
  · rw [ite_eq_right (mt k1.1 (by omega)), ite_eq_left (k2.2 (by omega))]
  · rw [ite_eq_right (mt k1.1 (by omega)), ite_eq_right (mt k2.1 (by omega)), ite_eq_left (k3.2 (by omega))]
  · rw [ite_eq_right (mt k1.1 (by omega)), ite_eq_right (mt k2.1 (by omega)), ite_eq_right (mt k3.1 (by omega))]

include hK in
/-- **The model within one ulp.** -/
theorem zetaF_spec : RiemannZetaSpec64 (zetaF b K tab) 0 := by
  have pm : ∀ x, inMain (ExecFloat.Binary.toNatBits x) → zetaF b K tab x = mainF b K tab x := fun x h => by
    unfold zetaF; rw [ite_eq_left ((main_iff x).2 h)]
  have ps : ∀ x, ¬ inMain (ExecFloat.Binary.toNatBits x) → zetaF b K tab x = slowF x := fun x h => by
    unfold zetaF; rw [ite_eq_right (fun k => h ((main_iff x).1 k))]
  refine ⟨fun x hx h1 => ?_, fun x hx hn => ?_, fun x hx h1 => ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨k1, -, k3, k4⟩ := cases_word hx
    by_cases hm : inMain (ExecFloat.Binary.toNatBits x)
    · obtain ⟨a1, a2, a3⟩ := k1.1 hm
      rw [pm x hm]
      exact (main_spec b hK hx a1 a2 a3 h1).1
    rw [ps x hm]
    obtain ⟨s1, s2, s3, -⟩ := slow_cases x
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · left
      rw [s1 ht]
      refine ⟨nh_val.1, ?_⟩
      rw [nh_val.2, zpow_zero, one_mul]
      exact tiny_spec (k3.1 ht).le
    have h60 : 1 / 2 ^ 60 ≤ |val x| := not_lt.1 fun h => ht (k3.2 h)
    have k4 := k4 (not_lt.1 ht)
    have hf := word_fin hx
    by_cases hp : 0 < val x
    · left
      have hb := k4.2 hp
      have h55 : 55 ≤ val x := by
        by_contra h
        exact hm (k1.2 ⟨h60, by linarith only [hp], not_le.1 h⟩)
      rw [s2 (not_lt.1 ht) (by omega)]
      refine ⟨w1_val.1, ?_⟩
      have z1 := one_le_zetaR (s := val x) (by linarith only [h55])
      have z2 := zetaR_sub_one_le (s := val x) (by linarith only [h55])
      have z3 : (2 : ℝ) ^ (2 - val x) ≤ 2 ^ (-53 : ℤ) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [h55])
      have u0 := ulp_ge (zetaR (val x))
      rw [abs_of_pos (by linarith only [z1])] at u0
      rw [w1_val.2, zpow_zero, one_mul, abs_sub_comm, abs_of_nonneg (by linarith only [z1])]
      have k := mul_le_mul_of_nonneg_left z1 (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ))
      linarith only [z2, z3, u0, k]
    · have hb : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := not_lt.1 (mt k4.1 hp)
      have h269 : val x ≤ -269 := by
        by_contra h
        exact hm (k1.2 ⟨h60, not_le.1 h, by linarith only [not_lt.1 hp]⟩)
      rw [s3 (not_lt.1 ht) hb hf]
      rcases far_spec hx h269 with ⟨⟨n, hn⟩, h⟩ | ⟨-, h, hbig⟩
      · left
        rw [h, hn, zetaR_trivial, sub_zero, zero_val.2, abs_zero]
        have := ulp_ge 0
        rw [abs_zero, mul_zero] at this
        exact ⟨zero_val.1, by rw [zpow_zero, one_mul]; exact this⟩
      · right
        have u0 := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (zetaR (val x)))
        refine ⟨h, ?_⟩
        rw [max64_def, zpow_zero, one_mul]
        have h1 : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [← pow_succ']
        have h2 : (0 : ℝ) < 2 ^ 1024 := by positivity
        have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
        rw [h1] at hbig
        generalize (2 : ℝ) ^ 1024 = A at hbig h2 ⊢
        generalize (2 : ℝ) ^ 971 = B at h3 ⊢
        linarith only [hbig, u0, h2, h3]
  · obtain ⟨n, hn'⟩ := hn
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨k1, -, k3, k4⟩ := cases_word hx
    have h60 : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hn', abs_neg, abs_of_pos (by linarith only [n0])]
      refine le_trans (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1) (by linarith only [n0])
    have ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 := fun h => absurd (k3.1 h) (not_lt.2 h60)
    by_cases hm : inMain (ExecFloat.Binary.toNatBits x)
    · obtain ⟨a1, a2, a3⟩ := k1.1 hm
      rw [pm x hm]
      exact (main_spec b hK hx a1 a2 a3 (by rw [hn']; intro h; linarith only [n0, h])).2 ⟨n, hn'⟩
    have hp : ¬ 0 < val x := by rw [hn']; intro h; linarith only [h, n0]
    have hb : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := not_lt.1 (mt (k4 (not_lt.1 ht)).1 hp)
    have h269 : val x ≤ -269 := by
      by_contra h
      exact hm (k1.2 ⟨h60, not_le.1 h, by linarith only [not_lt.1 hp]⟩)
    rw [ps x hm, (slow_cases x).2.2.1 (not_lt.1 ht) hb (word_fin hx)]
    rcases far_spec hx h269 with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]; exact zero_val
    · exact absurd ⟨n, hn'⟩ h
  · have hb := ((cases_word hx).2.1).2 h1
    have hm : inMain (ExecFloat.Binary.toNatBits x) := by
      rw [hb]; unfold inMain; decide +kernel
    have hk : (kF x).toNat < (0x80000000#32).toNat := by
      obtain ⟨m, m1, m2, hk, hh, -⟩ := red hx (by rw [h1]; norm_num) (by rw [h1]; norm_num) (by rw [h1]; norm_num)
      have : (0 : ℤ) ≤ m := by
        have := (abs_le.1 hh).2
        rw [h1] at this
        have : (0 : ℝ) ≤ m := by linarith only [this]
        exact_mod_cast this
      change _ < 2 ^ 31
      omega
    rw [pm x hm]
    unfold mainF
    rw [ite_eq_left hk, ite_eq_left (by
      apply BitVec.eq_of_toNat_eq; rw [sp64_bits, hb]; rfl)]
    rfl
  all_goals
    have hi : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    have hj : ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
  · rw [ps _ (by rw [hi]; unfold inMain; decide +kernel), (slow_cases _).2.1 (by rw [hi]; norm_num) (by rw [hi])]
    exact w1_val.1
  · rw [ps _ (by rw [hi]; unfold inMain; decide +kernel), (slow_cases _).2.1 (by rw [hi]; norm_num) (by rw [hi])]
    exact w1_val.2
  · rw [ps _ (by rw [hj]; unfold inMain; decide +kernel), (slow_cases _).2.2.2 (.inr hj)]
    decide +kernel
  · have hn := nan_word hx
    rw [ps x (by unfold inMain; split_ifs <;> omega), (slow_cases x).2.2.2 (.inl hn)]
    decide +kernel

/-- The program with its table. -/
abbrev prog (b : Bool) (KI : Ker64IR) (name : String) : IR.Fn1D := zetaFn b KI tab name

/-- **`riemann_zeta` within one ulp.** -/
theorem fn_spec (b : Bool) {KI : Ker64IR} {K : Ker64} (hE : KI.Eval K) (hK : ChKerGood K) (name : String) :
    RiemannZetaSpec64 (prog b KI name).run 0 := by
  rw [show (prog b KI name).run = zetaF b K tab from funext (zetaFn_run hE b tab name)]
  exact zetaF_spec b hK

end

end Mathri.Special.RiemannZeta.F64
