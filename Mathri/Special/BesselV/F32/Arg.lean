/-
The arguments of `ivF` and `kvF` (`ar_of`, `gr_of`), the integers among the orders (`int_ok`, `flF` of the parity) and the sign of `Γ(v + 1)`
for `v < 0` (`gam_ok`).
-/
module

public import Mathri.Special.BesselV.F32.Prog
public import Mathri.Special.BesselV.F32.SmallArg
public import Mathri.Special.BesselV.Spec
import Mathri.Special.BesselV.F32.Sn
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.Special.BesselN.F32.TrnEval
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F32.Special
import Mathri.F64.Exact
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselN.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The binary64 of `|v|`. -/
noncomputable def aX (v : Binary32) : Binary64 := extF (ExecFloat.Binary.abs v)

variable {v x : Binary32}

theorem aX_ok (hv : F32.Fin32 v) : Fin64 (aX v) ∧ val (aX v) = |F32.val v| := by
  obtain ⟨f, e⟩ := ext_spec (F32.abs_fin hv)
  exact ⟨f, by rw [aX, e, F32.val_abs hv]⟩

private theorem grid (hv : F32.Fin32 v) : F32.OnGrid |F32.val v| := by
  rcases abs_choice (F32.val v) with c | c <;> rw [c]
  · exact F32.onGrid_val hv
  · rw [← F32.val_neg hv]; exact F32.onGrid_val (F32.neg_fin hv)

private theorem min_le (hv : F32.Fin32 v) (h0 : F32.val v ≠ 0) : 1 / 2 ^ 149 ≤ |F32.val v| := by
  obtain ⟨m, e, h, -, he⟩ := F32.onGrid_val hv
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : m ≠ 0 := fun c => h0 (by rw [h, c]; simp)
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
  rw [h, abs_mul, abs_of_pos e0]
  have h2 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [h2]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left e0.le m1)

theorem ar_of (hv : F32.Fin32 v) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : Ar (aX v) (aX x) := by
  obtain ⟨fv, ev⟩ := aX_ok hv
  obtain ⟨fx, ex⟩ := aX_ok hx
  have b : ∀ {w : Binary32}, F32.Fin32 w → |F32.val w| ≤ 2 ^ 128 := fun {w} hw => by
    have := (F32.abs_val_lt w hw).le
    rwa [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_cast] at this
  exact ⟨fv, fx, by rw [ev]; exact abs_nonneg _, by rw [ev]; exact b hv, by rw [ex]; exact min_le hx h0, by rw [ex]; exact b hx⟩

theorem gr_of (hv : F32.Fin32 v) : Gr (val (aX v)) := by
  rw [(aX_ok hv).2]
  rcases lt_or_ge |F32.val v| (1 / 2 ^ 20) with h | h
  · left
    rcases eq_or_ne (F32.val v) 0 with h0 | h0
    · left; rw [h0, abs_zero]
    · exact .inr ⟨min_le hv h0, h⟩
  · right
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (grid hv) (-20) (by rw [abs_abs]; exact le_trans (by norm_num) h)
    exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- Beyond `2^23` and `2^24`. -/
theorem int_big (hv : F32.Fin32 v) (h : 2 ^ 23 ≤ |F32.val v|) : ∃ n : ℕ, |F32.val v| = n := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (grid hv) 23 (by rw [abs_abs]; exact le_trans (by norm_num) h)
  rw [sub_self, zpow_zero, mul_one] at hn
  have : 0 ≤ n := by exact_mod_cast hn ▸ abs_nonneg (F32.val v)
  exact ⟨n.toNat, by rw [hn]; exact_mod_cast (Int.toNat_of_nonneg this).symm⟩

theorem even_big (hv : F32.Fin32 v) (h : 2 ^ 24 ≤ |F32.val v|) : ∃ n : ℤ, |F32.val v| = (2 * n : ℤ) := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (grid hv) 24 (by rw [abs_abs]; exact le_trans (by norm_num) h)
  exact ⟨n, by rw [hn]; push_cast; norm_num; ring⟩

/-! ## The words -/

/-- The word of a binary32. -/
def wd (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

theorem wd_nat (x : Binary32) : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
  have := F32.bits32_lt x
  rw [wd, BitVec.toNat_ofNat]; omega

theorem wa_nat (x : Binary32) : (wd x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem pow_word (hv : F32.Fin32 v) {c : ℕ} (hc : 2 ^ 23 < c) {q : ℝ} (e : F32.wordAbs32 c = q) :
    ExecFloat.Binary.toNatBits v % 2 ^ 31 < c ↔ |F32.val v| < q := by
  constructor
  · intro h
    by_cases h0 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits v % 2 ^ 31
    · rw [F32.abs_val_word hv h0, ← e]; exact F32.wordAbs32_lt h
    · rw [← e]
      refine (F32.abs_val_lt_of_word32 (not_le.1 h0)).trans_le ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (F32.wordAbs32_bounds c).1)
  · intro h
    by_contra hc'
    rw [not_lt] at hc'
    rw [F32.abs_val_word hv (by omega), ← e] at h
    rcases hc'.eq_or_lt with h1 | h1
    · rw [h1] at h; exact lt_irrefl _ h
    · exact absurd (F32.wordAbs32_lt h1) (not_lt.2 h.le)

theorem lt23 (hv : F32.Fin32 v) : ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x4b000000 ↔ |F32.val v| < 2 ^ 23 :=
  pow_word hv (by norm_num) (by unfold F32.wordAbs32; norm_num)
theorem lt24 (hv : F32.Fin32 v) : ExecFloat.Binary.toNatBits v % 2 ^ 31 < 0x4b800000 ↔ |F32.val v| < 2 ^ 24 :=
  pow_word hv (by norm_num) (by unfold F32.wordAbs32; norm_num)

private theorem zz : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

theorem near0 : bt (frF (f64w 0)) <<< 1 = 0#64 := by
  obtain ⟨k, k1, -, -, -, h⟩ := near_ok zz.1 (by rw [zz.2, abs_zero]; positivity)
  refine h.2 ?_
  rw [zz.2, zero_sub, abs_neg] at *
  have : k = 0 := by
    by_contra hc
    have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
    linarith only [this, k1]
  rw [this, Int.cast_zero]

/-- **The integers** and their parity. -/
theorem int_ok (hv : F32.Fin32 v) :
    (InF (wd v &&& 0x7fffffff#32) (aX v) ↔ IsInt (F32.val v)) ∧
      ∀ n : ℤ, |F32.val v| = n → ExecFloat.Binary.toNatBits (mgF (acF (wd v &&& 0x7fffffff#32) (aX v))) % 2 = (n % 2).toNat := by
  obtain ⟨fa, ea⟩ := aX_ok hv
  have iff_abs : IsInt (F32.val v) ↔ ∃ k : ℤ, |F32.val v| = k := by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨|n|, by rw [hn, Int.cast_abs]⟩
    · rintro ⟨n, hn⟩
      rcases abs_choice (F32.val v) with c | c
      · exact ⟨n, by rw [← hn, c]⟩
      · exact ⟨-n, by rw [Int.cast_neg, ← hn, c, neg_neg]⟩
  have c24 : (0x4b800000#32).toNat = 0x4b800000 := rfl
  unfold InF acF
  rw [wa_nat, c24, iff_abs]
  by_cases h : |F32.val v| < 2 ^ 24
  · rw [ite_eq_left ((lt24 hv).2 h)]
    obtain ⟨k, k1, -, -, p, z⟩ := near_ok fa (by rw [ea, abs_abs]; exact h.le.trans (by norm_num))
    rw [ea] at k1 z
    have eq : ∀ n : ℤ, |F32.val v| = n → n = k := fun n hn => by
      rw [hn] at k1
      by_contra hc
      have : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hc)
      rw [Int.cast_sub] at this; linarith only [this, k1]
    exact ⟨z.trans ⟨fun h => ⟨k, h⟩, fun ⟨n, hn⟩ => by rw [hn, eq n hn]⟩, fun n hn => by rw [p, eq n hn]⟩
  · rw [ite_eq_right (fun c => h ((lt24 hv).1 c))]
    obtain ⟨n, hn⟩ := even_big hv (not_lt.1 h)
    refine ⟨⟨fun _ => ⟨_, hn⟩, fun _ => near0⟩, fun k hk => ?_⟩
    have : k = 2 * n := by exact_mod_cast hk.symm.trans hn
    rw [show ExecFloat.Binary.toNatBits (mgF (f64w 0)) % 2 = 0 by decide +kernel, this]; omega

/-- `odF`. -/
theorem od_ok (y : Binary64) : odF y = if ExecFloat.Binary.toNatBits (mgF y) % 2 = 0 then 0#32 else 0x80000000#32 := by
  have h := toNatBits_lt64 (mgF y)
  apply BitVec.eq_of_toNat_eq
  rw [odF, ixW, bt, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  split_ifs <;> simp <;> omega

private theorem hh : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- The integer below `|v|`, `v` not one itself. -/
private theorem below (hv : F32.Fin32 v) (hn : ∀ k : ℤ, |F32.val v| ≠ k) :
    ∃ k : ℤ, k < |F32.val v| ∧ |F32.val v| < k + 1 ∧ ExecFloat.Binary.toNatBits (mgF (aX v - f64w 0x3fe0000000000000)) % 2 = (k % 2).toNat := by
  obtain ⟨fa, ea⟩ := aX_ok hv
  have a0 := abs_nonneg (F32.val v)
  have h23 : |F32.val v| < 2 ^ 23 := by
    by_contra h
    obtain ⟨n, h⟩ := int_big hv (not_lt.1 h)
    exact hn n (by exact_mod_cast h)
  have g := grid hv
  set A := |F32.val v|
  obtain ⟨fy, vy⟩ := sub_ok fa hh.1 (by rw [ea, hh.2]; exact abs_le.2 ⟨by linarith only [a0], by norm_num at h23 ⊢; linarith only [h23]⟩)
  rw [ea, hh.2] at vy
  rcases lt_or_ge A 1 with h1 | h1
  · have e := rn_err (A - 1 / 2)
    rw [← vy] at e
    have b : |A - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [a0], by linarith only [h1]⟩
    have A1 : A ≤ 1 - 1 / 2 ^ 24 := by
      rcases lt_or_ge A (1 / 2) with h2 | h2
      · linarith only [h2]
      · obtain ⟨n, hn⟩ := F32.exists_int_of_le g (-1) (by rw [abs_of_nonneg a0]; exact le_trans (by norm_num) h2)
        have e1 : A = n / 2 ^ 24 := by rw [hn]; norm_num; ring
        rw [e1, div_lt_one (by positivity)] at h1
        have : n ≤ 2 ^ 24 - 1 := by have : n < 2 ^ 24 := by exact_mod_cast h1
                                    omega
        have : (n : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast this
        rw [e1, div_le_iff₀ (by positivity)]; linarith only [this]
    have y0 : -1 / 2 ≤ val (aX v - f64w 0x3fe0000000000000) := by
      rw [vy]; exact rn_ge ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩ (by linarith only [a0])
    obtain ⟨i, hi, -, w, -⟩ := rintK (K := 1) (by norm_num) fy y0 (by
      have := (abs_le.1 e).2
      norm_num at this b A1 ⊢; linarith only [this, b, A1])
    refine ⟨0, by rw [Int.cast_zero]; exact lt_of_le_of_ne a0 (fun h => hn 0 (by rw [Int.cast_zero]; exact h.symm)), by simpa using h1, ?_⟩
    have := congrArg BitVec.toNat w
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show i = 0 by omega] at this
    have hl := toNatBits_lt64 (mgF (aX v - f64w 0x3fe0000000000000))
    simp at this ⊢; omega
  · obtain ⟨n, hm⟩ := F32.exists_int_of_le g 0 (by rw [abs_of_nonneg a0]; simpa using h1)
    have e1 : A = n / 2 ^ 23 := by rw [hm]; norm_num; ring
    have ge : OnGrid (A - 1 / 2) := by
      have n1 : n < 2 ^ 46 := by
        rw [e1, div_lt_iff₀ (by positivity)] at h23
        have : (n : ℝ) < 2 ^ 46 := by norm_num at h23 ⊢; exact h23
        exact_mod_cast this
      have n0 : 2 ^ 23 ≤ n := by
        rw [e1, le_div_iff₀ (by positivity), one_mul] at h1; exact_mod_cast h1
      exact ⟨n - 2 ^ 22, -23, by rw [e1]; push_cast; norm_num; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
    rw [roundAt_of_onGrid ge] at vy
    obtain ⟨k, k1, -, -, p, -⟩ := near_ok fy (by rw [vy]; exact abs_le.2 ⟨by linarith only [a0], by norm_num at h23 ⊢; linarith only [h23]⟩)
    rw [vy] at k1
    obtain ⟨k2, k3⟩ := abs_le.1 k1
    refine ⟨k, lt_of_le_of_ne (by linarith only [k2]) (hn k).symm, lt_of_le_of_ne (by linarith only [k3]) fun h => hn (k + 1) (by push_cast; exact h), p⟩

/-- The sign of `Γ(v + 1)`, `v < 0` not an integer. -/
theorem gam_ok (hv : F32.Fin32 v) (h0 : F32.val v < 0) (hn : ¬ IsInt (F32.val v)) :
    (ExecFloat.Binary.toNatBits (mgF (aX v - f64w 0x3fe0000000000000)) % 2 = 0 ↔ 0 < Real.Gamma (F32.val v + 1)) := by
  have ea := abs_of_neg h0
  obtain ⟨k, k1, k2, p⟩ := below hv fun k h => hn ⟨-k, by rw [Int.cast_neg, ← h, ea, neg_neg]⟩
  have a0 : 0 < |F32.val v| := abs_pos.2 h0.ne
  rw [p, show F32.val v + 1 = 1 - |F32.val v| by rw [ea]; ring]
  set A := |F32.val v|
  have r := Real.Gamma_mul_Gamma_one_sub A
  have g := Real.Gamma_pos_of_pos a0
  have s0 : 0 < Real.sin (Real.pi * (A - k)) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.2 k1))
    (mul_lt_of_lt_one_right Real.pi_pos (by linarith only [k2]))
  rw [sin_half A k] at r
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, one_mul] at r
    exact ⟨fun _ => pos_of_mul_pos_right (r ▸ div_pos Real.pi_pos s0) g.le, fun _ => by rw [h]; rfl⟩
  · rw [ite_eq_right h, neg_one_mul, div_neg] at r
    refine ⟨fun c => by omega, fun c => ?_⟩
    have := mul_pos g c
    rw [r] at this
    linarith only [this, div_pos Real.pi_pos s0]

end Mathri.Special.BesselV.F32
