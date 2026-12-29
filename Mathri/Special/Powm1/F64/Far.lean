/-
The binary64 `powm1` far from 0 (`far_spec`): `far` is within an ulp of `a^y + D`, `D = ±1`, for `|y| ≥ 2^64`,
and below it where `|th| ≥ 64`. Above `2^63` the core of `pow` is as close to `a^y + D` as to `a^y`, whose
logarithms differ by less than `2^-60` (`mag_add`); below `2^-63` the sum rounds faithfully.
-/
module

public import Mathri.Special.Powm1.F64.Fn
public import Mathri.Log2.F64.Kernel
public import Mathri.Exp2.F64.Kernel
import Mathri.Special.Powm1.F64.Arg
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.P0.Spec
import Mathri.Special.F64.UlpRel
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Exp2
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2100

variable {nf : Bool} {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {E : E64Words} {e1 e2 e3 e4 : ℚ}

/-- The logarithm of `2^X + D`. -/
private theorem log_shift {X D : ℝ} (hX : 63 ≤ X) (hD : |D| ≤ 1) :
    ∃ X' : ℝ, (2 : ℝ) ^ X' = 2 ^ X + D ∧ |X' - X| ≤ 1 / 2 ^ 60 := by
  have hP : (2 : ℝ) ^ 63 ≤ 2 ^ X := by
    have := zpow_two_rpow (k := 63) (by exact_mod_cast hX); exact_mod_cast this
  have P0 := Mathri.Real.two_rpow_pos X
  set P := (2 : ℝ) ^ X
  have hu : |D / P| ≤ 1 / 2 ^ 63 := by
    rw [abs_div, abs_of_pos P0]; exact div_le_div₀ (by norm_num) hD (by positivity) hP
  set u := D / P with hud
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have k : (1 : ℝ) / 2 ^ 63 ≤ 1 / 2 := by norm_num
  have h1 : 0 < 1 + u := by linarith only [u1, k]
  have l0 := Mathri.Real.log2_pos
  have l2 : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨X + Real.logb 2 (1 + u), ?_, ?_⟩
  · rw [Mathri.Real.two_rpow_add, Real.rpow_logb (by norm_num) (by norm_num) h1]
    show P * (1 + u) = P + D
    rw [hud]; field_simp
  · rw [add_sub_cancel_left, Real.logb, abs_div, abs_of_pos l0, div_le_iff₀ l0]
    have a1 := Real.log_le_sub_one_of_pos h1
    have a2 := Real.one_sub_inv_le_log_of_pos h1
    have a3 : -(2 * (1 / 2 ^ 63)) ≤ 1 - (1 + u)⁻¹ := by
      have : (1 + u)⁻¹ ≤ 1 + 2 * (1 / 2 ^ 63) := by
        rw [inv_le_comm₀ h1 (by positivity)]
        refine le_trans ?_ (by linarith only [u1] : 1 - 1 / 2 ^ 63 ≤ 1 + u)
        norm_num
      linarith only [this]
    have a4 : (4 : ℝ) / 2 ^ 63 ≤ 1 / 2 ^ 60 * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60); linarith only [this]
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, u2]

private theorem w1024p_spec' : Fin64 (d64 w1024p) ∧ val (d64 w1024p) = 1024 + 1 / 2 ^ 41 := by
  have := of_decodes (w := w1024p) (q := 1024 + 1 / 2 ^ 41) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; rfl)⟩

private theorem wM1075_spec' : Fin64 (d64 wM1075) ∧ val (d64 wM1075) = -1075 := by
  have := of_decodes (w := wM1075) (q := -1075) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by push_cast; rfl)⟩

/-- **The core of `pow` against `a^y + D`**, from `2^63` up, for `|y| ≤ 2^64`. -/
private theorem mag_add (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hy : |val y| ≤ 2 ^ 64) {D : ℝ} (hD : |D| ≤ 1) (hX : 63 ≤ val y * Real.logb 2 (val (ofW64 ax))) :
    Close64 (pdMag nf L E ax y) (val (ofW64 ax) ^ val y + D) 0 := by
  rw [pd_rpow hpos]
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy (nf := nf)
  set X := val y * Real.logb 2 (val (ofW64 ax)) with hXd
  obtain ⟨fc, vc⟩ := w1024p_spec'
  obtain ⟨fd, vd⟩ := wM1075_spec'
  have hth : 62 ≤ val (pdTh nf L ax y) := by
    by_contra h; push Not at h
    have := abs_le.1 hcr
    rcases le_total 0 (val (pdTh nf L ax y)) with h0 | h0
    · rw [abs_of_nonneg h0] at this; linarith only [this.2, h, hX]
    · rw [abs_of_nonpos h0] at this; linarith only [this.2, h0, hX]
  rw [abs_of_nonneg (show 0 ≤ val (pdTh nf L ax y) by linarith only [hth])] at hcr
  unfold pdMag
  by_cases c1 : val (pdTh nf L ax y) < 1024 + 1 / 2 ^ 41
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1)),
      ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; linarith only [hth]))]
    obtain ⟨-, ftl, htl, het⟩ := pd_t hL hx hpos fy hy (by rw [abs_le]; constructor <;> linarith only [c1, hth]) (nf := nf)
    have hXb : |X| ≤ 1025 := by
      rw [abs_of_nonneg (by linarith only [hX])]; linarith only [(abs_le.1 hcr).2, c1]
    obtain ⟨X', h1, h2⟩ := log_shift hX hD
    rw [← h1]
    refine pd_main hE fth ftl (by linarith only [hth]) (by linarith only [c1]) (htl.trans (by norm_num)) ?_
    have := abs_sub_le (val (pdTh nf L ax y) + val (pdTl nf L ax y)) X X'
    rw [abs_sub_comm X X'] at this
    linarith only [this, het, hXb, h2]
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    have hX4 : 1024 ≤ X := by
      by_cases c3 : 1025 ≤ val (pdTh nf L ax y)
      · linarith only [(abs_le.1 hcr).1, c3]
      · push Not at c3
        obtain ⟨-, -, htl, het⟩ := pd_t hL hx hpos fy hy (by rw [abs_le]; constructor <;> linarith only [c1, c3]) (nf := nf)
        have hXb : |X| ≤ 1026 := by
          rw [abs_of_nonneg (by linarith only [hX])]; linarith only [(abs_le.1 hcr).2, c3]
        linarith only [(abs_le.1 htl).1, (abs_le.1 het).2, c1, hXb]
    have hP := zpow_two_rpow (k := 1024) (by exact_mod_cast hX4)
    have h2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
    have h3 : (2 : ℝ) ≤ 2 ^ 971 := by
      have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show 1 ≤ 971 by norm_num); rwa [pow_one] at this
    have h4 : (2 : ℝ) ^ 971 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [h2] at hP
    have d := abs_le.1 hD
    have hr0 : 0 < (2 : ℝ) ^ X + D := by linarith only [hP, d.1, h3, h4]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]; rfl
    · rw [abs_of_pos hr0, zpow_zero, one_mul, max64_def]
      have hu : 0 ≤ ulp ((2 : ℝ) ^ X + D) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      linarith only [hP, hu, h3, d.1]

/-- A binary64 within an ulp of a value past `2^2048` is `+∞`. -/
private theorem huge_inf {m : Binary64} {P D : ℝ} (hP : (2 : ℝ) ^ 2048 ≤ P) (hD : |D| ≤ 1) (h : Close64 m P 0) :
    Close64 m (P + D) 0 := by
  have b1 : (2 : ℝ) ^ 1025 ≤ 2 ^ 2048 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b2 : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by rw [pow_succ]; ring
  have b3 : (4 : ℝ) ≤ 2 ^ 1024 := by
    have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show 2 ≤ 1024 by norm_num); norm_num at this ⊢
  have d := abs_le.1 hD
  rcases h with ⟨f, h⟩ | ⟨h, -⟩
  · exfalso
    have hm := abs_val_le_max f
    have hmx : (Model.posMaxFinite fmt).toReal ≤ 2 ^ 1024 := by
      rw [posMax_eq, show (2 : ℝ) ^ 1024 = 2 ^ 53 * 2 ^ (971 : ℤ) by
        rw [← zpow_natCast 2 53, ← zpow_add₀ (by norm_num), ← zpow_natCast]; norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
    have u := ulp_le_add P
    rw [abs_of_pos (by linarith only [hP, b1, b2, b3])] at u
    rw [zpow_zero, one_mul] at h
    have z : (1 : ℝ) / 2 ^ 500 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    generalize (1 : ℝ) / 2 ^ 500 = w at *
    generalize (2 : ℝ) ^ 1024 = B at *
    generalize (2 : ℝ) ^ 2048 = Q at *
    have := (abs_le.1 h).1
    linarith only [this, (abs_le.1 (hm.trans hmx)).2, u, hP, b1, b2, b3, z]
  · have p0 : ¬ P < 0 := not_lt.2 (by linarith only [hP, b1, b2, b3])
    rw [h, infOf64, ite_eq_right p0]
    refine close64_inf ?_
    rw [show (2 : ℝ) ^ (1024 : ℝ) = 2 ^ 1024 by norm_cast]
    linarith only [hP, b1, b2, b3, d.1]

/-- The word test of `far`. -/
private theorem y_word {y : Binary64} (fy : Fin64 y) :
    ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat → |val y| ≤ 2 ^ 64) ∧
      (¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat → 2 ^ 64 ≤ |val y|) := by
  have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
  rw [ax_toNatD]
  constructor
  · intro hs
    have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hs
    rw [h2] at h1; exact h1.le
  · intro hs
    have h1 := word_ge fy (c := 0x43f0000000000000) (by norm_num) hs
    rwa [h2] at h1

set_option maxRecDepth 100000 in
private theorem magWord_eq (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    ofW64 (pdMagWord nf L E ax y) = pdMag nf L E ax y := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pdMagWord pdMag pdScale pdW pdY pdFl pdTl pdTh pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]

/-- The magnitude and `D`: tiny, or large and close to the sum too. -/
private theorem mag_two (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hne : val (ofW64 ax) ≠ 1) {D : ℝ} (hD : |D| ≤ 1)
    (h : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat → 64 ≤ |val (pdTh nf L ax y)|) :
    val (ofW64 ax) ^ val y ≤ 1 / 2 ^ 63 ∨
      2 ^ 63 ≤ val (ofW64 ax) ^ val y ∧ Close64 (ofW64 (pdMagW nf L E ax y)) (val (ofW64 ax) ^ val y + D) 0 := by
  have hm := (pdMagW_p0 (nf := nf) hL hE hx hpos fy).2
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · have hy := (y_word fy).1 hs
    have hth := h hs
    obtain ⟨-, hcr⟩ := pd_crude hL hx hpos fy hy (nf := nf)
    have k := abs_le.1 hcr
    rcases le_total 0 (val (pdTh nf L ax y)) with h0 | h0
    · right
      rw [abs_of_nonneg h0] at k hth
      have hX : 63 ≤ val y * Real.logb 2 (val (ofW64 ax)) := by linarith only [k.1, hth]
      have hP : (2 : ℝ) ^ 63 ≤ val (ofW64 ax) ^ val y := by
        rw [pd_rpow hpos]
        have := zpow_two_rpow (k := 63) (by exact_mod_cast hX); exact_mod_cast this
      refine ⟨hP, ?_⟩
      have hc := close64_abs (by linarith only [hP, (abs_le.1 hD).1, show (2 : ℝ) ≤ 2 ^ 63 by norm_num])
        (mag_add (nf := nf) hL hE hx hpos fy hy hD hX)
      have e : ofW64 (pdMagWord nf L E ax y) = pdMag nf L E ax y := magWord_eq L E ax y
      rw [← e, word64_ofW64] at hc
      unfold pdMagW
      rw [ite_eq_left (decide_eq_true hs)]; exact hc
    · left
      rw [abs_of_nonpos h0] at k hth
      have hX : val y * Real.logb 2 (val (ofW64 ax)) ≤ -63 := by linarith only [k.2, hth]
      rw [pd_rpow hpos]
      have := two_rpow_zpow (k := -63) (by exact_mod_cast hX)
      exact this.trans (by norm_num)
  · have hy := (y_word fy).2 hs
    obtain ⟨b1, b2⟩ := pd_big (onGrid_val hx) hpos hne hy
    by_cases c : (val (ofW64 ax) < 1 ↔ val y < 0)
    · right
      have hP := b1 c
      rw [show (2 : ℝ) ^ (2048 : ℝ) = 2 ^ 2048 by norm_cast] at hP
      exact ⟨(pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hP, huge_inf hP hD hm⟩
    · left
      refine (b2 c).trans ?_
      have := two_rpow_zpow (X := -2048) (k := -63) (by norm_num)
      exact this.trans (by norm_num)

private theorem half_le {P D : ℝ} (h0 : 0 < P) (h1 : P ≤ 1 / 2 ^ 63) (hD : D = 1 ∨ D = -1) : 1 / 2 ≤ |P + D| := by
  have : (1 : ℝ) / 2 ^ 63 ≤ 1 / 2 := by norm_num
  rcases hD with rfl | rfl
  · exact le_trans (by linarith only [h0]) (le_abs_self _)
  · rw [abs_of_neg (by linarith only [h1, this])]; linarith only [h1, this]

set_option maxRecDepth 100000 in
/-- **Far from 0.** -/
theorem far_spec (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {ax : BitVec 64} {y D : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (fD : Fin64 D) (hD : val D = 1 ∨ val D = -1)
    (h : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat → 64 ≤ |val (pdTh nf L ax y)|) :
    Close64 (far nf L E ax y D) (val (ofW64 ax) ^ val y + val D) 0 := by
  have aD : |val D| ≤ 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
  have h1 : Fin64 (d64 wP1) ∧ val (d64 wP1) = 1 := wOne64_spec
  unfold far
  by_cases ha : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true ha)]
    have e : val (ofW64 ax) = 1 := by rw [ha]; exact h1.2
    have g : OnGrid (1 + val D) := by
      rcases hD with h | h <;> rw [h]
      · simpa using (by norm_num; exact_mod_cast onGrid_int 2 (by norm_num) : OnGrid (1 + 1))
      · simpa using onGrid_int 0 (by norm_num)
    have f : Fin64 (d64 wP1 + D) := add_fin h1.1 fD (le_2_1023 (by
      rw [h1.2]; rcases hD with h | h <;> rw [h] <;> norm_num))
    refine .inl ⟨f, ?_⟩
    rw [add_exact f (by rw [h1.2]; exact g), h1.2, e, Real.one_rpow, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (two_zpow_pos _).le (ulp64_ge_min _))
  rw [ite_eq_right (fun h => ha (of_decide_eq_true h))]
  dsimp only
  have hne : val (ofW64 ax) ≠ 1 := fun hv => ha (word_one hx hpos hv)
  obtain ⟨w63, hm⟩ := pdMagW_p0 (nf := nf) hL hE hx hpos fy
  have P0 : 0 < val (ofW64 ax) ^ val y := Real.rpow_pos_of_pos hpos _
  have k := mag_two (nf := nf) hL hE hx hpos fy hne aD h
  generalize val (ofW64 ax) ^ val y = P at *
  have u := ulp_le_add P
  have z : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 200 := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [abs_of_pos P0] at u
  rcases k with k | ⟨k, hc⟩
  · rcases hm with ⟨f, hm⟩ | ⟨-, hm⟩
    · rw [zpow_zero, one_mul] at hm
      have hm' := hm.trans u
      have q := abs_le.1 hm'
      have hlt : ofW64 (pdMagW nf L E ax y) < d64 wP1 := (lt_iff f h1.1).2 (by
        rw [h1.2]; linarith only [q.2, k, z, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 by norm_num])
      rw [ite_eq_left (decide_eq_true hlt)]
      set m := ofW64 (pdMagW nf L E ax y)
      have hl := half_le P0 k hD
      have fS : Fin64 (m + D) := add_fin f fD (le_2_1023 (by
        have := abs_add_le (val m - P + P) (val D)
        have t := abs_add_le (val m - P) P
        rw [abs_of_pos P0] at t
        rw [sub_add_cancel] at this t
        linarith only [this, t, hm', k, aD, z, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 by norm_num]))
      refine .inl ⟨fS, ?_⟩
      rw [zpow_zero, one_mul, add_val fS]
      refine faithful ?_
      rw [show val m + val D - (P + val D) = val m - P by ring]
      have g := ulp_ge (P + val D)
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g
      linarith only [g, hl, hm', k, z, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 by norm_num]
    · exfalso
      rw [zpow_zero, one_mul, max64_def, abs_of_pos P0] at hm
      have b3 : (2 : ℝ) ^ 971 * 4 ≤ 2 ^ 1024 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have b4 : (4 : ℝ) ≤ 2 ^ 971 := by
        have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show 2 ≤ 971 by norm_num); norm_num at this ⊢
      linarith only [hm, u, k, z, b3, b4, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 by norm_num]
  · have nlt : ¬ ofW64 (pdMagW nf L E ax y) < d64 wP1 := by
      rcases hm with ⟨f, hm⟩ | ⟨hi, -⟩
      · intro hl
        have := (lt_iff f h1.1).1 hl
        rw [h1.2] at this
        rw [zpow_zero, one_mul] at hm
        linarith only [this, (abs_le.1 (hm.trans u)).1, k, z, show (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 by norm_num,
          show (4 : ℝ) ≤ 2 ^ 63 by norm_num]
      · rw [hi, infOf64, ite_eq_right (not_lt.2 P0.le)]; decide +kernel
    rw [ite_eq_right (fun h => nlt (of_decide_eq_true h))]; exact hc

end Mathri.Special.Powm1.F64
