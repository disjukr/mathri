/-
The tiny arm of the `sinpi` and `tanpi` of every rounding mode: the word of `RZ(πx)`
(`Mathri.Pi.tinyWordZ`, computed on integers, the same in every mode) is within an ulp of `sin(πx)`
and of `tan(πx)` below `2^-60` (`anTinyZ_sin`, `anTinyZ_tan`), with no axiom: `pix_far` takes the
place of `Mathri.TMD.pix_in_tmd` in `Mathri.Pi.tinyZ_trunc`, whose proof is repeated here.
-/
module

public import Mathri.Pi.F64.AnyMode.Far
public import Mathri.Pi.F64.IN.Tiny
public import Mathri.Pi.F64.IN.LinTiny
public import Mathri.IR.LinMode
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem piC_lo' : 2 ^ 127 ≤ piC := by unfold piC; norm_num

private theorem tinyZ_nat {X : ℕ} (hE : tE X ≤ 962) (hm : tM X ≠ 0) :
    tR X / 2 ^ (tK X + 1) < 2 ^ 53 ∧ tEE X - 1 + tK X + 2 < 2047 ∧
      (tEE X - 1 + tK X = 0 ∨ 2 ^ 52 ≤ tR X / 2 ^ (tK X + 1)) ∧
      1 ≤ (tEE X - 1 + tK X) * 2 ^ 52 + tR X / 2 ^ (tK X + 1) ∧
      tR X / 2 ^ (tK X + 1) * 2 ^ (127 + tK X) ≤ 2 * (tM X * piC) + 1 ∧
      2 * (tM X * piC) + 1 < (tR X / 2 ^ (tK X + 1) + 1) * 2 ^ (127 + tK X) := by
  obtain ⟨hm53, hn, hz, -⟩ := tM_facts X
  have hC1 := piC_lo'
  have hC2 := piC_hi
  have hEE1 : 1 ≤ tEE X := by unfold tEE; split_ifs <;> omega
  have hEE2 : tEE X ≤ 962 := by unfold tEE; split_ifs <;> omega
  have hm1 : 1 ≤ tM X := Nat.one_le_iff_ne_zero.2 hm
  set m := tM X
  set P := m * piC with hP
  have hP1 : P < 2 ^ 181 := by
    have : m * piC < 2 ^ 53 * 2 ^ 128 := Nat.mul_lt_mul'' hm53 hC2
    rw [hP]; simpa using this
  have hP0 : 2 ^ 127 ≤ P := by
    have : 1 * 2 ^ 127 ≤ m * piC := Nat.mul_le_mul hm1 hC1
    rw [hP]; simpa using this
  have hR : tR X = P / 2 ^ 125 := rfl
  have hK : tK X = (if 2 ^ 54 ≤ P / 2 ^ 125 then 1 else 0) +
      (if 2 ^ 55 ≤ P / 2 ^ 125 then 1 else 0) := by
    unfold tK; rw [hR]
  rw [hR, hK]
  clear_value P
  rcases (by omega : P < 2 ^ 179 ∨ (2 ^ 179 ≤ P ∧ P < 2 ^ 180) ∨ 2 ^ 180 ≤ P) with h | ⟨h1, h2⟩ | h
  · have hE0 : tE X = 0 := by
      by_contra h0
      have := hn h0
      have : 2 ^ 52 * 2 ^ 127 ≤ m * piC := Nat.mul_le_mul this hC1
      rw [← pow_add] at this
      omega
    have hE1 := (hz hE0).2
    rw [hE1, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    norm_num
    omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    norm_num
    omega
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    norm_num
    omega

private theorem adj_bounds {E Q : ℕ} (hE : E + 2 < 2047) (hQ : Q < 2 ^ 53) :
    E * 2 ^ 52 + Q < 2 ^ 63 ∧ E * 2 ^ 52 + Q + 1 < 0x7ff0000000000000 := by
  omega

set_option maxHeartbeats 1000000 in
/-- `Mathri.Pi.tinyZ_trunc`, from `pix_far` in place of the axiom. -/
private theorem anTinyZ_trunc {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60)
    (h0 : val x ≠ 0) {F : ℝ → ℝ} (hodd : ∀ y, F (-y) = -F y)
    (hF : ∀ y : ℝ, 0 < y → y < Real.pi / 2 ^ 60 → |F y - y| ≤ y / 2 ^ 118) :
    TruncOK (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64)
      (F (Real.pi * val x)) := by
  have hd := val_tM hx
  set X := ExecFloat.Binary.toNatBits x
  have hw : X < 2 ^ 64 := toNatBits_lt64 x
  have hE : tE X ≤ 962 := by unfold tE; omega
  have hm0 : tM X ≠ 0 := by
    intro h; apply h0; rw [hd, h]; simp
  obtain ⟨hQ, hE2, hEQ, h1, hlo, hhi⟩ := tinyZ_nat hE hm0
  have hEE1 : 1 ≤ tEE X := by unfold tEE; split_ifs <;> omega
  set k := tK X
  set Q := tR X / 2 ^ (k + 1)
  set E := tEE X - 1 + k with hEd
  have hk2 : k ≤ 2 := by
    show tK X ≤ 2
    unfold tK; split_ifs <;> omega
  -- `|x| = a`
  set a : ℝ := (tM X : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1075) with ha
  have hapos : 0 < a := by
    have : (0 : ℝ) < tM X := by exact_mod_cast Nat.pos_of_ne_zero hm0
    positivity
  set sg : ℝ := if X / 2 ^ 63 = 1 then -1 else 1 with hsg
  have hxa : val x = sg * a := by rw [hd, ha]; ring
  have hsg1 : |sg| = 1 := by rw [hsg]; split_ifs <;> simp
  have hal : a < 1 / 2 ^ 60 := by
    have : |val x| = a := by rw [hxa, abs_mul, hsg1, one_mul, abs_of_pos hapos]
    rw [← this]; exact hs
  obtain ⟨y, hy, hya⟩ : ∃ y : Binary64, Fin64 y ∧ val y = a := by
    by_cases h : X / 2 ^ 63 = 1
    · refine ⟨-x, neg_fin hx, ?_⟩
      rw [val_neg hx, hxa, hsg, ite_eq_left_of_eq_true _ _ (eq_true h)]; ring
    · refine ⟨x, hx, ?_⟩
      rw [hxa, hsg, ite_eq_right_of_eq_false _ _ (eq_false h)]; ring
  have hfar := pix_far y hy (by rw [hya]; exact hapos) (by rw [hya]; exact hal)
  rw [hya] at hfar
  have hn := (tiny_near X).resolve_right hm0
  rw [← ha] at hn
  set A := Real.pi * a with hA
  have hA0 : 0 < A := mul_pos Real.pi_pos hapos
  -- the two binary64 numbers around `v`
  obtain ⟨fc, vc⟩ := val_ofNatBits_grid false E Q hQ.le hE2 hEQ
  obtain ⟨fc1, vc1⟩ := val_ofNatBits_grid false E (Q + 1) (by omega) hE2 (hEQ.imp_right (by omega))
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul] at fc vc fc1 vc1
  set g : ℝ := (2 : ℝ) ^ ((E : ℤ) - 1074) with hg
  have hg0 : 0 < g := by positivity
  set v : ℝ := ((2 * (tM X * piC) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) with hv
  have hge : g = (2 : ℝ) ^ ((tEE X : ℤ) - 1202) * ((2 ^ (127 + k) : ℕ) : ℝ) := by
    rw [hg, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; rw [hEd]; push_cast [hEE1]; ring
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((tEE X : ℤ) - 1202) := by positivity
  have hvlo : (Q : ℝ) * g ≤ v := by
    have h : ((Q * 2 ^ (127 + k) : ℕ) : ℝ) ≤ ((2 * (tM X * piC) + 1 : ℕ) : ℝ) :=
      by exact_mod_cast hlo
    rw [hge, hv, show (Q : ℝ) * ((2 : ℝ) ^ ((tEE X : ℤ) - 1202) * ((2 ^ (127 + k) : ℕ) : ℝ)) =
      ((Q * 2 ^ (127 + k) : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right h hp.le
  have hvhi : v < ((Q + 1 : ℕ) : ℝ) * g := by
    have h : ((2 * (tM X * piC) + 1 : ℕ) : ℝ) < (((Q + 1) * 2 ^ (127 + k) : ℕ) : ℝ) :=
      by exact_mod_cast hhi
    rw [hge, hv, show
      ((Q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ ((tEE X : ℤ) - 1202) * ((2 ^ (127 + k) : ℕ) : ℝ)) =
      (((Q + 1) * 2 ^ (127 + k) : ℕ) : ℝ) * (2 : ℝ) ^ ((tEE X : ℤ) - 1202) by push_cast; ring]
    exact mul_lt_mul_of_pos_right h hp
  have hc := hfar _ fc
  have hc1 := hfar _ fc1
  rw [vc] at hc
  rw [vc1] at hc1
  have hB : A / 2 ^ 126 ≤ A / 2 ^ 118 :=
    div_le_div_of_nonneg_left hA0.le (by positivity) (by norm_num)
  -- `Q·g < A < (Q + 1)·g`, each farther than `2^-118·A`
  have hlt : (Q : ℝ) * g < A - A / 2 ^ 118 := by
    rcases le_or_gt A ((Q : ℝ) * g) with h | h
    · exfalso
      have : |(Q : ℝ) * g - A| ≤ A / 2 ^ 118 := by
        rw [abs_of_nonneg (by linarith)]
        have := (abs_le.1 hn).2
        linarith
      linarith
    · rw [abs_of_neg (by linarith)] at hc; linarith
  have hgt : A + A / 2 ^ 118 < ((Q + 1 : ℕ) : ℝ) * g := by
    rcases le_or_gt (((Q + 1 : ℕ) : ℝ) * g) A with h | h
    · exfalso
      have : |((Q + 1 : ℕ) : ℝ) * g - A| ≤ A / 2 ^ 118 := by
        rw [abs_of_nonpos (by linarith)]
        have := (abs_le.1 hn).1
        linarith
      linarith
    · rw [abs_of_pos (by linarith)] at hc1; linarith
  have hFA := hF A hA0 (by
    rw [hA, div_eq_mul_one_div Real.pi (2 ^ 60)]; exact mul_lt_mul_of_pos_left hal Real.pi_pos)
  have hF1 : (Q : ℝ) * g < F A := by linarith [(abs_le.1 hFA).1]
  have hF2 : F A < ((Q + 1 : ℕ) : ℝ) * g := by linarith [(abs_le.1 hFA).2]
  obtain ⟨a1, a2⟩ := adj_bounds hE2 hQ
  have hadj : adjW (E * 2 ^ 52 + Q) (E * 2 ^ 52 + Q + 1) = true := by
    unfold adjW
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact Or.inl ⟨⟨⟨a1, h1⟩, trivial⟩, a2⟩
  have htr := truncOK_of_adjW hadj (v := F A) (by rw [vc]; exact hF1)
    (by rw [show E * 2 ^ 52 + Q + 1 = E * 2 ^ 52 + (Q + 1) by ring, vc1]; exact hF2)
  have hz : zW (E * 2 ^ 52 + Q) (E * 2 ^ 52 + Q + 1) = E * 2 ^ 52 + Q := by
    unfold zW; rw [ite_eq_left_of_eq_true _ _ (eq_true a1)]
  rw [hz] at htr
  have hX2 : X / 2 ^ 63 < 2 := by omega
  by_cases hsx : X / 2 ^ 63 = 1
  · -- negative: the negation
    have hxv : val x = -a := by rw [hxa, hsg, ite_eq_left_of_eq_true _ _ (eq_true hsx)]; ring
    have hw' : tinyWordZ X = 2 ^ 63 + E * 2 ^ 52 + Q := by
      unfold tinyWordZ; rw [hsx]; ring
    obtain ⟨fn', vn'⟩ := val_ofNatBits_grid true E Q hQ.le hE2 hEQ
    simp only [↓reduceIte] at fn' vn'
    rw [hw']
    have hneg := truncOK_neg htr
    rw [hxv, mul_neg, hodd]
    refine truncOK_congr hneg fn' ?_
    rw [vn', val_neg fc, vc]
    simp [hg]
  · have hs0 : X / 2 ^ 63 = 0 := by omega
    have hxv : val x = a := by rw [hxa, hsg, ite_eq_right_of_eq_false _ _ (eq_false hsx)]; ring
    have hw' : tinyWordZ X = E * 2 ^ 52 + Q := by
      unfold tinyWordZ; rw [hs0]; ring
    rw [hw', hxv]
    exact htr

/-- A strict truncation is within an ulp. -/
private theorem an_truncOK_ulp {c : Binary64} {v : ℝ} (h : TruncOK c v) (hv1 : |v| < 1) :
    |val c - v| ≤ ulp v := by
  obtain ⟨fc, hcv, hlt, hgap, -⟩ := h
  have hc0 : val c ≠ 0 := by rintro h0; rw [h0, zero_mul] at hcv; exact lt_irrefl _ hcv
  have ha0 : 0 < |val c| := abs_pos.2 hc0
  obtain ⟨E, h1, h2⟩ := exists_binade hc0
  obtain ⟨E', hE', hle⟩ : ∃ E' : ℤ, E' = max E (-1022) ∧ E' - 52 ≤ E' - 52 := ⟨_, rfl, le_rfl⟩
  have hga : OnGrid |val c| := by
    rcases le_or_gt 0 (val c) with h | h
    · rw [abs_of_nonneg h]; exact onGrid_val fc
    · rw [abs_of_neg h]; exact onGrid_neg (onGrid_val fc)
  -- `|c|` is a multiple of the spacing `g`
  have hn : ∃ n : ℤ, |val c| = n * 2 ^ (E' - 52) := by
    rcases le_or_gt (-1022) E with h | h
    · rw [show E' = E by omega]
      exact exists_int_of_le hga E (by rwa [abs_abs])
    · obtain ⟨M, f, hf, -, hf1⟩ := hga
      rw [show E' - 52 = -1074 by omega]
      refine ⟨M * 2 ^ (f + 1074).toNat, ?_⟩
      rw [hf]; push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 2; omega
  obtain ⟨n, hn⟩ := hn
  have hg : (0 : ℝ) < 2 ^ (E' - 52) := by positivity
  have hn53 : n < 2 ^ 53 := by
    have h3 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ 53 * 2 ^ (E' - 52) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have := lt_of_mul_lt_mul_right (hn ▸ h2.trans_le h3) hg.le
    exact_mod_cast this
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ ha0) hg.le
    exact_mod_cast this.le
  have hw : OnGrid (((n + 1 : ℤ) : ℝ) * 2 ^ (E' - 52)) :=
    onGrid_of_int_le _ _ (abs_le.2 ⟨by omega, by omega⟩) (by omega)
  have ew : ((n + 1 : ℤ) : ℝ) * 2 ^ (E' - 52) = |val c| + 2 ^ (E' - 52) := by
    rw [hn]; push_cast; ring
  rw [ew] at hw
  have hE0 : E < 0 := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
      (show (2 : ℝ) ^ E < 2 ^ (0 : ℤ) by rw [zpow_zero]; exact h1.trans_lt (hlt.trans hv1))
    exact this
  have hbig : |(|val c| + 2 ^ (E' - 52))| ≤ maxR := by
    rw [abs_of_pos (by positivity), maxR, posMax_eq]
    have h4 : (2 : ℝ) ^ (E' - 52) ≤ 1 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show E' - 52 ≤ 0 by omega)
      rwa [zpow_zero] at this
    refine (add_le_add (hlt.trans hv1).le h4).trans ?_
    norm_num
  obtain ⟨w, fw, vw⟩ := exists_of_grid hw hbig
  have := hgap w fw (by rw [vw, abs_of_pos (show (0 : ℝ) < |val c| + 2 ^ (E' - 52) by positivity)]
                        linarith only [hg])
  rw [vw, abs_of_pos (show (0 : ℝ) < |val c| + 2 ^ (E' - 52) by positivity)] at this
  have hu : (2 : ℝ) ^ (E' - 52) ≤ ulp v := by
    rcases le_or_gt (-1022) E with h | h
    · rw [show E' = E by omega]; exact ulp_ge_pow (h1.trans hlt.le)
    · rw [show E' - 52 = -1074 by omega]
      obtain ⟨k, hk, hu, -⟩ := ulp_spec v
      rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hk
  have e : |val c - v| = |v| - |val c| := by
    rcases lt_or_gt_of_ne hc0 with h | h
    · have hv : v < 0 := neg_of_mul_pos_right hcv h.le
      rw [abs_of_neg h, abs_of_neg hv] at hlt ⊢
      rw [abs_of_pos (by linarith only [hlt])]; ring
    · have hv : 0 < v := pos_of_mul_pos_right hcv h.le
      rw [abs_of_pos h, abs_of_pos hv] at hlt ⊢
      rw [abs_of_neg (by linarith only [hlt])]; ring
  rw [e]; linarith only [this, hu]

private theorem an_magword_of_tM {X : ℕ} (h : tM X = 0) : X % 2 ^ 63 = 0 := by
  unfold tM tE at h
  by_cases e : X / 2 ^ 52 % 2048 = 0
  · rw [ite_eq_left e] at h
    have h1 := Nat.div_add_mod X (2 ^ 52)
    have h2 := Nat.div_add_mod (X / 2 ^ 52) 2048
    rw [h, add_zero] at h1
    rw [e, add_zero] at h2
    rw [← h1, ← h2, show 2 ^ 52 * (2048 * (X / 2 ^ 52 / 2048)) =
      2 ^ 63 * (X / 2 ^ 52 / 2048) by ring]
    exact Nat.mul_mod_right _ _
  · rw [ite_eq_right e] at h
    exact absurd (Nat.eq_zero_of_add_eq_zero h).2 (by decide)

theorem an_word_of_val_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
  rcases Nat.eq_zero_or_pos (tM (ExecFloat.Binary.toNatBits x)) with hm | hm
  · exact an_magword_of_tM hm
  exfalso
  rw [val_tM hx] at h0
  have h1 : (tM (ExecFloat.Binary.toNatBits x) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1) ≠ 0 := by
    split_ifs <;> norm_num
  exact mul_ne_zero (mul_ne_zero h2 h1) (zpow_ne_zero _ two_ne_zero) h0

/-- The word of `RZ(πx)` below `2^-60`, `±0` included: finite, and within an ulp of `F(πx)`. -/
private theorem anTinyZ_near {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60)
    {F : ℝ → ℝ} (hF0 : F 0 = 0) (hodd : ∀ y, F (-y) = -F y)
    (hF : ∀ y : ℝ, 0 < y → y < Real.pi / 2 ^ 60 → |F y - y| ≤ y / 2 ^ 118)
    (hF1 : |F (Real.pi * val x)| < 1) :
    Fin64 (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) -
          F (Real.pi * val x)| ≤ ulp (F (Real.pi * val x)) := by
  by_cases h0 : val x = 0
  · have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      exact an_word_of_val_zero hx h0
    have f0 : Fin64 (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) :
          Binary64) ∧ val (ExecFloat.Binary.ofNatBits
            (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) = 0 := by
      rw [tinyWordZ_zero hw]
      have := toNatBits_lt64 x
      rcases (show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 ∨
          ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega) with e | e <;> rw [e]
      · obtain ⟨f, v⟩ := of_decodes (w := 0 * 2 ^ 63) (q := 0) (by decide +kernel)
        exact ⟨f, by simpa using v⟩
      · obtain ⟨f, v⟩ := of_decodes (w := 1 * 2 ^ 63) (q := 0) (by decide +kernel)
        exact ⟨f, by simpa using v⟩
    refine ⟨f0.1, ?_⟩
    rw [f0.2, h0, mul_zero, hF0, sub_zero, abs_zero]
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (0 : ℝ))
  · have h := anTinyZ_trunc hx ht hs h0 hodd hF
    exact ⟨h.1, an_truncOK_ulp h hF1⟩

private theorem an_small {x : Binary64} (hs : |val x| < 1 / 2 ^ 60) :
    |Real.pi * val x| ≤ 1 / 2 ^ 58 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have := mul_le_mul Real.pi_le_four hs.le (abs_nonneg _) (by norm_num)
  linarith only [this]

/-- **`sin(πx)` below `2^-60`**, within an ulp. -/
theorem anTinyZ_sin {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60) :
    Fin64 (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) -
          Real.sin (Real.pi * val x)| ≤ ulp (Real.sin (Real.pi * val x)) :=
  anTinyZ_near hx ht hs Real.sin_zero Real.sin_neg (fun _ h0 hs => tiny_sin118 h0 hs)
    ((Real.abs_sin_le_abs (x := _)).trans_lt ((an_small hs).trans_lt (by norm_num)))

/-- **`tan(πx)` below `2^-60`**, within an ulp. -/
theorem anTinyZ_tan {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) (hs : |val x| < 1 / 2 ^ 60) :
    Fin64 (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (tinyWordZ (ExecFloat.Binary.toNatBits x)) : Binary64) -
          Real.tan (Real.pi * val x)| ≤ ulp (Real.tan (Real.pi * val x)) := by
  refine anTinyZ_near hx ht hs Real.tan_zero Real.tan_neg (fun _ h0 hs => tiny_tan118 h0 hs) ?_
  set y := Real.pi * val x with hy
  have h := an_small hs
  rw [← hy] at h
  have c : 1 / 2 ≤ Real.cos y := by
    have c1 := Real.one_sub_sq_div_two_le_cos (x := y)
    have c2 : y ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
    linarith only [c1, c2]
  have s := (Real.abs_sin_le_abs (x := y)).trans h
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) c),
    div_lt_one (lt_of_lt_of_le (by norm_num) c)]
  exact s.trans_lt (lt_of_lt_of_le (by norm_num) c)

private theorem an_tinyZCall_noRnd (Γ : List Mathri.IR.Ty) : (tinyZCallP Γ).noRnd = true := by
  have h : (tinyZIRP [Mathri.IR.Ty.u64]).noRnd = true := by
    unfold tinyZIRP
    exact Mathri.IR.Lin.compile_noRnd _ (fun _ _ he => by simp only [Mathri.IR.Exp.noRnd, he]) _ _ _
  unfold tinyZCallP
  simp only [Mathri.IR.Exp.noRnd, Bool.and_true]
  exact h

/-- The word program `c64_pix_in_tiny` rounds nothing: the same in every mode. -/
theorem anTinyZCall_evalM (m : Mathri.IR.Mode) (pool : ℕ → FloatLib.Floats.Binary32)
    {Γ : List Mathri.IR.Ty} (ρ : Mathri.IR.Env Γ) {X : BitVec 64}
    (hX : X.toNat % 2 ^ 63 < 963 * 2 ^ 52) :
    (tinyZCallP Γ).evalM m pool (.cons X ρ) =
      ExecFloat.Binary.ofNatBits (tinyWordZ X.toNat) := by
  rw [Mathri.IR.Exp.evalM_of_noRnd m pool _ (an_tinyZCall_noRnd Γ)]
  exact tinyZCallP_eval pool ρ hX

end Mathri.Pi
