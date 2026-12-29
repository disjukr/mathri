/-
Dekker's product without FMA (`Mathri.F64.dkP`), exact for factors from `2^-900` to `2^900` whose product is
at least `2^-900` (`dkP_wide`): the proof of `Mathri.F64.dkP_spec` with the exponent of the product bounded by
itself.
-/
module

public import Mathri.F64.TwoProd
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The word of a value `2^-900 ≤ |a| ≤ 2^900` and of its high half, with signs. -/
private theorem dkH_valS {a : Binary64} (fa : Fin64 a) (ha0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val a|)
    (ha1 : |val a| ≤ 2 ^ (900 : ℤ)) :
    ∃ M K E : ℤ, val a = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH a) ∧
      val (dkH a) = (K : ℝ) * 2 ^ (E + 27) ∧ 2 ^ 52 ≤ |M| ∧ |M| < 2 ^ 53 ∧
      |M - 2 ^ 27 * K| ≤ 2 ^ 26 ∧ |K| ≤ 2 ^ 26 ∧ -952 ≤ E ∧ E ≤ 848 := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := a) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, ha0, h2]
  have hv := val_word fa h52
  rw [← hwdef] at hv
  set m := w % 2 ^ 63 with hm
  have habs : |val a| = wordAbs m := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  obtain ⟨b1, b2⟩ := wordAbs_bounds m
  rw [← habs] at b1 b2
  have hf1 : 123 ≤ m / 2 ^ 52 := by
    have := ha0.trans_lt b2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hf2 : m / 2 ^ 52 ≤ 1923 := by
    have := b1.trans ha1
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  set s : ℕ := if w < 2 ^ 63 then 0 else 2 ^ 63 with hs
  have hws : w = s + m := by rw [hs, hm]; split_ifs <;> omega
  have hW : (dkW a).toNat = s + m' := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl,
      ← hwdef, hws, hm', hs]
    split_ifs <;> omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = s + m' := by
    unfold dkH; rw [hW]
    exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
      (by rw [show fmt.bitWidth = 64 by decide, hs]; split_ifs <;> omega)
  have fh : Fin64 (dkH a) := by
    unfold Fin64; rw [fin_iff_word64, ht, hs]; split_ifs <;> omega
  have vh := val_word fh (by rw [ht, hs]; split_ifs <;> omega)
  rw [ht, show (s + m') % 2 ^ 63 = m' by rw [hs]; split_ifs <;> omega] at vh
  have hsgn : (s + m' < 2 ^ 63) ↔ (w < 2 ^ 63) := by rw [hs]; split_ifs <;> omega
  set σ : ℤ := if w < 2 ^ 63 then 1 else -1 with hσ
  have hσ' : ((if w < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by rw [hσ]; split_ifs <;> simp
  have hσ'' : ((if s + m' < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by
    rw [← hσ']; exact if_congr hsgn rfl rfl
  rw [hσ'] at hv
  rw [hσ''] at vh
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set M0 : ℕ := 2 ^ 52 + m % 2 ^ 52 with hM0
  set K0 : ℕ := (M0 + 2 ^ 26) / 2 ^ 27 with hK0
  refine ⟨σ * M0, σ * K0, ((m / 2 ^ 52 : ℕ) : ℤ) - 1075, ?_, fh, ?_, ?_, ?_, ?_, ?_, by omega,
    by omega⟩
  · rw [hv]; unfold wordAbs; rw [Int.cast_mul, Int.cast_natCast]; ring
  · rw [vh]
    unfold wordAbs
    rcases (show (m' / 2 ^ 52 = m / 2 ^ 52 ∧ 2 ^ 52 + m' % 2 ^ 52 = K0 * 2 ^ 27) ∨
        (m' / 2 ^ 52 = m / 2 ^ 52 + 1 ∧ m' % 2 ^ 52 = 0 ∧ K0 = 2 ^ 26) by omega)
      with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, z1]; push_cast; simp only [zpow_ofNat]; ring
    · rw [e1, e2, e3, show (((m / 2 ^ 52 + 1 : ℕ)) : ℤ) - 1075 = ((m / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by
        push_cast; ring, z1, z1]
      push_cast; simp only [zpow_one]; ring
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [show σ * (M0 : ℤ) - 2 ^ 27 * (σ * K0) = σ * (M0 - 2 ^ 27 * K0) by ring, abs_mul, hσa,
      one_mul, abs_le]
    constructor <;> omega
  · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega

/-- `|N - RN(N·2^E)/2^E| ≤ 2^53` for `|N| < 2^106` and `E ≥ -1072`, with `RN(N·2^E) = P·2^(E+52)`. -/
private theorem dk_prod_err {N P E : ℤ} {p : ℝ} (hN : |N| < 2 ^ 106) (hE : -1072 ≤ E)
    (hp : p = Model.roundAt fmt ((N : ℝ) * 2 ^ E)) (hP : p = P * 2 ^ (E + 52)) :
    |N - P * 2 ^ 52| ≤ 2 ^ 53 := by
  have r := round_err ((N : ℝ) * 2 ^ E)
  rw [← hp, hP, show u = 1 / 2 ^ 53 by norm_num [u], show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl] at r
  set T := (2 : ℝ) ^ E with hT
  have hT0 : 0 < T := two_zpow_pos E
  have hη : (2 : ℝ) ^ (-1075 : ℤ) ≤ T / 2 ^ 3 := by
    rw [hT, show (2 : ℝ) ^ 3 = 2 ^ (3 : ℤ) by norm_num, ← zpow_sub₀ two_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e1 : (P : ℝ) * 2 ^ (E + 52) - (N : ℝ) * T = -(((N - P * 2 ^ 52 : ℤ) : ℝ) * T) := by
    rw [z1, hT]; push_cast; simp only [zpow_ofNat]; ring
  have e2 : |(N : ℝ) * T| = |(N : ℝ)| * T := by rw [abs_mul, abs_of_pos hT0]
  rw [e1, abs_neg, abs_mul, abs_of_pos hT0, e2] at r
  have hN' : |(N : ℝ)| ≤ 2 ^ 106 - 1 := by
    rw [← Int.cast_abs]; exact_mod_cast (show |N| ≤ 2 ^ 106 - 1 by omega)
  have h1 : |(N : ℝ)| * T ≤ (2 ^ 106 - 1) * T := mul_le_mul_of_nonneg_right hN' hT0.le
  have h2 : |((N - P * 2 ^ 52 : ℤ) : ℝ)| * T < (2 ^ 53 + 1) * T := by
    generalize |(N : ℝ)| * T = A at r h1
    generalize |((N - P * 2 ^ 52 : ℤ) : ℝ)| * T = B at r ⊢
    linarith only [r, h1, hη, hT0]
  have h3 := lt_of_mul_lt_mul_right h2 hT0.le
  rw [← Int.cast_abs] at h3
  have : |N - P * 2 ^ 52| < 2 ^ 53 + 1 := by exact_mod_cast h3
  omega

set_option maxRecDepth 8000 in
/-- **Dekker's product**, `dkP a b RN(ab) = ab - RN(ab)` exactly, for `2^-900 ≤ |a|, |b| ≤ 2^900` with
`2^-900 ≤ |ab| ≤ 2^1000`. -/
theorem dkP_wide {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (900 : ℤ))
    (hb0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (900 : ℤ))
    (hab0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val a * val b|) (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧
      val (dkP a b (a * b)) = val a * val b - val (a * b) := by
  obtain ⟨Ma, Ka, Ea, hva, fha, vha, hMa1, hMa2, hLa, hKa, hEa1, hEa2⟩ := dkH_valS fa ha0 ha1
  obtain ⟨Mb, Kb, Eb, hvb, fhb, vhb, hMb1, hMb2, hLb, hKb, hEb1, hEb2⟩ := dkH_valS fb hb0 hb1
  set La : ℤ := Ma - 2 ^ 27 * Ka with hLad
  set Lb : ℤ := Mb - 2 ^ 27 * Kb with hLbd
  obtain ⟨E, hEd⟩ : ∃ E, E = Ea + Eb := ⟨_, rfl⟩
  have hab' : val a * val b = ((Ma * Mb : ℤ) : ℝ) * 2 ^ E := by
    rw [hva, hvb, hEd]; dkzc
  have hKK : |Ka * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hKL : |Ka * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLK : |La * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLL : |La * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hMM1 : 2 ^ 104 ≤ |Ma * Mb| := by
    rw [abs_mul]; calc (2 : ℤ) ^ 104 = 2 ^ 52 * 2 ^ 52 := by norm_num
      _ ≤ |Ma| * |Mb| := mul_le_mul hMa1 hMb1 (by norm_num) (abs_nonneg _)
  have hMM2 : |Ma * Mb| < 2 ^ 106 := by
    rw [abs_mul]
    calc |Ma| * |Mb| < 2 ^ 53 * 2 ^ 53 := mul_lt_mul'' hMa2 hMb2 (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 106 := by norm_num
  -- the exponent of the product
  obtain ⟨hE1, hE2⟩ : -1006 ≤ E ∧ E ≤ 896 := by
    have e1 : |val a * val b| = |((Ma * Mb : ℤ) : ℝ)| * 2 ^ E := by
      rw [hab', abs_mul, abs_of_pos (two_zpow_pos E)]
    rw [← Int.cast_abs] at e1
    have l1 : (2 : ℝ) ^ (104 : ℤ) ≤ ((|Ma * Mb| : ℤ) : ℝ) := by
      rw [show (2 : ℝ) ^ (104 : ℤ) = ((2 ^ 104 : ℤ) : ℝ) by norm_num]; exact_mod_cast hMM1
    have l2 : ((|Ma * Mb| : ℤ) : ℝ) ≤ 2 ^ (106 : ℤ) := by
      rw [show (2 : ℝ) ^ (106 : ℤ) = ((2 ^ 106 : ℤ) : ℝ) by norm_num]; exact_mod_cast hMM2.le
    have g1 := mul_le_mul_of_nonneg_right l1 (two_zpow_pos E).le
    have g2 := mul_le_mul_of_nonneg_right l2 (two_zpow_pos E).le
    rw [← e1, ← zpow_add₀ two_ne_zero] at g1 g2
    have k1 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hab0.trans g2)
    have k2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (g1.trans hab)
    omega
  -- `p = RN(ab) = P·2^(E+52)`
  have fp : Fin64 (a * b) := mul_fin fa fb (hab.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vp : val (a * b) = Model.roundAt fmt (val a * val b) := mul_val fp
  have hlow : (2 : ℝ) ^ (E + 104) ≤ |val (a * b)| := by
    have g : OnGrid ((2 : ℝ) ^ (E + 104)) := by
      simpa using onGrid_of_int 1 (E + 104) (by norm_num) (by omega)
    have hm : (2 : ℝ) ^ (E + 104) ≤ |val a * val b| := by
      rw [hab', abs_mul, abs_of_pos (two_zpow_pos E), zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ E)]
      apply mul_le_mul_of_nonneg_right _ (two_zpow_pos E).le
      rw [← Int.cast_abs, show (2 : ℝ) ^ (104 : ℤ) = ((2 ^ 104 : ℤ) : ℝ) by norm_num]
      exact_mod_cast hMM1
    rcases le_total 0 (val a * val b) with h | h
    · rw [abs_of_nonneg h] at hm
      have := Model.roundAt_mono fmt hm
      rw [roundAt_of_onGrid g, ← vp] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hm
      have hm' : val a * val b ≤ -(2 : ℝ) ^ (E + 104) := by linarith only [hm]
      have := Model.roundAt_mono fmt hm'
      rw [roundAt_of_onGrid (onGrid_neg g), ← vp] at this
      exact (by linarith only [this] : (2 : ℝ) ^ (E + 104) ≤ -val (a * b)).trans (neg_le_abs _)
  obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fp) _ hlow
  rw [show E + 104 - 52 = E + 52 by ring] at hP
  set d : ℤ := Ma * Mb - P * 2 ^ 52 with hd
  have hdb : |d| ≤ 2 ^ 53 := dk_prod_err hMM2 (by omega) (by rw [vp, hab']) hP
  have hMa : Ma = 2 ^ 27 * Ka + La := by rw [hLad]; ring
  have hMb : Mb = 2 ^ 27 * Kb + Lb := by rw [hLbd]; ring
  -- `al = La·2^Ea`, `bl = Lb·2^Eb`
  obtain ⟨fla, vla⟩ := sub_int fa fha La Ea (by
      rw [hva, vha, hLad]; dkzc)
    (hLa.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨flb, vlb⟩ := sub_int fb fhb Lb Eb (by
      rw [hvb, vhb, hLbd]; dkzc)
    (hLb.trans (by norm_num)) (by omega) (by omega)
  -- `ah·bh = Ka·Kb·2^(E+54)`
  obtain ⟨f1, v1⟩ := mul_int fha fhb (Ka * Kb) (E + 54) (by
      rw [vha, vhb, hEd]; dkzc)
    (hKK.trans (by norm_num)) (by omega) (by omega)
  -- `q1 = ah·bh - p`
  obtain ⟨f2, v2⟩ := sub_int f1 fp (4 * Ka * Kb - P) (E + 52) (by
      rw [v1, hP]; dkzc) (by
      have e : 2 ^ 52 * (4 * Ka * Kb - P) = d - 2 ^ 27 * (Ka * Lb) - 2 ^ 27 * (La * Kb) - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize Ka * Lb = x at e hKL
      generalize La * Kb = x' at e hLK
      generalize La * Lb = y at e hLL
      generalize 4 * Ka * Kb - P = n at e ⊢
      rw [abs_le] at hKL hLK hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- the cross products and their sum
  obtain ⟨f3, v3⟩ := mul_int fha flb (Ka * Lb) (E + 27) (by
      rw [vha, vlb, hEd]; dkzc)
    (hKL.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mul_int fla fhb (La * Kb) (E + 27) (by
      rw [vla, vhb, hEd]; dkzc)
    (hLK.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f5, v5⟩ := add_int f3 f4 (Ka * Lb + La * Kb) (E + 27) (by rw [v3, v4]; dkzc)
    (by rw [abs_le] at hKL hLK ⊢; constructor <;> omega) (by omega) (by omega)
  -- `q2 = q1 + (ah·bl + al·bh)`
  obtain ⟨f6, v6⟩ := add_int f2 f5 (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) (E + 27) (by
      rw [v2, v5]; dkzc) (by
      have e : 2 ^ 27 * (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) = d - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize La * Lb = y at e hLL
      generalize 2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb) = n at e ⊢
      rw [abs_le] at hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- `al·bl`, and the sum
  obtain ⟨f7, v7⟩ := mul_int fla flb (La * Lb) E (by
      rw [vla, vlb, hEd]; dkzc)
    (hLL.trans (by norm_num)) (by omega) (by omega)
  have e : (2 : ℤ) ^ 27 * (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) + La * Lb = d := by
    rw [hd, hMa, hMb]; ring
  obtain ⟨f8, v8⟩ := add_int f6 f7 d E (by
      rw [v6, v7, ← e]; dkzc) hdb (by omega) (by omega)
  refine ⟨fp, f8, ?_⟩
  unfold dkP
  rw [v8, hd, hP, hab']
  dkzc

end Mathri.F64
