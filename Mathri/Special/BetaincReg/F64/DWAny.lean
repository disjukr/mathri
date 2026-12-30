/-
Products and quotients of pairs of any size, zero included, for terms of a sum that may be too small for the exact products: the
relative error of `F64.DWMul` and `F64.DWDiv`, or
* `M/2^870` for a product of factors up to `M` (`pMul_wide`, `pMulD_wide`: `1 ≤ M ≤ 2^700`; `pMul_any`, `pMulD_any`: `M ≤ 2^100`);
* `M/2^870/|Y|` for a quotient `X/Y` with `|Y|` and the quotient up to `M` (`pDivN_any`).
-/
module

public import Mathri.Special.BetaincReg.F64.DWMul
public import Mathri.Special.BetaincReg.F64.DWDiv
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {x y z : Binary64} {M E F : ℝ} {p q : Pair} {X Y : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- A pair against its own value. -/
theorem Da.self (h : Da E p X) : Dw 0 p (val p.1 + val p.2) :=
  ⟨h.fh, h.fl, h.sh, by rw [sub_self, abs_zero]; positivity⟩

/-- A power of two just above. -/
private theorem above (v : ℝ) (hv : |v| ≤ 2 ^ 701) : ∃ j : ℤ, -1000 ≤ j ∧ j ≤ 702 ∧ |v| < 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * |v| + 1 / 2 ^ 1000 := by
  rcases lt_or_ge |v| ((2 : ℝ) ^ (-1000 : ℤ)) with h | h
  · refine ⟨-1000, le_rfl, by norm_num, h, ?_⟩
    have : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by norm_num
    linarith only [this, abs_nonneg v]
  · have v0 : v ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h)
    obtain ⟨E, h1, h2⟩ := exists_binade v0
    have a : -1000 < E + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt h2)
    have b : E ≤ 701 := by
      refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans (hv.trans (le_of_eq ?_))); norm_cast
    refine ⟨E + 1, by omega, by omega, h2, ?_⟩
    rw [zpow_add_one₀ (by norm_num)]
    linarith only [h1, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]

/-! The high half of a double of any size, as in `Mathri.F64.TwoProd`, where the lemmas are private. -/

/-- The word of the high half: the sign kept, the magnitude rounded to a multiple of `2^27`. -/
private theorem dkH_word (a : Binary64) (h : ExecFloat.Binary.toNatBits a % 2 ^ 63 < 2047 * 2 ^ 52) :
    ExecFloat.Binary.toNatBits (dkH a) = ExecFloat.Binary.toNatBits a / 2 ^ 63 * 2 ^ 63 +
      (ExecFloat.Binary.toNatBits a % 2 ^ 63 + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 := by
  have hw64 : ExecFloat.Binary.toNatBits a < 2 ^ 64 := toNatBits_lt64 a
  generalize hw : ExecFloat.Binary.toNatBits a = w at h hw64
  have hW : (dkW a).toNat = w / 2 ^ 63 * 2 ^ 63 + (w % 2 ^ 63 + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 := by
    unfold dkW
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x4000000#64).toNat = 2 ^ 26 from rfl, hw]
    omega
  unfold dkH; rw [hW]
  exact ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) _
    (by rw [show fmt.bitWidth = 64 by decide]; omega)

set_option maxRecDepth 100000 in
/-- The high half of a value below `2^j` is finite and at most `2^j`. -/
private theorem dkH_le {a : Binary64} (fa : Fin64 a) {j : ℤ} (hj1 : -1022 ≤ j) (hj2 : j ≤ 1000)
    (ha : |val a| < 2 ^ j) : Fin64 (dkH a) ∧ |val (dkH a)| ≤ 2 ^ j := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j + 1023 := ⟨(j + 1023).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = k * 2 ^ 52 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 2023 := by omega
  have hc52 : 2 ^ 52 ≤ c := by rw [hc]; omega
  have hc2 : c ≤ 2023 * 2 ^ 52 := by rw [hc]; omega
  have hwc : wordAbs c = 2 ^ j := by
    unfold wordAbs
    rw [show c % 2 ^ 52 = 0 by rw [hc]; simp, show c / 2 ^ 52 = k by rw [hc]; simp]
    rw [show ((k : ℕ) : ℤ) - 1075 = j - 52 by omega, zpow_sub₀ two_ne_zero]
    push_cast; field_simp; norm_num
  have hm : w % 2 ^ 63 < c := by
    by_contra h
    push Not at h
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := (word_cmp fa hc52).2.2 h; rw [hwc] at this; linarith only [this, ha]
    · have := (word_cmp fa hc52).2.1 h.symm; rw [hwc] at this; linarith only [this, ha]
  have ht := dkH_word a (by rw [← hwdef]; omega)
  rw [← hwdef] at ht
  have hcm : c % 2 ^ 27 = 0 := by rw [hc]; omega
  clear hc hk ha
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht]; omega
  refine ⟨fh, ?_⟩
  have hm2 : ExecFloat.Binary.toNatBits (dkH a) % 2 ^ 63 ≤ c := by rw [ht]; omega
  rcases Nat.lt_or_eq_of_le hm2 with h | h
  · rw [← hwc]; exact ((word_cmp fh hc52).1 h).le
  · rw [← hwc]; exact ((word_cmp fh hc52).2.1 h).le

/-- The error term of a product, roughly, where the product is tiny. -/
theorem mulE_tiny (b : Bool) (fx : Fin64 x) (fy : Fin64 y) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700) (hx : |val x| ≤ 2 * M) (hy : |val y| ≤ 2 * M)
    (h : |val x * val y| ≤ 2 * M / 2 ^ 890) : Fin64 (x * y) ∧ |val (x * y)| ≤ 3 * M / 2 ^ 890 ∧ Fin64 (mulE b x y (x * y)) ∧
      |val (mulE b x y (x * y))| ≤ M / 2 ^ 874 := by
  have B : (2 : ℝ) ^ 700 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 / 2 ^ 5 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by norm_num
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 100) := by norm_num
  obtain ⟨f, -, e⟩ := op_mul fx fy (by linarith only [h, B, hM', hM])
  have e1 : |val (x * y)| ≤ 3 * M / 2 ^ 890 := by
    have := T e (le_refl |val x * val y|)
    rw [sub_add_cancel] at this
    linarith only [this, h, hM, t']
  refine ⟨f, e1, ?_⟩
  cases b
  · obtain ⟨i, i1, i2, i3, i4⟩ := above (val x) (hx.trans (by linarith only [hM', (by norm_num : (2 : ℝ) ^ 701 = 2 * 2 ^ 700)]))
    obtain ⟨j, j1, j2, j3, j4⟩ := above (val y) (hy.trans (by linarith only [hM', (by norm_num : (2 : ℝ) ^ 701 = 2 * 2 ^ 700)]))
    obtain ⟨f1, a1⟩ := dkH_le fx (by omega) (by omega) i3
    obtain ⟨f2, a2⟩ := dkH_le fy (by omega) (by omega) j3
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 ^ i := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 2 ^ j := ⟨_, rfl⟩
    have U0 : 0 < U := by rw [hU]; positivity
    have V0 : 0 < V := by rw [hV]; positivity
    rw [← hU] at a1 i3 i4
    rw [← hV] at a2 j3 j4
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = M / 2 ^ 890 := ⟨_, rfl⟩
    have μ0 : 1 / 2 ^ 890 ≤ μ := by rw [hμ]; gcongr
    have μ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; exact hM'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * μ := by linarith only [μ0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * (1 / 2 ^ 890))]
    have R : U * V ≤ 9 * μ := by
      have r := mul_le_mul i4 j4 V0.le (by positivity)
      have r1 : |val x| * |val y| ≤ 2 * μ := by rw [← abs_mul, hμ]; linarith only [h]
      have r2 : |val x| * (1 / 2 ^ 1000) ≤ 2 * M * (1 / 2 ^ 1000) := by gcongr
      have r3 : |val y| * (1 / 2 ^ 1000) ≤ 2 * M * (1 / 2 ^ 1000) := by gcongr
      have r4 : M * (1 / 2 ^ 1000) = 1 / 2 ^ 110 * μ := by rw [hμ, show (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 110 * (1 / 2 ^ 890) by norm_num]; ring
      linarith only [r, r1, r2, r3, r4, ti, μ0, (by norm_num : (1 : ℝ) / 2 ^ 1000 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 1000), (by positivity : (0 : ℝ) < 1 / 2 ^ 890)]
    have big : (300 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num : (300 : ℝ) ≤ 2 ^ 10) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have μp : 0 < μ := lt_of_lt_of_le (by positivity) μ0
    -- an operation of a value up to `c·μ`
    have nr : ∀ {r v c : ℝ}, 1 ≤ c → c ≤ 280 → |r - v| ≤ 1 / 2 ^ 53 * |v| + 1 / 2 ^ 1000 → |v| ≤ c * μ → |r| ≤ (c + 1) * μ := fun {r v c} c1 c2 e hv => by
      have := T e hv
      rw [sub_add_cancel] at this
      have := mul_le_mul_of_nonneg_right c2 μp.le
      linarith only [this, ‹|r| ≤ _›, hv, ti, μp]
    have ok : ∀ {v c : ℝ}, c ≤ 280 → |v| ≤ c * μ → |v| ≤ 2 ^ 1000 := fun {v c} c2 hv => by
      have := mul_le_mul_of_nonneg_right c2 μp.le
      linarith only [this, hv, μ1, big]
    have half : ∀ {a : Binary64} {W : ℝ}, Fin64 a → Fin64 (dkH a) → |val (dkH a)| ≤ W → |val a| ≤ W → 1 / 2 ^ 1000 ≤ W → W ≤ 2 ^ 703 →
        Fin64 (a - dkH a) ∧ |val (a - dkH a)| ≤ 4 * W := fun {a W} fa fh h1 h2 h3 h4 => by
      have h5 := T h2 ((abs_neg _).trans_le h1)
      rw [← sub_eq_add_neg] at h5
      obtain ⟨g, -, e⟩ := op_sub fa fh (h5.trans (by linarith only [h4, (by norm_num : (2 : ℝ) ^ 703 * 2 ≤ 2 ^ 1000)]))
      have := T e h5
      rw [sub_add_cancel] at this
      exact ⟨g, by linarith only [this, h5, h3]⟩
    have lo : ∀ {n : ℤ}, -1000 ≤ n → (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ n := fun {n} hn => by
      rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) hn
    have hi : ∀ {n : ℤ}, n ≤ 702 → (2 : ℝ) ^ n ≤ 2 ^ 703 := fun {n} hn => by
      rw [show (2 : ℝ) ^ 703 = 2 ^ (703 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    obtain ⟨g1, b1⟩ := half fx f1 a1 i3.le (hU ▸ lo i1) (hU ▸ hi i2)
    obtain ⟨g2, b2⟩ := half fy f2 a2 j3.le (hV ▸ lo j1) (hV ▸ hi j2)
    have c1 : |val (dkH x) * val (dkH y)| ≤ 9 * μ := (P a1 a2).trans R
    have c2 : |val (dkH x) * val (y - dkH y)| ≤ 36 * μ := (P a1 b2).trans (by linarith only [R])
    have c3 : |val (x - dkH x) * val (dkH y)| ≤ 36 * μ := (P b1 a2).trans (by linarith only [R])
    have c4 : |val (x - dkH x) * val (y - dkH y)| ≤ 144 * μ := (P b1 b2).trans (by linarith only [R])
    obtain ⟨k1, -, d1⟩ := op_mul f1 f2 (ok (by norm_num) c1)
    obtain ⟨k2, -, d2⟩ := op_mul f1 g2 (ok (by norm_num) c2)
    obtain ⟨k3, -, d3⟩ := op_mul g1 f2 (ok (by norm_num) c3)
    obtain ⟨k4, -, d4⟩ := op_mul g1 g2 (ok (by norm_num) c4)
    have e1' : |val (x * y)| ≤ 3 * μ := by rw [hμ]; linarith only [e1]
    have c5 := T (nr (by norm_num) (by norm_num) d1 c1) ((abs_neg _).trans_le e1')
    rw [← sub_eq_add_neg, ← add_mul] at c5
    obtain ⟨k5, -, d5⟩ := op_sub k1 f (ok (by norm_num) c5)
    have c6 := T (nr (by norm_num) (by norm_num) d2 c2) (nr (by norm_num) (by norm_num) d3 c3)
    rw [← add_mul] at c6
    obtain ⟨k6, -, d6⟩ := op_add k2 k3 (ok (by norm_num) c6)
    have c7 := T (nr (by norm_num) (by norm_num) d5 c5) (nr (by norm_num) (by norm_num) d6 c6)
    rw [← add_mul] at c7
    obtain ⟨k7, -, d7⟩ := op_add k5 k6 (ok (by norm_num) c7)
    have c8 := T (nr (by norm_num) (by norm_num) d7 c7) (nr (by norm_num) (by norm_num) d4 c4)
    rw [← add_mul] at c8
    obtain ⟨k8, -, d8⟩ := op_add k7 k4 (ok (by norm_num) c8)
    refine ⟨k8, (nr (by norm_num) (by norm_num) d8 c8).trans ?_⟩
    rw [show M / 2 ^ 874 = 2 ^ 16 * μ by rw [hμ]; ring]
    refine mul_le_mul_of_nonneg_right (by norm_num) μp.le
  · show Fin64 (ExecFloat.Binary.fma x y (-(x * y))) ∧ |val (ExecFloat.Binary.fma x y (-(x * y)))| ≤ _
    have r := T h ((abs_neg _).trans_le e1)
    rw [← val_neg f] at r
    obtain ⟨g, e2⟩ := op_fma fx fy (neg_fin f) (r.trans (by linarith only [hM', hM, B]))
    refine ⟨g, ?_⟩
    have := T e2 (le_refl |val x * val y + val (-(x * y))|)
    rw [sub_add_cancel] at this
    linarith only [this, r, hM, t']

/-- What the two products share: the head `P` and the rest `w` of a tiny product. -/
private theorem tiny_end {P w : Binary64} {Z : ℝ} (fP : Fin64 P) (fw : Fin64 w) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700) (hP : |val P| ≤ 3 * M / 2 ^ 890)
    (hw : |val w| ≤ M / 2 ^ 872) (hZ : |Z| ≤ M / 2 ^ 890) : Da (M / 2 ^ 870) (pF2 P w) Z := by
  have B : (2 : ℝ) ^ 700 ≤ 2 ^ 995 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3, h4⟩ := f2_any fP fw (by linarith only [hP, hM', hM, B]) (by linarith only [hw, hM', hM, B])
  refine ⟨h1, h2, by linarith only [h3, abs_nonneg (val (pF2 P w).1)], ?_⟩
  have := T h4 (T (T hP hw) ((abs_neg _).trans_le hZ))
  rw [show val (pF2 P w).1 + val (pF2 P w).2 - (val P + val w) + (val P + val w + -Z) = val (pF2 P w).1 + val (pF2 P w).2 - Z by ring] at this
  linarith only [this, hw, hM]

private theorem heads (hp : Dw 0 p X) : |val p.1| ≤ 33 / 32 * |X| := by
  have := (Dw.head hp (by norm_num)).1
  linarith only [this, abs_nonneg X]

/-- **A product**, of any size. -/
theorem pMul_wide (b : Bool) (hp : Dw 0 p X) (hq : Dw 0 q Y) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700) (hX : |X| ≤ M) (hY : |Y| ≤ M)
    (h2 : |X * Y| ≤ 2 ^ 890) :
    Da (2 / 2 ^ 100 * |X * Y| + M / 2 ^ 870) (pMul b p q) (X * Y) := by
  have big' : (2 : ℝ) ^ 700 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have M0 : 0 < M := by linarith only [hM]
  have tp : 0 ≤ M / 2 ^ 870 := by positivity
  have tm := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 100) (abs_nonneg (X * Y))
  by_cases c : 1 / 2 ^ 890 ≤ |X| ∧ 1 / 2 ^ 890 ≤ |Y| ∧ 1 / 2 ^ 890 ≤ |X * Y|
  · have := (Dw.mul b hp hq (by norm_num) (by norm_num) ⟨c.1, hX.trans (hM'.trans big')⟩ ⟨c.2.1, hY.trans (hM'.trans big')⟩ ⟨c.2.2, h2⟩).1
    exact Da.mono this (by linarith only [tp])
  have hZ : |X * Y| ≤ M / 2 ^ 890 := by
    by_cases c1 : |X * Y| ≤ 1 / 2 ^ 890
    · exact c1.trans (by gcongr)
    rcases lt_or_ge |X| (1 / 2 ^ 890) with h | h
    · exact (P h.le hY).trans (le_of_eq (by ring))
    rcases lt_or_ge |Y| (1 / 2 ^ 890) with h' | h'
    · exact (P hX h'.le).trans (le_of_eq (by ring))
    exact absurd ⟨h, h', (not_le.1 c1).le⟩ c
  have x1 := heads hp
  have y1 := heads hq
  have v1 : |val p.1 * val q.1| ≤ 9 / 8 * (M / 2 ^ 890) := by
    refine (P x1 y1).trans ?_
    rw [show 33 / 32 * |X| * (33 / 32 * |Y|) = 1089 / 1024 * |X * Y| by rw [abs_mul]; ring]; linarith only [hZ, abs_nonneg (X * Y)]
  obtain ⟨f1, e1, f2, e2⟩ := mulE_tiny b hp.fh hq.fh hM hM' (by linarith only [x1, hX, M0]) (by linarith only [y1, hY, M0]) (by linarith only [v1, M0])
  have m1 : |val p.1 * val q.2| ≤ M / 2 ^ 890 := by
    refine (P (le_refl _) hq.sh).trans ?_
    rw [show |val p.1| * (|val q.1| / 2 ^ 50) = |val p.1 * val q.1| / 2 ^ 50 by rw [abs_mul]; ring]; linarith only [v1, M0]
  have m2 : |val p.2 * val q.1| ≤ 9 / 8 * (M / 2 ^ 890) / 2 ^ 50 := by
    refine (P hp.sh (le_refl _)).trans ?_
    rw [show |val p.1| / 2 ^ 50 * |val q.1| = |val p.1 * val q.1| / 2 ^ 50 by rw [abs_mul]; ring]; linarith only [v1]
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 100) := by norm_num
  have B : (2 : ℝ) ^ 700 ≤ 2 ^ 990 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B' : (2 : ℝ) ^ 990 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f3, -, e3⟩ := op_mul hp.fl hq.fh (m2.trans (by linarith only [hM', B, B', M0]))
  have a3 := T e3 m2
  rw [sub_add_cancel] at a3
  obtain ⟨f4, e4⟩ := pFm_wide b hp.fh hq.fl f3 (M := M / 2 ^ 890) m1 (by linarith only [a3, m2, t', hM]) (by linarith only [hM', B, M0])
  have a4 := T e4 (T m1 a3)
  rw [sub_add_cancel] at a4
  have a5 := T e2 a4
  obtain ⟨f5, -, e5⟩ := op_add f2 f4 (a5.trans (by linarith only [m2, t', hM, hM', B, B']))
  have a6 := T e5 a5
  rw [sub_add_cancel] at a6
  exact (tiny_end f1 f5 hM hM' e1 (by linarith only [a6, a5, m2, t', hM]) hZ).mono (by linarith only [tm])

/-- **A product by a double**, of any size. -/
theorem pMulD_wide (b : Bool) (hp : Dw 0 p X) (fz : Fin64 z) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700) (hX : |X| ≤ M) (hY : |val z| ≤ M)
    (h2 : |X * val z| ≤ 2 ^ 890) :
    Da (2 / 2 ^ 100 * |X * val z| + M / 2 ^ 870) (pMulD b p z) (X * val z) := by
  have big' : (2 : ℝ) ^ 700 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have M0 : 0 < M := by linarith only [hM]
  have tp : 0 ≤ M / 2 ^ 870 := by positivity
  have tm := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100) (abs_nonneg (X * val z))
  by_cases c : 1 / 2 ^ 890 ≤ |X| ∧ 1 / 2 ^ 890 ≤ |val z| ∧ 1 / 2 ^ 890 ≤ |X * val z|
  · have := (Dw.mulD b hp fz (by norm_num) ⟨c.1, hX.trans (hM'.trans big')⟩ ⟨c.2.1, hY.trans (hM'.trans big')⟩ ⟨c.2.2, h2⟩).1
    exact Da.mono this (by linarith only [tp, tm])
  have hZ : |X * val z| ≤ M / 2 ^ 890 := by
    by_cases c1 : |X * val z| ≤ 1 / 2 ^ 890
    · exact c1.trans (by gcongr)
    rcases lt_or_ge |X| (1 / 2 ^ 890) with h | h
    · exact (P h.le hY).trans (le_of_eq (by ring))
    rcases lt_or_ge |val z| (1 / 2 ^ 890) with h' | h'
    · exact (P hX h'.le).trans (le_of_eq (by ring))
    exact absurd ⟨h, h', (not_le.1 c1).le⟩ c
  have x1 := heads hp
  have v1 : |val p.1 * val z| ≤ 9 / 8 * (M / 2 ^ 890) := by
    refine (P x1 (le_refl _)).trans ?_
    rw [show 33 / 32 * |X| * |val z| = 33 / 32 * |X * val z| by rw [abs_mul]; ring]; linarith only [hZ, abs_nonneg (X * val z)]
  obtain ⟨f1, e1, f2, e2⟩ := mulE_tiny b hp.fh fz hM hM' (by linarith only [x1, hX, M0]) (by linarith only [hY, M0]) (by linarith only [v1, M0])
  have m2 : |val p.2 * val z| ≤ 9 / 8 * (M / 2 ^ 890) / 2 ^ 50 := by
    refine (P hp.sh (le_refl _)).trans ?_
    rw [show |val p.1| / 2 ^ 50 * |val z| = |val p.1 * val z| / 2 ^ 50 by rw [abs_mul]; ring]; linarith only [v1]
  have t' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 100) := by norm_num
  have B : (2 : ℝ) ^ 700 ≤ 2 ^ 990 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f4, e4⟩ := pFm_wide b hp.fl fz f2 (M := M / 2 ^ 874) (m2.trans (by linarith only [M0])) e2 (by linarith only [hM', B, M0])
  have a4 := T e4 (T m2 e2)
  rw [sub_add_cancel] at a4
  exact (tiny_end f1 f4 hM hM' e1 (by linarith only [a4, t', hM]) hZ).mono (by linarith only [tm])

private theorem big100 : (2 : ℝ) ^ 100 * 2 ^ 100 ≤ 2 ^ 890 := by norm_num
private theorem big700 : (2 : ℝ) ^ 100 ≤ 2 ^ 700 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- `pMul_wide` for factors that are not large. -/
theorem pMul_any (b : Bool) (hp : Dw 0 p X) (hq : Dw 0 q Y) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 100) (hX : |X| ≤ M) (hY : |Y| ≤ M) :
    Da (2 / 2 ^ 100 * |X * Y| + M / 2 ^ 870) (pMul b p q) (X * Y) :=
  pMul_wide b hp hq hM (hM'.trans big700) hX hY ((P (hX.trans hM') (hY.trans hM')).trans big100)

/-- `pMulD_wide` for factors that are not large. -/
theorem pMulD_any (b : Bool) (hp : Dw 0 p X) (fz : Fin64 z) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 100) (hX : |X| ≤ M) (hY : |val z| ≤ M) :
    Da (2 / 2 ^ 100 * |X * val z| + M / 2 ^ 870) (pMulD b p z) (X * val z) :=
  pMulD_wide b hp fz hM (hM'.trans big700) hX hY ((P (hX.trans hM') (hY.trans hM')).trans big100)

/-- **A quotient**, of any size. -/
theorem pDivN_any (b : Bool) (hp : Dw 0 p X) (hq : Dw 0 q Y) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700) (y0 : 1 / 2 ^ 890 ≤ |Y|) (hY : |Y| ≤ M)
    (hZ : |X / Y| ≤ M) (hX : |X| ≤ 2 ^ 890) : Da (6 / 2 ^ 100 * |X / Y| + M / 2 ^ 870 / |Y|) (pDivN b p q) (X / Y) := by
  have big' : (2 : ℝ) ^ 700 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have M0 : 0 < M := by linarith only [hM]
  have Y0 : 0 < |Y| := lt_of_lt_of_le (by positivity) y0
  have tp : 0 ≤ M / 2 ^ 870 / |Y| := by positivity
  have tm := mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 2 ^ 100) (abs_nonneg (X / Y))
  by_cases c : 1 / 2 ^ 890 ≤ |X| ∧ 1 / 2 ^ 890 ≤ |X / Y|
  · have := (Dw.div b hp hq (by norm_num) (by norm_num) le_rfl le_rfl ⟨c.1, hX⟩ ⟨y0, hY.trans (hM'.trans big')⟩ ⟨c.2, hZ.trans (hM'.trans big')⟩).1
    exact Da.mono this (by linarith only [tp])
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = M / 2 ^ 890 := ⟨_, rfl⟩
  have eZ : |X / Y| * |Y| = |X| := by rw [abs_div, div_mul_cancel₀ _ Y0.ne']
  have hx : |X| ≤ μ := by
    rw [hμ]
    rcases lt_or_ge |X| (1 / 2 ^ 890) with h | h
    · exact h.le.trans (by gcongr)
    · have h' := (not_le.1 fun h' => c ⟨h, h'⟩).le
      rw [← eZ]; exact (mul_le_mul h' hY Y0.le (by positivity)).trans (le_of_eq (by ring))
  have μ0 : 1 / 2 ^ 890 ≤ μ := by rw [hμ]; gcongr
  have μp : 0 < μ := lt_of_lt_of_le (by positivity) μ0
  have μ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; exact hM'.trans big'
  have x1 := heads hp
  obtain ⟨y1, y2, -⟩ := Dw.head hq (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = |val q.1| := ⟨_, rfl⟩
  rw [← hw] at y1 y2
  have w0 : 0 < w := by linarith only [y2, Y0]
  have w2 : 1 / 2 ^ 891 ≤ w := by linarith only [y2, y0, w0, (by norm_num : (1 : ℝ) / 2 ^ 890 = 2 * (1 / 2 ^ 891))]
  have wM : w ≤ 33 / 32 * M := by linarith only [y1, hY, Y0]
  have hy : val q.1 ≠ 0 := abs_pos.1 (hw ▸ w0)
  -- `ν`, the size of the quotient
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ / w := ⟨_, rfl⟩
  have νw : ν * w = μ := by rw [hν, div_mul_cancel₀ _ w0.ne']
  have ν0 : 1 / 2 ^ 891 ≤ ν := by
    rw [hν, le_div_iff₀ w0, hμ]; linarith only [wM, M0]
  have νp : 0 < ν := lt_of_lt_of_le (by positivity) ν0
  have ν1 : ν ≤ 2 * M := by
    rw [hν, div_le_iff₀ w0, hμ]
    have := mul_le_mul_of_nonneg_left w2 (by linarith only [M0] : 0 ≤ 2 * M)
    linarith only [this, (by ring : 2 * M * (1 / 2 ^ 891) = M / 2 ^ 890)]
  have ti : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * ν := by linarith only [ν0, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 109 * (1 / 2 ^ 891))]
  have ti' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * μ := by linarith only [μ0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 109 * (1 / 2 ^ 890))]
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have B : (2 : ℝ) ^ 700 * 2 ^ 30 ≤ 2 ^ 990 := by norm_num
  have B' : (2 : ℝ) ^ 990 ≤ 2 ^ 995 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B'' : (2 : ℝ) ^ 995 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- the reciprocal
  obtain ⟨fo, vo⟩ := dq_one_ok
  have v1 : |1 / val q.1| = 1 / w := by rw [abs_div, abs_one, hw]
  have v2 : 1 / w ≤ 2 ^ 891 := by rw [div_le_iff₀ w0]; linarith only [w2, (by norm_num : (2 : ℝ) ^ 891 * (1 / 2 ^ 891) = 1)]
  have v3 : 1 / 2 ^ 701 ≤ 1 / w := one_div_le_one_div_of_le w0 (by linarith only [wM, hM', M0])
  obtain ⟨fi, ei⟩ := op_quo fo hq.fh hy (by rw [vo, v1]; exact v2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [vo] at ei
  have ai := T ei (le_refl |1 / val q.1|)
  rw [sub_add_cancel, v1] at ai
  replace ai : |val (d64 0x3ff0000000000000 / q.1)| ≤ 33 / 32 * (1 / w) := by
    linarith only [ai, v3, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 701))]
  -- the head
  have hx' : |val p.1| ≤ 33 / 32 * μ := by linarith only [x1, hx]
  have a1 := P hx' ai
  rw [show 33 / 32 * μ * (33 / 32 * (1 / w)) = 1089 / 1024 * ν by rw [hν]; ring] at a1
  obtain ⟨fQ, -, eQ⟩ := op_mul hp.fh fi (by linarith only [a1, ν1, hM', B, B', B'', M0])
  have a2 := T eQ (le_refl |val p.1 * val (d64 0x3ff0000000000000 / q.1)|)
  rw [sub_add_cancel] at a2
  have e0 : pDivN b p q = pF2 (p.1 * (d64 0x3ff0000000000000 / q.1)) ((pRes b (p.1 * (d64 0x3ff0000000000000 / q.1)) q.1 p.1 +
    pFm b (-(p.1 * (d64 0x3ff0000000000000 / q.1))) q.2 p.2) * (d64 0x3ff0000000000000 / q.1)) := rfl
  rw [e0]
  generalize d64 0x3ff0000000000000 / q.1 = i at ai fi a1 fQ eQ a2 ⊢
  generalize p.1 * i = Q at fQ eQ a2 ⊢
  have aQ : |val Q| ≤ 9 / 8 * ν := by linarith only [a2, a1, ti, νp]
  have aQy : |val Q * val q.1| ≤ 9 / 8 * μ := by
    refine (P aQ hw.ge).trans (le_of_eq ?_); rw [mul_assoc, νw]
  -- the residual
  have hR : Fin64 (pRes b Q q.1 p.1) ∧ |val (pRes b Q q.1 p.1)| ≤ 2 ^ 17 * μ := by
    cases b
    · -- `Q` up to `2M`, from the bound of the quotient
      have aQM : |val Q| ≤ 2 * M := by
        have h1 : |val p.1| * (1 / w) ≤ 17 / 16 * M := by
          rw [mul_one_div, div_le_iff₀ w0]
          have h2 := mul_le_mul_of_nonneg_right hZ Y0.le
          rw [eZ] at h2
          have h3 := mul_le_mul_of_nonneg_left y2 M0.le
          have h4 := mul_pos M0 w0
          linarith only [h2, h3, h4, x1]
        have h2 := P (le_refl |val p.1|) ai
        linarith only [a2, h1, h2, M0, hM, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 8)]
      obtain ⟨f1, e1, f2, e2⟩ := mulE_tiny false fQ hq.fh hM hM' aQM (by rw [← hw]; linarith only [wM, M0])
        (by linarith only [aQy, hμ, μp])
      have e1' : |val (Q * q.1)| ≤ 3 * μ := by rw [hμ]; linarith only [e1]
      have e2' : |val (mulE false Q q.1 (Q * q.1))| ≤ 2 ^ 16 * μ := by rw [hμ]; linarith only [e2]
      have big : (100 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 10) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have big2 : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have b1 := T hx' ((abs_neg _).trans_le e1')
      rw [← sub_eq_add_neg] at b1
      obtain ⟨f3, -, d3⟩ := op_sub hp.fh f1 (by linarith only [b1, μ1, big])
      have b2 := T d3 b1
      rw [sub_add_cancel] at b2
      have b3 := T b2 ((abs_neg _).trans_le e2')
      rw [← sub_eq_add_neg] at b3
      obtain ⟨f4, -, d4⟩ := op_sub f3 f2 (by linarith only [b3, b1, μ1, ti', μp, big2])
      have b4 := T d4 b3
      rw [sub_add_cancel] at b4
      exact ⟨f4, b4.trans (by linarith only [b3, b1, ti', μp])⟩
    · have b1 := T ((abs_neg _).trans_le aQy) hx'
      rw [← neg_mul, ← val_neg fQ] at b1
      obtain ⟨f, d⟩ := op_fma (neg_fin fQ) hq.fh hp.fh
        (by linarith only [b1, μ1, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 990), (by norm_num : (2 : ℝ) ^ 990 * 8 ≤ 2 ^ 1000)])
      have b2 := T d b1
      rw [sub_add_cancel] at b2
      exact ⟨f, b2.trans (by linarith only [b1, ti', μp])⟩
  obtain ⟨fR, aR⟩ := hR
  have g1 : |val (-Q) * val q.2| ≤ 2 * μ := by
    have := P aQ hq.sh
    rw [← hw, show 9 / 8 * ν * (w / 2 ^ 50) = 9 / 8 / 2 ^ 50 * (ν * w) by ring, νw] at this
    rw [val_neg fQ, neg_mul, abs_neg]; linarith only [this, μp]
  have g2 : |val p.2| ≤ 2 * μ := by linarith only [hp.sh, hx', μp]
  have one : (1 : ℝ) ≤ 2 ^ 980 := one_le_pow₀ (by norm_num)
  have B3 : (2 : ℝ) ^ 980 * 2 ^ 20 = 2 ^ 1000 := by norm_num
  obtain ⟨fW, dW⟩ := pFm_wide b (neg_fin fQ) hq.fl hp.fl g1 g2 (by linarith only [μ1, one, (by norm_num : (2 : ℝ) ^ 980 * 8 ≤ 2 ^ 990)])
  have aW := T dW (T g1 g2)
  rw [sub_add_cancel] at aW
  have aS := T aR aW
  obtain ⟨fS, -, dS⟩ := op_add fR fW (by linarith only [aS, ti', μ1, one, B3, μp])
  have aS' := T dS aS
  rw [sub_add_cancel] at aS'
  replace aS' : |val (pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2)| ≤ 33 / 32 * 2 ^ 17 * μ := by linarith only [aS', aS, ti', μp]
  generalize pRes b Q q.1 p.1 + pFm b (-Q) q.2 p.2 = S at fS aS' ⊢
  have aL := P aS' ai
  rw [show 33 / 32 * 2 ^ 17 * μ * (33 / 32 * (1 / w)) = 1089 / 1024 * 2 ^ 17 * ν by rw [hν]; ring] at aL
  obtain ⟨fL, -, dL⟩ := op_mul fS fi (by linarith only [aL, ν1, hM', B, B', B'', M0, νp])
  have aL' := T dL aL
  rw [sub_add_cancel] at aL'
  replace aL' : |val (S * i)| ≤ 2 ^ 18 * ν := by linarith only [aL', aL, ti, νp]
  obtain ⟨h1, h2, h3, h4⟩ := f2_any fQ fL (by linarith only [aQ, ν1, hM', B, B', M0]) (by linarith only [aL', ν1, hM', B, B', M0])
  refine ⟨h1, h2, by linarith only [h3, abs_nonneg (val (pF2 Q (S * i)).1)], ?_⟩
  have aZ : |X / Y| ≤ 33 / 32 * ν := by
    rw [abs_div, div_le_iff₀ Y0]
    have := mul_le_mul_of_nonneg_left y1 νp.le
    rw [νw] at this
    linarith only [this, hx, mul_pos νp Y0]
  have en := T h4 (T (T aQ aL') ((abs_neg _).trans_le aZ))
  rw [show val (pF2 Q (S * i)).1 + val (pF2 Q (S * i)).2 - (val Q + val (S * i)) + (val Q + val (S * i) + -(X / Y)) =
    val (pF2 Q (S * i)).1 + val (pF2 Q (S * i)).2 - X / Y by ring] at en
  have eν : 2 ^ 19 * ν ≤ M / 2 ^ 870 / |Y| := by
    rw [le_div_iff₀ Y0]
    have := mul_le_mul_of_nonneg_left y2 νp.le
    rw [show ν * ((1 + 1 / 2 ^ 49) * w) = (1 + 1 / 2 ^ 49) * (ν * w) by ring, νw, hμ] at this
    linarith only [this, M0]
  linarith only [en, eν, aL', tm, νp]

end Mathri.Special.BetaincReg.F64
