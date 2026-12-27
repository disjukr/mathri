/-
The results of the FMA-free binary64 powers that are past the range, or next to `1`, in any rounding mode:
a product of two constants rounds as every value from `2^1024` up (`ovf_round`) or below every subnormal
(`unf_round`), `1 ± 2^-1022` as a value next to `1` (`next_round`), and `±∞`, `±0` are close to them
(`close_inf`, `close_zero`). The kernel gives `y·log2 x` past `±1080` where its `th` is past `±1100`
(`sure_th`).
-/
module

public import Mathri.Pow.F64.AnyMode.Spec
public import Mathri.F64.Result
import Mathri.F64.CellSigned
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2200

/-- `2^1023`, `2^-1022` and their negatives, and `-0`. -/
def wHuge (neg : Bool) : Nat := if neg then 0xffe0000000000000 else 0x7fe0000000000000
def wMin (neg : Bool) : Nat := if neg then 0x8010000000000000 else 0x0010000000000000

/-- `v`, negated if `neg`. -/
def sg (neg : Bool) (v : ℝ) : ℝ := if neg then -v else v

private theorem huge_val (neg : Bool) : Fin64 (d64 (wHuge neg)) ∧ val (d64 (wHuge neg)) = sg neg (2 ^ 1023) := by
  cases neg
  · have := of_decodes (w := 0x7fe0000000000000) (q := 2 ^ 1023) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by simp [sg])⟩
  · have := of_decodes (w := 0xffe0000000000000) (q := -2 ^ 1023) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by simp [sg])⟩

private theorem min_val (neg : Bool) : Fin64 (d64 (wMin neg)) ∧ val (d64 (wMin neg)) = sg neg (1 / 2 ^ 1022) := by
  cases neg
  · have := of_decodes (w := 0x0010000000000000) (q := 1 / 2 ^ 1022) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by simp [sg])⟩
  · have := of_decodes (w := 0x8010000000000000) (q := -(1 / 2 ^ 1022)) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by simp [sg])⟩

/-- **Past the range**: `±2^1023·2^1023` in the mode is every value from `2^1024` up, rounded. -/
theorem ovf_round (m : Mode) (neg : Bool) {V : ℝ} (hV : 2 ^ 1024 ≤ V) :
    IsRound m (sg neg V) (ExecFloat.Binary.mul (d64 (wHuge neg)) (d64 (wHuge false)) m) := by
  have g : OnGrid ((2 : ℝ) ^ 1024) := by
    rw [show (2 : ℝ) ^ 1024 = ((1 : ℤ) : ℝ) * 2 ^ (1024 : ℤ) by norm_num]
    exact onGrid_of_int 1 1024 (by norm_num) (by norm_num)
  have max1 : maxR < 2 ^ 1024 := by rw [maxR, posMax_eq]; norm_num
  have mono := Model.roundAt_mono fmt hV m
  rw [roundAtM_of_onGrid m g] at mono
  have monon := Model.roundAt_mono fmt (neg_le_neg hV) m
  rw [roundAtM_of_onGrid m (onGrid_neg g)] at monon
  have p : (0 : ℝ) < 2 ^ 1024 := by positivity
  cases neg
  · simp only [sg, Bool.false_eq_true, ite_false]
    have a : 0 < Model.roundAt fmt V m := p.trans_le mono
    unfold IsRound
    rw [ite_eq_right (by rw [abs_of_pos a]; linarith only [mono, max1]), ite_eq_left a]
    split_ifs with hm
    · have e : ExecFloat.Binary.mul (d64 (wHuge false)) (d64 (wHuge false)) m =
          d64 0x7fefffffffffffff := by
        rcases hm with rfl | rfl <;> float_decide [d64, wHuge]
      have o := of_decodes (w := 0x7fefffffffffffff) (q := (2 ^ 53 - 1) * 2 ^ 971) (by decide +kernel)
      rw [e]
      exact ⟨o.1, o.2.trans (by rw [maxR, posMax_eq]; norm_num)⟩
    · cases m <;> first | exact (hm (by decide)).elim | float_decide [d64, wHuge, pinf]
  · simp only [sg, ite_true]
    have a : Model.roundAt fmt (-V) m < 0 := monon.trans_lt (neg_neg_of_pos p)
    unfold IsRound
    rw [ite_eq_right (by rw [abs_of_neg a]; linarith only [monon, max1]), ite_eq_right (not_lt.2 a.le)]
    split_ifs with hm
    · have e : ExecFloat.Binary.mul (d64 (wHuge true)) (d64 (wHuge false)) m =
          d64 0xffefffffffffffff := by
        rcases hm with rfl | rfl <;> float_decide [d64, wHuge]
      have o := of_decodes (w := 0xffefffffffffffff) (q := -((2 ^ 53 - 1) * 2 ^ 971)) (by decide +kernel)
      rw [e]
      exact ⟨o.1, o.2.trans (by rw [maxR, posMax_eq]; norm_num)⟩
    · cases m <;> first | exact (hm (by decide)).elim | float_decide [d64, wHuge, ninf]

private theorem g54_zero : g54 0 = 0 ∧ g54 1 = 2 ^ (-1075 : ℤ) := by
  constructor <;> unfold g54 <;> norm_num

/-- **Below every subnormal**: `±2^-1022·2^-1022` in the mode is every value of `(0, 2^-1076]`, rounded. -/
theorem unf_round (m : Mode) (neg : Bool) {V : ℝ} (h0 : 0 < V) (hV : V ≤ 2 ^ (-1076 : ℤ)) :
    IsRound m (sg neg V) (ExecFloat.Binary.mul (d64 (wMin neg)) (d64 (wMin false)) m) := by
  obtain ⟨fa, va⟩ := min_val neg
  obtain ⟨fb, vb⟩ := min_val false
  have e : val (d64 (wMin neg)) * val (d64 (wMin false)) = sg neg (1 / 2 ^ 2044) := by
    rw [va, vb]; cases neg <;> norm_num [sg]
  have ab : ∀ {a : ℝ}, 0 < a → |sg neg a| = a := fun h => by cases neg <;> simp [sg, abs_of_pos h]
  have q : (0 : ℝ) < 1 / 2 ^ 2044 := by positivity
  have small : (1 : ℝ) / 2 ^ 2044 < 2 ^ (-1075 : ℤ) := by
    rw [zpow_neg, show (1075 : ℤ) = ((1075 : ℕ) : ℤ) from rfl, zpow_natCast, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  have big : |val (d64 (wMin neg)) * val (d64 (wMin false))| ≤ 2 ^ (1023 : ℤ) := by
    rw [e, ab q]
    exact (small.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) < 1023))).le
  obtain ⟨f, v⟩ := mulM_spec m fa fb big
  rw [e] at v
  have V1 : V < 2 ^ (-1075 : ℤ) := hV.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have sgn : sg neg (1 / 2 ^ 2044) < 0 ↔ sg neg V < 0 := by
    cases neg
    · simp only [sg, Bool.false_eq_true, ite_false]
      exact iff_of_false (not_lt.2 q.le) (not_lt.2 h0.le)
    · simp only [sg, ite_true]
      exact iff_of_true (neg_neg_of_pos q) (neg_neg_of_pos h0)
  have cell := roundAt_eq_of_cell_signed m 0 sgn (by rw [g54_zero.1, ab q]; exact q)
    (by rw [show (0 : ℕ) + 1 = 1 from rfl, g54_zero.2, ab q]; exact small)
    (b := sg neg V) (by rw [g54_zero.1, ab h0]; exact h0)
    (by rw [show (0 : ℕ) + 1 = 1 from rfl, g54_zero.2, ab h0]; exact V1)
  rw [cell] at v
  have sb : signBit (ExecFloat.Binary.mul (d64 (wMin neg)) (d64 (wMin false)) m) = neg := by
    cases m <;> cases neg <;> float_decide [signBit, d64, wMin]
  unfold IsRound
  have mx := abs_val_le_max f
  rw [v] at mx
  rw [ite_eq_left (show |Model.roundAt fmt (sg neg V) m| ≤ maxR from mx)]
  refine ⟨f, v, fun _ => ?_⟩
  rw [sb]
  cases neg
  · simp only [sg, Bool.false_eq_true, false_iff, ite_false]; exact not_lt.2 h0.le
  · simp only [sg, ite_true, true_iff]; exact neg_neg_of_pos h0

/-- **Next to `1`**: `1 + 2^-1022` (`up`) or `1 - 2^-1022` in the mode is every value of `(1, 1 + 2^-55)`, or of
`(1 - 2^-55, 1)`, rounded. -/
theorem next_round (m : Mode) (up : Bool) {V : ℝ}
    (hu : up = true → 1 < V ∧ V < 1 + 1 / 2 ^ 55) (hd : up = false → 1 - 1 / 2 ^ 55 < V ∧ V < 1) :
    IsRound m V (ExecFloat.Binary.add (d64 0x3ff0000000000000) (d64 (wMin (!up))) m) := by
  have o := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have v1 : val (d64 0x3ff0000000000000) = 1 := by unfold d64; rw [o.2]; norm_num
  obtain ⟨ft, vt⟩ := min_val (!up)
  have t : (0 : ℝ) < 1 / 2 ^ 1022 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1022 < 1 / 2 ^ 55 :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  have t2 : (1 : ℝ) / 2 ^ 55 < 1 / 2 ^ 54 := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 55 < 1 / 2 ^ 53 := by norm_num
  have t4 : (1 : ℝ) / 2 ^ 54 ≤ 1 := by norm_num
  have big : |val (d64 0x3ff0000000000000) + val (d64 (wMin (!up)))| ≤ 2 ^ (1023 : ℤ) := by
    have two : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
      rwa [zpow_one] at this
    refine le_trans ((abs_add_le _ _).trans ?_) two
    have : |val (d64 (wMin (!up)))| = 1 / 2 ^ 1022 := by
      rw [vt]; cases up <;> simp only [sg, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
        ite_false, abs_neg, abs_of_pos t]
    rw [v1, abs_one, this]
    linarith only [t1, t2, t4]
  obtain ⟨f, v⟩ := addM_spec m o.1 ft big
  change Fin64 (ExecFloat.Binary.add (d64 0x3ff0000000000000) (d64 (wMin (!up))) m) at f
  change val (ExecFloat.Binary.add (d64 0x3ff0000000000000) (d64 (wMin (!up))) m) = _ at v
  rw [show val (d64 0x3ff0000000000000) = 1 from v1, vt] at v
  cases up
  · obtain ⟨a, b⟩ := hd rfl
    have n1 : g54 (1023 * 2 ^ 53 - 1) = 1 - 1 / 2 ^ 54 := by
      unfold g54
      rw [ite_eq_right (by norm_num),
        show (1023 * 2 ^ 53 - 1) % 2 ^ 53 = 2 ^ 53 - 1 by norm_num,
        show (1023 * 2 ^ 53 - 1) / 2 ^ 53 = 1022 by norm_num,
        show (((1022 : ℕ) : ℤ) - 1076) = -54 by norm_num]
      norm_num
    have n2 : g54 (1023 * 2 ^ 53 - 1 + 1) = 1 := by
      unfold g54
      rw [ite_eq_right (by norm_num),
        show (1023 * 2 ^ 53 - 1 + 1) % 2 ^ 53 = 0 by norm_num,
        show (1023 * 2 ^ 53 - 1 + 1) / 2 ^ 53 = 1023 by norm_num,
        show (((1023 : ℕ) : ℤ) - 1076) = -53 by norm_num]
      norm_num
    have V0 : 0 < V := by linarith only [a, t2, t4]
    have z0 : (0 : ℝ) < 1 - 1 / 2 ^ 1022 := by linarith only [t1, t2, t4]
    have ev : (1 : ℝ) + sg (!false) (1 / 2 ^ 1022) = 1 - 1 / 2 ^ 1022 := by
      simp only [sg, Bool.not_false, ite_true]; ring
    rw [ev] at v
    refine isRound_of_cell m (n := 1023 * 2 ^ 53 - 1) (by norm_num) f v
      (iff_of_false (not_lt.2 z0.le) (not_lt.2 V0.le)) ?_ ?_ ?_ ?_
    · rw [n1, abs_of_pos z0]; linarith only [t1, t2]
    · rw [n2, abs_of_pos z0]; linarith only [t]
    · rw [n1, abs_of_pos V0]; linarith only [a, t2]
    · rw [n2, abs_of_pos V0]; exact b
  · obtain ⟨a, b⟩ := hu rfl
    have n1 : g54 (1023 * 2 ^ 53) = 1 := by
      unfold g54
      rw [ite_eq_right (by norm_num), show (1023 * 2 ^ 53) % 2 ^ 53 = 0 by norm_num,
        show (1023 * 2 ^ 53) / 2 ^ 53 = 1023 by norm_num,
        show (((1023 : ℕ) : ℤ) - 1076) = -53 by norm_num]
      norm_num
    have n2 : g54 (1023 * 2 ^ 53 + 1) = 1 + 1 / 2 ^ 53 := by
      unfold g54
      rw [ite_eq_right (by norm_num), show (1023 * 2 ^ 53 + 1) % 2 ^ 53 = 1 by norm_num,
        show (1023 * 2 ^ 53 + 1) / 2 ^ 53 = 1023 by norm_num,
        show (((1023 : ℕ) : ℤ) - 1076) = -53 by norm_num]
      norm_num
    have V0 : 0 < V := by linarith only [a]
    have z0 : (0 : ℝ) < 1 + 1 / 2 ^ 1022 := by linarith only [t]
    have ev : (1 : ℝ) + sg (!true) (1 / 2 ^ 1022) = 1 + 1 / 2 ^ 1022 := by
      simp only [sg, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ev] at v
    refine isRound_of_cell m (n := 1023 * 2 ^ 53) (by norm_num) f v
      (iff_of_false (not_lt.2 z0.le) (not_lt.2 V0.le)) ?_ ?_ ?_ ?_
    · rw [n1, abs_of_pos z0]; linarith only [t]
    · rw [n2, abs_of_pos z0]; linarith only [t1, t3]
    · rw [n1, abs_of_pos V0]; exact a
    · rw [n2, abs_of_pos V0]; linarith only [b, t3]

/-! ## Within `2^p` ulp -/

/-- `±∞` is close to every value from `2^1024` up. -/
theorem close_inf (neg : Bool) (p : ℤ) {V : ℝ} (hV : 2 ^ 1024 ≤ V) :
    Close64 (d64 (if neg then 0xfff0000000000000 else 0x7ff0000000000000)) (sg neg V) p := by
  have P : (0 : ℝ) < 2 ^ 1024 := by positivity
  have V0 : 0 < V := P.trans_le hV
  have u : 0 ≤ ulp (sg neg V) := by
    obtain ⟨k, -, hk, -⟩ := ulp_spec (sg neg V)
    exact hk ▸ (zpow_pos (by norm_num) k).le
  refine .inr ⟨?_, ?_⟩
  · unfold infOf64 d64
    cases neg
    · simp only [sg, Bool.false_eq_true, ite_false, ite_eq_right (not_lt.2 V0.le)]
    · simp only [sg, ite_true, ite_eq_left (neg_neg_of_pos V0)]
  · have a : |sg neg V| = V := by cases neg <;> simp [sg, abs_of_pos V0]
    have m : max64 < 2 ^ 1024 := by rw [max64_def]; norm_num
    rw [a]
    exact m.trans_le (hV.trans (le_add_of_nonneg_right (mul_nonneg (zpow_nonneg (by norm_num) _) u)))

/-- `±0` is close to every value below the subnormals. -/
theorem close_zero (neg : Bool) {p : ℤ} (hp : 0 ≤ p) {V : ℝ} (h0 : 0 < V) (hV : V ≤ 2 ^ (-1076 : ℤ)) :
    Close64 (d64 (if neg then 0x8000000000000000 else 0)) (sg neg V) p := by
  have z : Fin64 (d64 (if neg then 0x8000000000000000 else 0)) ∧
      val (d64 (if neg then 0x8000000000000000 else 0)) = 0 := by
    cases neg
    · have := of_decodes (w := 0) (q := 0) (by decide +kernel)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    · have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
  have u : (2 : ℝ) ^ (-1074 : ℤ) ≤ ulp (sg neg V) := by
    obtain ⟨c, hc, hu, -, -⟩ := ulp_spec (sg neg V)
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  have a : |sg neg V| = V := by cases neg <;> simp [sg, abs_of_pos h0]
  have q : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have s : V ≤ 2 ^ (-1074 : ℤ) := hV.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine .inl ⟨z.1, ?_⟩
  rw [z.2, zero_sub, abs_neg, a]
  exact (s.trans u).trans (le_mul_of_one_le_left (q.le.trans u) (one_le_zpow₀ (by norm_num) hp))

/-- **A sure overflow or underflow**, of the sign `neg`: the product of two constants in the mode. -/
theorem sure_round (m : Mode) (neg : Bool) {up : Bool} {X : ℝ} (hu : up = true → 1076 ≤ X)
    (hd : up = false → X ≤ -1076) :
    IsRound m (sg neg ((2 : ℝ) ^ X)) (ExecFloat.Binary.mul (d64 (if up then wHuge neg else wMin neg))
      (d64 (if up then wHuge false else wMin false)) m) := by
  cases up
  · refine unf_round m neg (Mathri.Real.two_rpow_pos X) ?_
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith only [hd rfl])
  · refine ovf_round m neg ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith only [hu rfl])

/-- The same within `2^p` ulp: `±∞` or `±0`. -/
theorem sure_close (neg : Bool) {up : Bool} {p : ℤ} (hp : 0 ≤ p) {X : ℝ} (hu : up = true → 1076 ≤ X)
    (hd : up = false → X ≤ -1076) :
    Close64 (d64 (if up then (if neg then 0xfff0000000000000 else 0x7ff0000000000000)
      else (if neg then 0x8000000000000000 else 0))) (sg neg ((2 : ℝ) ^ X)) p := by
  cases up
  · refine close_zero neg hp (Mathri.Real.two_rpow_pos X) ?_
    rw [← Mathri.Real.two_rpow_int]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith only [hd rfl])
  · refine close_inf neg p ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith only [hu rfl])

/-! ## A sure overflow or underflow of the kernel -/

/-- `1100`. -/
def wSure : Nat := 0x4091300000000000

/-- `th` of the kernel past `±1100`: `y·log2 x` is past `±1080`, with the sign of `th`. -/
theorem sure_th (md : Mode) {y r s0 ll : Binary64} {L : ℝ} (H : InLm L r s0 ll) (fy : Fin64 y)
    (y2 : |val y| ≤ 2 ^ 64)
    (hs : wSure ≤ ExecFloat.Binary.toNatBits (kTh md y r s0) % 2 ^ 63) :
    (ExecFloat.Binary.toNatBits (kTh md y r s0) < 2 ^ 63 → 1080 ≤ val y * L) ∧
      (¬ ExecFloat.Binary.toNatBits (kTh md y r s0) < 2 ^ 63 → val y * L ≤ -1080) := by
  obtain ⟨fsh, -, -, -, s2, lle, lerr, sqle, -⟩ := log_spec md false H
  have a0 := abs_nonneg (val y)
  have ash : |val y * val (lSh md r s0)| ≤ 2 ^ 75 := by
    rw [abs_mul]
    exact (mul_le_mul y2 s2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fth, eth⟩ := mulM_err md fy fsh (ash.trans (by norm_num))
  change Fin64 (kTh md y r s0) at fth
  change |val (kTh md y r s0) - _| ≤ _ at eth
  have eth' : |val (kTh md y r s0) - val y * val (lSh md r s0)| ≤
      1 / 4503599627370496 * |val y * val (lSh md r s0)| + 1 / 2 ^ 1060 :=
    eth.trans (add_le_add (le_of_eq (by rw [u]; norm_num)) (by rw [η]; norm_num))
  have big : 1100 ≤ |val (kTh md y r s0)| := by
    have w := word_cmp fth (c := wSure) (by norm_num [wSure])
    have e : wordAbs wSure = 1100 := by unfold wordAbs wSure; norm_num
    rw [e] at w
    rcases Nat.lt_or_eq_of_le hs with h | h
    · exact (w.2.2 h).le
    · exact (w.2.1 h.symm).ge
  have sh0 := abs_nonneg (val (lSh md r s0))
  have diff : |L - val (lSh md r s0)| ≤ |val (lSh md r s0)| / 64 := by
    have lo7 := lle
    have sq : val r ^ 2 ≤ |val (lSh md r s0)| / 50 := by
      linarith only [sqle, lo7, sh0]
    have le : |val (lSh md r s0) + val (lLo md false r s0 ll) - L| ≤ |val (lSh md r s0)| / 2 ^ 40 := by
      simp only [Bool.false_eq_true, ite_false] at lerr
      have := sq_nonneg (val r)
      linarith only [lerr, sq, this, sh0]
    have t := abs_sub_le L (val (lSh md r s0) + val (lLo md false r s0 ll)) (val (lSh md r s0))
    rw [add_sub_cancel_left, abs_sub_comm L (val (lSh md r s0) + _)] at t
    linarith only [t, le, lo7, sh0]
  set th := val (kTh md y r s0) with hth
  set P := val y * val (lSh md r s0) with hP
  have eP : |val y * L - P| ≤ |P| / 64 := by
    have : val y * L - P = val y * (L - val (lSh md r s0)) := by rw [hP]; ring
    rw [this, hP, abs_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left diff a0
  have tiny : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 := by
    have : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 1 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this]
  have P1 : 1098 ≤ |P| := by
    have c := abs_sub_abs_le_abs_sub th P
    have c2 : |P| ≤ 2 ^ 75 := ash
    by_contra g
    push Not at g
    linarith only [c, eth', big, tiny, g]
  have sgnP : 0 ≤ th → 0 < P := fun h => by
    rw [abs_of_nonneg h] at big
    have := (abs_le.1 eth').2
    by_contra g
    rw [abs_of_nonpos (not_lt.1 g)] at this P1
    linarith only [this, big, tiny, P1, not_lt.1 g]
  have sgnN : th < 0 → P < 0 := fun h => by
    rw [abs_of_neg h] at big
    have := (abs_le.1 eth').1
    by_contra g
    rw [abs_of_nonneg (not_lt.1 g)] at this P1
    linarith only [this, big, tiny, P1, not_lt.1 g]
  have W := val_word_sign _ fth
  obtain ⟨q1, q2⟩ := abs_le.1 eP
  constructor
  · intro h
    have P0 := sgnP (W.1 h)
    rw [abs_of_pos P0] at P1 q1
    linarith only [P1, q1]
  · intro h
    have le : th ≤ 0 := W.2.1 (not_lt.1 h)
    have lt : th < 0 := by
      rcases lt_or_eq_of_le le with h' | h'
      · exact h'
      · rw [h', abs_zero] at big; norm_num at big
    have P0 := sgnN lt
    rw [abs_of_neg P0] at P1 q2
    linarith only [P1, q2]

end Mathri.Pow.F64.AnyMode.NoFma
