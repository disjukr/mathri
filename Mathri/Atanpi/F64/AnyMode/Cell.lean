/-
The ends of the range of the binary64 `atanpi` and `atan2pi` in the directed modes, where no
double-double decides:

* `iv_round_eq`: two reals with no grid point between them round alike in a directed mode;
* `iv_far`: next to `±1/2` and `±1`, the sum of that and `±2^-1074` in the mode;
* `iv_gap`: `|x|/π` is no closer than `2^-110·|x|` to a binary64 (from `Mathri.Pi.pi_int_far`);
* `iv_tiny`: for `|x| < 2^-500` the word of `|x|/π` toward zero, computed on integers, lies below
  `v ≈ |x|/π` with no binary64 between.
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.ModeOut
public import Mathri.F64.Word
public import Mathri.Atanpi.F64.LinTiny
import Mathri.Atanpi.F64.TinyCell
import Mathri.Atanpi.F64.TinySpec
import Mathri.Pi.F64.AnyMode.Far
import Mathri.F64.Interval
import Mathri.F64.EndsS
import Mathri.F64.Sign
import Mathri.F64.Ovf
import Mathri.F64.Special
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The directed modes of C. -/
abbrev IvDir (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

private theorem iv_floor {z w : ℝ} (gap : ∀ g, OnGrid g → min z w ≤ g → g ≤ max z w → False) :
    Model.roundAt fmt z .down ≤ Model.roundAt fmt w .down := by
  have P := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z
  have Q := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w
  have lt : Model.roundAt fmt z .down < min z w := by
    by_contra h
    exact gap _ ((onGrid_iff _).1 P.1) (not_lt.1 h) (le_trans P.2.1 (le_max_left _ _))
  exact Q.2.2 _ P.1 (lt.le.trans (min_le_right _ _))

private theorem iv_ceil {z w : ℝ} (gap : ∀ g, OnGrid g → min z w ≤ g → g ≤ max z w → False) :
    Model.roundAt fmt z .up ≤ Model.roundAt fmt w .up := by
  have P := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z
  have Q := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) w
  have lt : max z w < Model.roundAt fmt w .up := by
    by_contra h
    exact gap _ ((onGrid_iff _).1 Q.1) (le_trans (min_le_right _ _) Q.2.1) (not_lt.1 h)
  exact P.2.2 _ Q.1 ((le_max_left _ _).trans lt.le)

/-- **No grid point between `z` and `w`**: they round alike in a directed mode. -/
theorem iv_round_eq {m : Mode} (hm : IvDir m) {z w : ℝ}
    (gap : ∀ g, OnGrid g → min z w ≤ g → g ≤ max z w → False) :
    Model.roundAt fmt z m = Model.roundAt fmt w m := by
  have gap' : ∀ g, OnGrid g → min w z ≤ g → g ≤ max w z → False := fun g a b c => by
    rw [min_comm] at b; rw [max_comm] at c; exact gap g a b c
  have dn : Model.roundAt fmt z .down = Model.roundAt fmt w .down :=
    le_antisymm (iv_floor gap) (iv_floor gap')
  have up : Model.roundAt fmt z .up = Model.roundAt fmt w .up :=
    le_antisymm (iv_ceil gap) (iv_ceil gap')
  rcases hm with rfl | rfl | rfl
  · exact dn
  · exact up
  have z0 : OnGrid 0 := onGrid_zero
  have rz : ∀ x : ℝ, 0 ≤ x → Model.roundAt fmt x .towardZero = Model.roundAt fmt x .down :=
    fun x hx => by
      rw [Model.roundAt_of_nonneg fmt (by decide) (by decide) hx]
      rfl
  have rzn : ∀ x : ℝ, x ≤ 0 → Model.roundAt fmt x .towardZero = Model.roundAt fmt x .up := by
    intro x hx
    have a := Model.roundAt_neg fmt (-x) .towardZero
    have b := Model.roundAt_neg fmt (-x) .down
    rw [neg_neg] at a b
    rw [a, show (Model.IEEERoundingMode.towardZero).negate = .towardZero from rfl,
      rz (-x) (neg_nonneg.2 hx)]
    rw [show Model.roundAt fmt x .up = -Model.roundAt fmt (-x) .down by
      have c := Model.roundAt_neg fmt (-x) .up
      rw [neg_neg] at c
      exact c]
  by_cases hz : 0 ≤ z
  · have hw : 0 ≤ w := by
      by_contra h
      exact gap 0 z0 ((min_le_right _ _).trans (le_of_not_ge h)) (hz.trans (le_max_left _ _))
    rw [rz z hz, rz w hw, dn]
  · have hz' : z ≤ 0 := le_of_not_ge hz
    have hw : w ≤ 0 := by
      by_contra h
      exact gap 0 z0 ((min_le_left _ _).trans hz') ((le_of_not_ge h).trans (le_max_right _ _))
    rw [rzn z hz', rzn w hw, up]

/-- `v` rounded in the mode, as `IsRound`, for a `v` that does not round to zero. -/
theorem iv_isRound {m : Mode} {v : ℝ} {y : Binary64} (fy : Fin64 y)
    (vy : val y = Model.roundAt fmt v m) (h0 : Model.roundAt fmt v m ≠ 0) : IsRound m v y := by
  have big : |Model.roundAt fmt v m| ≤ maxR := by
    rw [← vy]; exact abs_val_le_max fy
  unfold IsRound
  rw [ite_eq_left big]
  exact ⟨fy, vy, fun h => absurd h h0⟩

/-! ## Next to `±1/2` and `±1` -/

private theorem iv_one : Fin64 (ExecFloat.Binary.ofNatBits 1 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 1 : Binary64) = 1 / 2 ^ 1074 := by
  obtain ⟨f, v⟩ := val_sub_word (n := 1) (by norm_num)
  refine ⟨f, ?_⟩
  rw [v, Nat.cast_one, one_mul]
  norm_num

/-- **Next to a large grid point**: `add(h0, τ·2^-1074)` is `h0 + τ·δ` rounded in the mode, for
`h0 = k·2^-54` with `1/2 ≤ |h0| ≤ 1`, `τ = ±1` and `0 < δ ≤ 2^-60`. -/
theorem iv_far {m : Mode} (hm : IvDir m) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    {τ δ : ℝ} {k : ℤ} (ha : val a = k * 2 ^ (-54 : ℤ)) (h0 : 1 / 2 ≤ |val a|)
    (h1 : |val a| ≤ 1) (hτ : τ = 1 ∨ τ = -1) (hb : val b = τ * (1 / 2 ^ 1074)) (d0 : 0 < δ)
    (d1 : δ ≤ 1 / 2 ^ 60) :
    IsRound m (val a + τ * δ) (ExecFloat.Binary.add a b m) := by
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have at1 : |τ| = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have eta : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 60 := by norm_num
  have sm : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 60 → ∀ g, OnGrid g → 1 / 4 ≤ |g| →
      |g - val a| ≤ t → g = val a := by
    intro t _ t1 g gg g4 gd
    obtain ⟨n, hn⟩ := exists_int_of_le gg (-2) (by
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; exact g4)
    rw [show (-2 : ℤ) - 52 = -54 by norm_num] at hn
    have e : g - val a = ((n - k : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by rw [hn, ha]; push_cast; ring
    have p : (0 : ℝ) < 2 ^ (-54 : ℤ) := two_zpow_pos _
    by_contra c
    have nk : n - k ≠ 0 := fun h => c (by
      rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at e; exact e)
    have one : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs nk
    have := mul_le_mul_of_nonneg_right one p.le
    rw [one_mul] at this
    rw [e, abs_mul, abs_of_pos p] at gd
    have q : (1 : ℝ) / 2 ^ 60 < 2 ^ (-54 : ℤ) := by norm_num
    exact absurd (this.trans (gd.trans t1)) (not_le.2 q)
  have r : |val a + val b| ≤ 2 ^ (1023 : ℤ) := by
    refine (abs_add_le _ _).trans (le_trans ?_ big)
    rw [hb, abs_mul, at1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 1074)]
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by norm_num
    linarith only [h1, this]
  obtain ⟨f, v⟩ := addM_spec m fa fb r
  have same : Model.roundAt fmt (val a + val b) m = Model.roundAt fmt (val a + τ * δ) m := by
    refine iv_round_eq hm fun g gg lo hi => ?_
    rw [hb] at lo hi
    have e0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
    have near : |g - val a| ≤ 1 / 2 ^ 60 ∧ g ≠ val a := by
      rcases hτ with h | h
      · rw [h, one_mul, one_mul] at lo hi
        have l :=
          (lt_min (lt_add_of_pos_right (val a) e0) (lt_add_of_pos_right (val a) d0)).trans_le
          lo
        have u := hi.trans (max_le (add_le_add le_rfl eta) (add_le_add le_rfl d1))
        refine ⟨?_, l.ne'⟩
        rw [abs_of_pos (sub_pos.2 l)]; linarith only [u]
      · rw [h, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at lo hi
        have u := hi.trans_lt (max_lt (sub_lt_self (val a) e0) (sub_lt_self (val a) d0))
        have l := (le_min (sub_le_sub_left eta (val a)) (sub_le_sub_left d1 (val a))).trans lo
        refine ⟨?_, u.ne⟩
        rw [abs_of_neg (sub_neg.2 u)]; linarith only [l]
    have g4 : 1 / 4 ≤ |g| := by
      have t := abs_sub_abs_le_abs_sub (val a) g
      rw [abs_sub_comm] at t
      have q : (1 : ℝ) / 2 ^ 60 ≤ 1 / 4 := by norm_num
      linarith only [t, near.1, h0, q]
    exact near.2 (sm _ (by positivity) le_rfl g gg g4 near.1)
  rw [same] at v
  refine iv_isRound f v fun z => ?_
  have e := roundAtM_err m (val a + τ * δ)
  rw [z, zero_sub, abs_neg] at e
  have low : 1 / 4 ≤ |val a + τ * δ| := by
    have t := abs_sub_abs_le_abs_sub (val a) (-(τ * δ))
    rw [abs_neg, sub_neg_eq_add, abs_mul, at1, one_mul, abs_of_pos d0] at t
    have q : (1 : ℝ) / 2 ^ 60 ≤ 1 / 4 := by norm_num
    linarith only [t, h0, d1, q]
  have u1 : 2 * u ≤ 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have eta2 : 2 * η ≤ 1 / 2 ^ 100 := by unfold η; norm_num
  have up : |val a + τ * δ| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, at1, one_mul, abs_of_pos d0]
    have q : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    linarith only [h1, d1, q]
  have m1 := mul_le_mul u1 up (abs_nonneg _) (by positivity)
  have s : (1 : ℝ) / 2 ^ 52 * 2 + 1 / 2 ^ 100 < 1 / 4 := by norm_num
  exact absurd (low.trans (e.trans (add_le_add m1 eta2))) (not_le.2 s)

/-! ## The tiny arm -/

/-- **`|x|/π` stays away from the binary64 values**: by `2^-110·|x|` after scaling by `π`. -/
theorem iv_gap {X g : ℝ} {N e : ℤ} (hX : X = N * 2 ^ e) (N0 : 1 ≤ N) (N1 : N < 2 ^ 54)
    (gg : OnGrid g) (g0 : 0 ≤ g) : X / 2 ^ 110 ≤ |g * π - X| := by
  have p : (0 : ℝ) < 2 ^ e := two_zpow_pos _
  have NR1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have NR : (N : ℝ) < 2 ^ 54 := by exact_mod_cast N1
  have X0 : 0 < X := by rw [hX]; exact mul_pos (by linarith only [NR1]) p
  have small : X / 2 ^ 110 ≤ X / 2 := div_le_div_of_nonneg_left X0.le (by norm_num) (by norm_num)
  by_contra c
  have close := abs_lt.1 ((not_le.1 c).trans_le small)
  have pi3 := pi_gt_three
  have pi4 := pi_lt_d2
  have gU : g ≤ X / 2 := by
    have := mul_le_mul_of_nonneg_left pi3.le g0
    linarith only [this, close.2]
  have gL : X / 8 ≤ g := by
    have := mul_le_mul_of_nonneg_left pi4.le g0
    linarith only [this, close.1, X0]
  obtain ⟨M, f, hg, hM, -⟩ := gg
  have M0 : 0 < M := by
    by_contra h
    have h' : (M : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    have := mul_nonpos_of_nonpos_of_nonneg h' (two_zpow_pos f).le
    rw [← hg] at this
    linarith only [this, gL, X0]
  have M1 : M < 2 ^ 53 := lt_of_le_of_lt (le_abs_self M) hM
  have MR : (M : ℝ) < 2 ^ 53 := by exact_mod_cast M1
  have key : ∀ n m' : ℤ, 0 < n → n < 2 ^ 53 → 1 / 2 ^ 54 ≤ |(n : ℝ) * π - m'| := fun n m' a b =>
    Mathri.Pi.pi_int_far a (lt_trans b (by norm_num))
  have far : X / 2 ^ 110 ≤ |g * π - X| := by
    by_cases hf : e ≤ f
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, f = e + d := ⟨(f - e).toNat, by omega⟩
      have gn : g = ((M * 2 ^ d : ℤ) : ℝ) * 2 ^ e := by
        rw [hg, hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
      have n53 : M * 2 ^ d < 2 ^ 53 := by
        have h1 : ((M * 2 ^ d : ℤ) : ℝ) * 2 ^ e ≤ (N : ℝ) * 2 ^ e / 2 := by
          rw [← gn, ← hX]; exact gU
        have h2 : ((M * 2 ^ d : ℤ) : ℝ) ≤ (N : ℝ) / 2 := by
          have : (N : ℝ) * 2 ^ e / 2 = (N : ℝ) / 2 * 2 ^ e := by ring
          rw [this] at h1
          exact le_of_mul_le_mul_right h1 p
        have h3 : ((M * 2 ^ d : ℤ) : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by
          push_cast at h2 ⊢; linarith only [h2, NR]
        exact_mod_cast h3
      have k := key (M * 2 ^ d) N (mul_pos M0 (by positivity)) n53
      have eq : g * π - X = (((M * 2 ^ d : ℤ) : ℝ) * π - N) * 2 ^ e := by rw [gn, hX]; ring
      rw [eq, abs_mul, abs_of_pos p]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k p.le)
      rw [hX, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right NR.le p.le
      have e2 : (1 : ℝ) / 2 ^ 54 * 2 ^ e * 2 ^ 110 = 2 ^ 56 * 2 ^ e := by ring
      rw [e2]
      exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) p.le)
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, e = f + d := ⟨(e - f).toNat, by omega⟩
      have q : (0 : ℝ) < 2 ^ f := two_zpow_pos _
      have k := key M (N * 2 ^ d) M0 M1
      have eq : g * π - X = ((M : ℝ) * π - ((N * 2 ^ d : ℤ) : ℝ)) * 2 ^ f := by
        rw [hg, hX, hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
      rw [eq, abs_mul, abs_of_pos q]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k q.le)
      have h1 : g ≤ 2 ^ 53 * 2 ^ f := by rw [hg]; exact mul_le_mul_of_nonneg_right MR.le q.le
      rw [div_le_iff₀ (by positivity)]
      have e2 : (1 : ℝ) / 2 ^ 54 * 2 ^ f * 2 ^ 110 = 8 * (2 ^ 53 * 2 ^ f) := by ring
      rw [e2]
      linarith only [h1, gL, X0]
  exact c far

/-- **The tiny word**: for `|x|`'s word `w` below that of `2^-500` and `v` within
`2^-120·|x|/π` of `|x|/π`, the word `tpN w / 2` is a binary64 `C < v` with no binary64 in
`(C, v]`; from `2^-1019` on, the binary64 values above `C` are at least `2^-1073` above it. -/
theorem iv_tiny {w : ℕ} (hw : w < 0x20b0000000000000) (w0 : w ≠ 0) {X v : ℝ}
    (hX : X = val (ExecFloat.Binary.ofNatBits w : Binary64))
    (hv : |v - X / π| ≤ X / π / 2 ^ 120) :
    Fin64 (ExecFloat.Binary.ofNatBits (tpN w / 2) : Binary64) ∧
      let C := val (ExecFloat.Binary.ofNatBits (tpN w / 2) : Binary64)
      0 ≤ C ∧ C < v ∧ (∀ g, OnGrid g → C < g → v < g) ∧
        (0x0040000000000000 ≤ w → 1 / 2 ^ 1021 ≤ C ∧
          ∀ g, OnGrid g → C < g → C + 1 / 2 ^ 1073 ≤ g) := by
  have hE : arcE w ≤ 1000 := by unfold arcE; omega
  have K1 : 1 ≤ tpK w := by
    unfold tpK arcM
    have : arcE w = w / 2 ^ 52 := by unfold arcE; rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
  have K54 := tpK_lt w
  have XK : X = (tpK w : ℝ) * 2 ^ tpE0 w := by rw [hX]; exact (tp_val (by omega) hE).2
  have XN : X = ((tpK w : ℤ) : ℝ) * 2 ^ tpE0 w := by rw [XK]; norm_cast
  have KR : (1 : ℝ) ≤ tpK w := by exact_mod_cast K1
  have X0 : 0 < X := by rw [XK]; exact mul_pos (by linarith only [KR]) (two_zpow_pos _)
  have err := tp_err w K1
  rw [← XK] at err
  have cell := tp_cell hE
  have br := g54_bracket (tpN w)
  have j2 : tpN w - tpN w % 2 = 2 * (tpN w / 2) := by omega
  rw [j2, show 2 * (tpN w / 2) + 2 = 2 * (tpN w / 2 + 1) by ring] at br
  -- the word is small
  have small : tpN w / 2 < 0x3fe0000000000000 := by
    have h0 := tpT0_lt w
    have h1 : tpT0 w / 2 ^ (tpT0 w / 2 ^ 54) ≤ tpT0 w := Nat.div_le_self _ _
    have h2 : tpT0 w / 2 ^ 54 ≤ 3 := by omega
    have h3 : arcE w < 523 := by unfold arcE; omega
    unfold tpN
    generalize tpT0 w / 2 ^ (tpT0 w / 2 ^ 54) = T at h1
    generalize tpT0 w / 2 ^ 54 = B at h2
    split_ifs <;> omega
  generalize hj : tpN w / 2 = j at br small ⊢
  obtain ⟨fc, vc⟩ := word_g54 (j := j) (by omega)
  obtain ⟨fs, vs⟩ := word_g54 (j := j + 1) (by omega)
  rw [← vc, ← vs] at br
  refine ⟨fc, ?_⟩
  intro C
  have bc : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits j : Binary64) = j :=
    bits_lt64 j (by omega)
  have bs : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (j + 1) : Binary64) = j + 1 :=
    bits_lt64 (j + 1) (by omega)
  have C0 : 0 ≤ C := (val_word_sign _ fc).1 (by rw [bc]; omega)
  have Cg : OnGrid C := onGrid_val fc
  have Y0 : 0 < X / π := div_pos X0 pi_pos
  have gap : ∀ g, OnGrid g → 0 ≤ g → X / π / 2 ^ 110 ≤ |g - X / π| := by
    intro g gg g0
    have h := iv_gap XN (by exact_mod_cast K1) (by exact_mod_cast K54) gg g0
    have e : g - X / π = (g * π - X) / π := by
      rw [sub_div, mul_div_cancel_right₀ _ pi_pos.ne']
    rw [e, abs_div, abs_of_pos pi_pos, div_right_comm]
    exact div_le_div_of_nonneg_right h pi_pos.le
  have e1 := abs_le.1 err
  have v1 := abs_le.1 hv
  have tiny1 : X / π / 2 ^ 189 ≤ X / π / 2 ^ 120 :=
    div_le_div_of_nonneg_left Y0.le (by positivity) (by norm_num)
  have tiny2 : X / π / 2 ^ 120 = X / π / 2 ^ 110 / 1024 := by ring
  have Cup : C < X / π - X / π / 2 ^ 111 := by
    have h1 : C < tpV w := lt_of_le_of_lt br.1 cell.1
    have h2 := gap C Cg C0
    have t : X / π / 2 ^ 111 < X / π / 2 ^ 110 :=
      div_lt_div_of_pos_left Y0 (by positivity) (by norm_num)
    by_contra c
    have h3 : |C - X / π| < X / π / 2 ^ 110 := by
      rw [abs_lt]
      constructor
      · linarith only [not_lt.1 c, t]
      · have : X / π / 2 ^ 189 < X / π / 2 ^ 110 :=
          div_lt_div_of_pos_left Y0 (by positivity) (by norm_num)
        linarith only [h1, e1.2, this]
    exact absurd h2 (not_le.2 h3)
  have up : ∀ g, OnGrid g → C < g → X / π + X / π / 2 ^ 111 ≤ g := by
    intro g gg cg
    set s := val (ExecFloat.Binary.ofNatBits (j + 1) : Binary64) with hs
    have s1 : tpV w < s := lt_of_lt_of_le cell.2 br.2
    have sg : s ≤ g := by
      by_contra c
      have c' := not_le.1 c
      have gm : |g| ≤ maxR := by
        have g0 : 0 ≤ g := C0.trans cg.le
        rw [abs_of_nonneg g0, maxR, posMax_eq]
        have s4 : s ≤ 1 := by
          have h := (val_word_sign _ fs).1 (by rw [bs]; omega)
          rw [hs, val_eq_wordVal fs (by rw [bs]; omega), bs]
          refine (wordVal_le (show j + 1 ≤ 0x3ff0000000000000 by omega)).trans (le_of_eq ?_)
          unfold wordVal wordAbs; norm_num
        refine c'.le.trans (s4.trans ?_)
        norm_num
      obtain ⟨z, fz, vz⟩ := exists_of_grid gg gm
      have zp : 0 < val z := by rw [vz]; exact lt_of_le_of_lt C0 cg
      have wz := word_pos fz zp
      have l1 := word_lt_of_val fc fz (by rw [bc]; omega) (by omega) (by rw [vz]; exact cg)
      have l2 := word_lt_of_val fz fs (by omega) (by rw [bs]; omega) (by rw [vz]; exact c')
      rw [bc] at l1
      rw [bs] at l2
      omega
    have s0 : 0 ≤ s := (val_word_sign _ fs).1 (by rw [bs]; omega)
    have h2 := gap s (onGrid_val fs) s0
    have t : X / π / 2 ^ 111 < X / π / 2 ^ 110 :=
      div_lt_div_of_pos_left Y0 (by positivity) (by norm_num)
    have : X / π + X / π / 2 ^ 111 ≤ s := by
      by_contra c
      have h3 : |s - X / π| < X / π / 2 ^ 110 := by
        rw [abs_lt]
        constructor
        · have : X / π / 2 ^ 189 < X / π / 2 ^ 110 :=
            div_lt_div_of_pos_left Y0 (by positivity) (by norm_num)
          linarith only [s1, e1.1, this]
        · linarith only [not_le.1 c, t]
      exact absurd h2 (not_le.2 h3)
    exact this.trans sg
  have t3 : X / π / 2 ^ 120 < X / π / 2 ^ 111 :=
    div_lt_div_of_pos_left Y0 (by positivity) (by norm_num)
  refine ⟨C0, by linarith only [Cup, v1.1, t3], fun g gg cg => by
    linarith only [up g gg cg, v1.2, t3], fun wl => ?_⟩
  have X1 : 1 / 2 ^ 1019 ≤ X := by
    rw [hX, val_eq_wordVal (fin_of_word (by omega)) (by rw [bits_lt64 w (by omega)]; omega),
      bits_lt64 w (by omega)]
    refine le_trans (le_of_eq ?_) (wordVal_le wl)
    unfold wordVal wordAbs; norm_num
  have Y1 : 1 / 2 ^ 1021 ≤ X / π := by
    rw [le_div_iff₀ pi_pos]
    have := mul_le_mul_of_nonneg_left (show π ≤ 4 by linarith only [pi_lt_four])
      (show (0 : ℝ) ≤ 1 / 2 ^ 1021 by positivity)
    have e : (1 : ℝ) / 2 ^ 1021 * 4 = 1 / 2 ^ 1019 := by norm_num
    linarith only [this, e, X1]
  have G : OnGrid (1 / 2 ^ 1021 : ℝ) := by
    have h := onGrid_of_int 1 (-1021) (by decide) (by decide)
    rwa [Int.cast_one, one_mul, show (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num] at h
  have C1 : 1 / 2 ^ 1021 ≤ C := by
    by_contra c
    have h := up _ G (not_le.1 c)
    have t : 0 < X / π / 2 ^ 111 := div_pos Y0 (by positivity)
    linarith only [h, Y1, t]
  refine ⟨C1, fun g gg cg => ?_⟩
  have e : (2 : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 := by norm_num
  obtain ⟨a, ha⟩ := exists_int_of_le Cg (-1021) (by rw [e, abs_of_nonneg C0]; exact C1)
  obtain ⟨b, hb⟩ := exists_int_of_le gg (-1021)
    (by rw [e, abs_of_nonneg (C0.trans cg.le)]; exact C1.trans cg.le)
  rw [show (-1021 : ℤ) - 52 = -1073 by norm_num,
    show (2 : ℝ) ^ (-1073 : ℤ) = 1 / 2 ^ 1073 by norm_num] at ha hb
  have q : (0 : ℝ) < 1 / 2 ^ 1073 := by positivity
  have ab : a < b := by
    have h := cg
    rw [ha, hb] at h
    exact_mod_cast lt_of_mul_lt_mul_right h q.le
  have ab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast ab
  have := mul_le_mul_of_nonneg_right ab' q.le
  rw [add_mul, one_mul, ← ha, ← hb] at this
  exact this

end Mathri.Atanpi.F64.AnyMode
