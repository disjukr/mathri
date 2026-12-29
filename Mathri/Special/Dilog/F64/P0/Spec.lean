/-
**The binary64 `dilog`** (`dlFn_spec`): within an ulp for every finite `x`.
-/
module

public import Mathri.Special.Dilog.Spec64
public import Mathri.Special.Dilog.F64.Fn
import Mathri.Special.Dilog.Bounds
import Mathri.Special.Dilog.F64.Small
import Mathri.Special.Dilog.F64.Near
import Mathri.Special.Dilog.F64.Far
import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Class
import Mathri.Real.PiBounds
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Special.Dilog.F64

open Mathri.F64 Mathri.IR Mathri.Log2 Mathri.Erf Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the checks of the tables give. -/
structure TabsOK (T : List (BitVec 64)) (W : L64Words) : Prop where
  rows : RowsOK T
  zero : ∀ (b : Bool) {x : Binary64}, Fin64 x → rowR (d64 wO.toNat - x) = BitVec.ofNat 32 215 * 13#32 →
    (cLo 215 : ℝ) - 1 / 2 ^ 40 ≤ val x → val x ≤ cHi 215 + 1 / 2 ^ 40 → |dilog (val x)| ≤ 2 ^ 63 →
    Fin64 ((rowF b T x (d64 wO.toNat - x)).1 + (rowF b T x (d64 wO.toNat - x)).2) ∧
      |val ((rowF b T x (d64 wO.toNat - x)).1 + (rowF b T x (d64 wO.toNat - x)).2) - dilog (val x)| ≤ ulp (dilog (val x))
  log : ∃ c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ, L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9

/-! ## The size of `Li₂` -/

private theorem unit_hi {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : dilog u ≤ 2 := by
  rw [dilog_reflect h0 h1]
  have a := mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos h0.le h1.le) (Real.log_nonpos (by linarith only [h1]) (by linarith only [h0] : 1 - u ≤ 1))
  have b := dilog_ge (x := 1 - u) (by linarith only [h0])
  have c := pi_sq_bounds.2
  norm_num at c
  linarith only [a, b, c, h1]

private theorem dilog_big {x : ℝ} (h : |x| ≤ 18) : |dilog x| ≤ 200 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy x 0 with h0 | rfl | h0
  · have a := dilog_ge (x := x) (by linarith only [h0])
    have b := dilog_landen h0
    have c : 0 < x / (x - 1) := div_pos_of_neg_of_neg h0 (by linarith only [h0])
    have d := dilog_ge (x := x / (x - 1)) (by rw [div_le_one_of_neg (by linarith only [h0])]; linarith only)
    have e := sq_nonneg (Real.log (1 - x))
    rw [abs_le]; constructor
    · linarith only [a, h1]
    · linarith only [b, c, d, e]
  · rw [dilog_zero, abs_zero]; norm_num
  · rcases lt_trichotomy x 1 with g | rfl | g
    · have a := dilog_ge g.le
      have b := unit_hi h0 g
      rw [abs_le]; constructor <;> linarith only [a, b, h0]
    · have c := pi_sq_bounds
      norm_num at c
      rw [dilog_one, abs_le]; constructor <;> linarith only [c.1, c.2]
    · have u0 : 0 < 1 / x := by positivity
      have u1 : 1 / x < 1 := by rw [div_lt_one h0]; exact g
      have a := dilog_ge u1.le
      have b := unit_hi u0 u1
      have c := pi_sq_bounds
      norm_num at c
      have l0 := Real.log_nonneg g.le
      have l1 : Real.log x ≤ 18 := (Real.log_le_self h0.le).trans h2
      have l2 := pow_le_pow_left₀ l0 l1 2
      have l3 := sq_nonneg (Real.log x)
      rw [dilog_inv g, abs_le]; constructor <;> linarith only [a, b, c.1, c.2, u0, l2, l3]

/-! ## The words -/

private theorem wSm_v : wordAbs 0x3fb0000010000000 = 1 / 16 + 1 / 2 ^ 28 := by unfold wordAbs; norm_num
private theorem wTi_v : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wNr_v : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
private theorem w16_v : wordAbs 0x4030000000000000 = 16 := by unfold wordAbs; norm_num

/-- The rows serve `1/8 ≤ |y| < 16`. -/
private theorem rowI_lt (y : Binary64) : (rowI y).toNat < (112#32).toNat ↔
    0x3fc0000000000000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x4030000000000000 := by
  have h64 := toNatBits_lt64 y
  unfold rowI
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 0x7fff % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem one_v : Fin64 (d64 wO.toNat) ∧ val (d64 wO.toNat) = 1 := wOne64_spec

private theorem f64w_abs (x : Binary64) : f64w (absW x).toNat = ExecFloat.Binary.abs x := by rw [sp64_absW, abs_eq_word]

private theorem pi6_near : |Real.pi ^ 2 / 6 - dq wP6h| ≤ 1 / 2 ^ 53 := by
  have p0 : (0 : ℝ) ≤ Mathri.Real.piLo270 := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ Mathri.Real.piLo270)
  have t1 := pow_le_pow_left₀ p0 Mathri.Real.piLo270_lt.le 2
  have t2 := pow_le_pow_left₀ Real.pi_pos.le Mathri.Real.lt_piHi270.le 2
  have h1 : ((dq wP6h - 1 / 2 ^ 53 : ℚ) : ℝ) ≤ ((Mathri.Real.piLo270 ^ 2 / 6 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  have h2 : ((Mathri.Real.piHi270 ^ 2 / 6 : ℚ) : ℝ) ≤ ((dq wP6h + 1 / 2 ^ 53 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith only [t1, t2, h1, h2]

/-! ## The ranges -/

/-- `|x| < 1/16`. -/
private theorem small_case (b : Bool) {x : Binary64} (fx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000010000000) :
    Fin64 (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then x else smF b x) ∧
      |val (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then x else smF b x) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  have c1 := (word_cmp fx (c := 0x3fb0000010000000) (by norm_num)).1 h
  rw [wSm_v] at c1
  split_ifs with h2
  · have c2 := (word_cmp fx (c := 0x3c30000000000000) (by norm_num)).1 h2
    rw [wTi_v] at c2
    refine ⟨fx, ?_⟩
    have d := dilog_bC 0 (t := val x) (r := 1 / 2 ^ 60) c2.le (by norm_num)
    rw [Finset.sum_range_zero, mul_zero, add_zero] at d
    have t := abs_sub_abs_le_abs_sub (val x) (dilog (val x))
    rw [abs_sub_comm] at t ⊢
    have u := ulp_ge (dilog (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
    have x0 := abs_nonneg (val x)
    norm_num at d t u ⊢
    linarith only [d, t, u, x0]
  · have g := word_ge fx (c := 0x3c30000000000000) (by norm_num) h2
    rw [wTi_v] at g
    exact small_spec b fx g (c1.le.trans (by norm_num))

/-- `1/8 ≤ |y| < 16`. -/
private theorem row_case (b : Bool) {T : List (BitVec 64)} {W : L64Words} (hD : TabsOK T W) {x y : Binary64} (fx : Fin64 x)
    (hy : y = d64 wO.toNat - x) (fy : Fin64 y) (ey : |val y - (1 - val x)| ≤ 1 / 2 ^ 41)
    (hx : 1 / 16 + 1 / 2 ^ 28 ≤ |val x|) (h1 : 1 / 8 ≤ |val y|) (h2 : |val y| < 16) :
    Fin64 ((rowF b T x y).1 + (rowF b T x y).2) ∧
      |val ((rowF b T x y).1 + (rowF b T x y).2) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  obtain ⟨j, hj, er, l1, l2⟩ := row_of fy h1 h2
  have ex : |1 - val y - val x| ≤ 1 / 2 ^ 41 := by
    rw [show 1 - val y - val x = -(val y - (1 - val x)) by ring, abs_neg]; exact ey
  obtain ⟨n1, n2, n3⟩ := not_skip l1 l2 ex (by linarith only [hx])
  obtain ⟨e1, e2⟩ := abs_le.1 ex
  have m1 : (cLo j : ℝ) - 1 / 2 ^ 40 ≤ val x := by norm_num at e2 ⊢; linarith only [l1, e2]
  have m2 : val x ≤ cHi j + 1 / 2 ^ 40 := by norm_num at e1 ⊢; linarith only [l2, e1]
  have hV : |dilog (val x)| ≤ 2 ^ 63 := (dilog_big (by
    obtain ⟨k1, k2⟩ := abs_lt.1 h2
    rw [abs_le]; norm_num at e1 e2; constructor <;> linarith only [k1, k2, e1, e2])).trans (by norm_num)
  by_cases h : j = 215
  · subst h
    rw [hy] at er ⊢
    exact hD.zero b fx er m1 m2 hV
  · obtain ⟨D, C, h3, h4⟩ := hD.rows j hj n1 n2 n3 h
    obtain ⟨f1, f2, e⟩ := cell_spec b h3 h4 fx (by linarith only [hx, show (0 : ℝ) < 1 / 2 ^ 28 by positivity]) er m1 m2
    have a1 := abs_sub_abs_le_abs_sub (val (rowF b T x y).1 + val (rowF b T x y).2) (dilog (val x))
    obtain ⟨f, v⟩ := add_ok f1 f2 (by norm_num at e hV ⊢; linarith only [e, a1, hV])
    refine ⟨f, ?_⟩
    rw [v]
    have hu := ulp_ge (dilog (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    exact faithful (by linarith only [e, hu])

/-- A binade of `|t|`. -/
private theorem binade {z : ℝ} (h0 : 1 / 2 ^ 53 ≤ |z|) (h1 : |z| ≤ 1 / 8) :
    ∃ i < 50, 1 / 2 ^ (i + 3 + 1) ≤ |z| ∧ |z| ≤ 1 / 2 ^ (i + 3) := by
  classical
  have ex : ∃ i, 1 / 2 ^ (i + 3 + 1) ≤ |z| := ⟨49, h0⟩
  refine ⟨Nat.find ex, lt_of_le_of_lt (Nat.find_min' ex h0) (by norm_num), Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | j
  · norm_num at h1 ⊢; exact h1
  · have := (not_le.1 (Nat.find_min ex (m := j) (by omega))).le
    rwa [show j + 1 + 3 = j + 3 + 1 by ring]

/-- `0 < |y| < 1/8`. -/
private theorem near_case (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x y : Binary64} (fx : Fin64 x) (hy : y = d64 wO.toNat - x)
    (h1 : |val y| < 1 / 8) (h0 : val y ≠ 0) (ey : |val y - (1 - val x)| ≤ 1 / 2 ^ 41) :
    Fin64 (nearF b y (lnPair b W (ExecFloat.Binary.abs y)).1 (lnPair b W (ExecFloat.Binary.abs y)).2) ∧
      |val (nearF b y (lnPair b W (ExecFloat.Binary.abs y)).1 (lnPair b W (ExecFloat.Binary.abs y)).2) - dilog (val x)| ≤
        ulp (dilog (val x)) := by
  obtain ⟨o1, o2⟩ := one_v
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨e1, e2⟩ := abs_le.1 ey
  norm_num at e1 e2
  obtain ⟨fy, vy⟩ := sub_sterb o1 fx (by rw [o2]; linarith only [a1, a2, e1, e2]) (by rw [o2]; linarith only [a1, a2, e1, e2])
    (by rw [o2]; norm_num)
  rw [← hy] at fy vy
  rw [o2] at vy
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) (-1) (by
    rw [abs_of_pos (by linarith only [a1, a2, vy])]; norm_num; linarith only [a1, a2, vy])
  norm_num at hm
  have hg : ∃ n : ℤ, val y * 2 ^ 53 = n := ⟨2 ^ 53 - m, by rw [vy, hm]; push_cast; ring⟩
  have h53 : 1 / 2 ^ 53 ≤ |val y| := by
    obtain ⟨n, hn⟩ := hg
    have n0 : n ≠ 0 := by rintro rfl; rw [Int.cast_zero] at hn; exact h0 (by simpa using hn)
    have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
    rw [← hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)] at this
    rw [div_le_iff₀ (by positivity)]; exact this
  obtain ⟨k, hk, k1, k2⟩ := binade h53 h1.le
  have fa := abs_fin fy
  have va := val_abs fy
  have hl : 1 ≤ |Real.log (|val y|)| := by
    have p : 0 < |val y| := abs_pos.2 h0
    have l := Real.log_le_log p h1.le
    rw [show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at l
    have := Real.log_two_gt_d9
    push_cast at l
    rw [abs_of_neg (by linarith only [l, this])]; linarith only [l, this]
  obtain ⟨f1, f2, e3, e4⟩ := lnPair_spec b hI fa (by
    rw [va]; refine le_trans ?_ h53
    rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by rw [va]; exact le_trans (by norm_num) hl)
  rw [va] at e3 e4
  have := near_spec b hk fy f1 f2 hg k1 k2 e3 e4
  rwa [vy, sub_sub_cancel] at this

/-- `16 ≤ |y|`. -/
private theorem far_case (b : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x) (h1 : 1599 / 100 ≤ |1 - val x|) :
    Fin64 (farF b (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat)) x (lnPair b W (ExecFloat.Binary.abs x)).1
        (lnPair b W (ExecFloat.Binary.abs x)).2) ∧
      |val (farF b (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat)) x (lnPair b W (ExecFloat.Binary.abs x)).1
        (lnPair b W (ExecFloat.Binary.abs x)).2) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  have s := val_word_sign x fx
  have hp : 0 ≤ val x → 169 / 10 ≤ val x := fun h => by
    rcases abs_cases (1 - val x) with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at h1 <;> linarith only [h1, h]
  have hx : 1499 / 100 ≤ |val x| := by
    have := abs_sub (1 : ℝ) (val x); rw [abs_one] at this; linarith only [this, h1]
  have fa := abs_fin fx
  have va := val_abs fx
  have hl : 1 ≤ |Real.log (|val x|)| := by
    have l := Real.log_le_log (by norm_num) (le_trans (by norm_num : (2 : ℝ) ^ 3 ≤ 1499 / 100) hx)
    rw [Real.log_pow] at l
    have := Real.log_two_gt_d9
    push_cast at l
    refine le_trans ?_ (le_abs_self _); linarith only [l, this]
  obtain ⟨f1, f2, e3, e4⟩ := lnPair_spec b hI fa (by
    rw [va]; refine le_trans ?_ (show (1 : ℝ) ≤ _ by linarith only [hx])
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by rw [va]; exact le_trans (by norm_num) hl)
  rw [va] at e3 e4
  have eb : (bits64 x).toNat < (0x8000000000000000#64).toNat ↔ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    rw [sp64_bits]; exact Iff.rfl
  refine far_spec b _ fx f1 f2 hx (fun h => hp (s.1 (eb.1 (of_decide_eq_true h)))) (fun h => ?_) e3 e4
  have := s.2.1 (not_lt.1 fun hc => of_decide_eq_false h (eb.2 hc))
  rcases lt_or_eq_of_le this with h' | h'
  · exact h'
  · have := hp h'.ge; rw [h'] at this; norm_num at this

/-! ## The function -/

/-- The model by the words. -/
private theorem dlF_eq (b : Bool) (T : List (BitVec 64)) (W : L64Words) (x : Binary64) :
    dlF b T W x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000010000000 then
        (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then x else smF b x)
      else if (rowI (d64 wO.toNat - x)).toNat < (112#32).toNat then
        (rowF b T x (d64 wO.toNat - x)).1 + (rowF b T x (d64 wO.toNat - x)).2
      else if (logW x (d64 wO.toNat - x) - 1#64).toNat < (wIn - 1#64).toNat then
        if (absW (d64 wO.toNat - x)).toNat < wNr.toNat then
          nearF b (d64 wO.toNat - x) (lnPair b W (f64w (logW x (d64 wO.toNat - x)).toNat)).1
            (lnPair b W (f64w (logW x (d64 wO.toNat - x)).toNat)).2
        else farF b (decide ((bits64 x).toNat < (0x8000000000000000#64).toNat)) x
          (lnPair b W (f64w (logW x (d64 wO.toNat - x)).toNat)).1 (lnPair b W (f64w (logW x (d64 wO.toNat - x)).toNat)).2
      else slowF x := by
  unfold dlF
  rw [sp64_absW]; rfl

private theorem sub1 {a : BitVec 64} : (a - 1#64).toNat < (wIn - 1#64).toNat ↔ 1 ≤ a.toNat ∧ a.toNat < 0x7ff0000000000000 := by
  rw [show (wIn - 1#64).toNat = 0x7fefffffffffffff from by decide, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt; omega

private theorem lnW {x y : Binary64} (h : ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x3fc0000000000000) :
    logW x y = absW x := by
  unfold logW; rw [ite_eq_right]; rw [sp64_absW]; exact h

/-- Off the rows, with `|y| ≥ 16`. -/
private theorem out_far (b : Bool) {T : List (BitVec 64)} {W : L64Words} (hD : TabsOK T W) {x : Binary64} (fx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000010000000) (hv : 1599 / 100 ≤ |1 - val x|)
    (h2 : 0x4030000000000000 ≤ ExecFloat.Binary.toNatBits (d64 wO.toNat - x) % 2 ^ 63) :
    Fin64 (dlF b T W x) ∧ |val (dlF b T W x) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  obtain ⟨c1h, c1l, c2h, c2l, c3, c4, c5, c6, c7, c8, c9, hI⟩ := hD.log
  have fl := sp64_fin_lt fx
  rw [dlF_eq, ite_eq_right h1, ite_eq_right (by rw [rowI_lt]; omega), lnW (by omega),
    ite_eq_left (by rw [sub1, sp64_absW]; omega),
    ite_eq_right (by rw [sp64_absW]; exact not_lt.2 (le_trans (by decide) h2)), f64w_abs]
  exact far_case b hI fx hv

/-- **Every finite `x`.** -/
private theorem fin_spec (b : Bool) {T : List (BitVec 64)} {W : L64Words} (hD : TabsOK T W) {x : Binary64} (fx : Fin64 x) :
    Fin64 (dlF b T W x) ∧ |val (dlF b T W x) - dilog (val x)| ≤ ulp (dilog (val x)) := by
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000010000000
  · rw [dlF_eq, ite_eq_left h1]; exact small_case b fx h1
  have hx := word_ge fx (c := 0x3fb0000010000000) (by norm_num) h1
  rw [wSm_v] at hx
  obtain ⟨o1, o2⟩ := one_v
  -- `y = 1 - x`, rounded
  have rel : Fin64 (d64 wO.toNat - x) →
      |val (d64 wO.toNat - x) - (1 - val x)| ≤ |1 - val x| / 2 ^ 53 + 1 / 2 ^ 200 := fun f => by
    rw [sub_val f, o2]; exact rn_err _
  by_cases hs : |1 - val x| ≤ 17
  · have fy : Fin64 (d64 wO.toNat - x) := (sub_ok o1 fx (by rw [o2]; exact hs.trans (by norm_num))).1
    have ey : |val (d64 wO.toNat - x) - (1 - val x)| ≤ 1 / 2 ^ 41 :=
      (rel fy).trans (by norm_num at hs ⊢; linarith only [hs])
    have t1 := abs_sub_abs_le_abs_sub (val (d64 wO.toNat - x)) (1 - val x)
    by_cases h2 : 0x4030000000000000 ≤ ExecFloat.Binary.toNatBits (d64 wO.toNat - x) % 2 ^ 63
    · refine out_far b hD fx h1 ?_ h2
      have := word_ge fy (c := 0x4030000000000000) (by norm_num) (not_lt.2 h2)
      rw [w16_v] at this
      norm_num at ey; linarith only [this, t1, ey]
    have c16 := (word_cmp fy (c := 0x4030000000000000) (by norm_num)).1 (not_le.1 h2)
    rw [w16_v] at c16
    by_cases h3 : 0x3fc0000000000000 ≤ ExecFloat.Binary.toNatBits (d64 wO.toNat - x) % 2 ^ 63
    · have c8 := word_ge fy (c := 0x3fc0000000000000) (by norm_num) (not_lt.2 h3)
      rw [wNr_v] at c8
      rw [dlF_eq, ite_eq_right h1, ite_eq_left (by rw [rowI_lt]; exact ⟨h3, not_le.1 h2⟩)]
      exact row_case b hD fx rfl fy ey hx c8 c16
    have c8 := (word_cmp fy (c := 0x3fc0000000000000) (by norm_num)).1 (not_le.1 h3)
    rw [wNr_v] at c8
    have hw : (absW (d64 wO.toNat - x)).toNat < wNr.toNat := by rw [sp64_absW]; exact not_le.1 h3
    have hl : logW x (d64 wO.toNat - x) = absW (d64 wO.toNat - x) := by unfold logW; rw [ite_eq_left hw]
    rw [dlF_eq, ite_eq_right h1, ite_eq_right (by rw [rowI_lt]; exact fun h => h3 h.1), hl]
    by_cases h0 : val (d64 wO.toNat - x) = 0
    · -- `x = 1`
      rw [ite_eq_right (by rw [sub1, sp64_absW, sp64_zero fy h0]; omega)]
      rw [h0, zero_sub, abs_neg] at ey
      obtain ⟨e1, e2⟩ := abs_le.1 ey
      norm_num at e1 e2
      obtain ⟨-, vy⟩ := sub_sterb o1 fx (by rw [o2]; linarith only [e1, e2]) (by rw [o2]; linarith only [e1, e2])
        (by rw [o2]; norm_num)
      have x1 : val x = 1 := by rw [h0, o2] at vy; linarith only [vy]
      have wx : absW x = wO := by
        have g := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
        rw [show wordAbs 0x3ff0000000000000 = 1 from sp64_wa_one, x1, abs_one] at g
        apply BitVec.eq_of_toNat_eq
        rw [sp64_absW]
        rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000 with h | h | h
        · exact absurd (g.1 h) (lt_irrefl _)
        · exact h
        · exact absurd (g.2.2 h) (lt_irrefl _)
      unfold slowF
      rw [ite_eq_left wx, x1, dilog_one]
      obtain ⟨f, v⟩ := of_decodes (decodes_dq (w := wP6h) (by decide +kernel))
      refine ⟨f, ?_⟩
      have p := pi6_near
      have u := ulp_ge_pow (v := Real.pi ^ 2 / 6) (E := 0) (by
        have c := pi_sq_bounds.1
        norm_num at c
        rw [zpow_zero, abs_of_pos (by linarith only [c])]; linarith only [c])
      rw [show val (d64 wP6h) = _ from v, abs_sub_comm]
      norm_num at u p ⊢; linarith only [p, u]
    · have hp : 1 ≤ (absW (d64 wO.toNat - x)).toNat := by
        have := (val_word_sign _ fy).2.2.2
        rw [sp64_absW]; by_contra hc; exact h0 (this (by omega))
      rw [ite_eq_left (by rw [sub1]; exact ⟨hp, hw.trans (by decide)⟩), ite_eq_left hw, f64w_abs]
      obtain ⟨c1h, c1l, c2h, c2l, c3, c4, c5, c6, c7, c8', c9, hI⟩ := hD.log
      exact near_case b hI fx rfl c8 h0 ey
  · refine out_far b hD fx h1 (by linarith only [not_le.1 hs]) ?_
    by_contra hc
    have fy := fin_of_magword (x := d64 wO.toNat - x) ((not_le.1 hc).trans (by norm_num))
    have c16 := (word_cmp fy (c := 0x4030000000000000) (by norm_num)).1 (not_le.1 hc)
    rw [w16_v] at c16
    have r := rel fy
    have t := abs_sub_abs_le_abs_sub (1 - val x) (val (d64 wO.toNat - x))
    rw [abs_sub_comm (1 - val x)] at t
    have := not_le.1 hs
    norm_num at r; linarith only [r, t, c16, this]

/-! ## The other inputs -/

/-- `1 - x` is a NaN with `x`. -/
private theorem nan_y {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (d64 wO.toNat - x) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Formats.BinaryInterchange.Model.isNaN_sub_of_isNaN (.inr h)

/-- `x` and `y` not finite. -/
private theorem dlF_slow (b : Bool) (T : List (BitVec 64)) (W : L64Words) {x : Binary64}
    (h1 : 0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : 0x7ff0000000000000 ≤ ExecFloat.Binary.toNatBits (d64 wO.toNat - x) % 2 ^ 63) :
    dlF b T W x = if absW x = wIn then ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat else
      ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  rw [dlF_eq, ite_eq_right (by omega), ite_eq_right (by rw [rowI_lt]; omega), lnW (by omega),
    ite_eq_right (by rw [sub1, sp64_absW]; omega)]
  unfold slowF
  rw [ite_eq_right]
  intro h
  have := congrArg BitVec.toNat h
  rw [sp64_absW, show wO.toNat = 0x3ff0000000000000 from rfl] at this
  omega

/-- **The binary64 `dilog`.** -/
theorem dlFn_spec (b : Bool) {T : List (BitVec 64)} {W : L64Words} (hD : TabsOK T W) (name : String) :
    DilogSpec64 (dlFn b T W name).run 0 := by
  rw [show (dlFn b T W name).run = dlF b T W from funext (dlFn_run b T W name)]
  refine ⟨fun x fx => ?_, fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]; exact fin_spec b hD fx
  · rw [dlF_eq, sp64_zero fx h0, ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  · rw [dlF_slow b T W (by decide +kernel) (by decide +kernel), ite_eq_left (by decide)]; rfl
  · rw [dlF_slow b T W (by decide +kernel) (by decide +kernel), ite_eq_left (by decide)]; rfl
  · have k := sp64_nan_word hx
    have k2 := sp64_nan_word (nan_y hx)
    rw [dlF_slow b T W (by omega) (by omega), ite_eq_right]
    · decide
    · intro h
      have := congrArg BitVec.toNat h
      rw [sp64_absW, show wIn.toNat = 0x7ff0000000000000 from rfl] at this
      omega

end Mathri.Special.Dilog.F64
