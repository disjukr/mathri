/-
A row of the binary64 modified Bessel functions as a pair of doubles: `cellOK` checks the row `ws` of `F` about `a/2^t` for
`x + δ` between the values of the words `w0` and `w1`, and `cell_spec` gives `s + l` within `164/2^62` relatively, with
`|l| ≤ F(x)/2^9`. `x - c` is exact but for the small `x` of the first row of `I_n`, where the error of the argument is
absorbed by `lip`: `F` changes by a factor at most `e^(2|x - y|)` between `x` and `y` (`lapI_lip`).
-/
module

public import Mathri.Special.F64.TayRow
public import Mathri.Special.BesselI.Order
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.F64.TayRow Mathri.Real Mathri.Poly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf hiding RowC

set_option exponentiation.threshold 2000

/-! ## The change of the function with its argument -/

/-- `F` at `y` against `x`, both `≥ 0`. -/
def Lip (F : ℝ → ℝ) : Prop := ∀ x y : ℝ, F y ≤ Real.exp (2 * |x - y|) * F x

theorem lapI_lip (σ n : ℕ) : Lip fun x => 2 ^ σ * lapI n 0 x := by
  intro x y
  have h : lapI n 0 y ≤ Real.exp (2 * |x - y|) * lapI n 0 x := by
    rw [lapI_eq, lapI_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
    simp only [pow_zero, one_mul]
    have hw : 0 ≤ cI n * Real.sin t ^ (2 * n) := mul_nonneg (cI_pos n).le (by rw [pow_mul]; positivity)
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hw
    have v0 : 0 ≤ 1 - Real.cos t := sub_nonneg.2 (Real.cos_le_one t)
    have v2 : 1 - Real.cos t ≤ 2 := by linarith only [Real.neg_one_le_cos t]
    have a1 := mul_le_mul_of_nonneg_right (le_abs_self (x - y)) v0
    have a2 := mul_le_mul_of_nonneg_left v2 (abs_nonneg (x - y))
    linarith only [a1, a2]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ σ)
  linarith only [this]

private theorem lip_abs {F : ℝ → ℝ} (h : Lip F) {x y : ℝ} (hd : |x - y| ≤ 1 / 2 ^ 57) (h0 : 0 < F x) :
    |F y - F x| ≤ 1 / 2 ^ 55 * F x := by
  have d0 := abs_nonneg (x - y)
  have a := h x y
  have b := h y x
  rw [abs_sub_comm y x] at b
  have e1 : Real.exp (2 * |x - y|) ≤ 1 + 1 / 2 ^ 55 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 2 * |x - y|) (by rw [abs_of_nonneg (by positivity)]; linarith only [hd, d0,
      (by norm_num : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2)])
    have k := (abs_le.1 this).2
    have s : (2 * |x - y|) ^ 2 ≤ 1 / 2 ^ 56 * (1 / 2 ^ 56) := by
      rw [sq]; exact mul_le_mul (by linarith only [hd]) (by linarith only [hd]) (by positivity) (by positivity)
    have : (1 : ℝ) / 2 ^ 56 * (1 / 2 ^ 56) ≤ 1 / 2 ^ 56 / 2 := by norm_num
    linarith only [k, s, this, hd, (by norm_num : (1 : ℝ) / 2 ^ 55 = 2 * (1 / 2 ^ 56)), (by norm_num : (1 : ℝ) / 2 ^ 56 = 2 * (1 / 2 ^ 57)),
      (by positivity : (0 : ℝ) < 1 / 2 ^ 56)]
  have y0 : 0 < F y := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * |x - y|)).le (not_lt.1 hc); linarith only [this, b, h0]
  have b2 := mul_le_mul_of_nonneg_right e1 y0.le
  have a2 := mul_le_mul_of_nonneg_right e1 h0.le
  rw [abs_le]
  constructor
  · by_contra hc
    have hc := not_le.1 hc
    have : F y ≤ F x := by linarith only [hc, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 55) h0.le]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 55)
    linarith only [b, b2, hc, this]
  · linarith only [a, a2]

/-! ## The check -/

/-- The check of a row. -/
def cellOK (ws : List ℕ) (wc w0 w1 δ a t m : ℕ) (C : RowC) : Bool :=
  TayRow.rowOK ws C && isFinW wc && decide (dq wc = (a : ℚ) / 2 ^ t) && decide (t ≤ 100) &&
    decide (dq w1 ≤ δ + 2 * dq wc ∧ dq w1 ≤ 2 ^ 8 ∧ 0 < dq wc ∧ 1 / 16 ≤ dq w0) &&
    decide (dq wc + 1 / 2 ^ 40 ≤ 2 * (dq w0 - δ) ∨ dq w0 = δ ∧ dq wc ≤ 1 / 32 ∧ 1 / 2 ^ 40 ≤ dq wc ∧ m ≤ 32) &&
    decide (dq wc + ((C.u : ℚ) - C.v) / 2 ^ C.s + 1 / 2 ^ 40 ≤ dq w0 - δ) &&
    decide (dq w1 - δ + 1 / 2 ^ 40 ≤ dq wc + ((C.u : ℚ) + C.v) / 2 ^ C.s) &&
    decide (0 < C.lo ∧ C.E * 2 ^ 62 ≤ m * C.lo ∧ 20 * C.Lm * 2 ^ 110 ≤ 39 * C.lo * 2 ^ 256 ∧ m ≤ 164) &&
    decide (2 ^ 91 ≤ C.lo ∧ |(C.y : ℚ)| / 2 ^ 120 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + (1 / 2 ^ 107 + C.b / 2 ^ C.s * TayRow.errP C) ≤ 2 ^ 15)

/-- `z = x - c`, rounded: `c + z` is `x` or near it. -/
private theorem z_ok {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) (c0 : 0 < val c) (x0 : 0 ≤ val x) (h1 : val x ≤ 2 * val c)
    (h2 : val x ≤ 2 ^ 8) (hr : val c ≤ 2 * val x ∧ 1 / 2 ^ 50 ≤ val x ∨ val x < val c / 2 ∧ val c ≤ 1 / 32 ∧ 1 / 2 ^ 40 ≤ val c)
    {a t : ℕ} (hc : val c = (a : ℝ) / 2 ^ t) (ht : t ≤ 100) :
    Fin64 (x - c) ∧ |val x - (val c + val (x - c))| ≤ 1 / 2 ^ 57 ∧ (val c ≤ 2 * val x → val c + val (x - c) = val x) ∧
      ∃ k : ℤ, val (x - c) * 2 ^ 112 = k := by
  have c0 := c0
  rcases hr with ⟨h, h5⟩ | ⟨h, h32, h40⟩
  · obtain ⟨fz, vz⟩ := sub_sterb fx fc h1 h (h2.trans (by norm_num))
    refine ⟨fz, by rw [vz, add_sub_cancel, sub_self, abs_zero]; positivity, fun _ => by rw [vz]; ring, ?_⟩
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) (-50) (by
      rw [abs_of_nonneg x0]; refine le_trans (le_of_eq ?_) h5; norm_num)
    refine ⟨m * 2 ^ 10 - a * 2 ^ (112 - t), ?_⟩
    have e : (2 : ℝ) ^ 112 = 2 ^ (112 - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [vz, hc, sub_mul, hm]
    push_cast
    congr 1
    · norm_num; ring
    · rw [e]; field_simp
  · have hv : |val x - val c| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith only [x0, h, h32, c0]
    obtain ⟨fz, vz⟩ := sub_ok fx fc (hv.trans (by norm_num))
    have er := rn_err (val x - val c)
    rw [← vz] at er
    have er' : |val (x - c) - (val x - val c)| ≤ 1 / 2 ^ 57 :=
      er.trans (le_trans (add_le_add_left (div_le_div_of_nonneg_right hv (by positivity)) _) (by norm_num))
    refine ⟨fz, by rw [show val x - (val c + val (x - c)) = -(val (x - c) - (val x - val c)) by ring, abs_neg]; exact er',
      fun h' => by linarith only [h, h', c0], ?_⟩
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fz) (-50) (by
      have a1 := (abs_le.1 er').2
      have a2 : -(val (x - c)) ≤ |val (x - c)| := neg_le_abs _
      have a3 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 / 2 ^ 40 / 2 - 1 / 2 ^ 57 := by norm_num
      exact a3.trans (by linarith only [a1, a2, h, h40]))
    exact ⟨m * 2 ^ 10, by rw [hm]; push_cast; norm_num; ring⟩

/-- **A row**: `s + l` against `F(x)`. -/
theorem cell_spec (f : Bool) {F : ℝ → ℝ} {ws : List ℕ} {wc w0 w1 δ a t m : ℕ} (hL : δ ≠ 0 → Lip F) {C : RowC}
    (hF : Tay F ((a : ℝ) / 2 ^ t) C) (h : cellOK ws wc w0 w1 δ a t m C = true) (hpos : ∀ x, 0 ≤ x → 0 < F x)
    {x : Binary64} (fx : Fin64 x) (x0 : 0 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x + δ + 1 / 2 ^ 45)
    (h1 : val x + δ ≤ dq w1) {c : Binary64} (hw : c = SL.word wc) :
    Fin64 (rowKerF f ws (x - c) (x - c)).1 ∧ Fin64 (rowKerF f ws (x - c) (x - c)).2 ∧
      |val (rowKerF f ws (x - c) (x - c)).1 + val (rowKerF f ws (x - c) (x - c)).2 - F (val x)| ≤ 164 / 2 ^ 62 * F (val x) ∧
      |val (rowKerF f ws (x - c) (x - c)).2| ≤ 1 / 2 ^ 9 * F (val x) ∧ 1 / 2 ^ 10 ≤ F (val x) ∧ F (val x) ≤ 2 ^ 16 := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hf⟩, hc⟩, ht⟩, g1, g2, g3, g4⟩, g5⟩, g6⟩, g7⟩, l0, l1, l2, m1⟩, n1, n2⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq hf)
  replace fc : Fin64 c := by rw [hw]; exact fc
  replace vc : val c = dq wc := by rw [hw]; exact vc
  have hcR : val c = (a : ℝ) / 2 ^ t := by rw [vc, hc]; push_cast; rfl
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  have g2' := (Rat.cast_le (K := ℝ)).2 g2
  have g3' := (Rat.cast_lt (K := ℝ)).2 g3
  have g6' := (Rat.cast_le (K := ℝ)).2 g6
  have g7' := (Rat.cast_le (K := ℝ)).2 g7
  push_cast at g1' g2' g3' g6' g7'
  rw [← vc] at g1' g3' g6' g7'
  have p45 : (1 : ℝ) / 2 ^ 45 ≤ 1 / 2 ^ 40 / 4 := by norm_num
  have p40 : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hr2 : val c ≤ 2 * val x ∧ 1 / 2 ^ 50 ≤ val x ∨ val x < val c / 2 ∧ val c ≤ 1 / 32 ∧ 1 / 2 ^ 40 ≤ val c := by
    rcases g5 with g | ⟨g, g8, g9, -⟩
    · have g' := (Rat.cast_le (K := ℝ)).2 g
      push_cast at g'
      rw [← vc] at g'
      left; constructor
      · linarith only [g', h0, p45, p40]
      · have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 / 4 := by norm_num
        linarith only [g', h0, p45, g3', this]
    · have g8' := (Rat.cast_le (K := ℝ)).2 g8
      have g9' := (Rat.cast_le (K := ℝ)).2 g9
      push_cast at g8' g9'
      rw [← vc] at g8' g9'
      rcases le_or_gt (val c / 2) (val x) with q | q
      · left
        have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 / 2 := by norm_num
        exact ⟨by linarith only [q], by linarith only [q, g9', this]⟩
      · exact .inr ⟨q, g8', g9'⟩
  obtain ⟨fz, ez, ex, hg⟩ := z_ok fx fc g3' x0 (by linarith only [g1', h1]) (by linarith only [g2', h1, hδ0]) hr2 hcR ht
  have p57 : (1 : ℝ) / 2 ^ 57 ≤ 1 / 2 ^ 40 / 4 := by norm_num
  obtain ⟨ez1, ez2⟩ := abs_le.1 ez
  have i1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val (x - c) := by linarith only [g6', h0, ez2, p45, p57, p40]
  have i2 : val (x - c) ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s := by linarith only [g7', h1, ez1, p57, p40]
  obtain ⟨f1, f2, e1, lo⟩ := TayRow.rowOK_spec f hF hr fz hg i1 i2
  rw [← hcR] at e1 lo
  -- the low part
  have hl : |val (rowKerF f ws (x - c) (x - c)).2| ≤ C.Lm / 2 ^ 256 ∧ |F (val c + val (x - c))| ≤ 2 ^ 15 := by
    simp only [TayRow.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hp, hk⟩, -⟩, -⟩ := hr
    have hs256 : C.s ≤ 256 := by
      simp only [TayRow.polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
    obtain ⟨hl, hz, hz1, -, k3⟩ := TayRow.polyOK_spec hF hp i1 i2
    have g := LogRow.zAV_good hs256 fz hz hg
    have := (LogRow.kerW_close f rowCfg_ok (by norm_num) hl hk g g hz1).2.2.2
    rw [pow_zero, mul_one] at this
    refine ⟨this, ?_⟩
    have n2' := (Rat.cast_le (K := ℝ)).2 n2
    push_cast at n2'
    have hP0 : (0 : ℝ) ≤ TayRow.errP C := by unfold TayRow.errP; push_cast; positivity
    have q1 := mul_le_mul_of_nonneg_right hz hP0
    have q2 := abs_pv_le (r := C.b / 2 ^ C.s) (s := val (x - c)) (by push_cast; exact hz) (rowPoly ws)
    rw [← hcR] at k3
    set V := F (val c + val (x - c))
    set p := pv (rowPoly ws) (val (x - c))
    have t1 := abs_add_le ((V - C.y / 2 ^ 120 - p) + (C.y : ℝ) / 2 ^ 120) p
    have t2 := abs_add_le (V - C.y / 2 ^ 120 - p) ((C.y : ℝ) / 2 ^ 120)
    rw [show V - C.y / 2 ^ 120 - p + (C.y : ℝ) / 2 ^ 120 + p = V by ring] at t1
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t2
    linarith only [t1, t2, k3, q1, q2, n2']
  obtain ⟨hl, hB⟩ := hl
  -- the value at `c + z` and at `x`
  have Fx := hpos (val x) x0
  set y := val c + val (x - c) with hy
  have hF2 : 0 < F y ∧ |F y - F (val x)| ≤ 1 / 2 ^ 55 * F (val x) ∧ (y = val x ∨ m ≤ 32) := by
    rcases hr2 with q | q
    · rw [ex q.1, sub_self, abs_zero]; exact ⟨Fx, mul_nonneg (by positivity) Fx.le, .inl rfl⟩
    · rcases g5 with g | ⟨g, -, -, g'⟩
      · exfalso
        have g' := (Rat.cast_le (K := ℝ)).2 g
        push_cast at g'
        rw [← vc] at g'
        linarith only [g', h0, p45, p40, q.1, g3']
      · have k := lip_abs (hL (by rintro rfl; rw [g] at g4; norm_num at g4)) ez Fx
        have : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 := by norm_num
        have k0 := mul_le_mul_of_nonneg_right this Fx.le
        exact ⟨by linarith only [(abs_le.1 k).1, k0, Fx], k, .inr g'⟩
  obtain ⟨Fy, k1, k2⟩ := hF2
  rw [abs_of_pos Fy] at lo
  have l1' : (C.E : ℝ) * 2 ^ 62 ≤ m * C.lo := by exact_mod_cast l1
  have l2' : 20 * (C.Lm : ℝ) * 2 ^ 110 ≤ 39 * C.lo * 2 ^ 256 := by exact_mod_cast l2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have b1 : (C.E : ℝ) / 2 ^ 100 ≤ m / 2 ^ 62 * F y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (l1'.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 62)
    field_simp
  have b2 : (C.Lm : ℝ) / 2 ^ 256 ≤ 39 / 20 / 2 ^ 10 * F y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := 20 * 2 ^ 110) (le_trans (le_of_eq (by ring)) (l2'.trans (le_of_eq ?_))) (by positivity)
    field_simp
  have k3 := (abs_le.1 k1).2
  have n1' : (2 : ℝ) ^ 91 ≤ C.lo := by exact_mod_cast n1
  have n3 : (1 : ℝ) / 2 ^ 9 ≤ F y := le_trans (by rw [le_div_iff₀ (by positivity)]; refine le_trans (le_of_eq (by norm_num)) n1') lo
  rw [abs_of_pos Fy] at hB
  have k4 := (abs_le.1 k1).1
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · rcases k2 with q | q
    · rw [q] at e1 b1
      refine e1.trans (b1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) Fx.le))
      exact_mod_cast m1
    · have q' : (m : ℝ) ≤ 32 := by exact_mod_cast q
      have t := abs_sub_le (val (rowKerF f ws (x - c) (x - c)).1 + val (rowKerF f ws (x - c) (x - c)).2) (F y) (F (val x))
      have b3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q' (by positivity : (0 : ℝ) ≤ 2 ^ 62)) Fy.le
      norm_num at b1 b3 k1 k3 t e1 ⊢
      linarith only [b1, b3, k1, k3, t, e1, Fx]
  · refine hl.trans (b2.trans ?_)
    norm_num at k3 ⊢
    linarith only [k3, Fx]
  · norm_num at k3 n3 ⊢
    linarith only [k3, n3, Fx]
  · norm_num at k4 hB ⊢
    linarith only [k4, hB, Fx]

end Mathri.Special.BesselI.F64
