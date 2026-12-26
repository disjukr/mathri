/-
The trivial results of binary64 `hypot`: for finite `x`, `y` whose words of `|x|` and `|y|` differ by more
than `56·2^52` (the exponents by 56 or more, or one is zero and the other at least `2^-967`), the smaller is
below `2^-54` of the larger, and `RN(√(x² + y²))` is `RN(|x| + |y|)`: one addition, no select. One comparison
of words tells these pairs, mostly true over pairs of all magnitudes, and false for infinities and NaN. The
addition is exact only for a zero, as the norm is, and does not underflow or overflow.
-/
module

public import Mathri.IR.Quick
public import Mathri.Hypot.Promise
public import Mathri.Hypot.F64.Fn
import Mathri.Hypot.F64.CR.Clamp
import Mathri.F64.Interval
import Mathri.F64.Ovf
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Hypot.F64.Coarse
import Mathri.F64.Class
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The word of `|x|` (`x` is variable 1). -/
def qwxE {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .u64 := .and (.bits64 x) (.word 0x7fffffffffffffff#64)

/-- Both finite, and the words of `|x|`, `|y|` more than `56·2^52` apart: the sign bit of one word. -/
def quickCondE : Exp [.f64, .f64] .bool :=
  .let_ "wx" (qwxE (v# 1))
  (.let_ "wy" (qwxE (v# 1))
  (.let_ "d" (.isub (v# 1) (v# 0))
    (.ult (.word 0x7fffffffffffffff#64)
      (.and (.or (.isub (.word 0x0380000000000000#64) (v# 0)) (.iadd (.word 0x0380000000000000#64) (v# 0)))
        (.and (.isub (v# 2) (.word 0x7ff0000000000000#64)) (.isub (v# 1) (.word 0x7ff0000000000000#64)))))))

/-- `|x| + |y|`. -/
def quickValE : Exp [.f64, .f64] .f64 :=
  .add64 (.ofBits64 (qwxE (v# 1))) (.ofBits64 (qwxE (v# 0)))

/-- The trivial results of `hypot`. -/
def hypotQuick : Quick [.f64, .f64] .f64 := ⟨quickCondE, quickValE⟩

private theorem msb_iff (t : BitVec 64) : t.msb = true ↔ 9223372036854775808 ≤ t.toNat := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq]

private theorem inf_msb (a : BitVec 64) (ha : a.toNat < 9223372036854775808) :
    (a - 0x7ff0000000000000#64).msb = true ↔ a.toNat < 9218868437227405312 := by
  rw [msb_iff, BitVec.toNat_sub, show (0x7ff0000000000000#64).toNat = 9218868437227405312 from rfl]
  omega

private theorem far_msb (d : BitVec 64) (k : Nat) (hk : d.toNat = k) :
    ((0x0380000000000000#64 - d) ||| (0x0380000000000000#64 + d)).msb = true ↔
      9223372036854775808 ≤ (18446744073709551616 - k + 252201579132747776) % 18446744073709551616 ∨
        9223372036854775808 ≤ (252201579132747776 + k) % 18446744073709551616 := by
  rw [BitVec.msb_or, Bool.or_eq_true, msb_iff, msb_iff, BitVec.toNat_sub, BitVec.toNat_add, hk,
    show (0x0380000000000000#64).toNat = 252201579132747776 from rfl]

private theorem gap_word (a b : BitVec 64) (ha : a.toNat < 9223372036854775808)
    (hb : b.toNat < 9223372036854775808) :
    (0x7fffffffffffffff#64).toNat <
      (((0x0380000000000000#64 - (a - b)) ||| (0x0380000000000000#64 + (a - b))) &&&
        ((a - 0x7ff0000000000000#64) &&& (b - 0x7ff0000000000000#64))).toNat ↔
    a.toNat < 9218868437227405312 ∧ b.toNat < 9218868437227405312 ∧
      (a.toNat + 252201579132747776 < b.toNat ∨ b.toNat + 252201579132747776 < a.toNat) := by
  have msb : ∀ t : BitVec 64, (0x7fffffffffffffff#64).toNat < t.toNat ↔ t.msb = true := fun t => by
    rw [msb_iff]; exact Nat.lt_iff_add_one_le
  refine (msb _).trans ?_
  have hd : (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat
      else 18446744073709551616 - (b.toNat - a.toNat) := by
    rw [BitVec.toNat_sub]; split_ifs <;> omega
  rw [BitVec.msb_and, BitVec.msb_and, Bool.and_eq_true, Bool.and_eq_true, far_msb _ _ hd,
    inf_msb a ha, inf_msb b hb]
  have far : a.toNat < 9218868437227405312 → b.toNat < 9218868437227405312 →
      ((9223372036854775808 ≤ (18446744073709551616 - (if b.toNat ≤ a.toNat then a.toNat - b.toNat
            else 18446744073709551616 - (b.toNat - a.toNat)) + 252201579132747776) % 18446744073709551616 ∨
          9223372036854775808 ≤ (252201579132747776 + (if b.toNat ≤ a.toNat then a.toNat - b.toNat
            else 18446744073709551616 - (b.toNat - a.toNat))) % 18446744073709551616) ↔
        (a.toNat + 252201579132747776 < b.toNat ∨ b.toNat + 252201579132747776 < a.toNat)) := by
    generalize a.toNat = m
    generalize b.toNat = n
    intro h1 h2
    split_ifs with h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      have e1 : (18446744073709551616 - k + 252201579132747776) % 18446744073709551616 =
          if k ≤ 252201579132747776 then 252201579132747776 - k
          else 18446744073709551616 - (k - 252201579132747776) := by
        split_ifs <;> omega
      rw [e1, Nat.mod_eq_of_lt (by omega : 252201579132747776 + k < 18446744073709551616)]
      split_ifs <;> omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_le h))
      rw [Nat.add_sub_cancel_left]
      have e1 : 18446744073709551616 - (18446744073709551616 - k) = k := by omega
      have e2 : (252201579132747776 + (18446744073709551616 - k)) % 18446744073709551616 =
          if k ≤ 252201579132747776 then 252201579132747776 - k
          else 18446744073709551616 - (k - 252201579132747776) := by
        split_ifs <;> omega
      rw [e1, e2, Nat.mod_eq_of_lt (by omega : k + 252201579132747776 < 18446744073709551616)]
      split_ifs <;> omega
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h1, h2, (far h1 h2).1 h⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨(far h1 h2).2 h, h1, h2⟩

private theorem qwx_toNat (x : Binary64) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have := toNatBits_lt64 x
  unfold wAbs
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **What the condition says.** -/
theorem quickCondE_iff (pool : ℕ → Binary32) (x y : Binary64) :
    quickCondE.evalM .nearest pool (.cons y (.cons x .nil)) = true ↔
      (wAbs x).toNat < 0x7ff0000000000000 ∧ (wAbs y).toNat < 0x7ff0000000000000 ∧
        ((wAbs x).toNat + 56 * 2 ^ 52 < (wAbs y).toNat ∨ (wAbs y).toNat + 56 * 2 ^ 52 < (wAbs x).toNat) := by
  have e : quickCondE.evalM .nearest pool (.cons y (.cons x .nil)) =
      decide ((0x7fffffffffffffff#64).toNat <
        (((0x0380000000000000#64 - (wAbs x - wAbs y)) ||| (0x0380000000000000#64 + (wAbs x - wAbs y))) &&&
          ((wAbs x - 0x7ff0000000000000#64) &&& (wAbs y - 0x7ff0000000000000#64))).toNat) := by
    rw [Exp.evalM_nearest]; rfl
  rw [e, decide_eq_true_eq, show 56 * 2 ^ 52 = 252201579132747776 from rfl,
    show (0x7ff0000000000000 : ℕ) = 9218868437227405312 from rfl]
  exact gap_word _ _ (by rw [qwx_toNat]; exact Nat.mod_lt _ (by norm_num))
    (by rw [qwx_toNat]; exact Nat.mod_lt _ (by norm_num))

theorem quickValE_eval (pool : ℕ → Binary32) (x y : Binary64) :
    quickValE.evalM .nearest pool (.cons y (.cons x .nil)) = absW x + absW y := by
  rw [Exp.evalM_nearest]; rfl

/-- On the grid point `X` of the binade `E`, a `Y` below `2^(E-55)` changes neither the norm nor the sum
after rounding. -/
private theorem gap_rn {X Y : ℝ} {E : ℤ} (gX : OnGrid X) (h1 : (2 : ℝ) ^ E ≤ X) (h2 : X < 2 ^ (E + 1))
    (hY0 : 0 ≤ Y) (hY : Y < 2 ^ (E - 55)) :
    Real.sqrt (X ^ 2 + Y ^ 2) < X + 2 ^ (E - 53) ∧
      Model.roundAt fmt (Real.sqrt (X ^ 2 + Y ^ 2)) = X ∧ Model.roundAt fmt (X + Y) = X := by
  have hX0 : 0 < X := (two_zpow_pos _).trans_le h1
  have c := clamp_rn gX h1 hY0 (hY.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  refine ⟨c.1, c.2, le_antisymm ?_ (rn_ge gX (by linarith only [hY0]))⟩
  have hp := two_zpow_pos (E - 55)
  have e1 : (2 : ℝ) ^ (E + 1) = 2 ^ 56 * 2 ^ (E - 55) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ (E - 26) = 2 ^ 29 * 2 ^ (E - 55) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hZ : Real.sqrt (2 * X * Y + Y ^ 2) < 2 ^ (E - 26) := by
    rw [Real.sqrt_lt' (two_zpow_pos _), e2]
    rw [e1] at h2
    generalize (2 : ℝ) ^ (E - 55) = q at h2 hY hp ⊢
    have m1 : X * Y ≤ 2 ^ 56 * q * q := mul_le_mul h2.le hY.le hY0 (by positivity)
    have m2 : Y * Y ≤ q * q := mul_le_mul hY.le hY.le hY0 hp.le
    have m3 := mul_pos hp hp
    linarith only [m1, m2, m3]
  have c' := clamp_rn gX h1 (Real.sqrt_nonneg _) hZ
  have e : Real.sqrt (X ^ 2 + Real.sqrt (2 * X * Y + Y ^ 2) ^ 2) = X + Y := by
    rw [Real.sq_sqrt (by have := mul_nonneg hX0.le hY0; linarith only [this, sq_nonneg Y]),
      show X ^ 2 + (2 * X * Y + Y ^ 2) = (X + Y) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith only [hX0, hY0])
  rw [e] at c'
  exact c'.2.le

/-- A sum that rounds to a finite value is finite. -/
private theorem add_fin_of_rn {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |Model.roundAt fmt (val a + val b)| ≤ (Model.posMaxFinite fmt).toReal) : Fin64 (a + b) := by
  obtain ⟨d, hd, hdv⟩ := add_dyadic ha hb
  rw [← hdv] at h
  obtain ⟨h1, -⟩ := (Model.roundDyadic_spec fmt d).1 h
  unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact h1

private theorem abs_val_qwx {x : Binary64} (hx : Fin64 x) : |val x| = wordVal (wAbs x).toNat := by
  rw [← val_abs hx, val_eq_wordVal (abs_fin hx) (by rw [toNatBits_abs64]; omega), toNatBits_abs64, qwx_toNat]

/-- The larger `a`, the smaller `b`, as words of the absolute values. -/
private theorem gap_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : (wAbs b).toNat + 56 * 2 ^ 52 < (wAbs a).toNat) (ha : (wAbs a).toNat < 0x7ff0000000000000) :
    0 < Real.sqrt (|val a| ^ 2 + |val b| ^ 2) ∧
      Real.sqrt (|val a| ^ 2 + |val b| ^ 2) < ovf64 ∧
      Model.roundAt fmt (Real.sqrt (|val a| ^ 2 + |val b| ^ 2)) = |val a| ∧
      Model.roundAt fmt (|val a| + |val b|) = |val a| := by
  rw [abs_val_qwx fa, abs_val_qwx fb]
  have gX : OnGrid (wordVal (wAbs a).toNat) := by
    rw [← abs_val_qwx fa, ← val_abs fa]; exact onGrid_val (abs_fin fa)
  have hmax : wordVal (wAbs a).toNat ≤ max64 := by
    rw [← abs_val_qwx fa, max64_eq]; exact abs_val_le_max fa
  have hY0 : 0 ≤ wordVal (wAbs b).toNat := by rw [← abs_val_qwx fb]; exact abs_nonneg _
  have hX : wordVal (wAbs a).toNat = wordAbs (wAbs a).toNat := by
    unfold wordVal; rw [ite_eq_right (by omega)]
  have bX := wordAbs_bounds (wAbs a).toNat
  rw [← hX] at bX
  have hY : wordVal (wAbs b).toNat < 2 ^ ((((wAbs a).toNat / 2 ^ 52 : ℕ) : ℤ) - 1023 - 55) := by
    have k := wordVal_lt (show (wAbs b).toNat < ((wAbs a).toNat / 2 ^ 52 - 55) * 2 ^ 52 by omega)
    refine k.trans_le (le_of_eq ?_)
    unfold wordVal
    rw [ite_eq_right (by omega)]
    unfold wordAbs
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; omega
  have hE : (((wAbs a).toNat / 2 ^ 52 : ℕ) : ℤ) ≤ 2046 := by omega
  have h2 : wordVal (wAbs a).toNat < 2 ^ ((((wAbs a).toNat / 2 ^ 52 : ℕ) : ℤ) - 1023 + 1) := by
    refine bX.2.trans_le (le_of_eq ?_)
    congr 1; omega
  obtain ⟨c1, c2, c3⟩ := gap_rn gX bX.1 h2 hY0 hY
  have hX0 : 0 < wordVal (wAbs a).toNat := (two_zpow_pos _).trans_le bX.1
  refine ⟨Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hX0 2) (sq_nonneg _)), ?_, c2, c3⟩
  have hu : (2 : ℝ) ^ ((((wAbs a).toNat / 2 ^ 52 : ℕ) : ℤ) - 1023 - 53) ≤ 2 ^ (970 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e : ovf64 = max64 + 2 ^ (970 : ℤ) := by
    rw [ovf64_def, max64_def, zpow_ofNat]
    norm_num
  rw [e]
  exact c1.trans_le (add_le_add hmax hu)

/-- **The trivial results are correctly rounded.** -/
theorem hypotQuick_isRound {pool : ℕ → Binary32} {x y : Binary64}
    (h : hypotQuick.cond.evalM .nearest pool (.cons y (.cons x .nil)) = true) :
    Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ norm (val x) (val y) < ovf64 ∧
      Fin64 (hypotQuick.val.evalM .nearest pool (.cons y (.cons x .nil))) ∧
      val (hypotQuick.val.evalM .nearest pool (.cons y (.cons x .nil))) =
        Model.roundAt fmt (norm (val x) (val y)) := by
  obtain ⟨hx, hy, hg⟩ := (quickCondE_iff pool x y).1 h
  have fx : Fin64 x := (fin_iff_wAbs x).2 hx
  have fy : Fin64 y := (fin_iff_wAbs y).2 hy
  change _ ∧ _ ∧ _ ∧ _ ∧ Fin64 (quickValE.evalM .nearest pool _) ∧ val (quickValE.evalM .nearest pool _) = _
  rw [quickValE_eval]
  obtain ⟨fa, va⟩ := absW_spec fx
  obtain ⟨fb, vb⟩ := absW_spec fy
  have hN : norm (val x) (val y) = Real.sqrt (|val x| ^ 2 + |val y| ^ 2) := by
    unfold norm; rw [sq_abs, sq_abs]
  have key : 0 < norm (val x) (val y) ∧ norm (val x) (val y) < ovf64 ∧
      Model.roundAt fmt (val (absW x) + val (absW y)) = Model.roundAt fmt (norm (val x) (val y)) ∧
      |Model.roundAt fmt (val (absW x) + val (absW y))| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [va, vb, hN]
    rcases hg with hg | hg
    · obtain ⟨p, o, r1, r2⟩ := gap_spec fy fx hg hy
      rw [add_comm (|val y| ^ 2)] at p o r1
      rw [add_comm (|val y|)] at r2
      exact ⟨p, o, r2.trans r1.symm, by rw [r2, abs_abs]; exact abs_val_le_max fy⟩
    · obtain ⟨p, o, r1, r2⟩ := gap_spec fx fy hg hx
      exact ⟨p, o, r2.trans r1.symm, by rw [r2, abs_abs]; exact abs_val_le_max fx⟩
  obtain ⟨p, o, r, m⟩ := key
  have f := add_fin_of_rn fa fb m
  exact ⟨fx, fy, p, o, f, (add_val f).trans r⟩

/-- **A program of `hypot` keeps its promise** with the trivial results in front of a slow path, at any
accuracy from correct rounding down. -/
theorem hypotQuick_sound {f g : Fn2D} (hq : f.QuickOr g hypotQuick) :
    ∀ {a : Acc}, Acc.cr.le a → hypot.promise f a → hypot.promise g a := by
  have key : ∀ x y : Binary64, g.run x y = f.run x y ∨
      Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ norm (val x) (val y) < ovf64 ∧ Fin64 (g.run x y) ∧
        val (g.run x y) = Model.roundAt fmt (norm (val x) (val y)) := by
    intro x y
    refine (hq x y).imp id fun ⟨hc, e⟩ => ?_
    rw [e]
    exact hypotQuick_isRound hc
  have ends : HypotSpecEnds64 f.run → HypotSpecEnds64 g.run := by
    intro ⟨h1, h2, h3⟩
    have ninf : ∀ {x : Binary64}, IsInf64 x → ¬ Fin64 x := by
      rintro x (h | h) <;> subst h <;> decide
    refine ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩
    · rcases key x y with e | ⟨fx, fy, -⟩
      · rw [e]; exact h1 x y h
      · exact (h.elim (fun h => ninf h fx) fun h => ninf h fy).elim
    · rcases key x y with e | ⟨fx, fy, -⟩
      · rw [e]; exact h2 x y h h'
      · exact (h.elim (fun h => F64.nan_not_fin h fx) fun h => F64.nan_not_fin h fy).elim
    · rcases key x y with e | ⟨-, -, p, -⟩
      · rw [e]; exact h3 x y fx fy hx hy
      · rw [hx, hy] at p
        simp [norm] at p
  intro a ha h
  cases a with
  | cr =>
    refine ⟨fun x y fx fy hv => ?_, fun x y fx fy hv => ?_, ends h.2.2⟩
    · rcases key x y with e | ⟨-, -, -, -, f, r⟩
      · rw [e]; exact h.1 x y fx fy hv
      · exact ⟨f, r⟩
    · rcases key x y with e | ⟨-, -, -, o, -⟩
      · rw [e]; exact h.2.1 x y fx fy hv
      · exact absurd hv (not_le.2 o)
  | p n =>
    refine ⟨fun x y fx fy => ?_, ends h.2⟩
    rcases key x y with e | ⟨-, -, -, -, f, r⟩
    · rw [e]; exact h.1 x y fx fy
    · exact .inl (F64.close_of_rn ⟨f, r⟩ ha)

end Mathri.Hypot.F64
