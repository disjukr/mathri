/-
The trivial results of the binary64 `erf`, correctly rounded, by the rounding test of
`Mathri.IR.Exp.quickLin` in the arm of `erf_cr`'s first stage for the inputs outside its rows, so in
round-to-nearest:

* `2^-950 ≤ |x| < 2^-32`: `x·2/√π`, where both roundings agree;
* `|x| ≥ 6`: `±1 ± 2^-56`, which rounds to `±1`.

The other rounding modes and the other inputs are as they were.
-/
module

public import Mathri.F64.QuickLin
public import Mathri.Erf.F64.CR.Row.Spec
import Mathri.Erf.F64.Range
import Mathri.Exp2.F64.Rest
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.TwoSum
import Mathri.Real.Erf

@[expose] public section

namespace Mathri.Erf

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

/-- `ch = RN(2/√π)`, `lo` and `hi` around `2/√π - ch`; `±1` for a large `x`; `2^-950`, `2^-32` and `6`. -/
def erfLin : LinQ :=
  { ch := 0x3ff20dd750429b6d, lo := 0x3c71a63a914bed7f, hi := 0x3c71b63a9153ed80,
    hP := wOne64, uP := wOne64, hN := wOne64, uN := 0xbff0000000000000,
    L := 0x0490000000000000, S := 0x3df0000000000000, B := 0x4018000000000000 }

theorem erfLin_ok : erfLin.Ok := ⟨by decide, by decide, by decide⟩

private theorem vch : Fin64 (d64 erfLin.ch) ∧ val (d64 erfLin.ch) = 5081767996463981 / 4503599627370496 := by
  have := of_decodes (w := erfLin.ch) (q := 5081767996463981 / 4503599627370496) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (d64 erfLin.lo) ∧ val (d64 erfLin.lo) = 4967845080067455 / 2 ^ 108 := by
  have := of_decodes (w := erfLin.lo) (q := 4967845080067455 / 2 ^ 108) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vhi : Fin64 (d64 erfLin.hi) ∧ val (d64 erfLin.hi) = 38948728645595 / 2 ^ 101 := by
  have := of_decodes (w := erfLin.hi) (q := 38948728645595 / 2 ^ 101) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 100000 in
/-- `2/√π` between `ch + lo` and `ch + hi`, `2^-65` away from each. -/
private theorem k_encl :
    (5081767996463981 : ℝ) / 4503599627370496 + 4967845080067455 / 2 ^ 108 + 1 / 2 ^ 65 ≤
        2 / √Real.pi ∧
      2 / √Real.pi + 1 / 2 ^ 65 ≤
        (5081767996463981 : ℝ) / 4503599627370496 + 38948728645595 / 2 ^ 101 := by
  have h : (5081767996463981 / 4503599627370496 : ℚ) + 4967845080067455 / 2 ^ 108 + 1 / 2 ^ 65 ≤
        (erfK0Encl 130).lo ∧
      (erfK0Encl 130).hi + 1 / 2 ^ 65 ≤
        (5081767996463981 / 4503599627370496 : ℚ) + 38948728645595 / 2 ^ 101 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 h.1
  have h2 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast at h1 h2
  have c := erfK0Encl_contains 130
  unfold FloatLib.Numerics.RationalInterval.Contains at c
  exact ⟨h1.trans c.1, le_trans (by linarith only [c.2]) h2⟩

/-- `2/√π` between `1.128` and `1.129`. -/
private theorem k_bounds : 1128 / 1000 ≤ 2 / √Real.pi ∧ 2 / √Real.pi ≤ 1129 / 1000 := by
  obtain ⟨h1, h2⟩ := k_encl
  norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

/-- `erf X` against `2/√π·X` for a tiny `X`, and it is no smaller than `X`. -/
theorem erf_tiny {X : ℝ} (h : |X| < 1 / 2 ^ 32) :
    |erf X - 2 / √Real.pi * X| ≤ |X| * (15 / 16 / 2 ^ 65) ∧ |X| ≤ |erf X| := by
  have key : ∀ a : ℝ, 0 ≤ a → a < 1 / 2 ^ 32 →
      |erf a - 2 / √Real.pi * a| ≤ a * (15 / 16 / 2 ^ 65) := by
    intro a ha h1
    rcases ha.eq_or_lt with rfl | ha
    · simp
    have hs := erf_div_series ha 1
    have hT : pv (erfT 1) (a ^ 2) = 1 := by simp [erfT, pv]
    rw [hT] at hs
    norm_num at hs
    have e : erf a - 2 / √Real.pi * a =
        2 / √Real.pi * a * ((∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - 1) := by
      unfold FloatLib.Numerics.erf; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have ha2 : a ^ 2 ≤ 1 / 2 ^ 64 := by
      have := pow_le_pow_left₀ ha.le h1.le 2
      refine this.trans (le_of_eq ?_); norm_num
    have hk := k_bounds.2
    calc 2 / √Real.pi * a * |(∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a - 1|
        ≤ 1129 / 1000 * a * (a ^ 2 / 3) := by gcongr
      _ ≤ a * (15 / 16 / 2 ^ 65) := by
        have := mul_le_mul_of_nonneg_left ha2 ha.le
        norm_num at this ⊢; linarith only [this, ha]
  have hb : |erf X - 2 / √Real.pi * X| ≤ |X| * (15 / 16 / 2 ^ 65) := by
    rcases le_total 0 X with s | s
    · rw [abs_of_nonneg s] at h ⊢; exact key X s h
    · rw [abs_of_nonpos s] at h ⊢
      have := key (-X) (neg_nonneg.2 s) h
      rwa [erf_neg, mul_neg, ← neg_sub', abs_neg] at this
  refine ⟨hb, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub (2 / √Real.pi * X) (erf X)
  rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 / √Real.pi)] at h1
  have h2 := mul_le_mul_of_nonneg_right k_bounds.1 (abs_nonneg X)
  have aX := abs_nonneg X
  norm_num at h2 hb ⊢; linarith only [h1, h2, hb, aX]

/-- **What the block returns** on the inputs it takes: `erf x` rounded, as the first stage does
(`erfRow_acc`). -/
theorem erfLin_at {x : Binary64} (h : LinTakes erfLin x) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 (linY erfLin x) ∧
      val (linY erfLin x) = Model.roundAt fmt (erf (val x)) ∧ val (linY erfLin x) ≠ 0 ∧
      |val (linY erfLin x)| ≤ 8 := by
  obtain ⟨hx, c⟩ := linTakes_spec erfLin_ok (by decide) h
  have wL : wordAbs erfLin.L = 1 / 2 ^ 950 := by unfold wordAbs erfLin; norm_num
  have wS : wordAbs erfLin.S = 1 / 2 ^ 32 := by unfold wordAbs erfLin; norm_num
  have wB : wordAbs erfLin.B = 6 := by unfold wordAbs erfLin; norm_num
  rcases c with ⟨t, h0, h1⟩ | ⟨f, hB⟩
  · rw [wL] at h0
    rw [wS] at h1
    have h1' : |val x| ≤ 1 := h1.le.trans (by norm_num)
    obtain ⟨n1, n2⟩ := erf_tiny h1
    obtain ⟨fy, vy⟩ := linY_tiny (p := erfLin) erfLin_ok (c := 2 / √Real.pi) (v := erf (val x)) vch vlo vhi
      (by norm_num) (by norm_num) (by norm_num) k_encl.1 k_encl.2 hx t h0 h1' n1 h.2
    have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at h0; norm_num at h0
    have hv1 : |erf (val x)| ≤ 2 := by
      have a := abs_sub_abs_le_abs_sub (erf (val x)) (2 / √Real.pi * val x)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / √Real.pi)] at a
      have b := mul_le_mul k_bounds.2 h1' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1129 / 1000)
      norm_num at a b n1 h1' ⊢; linarith only [a, b, n1, h1']
    have he := roundAt_err (erf (val x))
    have hu : (u : ℝ) ≤ 1 / 4 := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 2 ^ 1000 := η_le'
    have hsmall : u * |erf (val x)| ≤ |erf (val x)| / 4 := by
      have := mul_le_mul_of_nonneg_right hu (abs_nonneg (erf (val x)))
      linarith only [this]
    refine ⟨hx, hx0, fy, vy, fun hz => ?_, ?_⟩
    · rw [vy] at hz
      rw [hz, zero_sub, abs_neg] at he
      have : (1 : ℝ) / 2 ^ 1000 < 1 / 2 ^ 950 / 2 := by norm_num
      have h950 := h0.trans n2
      norm_num only at he hsmall hη this h950
      linarith only [he, hsmall, hη, this, h950]
    · rw [vy]
      have a := abs_sub_abs_le_abs_sub (Model.roundAt fmt (erf (val x))) (erf (val x))
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
      norm_num only at a he hsmall hv1 hη this ⊢
      linarith only [a, he, hsmall, hv1, hη, this]
  · rw [wB] at hB
    have e := linY_far erfLin_ok f
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by decide) f.1
    have hsgn := sign_word hx h0
    have hx0 : val x ≠ 0 := fun ev => by rw [ev, abs_zero] at hB; norm_num at hB
    -- `RN(erf a) = 1` for `a ≥ 6`
    have one : ∀ a : ℝ, 6 ≤ a → Model.roundAt fmt (erf a) = 1 := by
      intro a ha
      obtain ⟨h1, h2⟩ := erf_big64 (le_trans (by norm_num : (95 : ℝ) / 16 ≤ 6) ha)
      refine Mathri.Exp2.round_one (by linarith only [h1]) ?_
      have : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
      linarith only [h2, this]
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [abs_of_pos (hsgn.1 hp)] at hB
      rw [ite_eq_left hp, show ExecFloat.Binary.fma (d64 erfLin.hP) (d64 erfLin.uP)
        (d64 erfLin.uP * d64 erfLin.lo) = d64 wOne64 by decide +kernel] at e
      have m := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
      have mv : val (d64 wOne64) = 1 := m.2.trans (by norm_num)
      rw [e]
      exact ⟨hx, hx0, m.1, mv.trans (one _ hB).symm, by rw [mv]; norm_num, by rw [mv]; norm_num⟩
    · have hn := hsgn.2 (by have := toNatBits_lt64 x; omega)
      rw [abs_of_neg hn] at hB
      rw [ite_eq_right hp, show ExecFloat.Binary.fma (d64 erfLin.hN) (d64 erfLin.uN)
        (d64 erfLin.uN * d64 erfLin.lo) = d64 0xbff0000000000000 by decide +kernel] at e
      have m := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
      have mv : val (d64 0xbff0000000000000) = -1 := m.2.trans (by norm_num)
      rw [e]
      have r : Model.roundAt fmt (erf (val x)) = -1 := by
        rw [show val x = -(-val x) by ring, erf_neg, rn_neg, one _ hB]
      exact ⟨hx, hx0, m.1, mv.trans r.symm, by rw [mv]; norm_num, by rw [mv]; norm_num⟩

/-! ## The program -/

/-- `erfRowFn` with the block before the call for the inputs outside the rows. -/
def erfRowLinFn (f : Bool) (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) : Fn1D :=
  rowRn name dir ((erfRowIR f T g cold dir).quickLin erfLin .zero) g

private theorem erfRowLinFn_cases (f : Bool) (T : List (BitVec 64)) (cold dir : String) (g : Fn1D)
    (name : String) (x : Binary64) :
    (erfRowLinFn f T cold dir g name).run x = (erfRowFn f T cold dir g name).run x ∨
      LinTakes erfLin x ∧ (erfRowLinFn f T cold dir g name).run x = linY erfLin x := by
  rw [erfRowFn_run, ← erfRowIR_eval f T g cold dir x]
  exact quickLin_evalP erfLin_ok _ x (erfRowIR f T g cold dir) .zero _ rfl |>.imp_right
    fun h => ⟨h.1, eq_of_heq h.2⟩

/-- **`erf_cr` with the block in round-to-nearest.** -/
theorem erfRowLin_spec (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D} (hg : ErfSpec64CR g.run)
    (cold dir name : String) : ErfSpec64CR (erfRowLinFn f T cold dir g name).run := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := erfRow_spec f h hg cold dir name
  have key := erfRowLinFn_cases f T cold dir g name
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) →
      (erfRowLinFn f T cold dir g name).run x = (erfRowFn f T cold dir g name).run x := fun x hx =>
    (key x).resolve_right fun c => hx ⟨(erfLin_at c.1).1, (erfLin_at c.1).2.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact g1 x hx
    · rw [e]; exact ⟨(erfLin_at c).2.2.1, (erfLin_at c).2.2.2.1⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

/-- **`erf_cr` with the block in every mode.** -/
theorem erfRowLin_isRound (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {g : Fn1D}
    (hg : ∀ (m : Mode) {x : Binary64}, Fin64 x → erf (val x) ≠ 0 → IsRound m (erf (val x)) (g.runM m x))
    (cold dir name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (h0 : erf (val x) ≠ 0) :
    IsRound m (erf (val x)) ((erfRowLinFn f T cold dir g name).runM m x) := by
  have old := erfRow_isRound f h hg cold dir name m hx h0
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1D.runM_nearest] at old ⊢
    rcases erfRowLinFn_cases f T cold dir g name x with e | ⟨c, e⟩
    · rw [e]; exact old
    · obtain ⟨-, -, e1, e2, e3, e4⟩ := erfLin_at c
      rw [e]
      unfold IsRound
      rw [ite_eq_left (by
        rw [← e2]; refine e4.trans ?_
        rw [maxR, posMax_eq]; norm_num)]
      exact ⟨e1, e2, fun h => absurd (e2.trans h) e3⟩
  · unfold erfRowLinFn
    unfold erfRowFn at old
    rw [rowRn_runM name dir hm] at old ⊢
    exact old

/-- No run fails if none of `g` does. -/
theorem erfRowLinFn_noFail (f : Bool) (T : List (BitVec 64)) (cold dir : String) {g : Fn1D} (name : String)
    (hg : ∀ x, g.fails x = false) (x : Binary64) : (erfRowLinFn f T cold dir g name).fails x = false := by
  have h := erfRowFn_noFail f T cold dir name hg x
  unfold Fn1D.fails erfRowFn rowRn at h
  unfold Fn1D.fails erfRowLinFn rowRn
  simp only [Exp.failsP, Exp.evalP, Bool.false_or, ite_true] at h ⊢
  exact quickLin_failsP _ _ _ _ _ h

end Mathri.Erf
