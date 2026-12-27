/-
The two endings of the binary32 powers that run in the caller's mode `m`, on a finite binary64 `t`
within `2^-45·|X|` of the exponent `X` of the result `2^X`:

* `pnM`: `E = expM m t` rounded to binary32 on the words; `+0` and `+∞` far out. NaN, or within
  `2^p` ulp for every `p ≥ 0` (`pnM_spec`);
* `crM`: `s·E·(1 - 2^-37)` and `s·E·(1 + 2^-37)` rounded in `m`, and their common value where they
  agree, `fb` where they do not; far out `rnd` of `2^-200` or `2^200` in `m`. NaN, or `2^X` rounded
  in `m` where `fb` is (`crM_spec`), with the sign `s = ±1` of the power. A subnormal or huge result
  is left to `fb`: rounding an inexact end there could raise underflow or overflow before the value
  is left undecided.
-/
module

public import Mathri.Pow.F32.AnyMode.Exp
public import Mathri.Pow.Spec
public import Mathri.F32.Directed
public import Mathri.Exp2.F32.CR.Fn
import Mathri.Pow.F32.FastCore
import Mathri.Exp2.F32.CR.Spec
import Mathri.F32.RndW
import Mathri.F32.Class
import Mathri.F32.CellNeg
import Mathri.F64.EFT
import Mathri.F64.ModeRound
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F32.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `128 + 2^-6`: from it up the result overflows. -/
def wOvf : Nat := 0x4060008000000000
/-- `-150 - 2^-6`: below it the result is below half the least binary32. -/
def wUnd : Nat := 0xc062c08000000000
/-- `2^128·(1 - 2^-20)`: below it `E` and `E·(1 + 2^-37)` round within the finite binary32. -/
def wTop : Nat := 0x47efffff00000000 - 0x100000000
/-- `2^-126·(1 + 2^-20)`: from it up both ends are normal, so their rounding raises no underflow. -/
def wSub : Nat := 0x3810000100000000
/-- `1 - 2^-37` and `1 + 2^-37`. -/
def wLoE : Nat := 0x3fefffffffff0000
def wHiE : Nat := 0x3ff0000000008000

/-- `2^-60`, `1 - 2^-40` and `1 + 2^-40`. -/
def wSqT : Nat := 0x3c30000000000000
def wDn : Nat := 0x3fefffffffffe000
def wUp : Nat := 0x3ff0000000001000

/-- The undecided result. -/
def nanF : Binary32 := ExecFloat.Binary.ofNatBits 0x7fc00000

theorem nanF_isNaN : ExecFloat.Binary.isNaN nanF = true := by decide +kernel

/-- The faithful ending. -/
def pnM (m : Mode) (t : Binary64) : Binary32 :=
  if t < f64w wOvf then
    if t < f64w wUnd then ExecFloat.Binary.ofNatBits 0
    else if expM m t < f64w wTop then Mathri.F32.rndWF (expM m t) else nanF
  else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat

/-- The correctly rounded ending with the sign `s` (`±1`), `fb` where the two ends differ. -/
def crM (m : Mode) (s : Binary64) (fb : Binary32) (t : Binary64) : Binary32 :=
  if mul64M m t t < f64w wSqT then
    if t < f64w 0 then rndM m (mul64M m (f64w wDn) s) else rndM m (mul64M m (f64w wUp) s)
  else if t < f64w wOvf then
    if t < f64w wUnd then rndM m (mul64M m (f64w wCPTiny) s)
    else
      let E := expM m t
      if mul64M m E (f64w wHiE) < f64w wTop then
        if E < f64w wSub then fb
        else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
              (rndM m (mul64M m (mul64M m E (f64w wLoE)) s))) =
            BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
              (rndM m (mul64M m (mul64M m E (f64w wHiE)) s)))
        then rndM m (mul64M m (mul64M m E (f64w wLoE)) s) else fb
      else fb
  else rndM m (mul64M m (f64w wCPBig) s)

/-- `1` and `-1`. -/
def wOne : Nat := 0x3ff0000000000000
def wMOne : Nat := 0xbff0000000000000

/-- A sign: `1` or `-1`. -/
def SignW (s : Binary64) : Prop := s = f64w wOne ∨ s = f64w wMOne

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (f64w w) ∧ val (f64w w) = (q : ℝ) := of_decodes h

theorem ovf_val : Fin64 (f64w wOvf) ∧ val (f64w wOvf) = 128 + 1 / 2 ^ 6 := by
  have := cst (w := wOvf) (q := 8193 / 64) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩; norm_num

theorem und_val : Fin64 (f64w wUnd) ∧ val (f64w wUnd) = -150 - 1 / 2 ^ 6 := by
  have := cst (w := wUnd) (q := -9601 / 64) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩; norm_num

private theorem top_val : Fin64 (f64w wTop) ∧ val (f64w wTop) = 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
  have := cst (w := wTop) (q := 2 ^ 128 - 2 ^ 108) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩; push_cast; norm_num

theorem lo_val : Fin64 (f64w wLoE) ∧ val (f64w wLoE) = 1 - 1 / 2 ^ 37 := by
  have := cst (w := wLoE) (q := 1 - 1 / 2 ^ 37) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩; push_cast; ring

theorem hi_val : Fin64 (f64w wHiE) ∧ val (f64w wHiE) = 1 + 1 / 2 ^ 37 := by
  have := cst (w := wHiE) (q := 1 + 1 / 2 ^ 37) (by decide +kernel)
  refine ⟨this.1, this.2.trans ?_⟩; push_cast; ring

/-- From `t ≥ 128 + 2^-6`, the exponent is at least `128`. -/
theorem big_X {t X : ℝ} (h : |t - X| ≤ 1 / 2 ^ 45 * |X|) (ht : 128 + 1 / 2 ^ 6 ≤ t) :
    128 ≤ X := by
  obtain ⟨a, b⟩ := abs_le.1 h
  rcases le_total 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at a b; norm_num at a b ht ⊢; linarith only [a, b, ht]
  · rw [abs_of_nonpos h0] at a b; norm_num at a b ht ⊢; linarith only [a, b, ht, h0]

theorem small_X {t X : ℝ} (h : |t - X| ≤ 1 / 2 ^ 45 * |X|) (ht : t < -150 - 1 / 2 ^ 6) :
    X < -150 := by
  obtain ⟨a, b⟩ := abs_le.1 h
  rcases le_total 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at a b; norm_num at a b ht ⊢; linarith only [a, b, ht, h0]
  · rw [abs_of_nonpos h0] at a b; norm_num at a b ht ⊢; linarith only [a, b, ht, h0]

/-- Between the two, `E` is within `2^-38` of `2^X`, relatively to it. -/
theorem mid_E (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t)
    (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) (hlo : -150 - 1 / 2 ^ 6 ≤ val t)
    (hhi : val t < 128 + 1 / 2 ^ 6) :
    Fin64 (expM m t) ∧ |val (expM m t) - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 38 * (2 : ℝ) ^ X ∧
      (2 : ℝ) ^ (-152 : ℝ) ≤ (2 : ℝ) ^ X := by
  norm_num only at hlo hhi
  have hX : -151 ≤ X ∧ X ≤ 129 := by
    obtain ⟨a, b⟩ := abs_le.1 h
    rcases le_total 0 X with h0 | h0
    · rw [abs_of_nonneg h0] at a b; norm_num at a b
      constructor <;> linarith only [a, b, hlo, hhi, h0]
    · rw [abs_of_nonpos h0] at a b; norm_num at a b
      constructor <;> linarith only [a, b, hlo, hhi, h0]
  have aX : |X| ≤ 151 := abs_le.2 ⟨by linarith only [hX.1], by
    obtain ⟨a, b⟩ := abs_le.1 h
    rcases le_total 0 X with h0 | h0
    · rw [abs_of_nonneg h0] at a b; norm_num at a b; linarith only [a, b, hhi, h0]
    · linarith only [h0]⟩
  have d : |val t - X| ≤ 151 / 2 ^ 45 := h.trans (by linarith only [aX])
  obtain ⟨f, e⟩ := expM_spec m ft (by linarith only [hlo]) (by linarith only [hhi])
  have n := Fast.pow_near (d := val t - X) (d.trans (by norm_num))
  have p := Mathri.Real.two_rpow_pos X
  have q : (2 : ℝ) ^ val t - (2 : ℝ) ^ X = (2 : ℝ) ^ X * ((2 : ℝ) ^ (val t - X) - 1) := by
    rw [mul_sub, ← Mathri.Real.two_rpow_add, mul_one]; congr 2; ring
  have r : |(2 : ℝ) ^ val t - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X * (106 / 2 ^ 45) := by
    rw [q, abs_mul, abs_of_pos p]
    refine mul_le_mul_of_nonneg_left (n.trans ?_) p.le
    exact (mul_le_mul_of_nonneg_left d (by norm_num)).trans (by norm_num)
  have pt := Mathri.Real.two_rpow_pos (val t)
  have r' := abs_le.1 r
  have tb : (2 : ℝ) ^ val t ≤ (2 : ℝ) ^ X * (101 / 100) := by linarith only [r'.2, p]
  have t1 := abs_sub_le (val (expM m t)) ((2 : ℝ) ^ val t) ((2 : ℝ) ^ X)
  refine ⟨f, by linarith only [t1, e, r, tb, p], ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hX.1])

theorem SignW.spec {s : Binary64} (h : SignW s) : Fin64 s ∧ (val s = 1 ∨ val s = -1) := by
  rcases h with rfl | rfl
  · have := cst (w := wOne) (q := 1) (by decide +kernel)
    push_cast at this; exact ⟨this.1, .inl this.2⟩
  · have := cst (w := wMOne) (q := -1) (by decide +kernel)
    push_cast at this; exact ⟨this.1, .inr this.2⟩

private theorem maxR_ge : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 20) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- A rounding of a binary64 up to the largest binary32 is finite, its value the rounding. -/
private theorem rndM_roundAt (m : Mode) {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ F32.maxR) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha h
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem maxR_le : F32.maxR ≤ 2 ^ 1000 := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- A product with a sign is exact. -/
private theorem mul_sign (m : Mode) {a s : Binary64} (fa : Fin64 a) (ha : |val a| ≤ 2 ^ 1000)
    (hs : SignW s) : Fin64 (mul64M m a s) ∧ val (mul64M m a s) = val a * val s := by
  have g : OnGrid (val a * val s) := by
    rcases hs.spec.2 with e | e <;> rw [e]
    · rw [mul_one]; exact onGrid_val fa
    · rw [mul_neg_one]; exact onGrid_neg (onGrid_val fa)
  have sb : |val a * val s| ≤ 2 ^ (1023 : ℤ) := by
    have : |val s| = 1 := by rcases hs.spec.2 with e | e <;> rw [e] <;> norm_num
    rw [abs_mul, this, mul_one]
    exact ha.trans (by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact mulM_exact m fa hs.spec.1 sb g

/-- **A cell of the 25-bit grid, signed**: `a` and `v` strictly inside one cell round alike. -/
private theorem sign_cell (m : Mode) (n : ℕ) {a s : Binary64} (fa : Fin64 a) (hs : SignW s)
    (a1 : F32.g25 n < val a) (a2 : val a < F32.g25 (n + 1)) (am : val a ≤ F32.maxR) {v : ℝ}
    (v1 : F32.g25 n < v) (v2 : v < F32.g25 (n + 1)) :
    F32.IsRound m (val s * v) (rndM m (mul64M m a s)) := by
  have g0 : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
  have a0 : 0 < val a := g0.trans_lt a1
  have v0 : 0 < v := g0.trans_lt v1
  obtain ⟨fp, vp⟩ := mul_sign m fa (by rw [abs_of_pos a0]; exact am.trans maxR_le) hs
  have ab : |val (mul64M m a s)| = val a := by
    rcases hs.spec.2 with e | e <;> rw [vp, e] <;> simp [abs_of_pos a0]
  have vb : |val s * v| = v := by
    rcases hs.spec.2 with e | e <;> rw [e] <;> simp [abs_of_pos v0]
  refine F32.isRound_of_cell_closed_signed m n fp ?_ ?_ (ab.symm ▸ am) (ab.symm ▸ a1.le)
    (ab.symm ▸ a2.le) (fun h => absurd (h.trans ab) a1.ne)
    (fun h => absurd (ab.symm.trans h) a2.ne) (vb.symm ▸ v1) (vb.symm ▸ v2)
  · exact fun h => by rw [h, abs_zero] at ab; exact a0.ne ab
  · rcases hs.spec.2 with e | e <;> rw [vp, e]
    · rw [mul_one, one_mul]; exact iff_of_false (not_lt.2 a0.le) (not_lt.2 v0.le)
    · rw [mul_neg_one, neg_one_mul]; exact iff_of_true (neg_neg_of_pos a0) (neg_neg_of_pos v0)

/-- **A bracket, signed**: where `b₁ ≤ v ≤ b₂` and `rnd` of `s·b₁` and `s·b₂` agree, that is the
rounding of `s·v`. -/
private theorem sign_bracket (m : Mode) {b1 b2 s : Binary64} (f1 : Fin64 b1) (f2 : Fin64 b2)
    (hs : SignW s) {v : ℝ} (p1 : 0 < val b1) (l : val b1 ≤ v) (u : v ≤ val b2)
    (top : val b2 ≤ F32.maxR)
    (eq : rndM m (mul64M m b1 s) = rndM m (mul64M m b2 s)) :
    F32.IsRound m (val s * v) (rndM m (mul64M m b1 s)) := by
  have v0 : 0 < v := p1.trans_le l
  have p2 : 0 < val b2 := v0.trans_le u
  have m1 : val b1 ≤ F32.maxR := l.trans (u.trans top)
  obtain ⟨g1, w1⟩ := mul_sign m f1 (by rw [abs_of_pos p1]; exact m1.trans maxR_le) hs
  obtain ⟨g2, w2⟩ := mul_sign m f2 (by rw [abs_of_pos p2]; exact top.trans maxR_le) hs
  have b1' : |val (mul64M m b1 s)| ≤ F32.maxR := by
    rcases hs.spec.2 with e | e <;> rw [w1, e] <;> simpa [abs_of_pos p1] using m1
  have b2' : |val (mul64M m b2 s)| ≤ F32.maxR := by
    rcases hs.spec.2 with e | e <;> rw [w2, e] <;> simpa [abs_of_pos p2] using top
  have r1 := (rndM_roundAt m g1 b1').2
  have r2 := (rndM_roundAt m g2 b2').2
  rw [eq] at r1
  have same := r1.symm.trans r2
  rcases hs.spec.2 with e | e
  · rw [w1, w2, e, mul_one, mul_one] at same
    rw [e, mul_one] at w1
    rw [e, one_mul]
    refine F64.rndM_isRound m g1 (w1.symm ▸ p1) (w1.symm ▸ m1) v0 ?_
    rw [w1]
    refine le_antisymm (Model.roundAt_mono F32.fmt l m) ?_
    rw [same]
    exact Model.roundAt_mono F32.fmt u m
  · rw [w1, w2, e, mul_neg_one, mul_neg_one] at same
    rw [e, mul_neg_one] at w1
    rw [e, neg_one_mul]
    refine F64.rndM_isRound_neg m g1 (w1.symm ▸ neg_neg_of_pos p1) (w1.symm ▸ neg_le_neg m1)
      (neg_neg_of_pos v0) ?_
    rw [w1]
    refine le_antisymm ?_ (Model.roundAt_mono F32.fmt (neg_le_neg l) m)
    rw [same]
    exact Model.roundAt_mono F32.fmt (neg_le_neg u) m

/-- `-2^200` overflows in the mode `m` as a value from `-2^128` down does. -/
private theorem neg_big (m : Mode) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    F32.IsRound m (-v) (rndM m (f64w (wCPBig + 2 ^ 63))) := by
  have hg : Model.roundAt F32.fmt (-(2 : ℝ) ^ 128) m = -2 ^ 128 :=
    Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨-1, 128, by norm_num, by norm_num, by norm_num⟩) m
  have hr : Model.roundAt F32.fmt (-v) m ≤ -2 ^ 128 :=
    hg ▸ Model.roundAt_mono F32.fmt (neg_le_neg hv) m
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -(16777215 * 2 ^ 104))
    (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) = -F32.maxR := by
    rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  have neg : Model.roundAt F32.fmt (-v) m < 0 :=
    hr.trans_lt (neg_neg_of_pos (by positivity))
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_neg neg]; linarith only [hr, hmax]),
    ite_eq_right (not_lt.2 neg.le)]
  split_ifs with hm
  · have hD : rndM m (f64w (wCPBig + 2 ^ 63)) = ExecFloat.Binary.ofNatBits 0xff7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wCPBig]
    rw [hD]; exact ⟨hMf, hM⟩
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wCPBig, F32.ninf]

/-- `±2^200` with the sign of `s` overflows as `s·v` does. -/
private theorem sign_big (m : Mode) {s : Binary64} (hs : SignW s) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    F32.IsRound m (val s * v) (rndM m (mul64M m (f64w wCPBig) s)) := by
  rcases hs with rfl | rfl
  · have h : mul64M m (f64w wCPBig) (f64w wOne) = f64w wCPBig := by
      cases m <;> float_decide [f64w, wCPBig, wOne]
    have e : val (f64w wOne) = 1 := by
      have := cst (w := wOne) (q := 1) (by decide +kernel)
      push_cast at this; exact this.2
    rw [e, one_mul, h]; exact e2CP_big m hv
  · have h : mul64M m (f64w wCPBig) (f64w wMOne) = f64w (wCPBig + 2 ^ 63) := by
      cases m <;> float_decide [f64w, wCPBig, wMOne]
    have e : val (f64w wMOne) = -1 := by
      have := cst (w := wMOne) (q := -1) (by decide +kernel)
      push_cast at this; exact this.2
    rw [e, neg_one_mul, h]; exact neg_big m hv

/-- Where `t·t` is below `2^-60`, `2^X` is next to `1`, on the side of the sign of `t`. -/
theorem tiny_near (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (X0 : X ≠ 0)
    (XB : |X| ≤ 2 ^ 140) (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) (c : mul64M m t t < f64w wSqT) :
    |(2 : ℝ) ^ X - 1| < 1 / 2 ^ 27 ∧ (t < f64w 0 ↔ X < 0) := by
  have hq := cst (w := wSqT) (q := 1 / 2 ^ 60) (by decide +kernel)
  have h0 := cst (w := 0) (q := 0) (by decide +kernel)
  push_cast at hq h0
  -- `|t| < 2^-30`
  have tb : |val t| < 1 / 2 ^ 30 := by
    by_contra g
    have g' := not_lt.1 g
    have sq : 1 / 2 ^ 60 ≤ val t * val t := by
      have := mul_le_mul g' g' (by positivity) (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      norm_num at this ⊢; exact this
    have tm : |val t * val t| ≤ 2 ^ (1023 : ℤ) := by
      have a := abs_le_of_sub h
      have b : |val t| ≤ 2 ^ 141 := by
        norm_num at a XB ⊢; linarith only [a, XB, abs_nonneg X]
      rw [abs_mul]
      exact (mul_le_mul b b (abs_nonneg _) (by positivity)).trans (by norm_num)
    obtain ⟨fm, vm⟩ := mulM_spec m ft ft tm
    have mono := Model.roundAt_mono F64.fmt sq m
    have gr : Model.roundAt F64.fmt (1 / 2 ^ 60 : ℝ) m = 1 / 2 ^ 60 := by
      refine Model.roundAt_of_genericFormat F64.fmt ((F64.onGrid_iff _).2 ?_) m
      rw [show (1 / 2 ^ 60 : ℝ) = ((1 : ℤ) : ℝ) * 2 ^ (-60 : ℤ) by norm_num]
      exact onGrid_of_int 1 (-60) (by norm_num) (by norm_num)
    rw [gr, ← vm] at mono
    have := (lt_iff fm hq.1).1 c
    rw [hq.2] at this
    exact absurd this (not_lt.2 mono)
  have aX : |X| ≤ 1 / 2 ^ 29 := by
    have a := abs_sub_abs_le_abs_sub X (val t)
    rw [abs_sub_comm] at a
    have := abs_nonneg X
    linarith only [a, h, tb, this]
  have near : |(2 : ℝ) ^ X - 1| < 1 / 2 ^ 27 := by
    have := Fast.pow_near (d := X) (aX.trans (by norm_num))
    linarith only [this, aX]
  obtain ⟨n1, n2⟩ := abs_lt.1 near
  have p := Mathri.Real.two_rpow_pos X
  have sgn : val t < 0 ↔ X < 0 := by
    obtain ⟨a, b⟩ := abs_le.1 h
    rcases lt_or_gt_of_ne X0 with hX | hX
    · rw [abs_of_neg hX] at a b; exact ⟨fun _ => hX, fun _ => by linarith only [b, hX]⟩
    · rw [abs_of_pos hX] at a b
      exact ⟨fun g => by linarith only [a, g, hX], fun g => absurd hX (not_lt.2 g.le)⟩
  refine ⟨near, ?_⟩
  rw [lt_iff ft h0.1, h0.2]
  exact sgn

/-- Within `2^-29` of `0`, `2^X` rounds like the representative of its side of `1`. -/
private theorem tiny_spec (m : Mode) {t s : Binary64} {X : ℝ} (ft : Fin64 t) (hs : SignW s)
    (X0 : X ≠ 0) (XB : |X| ≤ 2 ^ 140) (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|)
    (c : mul64M m t t < f64w wSqT) :
    F32.IsRound m (val s * (2 : ℝ) ^ X)
      (if t < f64w 0 then rndM m (mul64M m (f64w wDn) s)
        else rndM m (mul64M m (f64w wUp) s)) := by
  have hd := cst (w := wDn) (q := 1 - 1 / 2 ^ 40) (by decide +kernel)
  have hu := cst (w := wUp) (q := 1 + 1 / 2 ^ 40) (by decide +kernel)
  push_cast at hd hu
  obtain ⟨near, sgn⟩ := tiny_near m ft X0 XB h c
  obtain ⟨n1, n2⟩ := abs_lt.1 near
  have p := Mathri.Real.two_rpow_pos X
  have big : ∀ v : ℝ, v ≤ 2 → v ≤ F32.maxR := fun v hv =>
    hv.trans ((show (2 : ℝ) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 20) by norm_num).trans maxR_ge)
  have g0 : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
  have g1 : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
  have gm : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  have gm1 : 127 * 2 ^ 24 - 1 + 1 = 127 * 2 ^ 24 := by norm_num
  by_cases g : t < f64w 0
  · rw [ite_eq_left g]
    have hX := sgn.1 g
    have below : (2 : ℝ) ^ X < 1 := by
      have := Mathri.Real.two_rpow_lt hX; rwa [Real.rpow_zero] at this
    refine sign_cell m (127 * 2 ^ 24 - 1) hd.1 hs ?_ ?_ (by rw [hd.2]; exact big _ (by norm_num))
      ?_ ?_
    · rw [gm, hd.2]; norm_num
    · rw [gm1, g0, hd.2]; norm_num
    · rw [gm]; linarith only [n1]
    · rw [gm1, g0]; exact below
  · rw [ite_eq_right g]
    have hX : 0 < X := lt_of_le_of_ne (not_lt.1 fun c' => g (sgn.2 c')) X0.symm
    have above : 1 < (2 : ℝ) ^ X := by
      have := Mathri.Real.two_rpow_lt hX; rwa [Real.rpow_zero] at this
    refine sign_cell m (127 * 2 ^ 24) hu.1 hs ?_ ?_ (by rw [hu.2]; exact big _ (by norm_num))
      ?_ ?_
    · rw [g0, hu.2]; norm_num
    · rw [g1, hu.2]; norm_num
    · rw [g0]; exact above
    · rw [g1]; linarith only [n2]

/-- The ends `E·(1 ∓ 2^-37)` of the middle range bracket `2^X`. -/
theorem mid_ends (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t)
    (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) (hlo : -150 - 1 / 2 ^ 6 ≤ val t)
    (hhi : val t < 128 + 1 / 2 ^ 6) :
    Fin64 (mul64M m (expM m t) (f64w wLoE)) ∧ Fin64 (mul64M m (expM m t) (f64w wHiE)) ∧
      (2 : ℝ) ^ X / 2 ≤ val (mul64M m (expM m t) (f64w wLoE)) ∧
      val (mul64M m (expM m t) (f64w wLoE)) ≤ (2 : ℝ) ^ X ∧
      (2 : ℝ) ^ X ≤ val (mul64M m (expM m t) (f64w wHiE)) ∧
      val (mul64M m (expM m t) (f64w wHiE)) ≤ 2 * (2 : ℝ) ^ X ∧ (2 : ℝ) ^ (-152 : ℝ) ≤ (2 : ℝ) ^ X := by
  have pX := Mathri.Real.two_rpow_pos X
  obtain ⟨fl, vl⟩ := lo_val
  obtain ⟨fh, vh⟩ := hi_val
  obtain ⟨fE, eE, lE⟩ := mid_E m ft h hlo hhi
  have Xtop : X ≤ 130 := by
    obtain ⟨a, b⟩ := abs_le.1 h
    norm_num at hhi
    rcases le_total 0 X with h0 | h0
    · rw [abs_of_nonneg h0] at a b; norm_num at a b; linarith only [a, b, hhi, h0]
    · linarith only [h0]
  generalize expM m t = E at fE eE ⊢
  have lE' := lE
  generalize hv : (2 : ℝ) ^ X = v at eE lE pX ⊢
  have v0 : (1 : ℝ) / 2 ^ 152 ≤ v := le_trans (le_of_eq (by
    rw [show (-152 : ℝ) = ((-152 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, one_div]
    norm_num)) lE
  obtain ⟨e1, e2⟩ := abs_le.1 eE
  have Ep : 0 < val E := by linarith only [e1, pX]
  have Eb : val E ≤ 2 * v := by linarith only [e2, pX]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ v / 2 ^ 100 := by
    have : (η : ℝ) ≤ 1 / 2 ^ 900 := by
      unfold η
      rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := div_le_div_of_nonneg_right v0 (by positivity : (0 : ℝ) ≤ 2 ^ 100)
    norm_num at this ⊢
    linarith only [this]
  have mulE : ∀ c : Binary64, Fin64 c → 0 ≤ val c → val c ≤ 2 → val E * val c ≤ 2 ^ 200 →
      Fin64 (mul64M m E c) ∧
        |val (mul64M m E c) - val E * val c| ≤ 1 / 2 ^ 52 * (val E * val c) + v / 2 ^ 100 := by
    intro c fc c0 c2 hb
    have pr : 0 ≤ val E * val c := mul_nonneg Ep.le c0
    obtain ⟨f, e⟩ := mulM_err m fE fc (by
      rw [abs_of_nonneg pr]; exact hb.trans (by
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [hu, abs_of_nonneg pr] at e
    exact ⟨f, e.trans (add_le_add le_rfl hη)⟩
  have Etop : val E ≤ 2 ^ 150 := by
    have : v ≤ 2 ^ 130 := by
      rw [← hv]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) Xtop).trans (by norm_num)
    linarith only [Eb, this, (by norm_num : (2 : ℝ) * 2 ^ 130 ≤ 2 ^ 150)]
  obtain ⟨f2, m2⟩ := mulE _ fh (by rw [vh]; norm_num) (by rw [vh]; norm_num) (by
    rw [vh]; norm_num at Etop ⊢; linarith only [Etop])
  obtain ⟨f1, m1⟩ := mulE _ fl (by rw [vl]; norm_num) (by rw [vl]; norm_num) (by
    rw [vl]; norm_num at Etop ⊢; linarith only [Etop, Ep])
  set a1 := mul64M m E (f64w wLoE) with ha1
  set a2 := mul64M m E (f64w wHiE) with ha2
  rw [vl] at m1
  rw [vh] at m2
  obtain ⟨l1, l2⟩ := abs_le.1 m1
  obtain ⟨h1, h2⟩ := abs_le.1 m2
  have av : val a1 ≤ v := by norm_num at l2 e2 ⊢; linarith only [l2, e2, pX, Eb]
  have va : v ≤ val a2 := by norm_num at h1 e1 ⊢; linarith only [h1, e1, pX, Eb]
  have a10 : v / 2 ≤ val a1 := by norm_num at l1 e1 ⊢; linarith only [l1, e1, pX, Eb]
  have a2u : val a2 ≤ 2 * v := by norm_num at h2 e2 ⊢; linarith only [h2, e2, pX, Eb]
  exact ⟨f1, f2, a10, av, va, a2u, hv ▸ lE'⟩

/-- **The faithful ending.** -/
theorem pnM_spec (m : Mode) {t : Binary64} {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (ft : Fin64 t)
    (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) :
    ExecFloat.Binary.isNaN (pnM m t) = true ∨ Close32 (pnM m t) ((2 : ℝ) ^ X) p := by
  have pX := Mathri.Real.two_rpow_pos X
  have u1 : F32.ulp ((2 : ℝ) ^ X) ≤ 2 ^ p * F32.ulp ((2 : ℝ) ^ X) :=
    le_mul_of_one_le_left (le_trans (by positivity) (F32.ulp_ge _)) (one_le_zpow₀ (by norm_num) hp)
  obtain ⟨fo, vo⟩ := ovf_val
  obtain ⟨fu, vu⟩ := und_val
  obtain ⟨fT, vT⟩ := top_val
  unfold pnM
  by_cases c1 : t < f64w wOvf
  · rw [ite_eq_left c1]
    have c1' := (lt_iff ft fo).1 c1
    rw [vo] at c1'
    by_cases c2 : t < f64w wUnd
    · rw [ite_eq_left c2]
      have c2' := (lt_iff ft fu).1 c2
      rw [vu] at c2'
      right; left
      obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨hzf, ?_⟩
      rw [hzv, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos pX]
      refine le_trans ?_ u1
      have hX := small_X h c2'
      have a : (2 : ℝ) ^ X ≤ 2 ^ (-149 : ℤ) := by
        rw [← Mathri.Real.two_rpow_int]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hX])
      obtain ⟨c, hc, hu, -⟩ := F32.ulp_spec ((2 : ℝ) ^ X)
      exact a.trans (hu ▸ zpow_le_zpow_right₀ (by norm_num) hc)
    · rw [ite_eq_right c2]
      have c2' : -150 - 1 / 2 ^ 6 ≤ val t := by
        rw [← vu]; exact le_of_not_gt fun g => c2 ((lt_iff ft fu).2 g)
      obtain ⟨fE, eE, -⟩ := mid_E m ft h c2' c1'
      by_cases c3 : expM m t < f64w wTop
      · rw [ite_eq_left c3]
        have c3' := (lt_iff fE fT).1 c3
        rw [vT] at c3'
        right; left
        exact Mathri.F32.rndWF_faithful_nonneg fE pX.le eE (by norm_num)
          (c3'.le.trans (by norm_num)) |>.imp_right fun g => g.trans u1
      · rw [ite_eq_right c3]; exact .inl nanF_isNaN
  · rw [ite_eq_right c1]
    have c1' : 128 + 1 / 2 ^ 6 ≤ val t := by
      rw [← vo]; exact le_of_not_gt fun g => c1 ((lt_iff ft fo).2 g)
    have hX := big_X h c1'
    right; right
    refine ⟨?_, ?_⟩
    · unfold infOf32; rw [ite_eq_right (not_lt.2 pX.le)]; rfl
    · have a : (2 : ℝ) ^ (128 : ℤ) ≤ (2 : ℝ) ^ X := by
        rw [← Mathri.Real.two_rpow_int]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hX)
      have b : max32 < (2 : ℝ) ^ (128 : ℤ) := by rw [max32_def]; norm_num
      rw [abs_of_pos pX]
      have : 0 ≤ 2 ^ p * F32.ulp ((2 : ℝ) ^ X) :=
        le_trans (le_trans (by positivity) (F32.ulp_ge _)) u1
      linarith only [a, b, this]

/-- **The correctly rounded ending.** -/
theorem crM_spec (m : Mode) {t s : Binary64} {X : ℝ} {fb : Binary32} (ft : Fin64 t)
    (hs : SignW s) (X0 : X ≠ 0) (XB : |X| ≤ 2 ^ 140) (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|)
    (hfb : ExecFloat.Binary.isNaN fb = true ∨ F32.IsRound m (val s * (2 : ℝ) ^ X) fb) :
    ExecFloat.Binary.isNaN (crM m s fb t) = true ∨
      F32.IsRound m (val s * (2 : ℝ) ^ X) (crM m s fb t) := by
  have pX := Mathri.Real.two_rpow_pos X
  obtain ⟨fo, vo⟩ := ovf_val
  obtain ⟨fu, vu⟩ := und_val
  obtain ⟨fT, vT⟩ := top_val
  obtain ⟨fl, vl⟩ := lo_val
  obtain ⟨fh, vh⟩ := hi_val
  unfold crM
  by_cases c0 : mul64M m t t < f64w wSqT
  · rw [ite_eq_left c0]; exact .inr (tiny_spec m ft hs X0 XB h c0)
  rw [ite_eq_right c0]
  by_cases c1 : t < f64w wOvf
  · rw [ite_eq_left c1]
    have c1' := (lt_iff ft fo).1 c1
    rw [vo] at c1'
    by_cases c2 : t < f64w wUnd
    · rw [ite_eq_left c2]
      have c2' := (lt_iff ft fu).1 c2
      rw [vu] at c2'
      right
      obtain ⟨fu1, vu1⟩ := cst (w := wCPTiny) (q := 1 / 2 ^ 200) (by decide +kernel)
      push_cast at vu1
      have g0 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
      have g1 : F32.g25 1 = 2 ^ (-150 : ℤ) := by unfold F32.g25; norm_num
      refine sign_cell m 0 fu1 hs (by rw [g0, vu1]; positivity)
        (by rw [zero_add, g1, vu1]; norm_num) (by rw [vu1, F32.maxR, F32.posMax_eq]; norm_num)
        (by rw [g0]; exact pX) ?_
      rw [zero_add, g1, ← Mathri.Real.two_rpow_int]
      exact Mathri.Real.two_rpow_lt (by push_cast; exact small_X h c2')
    · rw [ite_eq_right c2]
      have c2' : -150 - 1 / 2 ^ 6 ≤ val t := by
        rw [← vu]; exact le_of_not_gt fun g => c2 ((lt_iff ft fu).2 g)
      obtain ⟨f1, f2, b1, av, va, -, -⟩ := mid_ends m ft h c2' c1'
      dsimp only
      generalize expM m t = E at f1 f2 b1 av va ⊢
      generalize hv : (2 : ℝ) ^ X = v at b1 av va pX hfb ⊢
      by_cases c3 : mul64M m E (f64w wHiE) < f64w wTop
      swap
      · rw [ite_eq_right c3]; exact hfb
      rw [ite_eq_left c3]
      by_cases c5 : E < f64w wSub
      · rw [ite_eq_left c5]; exact hfb
      rw [ite_eq_right c5]
      have c3' := (lt_iff f2 fT).1 c3
      rw [vT] at c3'
      set a1 := mul64M m E (f64w wLoE) with ha1
      set a2 := mul64M m E (f64w wHiE) with ha2
      have a10 : 0 < val a1 := by linarith only [b1, pX]
      have a2m : val a2 ≤ F32.maxR := c3'.le.trans maxR_ge
      have vm : v ≤ F32.maxR := va.trans a2m
      by_cases c4 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m (mul64M m a1 s))) =
          BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m (mul64M m a2 s)))
      swap
      · rw [ite_eq_right c4]; exact hfb
      rw [ite_eq_left c4]
      right
      have eq : rndM m (mul64M m a1 s) = rndM m (mul64M m a2 s) := by
        have := congrArg BitVec.toNat c4
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _),
          Nat.mod_eq_of_lt (F32.bits32_lt _)] at this
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndM m (mul64M m a1 s)), this,
          ExecFloat.Binary.ofNatBits_toNatBits]
      exact sign_bracket m f1 f2 hs a10 av va a2m eq
  · rw [ite_eq_right c1]
    have c1' : 128 + 1 / 2 ^ 6 ≤ val t := by
      rw [← vo]; exact le_of_not_gt fun g => c1 ((lt_iff ft fo).2 g)
    right
    refine sign_big m hs ?_
    rw [show (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) by
      rw [Mathri.Real.two_rpow_int]; norm_num]
    exact Mathri.Real.two_rpow_le (by push_cast; exact big_X h c1')

end Mathri.Pow.F32.Any
