/-
**The step and the slope at a point**, on the side the rule chose (`at_ok`): by the small form for `a < 2` and by the fraction from there on.
The step is `+∞` where the value is below every `p`.
-/
module

public import Mathri.Special.BetaincInv.F32.AtS
public import Mathri.Special.BetaincInv.F32.FarE
public import Mathri.Special.BetaincInv.F32.SideI
public import Mathri.Special.BetaincInv.F32.UFn
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.Far
import Mathri.F64.Scale
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open FloatLib.Numerics (betainc betainc_pos)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- -124. -/
def w124 : Nat := 0xc05f000000000000

/-- `d/a ≥ -1/2` with `a` large. -/
def gA (A D : Binary64) : Bool := gfl (D * (cN 1 / A)) (ge8 A)

/-- The step by the fraction `F`. -/
def frU (A B X Y D R V F : Binary64) : Binary64 :=
  if expF (gA A D) (ge8 A) (ge8 B) (crF A B R) A B R X Y D < c64 w124 then c64 wInf
  else farRF (gA A D) (ge8 A) (ge8 B) (crF A B R) A B R X Y D F V * F

/-- The step at the point `x`, `K` for the small form. -/
def atU (f : Bool) (A B X Y D R V K : Binary64) : Binary64 :=
  if A < cN 2 then smU f A B X Y K else frU A B X Y D R V (loF f A B R X Y (-D))
/-- The slope. -/
def atG (f : Bool) (A B X Y D R : Binary64) : Binary64 :=
  if A < cN 2 then smG f A B X Y else cN 1 / loF f A B R X Y (-D)

/-- `Ev`, or `+∞` for a positive step. -/
def Evl (U G : Binary64) (L g : ℝ) : Prop := (U = c64 wInf ∧ 0 < L) ∨ Ev U G L g

section
variable {A B X Y D R V W : Binary64} {a b x p : ℝ}

/-- The test for the first logarithm. -/
theorem gA_ok (h : At A B X Y D R a b x) :
    (gA A D = true → ge8 A = true ∧ -(1 / 2) ≤ val (D * (cN 1 / A))) ∧ (gA A D = false → ge8 A = true → val (D * (cN 1 / A)) ≤ -(1 / 2)) := by
  have ap := h.A.pos
  have bp := h.B.pos
  have xp := h.xp
  have a1 := h.A.hi
  have b1 := h.B.hi
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  push_cast at v1
  obtain ⟨fH, vH⟩ := of_decodes (w := wmH) (q := -(1 / 2)) (by decide +kernel)
  have vH' : val (c64 wmH) = -(1 / 2) := by rw [vH]; norm_num
  have fQ : ge8 A = true → Fin64 (D * (cN 1 / A)) := fun g => by
    have a8 := (ge8_iff h.A.f).1 g
    rw [h.A.v] at a8
    have i0 : 0 < 1 / a := by positivity
    have i8 : 1 / a ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) a8
    have fI := div_fin f1 h.A.f (by rw [h.A.v]; exact ap.ne') (big (by rw [v1, h.A.v, abs_of_pos i0]; exact i8.trans (by norm_num)))
    have r := rn64 (1 / a)
    rw [show Model.roundAt fmt (1 / a) = val (cN 1 / A) by rw [div_val h.A.f fI, v1, h.A.v], abs_of_pos i0] at r
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have dl : |(a + b) * x - a| ≤ 2 ^ 130 := by
      have k1 := mul_le_mul_of_nonneg_left h.x1.le (add_pos ap bp).le
      have k2 := mul_pos (add_pos ap bp) xp
      rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [k1, k2, a1, b1, ap, bp]
    have hd := h.D.2
    have k := abs_sub_abs_le_abs_sub (val D) ((a + b) * x - a)
    refine mul_fin h.D.1 fI (big ?_)
    rw [abs_mul]
    generalize (1 : ℝ) / 2 ^ 1000 = z at *
    have g1 : |val D| ≤ 2 ^ 131 := by norm_num at hd dl k t ⊢; linarith only [hd, dl, k, t]
    have g2 : |val (cN 1 / A)| ≤ 1 := by
      obtain ⟨r1, r2⟩ := abs_le.1 r
      generalize 1 / a = w at *
      norm_num at r1 r2 t; rw [abs_le]; constructor <;> linarith only [r1, r2, t, i8, i0]
    exact (mul_le_mul g1 g2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  constructor
  · intro k
    unfold gA gfl at k
    split_ifs at k with q
    rw [lt_iff (fQ k) fH, vH'] at q
    exact ⟨k, not_lt.1 q⟩
  · intro k k'
    unfold gA gfl at k
    split_ifs at k with q
    · rw [lt_iff (fQ k') fH, vH'] at q; exact q.le
    · rw [k'] at k; exact absurd k (by decide)

/-- By the fraction. -/
theorem fr_ev (f : Bool) (h : At A B X Y D R a b x) (P : PIn V W p) (a2 : 2 ≤ a) (ok : FarOk a b x) :
    Evl (frU A B X Y D R V (loF f A B R X Y (-D))) (cN 1 / loF f A B R X Y (-D)) (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x) := by
  have ap := h.A.pos
  have bp := h.B.pos
  have hR : Fin64 R ∧ val R = Model.roundAt fmt (val A + val B) := by rw [h.A.v, h.B.v]; exact h.R
  obtain ⟨F, r8⟩ := flags_ok h.A.f h.B.f hR (by rw [h.A.v]; exact ap) (by rw [h.B.v]; exact bp)
  rw [h.A.v, h.B.v] at F
  have nR := h.nR
  obtain ⟨g1, g2⟩ := gA_ok h
  have I : FarIn (gA A D) (ge8 A) (ge8 B) (crF A B R) A B R X Y D a b x :=
    { p := ⟨⟨h.A.f, h.A.v⟩, ⟨h.B.f, h.B.v⟩, nR, h.A.lo, h.A.hi, h.B.lo, h.B.hi, F, r8⟩
      hX := h.XY.nr h.x0
      hY := h.XY.symm.nr h.y0
      hD := h.D, x0 := h.x0, x1 := h.x1, y0 := h.y0, g1 := g1, g2 := g2, a2 := a2, ok := ok }
  obtain ⟨fE, tiny, -⟩ := I.expo
  obtain ⟨f124, v124⟩ := of_decodes (w := w124) (q := -124) (by decide +kernel)
  have L := lt_iff fE f124
  rw [v124] at L; push_cast at L
  unfold frU
  by_cases c : val (expF (gA A D) (ge8 A) (ge8 B) (crF A B R) A B R X Y D) < -124
  · rw [ite_eq_left (L.2 c)]
    refine .inl ⟨rfl, ?_⟩
    have := Real.log_lt_log (betainc_pos ap bp h.xp h.x1.le) ((tiny c).trans_lt (lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) (by norm_num)) P.lo.1))
    linarith only [this]
  · rw [ite_eq_right (fun k => c (L.1 k))]
    exact .inr (far_ev I f (not_lt.1 c) P.nr ((one_div_le_one_div_of_le (by positivity) (by norm_num)).trans P.lo.1) P.p1.le)

/-- **The step and the slope.** -/
theorem at_ok (f : Bool) (h : At A B X Y D R a b x) (P : PIn V W p) (s : SideOk a b x) {K : Binary64} (hK : a < 2 → K = kF A B V W) :
    Evl (atU f A B X Y D R V K) (atG f A B X Y D R) (Real.log p - Real.log (betainc a b x)) (dn a b x / betainc a b x) := by
  obtain ⟨f2, v2⟩ := cN_val (n := 2) (by norm_num)
  have L := lt_iff h.A.f f2
  rw [v2, h.A.v] at L; push_cast at L
  unfold atU atG
  rcases s with ⟨a2, x1, r⟩ | ⟨a2, ok⟩
  · simp only [ite_eq_left (L.2 a2), hK a2]
    exact .inr (sm_ev f h P a2 x1 r)
  · simp only [ite_eq_right (fun k => absurd (L.1 k) (not_lt.2 a2))]
    exact fr_ev f h P a2 ok

/-- Left of the mean, about. -/
theorem side_n (h : SideOk a b x) (a0 : 0 < a) (b0 : 0 < b) (x0 : 0 < x) (x1 : x < 1) : -9 ≤ a - (a + b) * x := by
  have y0 : 0 < 1 - x := by linarith only [x1]
  have e : a - (a + b) * x = (a + b) * (1 - x) - b := by ring
  have r0 : 0 < (a + b) * (1 - x) := by positivity
  rcases h with ⟨a2, h1, h2⟩ | ⟨a2, ok⟩
  · linarith only [h1, h2, x0, a0]
  · rcases ok with ⟨-, b8, q⟩ | ⟨a8, -, q⟩ | ⟨b2, b8, -, -⟩ | ⟨b2, -⟩
    · have := mul_pos a0 y0
      have := mul_pos b0 x0
      linarith only [q, this, ‹0 < a * (1 - x)›, a0, mul_lt_mul_of_pos_left x1 a0]
    · linarith only [q, a8, x0]
    · linarith only [e, r0, b8]
    · linarith only [e, r0, b2]

end

end Mathri.Special.BetaincInv.F32
