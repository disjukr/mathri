/-
The sides of the binary64 `betainc_reg` (`side_ok`): the scaling of tiny parameters, the exchange of `a` and `b`, and `I` or `1 - I` from the two
kernels, each in 7 units of `2^-53`; then the last step (`Last`).
-/
module

public import Mathri.Special.BetaincReg.F64.Last
public import Mathri.Special.BetaincReg.F64.Ker1
import Mathri.Special.BetaincReg.F64.Dif
import Mathri.Special.BetaincReg.F64.Tiny
import Mathri.Special.F64.EllMain
import Mathri.F64.Ovf
import Mathri.Erfc.F64.Fin
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 5000

/-- Below `2^-740`: `b`, or `a` alone, is scaled, and the other one if it is below `2^-370`. -/
def tn740 (a : Binary64) : Bool := decide (a < d64 0x11b0000000000000)
def tn370 (a : Binary64) : Bool := decide (a < d64 0x28d0000000000000)

/-- A parameter times `2^300`, or not. -/
def up300 (t : Bool) (a : Binary64) : Binary64 := a * if t then d64 0x52b0000000000000 else d64 0x3ff0000000000000

def scA (a b : Binary64) : Binary64 := up300 (if tn740 b then tn370 a else tn740 a) a
def scB (a b : Binary64) : Binary64 := up300 (if tn740 b then true else tn740 a && tn370 b) b

/-- `2^-300` if only `b` was scaled. -/
def scQ (a b : Binary64) : Binary64 := if tn740 b && !tn370 a then d64 0x2d30000000000000 else d64 0x3ff0000000000000

/-- The kernel of a parameter below 8, and the one for two parameters at least 8, whose flag says that it gives `1 - I`. -/
abbrev K1F := Bool → Binary64 → Binary64 → Pair → Pair → KR
abbrev K2F := Binary64 → Binary64 → Binary64 → Pair → KR

/-- The kernels, and whether their value is `1 - I`. -/
def sideK (K1 : K1F) (K2 : K2F) (a b x : Binary64) : KR :=
  let y := t2s (d64 0x3ff0000000000000) (-x)
  let ta := decide (a < d64 0x4020000000000000)
  let tb := decide (b < d64 0x4020000000000000)
  if ta || tb then
    let sw := ta && !tb
    let r := K1 (ta && tb) (if sw then b else a) (if sw then a else b) (if sw then (x, d64 0) else y) (if sw then y else (x, d64 0))
    (r.1, r.2.1, r.2.2.1, if tb then !ta && r.2.2.2 else !r.2.2.2)
  else K2 a b x y

/-- **`I_x(a, b)`** for finite `a, b > 0`, `0 < x < 1`. -/
def sideF (K1 : K1F) (K2 : K2F) (a b x : Binary64) : Binary64 :=
  let r := sideK K1 K2 (scA a b) (scB a b) x
  lastF r.2.2.2 r.1 r.2.1 r.2.2.1 * scQ a b

/-- What `side_ok` needs of the kernel for two parameters at least 8. -/
def K2OK (K2 : K2F) : Prop :=
  ∀ a b x : Binary64, Fin64 a → Fin64 b → Fin64 x → 8 ≤ val a → 8 ≤ val b → 0 < val x → val x < 1 →
    Own (K2 a b x (t2s (d64 0x3ff0000000000000) (-x))).2.2.2 (K2 a b x (t2s (d64 0x3ff0000000000000) (-x))) (betainc (val a) (val b) (val x))

/-! ## From the kernel -/

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem own0 {co : Bool} {r : KR} {V W : ℝ} (h : KOK1 co r V) (W0 : 0 ≤ W) (n : |V - W| ≤ 101 / 100 / 2 ^ 58 * W) : Own false r W := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := h
  refine ⟨K, k1, k2, k3, k4, k5, k6, k7, fun _ => ?_, fun c => absurd c (by decide)⟩
  have := T k8 n
  rw [sub_add_sub_cancel] at this
  linarith only [this, (abs_le.1 n).2, W0, (by norm_num : (1 : ℝ) / 2 ^ 1490 ≤ 1 / 2 ^ 1480)]

private theorem own1 {r : KR} {U W : ℝ} (h : KOK1 true r U) (W0 : 0 ≤ W) (n : |U - (1 - W)| ≤ 101 / 100 / 2 ^ 58 * W) : Own true r W := by
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := h
  obtain ⟨c0, c1, c2⟩ := k9 rfl
  have n2 := abs_le.1 n
  have e : (1 : ℝ) / 2 ^ 1490 ≤ 1 / 2 ^ 1480 := by norm_num
  refine ⟨K, k1, k2, k3, k4, k5, k6, k7, fun c => absurd c (by decide), fun _ => ⟨by
    linarith only [c0, n2.1, W0, (by norm_num : (1 : ℝ) / 2 ^ 41 = 2 * (1 / 2 ^ 42)), (by norm_num : (0 : ℝ) < 1 / 2 ^ 42)], ?_, ?_⟩⟩
  · have := T c1 n
    rw [sub_add_sub_cancel] at this
    linarith only [this, n2.1, W0, e]
  · by_cases c : 5 / 8 ≤ U
    · have := T (c2 c) n
      rw [sub_add_sub_cancel] at this
      exact .inl (by linarith only [this, n2.1, W0, e])
    · by_cases d : 681 * U ≤ 695 * (1 - U)
      · have := T k8 n
        rw [sub_add_sub_cancel] at this
        exact .inl (by linarith only [this, n2.1, W0, e, d])
      · exact .inr ⟨by linarith only [not_le.1 c, n2.1, n2.2, W0], by linarith only [not_le.1 d, n2.1, n2.2, W0]⟩

private theorem near2 {V W : ℝ} (h1 : V ≤ (1 + 1 / 2 ^ 58) * W) (h2 : W ≤ (1 + 1 / 2 ^ 58) * V) : |V - W| ≤ 101 / 100 / 2 ^ 58 * W := by
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-! ## The arguments -/

private theorem pos_min {x : Binary64} (fx : Fin64 x) (x0 : 0 < val x) : 1 / 2 ^ 1074 ≤ val x := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val fx
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  rw [h] at x0 ⊢
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left x0 p.le
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast m0 : (0 : ℤ) < m)
  have q : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at q
  exact q.trans (le_mul_of_one_le_left p.le m1)

private theorem tn740_iff {a : Binary64} (fa : Fin64 a) : tn740 a = true ↔ val a < 1 / 2 ^ 740 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x11b0000000000000) (q := 1 / 2 ^ 740) (by decide +kernel)
  push_cast at v1
  rw [tn740, decide_eq_true_iff, ← v1]
  exact lt_iff fa f1

private theorem tn370_iff {a : Binary64} (fa : Fin64 a) : tn370 a = true ↔ val a < 1 / 2 ^ 370 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x28d0000000000000) (q := 1 / 2 ^ 370) (by decide +kernel)
  push_cast at v1
  rw [tn370, decide_eq_true_iff, ← v1]
  exact lt_iff fa f1

private theorem up_f {a : Binary64} (fa : Fin64 a) : Fin64 (up300 false a) ∧ val (up300 false a) = val a := by
  have g : OnGrid (val a * val (d64 0x3ff0000000000000)) := by rw [d64_one.2, mul_one]; exact onGrid_val fa
  have f : Fin64 (a * d64 0x3ff0000000000000) := mul_fin_max fa d64_one.1 (by
    rw [d64_one.2, mul_one]; exact abs_val_le_max fa)
  have v := mul_exact f g
  rw [d64_one.2, mul_one] at v
  exact ⟨f, v⟩

private theorem up_t {a : Binary64} (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 1) : Fin64 (up300 true a) ∧ val (up300 true a) = 2 ^ 300 * val a := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x52b0000000000000) (q := 2 ^ 300) (by decide +kernel)
  push_cast at v1
  obtain ⟨f, v⟩ := mul_up fa f1 v1 (by
    rw [abs_of_pos a0]
    exact (mul_le_mul_of_nonneg_right a1 (by positivity)).trans (by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  exact ⟨f, by change val (a * _) = _; rw [mul_comm]; exact v⟩

/-- **The scaled parameters**, and the value `W` for them. -/
private theorem sc_ok {a b x : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 0 < val a) (b0 : 0 < val b) (x0 : 0 < val x) (x1 : val x < 1) :
    ∃ W : ℝ, (Fin64 (scA a b) ∧ 1 / 2 ^ 780 ≤ val (scA a b)) ∧ (Fin64 (scB a b) ∧ 1 / 2 ^ 780 ≤ val (scB a b)) ∧ 0 ≤ W ∧ W ≤ 3 / 2 ∧
      |betainc (val (scA a b)) (val (scB a b)) (val x) - W| ≤ 101 / 100 / 2 ^ 58 * W ∧
      (8 ≤ val (scA a b) → 8 ≤ val (scB a b) → betainc (val (scA a b)) (val (scB a b)) (val x) = W) ∧
      (scQ a b = d64 0x3ff0000000000000 ∧ W = betainc (val a) (val b) (val x) ∨
        scQ a b = d64 0x2d30000000000000 ∧ W = 2 ^ 300 * betainc (val a) (val b) (val x)) := by
  have la := pos_min fa a0
  have lb := pos_min fb b0
  have lx := pos_min fx x0
  have ly : 1 / 2 ^ 1074 ≤ 1 - val x := by
    have := lt_one_le fx (by rw [abs_of_pos x0]; exact x1)
    rw [abs_of_pos x0] at this
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 53)]
  have ma : val a ≤ 2 ^ 1024 := by
    have := (abs_le.1 (abs_val_le_max fa)).2
    rw [posMax_eq] at this; exact this.trans (by norm_num)
  have mb : val b ≤ 2 ^ 1024 := by
    have := (abs_le.1 (abs_val_le_max fb)).2
    rw [posMax_eq] at this; exact this.trans (by norm_num)
  have V0 := betainc_nonneg a0 b0 x0.le x1.le
  have V1 := betainc_le_one a0 b0 x0.le x1.le
  have c1 : (1 : ℝ) ≤ 2 ^ 300 := one_le_pow₀ (by norm_num)
  have m780 : ∀ {v : ℝ}, 1 / 2 ^ 1074 ≤ v → 1 / 2 ^ 780 ≤ 2 ^ 300 * v := fun h =>
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (by positivity))
  have n8 : ∀ {v : ℝ}, v ≤ 1 / 2 ^ 70 → ¬8 ≤ v := fun h c => absurd (c.trans h) (by norm_num)
  have h370 : ∀ {v : ℝ}, v < 1 / 2 ^ 370 → 2 ^ 300 * v ≤ 1 / 2 ^ 70 := fun h =>
    (mul_le_mul_of_nonneg_left h.le (by positivity)).trans (by norm_num)
  have h740 : ∀ {v : ℝ}, v < 1 / 2 ^ 740 → 2 ^ 300 * v ≤ 1 / 2 ^ 440 := fun h =>
    (mul_le_mul_of_nonneg_left h.le (by positivity)).trans (by norm_num)
  have h744 : ∀ {v : ℝ}, v ≤ 1 / 2 ^ 440 → v ≤ 1 / 2 ^ 70 := fun h => h.trans (by norm_num)
  have i1 : (1 : ℝ) / 2 ^ 740 ≤ 1 := by norm_num
  have i2 : (1 : ℝ) / 2 ^ 370 ≤ 1 := by norm_num
  have i3 : (1 : ℝ) / 2 ^ 780 ≤ 1 / 2 ^ 740 := by norm_num
  have i4 : (1 : ℝ) / 2 ^ 780 ≤ 1 / 2 ^ 370 := by norm_num
  have ta := tn740_iff fa
  have sa := tn370_iff fa
  have tb := tn740_iff fb
  have sb := tn370_iff fb
  have nf : ∀ {p : Bool} {q : Prop}, (p = true ↔ q) → p = false → ¬q := fun h h' q => by rw [h.2 q] at h'; exact absurd h' (by decide)
  obtain ⟨V, hV⟩ : ∃ V, V = betainc (val a) (val b) (val x) := ⟨_, rfl⟩
  rw [← hV] at V0 V1 ⊢
  have rb : val b < 1 / 2 ^ 370 → val a < 1 / 2 ^ 370 → |betainc (2 ^ 300 * val a) (2 ^ 300 * val b) (val x) - V| ≤ 101 / 100 / 2 ^ 58 * V := fun kb ka => by
    obtain ⟨g1, g2⟩ := inc_both a0 b0 c1 lx ly (h370 ka) (h370 kb)
    rw [← hV] at g1 g2
    exact near2 g1 g2
  unfold scA scB scQ
  cases p : tn740 b with
  | true =>
    have kb := tb.1 p
    obtain ⟨fB, vB⟩ := up_t fb b0 (kb.le.trans i1)
    cases q : tn370 a with
    | true =>
      have ka := sa.1 q
      obtain ⟨fA, vA⟩ := up_t fa a0 (ka.le.trans i2)
      refine ⟨V, ⟨fA, ?_⟩, ⟨fB, ?_⟩, V0, by linarith only [V1], ?_, fun h _ => ?_, .inl ⟨rfl, rfl⟩⟩
      · change _ ≤ val (up300 true a); rw [vA]; exact m780 la
      · change _ ≤ val (up300 true b); rw [vB]; exact m780 lb
      · change |betainc (val (up300 true a)) (val (up300 true b)) _ - _| ≤ _; rw [vA, vB]
        exact rb (kb.trans_le (by norm_num)) ka
      · change _ ≤ val (up300 true a) at h; rw [vA] at h; exact absurd h (n8 (h370 ka))
    | false =>
      have ka := not_lt.1 (nf sa q)
      obtain ⟨fA, vA⟩ := up_f fa
      obtain ⟨g1, g2⟩ := inc_one ka ma b0 c1 (h740 kb) lx ly
      have V1' := betainc_le_one a0 (mul_pos (by positivity : (0 : ℝ) < 2 ^ 300) b0) x0.le x1.le
      rw [← hV] at g1 g2
      refine ⟨2 ^ 300 * V, ⟨fA, ?_⟩, ⟨fB, ?_⟩, by
        positivity, by generalize betainc (val a) (2 ^ 300 * val b) (val x) = z at *; linarith only [g2, V1'], ?_, fun _ h => ?_, .inr ⟨rfl, rfl⟩⟩
      · change _ ≤ val (up300 false a); rw [vA]; exact i4.trans ka
      · change _ ≤ val (up300 true b); rw [vB]; exact m780 lb
      · change |betainc (val (up300 false a)) (val (up300 true b)) _ - _| ≤ _; rw [vA, vB]
        exact near2 g1 g2
      · change _ ≤ val (up300 true b) at h; rw [vB] at h; exact absurd h (n8 (h744 (h740 kb)))
  | false =>
    have kb := not_lt.1 (nf tb p)
    cases q : tn740 a with
    | true =>
      have ka := ta.1 q
      obtain ⟨fA, vA⟩ := up_t fa a0 (ka.le.trans i1)
      cases s : tn370 b with
      | true =>
        have kb' := sb.1 s
        obtain ⟨fB, vB⟩ := up_t fb b0 (kb'.le.trans i2)
        refine ⟨V, ⟨fA, ?_⟩, ⟨fB, ?_⟩, V0, by linarith only [V1], ?_, fun h _ => ?_, .inl ⟨rfl, rfl⟩⟩
        · change _ ≤ val (up300 true a); rw [vA]; exact m780 la
        · change _ ≤ val (up300 true b); rw [vB]; exact m780 lb
        · change |betainc (val (up300 true a)) (val (up300 true b)) _ - _| ≤ _; rw [vA, vB]
          exact rb kb' (ka.trans_le (by norm_num))
        · change _ ≤ val (up300 true a) at h; rw [vA] at h; exact absurd h (n8 (h744 (h740 ka)))
      | false =>
        have kb' := not_lt.1 (nf sb s)
        obtain ⟨fB, vB⟩ := up_f fb
        obtain ⟨g1, g2⟩ := inc_top a0 (ka.le.trans (by norm_num)) kb' mb lx ly
        obtain ⟨g3, g4⟩ := inc_top (mul_pos (by positivity : (0 : ℝ) < 2 ^ 300) a0) (h740 ka) kb' mb lx ly
        rw [← hV] at g1 g2
        refine ⟨V, ⟨fA, ?_⟩, ⟨fB, ?_⟩, V0, by linarith only [V1], ?_, fun h _ => ?_, .inl ⟨rfl, rfl⟩⟩
        · change _ ≤ val (up300 true a); rw [vA]; exact m780 la
        · change _ ≤ val (up300 false b); rw [vB]; exact i3.trans kb
        · change |betainc (val (up300 true a)) (val (up300 false b)) _ - _| ≤ _; rw [vA, vB]
          generalize betainc (2 ^ 300 * val a) (val b) (val x) = z at *
          rw [abs_le]; constructor
          · linarith only [g2, g3]
          · linarith only [g1, g4]
        · change _ ≤ val (up300 true a) at h; rw [vA] at h; exact absurd h (n8 (h744 (h740 ka)))
    | false =>
      have ka := not_lt.1 (nf ta q)
      obtain ⟨fA, vA⟩ := up_f fa
      obtain ⟨fB, vB⟩ := up_f fb
      refine ⟨V, ⟨fA, ?_⟩, ⟨fB, ?_⟩, V0, by linarith only [V1], ?_, fun _ _ => ?_, .inl ⟨rfl, rfl⟩⟩
      · change _ ≤ val (up300 false a); rw [vA]; exact i3.trans ka
      · change _ ≤ val (up300 false b); rw [vB]; exact i3.trans kb
      · change |betainc (val (up300 false a)) (val (up300 false b)) _ - _| ≤ _; rw [vA, vB, ← hV, sub_self, abs_zero]
        positivity
      · change betainc (val (up300 false a)) (val (up300 false b)) _ = _; rw [vA, vB, ← hV]

/-- **Either kernel**, for scaled parameters. -/
private theorem sideK_ok {K1 : K1F} {K2 : K2F} (h1 : ∀ {bo : Bool} {a B : Binary64} {y x : Pair} {X : ℝ}, KRaw bo a B y x X →
      KOK1 (!bo) (K1 bo a B y x) (kV bo (K1 bo a B y x).2.2.2 a B (val a + if bo then 8 else 0) X)) (h2 : K2OK K2)
    {a b x : Binary64} {W : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 1 / 2 ^ 780 ≤ val a) (b0 : 1 / 2 ^ 780 ≤ val b) (x0 : 0 < val x) (x1 : val x < 1)
    (W0 : 0 ≤ W) (n : |betainc (val a) (val b) (val x) - W| ≤ 101 / 100 / 2 ^ 58 * W) (n' : 8 ≤ val a → 8 ≤ val b → betainc (val a) (val b) (val x) = W) :
    Own (sideK K1 K2 a b x).2.2.2 (sideK K1 K2 a b x) W := by
  have p780 : (0 : ℝ) < 1 / 2 ^ 780 := by positivity
  have a0' := lt_of_lt_of_le p780 a0
  have b0' := lt_of_lt_of_le p780 b0
  have lx := pos_min fx x0
  have y53 : 1 / 2 ^ 53 ≤ 1 - val x := by
    have := lt_one_le fx (by rw [abs_of_pos x0]; exact x1)
    rw [abs_of_pos x0] at this
    linarith only [this]
  have ly : 1 / 2 ^ 1074 ≤ 1 - val x := le_trans (by norm_num) y53
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel)
  push_cast at v8
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vz
  have hX := Dw.single (a := x) fx fz vz
  have hY : Dw 0 (t2s (d64 0x3ff0000000000000) (-x)) (1 - val x) ∧ Nm (t2s (d64 0x3ff0000000000000) (-x)) := by
    have fn := neg_fin fx
    have b : (1 : ℝ) ≤ 2 ^ 899 := one_le_pow₀ (by norm_num)
    obtain ⟨g1, g2, ts⟩ := t2s_x d64_one.1 fn (by rw [d64_one.2, abs_one]; exact b) (by rw [val_neg fx, abs_neg, abs_of_pos x0]; exact x1.le.trans b)
    have s := ts.sum
    rw [d64_one.2, val_neg fx, ← sub_eq_add_neg] at s
    exact ⟨⟨g1, g2, ts.err.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)), by rw [s, sub_self, abs_zero]; positivity⟩, ts.err⟩
  have la : decide (a < d64 0x4020000000000000) = true ↔ val a < 8 := by rw [decide_eq_true_iff, ← v8]; exact lt_iff fa f8
  have lb : decide (b < d64 0x4020000000000000) = true ↔ val b < 8 := by rw [decide_eq_true_iff, ← v8]; exact lt_iff fb f8
  have nf : ∀ {p : Bool} {q : Prop}, (p = true ↔ q) → p = false → ¬q := fun h h' q => by rw [h.2 q] at h'; exact absurd h' (by decide)
  have h2 := h2 a b x fa fb fx
  unfold sideK
  generalize t2s (d64 0x3ff0000000000000) (-x) = y at *
  have co := betainc_add_betainc a0' b0' x0.le x1.le
  have e1 : (1 : ℝ) - (1 - val x) = val x := by ring
  cases p : decide (a < d64 0x4020000000000000) with
  | true =>
    have ka := la.1 p
    cases q : decide (b < d64 0x4020000000000000) with
    | true =>
      have kb := lb.1 q
      have r := h1 (bo := true) (a := a) (B := b) (y := y) (x := (x, d64 0)) (X := val x)
        ⟨fa, a0', ka.le, fb, b0, kb, hY.1, hY.2, hX.1, hX.2, lx, ly, fun _ => le_trans (by norm_num) y53⟩
      exact own0 r W0 n
    | false =>
      have kb := not_lt.1 (nf lb q)
      have r := h1 (bo := false) (a := b) (B := a) (y := (x, d64 0)) (x := y) (X := 1 - val x)
        ⟨fb, b0', kb, fa, a0, ka, by rw [e1]; exact hX.1, hX.2, hY.1, hY.2, ly, by rw [e1]; exact lx, fun c => absurd c (by decide)⟩
      change Own (!(K1 false b a (x, d64 0) y).2.2.2) (K1 false b a (x, d64 0) y) W
      generalize K1 false b a (x, d64 0) y = k at r ⊢
      cases c : k.2.2.2 with
      | true =>
        rw [c] at r
        change KOK1 true k (betainc (val a) (val b + 0) (1 - (1 - val x))) at r
        rw [e1] at r
        exact own0 (by simpa only [Bool.false_eq_true, ite_false, add_zero] using r) W0 n
      | false =>
        rw [c] at r
        have r : KOK1 true k (betainc (val b) (val a) (1 - val x)) := by
          have := r
          simpa only [kV, Bool.false_eq_true, ite_false, add_zero, Bool.not_false] using this
        exact own1 r W0 (by rw [show betainc (val b) (val a) (1 - val x) - (1 - W) = -(betainc (val a) (val b) (val x) - W) by linarith only [co], abs_neg]; exact n)
  | false =>
    have ka := not_lt.1 (nf la p)
    cases q : decide (b < d64 0x4020000000000000) with
    | true =>
      have kb := lb.1 q
      have r := h1 (bo := false) (a := a) (B := b) (y := y) (x := (x, d64 0)) (X := val x)
        ⟨fa, a0', ka, fb, b0, kb, hY.1, hY.2, hX.1, hX.2, lx, ly, fun c => absurd c (by decide)⟩
      change Own (K1 false a b y (x, d64 0)).2.2.2 (K1 false a b y (x, d64 0)) W
      generalize K1 false a b y (x, d64 0) = k at r ⊢
      cases c : k.2.2.2 with
      | true =>
        rw [c] at r
        have r : KOK1 true k (betainc (val b) (val a) (1 - val x)) := by
          have := r
          simpa only [kV, Bool.false_eq_true, ite_false, ite_true, add_zero, Bool.not_false] using this
        exact own1 r W0 (by rw [show betainc (val b) (val a) (1 - val x) - (1 - W) = -(betainc (val a) (val b) (val x) - W) by linarith only [co], abs_neg]; exact n)
      | false =>
        rw [c] at r
        have r : KOK1 true k (betainc (val a) (val b) (val x)) := by
          have := r
          simpa only [kV, Bool.false_eq_true, ite_false, add_zero, Bool.not_false] using this
        exact own0 r W0 n
    | false =>
      have kb := not_lt.1 (nf lb q)
      have := h2 ka kb x0 x1
      rw [n' ka kb] at this
      exact this

/-- **`I_x(a, b)` within 8 ulp**, for finite `a, b > 0`, `0 < x < 1`, from the two kernels. -/
theorem side_ok {K1 : K1F} {K2 : K2F} (h1 : ∀ {bo : Bool} {a B : Binary64} {y x : Pair} {X : ℝ}, KRaw bo a B y x X →
      KOK1 (!bo) (K1 bo a B y x) (kV bo (K1 bo a B y x).2.2.2 a B (val a + if bo then 8 else 0) X)) (h2 : K2OK K2)
    {a b x : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 0 < val a) (b0 : 0 < val b) (x0 : 0 < val x) (x1 : val x < 1) :
    Fin64 (sideF K1 K2 a b x) ∧ |val (sideF K1 K2 a b x) - betainc (val a) (val b) (val x)| ≤ 8 * ulp (betainc (val a) (val b) (val x)) := by
  obtain ⟨W, ⟨fA, A0⟩, ⟨fB, B0⟩, W0, W1, n, n', s⟩ := sc_ok fa fb fx a0 b0 x0 x1
  have L := last_spec (sideK_ok h1 h2 fA fB fx A0 B0 x0 x1 W0 n n') W0 W1
  unfold sideF
  rcases s with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [s]
    obtain ⟨f, v⟩ := up_f L.1
    exact ⟨f, by change |val (up300 false _) - _| ≤ _; rw [v]; exact L.2.2⟩
  · rw [s]
    obtain ⟨f1, v1⟩ := of_decodes (w := 0x2d30000000000000) (q := 1 / 2 ^ 300) (by decide +kernel)
    push_cast at v1
    exact post_spec f1 v1 (betainc_le_one a0 b0 x0.le x1.le) L

end Mathri.Special.BetaincReg.F64
