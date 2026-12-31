/-
Rounding errors of a straight-line binary64 formula in the scale of a small `S`: `Sc S k B e X x` says that `X` is finite, `|x| ≤ B·S^k` and
`|X - x| ≤ e·S^k`. The bounds of a whole formula (`Ex`) are computed by `Ex.bd` on rationals, by the kernel (`Ex.sound`).
-/
module

public import Mathri.Special.GammaInc.Rel
public import Mathri.Erf.F32.Poly
import Mathri.Special.F64.CallD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open Mathri.Erf (dq)

def Sc (S : ℝ) (k : ℤ) (B e : ℝ) (X : Binary64) (x : ℝ) : Prop := Fin64 X ∧ |x| ≤ B * S ^ k ∧ |val X - x| ≤ e * S ^ k

/-- A scale. -/
structure Scale (S : ℝ) (S0 : ℚ) : Prop where
  lo : 1 / 2 ^ 150 ≤ S
  hi : S ≤ S0
  one : S0 ≤ 1

section
variable {S : ℝ} {S0 : ℚ} {k l : ℤ} {B C e d : ℝ} {X Y : Binary64} {x y : ℝ}

theorem Scale.pos (h : Scale S S0) : 0 < S := lt_of_lt_of_le (by positivity) h.lo

theorem Scale.pow (h : Scale S S0) (hk : |k| ≤ 6) : 1 / 2 ^ 900 ≤ S ^ k ∧ S ^ k ≤ 2 ^ 900 := by
  have S1 : S ≤ 1 := h.hi.trans (by exact_mod_cast h.one)
  have p := h.pos
  obtain ⟨h1, h2⟩ := abs_le.1 hk
  have a : S ^ (6 : ℤ) ≤ S ^ k := zpow_le_zpow_right_of_le_one₀ p S1 h2
  have b : S ^ k ≤ S ^ (-6 : ℤ) := zpow_le_zpow_right_of_le_one₀ p S1 h1
  have c : (1 / 2 ^ 150 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by positivity) h.lo 6
  have c' : (1 / 2 ^ 150 : ℝ) ^ 6 = 1 / 2 ^ 900 := by rw [div_pow, one_pow, ← pow_mul]
  rw [c'] at c
  have e : S ^ (6 : ℤ) = S ^ 6 := by norm_cast
  have e' : S ^ (-6 : ℤ) = 1 / S ^ 6 := by rw [zpow_neg, e, one_div]
  rw [e] at a
  rw [e'] at b
  refine ⟨c.trans a, b.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 2 ^ 900)
  rwa [mul_one_div_cancel (by positivity)] at this

/-- The error after a rounding. -/
def rE (B e : ℚ) : ℚ := e + (B + e) / 2 ^ 53 + 1 / 2 ^ 100

private theorem rnd (h : Scale S S0) (hk : |k| ≤ 6) {z : ℝ} (hx : |x| ≤ B * S ^ k) (hz : |z - x| ≤ e * S ^ k) (hB : B + e ≤ 2 ^ 60) :
    |z| ≤ 2 ^ (1023 : ℤ) ∧ |Model.roundAt fmt z - x| ≤ (e + (B + e) / 2 ^ 53 + 1 / 2 ^ 100) * S ^ k := by
  obtain ⟨p1, p2⟩ := h.pow hk
  have p0 : 0 < S ^ k := zpow_pos h.pos k
  have a : |z| ≤ (B + e) * S ^ k := by
    have := abs_sub_abs_le_abs_sub z x
    linarith only [this, hx, hz]
  have b : (B + e) * S ^ k ≤ 2 ^ 60 * 2 ^ 900 := mul_le_mul hB p2 p0.le (by positivity)
  refine ⟨(a.trans b).trans ?_, ?_⟩
  · rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have r := rn64 z
  have t := abs_sub_le (Model.roundAt fmt z) z x
  have q : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * S ^ k := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left p1 (by positivity)); rw [one_div_mul_one_div, ← pow_add]
  have m := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  calc _ ≤ 1 / 2 ^ 53 * ((B + e) * S ^ k) + 1 / 2 ^ 100 * S ^ k + e * S ^ k := by linarith only [r, t, q, m, hz]
    _ = _ := by ring

theorem Sc.mul (h : Scale S S0) (hX : Sc S k B e X x) (hY : Sc S l C d Y y) (hk : |k + l| ≤ 6) (hB : B * C + (B * d + C * e + e * d) ≤ 2 ^ 60) :
    Sc S (k + l) (B * C) (B * d + C * e + e * d + (B * C + (B * d + C * e + e * d)) / 2 ^ 53 + 1 / 2 ^ 100) (X * Y) (x * y) := by
  obtain ⟨fX, bX, eX⟩ := hX
  obtain ⟨fY, bY, eY⟩ := hY
  have p := h.pos.ne'
  have b : |x * y| ≤ B * C * S ^ (k + l) := by
    rw [abs_mul, zpow_add₀ p]
    refine (mul_le_mul bX bY (abs_nonneg _) ((abs_nonneg _).trans bX)).trans (le_of_eq (by ring))
  have z : |val X * val Y - x * y| ≤ (B * d + C * e + e * d) * S ^ (k + l) := by
    rw [show val X * val Y - x * y = x * (val Y - y) + y * (val X - x) + (val X - x) * (val Y - y) by ring, zpow_add₀ p]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_).trans (le_of_eq
      (show B * S ^ k * (d * S ^ l) + C * S ^ l * (e * S ^ k) + e * S ^ k * (d * S ^ l) = _ by ring)))
    · rw [abs_mul]; exact mul_le_mul bX eY (abs_nonneg _) ((abs_nonneg _).trans bX)
    · rw [abs_mul]; exact mul_le_mul bY eX (abs_nonneg _) ((abs_nonneg _).trans bY)
    · rw [abs_mul]; exact mul_le_mul eX eY (abs_nonneg _) ((abs_nonneg _).trans eX)
  obtain ⟨r1, r2⟩ := rnd h hk b z hB
  have f := mul_fin fX fY r1
  exact ⟨f, b, by rw [mul_val f]; exact r2⟩

theorem Sc.add (h : Scale S S0) (hX : Sc S k B e X x) (hY : Sc S k C d Y y) (hk : |k| ≤ 6) (hB : B + C + (e + d) ≤ 2 ^ 60) :
    Sc S k (B + C) (e + d + (B + C + (e + d)) / 2 ^ 53 + 1 / 2 ^ 100) (X + Y) (x + y) := by
  obtain ⟨fX, bX, eX⟩ := hX
  obtain ⟨fY, bY, eY⟩ := hY
  have b : |x + y| ≤ (B + C) * S ^ k := (abs_add_le _ _).trans ((add_le_add bX bY).trans (le_of_eq (by ring)))
  have z : |val X + val Y - (x + y)| ≤ (e + d) * S ^ k := by
    rw [add_sub_add_comm]; exact (abs_add_le _ _).trans ((add_le_add eX eY).trans (le_of_eq (by ring)))
  obtain ⟨r1, r2⟩ := rnd h hk b z hB
  have f := add_fin fX fY r1
  exact ⟨f, b, by rw [add_val f]; exact r2⟩

theorem Sc.sub (h : Scale S S0) (hX : Sc S k B e X x) (hY : Sc S k C d Y y) (hk : |k| ≤ 6) (hB : B + C + (e + d) ≤ 2 ^ 60) :
    Sc S k (B + C) (e + d + (B + C + (e + d)) / 2 ^ 53 + 1 / 2 ^ 100) (X - Y) (x - y) := by
  obtain ⟨fX, bX, eX⟩ := hX
  obtain ⟨fY, bY, eY⟩ := hY
  have b : |x - y| ≤ (B + C) * S ^ k := (abs_sub x y).trans ((add_le_add bX bY).trans (le_of_eq (by ring)))
  have z : |val X - val Y - (x - y)| ≤ (e + d) * S ^ k := by
    rw [sub_sub_sub_comm]; exact (abs_sub _ _).trans ((add_le_add eX eY).trans (le_of_eq (by ring)))
  obtain ⟨r1, r2⟩ := rnd h hk b z hB
  have f := sub_fin fX fY r1
  exact ⟨f, b, by rw [sub_val f]; exact r2⟩

theorem Sc.neg (hX : Sc S k B e X x) : Sc S k B e (-X) (-x) := by
  obtain ⟨f, b, z⟩ := hX
  exact ⟨neg_fin f, by rwa [abs_neg], by rw [val_neg f, show -val X - -x = -(val X - x) by ring, abs_neg]; exact z⟩

theorem Sc.mono (h : Scale S S0) (hX : Sc S k B e X x) (h1 : B ≤ C) (h2 : e ≤ d) : Sc S k C d X x := by
  have p := (zpow_pos h.pos k).le
  exact ⟨hX.1, hX.2.1.trans (mul_le_mul_of_nonneg_right h1 p), hX.2.2.trans (mul_le_mul_of_nonneg_right h2 p)⟩

/-- A constant in the scale `S^-k`. -/
theorem Sc.const (h : Scale S S0) {w : ℕ} {q : ℚ} (hw : decodes w (dq w) = true) (k : ℕ) :
    Sc S (-k) (|q| * S0 ^ k) (|dq w - q| * S0 ^ k) (f64w w) q := by
  obtain ⟨f, v⟩ := of_decodes hw
  have p := h.pos
  have a : 1 ≤ (S0 : ℝ) ^ k * S ^ (-k : ℤ) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]; exact pow_le_pow_left₀ p.le h.hi k
  refine ⟨f, ?_, ?_⟩
  · rw [mul_assoc]; push_cast; exact le_mul_of_one_le_right (abs_nonneg _) a
  · rw [mul_assoc]; push_cast
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (abs_nonneg _) a)
    change |val (ExecFloat.Binary.ofNatBits w : Binary64) - _| = _; rw [v]
end

/-- A formula: variables, constants (the word, the number meant, its scale) and operations. -/
inductive Ex
  | v (i : ℕ)
  | c (w : ℕ) (q : ℚ) (k : ℕ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)

/-- The scale's exponent and the two bounds. -/
structure Bn where
  k : ℤ
  B : ℚ
  e : ℚ

namespace Ex

/-- The program. -/
def F (ρ : ℕ → Binary64) : Ex → Binary64
  | v i => ρ i
  | c w _ _ => f64w w
  | add a b => a.F ρ + b.F ρ
  | sub a b => a.F ρ - b.F ρ
  | mul a b => a.F ρ * b.F ρ
  | neg a => -a.F ρ

/-- The number. -/
noncomputable def R (ρ : ℕ → ℝ) : Ex → ℝ
  | v i => ρ i
  | c _ q _ => q
  | add a b => a.R ρ + b.R ρ
  | sub a b => a.R ρ - b.R ρ
  | mul a b => a.R ρ * b.R ρ
  | neg a => -a.R ρ

def sumB (x y : Bn) : Bn := ⟨x.k, x.B + y.B, rE (x.B + y.B) (x.e + y.e)⟩

def mulB (x y : Bn) : Bn := ⟨x.k + y.k, x.B * y.B, rE (x.B * y.B) (x.B * y.e + y.B * x.e + x.e * y.e)⟩

/-- The bounds. -/
def bd (S0 : ℚ) (β : ℕ → Bn) : Ex → Bn
  | v i => β i
  | c w q k => ⟨-k, |q| * S0 ^ k, |dq w - q| * S0 ^ k⟩
  | add a b => sumB (a.bd S0 β) (b.bd S0 β)
  | sub a b => sumB (a.bd S0 β) (b.bd S0 β)
  | mul a b => mulB (a.bd S0 β) (b.bd S0 β)
  | neg a => a.bd S0 β

def okS (x y : Bn) : Bool := x.k == y.k && decide (|x.k| ≤ 6) && decide (x.B + y.B + (x.e + y.e) ≤ 2 ^ 60)

def okM (x y : Bn) : Bool := decide (|x.k + y.k| ≤ 6) && decide (x.B * y.B + (x.B * y.e + y.B * x.e + x.e * y.e) ≤ 2 ^ 60)

/-- Whether the scales agree and nothing overflows. -/
def ok (S0 : ℚ) (β : ℕ → Bn) : Ex → Bool
  | v _ => true
  | c w _ _ => decodes w (dq w)
  | add a b => a.ok S0 β && b.ok S0 β && okS (a.bd S0 β) (b.bd S0 β)
  | sub a b => a.ok S0 β && b.ok S0 β && okS (a.bd S0 β) (b.bd S0 β)
  | mul a b => a.ok S0 β && b.ok S0 β && okM (a.bd S0 β) (b.bd S0 β)
  | neg a => a.ok S0 β

end Ex

/-- `Sc` with rational bounds. -/
def ScB (S : ℝ) (b : Bn) (X : Binary64) (x : ℝ) : Prop := Sc S b.k b.B b.e X x

theorem Ex.sound {S : ℝ} {S0 : ℚ} (h : Scale S S0) {β : ℕ → Bn} {ρ : ℕ → Binary64} {σ : ℕ → ℝ} (hv : ∀ i, ScB S (β i) (ρ i) (σ i)) :
    ∀ t : Ex, t.ok S0 β = true → ScB S (t.bd S0 β) (t.F ρ) (t.R σ)
  | .v i, _ => hv i
  | .c w q k, o => by
    have := Sc.const (q := q) h o k
    unfold ScB Ex.bd; push_cast at this ⊢; exact this
  | .add a b, o => by
    simp only [Ex.ok, Ex.okS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at o
    obtain ⟨⟨oa, ob⟩, ⟨hk, h6⟩, hB⟩ := o
    have A := Ex.sound h hv a oa
    have B := Ex.sound h hv b ob
    unfold ScB at A B
    rw [← hk] at B
    have := Sc.add h A B h6 (by exact_mod_cast hB)
    unfold ScB Ex.bd Ex.sumB rE; push_cast; exact this
  | .sub a b, o => by
    simp only [Ex.ok, Ex.okS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at o
    obtain ⟨⟨oa, ob⟩, ⟨hk, h6⟩, hB⟩ := o
    have A := Ex.sound h hv a oa
    have B := Ex.sound h hv b ob
    unfold ScB at A B
    rw [← hk] at B
    have := Sc.sub h A B h6 (by exact_mod_cast hB)
    unfold ScB Ex.bd Ex.sumB rE; push_cast; exact this
  | .mul a b, o => by
    simp only [Ex.ok, Ex.okM, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨⟨oa, ob⟩, h6, hB⟩ := o
    have A := Ex.sound h hv a oa
    have B := Ex.sound h hv b ob
    unfold ScB at A B
    have := Sc.mul h A B h6 (by exact_mod_cast hB)
    unfold ScB Ex.bd Ex.mulB rE; push_cast; exact this
  | .neg a, o => (Ex.sound h hv a o).neg

/-- Within rounded bounds. -/
def Bn.le (x : Bn) (k : ℤ) (B e : ℚ) : Bool := x.k == k && decide (x.B ≤ B) && decide (x.e ≤ e)

theorem Ex.near {S : ℝ} {S0 : ℚ} (h : Scale S S0) {β : ℕ → Bn} {ρ : ℕ → Binary64} {σ : ℕ → ℝ} (hv : ∀ i, ScB S (β i) (ρ i) (σ i)) (t : Ex) {k : ℤ} {B e : ℚ}
    (o : (t.ok S0 β && (t.bd S0 β).le k B e) = true) : ScB S ⟨k, B, e⟩ (t.F ρ) (t.R σ) := by
  simp only [Bn.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at o
  obtain ⟨o, ⟨rfl, hB⟩, he⟩ := o
  exact Sc.mono h (Ex.sound h hv t o) (by exact_mod_cast hB) (by exact_mod_cast he)

end Mathri.Special.BetaincInv.F32
