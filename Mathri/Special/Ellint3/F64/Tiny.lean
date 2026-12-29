/-
`Π(ν, φ)` for `0 < φ ≤ 2^-26`, `2^-58 ≤ |ν|φ²`, as a double (`tinyF`): `φ + φ³(ν/3 + m/6)` for `|ν| < 1024` (`tl_ok`), the rounded `tinyO` else.
-/
module

public import Mathri.Special.Ellint3.F64.TinyOk
public import Mathri.Promise.Cond
import Mathri.Special.Ellint3.F64.TinyReal
import Mathri.Special.Ellint3.F64.Last
import Mathri.Special.F64.NearU
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Special.Ellint3.F32 _root_.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {k n x : Binary64}

def tl (k n x : Binary64) : Binary64 :=
  x + x * (x * x * (n * d64 w3.toNat + k * k * d64 0x3fc5555555555555))

def tinyF (b : Bool) (W : L64Words) (k n x : Binary64) : Binary64 :=
  if ExecFloat.Binary.abs n < d64 0x4090000000000000 then tl k n x
  else let o := tinyO b W k n x; (o.1.1 + o.1.2) * o.2

private theorem w6p : Fin64 (d64 0x3fc5555555555555) ∧ |val (d64 0x3fc5555555555555) - 1 / 6| ≤ 1 / 2 ^ 55 := by
  have := of_decodes (w := 0x3fc5555555555555) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  exact ⟨this.1, by rw [this.2, abs_le]; push_cast; constructor <;> norm_num⟩

private theorem w1024 : Fin64 (d64 0x4090000000000000) ∧ val (d64 0x4090000000000000) = 1024 := by
  have := of_decodes (w := 0x4090000000000000) (q := 1024) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem self (y : Binary64) : |val y - val y| ≤ 0 := by rw [sub_self, abs_zero]

/-- What is added to `φ`. -/
private theorem tl_corr (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hn : |val n| ≤ 1024) (x0 : 1 / 2 ^ 40 ≤ val x)
    (x1 : val x ≤ 1 / 2 ^ 26) :
    let t := x * (x * x * (n * d64 w3.toNat + k * k * d64 0x3fc5555555555555))
    Fin64 t ∧ |val t - val x * (val x * val x * (val n * (1 / 3) + val k * val k * (1 / 6)))| ≤ 1 / 2 ^ 80 * val x := by
  intro t
  have ax : |val x| ≤ 1 / 2 ^ 26 := by rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ _).trans x0)]; exact x1
  have ak : |val k| ≤ 1 := by rw [abs_of_nonneg k0]; exact k1
  have a3 : |(1 / 3 : ℝ)| ≤ 1 := by norm_num
  have a6 : |(1 / 6 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨f1, e1⟩ := mul_near fk fk (self k) (self k) ak ak (by norm_num)
  have b1 : |val k * val k| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul ak ak (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f2, e2⟩ := mul_near f1 w6p.1 (e1.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 51)) w6p.2 b1 a6 (by norm_num)
  obtain ⟨f3, e3⟩ := mul_near fn w3_ok.1 (self n) w3_ok.2 hn a3 (by norm_num)
  have b2 : |val k * val k * (1 / 6)| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul b1 a6 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have b3 : |val n * (1 / 3)| ≤ 1024 := by rw [abs_mul]; exact (mul_le_mul hn a3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e2 := e2.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 49)
  have e3 := e3.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 42)
  generalize val n * (1 / 3) = N at *
  generalize val k * val k * (1 / 6) = M at *
  have n1 : |val (n * d64 w3.toNat)| ≤ 1025 := by have := abs_sub_abs_le_abs_sub (val (n * d64 w3.toNat)) N; norm_num at e3; linarith only [this, e3, b3]
  have n2 : |val (k * k * d64 0x3fc5555555555555)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (k * k * d64 0x3fc5555555555555)) M; norm_num at e2; linarith only [this, e2, b2]
  obtain ⟨f4, e4, -⟩ := rn_add f3 f2 n1 n2 (by norm_num)
  have e4 := weaken_η e4
  have n3 := (abs_add_le (val (n * d64 w3.toNat)) (val (k * k * d64 0x3fc5555555555555))).trans (add_le_add n1 n2)
  have e5 : |val (n * d64 w3.toNat + k * k * d64 0x3fc5555555555555) - (N + M)| ≤ 1 / 2 ^ 40 := by
    rw [abs_le] at e2 e3 e4 ⊢; norm_num at e2 e3 e4 ⊢; constructor <;> linarith only [e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, n3]
  have b4 : |N + M| ≤ 1025 := (abs_add_le _ _).trans (by linarith only [b2, b3])
  obtain ⟨f5, e6⟩ := mul_near fx fx (self x) (self x) ax ax (by norm_num)
  have b5 : |val x * val x| ≤ 1 / 2 ^ 52 := by rw [abs_mul]; exact (mul_le_mul ax ax (abs_nonneg _) (by positivity)).trans (by norm_num)
  have e6 := e6.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 104)
  obtain ⟨f6, e7⟩ := mul_near f5 f4 e6 e5 b5 b4 (by norm_num)
  have e7 := e7.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 90)
  have b6 : |val x * val x * (N + M)| ≤ 1 / 2 ^ 41 := by rw [abs_mul]; exact (mul_le_mul b5 b4 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have X : |val x| ≤ val x := by rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ _).trans x0)]
  obtain ⟨f7, e8⟩ := mul_near fx f6 (self x) e7 X b6 (by norm_num at x1 ⊢; linarith only [x1])
  refine ⟨f7, e8.trans ?_⟩
  norm_num at x0 ⊢; linarith only [x0]

/-- **`|ν| ≤ 1024`.** -/
theorem tl_ok (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hn : |val n| ≤ 1024) (x0 : 0 < val x)
    (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) : CondClose (tl k n x) (incP (val n) (val k ^ 2) (val x)) 0 0 := by
  have x2 : 1 / 2 ^ 40 ≤ val x := by
    refine le_of_sq_le_sq ?_ x0.le
    have := mul_le_mul_of_nonneg_right hn (sq_nonneg (val x))
    norm_num at h this ⊢; linarith only [h, this]
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  have xx : val x ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ x0.le x1 2).trans (by norm_num)
  obtain ⟨-, p⟩ := tn_poly (ν := val n) m0 m1 x0 x1 ((mul_le_mul hn xx (sq_nonneg _) (by norm_num)).trans (by norm_num))
  obtain ⟨ft, et⟩ := tl_corr fk fn fx k0 k1 hn x2 x1
  have c0 : |val x ^ 2 * (val n / 3 + val k ^ 2 / 6)| ≤ 1 / 2 ^ 41 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have : |val n / 3 + val k ^ 2 / 6| ≤ 1025 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_of_nonneg m0]; norm_num; linarith only [hn, m1]
    exact (mul_le_mul xx this (abs_nonneg _) (by positivity)).trans (by norm_num)
  unfold tl
  rw [show val x * (val x * val x * (val n * (1 / 3) + val k * val k * (1 / 6))) = val x * (val x ^ 2 * (val n / 3 + val k ^ 2 / 6)) by ring] at et
  generalize x * (x * x * (n * d64 w3.toNat + k * k * d64 0x3fc5555555555555)) = t at *
  generalize val x ^ 2 * (val n / 3 + val k ^ 2 / 6) = C at *
  generalize incP (val n) (val k ^ 2) (val x) = Pv at *
  have q : |val x * C| ≤ val x * (1 / 2 ^ 41) := by rw [abs_mul, abs_of_pos x0]; exact mul_le_mul_of_nonneg_left c0 x0.le
  have P0 : val x / 2 ≤ Pv := by
    rw [mul_add, mul_one, abs_le] at p; rw [abs_le] at q
    norm_num at p q; linarith only [p.1, p.2, q.1, q.2, x0]
  have s : |val x + val t - Pv| ≤ |Pv| / 2 ^ 54 := by
    rw [abs_of_nonneg (by linarith only [P0, x0] : 0 ≤ Pv), abs_le]
    rw [mul_add, mul_one, abs_le] at p; rw [abs_le] at et
    norm_num at p et ⊢; constructor <;> linarith only [p.1, p.2, et.1, et.2, P0, x0]
  have ff : Fin64 (x + t) := by
    refine add_fin fx ft ?_
    rw [abs_le] at et q ⊢; norm_num at et q x1 ⊢; constructor <;> linarith only [et.1, et.2, q.1, q.2, x0, x1]
  refine .of_ulp ff ?_ le_rfl
  rw [zpow_zero, one_mul, add_val ff]
  exact faithful_rel s

private theorem sum_fin {a c : Binary64} (fa : Fin64 a) (fc : Fin64 c) (ha : |val a| ≤ 2 ^ 540) (hc : |val c| ≤ 2 ^ 540) : Fin64 (a + c) := by
  refine add_fin fa fc ((abs_add_le _ _).trans ((add_le_add ha hc).trans ?_))
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num

/-- From the pair scaled down to the one that is not. -/
private theorem up {P V G A : ℝ} {j : ℕ} (h : |P * 2 ^ (-(j : ℤ)) - V| ≤ 3 / 10 / 2 ^ 53 * |V| + A / 2 ^ 58 * G) (A1 : A ≤ 1) (G0 : 0 ≤ G) :
    |P - V * 2 ^ j| ≤ (4998 / 10000 * |V * 2 ^ j| + G * 2 ^ j / 2) / 2 ^ 53 ∧ V * 2 ^ j * 2 ^ (-(j : ℤ)) = V ∧ G * 2 ^ j * 2 ^ (-(j : ℤ)) = G := by
  have p : (0 : ℝ) < 2 ^ j := by positivity
  rw [zpow_neg, zpow_natCast] at h ⊢
  refine ⟨?_, by field_simp, by field_simp⟩
  have a := mul_le_mul_of_nonneg_right h p.le
  rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, mul_assoc, inv_mul_cancel₀ p.ne', mul_one] at a
  refine a.trans ?_
  rw [abs_mul, abs_of_pos p]
  have g := mul_nonneg G0 p.le
  have g' := mul_le_mul_of_nonneg_right A1 g
  have v := mul_nonneg (abs_nonneg V) p.le
  rw [show (3 / 10 / 2 ^ 53 * |V| + A / 2 ^ 58 * G) * 2 ^ j = 3 / 10 / 2 ^ 53 * (|V| * 2 ^ j) + A * (G * 2 ^ j) / 2 ^ 58 by ring]
  generalize G * 2 ^ j = g1 at *
  generalize |V| * 2 ^ j = v1 at *
  norm_num at g' ⊢; linarith only [g, g', v]

private theorem gG_nn (ν m φ : ℝ) : 0 ≤ gG ν m φ := by unfold gG dl; positivity

/-- **`Π` for the tiny amplitudes.** -/
theorem tinyF_ok (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k)
    (k1 : val k ≤ 1) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2 ^ 26) (h : 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) (hw : 1 - val n * sin (val x) ^ 2 ≠ 0) :
    (val n ≤ 1 → CondClose (tinyF b W k n x) (incP (val n) (val k ^ 2) (val x)) 0 0) ∧
      CondClose (tinyF b W k n x) (incP (val n) (val k ^ 2) (val x)) (gG (val n) (val k ^ 2) (val x)) 0 := by
  have G0 := gG_nn (val n) (val k ^ 2) (val x)
  have two : CondClose (tinyF b W k n x) (incP (val n) (val k ^ 2) (val x)) 0 0 →
      (val n ≤ 1 → CondClose (tinyF b W k n x) (incP (val n) (val k ^ 2) (val x)) 0 0) ∧
        CondClose (tinyF b W k n x) (incP (val n) (val k ^ 2) (val x)) (gG (val n) (val k ^ 2) (val x)) 0 := fun t => And.intro (fun _ => t) (t.mono le_rfl G0 le_rfl)
  have c : ExecFloat.Binary.abs n < d64 0x4090000000000000 ↔ |val n| < 1024 := by rw [lt_iff (abs_fin fn) w1024.1, val_abs fn, w1024.2]
  unfold tinyF at two ⊢
  by_cases c1 : ExecFloat.Binary.abs n < d64 0x4090000000000000
  · rw [ite_eq_left c1] at two ⊢
    exact two (tl_ok fk fn fx k0 k1 (c.1 c1).le x0 x1 h)
  rw [ite_eq_right c1] at two ⊢
  have c2 := not_lt.1 (mt c.2 c1)
  have go : ∀ {G A : ℝ}, 0 ≤ G → A ≤ 1 → Fin64 (tinyO b W k n x).1.1 ∧ Fin64 (tinyO b W k n x).1.2 ∧ |val (tinyO b W k n x).1.1| ≤ 2 ^ 540 ∧
      |val (tinyO b W k n x).1.2| ≤ 2 ^ 540 ∧ (∃ j : ℕ, j ≤ 961 ∧ Fin64 (tinyO b W k n x).2 ∧ val (tinyO b W k n x).2 = 2 ^ (-(j : ℤ))) →
      |(val (tinyO b W k n x).1.1 + val (tinyO b W k n x).1.2) * val (tinyO b W k n x).2 - incP (val n) (val k ^ 2) (val x)| ≤
        3 / 10 / 2 ^ 53 * |incP (val n) (val k ^ 2) (val x)| + A / 2 ^ 58 * G →
      CondClose (((tinyO b W k n x).1.1 + (tinyO b W k n x).1.2) * (tinyO b W k n x).2) (incP (val n) (val k ^ 2) (val x)) G 0 := by
    rintro G A g0 a1 ⟨f1, f2, g1, g2, j, -, f3, v3⟩ e
    rw [v3] at e
    obtain ⟨e1, e2, e3⟩ := up e a1 g0
    have fs := sum_fin f1 f2 g1 g2
    have := last_ok (D := G) fs (add_val fs) f3 v3 (by positivity) e1 e3.le (.inl (by omega))
    rwa [e2] at this
  rcases le_abs'.1 c2 with t | t
  · obtain ⟨f1, f2, g1, g2, j, e⟩ := tn_neg b W fk fn fx k0 k1 t x0 x1 h
    refine two (go (A := 0) le_rfl zero_le_one ⟨f1, f2, g1, g2, j⟩ ?_)
    rw [mul_zero, add_zero]
    exact e.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · obtain ⟨f1, f2, g1, g2, j, e⟩ := tn_pos b hI fk fn fx k0 k1 t x0 x1 h hw
    exact ⟨fun u => absurd (t.trans u) (by norm_num), go (A := 1) G0 le_rfl ⟨f1, f2, g1, g2, j⟩ e⟩

end Mathri.Special.Ellint3.F64
