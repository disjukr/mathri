/-
**`Π(ν, φ)` past `π/2` as a pair** (`joinP_far`; `joinP_near` before it): from a pair `q` of the first quadrant (`QOk`), `h + l` is within

    ν < 1    (c + 0.0626)·2^-53·Π           for a `q` within `c·2^-53` of `Π(ν, r)`, so `0.4996·2^-53·Π` for the `0.437` of `QOk`
    1 < ν    (0.4996·|Π| + 0.495·G)·2^-53    `G = gG ν m φ`

of `Π` before the last addition. The complete integral is within `2^-58` (`compS_ok6`), `2jπ/π` within `2^-68`.
-/
module

public import Mathri.Special.Ellint3.F64.JoinPer
public import Mathri.Special.Ellint3.F64.QOk
public import Mathri.Special.F64.EllArgZ
public import Mathri.Special.Ellint3.F64.JoinReal
public import Mathri.Special.F64.Wp
import Mathri.Special.Ellint3.F64.JoinSum
import Mathri.Special.CompEllint3.F64.PairOk
import Mathri.Special.F64.WpMul
import Mathri.Special.F64.RootScale
import Mathri.Special.F64.EllMain
import Mathri.Special.CompEllint3.F64.Num
import Mathri.F64.TwoSum
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Real.PiBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {ν m r σ c : ℝ} {j : ℕ} {e : ℤ} {k n x xs sg : Binary64} {z q : Pair}

/-- `π/2` against its double. -/
theorem far_iff (fx : Fin64 x) (x0 : 0 < val x) : d64 0x3ff921fb54442d18 < x ↔ Real.pi / 2 ≤ val x := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  have p := Real.pi_gt_d20
  have q := Real.pi_lt_d20
  have v' : val (d64 0x3ff921fb54442d18) = 884279719003555 / 562949953421312 := by have := v; push_cast at this; exact this
  rw [lt_iff f fx, v']
  constructor
  · intro h
    obtain ⟨-, -, c⟩ := word_cmp fx (c := 0x3ff921fb54442d18) (by norm_num)
    obtain ⟨a, b, -⟩ := word_cmp fx (c := 0x3ff921fb54442d18) (by norm_num)
    have e : wordAbs 0x3ff921fb54442d18 = 884279719003555 / 562949953421312 := by unfold wordAbs; norm_num
    have e' : wordAbs (0x3ff921fb54442d18 + 1) = 884279719003555 / 562949953421312 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num
    rw [e, abs_of_pos x0] at a b
    have := word_ge fx (c := 0x3ff921fb54442d18 + 1) (by norm_num) (by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff921fb54442d18 with t | t | t
      · exact absurd (a t) h.asymm
      · exact absurd (b t) h.ne'
      · omega)
    rw [e', abs_of_pos x0] at this
    norm_num at this q ⊢
    linarith only [this, q]
  · intro h
    norm_num at p ⊢
    linarith only [h, p]

theorem Arg.pos (h : Arg x xs sg z r σ j e) : 0 < val x := by
  have : (0 : ℝ) < 2 ^ e := by positivity
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h.lo) this.le

/-- Up to `π/2`. -/
theorem joinP_near (b : Bool) (h : Arg x xs sg z r σ j e) (hx : ¬d64 0x3ff921fb54442d18 < x) : joinP b k n x xs sg z q = q ∧ val x = r := by
  refine ⟨ite_eq_right hx, ?_⟩
  have t := not_le.1 fun t => hx ((far_iff h.fx h.pos).2 t)
  have j0 : j = 0 := by
    by_contra c
    have J : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
    have := mul_le_mul_of_nonneg_right J Real.pi_pos.le
    have e := h.eq
    rcases h.hσ with s | s <;> rw [s] at e <;> linarith only [e, this, h.r0, h.r1, t]
  have e := h.eq
  rw [h.h0 j0, j0] at e
  simpa using e

theorem far_j (h : Arg x xs sg z r σ j e) (hx : d64 0x3ff921fb54442d18 < x) : 1 ≤ j := by
  refine Nat.one_le_iff_ne_zero.2 fun j0 => ?_
  have t := (far_iff h.fx h.pos).1 hx
  have e := h.eq
  rw [h.h0 j0, j0, Nat.cast_zero, zero_mul, zero_add, one_mul] at e
  have := h.c0
  rw [show r = Real.pi / 2 from le_antisymm h.r1 (by rw [← e]; exact t), Real.cos_pi_div_two] at this
  exact this.false

/-- The errors for `1 < ν`, with `S` the sum, `Z` the complete part, `X` and `T` those of the quadrant. -/
private theorem join_bd {S T X Z E g : ℝ} (hσ : σ = 1 ∨ σ = -1) (hS : S = -Z + σ * (T - X)) (X0 : 0 ≤ X) (hZ : 2 * X ≤ Z) (T0 : 0 ≤ T) (E0 : 0 ≤ E)
    (hE : E + 19 / 100 * T ≤ 49 / 100 * g) :
    (2 ^ 42 + 2 ^ 32) / 2 ^ 100 * Z + 1 / 2 ^ 88 * (3 * |S| + 5 * T + g) + (437 / 1000 * X + E) / 2 ^ 53 ≤ (4996 / 10000 * |S| + 495 / 1000 * g) / 2 ^ 53 := by
  norm_num
  rcases hσ with s | s <;> rw [s] at hS <;> rcases abs_cases S with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> linarith only [hS, X0, hZ, T0, E0, hE, b]

/-- **Past `π/2`.** -/
theorem joinP_far (b : Bool) (hp : Par k n) (h : Arg x xs sg z r σ j e) (hx : d64 0x3ff921fb54442d18 < x) (hw : 1 - val n * Real.sin r ^ 2 ≠ 0)
    (hq : QOk (val n) (val k ^ 2) r q) :
    let o := joinP b k n x xs sg z q
    let S := incP (val n) (val k ^ 2) (val x)
    Fin64 o.1 ∧ Fin64 o.2 ∧
      (val n < 1 → 0 < S ∧ |val o.2| ≤ 1 / 2 ^ 40 * (2 ^ e * S) ∧
        ∀ c, 0 ≤ c → c ≤ 1 / 2 → |val q.1 + val q.2 - incP (val n) (val k ^ 2) r| ≤ c / 2 ^ 53 * incP (val n) (val k ^ 2) r →
          |val o.1 + val o.2 - 2 ^ e * S| ≤ (c + 626 / 10000) / 2 ^ 53 * (2 ^ e * S)) ∧
      (1 < val n → |val o.1 + val o.2 - 2 ^ e * S| ≤ 2 ^ e * ((4996 / 10000 * |S| + 495 / 1000 * gG (val n) (val k ^ 2) (val x)) / 2 ^ 53)) := by
  intro o S
  have ho : o = pAd2 (perP b k n x xs z) (sg * xs * q.1, sg * xs * q.2) := ite_eq_left hx
  have j1 := far_j h hx
  obtain ⟨m0, m1, -, -⟩ := hp.box
  have eS : S = 2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * incP (val n) (val k ^ 2) r := by
    show incP _ _ (val x) = _
    rw [h.eq]; exact join_eq m0 m1 hp.hn h.r0 h.r1 h.c0 h.hσ hw
  have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases h.hσ with h | h <;> rw [h] <;> simp
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  -- from the error of the sum
  have fin : ∀ {M a : ℝ}, |val o.1 + val o.2 - 2 ^ e * (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * (val q.1 + val q.2))| ≤ 2 ^ e * M →
      |val q.1 + val q.2 - incP (val n) (val k ^ 2) r| ≤ a → |val o.1 + val o.2 - 2 ^ e * S| ≤ 2 ^ e * (M + a) := fun {M a} h1 h2 => by
    have t := abs_add_le (val o.1 + val o.2 - 2 ^ e * (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * (val q.1 + val q.2)))
      (2 ^ e * (σ * (val q.1 + val q.2 - incP (val n) (val k ^ 2) r)))
    rw [abs_mul (2 ^ e : ℝ) (σ * _), aσ, abs_of_pos E0] at t
    rw [show val o.1 + val o.2 - 2 ^ e * S = val o.1 + val o.2 - 2 ^ e * (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * (val q.1 + val q.2)) +
      2 ^ e * (σ * (val q.1 + val q.2 - incP (val n) (val k ^ 2) r)) by rw [eS]; ring]
    linarith only [t, h1, mul_le_mul_of_nonneg_left h2 E0.le]
  have head : |val q.1| ≤ |val q.1 + val q.2 - incP (val n) (val k ^ 2) r| + |incP (val n) (val k ^ 2) r| + |val q.2| := by
    have t1 := abs_add_le (val q.1 + val q.2 - incP (val n) (val k ^ 2) r) (incP (val n) (val k ^ 2) r - val q.2)
    have t2 := abs_sub (incP (val n) (val k ^ 2) r) (val q.2)
    rw [show val q.1 + val q.2 - incP (val n) (val k ^ 2) r + (incP (val n) (val k ^ 2) r - val q.2) = val q.1 by ring] at t1
    linarith only [t1, t2]
  rcases lt_or_gt_of_ne hp.hn with t | t
  · obtain ⟨B0, A0, s1, s2⟩ := join_lt m0 m1 t h.r0.le h.r1 h.hσ j1
    rw [← eS] at s1 s2
    obtain ⟨q3, q4⟩ := hq.below t
    have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
    have JA := mul_le_mul_of_nonneg_right J A0.le
    have P0 : 0 < S := by linarith only [s1, JA, A0]
    rw [abs_of_nonneg B0] at head
    obtain ⟨F1, F2, er, ln⟩ := join_core b hp h j1 hq.f1 hq.f2 hq.b1 hq.b2 (M := 2 * S) (by rw [abs_of_pos A0]; exact s1)
      (by norm_num at q3 q4 ⊢; linarith only [head, q3, q4, s2, B0, P0]) (by norm_num at q4 ⊢; linarith only [q4, s2, B0, P0])
    rw [← ho] at F1 F2 er ln
    rw [abs_of_pos A0] at er
    have EP := mul_pos E0 P0
    refine ⟨F1, F2, fun _ => ⟨P0, by linarith only [ln, EP], fun c c0 c1 hc => ?_⟩, fun u => absurd u t.asymm⟩
    refine (fin er hc).trans ?_
    rw [show (c + 626 / 10000) / 2 ^ 53 * (2 ^ e * S) = 2 ^ e * ((c + 626 / 10000) / 2 ^ 53 * S) by ring]
    refine mul_le_mul_of_nonneg_left ?_ E0.le
    have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ c / 2 ^ 53)
    rw [add_div, add_mul]
    norm_num at this s1 ⊢
    linarith only [this, s1, P0]
  · obtain ⟨T, E, e1, T0, E1, hE, -, q3, q4⟩ := hq.above t
    obtain ⟨x0, x1, s1, s2⟩ := join_gt m0 m1 t h.r0.le h.r1 h.hσ j1 T0 e1
    rw [← eS] at s1 s2
    have A0 : incP (val n) (val k ^ 2) (Real.pi / 2) ≤ 0 := by linarith only [x0, x1]
    have aA := abs_of_nonpos A0
    have G : gG (val n) (val k ^ 2) (val x) = gG (val n) (val k ^ 2) r := by rw [h.eq]; exact gG_join h.hσ
    have aQ : |incP (val n) (val k ^ 2) r| ≤ T + incX (val k ^ 2 / val n) (val k ^ 2) r := by
      rw [e1]; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg T0, abs_of_nonneg x0]
    rw [← G] at hE q4
    generalize gG (val n) (val k ^ 2) (val x) = g at *
    generalize incX (val k ^ 2 / val n) (val k ^ 2) r = X at *
    have P0 := abs_nonneg S
    have JA : 0 ≤ 2 * j * -incP (val n) (val k ^ 2) (Real.pi / 2) := mul_nonneg (by positivity) (by linarith only [A0])
    have g0 : 0 ≤ g := by linarith only [hE, T0, E1]
    obtain ⟨F1, F2, er, -⟩ := join_core b hp h j1 hq.f1 hq.f2 hq.b1 hq.b2 (M := 3 * |S| + 5 * T + g) (by rw [aA]; linarith only [s1, P0, T0, g0])
      (by norm_num at q3 q4 ⊢; linarith only [head, q3, q4, aQ, s2, P0, T0, E1, hE, g0, x0]) (by norm_num at q4 ⊢; linarith only [q4, s2, P0, T0, g0])
    rw [← ho] at F1 F2 er
    rw [aA] at er
    refine ⟨F1, F2, fun u => absurd u t.asymm, fun _ => (fin er q3).trans (mul_le_mul_of_nonneg_left ?_ E0.le)⟩
    have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
    refine join_bd h.hσ (Z := 2 * j * -incP (val n) (val k ^ 2) (Real.pi / 2)) (by rw [eS, e1]; ring) x0 ?_ T0 E1 hE
    linarith only [x0, x1, mul_le_mul_of_nonneg_right J (by linarith only [A0] : 0 ≤ -incP (val n) (val k ^ 2) (Real.pi / 2))]

/-- `Arg` of the program's reduction. -/
theorem arg_ok (b : Bool) (fx : Fin64 x) (h0 : 1 / 2 ^ 26 ≤ val x) (ft : Fin64 xs) (vt : val xs = 2 ^ e) (e0 : -600 ≤ e) (e1 : e ≤ 0)
    (lo : 1 / 2 ^ 210 ≤ val x * 2 ^ e) (hi : val x * 2 ^ e ≤ 2 ^ 424) :
    ∃ r σ j, SCOK (argF b x).1 (argF b x).2.1 r ∧ Arg x xs (argF b x).2.2 (redZ b x) r σ j e := by
  obtain ⟨r, σ, j, h, f, v, hσ, eq, z⟩ := argF_ok b fx h0
  obtain ⟨z1, z2, z3, z4⟩ := redZ_ok b fx h0 eq hσ h.r0 h.r1
  exact ⟨r, σ, j, h, ⟨fx, eq, hσ, z, h.r0, h.r1, h.c0, z1, z2, z3, z4, f, v, ft, vt, e0, e1, lo, hi⟩⟩

/-- **The pair of `Π(ν, φ)`** on both sides of `π/2`; the scale is used past it only. -/
theorem joinP_ok (b : Bool) (hp : Par k n) (h : Arg x xs sg z r σ j e) (he : ¬d64 0x3ff921fb54442d18 < x → e = 0) (hw : 1 - val n * Real.sin r ^ 2 ≠ 0)
    (hq : QOk (val n) (val k ^ 2) r q) :
    let o := joinP b k n x xs sg z q
    let S := incP (val n) (val k ^ 2) (val x)
    Fin64 o.1 ∧ Fin64 o.2 ∧
      (val n < 1 → 0 ≤ S ∧ |val o.2| ≤ 1 / 2 ^ 40 * (2 ^ e * S) ∧ |val o.1 + val o.2 - 2 ^ e * S| ≤ 4996 / 10000 / 2 ^ 53 * (2 ^ e * S) ∧
        (|val q.1 + val q.2 - incP (val n) (val k ^ 2) r| ≤ 1 / 10 / 2 ^ 53 * incP (val n) (val k ^ 2) r →
          |val o.1 + val o.2 - 2 ^ e * S| ≤ 17 / 100 / 2 ^ 53 * (2 ^ e * S))) ∧
      (1 < val n → |val o.1 + val o.2 - 2 ^ e * S| ≤ 2 ^ e * ((4996 / 10000 * |S| + 495 / 1000 * gG (val n) (val k ^ 2) (val x)) / 2 ^ 53)) := by
  intro o S
  by_cases hx : d64 0x3ff921fb54442d18 < x
  · obtain ⟨F1, F2, a, c⟩ := joinP_far b hp h hx hw hq
    refine ⟨F1, F2, fun t => ?_, c⟩
    obtain ⟨S0, l, g⟩ := a t
    have P := mul_pos (by positivity : (0 : ℝ) < 2 ^ e) S0
    refine ⟨S0.le, l, (g _ (by norm_num) (by norm_num) (hq.below t).1).trans (mul_le_mul_of_nonneg_right (by norm_num) P.le),
      fun u => (g _ (by norm_num) (by norm_num) u).trans (mul_le_mul_of_nonneg_right (by norm_num) P.le)⟩
  · obtain ⟨eo, ex⟩ := joinP_near (k := k) (n := n) (q := q) b h hx
    obtain ⟨m0, m1, -, -⟩ := hp.box
    have ho : o = q := eo
    have hS : S = incP (val n) (val k ^ 2) r := by show incP _ _ (val x) = _; rw [ex]
    rw [ho, hS, he hx, zpow_zero, one_mul, one_mul, ex]
    refine ⟨hq.f1, hq.f2, fun t => ?_, fun t => ?_⟩
    · have B0 := (join_lt m0 m1 t h.r0.le h.r1 h.hσ le_rfl).1
      obtain ⟨q3, q4⟩ := hq.below t
      exact ⟨B0, q4.trans (mul_le_mul_of_nonneg_right (by norm_num) B0), q3.trans (mul_le_mul_of_nonneg_right (by norm_num) B0),
        fun u => u.trans (mul_le_mul_of_nonneg_right (by norm_num) B0)⟩
    · obtain ⟨T, E, -, T0, E0, hE, h1, q3, -⟩ := hq.above t
      exact q3.trans (div_le_div_of_nonneg_right (by linarith only [h1, hE, T0, E0]) (by positivity))

/-- **The pair is finite**, at a pole too. -/
theorem joinP_fin (b : Bool) (hp : Par k n) (h : Arg x xs sg z r σ j e) (f1 : Fin64 q.1) (f2 : Fin64 q.2) (b1 : |val q.1| ≤ 2 ^ 800) (b2 : |val q.2| ≤ 2 ^ 800) :
    let o := joinP b k n x xs sg z q
    Fin64 o.1 ∧ Fin64 o.2 ∧ |val o.1| ≤ 2 ^ 900 ∧ |val o.2| ≤ 2 ^ 900 := by
  intro o
  have big : (2 : ℝ) ^ 800 * 2 ^ 100 = 2 ^ 900 := by norm_num
  have B : (0 : ℝ) < 2 ^ 800 := by positivity
  by_cases hx : d64 0x3ff921fb54442d18 < x
  · have ho : o = pAd2 (perP b k n x xs z) (sg * xs * q.1, sg * xs * q.2) := ite_eq_left hx
    have j1 := far_j h hx
    obtain ⟨-, -, -, A1⟩ := hp.box
    obtain ⟨-, -, Y1⟩ := turn_ok b h j1
    have E0 : (0 : ℝ) < 2 ^ e := by positivity
    have E1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h.e1
    have A := abs_nonneg (incP (val n) (val k ^ 2) (Real.pi / 2))
    have J : 0 ≤ 2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| := by positivity
    have Q := mul_le_mul Y1 A1 A (by positivity)
    obtain ⟨F1, F2, er, ln⟩ := join_core b hp h j1 f1 f2 b1 b2 (M := 2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)| + 2 ^ 845)
      (by linarith only [(by positivity : (0 : ℝ) < 2 ^ 845)]) (by linarith only [b1, J, B, (by norm_num : (2 : ℝ) ^ 845 = 2 ^ 800 * 2 ^ 45)])
      (by linarith only [b2, J, B, (by norm_num : (2 : ℝ) ^ 845 = 2 ^ 800 * 2 ^ 45)])
    rw [← ho] at F1 F2 er ln
    have aσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases h.hσ with h | h <;> rw [h] <;> simp
    have c1 := abs_sub_abs_le_abs_sub (val o.1 + val o.2) (2 ^ e * (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2) + σ * (val q.1 + val q.2)))
    rw [abs_mul (2 ^ e : ℝ), abs_of_pos E0] at c1
    have c2 := abs_add_le (2 * j * incP (val n) (val k ^ 2) (Real.pi / 2)) (σ * (val q.1 + val q.2))
    rw [aσ, abs_mul (2 * (j : ℝ)), abs_of_nonneg (by positivity : 0 ≤ 2 * (j : ℝ))] at c2
    have c3 := abs_add_le (val q.1) (val q.2)
    have c4 := mul_le_mul_of_nonneg_left (c2.trans (add_le_add_right (c3.trans (add_le_add b1 b2)) _)) E0.le
    have c5 := abs_sub (val o.1 + val o.2) (val o.2)
    rw [add_sub_cancel_right] at c5
    have m1 := mul_le_mul_of_nonneg_right E1 B.le
    have p481 : (2 : ℝ) ^ 425 * 2 ^ 56 ≤ 2 ^ 800 := by norm_num
    have p845 : (2 : ℝ) ^ 845 = 2 ^ 800 * 2 ^ 45 := by norm_num
    rw [p845] at er ln
    have JE : 0 ≤ 2 ^ e * (2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)|) := mul_nonneg E0.le J
    have JE' : 2 ^ e * (2 * j * |incP (val n) (val k ^ 2) (Real.pi / 2)|) ≤ 2 ^ 800 := by linarith only [Q, p481]
    refine ⟨F1, F2, ?_, ?_⟩ <;> rw [← big]
    · linarith only [c1, c4, c5, er, ln, m1, JE, JE', B]
    · linarith only [ln, m1, JE, JE', B]
  · rw [show o = q from (joinP_near (k := k) (n := n) (q := q) b h hx).1]
    exact ⟨f1, f2, by linarith only [b1, big, B], by linarith only [b2, big, B]⟩

end Mathri.Special.Ellint3.F64
