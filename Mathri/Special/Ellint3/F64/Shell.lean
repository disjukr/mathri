/-
The binary64 `ellint_3` around its first quadrant `Q` (`pi3F`): the usual arguments (`hotF`), the others out of line (`farF`), and what every
branch needs of the arguments: `main3_ok`, the pair before the last addition, for arguments replaced by `k40`, `n80`.
-/
module

public import Mathri.Special.Ellint3.F64.JoinOk
public import Mathri.Special.Ellint3.F64.Tiny
public import Mathri.Special.Ellint3.F64.Words
public import Mathri.Special.Ellint3.F64.Args
import Mathri.Special.F64.EllMain
import Mathri.Special.Real.CelSize
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.PHR
import Mathri.Cos.F64.Lower
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.Log2 (L64Words)
open Mathri.Special.Expint.F64 (bw ofW)

set_option exponentiation.threshold 2000

/-- The first quadrant: `Π(ν, r)` from `k`, `ν` and the pairs of `sin r`, `cos r`. -/
abbrev QF := Binary64 → Binary64 → Pair → Pair → Pair

/-- What it is to satisfy. -/
structure QFn (Q : QF) : Prop where
  ok : ∀ {k n : Binary64} {s c : Pair} {r : ℝ}, Fin64 k → Fin64 n → 1 / 2 ^ 40 ≤ val k → val k ≤ 1 → 1 / 2 ^ 80 ≤ |val n| → |val n| ≤ 2 ^ 251 → SCOK s c r → 1 / 2 ^ 62 ≤ sin r → 1 / 2 ^ 62 ≤ cos r →
    (1 / 2 ^ 60 ≤ cos r ∨ (val k < 1 ∧ val n ≠ 1)) → 1 - νe n * sin r ^ 2 ≠ 0 → QOk (νe n) (me k) r (Q k n s c)
  fin : ∀ {k n : Binary64} {s c : Pair} {r : ℝ}, Fin64 k → Fin64 n → 1 / 2 ^ 40 ≤ val k → val k ≤ 1 → 1 / 2 ^ 80 ≤ |val n| → |val n| ≤ 2 ^ 251 → SCOK s c r → 1 / 2 ^ 62 ≤ sin r → 1 / 2 ^ 62 ≤ cos r →
    (1 / 2 ^ 60 ≤ cos r ∨ (val k < 1 ∧ val n ≠ 1)) → Fin64 (Q k n s c).1 ∧ Fin64 (Q k n s c).2 ∧ |val (Q k n s c).1| ≤ 2 ^ 800 ∧ |val (Q k n s c).2| ≤ 2 ^ 800
  big : ∀ {k n : Binary64} {s c : Pair} {r : ℝ}, Fin64 k → Fin64 n → 1 / 2 ^ 40 ≤ val k → val k ≤ 1 → val n ≤ -2 ^ 200 → |val n| ≤ 2 ^ 251 → SCOK s c r → 1 / 2 ^ 62 ≤ sin r → 1 / 2 ^ 62 ≤ cos r →
    (1 / 2 ^ 60 ≤ cos r ∨ (val k < 1 ∧ val n ≠ 1)) → |val (Q k n s c).1 + val (Q k n s c).2 - incP (νe n) (me k) r| ≤ 1 / 10 / 2 ^ 53 * incP (νe n) (me k) r

/-! ## The program -/

/-- `max(k, 2^-40)`; `ν`, or `2^-80` for a smaller one. -/
def k40 (k : Binary64) : Binary64 := if aw k < 0x3d70000000000000#64 then d64 0x3d70000000000000 else k
def n80 (n : Binary64) : Binary64 := if aw n < 0x3af0000000000000#64 then d64 0x3af0000000000000 else n

/-- `xs·Π` as a pair. -/
def main3 (b : Bool) (Q : QF) (k n x xs : Binary64) : Pair :=
  let a := argF b x
  joinP b k n x xs a.2.2 (redZ b x) (Q k n a.1 a.2.1)

def hotF (b : Bool) (Q : QF) (k n x : Binary64) : Binary64 :=
  let o := main3 b Q (k40 k) (n80 n) x (d64 0x3ff0000000000000)
  o.1 + o.2

/-- `|ν| ≥ 2^251` is scaled by `4^-j`, `|φ| ≥ 2^400` by `2^-600`. -/
def coldF (b : Bool) (Q : QF) (k n x : Binary64) : Binary64 :=
  let j := if aw n < 0x4fa0000000000000#64 then 0#64 else (xf n - 1272#64) >>> 1
  let e := if aw x < 0x58f0000000000000#64 then 0#64 else 600#64
  let o := main3 b Q (k40 k) (n80 n * xp (1023#64 - (j <<< 1))) x (xp (1023#64 - e))
  (o.1 + o.2) * xp (1023#64 + e - (if d64 0 < n then j <<< 1 else j))

/-- Out of line, for `0 ≤ k ≤ 1` and `0 ≤ φ`. -/
def farF (b : Bool) (W : L64Words) (Q : QF) (k n x : Binary64) : Binary64 :=
  if 0x7ff0000000000000#64 < aw n then d64 0x7ff8000000000000
  else if 0x7ff0000000000000#64 < aw x then d64 0x7ff8000000000000
  else if aw x = 0#64 then x
  else if aw x = 0x7ff0000000000000#64 then
    if aw n = 0x7ff0000000000000#64 then d64 0x7ff8000000000000
    else if d64 0x3ff0000000000000 < n then (if aw k = 0#64 then d64 0x7ff8000000000000 else d64 0xfff0000000000000) else d64 0x7ff0000000000000
  else if aw n = 0x7ff0000000000000#64 then
    if d64 0x3ff921fb54442d18 < x ∧ aw k = 0x3ff0000000000000#64 then d64 0x7ff8000000000000 else if n < d64 0 then d64 0 else d64 0x8000000000000000
  else if d64 0x3ff921fb54442d18 < x ∧ (aw k = 0x3ff0000000000000#64 ∨ bw n = 0x3ff0000000000000#64) then
    if d64 0x3ff0000000000000 < n then d64 0xfff0000000000000 else d64 0x7ff0000000000000
  else if aw x < 0x3e50000000000000#64 then tinyF b W k n x
  else coldF b Q k n x

/-- `|φ| < 2^-26` and `|ν|φ² < 2^-57`: the result is `φ`. -/
def Quick (n x : Binary64) : Prop :=
  aw x < 0x3e50000000000000#64 ∧ aw n < 0x7ff0000000000000#64 ∧ ExecFloat.Binary.abs n * ExecFloat.Binary.abs x * ExecFloat.Binary.abs x < d64 0x3c60000000000000

def Hot (k n x : Binary64) : Prop :=
  aw k < 0x3ff0000000000000#64 ∧ 0x3e50000000000000#64 ≤ aw x ∧ aw x < 0x58f0000000000000#64 ∧ aw n < 0x4fa0000000000000#64 ∧ ¬bw n = 0x3ff0000000000000#64

instance (n x : Binary64) : Decidable (Quick n x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (k n x : Binary64) : Decidable (Hot k n x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- **`ellint_3(k, ν, φ)`.** -/
def pi3F (b : Bool) (W : L64Words) (Q : QF) (k n x : Binary64) : Binary64 :=
  if 0x3ff0000000000000#64 < aw k then ofW (bw x ||| 0x7ff8000000000000#64)
  else if Quick n x then x
  else
    let y := if Hot k n x then hotF b Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x)
      else farF b W Q (ExecFloat.Binary.abs k) n (ExecFloat.Binary.abs x)
    ofW (bw y ^^^ (bw x ^^^ aw x))

/-! ## The replaced arguments -/

variable {k n x xs : Binary64} {Q : QF} {e : ℤ}

theorem k40_ok (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) :
    Fin64 (k40 k) ∧ 1 / 2 ^ 40 ≤ val (k40 k) ∧ val (k40 k) ≤ 1 ∧ (val (k40 k) < 1 ↔ val k < 1) ∧ me (k40 k) = rm (val k ^ 2) := by
  have h := aw_lt fk (c := 0x3d70000000000000#64) (by decide) c_m40
  rw [abs_of_nonneg k0] at h
  unfold k40 me rm
  by_cases c : aw k < 0x3d70000000000000#64
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3d70000000000000) (q := 1 / 2 ^ 40) (by decide +kernel)
    have v' : val (d64 0x3d70000000000000) = 1 / 2 ^ 40 := by rw [v]; norm_num
    have c' := h.1 c
    have s : val k ^ 2 < 1 / 2 ^ 80 := lt_of_lt_of_eq (pow_lt_pow_left₀ c' k0 two_ne_zero) (by norm_num)
    rw [ite_eq_left c, v', ite_eq_left s, ite_eq_right (by norm_num)]
    exact ⟨f, le_rfl, by norm_num, ⟨fun _ => c'.trans (by norm_num), fun _ => by norm_num⟩, by norm_num⟩
  · have c' := not_lt.1 (mt h.2 c)
    have s : ¬val k ^ 2 < 1 / 2 ^ 80 := not_lt.2 (le_of_eq_of_le (by norm_num) (pow_le_pow_left₀ (by positivity) c' 2))
    rw [ite_eq_right c, ite_eq_right s]
    refine ⟨fk, c', k1, Iff.rfl, ?_⟩
    by_cases t : val k = 1
    · rw [ite_eq_left t, ite_eq_left (by rw [t]; norm_num)]
    · rw [ite_eq_right t, ite_eq_right fun u => t ((pow_eq_one_iff_of_nonneg k0 two_ne_zero).1 u)]

theorem n80_ok (fn : Fin64 n) : Fin64 (n80 n) ∧ 1 / 2 ^ 80 ≤ |val (n80 n)| ∧ (val (n80 n) = 1 ↔ val n = 1) ∧ νe (n80 n) = rn (val n) ∧
    (1 ≤ |val n| → n80 n = n) ∧ (|val n| < 1 → |val (n80 n)| < 1) := by
  have h := aw_lt fn (c := 0x3af0000000000000#64) (by decide) c_m80
  unfold n80 νe rn
  by_cases c : aw n < 0x3af0000000000000#64
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3af0000000000000) (q := 1 / 2 ^ 80) (by decide +kernel)
    have v' : val (d64 0x3af0000000000000) = 1 / 2 ^ 80 := by rw [v]; norm_num
    have c' := h.1 c
    have l : |val n| < 1 := c'.trans (by norm_num)
    rw [ite_eq_left c, v', ite_eq_left c', ite_eq_right (by norm_num)]
    refine ⟨f, by rw [abs_of_pos (by positivity)], ⟨fun t => absurd t (by norm_num), fun t => ?_⟩, rfl, fun t => absurd l (not_lt.2 t), fun _ => ?_⟩
    · rw [t, abs_one] at l; exact absurd l (lt_irrefl _)
    · rw [abs_of_pos (by positivity)]; norm_num
  · have c' := mt h.2 c
    rw [ite_eq_right c, ite_eq_right c']
    exact ⟨fn, not_lt.1 c', Iff.rfl, rfl, fun _ => rfl, id⟩

/-- Below `π/2` the cosine stays off 0. -/
theorem cos_60 (fx : Fin64 x) (x0 : 0 < val x) (h : val x < π / 2) : 1 / 2 ^ 60 ≤ cos (val x) := by
  have t := mt (far_iff fx x0).1 (not_le.2 h)
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  have v' : val (d64 0x3ff921fb54442d18) = 884279719003555 / 562949953421312 := by have := v; push_cast at this; exact this
  rw [lt_iff f fx, v', not_lt] at t
  have p := pi_gt_d20
  have a := mul_le_sin (x := π / 2 - val x) (by linarith only [h]) (by linarith only [x0])
  rw [sin_pi_div_two_sub] at a
  refine le_trans ?_ a
  have b : (1 : ℝ) / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith only [pi_le_four]
  have d : 1 / 2 ^ 59 ≤ π / 2 - val x := by norm_num at p t ⊢; linarith only [p, t]
  exact le_trans (by norm_num) (mul_le_mul b d (by positivity) (by positivity))

/-- **The pair before the last addition.** -/
theorem main3_ok (b : Bool) (hQ : QFn Q) (fk : Fin64 k) (k0 : 1 / 2 ^ 40 ≤ val k) (k1 : val k ≤ 1) (fn : Fin64 n) (n0 : 1 / 2 ^ 80 ≤ |val n|) (n1 : |val n| ≤ 2 ^ 251)
    (fx : Fin64 x) (x0 : 1 / 2 ^ 26 ≤ val x) (hd : val x < π / 2 ∨ (val k < 1 ∧ val n ≠ 1)) (ft : Fin64 xs) (vt : val xs = 2 ^ e)
    (he : e = 0 ∧ val x ≤ 2 ^ 400 ∨ e = -600 ∧ 2 ^ 400 ≤ val x) :
    let o := main3 b Q k n x xs
    let S := incP (νe n) (me k) (val x)
    (Fin64 o.1 ∧ Fin64 o.2 ∧ |val o.1| ≤ 2 ^ 900 ∧ |val o.2| ≤ 2 ^ 900) ∧ (1 - νe n * sin (val x) ^ 2 ≠ 0 →
      (νe n < 1 → 0 ≤ S ∧ |val o.1 + val o.2 - 2 ^ e * S| ≤ 4996 / 10000 / 2 ^ 53 * (2 ^ e * S) ∧
        (val n ≤ -2 ^ 200 → |val o.1 + val o.2 - 2 ^ e * S| ≤ 17 / 100 / 2 ^ 53 * (2 ^ e * S)) ∧ (π / 2 ≤ val x → 1 / 2 ^ 130 ≤ S)) ∧
      (1 < νe n → |val o.1 + val o.2 - 2 ^ e * S| ≤ 2 ^ e * ((4996 / 10000 * |S| + 49 / 100 * gD (νe n) (me k) (val x)) / 2 ^ 53))) := by
  intro o S
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  have x1024 : val x ≤ 2 ^ 1024 := by
    have := (Mathri.Sin.abs_val_lt_1024 fx).le
    rwa [abs_of_pos xp, show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
  obtain ⟨r, σ, j, hs, h⟩ := arg_ok b fx x0 ft vt (by omega) (by omega)
    (by
      rcases he with ⟨h, t⟩ | ⟨h, t⟩
      · rw [h, zpow_zero, mul_one]; exact le_trans (by norm_num) x0
      · rw [h, show (2 : ℝ) ^ (-600 : ℤ) = 1 / 2 ^ 600 by rw [zpow_neg, one_div]; norm_cast]
        exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right t (by positivity)))
    (by
      rcases he with ⟨h, t⟩ | ⟨h, t⟩
      · rw [h, zpow_zero, mul_one]; exact t.trans (by norm_num)
      · rw [h, show (2 : ℝ) ^ (-600 : ℤ) = 1 / 2 ^ 600 by rw [zpow_neg, one_div]; norm_cast]
        exact (mul_le_mul_of_nonneg_right x1024 (by positivity)).trans (by norm_num))
  have s2 : sin (val x) ^ 2 = sin r ^ 2 := by
    rw [h.eq, add_comm, sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    rcases h.hσ with t | t <;> rw [t] <;> simp
  have c2 : cos (val x) ^ 2 = cos r ^ 2 := by rw [cos_sq', cos_sq', s2]
  have s0 : 0 < sin r := sin_pos_of_pos_of_lt_pi hs.r0 (by linarith only [hs.r1, pi_pos])
  have ls : 1 / 2 ^ 62 ≤ sin r := by
    have := Mathri.Sin.d1_sin_lower (onGrid_val fx) (by rw [abs_of_pos xp]; exact x0) (Mathri.Sin.abs_val_lt_1024 fx)
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 s2, abs_of_pos s0] at this
    exact le_trans (by norm_num) this
  have lc : 1 / 2 ^ 62 ≤ cos r := by
    have := Mathri.Cos.d1_cos_lower (onGrid_val fx) (Mathri.Sin.abs_val_lt_1024 fx)
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 c2, abs_of_pos hs.c0] at this
    exact le_trans (by norm_num) this
  have o' : o = joinP b k n x xs (argF b x).2.2 (redZ b x) (Q k n (argF b x).1 (argF b x).2.1) := rfl
  by_cases hx : d64 0x3ff921fb54442d18 < x
  · have d := hd.resolve_left (not_lt.2 ((far_iff fx xp).1 hx))
    have p : Par k n := ⟨fk, k0, d.1, fn, n0, n1, d.2⟩
    have eν : νe n = val n := ite_eq_right d.2
    have em : me k = val k ^ 2 := ite_eq_right d.1.ne
    obtain ⟨q1, q2, q3, q4⟩ := hQ.fin fk fn k0 k1 n0 n1 hs ls lc (.inr d)
    refine ⟨joinP_fin b p h q1 q2 q3 q4, fun hw => ?_⟩
    rw [s2] at hw
    have q := hQ.ok fk fn k0 k1 n0 n1 hs ls lc (.inr d) hw
    have qb := fun t => hQ.big fk fn k0 k1 t n1 hs ls lc (.inr d)
    have hS : S = incP (val n) (val k ^ 2) (val x) := by show incP _ _ _ = _; rw [eν, em]
    rw [eν, em] at q qb ⊢
    rw [eν] at hw
    obtain ⟨-, -, a, c⟩ := joinP_ok b p h (fun t => absurd hx t) hw q
    rw [hS, o']
    refine ⟨fun t => ⟨(a t).1, (a t).2.2.1, fun u => (a t).2.2.2 (qb u), fun _ => ?_⟩, fun t => (c t).trans (mul_le_mul_of_nonneg_left ?_ E0.le)⟩
    · have m1 : val k ^ 2 < 1 := pow_lt_one₀ (le_trans (by positivity) k0) d.1 two_ne_zero
      have j1 := far_j h hx
      have J : (1 : ℝ) ≤ j := by exact_mod_cast j1
      obtain ⟨-, A0, s1, -⟩ := join_lt (sq_nonneg (val k)) m1 t hs.r0.le hs.r1 h.hσ j1
      have z := (compPi_size (sq_nonneg (val k)) m1 t).1
      have q : √(1 - val n) ≤ 2 ^ 126 := by
        rw [Real.sqrt_le_left (by positivity)]
        have := (abs_le.1 n1).1
        norm_num at this ⊢; linarith only [this]
      have q0 : 0 < √(1 - val n) := Real.sqrt_pos.2 (by linarith only [t])
      have y : 1 / 2 ^ 126 ≤ π / 2 / √(1 - val n) := by
        rw [div_le_div_iff₀ (by positivity) q0]
        have := mul_le_mul_of_nonneg_right (show 1 ≤ π / 2 by linarith only [pi_gt_three]) (show (0 : ℝ) ≤ 2 ^ 126 by positivity)
        linarith only [this, q]
      have JA := mul_le_mul_of_nonneg_right J A0.le
      have eS : 2 * j * incP (val n) (val k ^ 2) (π / 2) + σ * incP (val n) (val k ^ 2) r = incP (val n) (val k ^ 2) (val x) := by
        rw [h.eq]; exact (join_eq (sq_nonneg _) m1 d.2 h.r0 h.r1 h.c0 h.hσ hw).symm
      rw [eS] at s1
      norm_num at y ⊢; linarith only [z, y, JA, s1]
    · have G := gG_nn (val n) (val k ^ 2) (val x)
      have hp := (far_iff fx xp).1 hx
      have L : gG (val n) (val k ^ 2) (val x) * (π / 2) ≤ gD (val n) (val k ^ 2) (val x) := by
        unfold gG gD
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        rw [abs_of_pos xp]
        exact (mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)).trans hp
      have := mul_le_mul_of_nonneg_left (show 3 / 2 ≤ π / 2 by linarith only [pi_gt_three]) G
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith only [this, L, G]
  · obtain ⟨eo, ex⟩ := joinP_near (k := k) (n := n) (q := Q k n (argF b x).1 (argF b x).2.1) b h hx
    have xl : val x < π / 2 := not_le.1 (mt (far_iff fx xp).2 hx)
    have c60 := cos_60 fx xp xl
    rw [ex] at c60
    have e0 : e = 0 := by
      rcases he with ⟨h, -⟩ | ⟨-, t⟩
      · exact h
      · exact absurd (t.trans xl.le) (not_le.2 (lt_of_le_of_lt (by linarith only [pi_le_four]) (by norm_num : (2 : ℝ) < 2 ^ 400)))
    obtain ⟨q1, q2, q3, q4⟩ := hQ.fin fk fn k0 k1 n0 n1 hs ls lc (.inl c60)
    have up : (2 : ℝ) ^ 800 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hS : S = incP (νe n) (me k) r := by show incP _ _ _ = _; rw [ex]
    rw [o', eo, hS, e0, zpow_zero, one_mul, one_mul, ex]
    refine ⟨⟨q1, q2, q3.trans up, q4.trans up⟩, fun hw => ?_⟩
    have q := hQ.ok fk fn k0 k1 n0 n1 hs ls lc (.inl c60) hw
    have m0 : 0 ≤ me k ∧ me k < 1 := by
      unfold me; split_ifs with t
      · norm_num
      · exact ⟨sq_nonneg _, pow_lt_one₀ (le_trans (by positivity) k0) (lt_of_le_of_ne k1 t) two_ne_zero⟩
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have P0 := (join_lt m0.1 m0.2 t hs.r0.le hs.r1 h.hσ le_rfl (j := 1)).1
      exact ⟨P0, (q.below t).1.trans (mul_le_mul_of_nonneg_right (by norm_num) P0),
        fun u => (hQ.big fk fn k0 k1 u n1 hs ls lc (.inl c60)).trans (mul_le_mul_of_nonneg_right (by norm_num) P0),
        fun u => absurd (ex ▸ xl) (not_lt.2 u)⟩
    · obtain ⟨T, E, e1, T0, E0, hE1, hE2, q3, -⟩ := q.above t
      refine q3.trans ?_
      have G := gG_le (νe n) (me k) r
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith only [hE2, G]

end Mathri.Special.Ellint3.F64
