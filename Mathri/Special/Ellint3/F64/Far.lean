/-
`pi3F` where `Π` is a real number (`pi3F_res`): `Quick`, `hotF` and `farF`, and the sign of `φ`.
-/
module

public import Mathri.Special.Ellint3.F64.TinyFin
import Mathri.Special.Ellint3.F64.TinyReal
import Mathri.Special.Real.EllPRed
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.PHR
import Mathri.Cos.F64.Lower
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Class
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.F64 FloatLib.Floats _root_.Real Filter Topology
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Special.Expint.F64 (bw ofW)

set_option exponentiation.threshold 2000

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {k n x : Binary64} {Q : QF} {b : Bool}

/-! ## Comparisons -/

theorem one_v : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem one_lt_w (fn : Fin64 n) : d64 0x3ff0000000000000 < n ↔ 1 < val n := by rw [lt_iff one_v.1 fn, one_v.2]

theorem bw_one (fn : Fin64 n) : bw n = 0x3ff0000000000000#64 ↔ val n = 1 := by
  constructor
  · intro h
    have e : n = d64 0x3ff0000000000000 := by rw [← ofW_bw n, h]; rfl
    rw [e]; exact one_v.2
  · intro h
    have a := (aw_eq fn (c := 0x3ff0000000000000#64) (by decide) c_one).2 (by rw [h, abs_one])
    have s : ¬Sgn64 n := by rw [sgn_val fn (by rw [h]; norm_num), h]; norm_num
    have t := xor_aw n
    rw [sgn_w, ite_eq_right s] at t
    rw [← a]; exact BitVec.xor_eq_zero_iff.1 t

/-- `|x|` with the sign of `x`. -/
theorem abs_bw (x : Binary64) : ofW (bw (ExecFloat.Binary.abs x) ^^^ (bw x ^^^ aw x)) = x := by
  rw [← ofW_aw, bw_ofW, BitVec.xor_comm (bw x), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, ofW_bw]

/-! ## The test of the tiny amplitudes -/

theorem quick_ok (fn : Fin64 n) (fx : Fin64 x) : (Quick n x → |val x| < 1 / 2 ^ 26 ∧ |val n| * val x ^ 2 ≤ 102 / 100 / 2 ^ 57) ∧
    (¬Quick n x → |val x| < 1 / 2 ^ 26 → 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) := by
  have t := aw_lt fx (c := 0x3e50000000000000#64) (by decide) c_m26
  have key : |val x| < 1 / 2 ^ 26 → (ExecFloat.Binary.abs n * ExecFloat.Binary.abs x * ExecFloat.Binary.abs x < d64 0x3c60000000000000 →
      |val n| * val x ^ 2 ≤ 102 / 100 / 2 ^ 57) ∧
      (¬ExecFloat.Binary.abs n * ExecFloat.Binary.abs x * ExecFloat.Binary.abs x < d64 0x3c60000000000000 → 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) := by
    intro hx
    obtain ⟨fc, vc⟩ : Fin64 (d64 0x3c60000000000000) ∧ val (d64 0x3c60000000000000) = 1 / 2 ^ 57 := by
      have := of_decodes (w := 0x3c60000000000000) (q := 1 / 2 ^ 57) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; norm_num⟩
    have fa := abs_fin fn
    have fy := abs_fin fx
    have va := val_abs fn
    have vy := val_abs fx
    have hn := (Mathri.Sin.abs_val_lt_1024 fn).le
    rw [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast] at hn
    have p0 := abs_nonneg (val x)
    have q0 := abs_nonneg (val n)
    have b1 : |val n| * |val x| ≤ 2 ^ 998 := (mul_le_mul hn hx.le p0 (by positivity)).trans (by norm_num)
    have z : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := zpow_natCast 2 1023
    have f1 : Fin64 (ExecFloat.Binary.abs n * ExecFloat.Binary.abs x) := by
      refine mul_fin fa fy ?_
      rw [va, vy, abs_of_nonneg (mul_nonneg q0 p0), z]; exact b1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have e1 := weaken_η (roundAt_err (val (ExecFloat.Binary.abs n) * val (ExecFloat.Binary.abs x)))
    rw [← mul_val f1, va, vy, abs_of_nonneg (mul_nonneg q0 p0)] at e1
    generalize ExecFloat.Binary.abs n * ExecFloat.Binary.abs x = P at *
    have e1' := abs_le.1 e1
    have η0 := η_le
    have g1 : |val P| ≤ 2 ^ 999 := by
      rw [abs_le]; norm_num at e1' b1 η0 ⊢
      constructor <;> linarith only [e1'.1, e1'.2, b1, η0, mul_nonneg q0 p0]
    have f2 : Fin64 (P * ExecFloat.Binary.abs x) := by
      refine mul_fin f1 fy ?_
      rw [vy, abs_mul, abs_abs, z]
      exact (mul_le_mul g1 hx.le p0 (by positivity)).trans (by norm_num)
    have e2 := weaken_η (roundAt_err (val P * val (ExecFloat.Binary.abs x)))
    rw [← mul_val f2, vy, abs_mul, abs_abs] at e2
    rw [lt_iff f2 fc, vc]
    generalize val (P * ExecFloat.Binary.abs x) = R at *
    have e3 := mul_le_mul_of_nonneg_right e1 p0
    rw [← abs_of_nonneg p0, ← abs_mul, abs_of_nonneg p0, sub_mul] at e3
    have sq : |val n| * |val x| * |val x| = |val n| * val x ^ 2 := by rw [mul_assoc, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg (val x))]
    rw [sq] at e3
    have T0 : 0 ≤ |val n| * val x ^ 2 := mul_nonneg q0 (sq_nonneg _)
    have e3 : abs (val P * |val x| - |val n| * val x ^ 2) ≤ 1 / 2 ^ 40 * (|val n| * val x ^ 2) + 1 / 2 ^ 200 := by
      refine e3.trans ?_
      rw [show ∀ a b c d : ℝ, (a * (b * c) + d) * c = a * (b * c * c) + d * c from fun a b c d => by ring, sq]
      have := mul_le_mul_of_nonneg_left hx.le (show (0 : ℝ) ≤ 1 / 2 ^ 200 by positivity)
      have h2 := mul_le_mul_of_nonneg_right η0 p0
      have h3 := mul_le_mul_of_nonneg_right (show u + 1 / 2 ^ 70 ≤ 1 / 2 ^ 40 by rw [u_eq]; norm_num) T0
      norm_num at this h2 h3 ⊢
      linarith only [this, h2, h3]
    have e4 : |val P| * |val x| = abs (val P * |val x|) := by rw [abs_mul, abs_abs]
    rw [e4] at e2
    generalize val P * |val x| = S at *
    generalize |val n| * val x ^ 2 = T at *
    have a3 := abs_le.1 e3
    have a4 : |S| ≤ 2 * T + 1 / 2 ^ 200 := by rw [abs_le]; norm_num at a3 ⊢; constructor <;> linarith only [a3.1, a3.2, T0]
    have a2 := abs_le.1 e2
    norm_num at a2 a3 a4 η0 ⊢
    constructor <;> intro h <;> linarith only [h, a2.1, a2.2, a3.1, a3.2, a4, T0]
  exact ⟨fun ⟨a, _, c⟩ => ⟨t.1 a, (key (t.1 a)).1 c⟩, fun h hx => (key hx).2 fun c => h ⟨t.2 hx, fin_w fn, c⟩⟩

/-- `φ` itself. -/
theorem quick_res (k0 : |val k| ≤ 1) (h0 : 0 < |val x|) (h1 : |val x| < 1 / 2 ^ 26) (h2 : |val n| * val x ^ 2 ≤ 102 / 100 / 2 ^ 57) :
    abs (|val x| - incP (val n) (val k ^ 2) |val x|) ≤ 1 / 2 ^ 53 * abs (incP (val n) (val k ^ 2) |val x|) := by
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) k0
  rw [← sq_abs (val x)] at h2
  obtain ⟨-, p⟩ := tn_poly (ν := val n) m0 m1 h0 h1.le (h2.trans (by norm_num))
  have s : |val x| ^ 2 ≤ 1 / 2 ^ 52 := (pow_le_pow_left₀ h0.le h1.le 2).trans (by norm_num)
  have c : abs (|val x| ^ 2 * (val n / 3 + val k ^ 2 / 6)) ≤ 9 / 10 / 2 ^ 54 := by
    have e : |val x| ^ 2 * (val n / 3 + val k ^ 2 / 6) = val n * |val x| ^ 2 / 3 + val k ^ 2 * |val x| ^ 2 / 6 := by ring
    have a := abs_le.1 (show abs (val n * |val x| ^ 2) ≤ 102 / 100 / 2 ^ 57 by rw [abs_mul, abs_of_nonneg (sq_nonneg |val x|)]; exact h2)
    have b := mul_le_mul m1 s (sq_nonneg _) zero_le_one
    have b0 := mul_nonneg m0 (sq_nonneg |val x|)
    rw [e, abs_le]
    generalize |val x| ^ 2 = X at *
    norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b, b0]
  generalize |val x| ^ 2 * (val n / 3 + val k ^ 2 / 6) = C at *
  generalize incP (val n) (val k ^ 2) |val x| = Pv at *
  have d : abs (|val x| * C) ≤ 9 / 10 / 2 ^ 54 * |val x| := by rw [abs_mul, abs_abs, mul_comm]; exact mul_le_mul_of_nonneg_right c h0.le
  have p := abs_le.1 p; have d := abs_le.1 d
  rw [mul_add, mul_one] at p
  have P0 : 0 ≤ Pv := by norm_num at p d; linarith only [p.1, p.2, d.1, d.2, h0]
  rw [abs_of_nonneg P0, abs_le]
  norm_num at p d ⊢
  constructor <;> linarith only [p.1, p.2, d.1, d.2, h0, P0]

/-! ## The sign -/

theorem close_neg {y : Binary64} {v D : ℝ} {p : ℤ} (h : CondClose y v D p) : CondClose (-y) (-v) D p := by
  have e1 : -inf64 = ninf64 := by decide +kernel
  have e2 : -ninf64 = inf64 := by decide +kernel
  unfold CondClose
  rw [Mathri.F64.ulp_neg, neg_neg]
  rcases h with ⟨f, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine .inl ⟨neg_fin f, ?_⟩
    rw [val_neg f, show -val y - -v = -(val y - v) by ring, abs_neg]; exact h
  · exact .inr (.inr ⟨by rw [h, e1], h'⟩)
  · exact .inr (.inl ⟨by rw [h, e2], h'⟩)

/-- What the program returns, of any sign of `φ`. -/
def ResS (ν m φ : ℝ) (y : Binary64) : Prop :=
  ExecFloat.Binary.isNaN y = false ∧ (1 - ν * sin φ ^ 2 ≠ 0 → Tendsto (cutP ν m φ) (𝓝[>] 0) (𝓝 (incP ν m φ)) ∧
    (ν ≤ 1 → CondClose y (incP ν m φ) 0 0) ∧ CondClose y (incP ν m φ) (gD ν m φ) 0)

theorem sin_abs_sq (φ : ℝ) : sin |φ| ^ 2 = sin φ ^ 2 := by rcases abs_choice φ with t | t <;> rw [t]; rw [sin_neg, neg_sq]

theorem res_sgn {ν m : ℝ} {y : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) (hL : 1 - ν * sin (val x) ^ 2 ≠ 0 → Tendsto (cutP ν m |val x|) (𝓝[>] 0) (𝓝 (incP ν m |val x|)))
    (h : Res ν m |val x| y) : ResS ν m (val x) (if Sgn64 x then -y else y) := by
  have s2 := sin_abs_sq (val x)
  have gd : gD ν m |val x| = gD ν m (val x) := by unfold gD dl; rw [abs_abs, s2]
  by_cases s : Sgn64 x
  · rw [ite_eq_left s]
    have e : |val x| = -val x := abs_of_neg ((sgn_val fx h0).1 s)
    have e' : -|val x| = val x := by rw [e, neg_neg]
    refine ⟨?_, fun hw => ?_⟩
    · rw [Bool.eq_false_iff]
      intro c
      have := nan_w c
      rw [aw_neg] at this
      exact absurd (w_nan this) (by rw [h.1]; decide)
    · have l := hL hw
      have k := incP_neg l
      rw [e'] at k
      obtain ⟨a, c⟩ := h.2 (by rw [s2]; exact hw)
      rw [k]
      refine ⟨?_, fun t => close_neg (a t), by rw [← gd]; exact close_neg c⟩
      have := l.neg.congr fun ε => (cutP_neg ν m |val x| ε).symm
      rwa [e'] at this
  · rw [ite_eq_right s]
    have e : |val x| = val x := abs_of_nonneg (not_lt.1 (mt (sgn_val fx h0).2 s))
    rw [e] at h hL
    exact ⟨h.1, fun hw => ⟨hL hw, h.2 hw⟩⟩

theorem lim_of (_fk : Fin64 k) (k1 : |val k| ≤ 1) (fn : Fin64 n) (fx : Fin64 x) (h0 : val x ≠ 0) (hd : |val x| < π / 2 ∨ (|val k| < 1 ∧ val n ≠ 1))
    (hw : 1 - val n * sin (val x) ^ 2 ≠ 0) : Tendsto (cutP (val n) (val k ^ 2) |val x|) (𝓝[>] 0) (𝓝 (incP (val n) (val k ^ 2) |val x|)) := by
  have x0 := abs_pos.2 h0
  have m1 : val k ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) k1
  have fy := abs_fin fx
  have vy := val_abs fx
  have ls : sin |val x| ≠ 0 := by
    rcases lt_or_ge |val x| 1 with t | t
    · exact (sin_pos_of_pos_of_lt_pi x0 (by linarith only [t, pi_gt_three])).ne'
    · have := Mathri.Sin.d1_sin_lower (onGrid_val fy) (by rw [vy, abs_abs]; exact le_trans (by norm_num) t) (Mathri.Sin.abs_val_lt_1024 fy)
      rw [vy] at this
      exact abs_pos.1 (lt_of_lt_of_le (by positivity) this)
  have lc : cos |val x| ≠ 0 := by
    have := Mathri.Cos.d1_cos_lower (onGrid_val fy) (Mathri.Sin.abs_val_lt_1024 fy)
    rw [vy] at this
    exact abs_pos.1 (lt_of_lt_of_le (by positivity) this)
  refine (repl_ends (ν := val n) (m := val k ^ 2) (X := |val x|) ⟨sq_nonneg _, m1, x0, ls, lc, ?_, ?_, by rw [sin_abs_sq]; exact hw⟩).2.1
  · rcases le_or_gt (val n) 1 with t | t
    · exact .inl t
    · exact .inr (gt_one fn t)
  · rcases hd with h | ⟨h, h'⟩
    · exact .inl ⟨h, by have := cos_60 fy (by rw [vy]; exact x0) (by rw [vy]; exact h); rwa [vy] at this⟩
    · exact .inr ⟨by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero, h'⟩

/-! ## The program -/

theorem far_res (hQ : QFn Q) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (fn : Fin64 n) (fx : Fin64 x)
    (x0 : 0 < val x) (hd : val x < π / 2 ∨ (val k < 1 ∧ val n ≠ 1)) (hq : val x < 1 / 2 ^ 26 → 1 / 2 ^ 58 ≤ |val n| * val x ^ 2) :
    Res (val n) (val k ^ 2) (val x) (farF b W Q k n x) := by
  have ax := abs_of_pos x0
  have cn := fin_w fn
  have cx := fin_w fx
  have t := aw_lt fx (c := 0x3e50000000000000#64) (by decide) c_m26
  rw [ax] at t
  unfold farF
  rw [ite_eq_right (BitVec.lt_asymm cn), ite_eq_right (BitVec.lt_asymm cx), ite_eq_right (mt (aw_zero fx).1 x0.ne'), ite_eq_right (BitVec.ne_of_lt cx),
    ite_eq_right (BitVec.ne_of_lt cn), ite_eq_right]
  · by_cases c : aw x < 0x3e50000000000000#64
    · rw [ite_eq_left c]; exact tiny_res b hI fk fn fx k0 k1 x0 (t.1 c).le (hq (t.1 c))
    · rw [ite_eq_right c]; exact cold_ok hQ fk k0 k1 fn fx (not_lt.1 (mt t.2 c)) hd
  · rintro ⟨p, h⟩
    obtain ⟨d, d'⟩ := hd.resolve_left (not_lt.2 ((far_iff fx x0).1 p))
    rcases h with h | h
    · have := (k_one fk).1 h; rw [abs_of_nonneg k0] at this; exact d.ne this
    · exact d' ((bw_one fn).1 h)

theorem pi3F_res (hQ : QFn Q) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x)
    (hd : Dom (val k) (val n) (val x)) (h0 : val x ≠ 0) : ResS (val n) (val k ^ 2) (val x) (pi3F b W Q k n x) := by
  obtain ⟨k1, d⟩ := hd
  have fk' := abs_fin fk
  have vk' := val_abs fk
  have fx' := abs_fin fx
  have vx' := val_abs fx
  have x0 := abs_pos.2 h0
  obtain ⟨q1, q2⟩ := quick_ok fn fx
  have lim := lim_of fk k1 fn fx h0 d
  unfold pi3F
  rw [ite_eq_right (k_le fk k1)]
  by_cases c : Quick n x
  · obtain ⟨a, h⟩ := q1 c
    have q := quick_res k1 x0 a h
    rw [ite_eq_left c]
    have u := ulp_ge (incP (val n) (val k ^ 2) |val x|)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_cast] at u
    have r : CondClose (ExecFloat.Binary.abs x) (incP (val n) (val k ^ 2) |val x|) 0 0 :=
      .of_ulp fx' (by rw [zpow_zero, one_mul, vx']; exact q.trans u) le_rfl
    have := res_sgn (ν := val n) (m := val k ^ 2) fx h0 lim ⟨not_nan_of_fin fx', fun _ => ⟨fun _ => r, r.mono le_rfl (gD_nn _ _ _) le_rfl⟩⟩
    rw [← sgn_back, abs_bw] at this
    exact this
  · rw [ite_eq_right c]
    dsimp only
    rw [sgn_back]
    refine res_sgn fx h0 lim ?_
    have em : val (ExecFloat.Binary.abs k) ^ 2 = val k ^ 2 := by rw [vk', sq_abs]
    rw [← em, ← vx']
    rw [← vx'] at d x0
    rw [← vk'] at d k1
    have kn : 0 ≤ val (ExecFloat.Binary.abs k) := by rw [vk']; exact abs_nonneg _
    by_cases h : Hot k n x
    · obtain ⟨h1, h2, h3, h4, h5⟩ := id h
      rw [ite_eq_left h]
      refine hot_ok hQ fk' kn ?_ fn ((aw_lt fn (by decide) c_251).1 h4) (mt (bw_one fn).2 h5) fx' ?_ ?_
      · rw [vk']; exact (k_lt fk).1 h1
      · rw [vx']; exact not_lt.1 (mt (aw_lt fx (by decide) c_m26).2 (BitVec.not_lt.2 h2))
      · rw [vx']; exact (aw_lt fx (by decide) c_400).1 h3
    · rw [ite_eq_right h]
      refine far_res hQ hI fk' kn k1 fn fx' x0 d ?_
      rw [vx', sq_abs]; exact q2 c

end Mathri.Special.Ellint3.F64
