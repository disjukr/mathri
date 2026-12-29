/-
`E = aφ(λ) = x - a - a·log(x/a)` around `x = a` (`e_near`): with `w = (x-a)/(x+a)` and `log((1+w)/(1-w)) = 2w + 2w³·A(w²)` it is
`w·(d - 2a·w²·A(w²))`, `d = x - a`, where nothing cancels: `E ≥ 0.8·|w·d|`.
-/
module

public import Mathri.Special.GammaInc.F32.Fn
public import Mathri.Special.GammaInc.LoopsErr
public import Mathri.Special.GammaInc.Words
public import Mathri.Special.GammaInc.Centre
import Mathri.F64.Sqrt

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A square root, relatively. -/
theorem Nr.sqrt {n : ℕ} {X : Binary64} {x : ℝ} (h : Nr n X x) (hx : x = 0 ∨ Mid x) (hn : n ≤ 2 ^ 20) :
    Nr (n + 1) (ExecFloat.Binary.sqrt X) √x := by
  obtain ⟨f, h1, h2⟩ := h
  have hn' : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hx with rfl | hx
  · have v0 : val X = 0 := by simpa using h2
    refine ⟨sqrt_fin f v0.ge, by simp, ?_⟩
    have := sqrt_val f v0.ge
    rw [v0, Real.sqrt_zero, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))] at this
    rw [this]; simp
  · have x0 := hx.pos
    have s0 := Real.sqrt_pos.2 x0
    have ss := Real.mul_self_sqrt x0.le
    have d0 : (n : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 32 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [hn']
    have d1 : 0 ≤ (n : ℝ) / 2 ^ 52 := by positivity
    obtain ⟨a1, a2⟩ := abs_le.1 h2
    have m1 := mul_le_mul_of_nonneg_right d0 x0.le
    have v0 : 0 < val X := by norm_num at m1; linarith only [a1, m1, x0]
    have t0 := Real.sqrt_nonneg (val X)
    have tt := Real.mul_self_sqrt v0.le
    have k : |√(val X) - √x| ≤ n / 2 ^ 52 * √x := by
      have e : |√(val X) - √x| * (√(val X) + √x) = |val X - x| := by
        rw [← abs_of_pos (by linarith only [s0, t0] : 0 < √(val X) + √x), ← abs_mul]; congr 1; linear_combination tt - ss
      have : |√(val X) - √x| * √x ≤ n / 2 ^ 52 * √x * √x := by
        have := mul_nonneg (abs_nonneg (√(val X) - √x)) t0
        rw [mul_assoc, ss]; linarith only [e, this, h2]
      exact le_of_mul_le_mul_right this s0
    have g := sqrt_err f v0.le
    refine ⟨sqrt_fin f v0.le, by rw [abs_of_pos s0], ?_⟩
    have se : 1 / 2 ^ 450 ≤ √x := by
      rw [show (1 : ℝ) / 2 ^ 450 = √((1 / 2 ^ 450) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (le_trans (by rw [div_pow, one_pow, ← pow_mul]) hx.1)
    have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have he : η ≤ 1 / 2 ^ 60 * √x := by
      unfold η
      rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left se (by positivity))
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by unfold u; exact h53
    rw [hu] at g
    have s := abs_sub_le (val (ExecFloat.Binary.sqrt X)) √(val X) √x
    have r := (abs_le.1 k).2
    have q := mul_le_mul_of_nonneg_right d0 s0.le
    push_cast
    norm_num at g s he q ⊢
    linarith only [g, s, he, q, r, k, s0]

namespace F32

open Mathri.Real FloatLib.Numerics Data
open Mathri.Erf (dq)

theorem wA_ok : wsOK 1 wA = true ∧ pabs (wA.map dq) (1 / 9) ≤ 2 / 5 ∧
    pabs (padd (wA.map dq) (psmul (-1) (atT 12))) (1 / 9) ≤ 1 / 2 ^ 50 := by decide +kernel

/-- `w`, from a difference that is 0 or not tiny. -/
theorem w_near {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) (h1 : val A / 2 ≤ val X)
    (h2 : val X ≤ 2 * val A) (hd : val X = val A ∨ 1 / 2 ^ 200 ≤ |val X - val A|) :
    Ab 1 (X - A) (val X - val A) |val X - val A| ∧
      Ab 3 ((X - A) / (X + A)) (cw (val X / val A)) |cw (val X / val A)| ∧
      Nr 1 (X + A) (val X + val A) ∧ |cw (val X / val A)| ≤ 1 / 3 ∧ cw (val X / val A) = (val X - val A) / (val X + val A) := by
  have a0 : 0 < val A := by linarith only [a8]
  have x0 : 0 < val X := by linarith only [a0, h1]
  have ew : cw (val X / val A) = (val X - val A) / (val X + val A) := by unfold cw; field_simp
  have p : 0 < val X + val A := by linarith only [a0, x0]
  have hw : |cw (val X / val A)| ≤ 1 / 3 := by
    rw [ew, abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]; constructor <;> linarith only [h1, h2]
  have hP : Nr 1 (X + A) (val X + val A) :=
    (Nr.exact fX x0.le 0).add (Nr.exact fA a0.le 0) (mid_ge (by linarith only [a8, x0])
      (le_trans (by linarith only [aM, h2] : val X + val A ≤ 3 * 2 ^ 128) (by norm_num))) (by norm_num)
  have hD : Ab 1 (X - A) (val X - val A) |val X - val A| := by
    rcases hd with hd | hd
    · have f := sub_fin fX fA (by rw [hd, sub_self, abs_zero]; positivity)
      refine ⟨f, le_rfl, ?_⟩
      rw [sub_val f, hd, sub_self, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]; simp
    · have b : |val X - val A| ≤ 2 ^ 129 := by
        rw [abs_le]; constructor <;> linarith only [h1, h2, aM, a0, x0]
      have f := sub_fin fX fA (b.trans (by norm_num))
      refine ⟨f, le_rfl, ?_⟩
      rw [sub_val f]
      refine (rn64 _).trans ?_
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 200) := by
        rw [div_mul_div_comm, one_mul, ← pow_add]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have k := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      push_cast
      generalize (1 : ℝ) / 2 ^ 1000 = z at *
      norm_num at this k ⊢; linarith only [this, k]
  refine ⟨hD, ?_, hP, hw, ew⟩
  rcases hd with hd | hd
  · have v0 : val (X - A) = 0 := by have := hD.2.2; rw [hd, sub_self, abs_zero, mul_zero, sub_zero] at this; exact abs_nonpos_iff.1 this
    have Y0 : 0 < val (X + A) := by
      have := (abs_le.1 hP.2.2).1; norm_num at this; linarith only [this, p]
    have f := div_fin hD.1 hP.1 Y0.ne' (by rw [v0, zero_div, abs_zero]; positivity)
    rw [ew, hd, sub_self, zero_div, abs_zero]
    refine ⟨f, by simp, ?_⟩
    rw [div_val hP.1 f, v0, zero_div, roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))]; simp
  · have := hD.div hP p (mid_of (n := 450) (by norm_num) (by
      rw [le_div_iff₀ p]
      have : val X + val A ≤ 2 ^ 130 := by linarith only [h2, aM]
      refine le_trans ?_ hd
      refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)) (by
      have := abs_div (val X - val A) (val X + val A)
      rw [abs_of_pos p] at this
      rw [← this, ← ew]
      exact hw.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))) (by norm_num)
    rw [ew, abs_div, abs_of_pos p]
    exact this

/-- `E`. -/
theorem e_near {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (a8 : 8 ≤ val A) (aM : val A ≤ 2 ^ 128) (h1 : val A / 2 ≤ val X)
    (h2 : val X ≤ 2 * val A) (hd : val X = val A ∨ 1 / 2 ^ 200 ≤ |val X - val A|) :
    Nr 16384 (eF A (X - A) ((X - A) / (X + A))) (val A * phi (val X / val A)) ∧
      (val A * phi (val X / val A) = 0 ∨ Mid (val A * phi (val X / val A))) := by
  obtain ⟨hD, hW, hP, w3, ew⟩ := w_near fA fX a8 aM h1 h2 hd
  have a0 : 0 < val A := by linarith only [a8]
  have x0 : 0 < val X := by linarith only [a0, h1]
  have p : 0 < val X + val A := by linarith only [a0, x0]
  rcases hd with hd | hd
  · have ph : phi (val X / val A) = 0 := by rw [hd, div_self a0.ne']; unfold phi; rw [Real.log_one]; ring
    rw [ph, mul_zero]
    have hW0 : Ab 3 ((X - A) / (X + A)) 0 0 := by
      have e0 : cw (val X / val A) = 0 := by rw [ew, hd, sub_self, zero_div]
      rw [e0, abs_zero] at hW; exact hW
    have vD : val (X - A) = 0 := by have := hD.2.2; rw [hd, sub_self, abs_zero, mul_zero, sub_zero] at this; exact abs_nonpos_iff.1 this
    have vW : val ((X - A) / (X + A)) = 0 := by have := hW0.2.2; rw [mul_zero, sub_zero] at this; exact abs_nonpos_iff.1 this
    have R0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid (by simpa using onGrid_int 0 (by norm_num))
    have m0 : ∀ {U V : Binary64}, Fin64 U → Fin64 V → val U * val V = 0 → Fin64 (U * V) ∧ val (U * V) = 0 := fun fU fV h => by
      have f := mul_fin fU fV (by rw [h, abs_zero]; positivity)
      exact ⟨f, by rw [mul_val f, h, R0]⟩
    obtain ⟨f2, v2⟩ := m0 hW0.1 hW0.1 (by rw [vW, zero_mul])
    have P := est_words (l := 4) (W := 1 / 9) (k := 0) (w := 0) wA_ok.1 (by decide) (by decide) ⟨f2, by rw [abs_zero]; norm_num, by
      rw [v2, sub_zero, abs_zero]; norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    have fA2 := add_fin fA fA (by
      rw [abs_of_pos (by linarith only [a0])]; exact le_trans (by linarith only [aM] : val A + val A ≤ 2 * 2 ^ 128) (by norm_num))
    obtain ⟨f3, v3⟩ := m0 fA2 f2 (by rw [v2, mul_zero])
    obtain ⟨f4, v4⟩ := m0 f3 P.1 (by rw [v3, zero_mul])
    have f5 := sub_fin hD.1 f4 (by rw [vD, v4, sub_self, abs_zero]; positivity)
    obtain ⟨f6, v6⟩ := m0 hW0.1 f5 (by rw [vW, zero_mul])
    exact ⟨⟨f6, by rw [abs_zero], by
      change |val ((X - A) / (X + A) * _) - 0| ≤ _
      rw [v6, sub_zero, abs_zero, mul_zero]⟩, Or.inl rfl⟩
  set a := val A
  set x := val X
  set l := x / a with hl
  set w := cw l
  set d := x - a with hdd
  have d0 : 0 < |d| := lt_of_lt_of_le (by positivity) hd
  have dw : d = w * (x + a) := by rw [ew]; field_simp
  have wne : w ≠ 0 := by intro h; rw [h, zero_mul] at dw; rw [dw, abs_zero] at d0; exact lt_irrefl _ d0
  have w0 : 0 < |w| := abs_pos.2 wne
  have dle : |d| ≤ 2 ^ 129 := by rw [abs_le]; constructor <;> linarith only [h1, h2, aM, a0, x0]
  have dw' : |d| = |w| * (x + a) := by rw [dw, abs_mul, abs_of_pos p]
  have wl : 1 / 2 ^ 330 ≤ |w| := by
    have : |d| ≤ |w| * 2 ^ 130 := by rw [dw']; exact mul_le_mul_of_nonneg_left (by linarith only [h2, aM]) w0.le
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 130)
    exact le_trans (by norm_num) (hd.trans this)
  have ws : w ^ 2 = |w| * |w| := by rw [← sq_abs, pow_two]
  -- the parts
  obtain ⟨o1, o2, o3⟩ := wA_ok
  have W2 := hW.mul hW ⟨by
      refine le_trans ?_ (mul_le_mul wl wl (by positivity) w0.le)
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)),
    (mul_le_mul w3 w3 w0.le (by norm_num)).trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))⟩ (by norm_num)
  rw [← pow_two w, ← ws] at W2
  have w9 : w ^ 2 ≤ 1 / 9 := by rw [ws]; exact (mul_le_mul w3 w3 w0.le (by norm_num)).trans (by norm_num)
  have P := est_words (l := 4) (W := 1 / 9) o1 (by decide) (by decide) (W2.mono (m := 7) le_rfl (by push_cast; exact w9)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [show estC 4 0 7 = 124 by decide] at P
  have o2' : ((pabs (wA.map dq) (1 / 9) : ℚ) : ℝ) ≤ 2 / 5 := by have := (Rat.cast_le (K := ℝ)).2 o2; push_cast at this ⊢; exact this
  have P' := P.mono (m := 124) le_rfl o2'
  have w2p : 1 / 2 ^ 660 ≤ w ^ 2 := by
    rw [ws]; refine le_trans (le_of_eq ?_) (mul_le_mul wl wl (by positivity) w0.le)
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have A2 : Nr 1 (A + A) (a + a) := (Nr.exact fA a0.le 0).add (Nr.exact fA a0.le 0) (mid_ge (by linarith only [a8])
    (le_trans (by linarith only [aM] : a + a ≤ 2 * 2 ^ 128) (by norm_num))) (by norm_num)
  have sz : ∀ {z : ℝ}, 1 / 2 ^ 700 ≤ z → z ≤ 2 ^ 400 → Mid z := fun h h' =>
    ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h,
      h'.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have hsmall : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 * (1 / 2 ^ 660) := by norm_num
  have Z1 := A2.mul W2 (sz (by
      have := mul_le_mul (by linarith only [a8] : 1 ≤ a + a) w2p (by positivity) (by linarith only [a0])
      linarith only [this, hsmall, w2p]) (by
      refine (mul_le_mul (by linarith only [aM] : a + a ≤ 2 * 2 ^ 128) w9 (by positivity) (by positivity)).trans (by norm_num))) (by norm_num)
  have Z2 := Z1.mul P' (sz (by
      have := mul_le_mul (by linarith only [a8] : 5 ≤ a + a) w2p (by positivity) (by linarith only [a0])
      linarith only [this, hsmall, w2p]) (by
      refine (mul_le_mul (mul_le_mul (by linarith only [aM] : a + a ≤ 2 * 2 ^ 128) w9 (by positivity) (by positivity)) le_rfl
        (by norm_num) (by positivity)).trans (by norm_num))) (by norm_num)
  -- `2a·w² ≤ 0.45·|d|`
  have aw : (a + a) * w ^ 2 ≤ 9 / 20 * |d| := by
    have q := mul_le_mul_of_nonneg_left w3 (by positivity : 0 ≤ (a + a) * |w|)
    have q2 := mul_le_mul_of_nonneg_right (by linarith only [h1] : a ≤ 2 / 3 * (x + a)) w0.le
    rw [ws, dw']; linarith only [q, q2, w0, a0, mul_pos w0 p]
  have Z3 := (hD.mono (m := 134) (by norm_num) le_rfl).subK (K := 1) (e := 6 / 5 * |d|) (Z2.mono (m := 134) (by norm_num) le_rfl) (sz (by
      have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith only [this, hd, d0]) (by
      have : (6 / 5 * 2 ^ 129 : ℝ) ≤ 2 ^ 400 := by norm_num
      linarith only [this, dle])) ((abs_sub _ _).trans (by
      have := Z2.2.1; linarith only [this, aw, d0])) (by push_cast; linarith only [aw, d0]) (by norm_num)
  have wd0 : 0 < |w| * |d| := by positivity
  have wd1 : 1 / 2 ^ 530 ≤ |w| * |d| := by
    refine le_trans (le_of_eq ?_) (mul_le_mul wl hd (by positivity) w0.le)
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have Z4 := hW.mul Z3 (sz (by
      have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 530 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith only [this, wd1, wd0]) (by
      refine (mul_le_mul w3 (mul_le_mul_of_nonneg_left dle (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num))) (by norm_num)
  -- the exact value
  have l0 : 0 < l := by positivity
  have l1 : l ≠ 1 := by intro h; rw [hl, div_eq_one_iff_eq a0.ne'] at h; rw [hdd, h, sub_self, abs_zero] at d0; exact lt_irrefl _ d0
  have ex : a * phi l = w * (d - (a + a) * w ^ 2 * atA w) := by
    have e1 : 1 - w = 2 * a / (x + a) := by rw [ew]; field_simp; ring
    have e2 : 1 + w = 2 * x / (x + a) := by rw [ew]; field_simp; ring
    have e4 : Real.log l = 2 * w + 2 * w ^ 3 * atA w := by
      rw [← log_atA wne, e1, e2, ← Real.log_div (by positivity) (by positivity)]
      congr 1; rw [hl]; field_simp
    have e5 : a * (l - 1) - 2 * a * w = w * d := by
      have : a * l = x := by rw [hl]; field_simp
      rw [mul_sub, this, mul_one]
      linear_combination dw - (1 + w) * hdd
    unfold phi
    rw [e4]; linear_combination e5
  have near := atA_near 12 wne w3 (by norm_num)
  have o3' := abs_pv_le (s := w ^ 2) (r := 1 / 9) (by rw [abs_of_nonneg (sq_nonneg w)]; push_cast; exact w9)
    (padd (wA.map dq) (psmul (-1) (atT 12)))
  rw [pv_padd, pv_psmul] at o3'
  have o3'' : ((pabs (padd (wA.map dq) (psmul (-1) (atT 12))) (1 / 9) : ℚ) : ℝ) ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 o3; push_cast at this ⊢; exact this
  have nP : |atA w - pv (wA.map dq) (w ^ 2)| ≤ 9 / 2 ^ 41 := by
    have s1 := abs_sub_le (atA w) (pv (atT 12) (w ^ 2)) (pv (wA.map dq) (w ^ 2))
    rw [abs_sub_comm (pv (atT 12) (w ^ 2))] at s1
    push_cast at o3'
    rw [show pv (wA.map dq) (w ^ 2) + -1 * pv (atT 12) (w ^ 2) = pv (wA.map dq) (w ^ 2) - pv (atT 12) (w ^ 2) by ring] at o3'
    norm_num at near o3'' ⊢; linarith only [s1, near, o3', o3'']
  have P2 := P'.2.1
  have wdq : w * d = |w| * |d| := by rw [dw, abs_mul, abs_of_pos p, ← mul_assoc, ← mul_assoc, ← pow_two, ws]
  have Aq : 0 ≤ (a + a) * w ^ 2 := by positivity
  have k1 : |w * ((a + a) * w ^ 2 * (atA w - pv (wA.map dq) (w ^ 2)))| ≤ |w| * (9 / 20 * |d| * (9 / 2 ^ 41)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg Aq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul aw nP (abs_nonneg _) (by positivity)) w0.le
  have k2 : |w * ((a + a) * w ^ 2 * pv (wA.map dq) (w ^ 2))| ≤ |w| * (9 / 20 * |d| * (2 / 5)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg Aq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul aw P2 (abs_nonneg _) (by positivity)) w0.le
  have ex2 : a * phi l = |w| * |d| - w * ((a + a) * w ^ 2 * pv (wA.map dq) (w ^ 2)) - w * ((a + a) * w ^ 2 * (atA w - pv (wA.map dq) (w ^ 2))) := by
    rw [ex, ← wdq]; ring
  have low : 4 / 5 * (|w| * |d|) ≤ a * phi l := by
    rw [ex2]
    have t1 := (abs_le.1 k1).2
    have t2 := (abs_le.1 k2).2
    norm_num at t1; linarith only [t1, t2, wd0]
  have up : a * phi l ≤ 2 * (|w| * |d|) := by
    rw [ex2]
    have t1 := (abs_le.1 k1).1
    have t2 := (abs_le.1 k2).1
    norm_num at t1; linarith only [t1, t2, wd0]
  have ep : 0 < a * phi l := by linarith only [low, wd0]
  refine ⟨⟨Z4.1, by rw [abs_of_pos ep], ?_⟩, Or.inr (sz ?_ ?_)⟩
  · have z := Z4.2.2
    have s1 := abs_sub_le (val ((X - A) / (X + A) * ((X - A) - (A + A) * ((X - A) / (X + A) * ((X - A) / (X + A))) *
      estF (sqs ((X - A) / (X + A) * ((X - A) / (X + A))) 4) (List.map (fun w => ExecFloat.Binary.ofNatBits w) wA))))
      (w * (d - (a + a) * w ^ 2 * pv (wA.map dq) (w ^ 2))) (a * phi l)
    have e : w * (d - (a + a) * w ^ 2 * pv (wA.map dq) (w ^ 2)) - a * phi l = w * ((a + a) * w ^ 2 * (atA w - pv (wA.map dq) (w ^ 2))) := by
      rw [ex]; ring
    rw [e] at s1
    refine s1.trans ((add_le_add z k1).trans ?_)
    push_cast
    norm_num; linarith only [low, wd0]
  · have : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 * (1 / 2 ^ 530) := by norm_num
    linarith only [this, low, wd1, wd0]
  · have := mul_le_mul w3 dle d0.le (by norm_num)
    refine up.trans ((mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))

end F32

end Mathri.Special.GammaInc
