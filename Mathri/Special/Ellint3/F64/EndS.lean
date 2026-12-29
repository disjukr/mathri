/-
A pair with a smaller one added whose low part is not small (`endS_ok`: `S + E` with `E` from `endE`), and a pair times `1 + φ`
for a double `f` of a small `φ` (`mul1_ok`).
-/
module

public import Mathri.Special.F64.WpMore
import Mathri.F64.Exact
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {k l : ℝ} {n : ℕ} {A X E eE sh φ δ : ℝ}

theorem endS_ok {S e : Pair} (h : Wp k l n S A) (A0 : 0 ≤ A) (hk : k ≤ 2 ^ 46) (hl : l ≤ 2 ^ 8) (hn : 36 ≤ n) (hn' : n ≤ 400)
    (E0 : 1 / 2 ^ 36 ≤ E) (E1 : E ≤ 2 ^ 13) (f1 : Fin64 e.1) (f2 : Fin64 e.2) (hlo : |val e.2| ≤ 1 / 2 ^ 10 * E)
    (he : |val e.1 + val e.2 - E| ≤ eE / 2 ^ 100 * E) (h0 : 0 ≤ eE) (h1 : eE ≤ 2 ^ 50) (hs : E ≤ sh * (A + E)) (sh1 : sh ≤ 1 / 16) (k0 : 0 ≤ k) :
    Wp (k + sh * eE + 2 ^ 36) (9 / 8) (n + 1) (pNrm (rAdd S e)) (A + E) := by
  have E0' : 0 < E := lt_of_lt_of_le (by positivity) E0
  have T0 : 0 < A + E := by linarith only [A0, E0']
  have aT := abs_of_pos T0
  set T := A + E with hT
  have hA := h.hi
  have hA1 := h.ln
  have hA2 := h.err
  rw [abs_of_nonneg A0] at hA hA1 hA2
  have p2 : (2 : ℝ) ^ n ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) hn'
  have B : (2 : ℝ) ^ 400 * 1024 ≤ 2 ^ 900 := by norm_num
  have P : (2 : ℝ) ^ 30 ≤ 2 ^ 400 := by norm_num
  have l' : l / 2 ^ 53 * A ≤ 1 / 2 ^ 45 * A := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num)) A0
  have k' : k / 2 ^ 100 * A ≤ 1 / 2 ^ 54 * A := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hk (by positivity)).trans (by norm_num)) A0
  have e' : eE / 2 ^ 100 * E ≤ 1 / 2 ^ 50 * E := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right h1 (by positivity)).trans (by norm_num)) E0'.le
  have AT : A ≤ T := by linarith only [hT, E0']
  have ET : E ≤ 1 / 16 * T := hs.trans (mul_le_mul_of_nonneg_right sh1 T0.le)
  have a1 := abs_le.1 (hA1.trans l')
  have a2 := abs_le.1 (hA2.trans k')
  have a3 := abs_le.1 hlo
  have a4 := abs_le.1 (he.trans e')
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * T := by
    linarith only [E0, hT, A0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * (1 / 2 ^ 36))]
  obtain ⟨g1, g2, v1, w1⟩ := t2s_spec h.fh f1 (by rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hA, A0, p2, B, P])
    (by rw [abs_le]; constructor <;> linarith only [a3.1, a3.2, a4.1, a4.2, E1, E0', P, B, (by norm_num : (2 : ℝ) ^ 13 * 4 ≤ 2 ^ 30)])
  have r := rerr (val S.1 + val e.1)
  rw [← v1] at r
  have b1 : |val S.1 + val e.1| ≤ 9 / 8 * T := by rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, A0, E0', AT, ET, hT]
  have b2 : |val (t2s S.1 e.1).2| ≤ 5 / 4 / 2 ^ 53 * T := by
    rw [show val (t2s S.1 e.1).2 = -(val (t2s S.1 e.1).1 - (val S.1 + val e.1)) by linarith only [w1], abs_neg]
    linarith only [r, b1, t0, T0]
  have b2' := abs_le.1 b2
  have b3 : |val S.2 + val e.2| ≤ 1 / 2 ^ 13 * T := by rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a3.1, a3.2, AT, ET, T0]
  have T1 : T ≤ 2 ^ 401 := by rw [hT]; linarith only [hA, p2, E1, P, (by norm_num : (2 : ℝ) ^ 401 = 2 * 2 ^ 400)]
  have big : ∀ {x : ℝ}, |x| ≤ T → |x| ≤ 2 ^ 1000 := fun h => h.trans (T1.trans (by norm_num))
  obtain ⟨g3, -, e3⟩ := op_add h.fl f2 (big (b3.trans (by linarith only [T0])))
  have b3' := abs_le.1 b3
  have e3' := abs_le.1 (e3.trans (by linarith only [b3, t0] : _ ≤ (1 / 2 ^ 53 * (1 / 2 ^ 13) + 1 / 2 ^ 90) * T))
  have b4 : |val (t2s S.1 e.1).2 + val (S.2 + e.2)| ≤ 1 / 2 ^ 12 * T := by
    rw [abs_le]; constructor <;> linarith only [b2'.1, b2'.2, b3'.1, b3'.2, e3'.1, e3'.2, T0]
  obtain ⟨g4, -, e4⟩ := op_add g2 g3 (big (b4.trans (by linarith only [T0])))
  have b4' := abs_le.1 b4
  have e4' := abs_le.1 (e4.trans (by linarith only [b4, t0] : _ ≤ (1 / 2 ^ 53 * (1 / 2 ^ 12) + 1 / 2 ^ 90) * T))
  set lo := (t2s S.1 e.1).2 + (S.2 + e.2)
  set H := (t2s S.1 e.1).1
  have eA : k / 2 ^ 100 * A ≤ k / 2 ^ 100 * T := mul_le_mul_of_nonneg_left AT (by positivity)
  have eE' : eE / 2 ^ 100 * E ≤ eE / 2 ^ 100 * (sh * T) := mul_le_mul_of_nonneg_left hs (by positivity)
  have a5 := abs_le.1 hA2
  have a6 := abs_le.1 he
  have er : |val H + val lo - T| ≤ (k + sh * eE + 2 ^ 36) / 2 ^ 100 * T := by
    have q : (k + sh * eE + 2 ^ 36) / 2 ^ 100 * T = k / 2 ^ 100 * T + eE / 2 ^ 100 * (sh * T) + 2 ^ 36 / 2 ^ 100 * T := by ring
    rw [q, abs_le]
    constructor <;> linarith only [e4'.1, e4'.2, e3'.1, e3'.2, a5.1, a5.2, a6.1, a6.2, eA, eE', w1, hT, T0]
  have er2 : (k + sh * eE + 2 ^ 36) / 2 ^ 100 * T ≤ 1 / 2 ^ 49 * T := by
    refine mul_le_mul_of_nonneg_right ?_ T0.le
    have := mul_le_mul_of_nonneg_right sh1 h0
    rw [div_le_iff₀ (by positivity)]
    norm_num at h1 hk ⊢
    linarith only [this, h1, hk]
  have er' := abs_le.1 (er.trans er2)
  have lo1 : |val lo| ≤ 1 / 2 ^ 11 * T := by rw [abs_le]; constructor <;> linarith only [b4'.1, b4'.2, e4'.1, e4'.2, T0]
  have lo1' := abs_le.1 lo1
  have H0 : 9 / 10 * T ≤ val H := by linarith only [er'.1, lo1'.2, T0]
  have aH : |val H| = val H := abs_of_pos (by linarith only [H0, T0])
  obtain ⟨c1, c2, c3, c4⟩ := wp_f2s g1 g4 (by rw [aH]; linarith only [er'.2, lo1'.1, T1, T0, (by norm_num : (2 : ℝ) * 2 ^ 401 ≤ 2 ^ 900)]) (by rw [aH]; linarith only [lo1, H0, T0])
  refine ⟨c1, c2, .inr ?_, ?_, ?_, ?_⟩
  · rw [aT]; exact (wp_two (by omega : 36 ≤ n + 1)).1.trans (E0.trans (by linarith only [hT, A0]))
  · rw [aT, pow_succ]
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    linarith only [hA, hT, E1, this, (by norm_num : (2 : ℝ) ^ 13 ≤ 2 ^ 36)]
  · rw [aT]
    refine c4.trans ?_
    have : |val H + val lo| ≤ 17 / 16 * T := by rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, T0]
    linarith only [this, t0, T0]
  · rw [show pNrm (rAdd S e) = pF2 H lo from rfl, aT, c3]; exact er

/-- **A pair times `1 + φ`.** -/
theorem mul1_ok (b : Bool) {p : Pair} {f : Binary64} (h : Wp k l n p X) (hk : k ≤ 2 ^ 46) (hl : l ≤ 2 ^ 4) (hn : n ≤ 90) (X0 : 0 < X) (ff : Fin64 f)
    (hf : |val f - φ| ≤ δ) (hδ : δ ≤ 1 / 2 ^ 54) (hφ : |φ| ≤ 3 / 2 ^ 18) (k0 : 0 ≤ k) :
    Wp (k + δ * 2 ^ 100 + 2 ^ 38) (9 / 8) (n + 1) (pF2 p.1 (pFm b p.1 f p.2)) (X * (1 + φ)) := by
  obtain ⟨x, x2, h2, h1, e1, e2⟩ := h.parts X0.ne'
  have h2' : |x2| ≤ 1 / 2 ^ 49 := h2.trans ((div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num))
  have κ1 : k / 2 ^ 100 ≤ 1 / 2 ^ 54 := (div_le_div_of_nonneg_right hk (by positivity)).trans (by norm_num)
  have x1 : |x| ≤ 1 / 2 ^ 48 := by
    have := abs_sub (x + x2) x2
    rw [add_sub_cancel_right] at this
    linarith only [this, h1, h2', κ1]
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hf
  have f1 : |val f| ≤ 1 / 2 ^ 16 := by
    have a := abs_le.1 hf; have c := abs_le.1 hφ
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, hδ]
  obtain ⟨-, n1, n2⟩ := h.nz X0.ne'
  rw [abs_of_pos X0] at n1 n2
  have n1' := (wp_two hn).1.trans n1
  have n2' := n2.trans (wp_two hn).2
  have aX := abs_of_pos X0
  have x1' := abs_le.1 x1
  have f1' := abs_le.1 f1
  have x2' := abs_le.1 h2'
  have a1 : |(1 + x) * val f| ≤ 1 / 2 ^ 15 := (wp_bmul (by rw [abs_le]; constructor <;> linarith only [x1'.1, x1'.2] : |1 + x| ≤ 2) f1).trans (by norm_num)
  obtain ⟨g1, d, hd, e⟩ := wp_pFm b h.fh ff h.fl (Z := X * (1 / 2 ^ 10)) (a := (1 + x) * val f * 2 ^ 10) (c := x2 * 2 ^ 10)
    (by rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right n1' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 10)))
    (by rw [abs_of_pos (by positivity)]; exact (mul_le_mul_of_nonneg_right n2' (by positivity)).trans (by norm_num))
    (by rw [e1]; ring) (by rw [e2]; ring)
    (by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10)]; linarith only [a1])
    (by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10)]; linarith only [h2'])
  rw [abs_mul ((1 + x) * val f), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10), abs_mul x2, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 10)] at hd
  have hd' := abs_le.1 (hd.trans (by linarith only [a1, h2'] : _ ≤ (1 : ℝ) / 2 ^ 55))
  set G := pFm b p.1 f p.2
  have a1' := abs_le.1 a1
  obtain ⟨g, hg⟩ : ∃ g, g = (1 + x) * val f + x2 + d / 2 ^ 10 := ⟨_, rfl⟩
  have e' : val G = X * g := by rw [e, hg]; ring
  have g2 : |g| ≤ 1 / 2 ^ 9 := by rw [hg, abs_le]; constructor <;> linarith only [a1'.1, a1'.2, x2'.1, x2'.2, hd'.1, hd'.2]
  have g2' := abs_le.1 g2
  have hp : |val p.1| = X * (1 + x) := by rw [e1, abs_of_pos (mul_pos X0 (by linarith only [x1'.1]))]
  have q1 := mul_le_mul_of_nonneg_left (by linarith only [x1'.2] : 1 + x ≤ 2) X0.le
  have q2 := mul_le_mul_of_nonneg_left (g2.trans (by linarith only [x1'.1] : _ ≤ 1 + x)) X0.le
  obtain ⟨c1, c2, c3, c4⟩ := wp_f2s h.fh g1 (by rw [hp]; exact q1.trans ((mul_le_mul_of_nonneg_right n2' (by norm_num)).trans (by norm_num)))
    (by rw [hp, e', abs_mul, aX]; exact q2)
  have φ' := abs_le.1 hφ
  have φ0 : 0 < 1 + φ := by linarith only [φ'.1]
  have aT : |X * (1 + φ)| = X * (1 + φ) := abs_of_pos (mul_pos X0 φ0)
  have T2 : 1 / 2 * X ≤ X * (1 + φ) := by have := mul_le_mul_of_nonneg_left (by linarith only [φ'.1] : 1 / 2 ≤ 1 + φ) X0.le; linarith only [this]
  have T3 : X * (1 + φ) ≤ 2 * X := by have := mul_le_mul_of_nonneg_left (by linarith only [φ'.2] : 1 + φ ≤ 2) X0.le; linarith only [this]
  refine ⟨c1, c2, .inr ?_, ?_, ?_, ?_⟩
  · rw [aT, pow_succ]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left n1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans T2)
    field_simp
  · rw [aT, pow_succ]; linarith only [T3, n2]
  · rw [aT]
    refine c4.trans ?_
    rw [e1, e', show X * (1 + x) + X * g = X * (1 + φ) * 1 + X * (x + g - φ) by ring]
    have q3 : |x + g - φ| ≤ 1 / 2 ^ 8 := by rw [abs_le]; constructor <;> linarith only [x1'.1, x1'.2, g2'.1, g2'.2, φ'.1, φ'.2]
    have q4 := mul_le_mul_of_nonneg_left q3 X0.le
    have q5 := abs_add_le (X * (1 + φ) * 1) (X * (x + g - φ))
    rw [mul_one, aT, abs_mul X (x + g - φ), aX] at q5
    rw [mul_one]
    linarith only [q4, q5, T2, n1', (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * (1 / 2 ^ 90))]
  · rw [aT, c3, e1, e', show X * (1 + x) + X * g - X * (1 + φ) = X * (x + g - φ) by ring, abs_mul, aX]
    have xf := abs_le.1 (wp_bmul x1 f1)
    have h1' := abs_le.1 h1
    have hf' := abs_le.1 hf
    have q3 : |x + g - φ| ≤ k / 2 ^ 100 + δ + 2 ^ 38 / 2 ^ 100 / 2 := by
      rw [hg, abs_le]; constructor <;> linarith only [xf.1, xf.2, h1'.1, h1'.2, hf'.1, hf'.2, hd'.1, hd'.2]
    have q4 : k / 2 ^ 100 + δ + 2 ^ 38 / 2 ^ 100 / 2 ≤ (k + δ * 2 ^ 100 + 2 ^ 38) / 2 ^ 100 * (1 + φ) := by
      have e : (k + δ * 2 ^ 100 + 2 ^ 38) / 2 ^ 100 = k / 2 ^ 100 + δ + 2 ^ 38 / 2 ^ 100 := by rw [add_div, add_div, mul_div_cancel_right₀ _ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by linarith only [φ'.1] : 1 - 3 / 2 ^ 18 ≤ 1 + φ) (by positivity : 0 ≤ (k + δ * 2 ^ 100 + 2 ^ 38) / 2 ^ 100)
      rw [e] at this ⊢
      linarith only [this, κ1, hδ]
    have := mul_le_mul_of_nonneg_left (q3.trans q4) X0.le
    linarith only [this]

end Mathri.Special.Ellint3.F64
