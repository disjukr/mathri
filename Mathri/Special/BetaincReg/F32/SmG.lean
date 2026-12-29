/-
The sum `g = a·Σ_{k=1}^{25} c_k·x^k/(a+k)` of `Mathri.Special.BetaincReg.Small` in binary64, as one quotient (`gsF_near`): from the last term
on, `N/D` becomes `((k-b)·x/k)·(1/(a+k) + N/D)`.
-/
module

public import Mathri.Special.BetaincReg.F32.Loop
public import Mathri.Special.BetaincReg.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset
open Mathri.Special.GammaInc

def gsG (A B X : Binary64) : ℕ → Binary64 → Binary64 → Binary64
  | 0, N, D => N / D
  | k + 1, N, D => gsG A B X k ((cN (k + 1) - B) * X * (D + N * (A + cN (k + 1)))) (D * (cN (k + 1) * (A + cN (k + 1))))

def gsF (A B X : Binary64) : Binary64 := A * gsG A B X 25 (cN 0) (cN 1)

/-- `Π_{j ≤ k} w_j/j` and `Σ_{i=1}^k (Π_{j ≤ i} w_j/j)/(a+i)`. -/
noncomputable def cw' (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => cw' w k * (w (k + 1) / (k + 1 : ℕ))
noncomputable def sw (w : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sw w a k + cw' w (k + 1) / (a + (k + 1 : ℕ))

private theorem step {a n d : ℝ} (w : ℕ → ℝ) (ha : 0 < a) (hd : 0 < d) (k : ℕ) :
    sw w a k + cw' w k * (w (k + 1) * (d + n * (a + (k + 1 : ℕ))) / (d * ((k + 1 : ℕ) * (a + (k + 1 : ℕ))))) =
      sw w a (k + 1) + cw' w (k + 1) * (n / d) := by
  have k0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have s0 : 0 < a + (k + 1 : ℕ) := by linarith only [ha, k0]
  rw [sw, cw']
  field_simp
  ring

private theorem p10 {j l : ℕ} (h : j ≤ l) : (2 : ℝ) ^ (10 * j) ≤ 2 ^ (10 * l) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The loop, `w_k` the factors and `m_k` bounds of them. -/
private theorem gsG_near {A B X : Binary64} {a : ℝ} (hA : Nr 0 A a) (a0 : 0 < a) (a1 : a ≤ 1) {w m : ℕ → ℝ}
    (hw : ∀ k, 1 ≤ k → k ≤ 25 → Ab 3 ((cN k - B) * X) (w k) (m k) ∧ 1 / 2 ^ 215 ≤ m k ∧ m k ≤ 30) : ∀ (k n j : ℕ) {N D : Binary64} {nn nb d : ℝ},
      k ≤ 25 → j + k ≤ 30 → n + 7 * k ≤ 1000 →
      Ab n N nn nb → Nr n D d → 1 ≤ d → d ≤ 2 ^ (10 * j) → 1 / 2 ^ 215 ≤ nb → nb ≤ 2 ^ (10 * j) →
      Ab (2 * (n + 7 * k) + 1) (gsG A B X k N D) (sw w a k + cw' w k * (nn / d)) (sw m a k + cw' m k * (nb / d))
  | 0, n, j, N, D, nn, nb, d, _, hj, hn, hN, hD, d1, d2, b1, b2 => by
    have dp : 0 < d := by linarith only [d1]
    have := hN.div hD dp (mid_of (n := 515) (by norm_num) (by
      rw [le_div_iff₀ dp]
      refine le_trans ?_ b1
      have := mul_le_mul_of_nonneg_left (d2.trans (p10 (by omega : j ≤ 30))) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 515)
      refine this.trans (by norm_num)) ((div_le_self (by have : (0 : ℝ) < 1 / 2 ^ 215 := by positivity
                                                         linarith only [this, b1]) d1).trans
        (b2.trans ((p10 (by omega : j ≤ 30)).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))))) (by omega)
    simp only [sw, cw', zero_add, one_mul, gsG]
    exact this.mono (by omega) le_rfl
  | k + 1, n, j, N, D, nn, nb, d, hk, hj, hn, hN, hD, d1, d2, b1, b2 => by
    have dp : 0 < d := by linarith only [d1]
    have bp : 0 < nb := lt_of_lt_of_le (by positivity) b1
    obtain ⟨hW, m0, m1⟩ := hw (k + 1) (by omega) hk
    have mp : 0 < m (k + 1) := lt_of_lt_of_le (by positivity) m0
    have k1 : ((k + 1 : ℕ) : ℝ) ≤ 25 := by exact_mod_cast hk
    have k0 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have st1 := step (n := nn) w a0 dp k
    have st2 := step (n := nb) m a0 dp k
    set c : ℝ := ((k + 1 : ℕ) : ℝ) with hc
    have s1 : 1 ≤ a + c := by linarith only [a0, k0]
    have s2 : a + c ≤ 26 := by linarith only [a1, k1]
    have P1 : (2 : ℝ) ^ (10 * (j + 1)) = 1024 * 2 ^ (10 * j) := by rw [mul_add, pow_add]; norm_num; ring
    have P2 : (2 : ℝ) ^ (10 * (j + 1)) ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by omega)
    have P3 : (2 : ℝ) ^ 300 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have P4 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 450 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have P5 : (1 : ℝ) / 2 ^ 450 ≤ 1 / 2 ^ 215 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have C := cN_nr (n := k + 1) (by omega) 0
    have T : Nr 1 (A + cN (k + 1)) (a + c) := hA.add C (mid_ge s1 (s2.trans (by norm_num))) (by norm_num)
    have n1 : nb ≤ nb * (a + c) := le_mul_of_one_le_right bp.le s1
    have n2 : nb * (a + c) ≤ 2 ^ (10 * j) * 26 := mul_le_mul b2 s2 (by linarith only [s1]) (by positivity)
    have M1 := hN.mul T ⟨by linarith only [b1, n1, P4, P5], by linarith only [n2, P1, P2, P3]⟩ (by omega)
    have M2 := (hD.mono (m := n + 1 + 1) (by omega) le_rfl).addK (K := 1) (e := d + nb * (a + c)) M1
      (mid_ge (by linarith only [d1, n1, bp]) (by linarith only [d2, n2, P1, P2, P3]))
      ((abs_add_le _ _).trans (add_le_add hD.2.1 M1.2.1)) (by rw [Nat.cast_one, one_mul]) (by omega)
    have w1 : d ≤ d + nb * (a + c) := by linarith only [n1, bp]
    have w2 : d + nb * (a + c) ≤ 27 * 2 ^ (10 * j) := by linarith only [d2, n2]
    have x1 : 1 / 2 ^ 215 ≤ m (k + 1) * (d + nb * (a + c)) := by
      have := mul_le_mul m0 (d1.trans w1) (by norm_num) mp.le; rwa [mul_one] at this
    have x2 : m (k + 1) * (d + nb * (a + c)) ≤ 2 ^ (10 * (j + 1)) := by
      have := mul_le_mul m1 w2 (by linarith only [w1, dp]) (by norm_num)
      rw [P1]; linarith only [this, d1, d2]
    have M3 := hW.mul M2 ⟨by linarith only [x1, P4, P5], by linarith only [x2, P2, P3]⟩ (by omega)
    have D1 := C.mul T (mid_ge (one_le_mul_of_one_le_of_one_le k0 s1)
      ((mul_le_mul k1 s2 (by linarith only [s1]) (by norm_num)).trans (by norm_num))) (by norm_num)
    have q1 : 1 ≤ d * (c * (a + c)) := one_le_mul_of_one_le_of_one_le d1 (one_le_mul_of_one_le_of_one_le k0 s1)
    have q2 : d * (c * (a + c)) ≤ 2 ^ (10 * (j + 1)) := by
      have := mul_le_mul d2 (mul_le_mul k1 s2 (by linarith only [s1]) (by norm_num)) (by positivity) (by positivity)
      rw [P1]; linarith only [this, d1, d2]
    have D2 := hD.mul D1 (mid_ge q1 (by linarith only [q2, P2, P3])) (by omega)
    have ih := gsG_near hA a0 a1 hw k (n + 7) (j + 1) (by omega) (by omega) (by omega) (M3.mono (m := n + 7) (by omega) le_rfl)
      (D2.mono (m := n + 7) (by omega) le_rfl) q1 q2 x1 x2
    rw [st1, st2] at ih
    rw [gsG]
    exact ih.mono (by omega) le_rfl

private theorem cw_nonneg {w : ℕ → ℝ} (h : ∀ k, 0 ≤ w k) : ∀ k, 0 ≤ cw' w k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (cw_nonneg h k) (div_nonneg (h _) (by positivity))
private theorem cw_mono {w v : ℕ → ℝ} (h : ∀ k, 0 ≤ w k) : ∀ k, (∀ j, 1 ≤ j → j ≤ k → w j ≤ v j) → cw' w k ≤ cw' v k
  | 0, _ => le_rfl
  | k + 1, g => by
    have ih := cw_mono h k fun j h1 h2 => g j h1 (by omega)
    have g1 := g (k + 1) (by omega) le_rfl
    have := cw_nonneg h k
    rw [cw', cw']
    have := (h (k + 1)).trans g1
    exact mul_le_mul ih (div_le_div_of_nonneg_right g1 (by positivity)) (div_nonneg (h _) (by positivity)) (by linarith only [ih, cw_nonneg h k])
private theorem sw_mono {w v : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (h : ∀ k, 0 ≤ w k) : ∀ k, (∀ j, 1 ≤ j → j ≤ k → w j ≤ v j) → sw w a k ≤ sw v 0 k
  | 0, _ => le_rfl
  | k + 1, g => by
    have ih := sw_mono ha h k fun j h1 h2 => g j h1 (by omega)
    have c1 := cw_mono h (k + 1) g
    have c0 := cw_nonneg h (k + 1)
    have k0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [sw, sw]
    exact add_le_add ih (div_le_div₀ (c0.trans c1) c1 (by rw [zero_add]; exact k0) (by linarith only [ha]))

/-- Bounds of `(|k-b| + 2^-60)·x`. -/
private noncomputable def mv (k : ℕ) : ℝ := if k ≤ 6 then 301 / 100 else 503 / 1000 * k

private theorem mv_sum : sw mv 0 25 + cw' mv 25 ≤ 9 := by
  norm_num [sw, cw', mv]

/-- The terms are those of the series. -/
private theorem cw_eq (b x : ℝ) : ∀ k, cw' (fun k => (k - b) * x) k = cb b k * x ^ k
  | 0 => by simp [cw', cb]
  | k + 1 => by
    have k0 : (0 : ℝ) < k + 1 := by positivity
    rw [cw', cw_eq b x k, cb, pow_succ]; push_cast; field_simp
private theorem sw_eq {a : ℝ} (ha : 0 < a) (b x : ℝ) : ∀ k, sw (fun k => (k - b) * x) a k = ib a b x (k + 1) - 1 / a
  | 0 => by simp [sw, ib, cb]
  | k + 1 => by
    rw [sw, sw_eq ha b x k, cw_eq, show ib a b x (k + 1 + 1) = ib a b x (k + 1) + cb b (k + 1) * x ^ (k + 1) / (a + (k + 1 : ℕ)) from rfl]; ring

/-- **The sum.** -/
theorem gsF_near {A B X : Binary64} {a b x : ℝ} (hA : Nr 0 A a) (hB : Fin64 B ∧ val B = b) (hX : Nr 1 X x) (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 < b) (x0 : 1 / 2 ^ 149 ≤ x) (hx : x ≤ 1025 / 2048) (hbx : b * x ≤ 3075 / 1024) :
    Ab 400 (gsF A B X) (a * ib a b x 26 - 1) (9 * a) := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have b1 : b ≤ 2 ^ 151 := by
    have := mul_le_mul_of_nonneg_left x0 b0.le
    norm_num at this ⊢; linarith only [this, hbx]
  have t60 : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
  have hw : ∀ k : ℕ, 1 ≤ k → k ≤ 25 → Ab 3 ((cN k - B) * X) ((k - b) * x) ((|k - b| + 1 / 2 ^ 60) * x) ∧
      1 / 2 ^ 215 ≤ (|k - b| + 1 / 2 ^ 60) * x ∧ (|k - b| + 1 / 2 ^ 60) * x ≤ mv k := fun k h1 h2 => by
    obtain ⟨fc, vc⟩ := cN_spec (n := k) (by omega)
    have k0 : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have k1 : (k : ℝ) ≤ 25 := by exact_mod_cast h2
    have m0 := abs_nonneg ((k : ℝ) - b)
    have mb : |(k : ℝ) - b| ≤ max (k : ℝ) b := by
      rw [abs_le]; constructor <;> linarith only [le_max_left (k : ℝ) b, le_max_right (k : ℝ) b, k0, b0]
    have B2 : |(k : ℝ) - b| + 1 / 2 ^ 60 ≤ 2 ^ 152 := by
      rcases le_max_iff.1 mb with h | h <;> norm_num at b1 ⊢ <;> linarith only [h, k1, b1]
    have bd : Bd 60 152 (|(k : ℝ) - b| + 1 / 2 ^ 60) := ⟨by linarith only [m0], B2⟩
    have bx : Bd 149 0 x := ⟨x0, by rw [pow_zero]; linarith only [hx]⟩
    have F : Fin64 (cN k - B) := sub_fin fc hB.1 (by
      rw [vc, hB.2]
      have t : (2 : ℝ) ^ 152 ≤ 2 ^ (1023 : ℤ) := by
        rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [B2, t, t60])
    have S : Ab 1 (cN k - B) (k - b) (|(k : ℝ) - b| + 1 / 2 ^ 60) := by
      refine ⟨F, by linarith only [t60], ?_⟩
      rw [sub_val F, vc, hB.2]
      have E := roundAt_err ((k : ℝ) - b)
      have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
      have η0 : η ≤ 1 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num [η]
      rw [u0] at E
      push_cast
      linarith only [E, η0, m0, t60]
    refine ⟨S.mul hX ((bd.mul bx).mid (by norm_num) (by norm_num)) (by norm_num), ((bd.mul bx).mono (by norm_num) (le_refl _)).1, ?_⟩
    have kx := mul_le_mul_of_nonneg_left hx (by linarith only [k0] : (0 : ℝ) ≤ k)
    have : |(k : ℝ) - b| * x ≤ max (k * x) (b * x) := by
      rw [← max_mul_of_nonneg _ _ xp.le]; exact mul_le_mul_of_nonneg_right mb xp.le
    have e : (|(k : ℝ) - b| + 1 / 2 ^ 60) * x ≤ max (k * x) (b * x) + 1 / 2 ^ 60 := by
      rw [add_mul]; exact add_le_add this (mul_le_of_le_one_right t60.le (by linarith only [hx]))
    refine e.trans ?_
    unfold mv
    split
    · have k6 : (k : ℝ) ≤ 6 := by exact_mod_cast ‹k ≤ 6›
      have : max (k * x) (b * x) ≤ 3075 / 1024 := max_le (by linarith only [kx, k6]) hbx
      norm_num; linarith only [this]
    · have k6 : (7 : ℝ) ≤ k := by exact_mod_cast (by omega : 7 ≤ k)
      have : max (k * x) (b * x) ≤ 1025 / 2048 * k := max_le (by linarith only [kx]) (by linarith only [hbx, k6])
      norm_num; linarith only [this, k6]
  have mn : ∀ k : ℕ, 0 ≤ (|(k : ℝ) - b| + 1 / 2 ^ 60) * x := fun k => by positivity
  obtain ⟨z1, z2⟩ := cN_spec (n := 0) (by norm_num)
  rw [Nat.cast_zero] at z2
  have hN : Ab 0 (cN 0) 0 1 := ⟨z1, by simp, by rw [z2]; simp⟩
  have hD : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have h := gsG_near hA ap a1 (w := fun k => (k - b) * x) (m := fun k => (|(k : ℝ) - b| + 1 / 2 ^ 60) * x)
    (fun k h1 h2 => ⟨(hw k h1 h2).1, (hw k h1 h2).2.1, (hw k h1 h2).2.2.trans (by
      have k1 : (k : ℝ) ≤ 25 := by exact_mod_cast h2
      unfold mv; split <;> linarith only [k1])⟩) 25 0 0 le_rfl (by norm_num) (by norm_num) hN hD le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [zero_div, mul_zero, add_zero, sw_eq ap, div_one, mul_one] at h
  have h2 := h.mono le_rfl ((add_le_add (sw_mono ap mn 25 fun j h1 h2 => (hw j h1 h2).2.2) (cw_mono mn 25 fun j h1 h2 => (hw j h1 h2).2.2)).trans mv_sum)
  have := hA.mul h2 (Bd.mid (i := 149) (j := 4) ⟨by linarith only [a0, ap], by norm_num; linarith only [a1]⟩ (by norm_num) (by norm_num)) (by norm_num)
  rw [show a * (ib a b x (25 + 1) - 1 / a) = a * ib a b x 26 - 1 by field_simp] at this
  exact this.mono (by norm_num) (by rw [mul_comm])

end Mathri.Special.BetaincReg.F32
