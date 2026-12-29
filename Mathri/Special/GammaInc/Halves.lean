/-
The series of `P` to `x^28` in two halves that do not wait for each other, and one division (`serH`):

    Σ_{j≤28} x^j/((a+1)…(a+j)) = u1/v1 + x^15/(v1·(a+15))·(u2/v2),   v1 = (a+1)…(a+14),  v2 = (a+16)…(a+28)

with the error of its rounding (`serH_near`).
-/
module

public import Mathri.Special.GammaInc.Loops
public import Mathri.Special.GammaInc.Ser
public import Mathri.Special.GammaInc.Rel
import Mathri.Special.GammaInc.LoopsErr

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

/-- The two halves joined. -/
def joinF (A X U1 V1 U2 V2 : Binary64) : Binary64 :=
  let X2 := X * X
  let X4 := X2 * X2
  let X8 := X4 * X4
  let W := V2 * (A + cN 15)
  (U1 * W + X8 * X4 * (X2 * X) * U2) / (V1 * W)

/-- `k` steps of both halves. -/
def serHG (A X : Binary64) : ℕ → (U1 V1 U2 V2 : Binary64) → Binary64
  | 0, U1, V1, U2, V2 => joinF A X U1 V1 U2 V2
  | k + 1, U1, V1, U2, V2 =>
    serHG A X k (V1 * (A + cN (k + 1)) + X * U1) (V1 * (A + cN (k + 1))) (V2 * (A + cN (k + 16)) + X * U2) (V2 * (A + cN (k + 16)))

/-- The series to `x^28`. -/
def serH (A X : Binary64) : Binary64 :=
  let V := A + cN 14
  let U := V + X
  let V1 := V * (A + cN 13)
  let V2 := A + cN 28
  serHG A X 12 (V1 + X * U) V1 (V2 + X) V2

def serHIR : (k : ℕ) → {Γ : List Ty} → (A X U1 V1 U2 V2 : Var Γ .f64) → Exp Γ .f64
  | 0, _, A, X, U1, V1, U2, V2 =>
    .let_ "x2" (.mul64 (.var X) (.var X)) <|
    .let_ "x4" (.mul64 (v# 0) (v# 0)) <|
    .let_ "x8" (.mul64 (v# 0) (v# 0)) <|
    .let_ "w" (.mul64 (.var V2.succ.succ.succ) (.add64 (.var A.succ.succ.succ) (.f64 (wN 15)))) <|
    .div64 (.add64 (.mul64 (.var U1.succ.succ.succ.succ) (v# 0))
      (.mul64 (.mul64 (.mul64 (v# 1) (v# 2)) (.mul64 (v# 3) (.var X.succ.succ.succ.succ))) (.var U2.succ.succ.succ.succ)))
      (.mul64 (.var V1.succ.succ.succ.succ) (v# 0))
  | k + 1, _, A, X, U1, V1, U2, V2 =>
    .let_ "v" (.mul64 (.var V1) (.add64 (.var A) (.f64 (wN (k + 1))))) <|
    .let_ "u" (.add64 (v# 0) (.mul64 (.var X.succ) (.var U1.succ))) <|
    .let_ "vv" (.mul64 (.var V2.succ.succ) (.add64 (.var A.succ.succ) (.f64 (wN (k + 16))))) <|
    .let_ "uu" (.add64 (v# 0) (.mul64 (.var X.succ.succ.succ) (.var U2.succ.succ.succ))) <|
    serHIR k A.succ.succ.succ.succ X.succ.succ.succ.succ (.succ (.succ .zero)) (.succ (.succ (.succ .zero))) .zero (.succ .zero)

theorem serHIR_eval (pool : Nat → Binary32) : ∀ (k : ℕ) {Γ : List Ty} (A X U1 V1 U2 V2 : Var Γ .f64) (ρ : Env Γ),
    (serHIR k A X U1 V1 U2 V2).evalP pool ρ = serHG (ρ.get A) (ρ.get X) k (ρ.get U1) (ρ.get V1) (ρ.get U2) (ρ.get V2)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _, _, _ => serHIR_eval pool k _ _ _ _ _ _ _

def serHBody : Body2 :=
  .note (.rem "1 + x/(a+1) (1 + x/(a+2) (1 + ...)) to x^28, in two halves, each from its last term on: the first is u/v,") <|
  .note (.rem "v = (a+1)...(a+14), and the second, from x^15 on, x^15/(v (a+15)) uu/vv.") <|
  .let_ "v" (.add64 (v# 1) (.f64 (wN 14))) <|
  .let_ "u" (.add64 (v# 0) (v# 1)) <|
  .let_ "v" (.mul64 (v# 1) (.add64 (v# 3) (.f64 (wN 13)))) <|
  .let_ "u" (.add64 (v# 0) (.mul64 (v# 3) (v# 1))) <|
  .let_ "vv" (.add64 (v# 5) (.f64 (wN 28))) <|
  .let_ "uu" (.add64 (v# 0) (v# 5)) <|
  serHIR 12 (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.succ (.succ .zero)) (.succ (.succ (.succ .zero))) .zero (.succ .zero)

theorem call_serH (pool : Nat → Binary32) (name : String) {Γ : List Ty} (A X : Exp Γ .f64) (ρ : Env Γ) :
    (call2 name serHBody A X).evalP pool ρ = serH (A.evalP pool ρ) (X.evalP pool ρ) :=
  serHIR_eval pool 12 _ _ _ _ _ _ _

/-! ## The sum -/

/-- `k` terms, and the rest `r` of the series over the term `k`. -/
noncomputable def serR (a x : ℝ) (k : ℕ) (r : ℝ) : ℝ := ∑ j ∈ range k, x ^ j / ris a j + x ^ k / ris a k * r

theorem serR_step {a x u v : ℝ} (ha : 0 < a) (hv : 0 < v) (k : ℕ) :
    serR a x (k + 1) (u / v) = serR a x k ((v * (a + (k + 1 : ℕ)) + x * u) / (v * (a + (k + 1 : ℕ)))) := by
  have r0 := (ris_pos ha k).ne'
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have s0 : a + ((k : ℝ) + 1) ≠ 0 := by linarith only [ha, k0]
  have v0 := hv.ne'
  unfold serR
  rw [sum_range_succ, add_assoc, ris, show a + (k : ℝ) + 1 = a + ((k : ℝ) + 1) by ring]
  push_cast
  congr 1
  field_simp
  ring

theorem ris_add (a : ℝ) (m : ℕ) : ∀ n, ris a (m + n) = ris a m * ris (a + m) n
  | 0 => by simp [ris]
  | n + 1 => by rw [← add_assoc, ris, ris, ris_add a m n]; push_cast; ring

theorem serT_split {a x : ℝ} : serT a x 28 = serR a x 14 1 + x ^ 15 / (ris a 14 * (a + 15)) * serR (a + 15) x 13 1 := by
  have h1 : ∀ (b : ℝ) (k : ℕ), serR b x k 1 = ∑ j ∈ range (k + 1), x ^ j / ris b j := fun b k => by
    rw [serR, mul_one, sum_range_succ]
  rw [h1, h1, serT, show 28 + 1 = 15 + 14 by norm_num, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e : ris a 14 * (a + 15) = ris a 15 := by rw [show ris a 15 = ris a 14 * (a + (14 : ℕ) + 1) from rfl]; push_cast; ring
  rw [e, ris_add, pow_add, mul_div_mul_comm]; push_cast; rfl

/-! ## The rounding -/

private theorem p900 {k : ℕ} (hk : k ≤ 900) : (2 : ℝ) ^ k ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) hk

/-- `a + j`. -/
private theorem shift_near {A : Binary64} (fA : Fin64 A) (ha : 0 < val A) (hM : val A ≤ 2000) {j : ℕ} (h1 : 1 ≤ j) (hj : j < 40) :
    Nr 1 (A + cN j) (val A + j) := by
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have j2 : (j : ℝ) ≤ 40 := by exact_mod_cast hj.le
  exact (Nr.exact fA ha.le 0).add (cN_nr hj 0) (mid_ge (by linarith only [ha, j1])
    (le_trans (by norm_num; linarith only [hM, j2]) (p900 (k := 12) (by norm_num)))) (by norm_num)

/-- What is kept of a half: `1 ≤ v ≤ u ≤ 2^(11m)`. -/
private def Half (n m : ℕ) (U V : Binary64) (u v : ℝ) : Prop := Nr n U u ∧ Nr n V v ∧ 1 ≤ v ∧ v ≤ u ∧ u ≤ 2 ^ (11 * m)

/-- A step of a half. -/
private theorem half_step {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (ha : 0 < val A) (hx : 1 / 2 ^ 150 ≤ val X)
    (hM : val A + val X ≤ 2000) {n m j : ℕ} {U V : Binary64} {u v : ℝ} (h : Half n m U V u v) (h1 : 1 ≤ j) (hj : j < 40) (hn : n ≤ 1000)
    (hm : m ≤ 60) : Half (n + 3) (m + 1) (V * (A + cN j) + X * U) (V * (A + cN j)) (v * (val A + j) + val X * u) (v * (val A + j)) := by
  obtain ⟨hU, hV, v1, vu, uM⟩ := h
  have x0 : 0 < val X := lt_of_lt_of_le (by positivity) hx
  have e1 := shift_near fA ha (by linarith only [hM, x0]) h1 hj
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have j2 : (j : ℝ) ≤ 40 := by exact_mod_cast hj.le
  have s1 : 1 ≤ val A + j := by linarith only [ha, j1]
  have t1 : val A + j + val X ≤ 2 ^ 11 := by norm_num; linarith only [hM, j2]
  have u0 : 1 ≤ u := v1.trans vu
  have w1 : 1 ≤ v * (val A + j) := one_le_mul_of_one_le_of_one_le v1 s1
  have w2 : v * (val A + j) ≤ u * (val A + j) := mul_le_mul_of_nonneg_right vu (by linarith only [s1])
  have w3 : u * (val A + j) + val X * u ≤ 2 ^ (11 * (m + 1)) := by
    rw [show (2 : ℝ) ^ (11 * (m + 1)) = 2 ^ 11 * 2 ^ (11 * m) by rw [← pow_add]; congr 1; ring, show u * (val A + j) + val X * u = (val A + j + val X) * u by ring]
    exact mul_le_mul t1 uM (by linarith only [u0]) (by norm_num)
  have w4 : 0 < val X * u := mul_pos x0 (by linarith only [u0])
  have w5 : 1 / 2 ^ 150 ≤ val X * u := hx.trans (le_mul_of_one_le_right x0.le u0)
  have b := p900 (k := 11 * (m + 1)) (by omega)
  have hV' := hV.mul e1 (mid_ge w1 (by linarith only [w2, w3, w4, b])) (by omega)
  have hU' := (Nr.exact fX x0.le 0).mul hU (mid_of (n := 900) le_rfl
    (le_trans (one_div_le_one_div_of_le (by positivity) (p900 (k := 150) (by norm_num))) w5) (by linarith only [w1, w2, w3, b])) (by omega)
  have hS := Nr.add (n := n + 2) (hV'.mono (by omega) le_rfl) (hU'.mono (by omega) le_rfl)
    (mid_ge (by linarith only [w1, w4]) (by linarith only [w2, w3, b])) (by omega)
  exact ⟨hS, hV'.mono (by omega) le_rfl, w1, by linarith only [w4], by linarith only [w2, w3]⟩

/-- `x^15`, with a bound that does not vanish. -/
private theorem x15_near {X : Binary64} (fX : Fin64 X) {b : ℝ} (hb : |val X| ≤ b) (b0 : 1 / 2 ^ 20 ≤ b) (b1 : b ≤ 2 ^ 11) :
    Ab 14 (X * X * (X * X) * (X * X * (X * X)) * (X * X * (X * X)) * (X * X * X)) (val X ^ 15) (b ^ 15) := by
  have p0 : 0 < b := lt_of_lt_of_le (by positivity) b0
  have M : ∀ k : ℕ, k ≤ 15 → Mid (b ^ k) := fun k hk => by
    refine mid_of (n := 20 * k) (by omega) ?_ ?_
    · rw [pow_mul, ← one_div_pow]; exact pow_le_pow_left₀ (by positivity) b0 k
    · rw [pow_mul]; exact pow_le_pow_left₀ p0.le (b1.trans (by norm_num)) k
  have m : ∀ {n l i j : ℕ} {Y Z : Binary64} {y z : ℝ}, Ab n Y y (b ^ i) → Ab l Z z (b ^ j) → i + j ≤ 15 → n + l ≤ 100 →
      Ab (n + l + 1) (Y * Z) (y * z) (b ^ (i + j)) := fun hY hZ h h' => by
    rw [pow_add]; exact hY.mul hZ (by rw [← pow_add]; exact M _ h) (by omega)
  have H1 : Ab 0 X (val X) (b ^ 1) := by rw [pow_one]; exact Ab.exact fX hb 0
  have H2 := m H1 H1 (by norm_num) (by norm_num)
  have H4 := m H2 H2 (by norm_num) (by norm_num)
  have H8 := m H4 H4 (by norm_num) (by norm_num)
  have H := m (m H8 H4 (by norm_num) (by norm_num)) (m H2 H1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have e : val X * val X * (val X * val X) * (val X * val X * (val X * val X)) * (val X * val X * (val X * val X)) * (val X * val X * val X) =
      val X ^ 15 := by ring
  rw [e] at H
  exact H

/-- The two halves joined. -/
private theorem join_near {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (ha : 0 < val A) (x0 : 0 < val X)
    (hM : val A + val X ≤ 2000) {U1 V1 U2 V2 : Binary64} {u1 v1 u2 v2 : ℝ} (H1 : Half 60 14 U1 V1 u1 v1) (H2 : Half 60 14 U2 V2 u2 v2) :
    Nr 500 (joinF A X U1 V1 U2 V2) (u1 / v1 + val X ^ 15 / (v1 * (val A + 15)) * (u2 / v2)) := by
  obtain ⟨hU1, hV1, a1, a2, a3⟩ := H1
  obtain ⟨hU2, hV2, c1, c2, c3⟩ := H2
  norm_num only at a3 c3
  have s := shift_near fA ha (by linarith only [hM, x0]) (j := 15) (by norm_num) (by norm_num)
  push_cast at s
  have s1 : 1 ≤ val A + 15 := by linarith only [ha]
  have s2 : val A + 15 ≤ 2 ^ 11 := by norm_num; linarith only [hM, x0]
  have u10 : 1 ≤ u1 := a1.trans a2
  have u20 : 1 ≤ u2 := c1.trans c2
  have w1 : 1 ≤ v2 * (val A + 15) := one_le_mul_of_one_le_of_one_le c1 s1
  have w2 : v2 * (val A + 15) ≤ 2 ^ 165 := (mul_le_mul (c2.trans c3) s2 (by linarith only [s1]) (by norm_num)).trans (by norm_num)
  have W := hV2.mul s (mid_ge w1 (w2.trans (p900 (by norm_num)))) (by norm_num)
  set b := max (val X) (1 / 2 ^ 20) with hb
  have b0 : 1 / 2 ^ 20 ≤ b := le_max_right _ _
  have b1 : b ≤ 2 ^ 11 := max_le (by norm_num; linarith only [hM, ha]) (by norm_num)
  have T := x15_near fX (b := b) (by rw [abs_of_pos x0]; exact le_max_left _ _) b0 b1
  have b15 : 1 / 2 ^ 300 ≤ b ^ 15 := by
    refine le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) b0 15)
  have b16 : b ^ 15 ≤ 2 ^ 165 := (pow_le_pow_left₀ (le_trans (by positivity) b0) b1 15).trans (by norm_num)
  have T2 := T.mul hU2 (mid_of (n := 400) (by norm_num)
    (le_trans (by norm_num) (b15.trans (le_mul_of_one_le_right (le_trans (by positivity) b15) u20)))
    ((mul_le_mul b16 c3 (by linarith only [u20]) (by norm_num)).trans (by norm_num))) (by norm_num)
  have n1 : 1 ≤ u1 * (v2 * (val A + 15)) := one_le_mul_of_one_le_of_one_le u10 w1
  have n2 : u1 * (v2 * (val A + 15)) ≤ 2 ^ 319 := (mul_le_mul a3 w2 (by linarith only [w1]) (by norm_num)).trans (by norm_num)
  have T1 := hU1.mul W (mid_ge n1 (n2.trans (p900 (by norm_num)))) (by norm_num)
  have x15 : val X ^ 15 ≤ b ^ 15 := pow_le_pow_left₀ x0.le (le_max_left _ _) 15
  have t0 : 0 < val X ^ 15 * u2 := by positivity
  have t1 : val X ^ 15 * u2 ≤ 2 ^ 319 := (mul_le_mul (x15.trans b16) c3 (by linarith only [u20]) (by norm_num)).trans (by norm_num)
  have kb : b ^ 15 * u2 ≤ val X ^ 15 * u2 + 1 := by
    rcases le_total (1 / 2 ^ 20) (val X) with h | h
    · rw [hb, max_eq_left h]; linarith only []
    · rw [hb, max_eq_right h]
      have t : (1 : ℝ) ≤ val X ^ 15 * u2 + 1 := by linarith only [t0]
      refine le_trans (mul_le_mul_of_nonneg_left c3 (by positivity)) (le_trans (by norm_num) t)
  have N := (T1.mono (m := 130) (by norm_num) le_rfl).addK (K := 2) (e := u1 * (v2 * (val A + 15)) + val X ^ 15 * u2)
    (T2.mono (m := 130) (by norm_num) le_rfl) (mid_ge (by linarith only [n1, t0])
      (le_trans (by linarith only [n2, t1] : _ ≤ (2 : ℝ) ^ 319 + 2 ^ 319) (le_trans (by norm_num) (p900 (k := 320) (by norm_num)))))
    (abs_of_pos (by linarith only [n1, t0])).le (by push_cast; linarith only [kb, n1, t0]) (by norm_num)
  have d1 : 1 ≤ v1 * (v2 * (val A + 15)) := one_le_mul_of_one_le_of_one_le a1 w1
  have d2 : v1 * (v2 * (val A + 15)) ≤ 2 ^ 319 := (mul_le_mul (a2.trans a3) w2 (by linarith only [w1]) (by norm_num)).trans (by norm_num)
  have D := hV1.mul W (mid_ge d1 (d2.trans (p900 (by norm_num)))) (by norm_num)
  have d0 : 0 < v1 * (v2 * (val A + 15)) := by linarith only [d1]
  have R := N.div D d0 (mid_of (n := 320) (by norm_num) (by
      rw [le_div_iff₀ d0]
      have t : 1 ≤ u1 * (v2 * (val A + 15)) + val X ^ 15 * u2 := by linarith only [n1, t0]
      refine le_trans (mul_le_mul_of_nonneg_left d2 (by positivity)) (le_trans (by norm_num) t))
    ((div_le_self (by linarith only [n1, t0]) d1).trans (by linarith only [n2, t1, (by norm_num : (2 : ℝ) ^ 320 = 2 ^ 319 + 2 ^ 319)])))
    (by norm_num)
  have e : (u1 * (v2 * (val A + 15)) + val X ^ 15 * u2) / (v1 * (v2 * (val A + 15))) =
      u1 / v1 + val X ^ 15 / (v1 * (val A + 15)) * (u2 / v2) := by
    have v10 : v1 ≠ 0 := by linarith only [a1]
    have v20 : v2 ≠ 0 := by linarith only [c1]
    have s0 : val A + 15 ≠ 0 := by linarith only [s1]
    field_simp
  rw [e] at R
  exact R.mono (by norm_num) le_rfl

/-- `serHG`. -/
private theorem serHG_near {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (ha : 0 < val A) (hx : 1 / 2 ^ 150 ≤ val X)
    (hM : val A + val X ≤ 2000) : ∀ (k n m : ℕ) {U1 V1 U2 V2 : Binary64} {u1 v1 u2 v2 : ℝ}, n + 3 * k ≤ 60 → m + k ≤ 14 → k ≤ 13 →
      Half n m U1 V1 u1 v1 → Half n m U2 V2 u2 v2 →
      Nr 500 (serHG A X k U1 V1 U2 V2) (serR (val A) (val X) k (u1 / v1) +
        val X ^ 15 / (v1 * ris (val A) k * (val A + 15)) * serR (val A + 15) (val X) k (u2 / v2))
  | 0, n, m, U1, V1, U2, V2, u1, v1, u2, v2, hn, hm, _, H1, H2 => by
    have up : ∀ {U V : Binary64} {u v : ℝ}, Half n m U V u v → Half 60 14 U V u v := fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1.mono (by omega) le_rfl, h2.mono (by omega) le_rfl, h3, h4, h5.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    have := join_near fA fX ha (lt_of_lt_of_le (by positivity) hx) hM (up H1) (up H2)
    simpa [serR, ris, serHG] using this
  | k + 1, n, m, U1, V1, U2, V2, u1, v1, u2, v2, hn, hm, hk, H1, H2 => by
    have S1 := half_step fA fX ha hx hM (j := k + 1) H1 (by omega) (by omega) (by omega) (by omega)
    have S2 := half_step fA fX ha hx hM (j := k + 16) H2 (by omega) (by omega) (by omega) (by omega)
    have := serHG_near fA fX ha hx hM k (n + 3) (m + 1) (by omega) (by omega) (by omega) S1 S2
    rw [serR_step ha (by linarith only [H1.2.2.1]), serR_step (by linarith only [ha]) (by linarith only [H2.2.2.1]), ris]
    have e1 : v1 * (val A + ((k + 1 : ℕ) : ℝ)) * ris (val A) k = v1 * (ris (val A) k * (val A + k + 1)) := by push_cast; ring
    have e2 : val A + 15 + ((k + 1 : ℕ) : ℝ) = val A + ((k + 16 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at this
    rw [e2]
    exact this

/-- **The series in two halves**, relatively. -/
theorem serH_near {A X : Binary64} (fA : Fin64 A) (fX : Fin64 X) (ha : 0 < val A) (hx : 1 / 2 ^ 150 ≤ val X)
    (hM : val A + val X ≤ 2000) : Nr 500 (serH A X) (serT (val A) (val X) 28) := by
  have x0 : 0 < val X := lt_of_lt_of_le (by positivity) hx
  have first : ∀ j : ℕ, 1 ≤ j → j < 40 → Half 2 1 (A + cN j + X) (A + cN j) (val A + j + val X) (val A + j) := fun j h1 hj => by
    have s := shift_near fA ha (by linarith only [hM, x0]) h1 hj
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have j2 : (j : ℝ) ≤ 40 := by exact_mod_cast hj.le
    have t : val A + j + val X ≤ 2 ^ (11 * 1) := by norm_num; linarith only [hM, j2]
    exact ⟨s.add (Nr.exact fX x0.le 1) (mid_ge (by linarith only [ha, j1, x0]) (t.trans (p900 (by norm_num)))) (by norm_num),
      s.mono (by norm_num) le_rfl, by linarith only [ha, j1], by linarith only [x0], t⟩
  have a1 := first 14 (by norm_num) (by norm_num)
  have a2 := half_step fA fX ha hx hM (j := 13) a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b1 := first 28 (by norm_num) (by norm_num)
  have b2 : Half (2 + 3) (1 + 1) (A + cN 28 + X) (A + cN 28) (val A + (28 : ℕ) + val X) (val A + (28 : ℕ)) :=
    ⟨b1.1.mono (by norm_num) le_rfl, b1.2.1.mono (by norm_num) le_rfl, b1.2.2.1, b1.2.2.2.1,
      b1.2.2.2.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  have R := serHG_near fA fX ha hx hM 12 (2 + 3) (1 + 1) (by norm_num) (by norm_num) (by norm_num) a2 b2
  have e14 := serR_step (x := val X) (u := 1) (v := 1) ha one_pos 13
  have e13 := serR_step (x := val X) (u := val A + (14 : ℕ) + val X) (v := val A + (14 : ℕ)) ha (by positivity) 12
  have f13 := serR_step (x := val X) (u := 1) (v := 1) (by linarith only [ha] : 0 < val A + 15) one_pos 12
  rw [div_one, one_mul, mul_one] at e14 f13
  have g : val A + 15 + ((12 + 1 : ℕ) : ℝ) = val A + (28 : ℕ) := by push_cast; ring
  rw [g] at f13
  have r : (val A + (14 : ℕ)) * (val A + (13 : ℕ)) * ris (val A) 12 = ris (val A) 14 := by
    rw [show ris (val A) 14 = ris (val A) 12 * (val A + (12 : ℕ) + 1) * (val A + (13 : ℕ) + 1) from rfl]; push_cast; ring
  rw [serT_split, e14, show 13 + 1 = 14 from rfl, e13, f13, ← r]
  exact R

end Mathri.Special.GammaInc
