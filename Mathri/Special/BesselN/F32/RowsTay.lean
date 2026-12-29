/-
The rows of `J_n` and `Y_n` for small `y = x²`, in reals. With `gR n` entire (`jR_g`, `dj_e`, `yR_h`)

    J_n = x^n·g(y),    x·J_n' = x^n·e(y),    x^n·Y_n = (2·ln x·y^n·g(y) - h(y))/π,

and `g`, `e` and `h` near polynomials in `w = y/Y` with integer coefficients, those of the power series rounded (`g_near`,
`e_near`, `h_near`), for `0 ≤ w ≤ 1`.
-/
module

public import Mathri.Special.BesselN.Order
public import Mathri.Special.BesselI.Anchor
public import Mathri.Real.PolyBound
import Mathri.Special.BesselK.Const
import Mathri.Special.BesselJ.Euler
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN

open Finset Mathri.Poly Mathri.Special.BesselI Mathri.Special.BesselJ Mathri.Special.BesselK

/-! ## The functions of `y` -/

noncomputable def gR (n : ℕ) (y : ℝ) : ℝ := E (ic n) (-(y / 4)) / 2 ^ n

noncomputable def eR (n : ℕ) (y : ℝ) : ℝ := n * gR n y - y * gR (n + 1) y

noncomputable def hR (n : ℕ) (y : ℝ) : ℝ :=
  2 ^ n * finS n (y / 4) + y ^ n * (2 * gK * gR n y + 2 * E (hc n) (-(y / 4)) / 2 ^ n)

theorem jR_g (n : ℕ) (x : ℝ) : jR n x = x ^ n * gR n (x ^ 2) := by
  rw [jR_eq, gR, div_pow]; ring

theorem dj_e (n : ℕ) (x : ℝ) : n * jR n x - x * jR (n + 1) x = x ^ n * eR n (x ^ 2) := by
  rw [jR_g, jR_g, eR]; ring

theorem yR_h (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ n * yR n x = (2 * Real.log x * (x ^ 2) ^ n * gR n (x ^ 2) - hR n (x ^ 2)) / Real.pi := by
  have hl : Real.log (x / 2) + Real.eulerMascheroniConstant = Real.log x - gK := by
    rw [gK_eq, Real.log_div hx.ne' two_ne_zero]; ring
  have p := Real.pi_pos.ne'
  have x0 := pow_ne_zero n hx.ne'
  rw [yR_eq, hl, jR_g, hR, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]
  generalize finS n (x ^ 2 / 4) = F
  generalize E (hc n) (-(x ^ 2 / 4)) = H
  generalize gR n (x ^ 2) = G
  rw [div_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  field_simp
  ring

/-! ## The polynomials -/

/-- `(-1)^k·a`. -/
def sgz (k a : ℕ) : ℤ := if k % 2 = 0 then Int.ofNat a else Int.neg (Int.ofNat a)

theorem sgz_cast (k a : ℕ) : ((sgz k a : ℤ) : ℝ) = (-1) ^ k * a := by
  unfold sgz
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, (Nat.even_iff.2 h).neg_one_pow]; simp
  · rw [ite_eq_right (by omega), (Nat.odd_iff.2 h).neg_one_pow]
    change ((-(a : ℤ) : ℤ) : ℝ) = _; push_cast; ring

theorem ev_range (c : ℕ → ℤ) (w : ℝ) : ∀ N : ℕ, ev ((List.range N).map c) w = ∑ k ∈ range N, (c k : ℝ) * w ^ k := by
  intro N
  induction N generalizing c with
  | zero => simp [ev]
  | succ N ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ev, ih, sum_range_succ', mul_sum]
    simp only [Function.comp, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [pow_succ]; ring

theorem near_range {c : ℕ → ℤ} {r : ℕ → ℝ} {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) {N : ℕ} (h : ∀ k < N, |r k - c k| ≤ 1) :
    |∑ k ∈ range N, r k * w ^ k - ev ((List.range N).map c) w| ≤ N := by
  rw [ev_range, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun k hk => ?_).trans (by simp : ∑ _k ∈ range N, (1 : ℝ) ≤ N)
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg w0 k)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ w0 w1)).trans (h k (mem_range.1 hk))

theorem floor_near (a b : ℕ) : |(a : ℝ) / b - ((a / b : ℕ) : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    have h1 : (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) = a := by exact_mod_cast Nat.div_add_mod a b
    have h2 : ((a % b : ℕ) : ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt a hb).le
    rw [show (a : ℝ) / b - ((a / b : ℕ) : ℝ) = ((a % b : ℕ) : ℝ) / b by rw [← h1]; field_simp; ring, abs_of_nonneg (by positivity)]
    exact (div_le_one b0).2 h2

theorem sgz_near (k a b : ℕ) : |(-1) ^ k * ((a : ℝ) / b) - (sgz k (a / b) : ℤ)| ≤ 1 := by
  rw [sgz_cast, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact floor_near a b

/-- `k!·H_k`. -/
def aN : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * aN k + k.factorial

theorem hsum_aN (k : ℕ) : hsum k = aN k / k.factorial := by
  induction k with
  | zero => simp [hsum, aN]
  | succ k ih => rw [hsum, ih, aN, Nat.factorial_succ]; push_cast; field_simp

/-- `2^P·g`. -/
def serA (P Y n N : ℕ) : List ℤ :=
  (List.range N).map fun k => sgz k (2 ^ P * Y ^ k / (4 ^ k * 2 ^ n * (k.factorial * (k + n).factorial)))

/-- `2^P·2·E (hc n) (-y/4)/2^n`. -/
def serB (P Y n N : ℕ) : List ℤ :=
  (List.range N).map fun k => sgz k (2 ^ P * Y ^ k * (aN k * (k + n).factorial + aN (k + n) * k.factorial) /
    (4 ^ k * 2 ^ n * (k.factorial * (k + n).factorial) ^ 2))

/-- `2^P·2^n·finS n (y/4)`. -/
def finA (P Y n : ℕ) : List ℤ :=
  (List.range n).map fun k => Int.ofNat (2 ^ P * 2 ^ n * (n - k - 1).factorial * Y ^ k / (k.factorial * 4 ^ k))

/-- The tails after `N` terms are below `2^-P`. -/
def tOK (P Y n N : ℕ) : Bool :=
  decide (Y ≤ 2 * (N * N)) && decide (4 * 2 ^ P * Y ^ N ≤ 4 ^ N * 2 ^ n * (N.factorial * (N + (n - 1)).factorial))

private theorem ic_mono (n k : ℕ) : ic (n + 1) k ≤ ic n k := by
  rw [ic_up]
  exact div_le_self (ic_pos n k).le (by linarith only [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n])

private theorem hc_le (n k : ℕ) : |hc (n + 1) k| ≤ ic n k := by
  obtain ⟨a1, a2⟩ := hsum_bounds k
  obtain ⟨b1, b2⟩ := hsum_bounds (k + (n + 1))
  have i := ic_pos n k
  rw [hc, abs_of_nonneg (mul_nonneg (by linarith only [a1, b1]) (ic_pos _ k).le), ic_up]
  have h : (hsum k + hsum (k + (n + 1))) / 2 ≤ k + n + 1 := by
    push_cast at b2; linarith only [a2, b2, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have p : (0 : ℝ) < k + n + 1 := by positivity
  calc _ ≤ (k + n + 1) * (ic n k / (k + n + 1)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

/-- An entire series, its terms below those of `ic n`, against `N` terms. -/
private theorem tail {P Y n N : ℕ} (hn : tOK P Y (n + 1) N = true) {a : ℕ → ℝ} (hs : Small a) (ha : ∀ k, |a k| ≤ ic n k) {w : ℝ}
    (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ P * (2 * E a (-(w * Y / 4)) / 2 ^ (n + 1)) -
      ∑ k ∈ range N, (2 ^ P * (2 * a k * (-(Y / 4)) ^ k / 2 ^ (n + 1))) * w ^ k| ≤ 1 := by
  rw [tOK, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hn
  obtain ⟨h1, h2⟩ := hn
  have Y0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have wY : w * Y ≤ Y := mul_le_of_le_one_left Y0 w1
  have s0 : 0 ≤ w * Y / 4 := by positivity
  have h1' : (Y : ℝ) ≤ 2 * (N * N) := by exact_mod_cast h1
  have t := E_tail hs (-(w * Y / 4)) (N := N) (w := fun k => ic n k * (w * Y / 4) ^ k) (fun k _ => by
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg s0]; exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg s0 k))
    (ic_half s0 (by linarith only [h1', wY]) n)
  have e : ∑ k ∈ range N, (2 ^ P * (2 * a k * (-(Y / 4)) ^ k / 2 ^ (n + 1))) * w ^ k =
      2 ^ P * (2 / 2 ^ (n + 1)) * ∑ k ∈ range N, a k * (-(w * Y / 4)) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show -(w * (Y : ℝ) / 4) = -(Y / 4) * w by ring, mul_pow]; ring
  rw [e, show (2 : ℝ) ^ P * (2 * E a (-(w * Y / 4)) / 2 ^ (n + 1)) = 2 ^ P * (2 / 2 ^ (n + 1)) * E a (-(w * Y / 4)) by ring,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ P * (2 / 2 ^ (n + 1)))]
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans ?_
  have h3 : (w * Y / 4) ^ N ≤ (Y / 4 : ℝ) ^ N := pow_le_pow_left₀ s0 (by linarith only [wY]) N
  have h2' : (4 : ℝ) * 2 ^ P * Y ^ N ≤ 4 ^ N * 2 ^ (n + 1) * (N.factorial * (N + n).factorial) := by
    rw [Nat.add_sub_cancel] at h2; exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (ic_pos n N).le) zero_le_two)
    (by positivity)).trans ?_
  rw [ic, div_pow, show (2 : ℝ) ^ P * (2 / 2 ^ (n + 1)) * (2 * (1 / (N.factorial * (N + n).factorial) * (Y ^ N / 4 ^ N))) =
    4 * 2 ^ P * Y ^ N / (4 ^ N * 2 ^ (n + 1) * (N.factorial * (N + n).factorial)) by field_simp; ring]
  exact (div_le_one (by positivity)).2 h2'

theorem g_near {P Y n N : ℕ} (n1 : 1 ≤ n) (hn : tOK P Y n N = true) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ P * gR n (w * Y) - ev (serA P Y n N) w| ≤ N + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
  have hc2 : ∀ k, |ic (n + 1) k / 2| ≤ ic n k := fun k => by
    rw [abs_of_nonneg (by have := ic_pos (n + 1) k; positivity)]; linarith only [ic_mono n k, ic_pos (n + 1) k]
  have h1 := tail hn (a := fun k => ic (n + 1) k / 2) (fun k => by
    refine le_trans ?_ (ic_small (n + 1) k)
    rw [abs_div, abs_two]; linarith only [abs_nonneg (ic (n + 1) k)]) hc2 w0 w1
  have e : E (fun k => ic (n + 1) k / 2) (-(w * Y / 4)) = E (ic (n + 1)) (-(w * Y / 4)) / 2 := by
    rw [E, E, ← tsum_div_const]; exact tsum_congr fun k => by ring
  rw [e] at h1
  have h2 := near_range (c := fun k => sgz k (2 ^ P * Y ^ k / (4 ^ k * 2 ^ (n + 1) * (k.factorial * (k + (n + 1)).factorial))))
    (r := fun k => 2 ^ P * (2 * (ic (n + 1) k / 2) * (-(Y / 4 : ℝ)) ^ k / 2 ^ (n + 1))) w0 w1 (N := N) (fun k _ => by
      convert sgz_near k _ _ using 3
      rw [ic, neg_pow, div_pow]; push_cast; field_simp)
  have t := abs_sub_le (2 ^ P * gR (n + 1) (w * Y)) (∑ k ∈ range N, (2 ^ P * (2 * (ic (n + 1) k / 2) * (-(Y / 4 : ℝ)) ^ k / 2 ^ (n + 1))) * w ^ k)
    (ev (serA P Y (n + 1) N) w)
  rw [show 2 * (E (ic (n + 1)) (-(w * Y / 4)) / 2) = E (ic (n + 1)) (-(w * Y / 4)) by ring] at h1
  rw [gR] at t ⊢
  rw [serA] at t ⊢
  linarith only [h1, h2, t]

theorem b_near {P Y n N : ℕ} (n1 : 1 ≤ n) (hn : tOK P Y n N = true) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ P * (2 * E (hc n) (-(w * Y / 4)) / 2 ^ n) - ev (serB P Y n N) w| ≤ N + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
  have h1 := tail hn (hc_small (n + 1)) (hc_le n) w0 w1
  have h2 := near_range (c := fun k => sgz k (2 ^ P * Y ^ k * (aN k * (k + (n + 1)).factorial + aN (k + (n + 1)) * k.factorial) /
      (4 ^ k * 2 ^ (n + 1) * (k.factorial * (k + (n + 1)).factorial) ^ 2)))
    (r := fun k => 2 ^ P * (2 * hc (n + 1) k * (-(Y / 4 : ℝ)) ^ k / 2 ^ (n + 1))) w0 w1 (N := N) (fun k _ => by
      convert sgz_near k _ _ using 3
      rw [hc, hsum_aN, hsum_aN, ic, neg_pow, div_pow]; push_cast; field_simp)
  have t := abs_sub_le (2 ^ P * (2 * E (hc (n + 1)) (-(w * Y / 4)) / 2 ^ (n + 1)))
    (∑ k ∈ range N, (2 ^ P * (2 * hc (n + 1) k * (-(Y / 4 : ℝ)) ^ k / 2 ^ (n + 1))) * w ^ k) (ev (serB P Y (n + 1) N) w)
  rw [serB] at t ⊢
  linarith only [h1, h2, t]

theorem fin_near {P Y n : ℕ} {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ P * (2 ^ n * finS n (w * Y / 4)) - ev (finA P Y n) w| ≤ n := by
  have h2 := near_range (c := fun k => Int.ofNat (2 ^ P * 2 ^ n * (n - k - 1).factorial * Y ^ k / (k.factorial * 4 ^ k)))
    (r := fun k => 2 ^ P * 2 ^ n * (n - k - 1).factorial * Y ^ k / (k.factorial * 4 ^ k)) w0 w1 (N := n) (fun k _ => by
      have := floor_near (2 ^ P * 2 ^ n * (n - k - 1).factorial * Y ^ k) (k.factorial * 4 ^ k)
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]; push_cast at this ⊢; exact this)
  rw [finA, finS]
  convert h2 using 3
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by rw [show w * (Y : ℝ) / 4 = Y / 4 * w by ring, mul_pow, div_pow]; field_simp

/-- `2^P·e`. -/
def serE (P Y n N : ℕ) : List ℤ := add (smul n (serA P Y n N)) (0 :: smul (-Y) (serA P Y (n + 1) N))

theorem e_near {P Y n N : ℕ} (n1 : 1 ≤ n) (hn : tOK P Y n N = true) (hn' : tOK P Y (n + 1) N = true) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ P * eR n (w * Y) - ev (serE P Y n N) w| ≤ (n + Y) * (N + 1) := by
  have h1 := mul_le_mul_of_nonneg_left (g_near n1 hn w0 w1) (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) Y) w1) (g_near (by omega : 1 ≤ n + 1) hn' w0 w1) (abs_nonneg _)
    (Nat.cast_nonneg (α := ℝ) Y)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
  rw [← abs_of_nonneg (by positivity : 0 ≤ w * (Y : ℝ)), ← abs_mul, abs_of_nonneg (by positivity : 0 ≤ w * (Y : ℝ))] at h2
  rw [serE, ev_add, ev_smul, ev, ev_smul, eR]
  push_cast
  have t := abs_sub (n * (2 ^ P * gR n (w * Y) - ev (serA P Y n N) w)) (w * Y * (2 ^ P * gR (n + 1) (w * Y) - ev (serA P Y (n + 1) N) w))
  rw [show 2 ^ P * (n * gR n (w * Y) - w * Y * gR (n + 1) (w * Y)) - (n * ev (serA P Y n N) w + (0 + w * (-Y * ev (serA P Y (n + 1) N) w))) =
    n * (2 ^ P * gR n (w * Y) - ev (serA P Y n N) w) - w * Y * (2 ^ P * gR (n + 1) (w * Y) - ev (serA P Y (n + 1) N) w) by ring]
  linarith only [t, h1, h2]

/-- `gK·2^64`, rounded. -/
def gz : ℕ := 2138558999427985927

set_option exponentiation.threshold 2000 in
theorem gz_near : |2 ^ 64 * gK - gz| ≤ 1 := by
  have h := Const.G_ok
  rw [Ball.In, Const.G] at h
  dsimp only at h
  rw [abs_le] at h ⊢
  rw [gz]
  generalize gK = g at *
  push_cast at h ⊢
  norm_num at h ⊢
  constructor <;> linarith only [h.1, h.2]

/-- `2^(P + 64)·h`. -/
def serK (P Y n N : ℕ) : List ℤ :=
  add (smul (2 ^ 64) (finA P Y n)) (List.replicate n 0 ++
    smul (Y ^ n) (add (smul (2 * gz) (serA P Y n N)) (smul (2 ^ 64) (serB P Y n N))))

theorem ev_shift (p : List ℤ) (w : ℝ) : ∀ n : ℕ, ev (List.replicate n 0 ++ p) w = w ^ n * ev p w
  | 0 => by simp
  | n + 1 => by rw [List.replicate_succ, List.cons_append, ev, ev_shift p w n, pow_succ]; push_cast; ring

/-- The error of `serK`. -/
def errK (P Y n N : ℕ) : ℕ := 2 ^ 64 * n + Y ^ n * (2 * (l1 (serA P Y n N) + N + 1) + (2 * gz + 2 ^ 64) * (N + 1))

theorem h_near {P Y n N : ℕ} (n1 : 1 ≤ n) (hn : tOK P Y n N = true) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |2 ^ (P + 64) * hR n (w * Y) - ev (serK P Y n N) w| ≤ errK P Y n N := by
  have h1 := g_near n1 hn w0 w1
  have h2 := b_near n1 hn w0 w1
  have h3 := fin_near (P := P) (Y := Y) (n := n) w0 w1
  have h4 := ev_le_l1 (serA P Y n N) (by rwa [abs_of_nonneg w0] : |w| ≤ 1)
  have h5 := gz_near
  have z0 : (0 : ℝ) ≤ gz := Nat.cast_nonneg _
  rw [serK, ev_add, ev_smul _ (finA P Y n), ev_shift, ev_smul _ (add _ _), ev_add, ev_smul _ (serA P Y n N), ev_smul _ (serB P Y n N), hR]
  unfold errK
  push_cast
  rw [show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num]
  generalize (gz : ℝ) = z at *
  generalize ev (serA P Y n N) w = A at *
  generalize ev (serB P Y n N) w = B at *
  generalize ev (finA P Y n) w = F at *
  generalize (l1 (serA P Y n N) : ℝ) = l at *
  generalize 2 * E (hc n) (-(w * Y / 4)) / 2 ^ n = b at *
  generalize 2 ^ n * finS n (w * Y / 4) = f at *
  generalize gR n (w * Y) = g at *
  have p0 : 0 ≤ (Y : ℝ) ^ n := by positivity
  have p1 : w ^ n * (Y : ℝ) ^ n ≤ Y ^ n := mul_le_of_le_one_left p0 (pow_le_one₀ w0 w1)
  have hg : |2 ^ P * g| ≤ l + N + 1 := by
    have := abs_sub_abs_le_abs_sub (2 ^ P * g) A; linarith only [this, h1, h4]
  have t1 : |(2 ^ 64 * gK - z) * (2 ^ P * g)| ≤ l + N + 1 := by
    rw [abs_mul]; exact (mul_le_mul h5 hg (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have t2 : |z * (2 ^ P * g - A)| ≤ z * (N + 1) := by
    rw [abs_mul, abs_of_nonneg z0]; exact mul_le_mul_of_nonneg_left h1 z0
  have t3 : |2 * ((2 ^ 64 * gK - z) * (2 ^ P * g)) + 2 * (z * (2 ^ P * g - A)) + 2 ^ 64 * (2 ^ P * b - B)| ≤
      2 * (l + N + 1) + (2 * z + 2 ^ 64) * (N + 1) := by
    rw [abs_le] at *
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, h2.1, h2.2]
  have t4 := mul_le_mul p1 t3 (abs_nonneg _) p0
  rw [← abs_of_nonneg (by positivity : 0 ≤ w ^ n * (Y : ℝ) ^ n), ← abs_mul] at t4
  have t5 := abs_add_le (2 ^ 64 * (2 ^ P * f - F))
    (w ^ n * (Y : ℝ) ^ n * (2 * ((2 ^ 64 * gK - z) * (2 ^ P * g)) + 2 * (z * (2 ^ P * g - A)) + 2 ^ 64 * (2 ^ P * b - B)))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)] at t5
  rw [show (2 : ℝ) ^ (P + 64) * (f + (w * Y) ^ n * (2 * gK * g + b)) - (2 ^ 64 * F + w ^ n * (Y ^ n * (2 * z * A + 2 ^ 64 * B))) =
    2 ^ 64 * (2 ^ P * f - F) +
    w ^ n * (Y : ℝ) ^ n * (2 * ((2 ^ 64 * gK - z) * (2 ^ P * g)) + 2 * (z * (2 ^ P * g - A)) + 2 ^ 64 * (2 ^ P * b - B)) by
      rw [pow_add, mul_pow]; ring]
  linarith only [t4, t5, mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ 64)]

end Mathri.Special.BesselN
