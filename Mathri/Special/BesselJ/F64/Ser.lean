/-
`J_0` and `J_1` by their power series where `Mathri.Special.BesselJ.near` does not reach, below 1: `serP` is the series in units
of `2^-K`, `serLoc` moves it to a center `a/2^j`, and `mulLoc` turns what is known of `F` around a point next to `π·c` into what
the rows of `a ↦ F(πa)` need around `c`.
-/
module

public import Mathri.Special.BesselJ.F64.Tab
public import Mathri.Special.BesselJ.F32.Tab
import Mathri.Special.BesselI.Anchor

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Poly Mathri.Special.BesselI Mathri.Special.BesselK Mathri.Special.BesselJ FloatLib.Floats Finset

/-- A polynomial in `x²` as one in `x`. -/
def interZ : List ℤ → List ℤ
  | [] => []
  | c :: l => c :: 0 :: interZ l

theorem ev_interZ (z : ℝ) : ∀ l, ev (interZ l) z = ev l (z ^ 2)
  | [] => by simp [interZ, ev]
  | c :: l => by simp only [interZ, ev, ev_interZ z l]; push_cast; ring

/-- The coefficient of `x^(2k+n)` in units of `2^-K`. -/
def serC (K n k : ℕ) : ℤ := ⌊2 ^ K * (icQ n k * (-1 / 4) ^ k / 2 ^ n)⌋

/-- The series, by `N` terms. -/
def serP (K n N : ℕ) : List ℤ := (if n = 0 then [] else [0]) ++ interZ ((List.range N).map (serC K n))

theorem flo (q : ℚ) : ((⌊q⌋ : ℤ) : ℝ) ≤ q ∧ (q : ℝ) ≤ (⌊q⌋ : ℤ) + 1 :=
  ⟨by exact_mod_cast Int.floor_le q, by exact_mod_cast (Int.lt_floor_add_one q).le⟩

theorem ev_map_range (f : ℕ → ℤ) (z : ℝ) : ∀ N m, ev ((List.range' m N).map f) z = ∑ k ∈ range N, (f (m + k) : ℝ) * z ^ k
  | 0, m => by simp [ev]
  | N + 1, m => by
    rw [List.range'_succ, List.map_cons, ev, ev_map_range f z N (m + 1), sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [show m + (k + 1) = m + 1 + k by ring]; ring

theorem serP_spec {K n N : ℕ} (hn : n ≤ 1) (h : 2 * 2 ^ K * icQ n N ≤ 4 ^ N) (hN : 1 ≤ N) {x : ℝ} (hx : |x| ≤ 1) :
    |2 ^ K * jR n x - ev (serP K n N) x| ≤ N + 1 := by
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have s0 : 0 ≤ x ^ 2 := sq_nonneg x
  have s1 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  have t0 : 0 ≤ x ^ 2 / 4 := by positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have t := E_tail (ic_small n) (-(x ^ 2 / 4)) (N := N) (w := fun k => ic n k * (x ^ 2 / 4) ^ k)
    (fun k _ => by rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg t0, abs_of_pos (ic_pos n k)])
    (ic_half t0 (by have := mul_le_mul hN' hN' zero_le_one (Nat.cast_nonneg _); linarith only [s1, this]) n)
  have h' := (Rat.cast_le (K := ℝ)).2 h
  have ei : ∀ k, ((icQ n k : ℚ) : ℝ) = ic n k := fun k => by rw [icQ, ic]; push_cast; rfl
  push_cast at h'
  rw [ei] at h'
  have tl : 2 ^ K * (2 * (ic n N * (x ^ 2 / 4) ^ N)) ≤ 1 := by
    have a : (x ^ 2 / 4) ^ N ≤ (1 / 4) ^ N := pow_le_pow_left₀ t0 (by linarith only [s1]) N
    have := mul_le_mul_of_nonneg_left a (by have := ic_pos n N; positivity : 0 ≤ 2 ^ K * 2 * ic n N)
    have e : (4 : ℝ) ^ N * (1 / 4) ^ N = 1 := by rw [← mul_pow]; norm_num
    have b := mul_le_mul_of_nonneg_right h' (by positivity : (0 : ℝ) ≤ (1 / 4) ^ N)
    rw [e] at b
    linarith only [this, b]
  -- the coefficients
  have co : |2 ^ K * ((∑ k ∈ range N, ic n k * (-(x ^ 2 / 4)) ^ k) / 2 ^ n) - ev ((List.range N).map (serC K n)) (x ^ 2)| ≤ N := by
    rw [List.range_eq_range', ev_map_range, sum_div, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (?_ : _ ≤ (1 : ℝ))).trans (by simp))
    obtain ⟨f1, f2⟩ := flo (2 ^ K * (icQ n k * (-1 / 4) ^ k / 2 ^ n))
    rw [← serC] at f1 f2
    push_cast at f1 f2
    rw [ei] at f1 f2
    rw [zero_add, show 2 ^ K * (ic n k * (-(x ^ 2 / 4)) ^ k / 2 ^ n) - (serC K n k : ℝ) * (x ^ 2) ^ k =
      (2 ^ K * (ic n k * (-1 / 4) ^ k / 2 ^ n) - serC K n k) * (x ^ 2) ^ k by
        rw [show -(x ^ 2 / 4) = -1 / 4 * x ^ 2 by ring, mul_pow]; ring, abs_mul]
    refine (mul_le_mul (abs_le.2 ⟨by linarith only [f1], by linarith only [f2]⟩) ?_ (abs_nonneg _) zero_le_one).trans (one_mul _).le
    rw [abs_of_nonneg (pow_nonneg s0 k)]; exact pow_le_one₀ s0 s1
  set S := ∑ k ∈ range N, ic n k * (-(x ^ 2 / 4)) ^ k
  set V := E (ic n) (-(x ^ 2 / 4))
  have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have tl2 : |2 ^ K * (V / 2 ^ n) - 2 ^ K * (S / 2 ^ n)| ≤ 1 := by
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_pos hK, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    exact (mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) p1).trans t) hK.le).trans tl
  have key : |2 ^ K * (V / 2 ^ n) - ev ((List.range N).map (serC K n)) (x ^ 2)| ≤ N + 1 := by
    refine (abs_sub_le _ (2 ^ K * (S / 2 ^ n)) _).trans ?_
    linarith only [tl2, co]
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · rw [jR_zero, serP, ite_eq_left rfl, List.nil_append, ev_interZ]
    simpa only [pow_zero, div_one] using key
  · rw [jR_one, serP, ite_eq_right one_ne_zero, List.singleton_append, ev, ev_interZ]
    rw [show 2 ^ K * (x / 2 * V) - (((0 : ℤ) : ℝ) + x * ev ((List.range N).map (serC K 1)) (x ^ 2)) =
      x * (2 ^ K * (V / 2 ^ 1) - ev ((List.range N).map (serC K 1)) (x ^ 2)) by push_cast; ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans key

/-! ## Changes of the variable -/

/-- `p((b + a·t)/2^s)` as a polynomial in `t`, rounded. -/
def pull (s : ℕ) (b a : ℤ) (p : List ℤ) : List ℤ := shr (s * (p.length - 1)) (compP s b a p)

theorem pull_spec {s : ℕ} {b a : ℤ} {p : List ℤ} (hp : p ≠ []) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |ev p ((b + a * t) / 2 ^ s) - ev (pull s b a p) t| ≤ 2 := by
  obtain ⟨c, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have e := ev_comp s b a t (c :: p')
  rw [List.length_cons, mul_add, pow_add, mul_one, mul_comm ((2 : ℝ) ^ (s * p'.length)), mul_assoc] at e
  have e' := mul_left_cancel₀ hs.ne' e
  have k := shr_err (h := s * p'.length) ht (compP s b a (c :: p'))
  rw [compP_eq, e', ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (s * p'.length))] at k
  rw [pull, compP_eq]
  exact le_of_mul_le_mul_left k (by positivity)

/-- The series as what the row about `a/2^j` needs. -/
def serOK (K n N a j s : ℕ) (b w : ℤ) : Bool :=
  decide (n ≤ 1) && decide (1 ≤ N) && decide (2 * 2 ^ K * icQ n N ≤ 4 ^ N) && decide ((b.natAbs + w.natAbs) * 2 ≤ 2 ^ s) &&
    decide (a * 2 ^ s + (b.natAbs + w.natAbs) * 2 ^ j ≤ 2 ^ j * 2 ^ s)

theorem serLoc {K n N a j s : ℕ} {b w : ℤ} (h : serOK K n N a j s b w = true) :
    Loc (jR n) (a / 2 ^ j) K (pull j a (2 ^ j : ℕ) (serP K n N)) 0 (N + 3) s b w := by
  simp only [serOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn, hN⟩, hT⟩, hw⟩, hx⟩ := h
  intro z h1 h2
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hz := win_le h1 h2
  have hz2 : |z| ≤ 1 / 2 := hz.trans (by rw [div_le_div_iff₀ hs (by norm_num), one_mul]; exact_mod_cast hw)
  have hx' : (a : ℝ) * 2 ^ s + ((b.natAbs + w.natAbs : ℕ) : ℝ) * 2 ^ j ≤ 2 ^ j * 2 ^ s := by exact_mod_cast hx
  have x1 : |(a : ℝ) / 2 ^ j + z| ≤ 1 := by
    refine (abs_add_le _ _).trans ((add_le_add (le_of_eq (abs_of_nonneg (by positivity))) hz).trans ?_)
    rw [div_add_div _ _ hj.ne' hs.ne', div_le_one (by positivity)]; linarith only [hx']
  have k1 := serP_spec (K := K) hn hT hN x1
  have hp : serP K n N ≠ [] := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [serP, List.range_succ_eq_map, List.map_cons, interZ]; simp
  have k2 := pull_spec (s := j) (b := a) (a := (2 ^ j : ℕ)) hp hz2
  rw [show (((a : ℤ) : ℝ) + ((2 ^ j : ℕ) : ℤ) * z) / 2 ^ j = a / 2 ^ j + z by push_cast; field_simp] at k2
  refine (abs_sub_le _ _ _).trans ((add_le_add k1 k2).trans ?_)
  push_cast; linarith only

theorem ev_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : ∀ p : List ℤ, |ev p x - ev p y| ≤ |x - y| * (p.length * l1 p : ℕ)
  | [] => by simp [ev]
  | a :: p => by
    have ih := ev_lip hx hy p
    have k := ev_le_l1 p hx
    rw [ev, ev, show (a : ℝ) + x * ev p x - (a + y * ev p y) = (x - y) * ev p x + y * (ev p x - ev p y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul_of_nonneg_left k (abs_nonneg (x - y))
    have m2 := (mul_le_of_le_one_left (abs_nonneg (ev p x - ev p y)) hy).trans ih
    have m3 : ((p.length * l1 p : ℕ) : ℝ) + (l1 p : ℕ) ≤ (((a :: p).length * l1 (a :: p) : ℕ) : ℝ) := by
      rw [List.length_cons, l1]
      exact_mod_cast (show p.length * l1 p + l1 p ≤ (p.length + 1) * (a.natAbs + l1 p) by
        rw [add_mul, one_mul, mul_add]; exact add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    have m4 := mul_le_mul_of_nonneg_left m3 (abs_nonneg (x - y))
    linarith only [m1, m2, m4]

/-- What `a ↦ F(πa)` needs next to `c = a₁/2^j₁`, from the center `a/2^j` next to `πc`: `π ≈ A/2^t`, `πc - a/2^j ≈ D/2^t`; `s'`,
`b'`, `w'` is the window of `F`. -/
def mulOK (T : List ℤ) (a j a₁ j₁ t : ℕ) (A D : ℤ) (s' : ℕ) (b' w' : ℤ) (s : ℕ) (b w : ℤ) : Bool :=
  !T.isEmpty && decide (1 ≤ t) && decide (4 * (T.length * l1 T) ≤ 2 ^ t) &&
    decide ((A : ℚ) / 2 ^ t - 1 / 2 ^ t ≤ Mathri.Real.piLo270 ∧ Mathri.Real.piHi270 ≤ (A : ℚ) / 2 ^ t + 1 / 2 ^ t ∧ 0 < A) &&
    decide (|(a₁ : ℚ) / 2 ^ j₁ * (A / 2 ^ t) - a / 2 ^ j - D / 2 ^ t| + (a₁ : ℚ) / 2 ^ j₁ / 2 ^ t ≤ 32 / 2 ^ t) &&
    decide ((b.natAbs + w.natAbs) * 2 ≤ 2 ^ s) && decide (b'.natAbs + w'.natAbs ≤ 2 ^ s') &&
    decide (((b' - w' : ℤ) : ℚ) / 2 ^ s' ≤ D / 2 ^ t + A / 2 ^ t * ((b - w : ℤ) / 2 ^ s) - 64 / 2 ^ t) &&
    decide (D / 2 ^ t + A / 2 ^ t * ((b + w : ℤ) / 2 ^ s) + 64 / 2 ^ t ≤ ((b' + w' : ℤ) : ℚ) / 2 ^ s')

/-- The constant error that the distance of `a/2^j` from `πc` adds. -/
def rD (B t : ℕ) (D : ℤ) : ℕ := 34 * (D.natAbs + 1) * B / 2 ^ t + 15

theorem mulLoc {F : ℝ → ℝ} {K B r a j a₁ j₁ t s' s : ℕ} {A D b' w' b w : ℤ} {T : List ℤ} (hF : Loc F (a / 2 ^ j) K T B r s' b' w')
    (h : mulOK T a j a₁ j₁ t A D s' b' w' s b w = true) :
    Loc (fun x => F (Real.pi * x)) (a₁ / 2 ^ j₁) K (pull t D A T) (4 * B) (r + rD B t D) s b w := by
  simp only [mulOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hT, ht⟩, hl⟩, p1, p2, pA⟩, hc⟩, hz⟩, hw⟩, e1⟩, e2⟩ := h
  have pt : (0 : ℝ) < 2 ^ t := by positivity
  intro z h1 h2
  have hz2 : |z| ≤ 1 / 2 := (win_le h1 h2).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]; exact_mod_cast hz)
  have p1' := (Rat.cast_le (K := ℝ)).2 p1
  have p2' := (Rat.cast_le (K := ℝ)).2 p2
  have hc' := (Rat.cast_le (K := ℝ)).2 hc
  have e1' := (Rat.cast_le (K := ℝ)).2 e1
  have e2' := (Rat.cast_le (K := ℝ)).2 e2
  push_cast at p1' p2' hc' e1' e2'
  have A0 : (0 : ℝ) < A := by exact_mod_cast pA
  set P : ℝ := (A : ℝ) / 2 ^ t with hP
  set d : ℝ := (D : ℝ) / 2 ^ t with hd
  set u : ℝ := 1 / 2 ^ t with hu
  have u0 : 0 < u := by positivity
  have P0 : 0 < P := by positivity
  set c : ℝ := (a₁ : ℝ) / 2 ^ j₁ with hc0
  have c0 : 0 ≤ c := by positivity
  rw [show (32 : ℝ) / 2 ^ t = 32 * u by rw [hu]; ring, show c / 2 ^ t = c * u by rw [hu]; ring] at hc'
  rw [show (64 : ℝ) / 2 ^ t = 64 * u by rw [hu]; ring] at e1' e2'
  have pe : |Real.pi - P| ≤ u := by
    rw [abs_le]; constructor <;> linarith only [p1', p2', Mathri.Real.piLo270_lt, Mathri.Real.lt_piHi270]
  -- the argument of `F`
  set v : ℝ := Real.pi * (c + z) - a / 2 ^ j with hv
  set v' : ℝ := (D + A * z) / 2 ^ t with hv'
  have ve : v' = d + P * z := by rw [hv', hd, hP]; ring
  have m1 : |c * (Real.pi - P)| ≤ c * u := by rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul_of_nonneg_left pe c0
  have m2 : |z * (Real.pi - P)| ≤ 1 / 2 * u := by rw [abs_mul]; exact mul_le_mul hz2 pe (abs_nonneg _) (by norm_num)
  have dv : |v - v'| ≤ 33 * u := by
    rw [ve, show v - (d + P * z) = (c * P - a / 2 ^ j - d) + c * (Real.pi - P) + z * (Real.pi - P) by rw [hv]; ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hc', m1, m2, u0]
  obtain ⟨dv1, dv2⟩ := abs_le.1 dv
  have a1 := mul_le_mul_of_nonneg_left h1 P0.le
  have a2 := mul_le_mul_of_nonneg_left h2 P0.le
  have w1 : ((b' : ℝ) - w') / 2 ^ s' ≤ v := by rw [ve] at dv1; linarith only [e1', a1, dv1, u0]
  have w2 : v ≤ ((b' : ℝ) + w') / 2 ^ s' := by rw [ve] at dv2; linarith only [e2', a2, dv2, u0]
  have w1' : ((b' : ℝ) - w') / 2 ^ s' ≤ v' := by rw [ve]; linarith only [e1', a1, u0]
  have w2' : v' ≤ ((b' : ℝ) + w') / 2 ^ s' := by rw [ve]; linarith only [e2', a2, u0]
  have hw' : ((b'.natAbs + w'.natAbs : ℕ) : ℝ) / 2 ^ s' ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hw) (by positivity)
  have k1 := hF v w1 w2
  have k2 := ev_lip ((win_le w1 w2).trans hw') ((win_le w1' w2').trans hw') T
  have k3 := pull_spec (s := t) (b := D) (a := A) hT hz2
  rw [show (a : ℝ) / 2 ^ j + v = Real.pi * (c + z) by rw [hv]; ring] at k1
  -- the constants
  have l' : (((T.length * l1 T : ℕ) : ℝ)) * u ≤ 1 / 4 := by
    have : (4 : ℝ) * ((T.length * l1 T : ℕ) : ℝ) ≤ 2 ^ t := by exact_mod_cast hl
    rw [hu, mul_one_div, div_le_iff₀ pt]; linarith only [this]
  have k2' : |ev T v - ev T v'| ≤ 9 := by
    refine k2.trans ((mul_le_mul_of_nonneg_right dv (Nat.cast_nonneg _)).trans ?_)
    linarith only [l']
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have dD : |d| = (D.natAbs : ℝ) * u := by rw [hd, abs_div, abs_of_pos pt, Nat.cast_natAbs]; push_cast; rw [hu]; ring
  have vb : |v| ≤ 4 * |z| + 32 * ((D.natAbs : ℝ) + 1) * u + 2 * u := by
    have q1 := abs_sub_abs_le_abs_sub v v'
    have q2 := abs_add_le d (P * z)
    rw [← ve, abs_mul, abs_of_pos P0, dD] at q2
    have u1 : u ≤ 1 / 2 := by
      rw [hu]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (2 : ℝ) ^ 1 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
      rwa [pow_one] at this
    have P4 : P ≤ 4 := by linarith only [(abs_le.1 pe).1, Real.pi_lt_d2, u1]
    have q3 := mul_le_mul_of_nonneg_right P4 (abs_nonneg z)
    have q4 : 0 ≤ (D.natAbs : ℝ) * u := by positivity
    linarith only [q1, q2, q3, q4, dv, u0]
  have f1 : 34 * ((D.natAbs : ℝ) + 1) * B * u ≤ ((rD B t D : ℕ) : ℝ) - 14 := by
    have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := 34 * (D.natAbs + 1) * B) (b := 2 ^ t) (by positivity)).le
    unfold rD
    push_cast at k ⊢
    rw [hu, mul_one_div, div_le_iff₀ pt]; linarith only [k]
  have f2 := mul_le_mul_of_nonneg_right vb B0
  have f3 : 0 ≤ (D.natAbs : ℝ) * u * B := by positivity
  rw [← hv'] at k3
  refine (abs_sub_le _ (ev T v) _).trans ((add_le_add k1 ((abs_sub_le _ (ev T v') _).trans (add_le_add k2' k3))).trans ?_)
  push_cast
  linarith only [f1, f2, f3]

end Mathri.Special.BesselJ.F64
