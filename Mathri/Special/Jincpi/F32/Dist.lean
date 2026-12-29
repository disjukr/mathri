/-
How near `X = πa`, `a ≥ 31/4` a binary32 number, comes to the solutions of `X + φ(X) = (n + 1/4)π`, near which the zeros of
`J_1` are (`φ` is that of `Mathri.Special.BesselJ.ph`):

* below 1024 the only one that matters has `n = ⌊a⌋`, and the check `dChk` compares it with the two binary32 numbers around it;
* from there on `a - n - 1/4` is 0 or not small, and `φ(X)`, near `3/(8X)`, is too large for the first and too small for the
  second.
-/
module

public import Mathri.Special.BesselJ.Phase
public import Mathri.F32.Grid
public import Mathri.F32.Ops
import Mathri.Special.BesselJ.Zeros
import Mathri.Real.PiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselJ FloatLib.Floats

/-- `(n + 1/4)π`, `n = m`, is `H/2^Q` away from `x + φ(x)` at `x = πM/2^e` and at `π(M + 1)/2^e`, on either side; `A` is near
`2^Q·π`. -/
def dChk (Q A D : ℕ) (p : List ℤ) (H m M : ℕ) : Bool :=
  forceN (23 - m.log2) fun e => forceN (M * A / 2 ^ e) fun X => forceN ((M + 1) * A / 2 ^ e) fun Y =>
    forceB (phB Q D p X) fun F => forceB (phB Q D p Y) fun G =>
      decide (M < 1024 * 2 ^ e) && decide (17 * 2 ^ Q ≤ X) && decide (2000 ≤ 2 ^ Q) &&
      decide (4 * ((X : ℤ) + F.m + F.r + 4000 + H) ≤ (4 * m + 1) * A) &&
      decide ((4 * m + 1) * A + 4 * (4000 + H) ≤ 4 * ((Y : ℤ) + G.m - G.r))

section
variable {D : ℕ} {c : ℤ} {p : List ℤ} (hp : phOK D (c :: p) = true)
include hp

/-- `x + φ(x)` increases, no more than twice as fast as `x`. -/
theorem g_step {x x' : ℝ} (h0 : 16 ≤ x) (hx : x ≤ x') :
    x + ph D (c :: p) x ≤ x' + ph D (c :: p) x' ∧ x' + ph D (c :: p) x' ≤ x + ph D (c :: p) x + 2 * (x' - x) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (ph_lip hp h0 hx)
  constructor <;> linarith only [h1, h2, hx]

theorem g_near {x x' ε : ℝ} (h0 : 16 ≤ x) (h0' : 16 ≤ x') (h : |x - x'| ≤ ε) :
    |(x + ph D (c :: p) x) - (x' + ph D (c :: p) x')| ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le]
  rcases le_total x x' with hx | hx
  · obtain ⟨a, b⟩ := g_step hp h0 hx; constructor <;> linarith only [a, b, h1, h2]
  · obtain ⟨a, b⟩ := g_step hp h0' hx; constructor <;> linarith only [a, b, h1, h2]

/-- `x + φ(x)` at `x = πM/2^e` from the ball at `X`. -/
theorem g_at {Q A M e : ℕ} (hA : |2 ^ Q * Real.pi - A| ≤ 1) (hM : M ≤ 1024 * 2 ^ e) (hX : 17 * 2 ^ Q ≤ M * A / 2 ^ e)
    (hQ : 2000 ≤ 2 ^ Q) :
    |2 ^ Q * (Real.pi * (M / 2 ^ e) + ph D (c :: p) (Real.pi * (M / 2 ^ e))) -
      ((M * A / 2 ^ e : ℕ) + (phB Q D (c :: p) (M * A / 2 ^ e)).m)| ≤ 2050 + (phB Q D (c :: p) (M * A / 2 ^ e)).r ∧
    16 ≤ Real.pi * (M / 2 ^ e) := by
  set X := M * A / 2 ^ e with hXd
  have q0 : (0 : ℝ) < 2 ^ Q := by positivity
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have hXp : 0 < X := lt_of_lt_of_le (by positivity) hX
  have b := phB_ok (Q := Q) (D := D) (c :: p) hXp
  have f1 : (X : ℝ) ≤ M * A / 2 ^ e := by
    rw [le_div_iff₀ e0]; exact_mod_cast Nat.div_mul_le_self (M * A) (2 ^ e)
  have f2 : (M * A / 2 ^ e : ℝ) ≤ X + 1 := by
    rw [div_le_iff₀ e0]
    have := (Nat.lt_div_mul_add (a := M * A) (b := 2 ^ e) (by positivity)).le
    rw [← hXd, ← Nat.succ_mul] at this
    exact_mod_cast this
  have hu : (M / 2 ^ e : ℝ) ≤ 1024 := by rw [div_le_iff₀ e0]; exact_mod_cast hM
  have hu0 : (0 : ℝ) ≤ M / 2 ^ e := by positivity
  have k : |2 ^ Q * (Real.pi * (M / 2 ^ e)) - X| ≤ 1025 := by
    have t1 : 2 ^ Q * (Real.pi * (M / 2 ^ e)) - M * A / 2 ^ e = (2 ^ Q * Real.pi - A) * (M / 2 ^ e : ℝ) := by ring
    have t2 := mul_le_mul hA hu hu0 zero_le_one
    rw [← abs_of_nonneg hu0, ← abs_mul, ← t1] at t2
    obtain ⟨u1, u2⟩ := abs_le.1 t2
    rw [abs_le]; constructor <;> linarith only [u1, u2, f1, f2]
  have k' : |Real.pi * (M / 2 ^ e) - X / 2 ^ Q| ≤ 1025 / 2 ^ Q := by
    rw [le_div_iff₀ q0, ← abs_of_pos q0, ← abs_mul, abs_of_pos q0]
    refine le_trans (le_of_eq ?_) k; congr 1; field_simp
  have x17 : (17 : ℝ) ≤ X / 2 ^ Q := by rw [le_div_iff₀ q0]; exact_mod_cast hX
  have s : (1025 : ℝ) / 2 ^ Q ≤ 1 := by
    rw [div_le_one q0]; have : (2000 : ℝ) ≤ 2 ^ Q := by exact_mod_cast hQ
    linarith only [this]
  have x16 : 16 ≤ Real.pi * (M / 2 ^ e) := by linarith only [(abs_le.1 k').1, x17, s]
  refine ⟨?_, x16⟩
  have g := g_near hp x16 (by linarith only [x17]) k'
  have g' := mul_le_mul_of_nonneg_left g q0.le
  rw [← abs_of_pos q0, ← abs_mul, abs_of_pos q0, mul_sub, mul_add _ (X / 2 ^ Q : ℝ), mul_div_cancel₀ _ q0.ne',
    show (2 : ℝ) ^ Q * (2 * (1025 / 2 ^ Q)) = 2050 by field_simp; norm_num] at g'
  have b' : |2 ^ Q * ph D (c :: p) (X / 2 ^ Q) - (phB Q D (c :: p) X).m| ≤ (phB Q D (c :: p) X).r := b
  obtain ⟨u1, u2⟩ := abs_le.1 g'
  obtain ⟨v1, v2⟩ := abs_le.1 b'
  rw [abs_le]; constructor <;> linarith only [u1, u2, v1, v2]

theorem dChk_spec {Q A H m M : ℕ} (hA : |2 ^ Q * Real.pi - A| ≤ 1) (hm : m < 1024)
    (h : dChk Q A D (c :: p) H m M = true) {a : ℝ} (ha : 16 ≤ Real.pi * a) {j : ℤ} (hj : a = j / 2 ^ (23 - m.log2)) :
    H / 2 ^ Q ≤ |Real.pi * a + ph D (c :: p) (Real.pi * a) - (4 * m + 1) * (Real.pi / 4)| := by
  simp only [dChk, forceN_eq, forceB_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  set e := 23 - m.log2
  have h2' : 17 * 2 ^ Q ≤ (M + 1) * A / 2 ^ e := h2.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ M)))
  obtain ⟨g1, x1⟩ := g_at hp hA h1.le h2 h3
  obtain ⟨g2, x2⟩ := g_at hp hA (M := M + 1) h1 h2' h3
  have q0 : (0 : ℝ) < 2 ^ Q := by positivity
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  generalize M * A / 2 ^ e = X at g1 h4
  generalize (M + 1) * A / 2 ^ e = Y at g2 h5
  have h4' := (Int.cast_le (R := ℝ)).2 h4
  have h5' := (Int.cast_le (R := ℝ)).2 h5
  push_cast at h4' h5' g1 g2 x2
  have hmr : ((m : ℝ)) ≤ 1023 := by exact_mod_cast Nat.le_of_lt_succ hm
  have hz : |2 ^ Q * ((4 * m + 1) * (Real.pi / 4)) - (4 * m + 1) * A / 4| ≤ 1024 := by
    rw [show (2 : ℝ) ^ Q * ((4 * m + 1) * (Real.pi / 4)) - (4 * m + 1) * A / 4 = (4 * m + 1) / 4 * (2 ^ Q * Real.pi - A) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul (by linarith only [hmr] : (4 * (m : ℝ) + 1) / 4 ≤ 1024) hA (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  rw [div_le_iff₀' q0, ← abs_of_pos q0, ← abs_mul, mul_sub]
  rcases le_or_gt j M with hjM | hjM
  · have hj' : a ≤ M / 2 ^ e := by rw [hj]; exact div_le_div_of_nonneg_right (by exact_mod_cast hjM) e0.le
    have k := mul_le_mul_of_nonneg_left (g_step hp ha (mul_le_mul_of_nonneg_left hj' Real.pi_pos.le)).1 q0.le
    refine le_trans ?_ (neg_le_abs _)
    linarith only [k, (abs_le.1 g1).2, h4', z1]
  · have hj' : ((M : ℝ) + 1) / 2 ^ e ≤ a := by
      rw [hj]; exact div_le_div_of_nonneg_right (by exact_mod_cast hjM) e0.le
    have k := mul_le_mul_of_nonneg_left (g_step hp x2 (mul_le_mul_of_nonneg_left hj' Real.pi_pos.le)).1 q0.le
    refine le_trans ?_ (le_abs_self _)
    linarith only [k, (abs_le.1 g2).1, h5', z2]

end

/-- The distance that is asked for `⌊a⌋ = m`, in units of `2^-140`: `2^-24` for `πa ≤ 64`, `2^-26` for `πa ≤ 256`, `2^-28`. -/
def hD (m : ℕ) : ℕ := if m ≤ 20 then 2 ^ 116 else if m ≤ 81 then 2 ^ 114 else 2 ^ 112

/-- The check of the elements of a list with their indices from `i` on. -/
def allD (A D : ℕ) (p : List ℤ) : List ℕ → ℕ → Bool
  | [], _ => true
  | M :: l, i => dChk 140 A D p (hD i) i M && allD A D p l (i + 1)

theorem allD_ok {A D : ℕ} {p : List ℤ} : ∀ (l : List ℕ) (i : ℕ), allD A D p l i = true → ∀ m, i ≤ m → m < i + l.length →
    ∃ M, dChk 140 A D p (hD m) m M = true
  | [], i, _, m, h1, h2 => by simp at h2; omega
  | M :: l, i, h, m, h1, h2 => by
    simp only [allD, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with e | e
    · exact ⟨M, e ▸ h.1⟩
    · exact allD_ok l (i + 1) h.2 m e (by simp only [List.length_cons] at h2; omega)

/-- A binary32 number below 1024. -/
theorem grid_lt {x : Binary32} (hx : F32.Fin32 x) {m : ℕ} (hm : 1 ≤ m) (hm' : m < 1024) (h0 : (m : ℝ) ≤ |F32.val x|) :
    ∃ j : ℤ, |F32.val x| = j / 2 ^ (23 - m.log2) := by
  have hl : m.log2 ≤ 9 := by
    have := (Nat.log2_lt (by omega) (k := 10)).2 hm'
    omega
  have h1 : (2 : ℝ) ^ (m.log2 : ℤ) ≤ |F32.val x| := by
    refine le_trans ?_ h0
    rw [zpow_natCast]; exact_mod_cast Nat.log2_self_le (by omega)
  obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) m.log2 h1
  refine ⟨|j|, ?_⟩
  rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((m.log2 : ℤ) - 23)), Int.cast_abs, div_eq_mul_inv,
    ← zpow_natCast, ← zpow_neg]
  congr 2; push_cast [show m.log2 ≤ 23 by omega]; ring

section
variable {D : ℕ} {c : ℤ} {p : List ℤ} (hp : phOK D (c :: p) = true)
include hp

/-- Below 1024. -/
theorem dist_lt {A : ℕ} (hA : |2 ^ 140 * Real.pi - A| ≤ 1) (hd : ∀ m, 7 ≤ m → m < 1024 → ∃ M, dChk 140 A D (c :: p) (hD m) m M = true)
    {x : Binary32} (hx : F32.Fin32 x) {a : ℝ} (ha : a = |F32.val x|) (h0 : 31 / 4 ≤ a) (h1 : a < 1024) (n : ℤ) :
    (hD ⌊a⌋₊ : ℝ) / 2 ^ 140 ≤ |Real.pi * a + ph D (c :: p) (Real.pi * a) - (4 * n + 1) * (Real.pi / 4)| := by
  have a0 : 0 ≤ a := by linarith only [h0]
  have p3 := Real.pi_gt_three
  have x16 : 16 ≤ Real.pi * a := by nlinarith only [p3, h0]
  have m7 : 7 ≤ ⌊a⌋₊ := Nat.le_floor (by push_cast; linarith only [h0])
  have m1 : ⌊a⌋₊ < 1024 := (Nat.floor_lt a0).2 (by push_cast; exact h1)
  have l := Nat.floor_le a0
  have u := (Nat.lt_floor_add_one a).le
  obtain ⟨M, hM⟩ := hd _ m7 m1
  have hH : (hD ⌊a⌋₊ : ℝ) / 2 ^ 140 ≤ 1 / 2 := by
    unfold hD; split_ifs <;> norm_num
  generalize ⌊a⌋₊ = m at *
  obtain ⟨j, hj⟩ := grid_lt hx (by omega) m1 (ha ▸ l)
  have key := dChk_spec hp hA m1 hM x16 (ha.trans hj)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_ph_le hp x16)
  have l' := mul_le_mul_of_nonneg_left l Real.pi_pos.le
  have u' := mul_le_mul_of_nonneg_left u Real.pi_pos.le
  rcases lt_trichotomy n m with h | h | h
  · have h' : (n : ℝ) ≤ m - 1 := by exact_mod_cast (by omega : n ≤ (m : ℤ) - 1)
    have := mul_le_mul_of_nonneg_left h' Real.pi_pos.le
    refine hH.trans (le_trans ?_ (le_abs_self _))
    linarith only [this, l', b1, p3]
  · subst h; exact_mod_cast key
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' Real.pi_pos.le
    refine hH.trans (le_trans ?_ (neg_le_abs _))
    linarith only [this, u', b2, p3]

omit hp in
/-- `φ(x)` is near its first term. -/
theorem ph_first {x : ℝ} (hx : 1024 ≤ x) (hc : (37 / 100 + 1 / 2 ^ 10 : ℚ) * 2 ^ D ≤ c) (hc' : (c : ℚ) ≤ (38 / 100 - 1 / 2 ^ 10) * 2 ^ D)
    (hb : (bnd p).1 ≤ 2 ^ D) : 37 / 100 / x ≤ ph D (c :: p) x ∧ ph D (c :: p) x ≤ 38 / 100 / x := by
  have x0 : 0 < x := by linarith only [hx]
  have d0 : (0 : ℝ) < 2 ^ D := by positivity
  have y0 : 0 < 1 / x := by positivity
  have y1 : 1 / x ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hx
  have o := odd_le y0.le (y1.trans (by norm_num)) p
  have hb' : ((bnd p).1 : ℝ) ≤ 2 ^ D := by exact_mod_cast hb
  have h1 : ((37 / 100 + 1 / 2 ^ 10 : ℚ) * 2 ^ D : ℝ) ≤ c := by exact_mod_cast hc
  have h2 : (c : ℝ) ≤ ((38 / 100 - 1 / 2 ^ 10 : ℚ) : ℝ) * 2 ^ D := by exact_mod_cast hc'
  push_cast at h1 h2
  have y2 : (1 / x) ^ 2 ≤ 1 / 2 ^ 20 := (pow_le_pow_left₀ y0.le y1 2).trans (by norm_num)
  have o1 : |(1 / x) ^ 2 * odd p (1 / x)| ≤ 1 / 2 ^ 20 * (2 ^ D * (1 / x)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul y2 (o.trans (mul_le_mul_of_nonneg_right hb' y0.le)) (abs_nonneg _) (by positivity)
  obtain ⟨o2, o3⟩ := abs_le.1 o1
  have k1 := mul_le_mul_of_nonneg_right h1 y0.le
  have k2 := mul_le_mul_of_nonneg_right h2 y0.le
  have k3 := mul_pos d0 y0
  rw [ph, odd_cons, le_div_iff₀ d0, div_le_iff₀ d0, show 37 / 100 / x = 37 / 100 * (1 / x) by ring, show 38 / 100 / x = 38 / 100 * (1 / x) by ring]
  constructor <;> linarith only [o2, o3, k1, k2, k3]

end

/-- A binary32 `a ≥ 1024` is `n + 1/4`, and then below `2^22`, or not near it. -/
theorem quarter {x : Binary32} (hx : F32.Fin32 x) {a : ℝ} (ha : a = |F32.val x|) (h0 : 1024 ≤ a) (n : ℤ) :
    (a = n + 1 / 4 ∧ a ≤ 2 ^ 22) ∨ a / 2 ^ 24 ≤ |a - n - 1 / 4| ∨ 1 / 4 ≤ |a - n - 1 / 4| := by
  rcases le_or_gt (2 ^ 22) a with h | h
  · obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 22 (by rw [← ha]; exact_mod_cast h)
    refine .inr (.inr ?_)
    have e : a = (|j| : ℤ) / 2 := by
      rw [ha, hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((22 : ℤ) - 23)), Int.cast_abs]; norm_num; ring
    have o : (1 : ℤ) ≤ |2 * |j| - 4 * n - 1| := by
      exact Int.one_le_abs (by omega)
    have o' : (1 : ℝ) ≤ |2 * ((|j| : ℤ) : ℝ) - 4 * n - 1| := by exact_mod_cast o
    rw [show a - n - 1 / 4 = (2 * ((|j| : ℤ) : ℝ) - 4 * n - 1) * (1 / 4) by rw [e]; ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith only [o']
  · have x0 : 0 < |F32.val x| := by rw [← ha]; linarith only [h0]
    obtain ⟨E, l, u⟩ : ∃ E : ℤ, (2 : ℝ) ^ E ≤ a ∧ a < 2 ^ (E + 1) :=
      ⟨Int.log 2 a, Int.zpow_log_le_self (by norm_num) (ha ▸ x0), Int.lt_zpow_succ_log_self (by norm_num) a⟩
    obtain ⟨j, hj⟩ := F32.exists_int_of_le (F32.onGrid_val hx) E (ha ▸ l)
    have E1 : E < 22 := by
      have : (2 : ℝ) ^ E < 2 ^ (22 : ℤ) := lt_of_le_of_lt l (by exact_mod_cast h)
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
    have hj' : a = ((|j| : ℤ) : ℝ) * 2 ^ (E - 23) := by
      rw [ha, hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (E - 23)), Int.cast_abs]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, E - 23 = -2 - (k : ℤ) := ⟨(21 - E).toNat, by omega⟩
    set g : ℝ := 2 ^ (E - 23) with hg
    have g0 : 0 < g := by positivity
    have gk : g * 2 ^ k = 1 / 4 := by
      rw [hg, hk, zpow_sub₀ two_ne_zero, zpow_natCast]; field_simp; norm_num
    have e : a - n - 1 / 4 = ((|j| - (4 * n + 1) * 2 ^ k : ℤ) : ℝ) * g := by
      push_cast; rw [hj']; push_cast; linear_combination (4 * (n : ℝ) + 1) * gk
    by_cases hz : |j| - (4 * n + 1) * 2 ^ k = 0
    · rw [hz, Int.cast_zero, zero_mul] at e
      exact .inl ⟨by linarith only [e], h.le⟩
    · refine .inr (.inl ?_)
      have o : (1 : ℝ) ≤ |((|j| - (4 * n + 1) * 2 ^ k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      rw [e, abs_mul, abs_of_pos g0]
      have : a / 2 ^ 24 ≤ g := by
        rw [div_le_iff₀ (by positivity), hg, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
        refine u.le.trans (le_of_eq ?_); congr 1; push_cast; ring
      exact this.trans (le_mul_of_one_le_left g0.le o)

/-- From 1024 on. -/
theorem dist_ge {D : ℕ} {c : ℤ} {p : List ℤ} (hc : (37 / 100 + 1 / 2 ^ 10 : ℚ) * 2 ^ D ≤ c)
    (hc' : (c : ℚ) ≤ (38 / 100 - 1 / 2 ^ 10) * 2 ^ D) (hb : (bnd p).1 ≤ 2 ^ D) {x : Binary32} (hx : F32.Fin32 x) {a : ℝ}
    (ha : a = |F32.val x|) (h0 : 1024 ≤ a) (n : ℤ) :
    1 / 2 ^ 28 ≤ |Real.pi * a + ph D (c :: p) (Real.pi * a) - (4 * n + 1) * (Real.pi / 4)| := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have a0 : 0 < a := by linarith only [h0]
  have x3 : 3 * a ≤ Real.pi * a := mul_le_mul_of_nonneg_right p3.le a0.le
  have x4 : Real.pi * a ≤ 4 * a := mul_le_mul_of_nonneg_right p4.le a0.le
  obtain ⟨f1, f2⟩ := ph_first (D := D) (c := c) (p := p) (x := Real.pi * a) (by linarith only [x3, h0]) hc hc' hb
  have X0 : 0 < Real.pi * a := by positivity
  have f3 : ph D (c :: p) (Real.pi * a) ≤ 1 / 8000 := by
    refine f2.trans ?_
    rw [div_le_iff₀ X0]; norm_num; linarith only [x3, h0]
  have f0 : 0 ≤ ph D (c :: p) (Real.pi * a) := le_trans (by positivity) f1
  rw [show Real.pi * a + ph D (c :: p) (Real.pi * a) - (4 * n + 1) * (Real.pi / 4) =
    Real.pi * (a - n - 1 / 4) + ph D (c :: p) (Real.pi * a) by ring]
  have big : ∀ t : ℝ, 1 / 2 ^ 14 ≤ t → t ≤ |a - n - 1 / 4| →
      1 / 2 ^ 28 ≤ |Real.pi * (a - n - 1 / 4) + ph D (c :: p) (Real.pi * a)| := fun t t0 h => by
    have h1 := mul_le_mul p3.le (t0.trans h) (by positivity) Real.pi_pos.le
    rw [← abs_of_pos Real.pi_pos, ← abs_mul] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.pi * (a - n - 1 / 4)) (-ph D (c :: p) (Real.pi * a))
    rw [abs_neg, abs_of_nonneg f0, sub_neg_eq_add] at h2
    refine le_trans ?_ h2
    norm_num at h1 ⊢; linarith only [h1, f3]
  rcases quarter hx ha h0 n with ⟨h, h'⟩ | h | h
  · rw [h, show (n : ℝ) + 1 / 4 - n - 1 / 4 = 0 by ring, mul_zero, zero_add, ← h, abs_of_nonneg f0]
    refine le_trans ?_ f1
    rw [le_div_iff₀ X0]; norm_num; linarith only [x4, h']
  · refine big _ ?_ h
    norm_num; linarith only [h0]
  · exact big _ (by norm_num) h

end Mathri.Special.Jincpi.F32
