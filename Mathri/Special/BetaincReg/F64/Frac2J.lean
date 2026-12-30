/-
The steps of the fraction for two parameters of at least 8 in pairs of doubles (`f2P`): what they share (`F2P`), the quotient `(b - n)·x/(a + 2n - 1)`
(`f2w_ok`) and `β·is` (`f2t_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2G
public import Mathri.Special.BetaincReg.F64.DWAny
public import Mathri.Special.BetaincReg.F64.ScaleP
import Mathri.Special.BetaincReg.F64.Frac1D
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- `x`, `1 - x`, `1 + L` and `(a + b)·x`, the first and the last scaled, and the inverse of the scale of `x`. -/
structure F2K where
  xs : Pair
  y : Pair
  lam : Pair
  rx : Pair
  g : Binary64

/-- The numerator, the denominator and the quotient `(b - n)·x/(a + 2n - 1)` for the next step. -/
structure F2Z where
  p : Pair
  q : Pair
  w : Pair

/-- `(b - n)·x/(a + 2n - 1)`, scaled. -/
def f2w (β : Bool) (c : F2C) (xs : Pair) (k : Binary64) : Pair := pDivN β (pMul β (t2s c.bs (-k * c.e)) xs) (t2s c.as ((dK 2 * k - dK 1) * c.e))

/-- `α_n·is²`. -/
def f2a (β : Bool) (c : F2C) (r : F2K) (k : Binary64) (w : Pair) : Pair :=
  let k1 := k - dK 1
  let e1 := pDivN β (t2s c.as (k1 * c.e)) (t2s c.as ((dK 2 * k - dK 1) * c.e))
  pMul β (pMulD β (pMul β e1 (pMulD β (pAd2 r.rx (pMulD β r.xs (k1 * c.e))) c.is)) k) (pMulD β w c.is)

/-- `β_(n-1)·is`, with the quotient at `n - 1`. -/
def f2t (β : Bool) (c : F2C) (r : F2K) (k : Binary64) (w : Pair) : Pair :=
  let k1 := k - dK 1
  let e1 := pDivN β (t2s c.as (k1 * c.e)) (t2s c.as ((dK 2 * k - dK 1) * c.e))
  pMulD β (pAd2 (pAd2 (pMul β e1 (pAd2 r.lam (pMulD β (pAd2 (dK 1, d64 0) r.y) k1))) (k1, d64 0)) (pMulD β w (k1 * r.g))) c.is

/-- The step from `n` to `n - 1`. -/
def f2P (β : Bool) (c : F2C) (r : F2K) (k : Binary64) (z : F2Z) : F2Z :=
  let w := f2w β c r.xs (k - dK 1)
  ⟨pAd2 (pMul β (f2t β c r k w) z.p) (pMul β (f2a β c r k z.w) z.q), z.p, w⟩

/-- What the steps in pairs need besides `F2D`. -/
structure F2P (c : F2C) (r : F2K) (a b x w s σ : ℝ) (m : ℕ) : Prop where
  D : F2D c a b x w s σ
  hm : m ≤ 200
  sm : s = 1 / 2 ^ (2 * m)
  hxs : Dw 2 r.xs (x * 2 ^ m)
  hy : Dw 2 r.y (1 - x)
  hl : Dw 4096 r.lam (f2L a b x + 1)
  hr : Dw 4 r.rx ((a + b) * x * s * 2 ^ m)
  fg : Fin64 r.g
  vg : val r.g = 1 / 2 ^ m
  xf : 1 / 2 ^ 875 ≤ x * 2 ^ m
  A1 : 1 / 2 ^ 600 ≤ b * x * σ ^ 2
  A2 : a ≤ 2 ^ 229 * ((a + b) * x)
  A3 : a ≤ 2 ^ 850 * (b * x * 2 ^ m * σ)
  A4 : 1 / 2 ^ 232 ≤ b * x
  A5 : 1 / 2 ≤ a * σ

variable {c : F2C} {r : F2K} {a b x w s σ : ℝ} {m : ℕ}

/-- A small integer times a power of two. -/
theorem int_sc {k e : Binary64} {n : ℤ} {j : ℕ} (fk : Fin64 k) (vk : val k = n) (hn : |n| ≤ 60) (fe : Fin64 e) (ve : val e = 1 / 2 ^ j) (hj : j ≤ 400) :
    Fin64 (k * e) ∧ val (k * e) = n * (1 / 2 ^ j) := by
  have n60 : |(n : ℝ)| ≤ 60 := by exact_mod_cast hn
  have j1 : (1 : ℝ) / 2 ^ j ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨f1, v1, -⟩ := op_mul fk fe (by
    rw [vk, ve, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ j by positivity)]
    exact (mul_le_mul n60 j1 (by positivity) (by norm_num)).trans (by norm_num))
  refine ⟨f1, ?_⟩
  rw [v1, vk, ve]
  exact roundAt_of_onGrid ⟨n, -(j : ℤ), by rw [zpow_neg, zpow_natCast, one_div], lt_of_le_of_lt hn (by norm_num), by omega⟩

/-- A product with a double that may be 0. -/
theorem Dw.mulA {p : Pair} {z : Binary64} {X k M : ℝ} (β : Bool) (hp : Dw k p X) (hk : k ≤ 2 ^ 40) (fz : Fin64 z) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700)
    (hX : 2 * |X| ≤ M) (hz : |val z| ≤ M) (h2 : 2 * |X * val z| ≤ 2 ^ 890) : Da ((k + 3) / 2 ^ 100 * |X * val z| + M / 2 ^ 870) (pMulD β p z) (X * val z) := by
  have X0 := abs_nonneg X
  have e0 := hp.err
  have k1 := small_k hk X
  have a1 := abs_add_le (val p.1 + val p.2 - X) X
  rw [sub_add_cancel] at a1
  have a2 : |val p.1 + val p.2| ≤ (1 + 1 / 2 ^ 60) * |X| := by linarith
  have a3 : |(val p.1 + val p.2) * val z| ≤ (1 + 1 / 2 ^ 60) * |X * val z| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 (abs_nonneg _)
  have XZ := abs_nonneg (X * val z)
  have h := pMulD_wide β (Da.self hp) fz hM hM' (by norm_num at a2; linarith) hz (by norm_num at a3 h2 ⊢; linarith)
  refine (Da.to h (Y := X * val z) (F := k / 2 ^ 100 * |X * val z|) ?_).mono ?_
  · rw [← sub_mul, abs_mul, abs_mul X, ← mul_assoc]; exact mul_le_mul_of_nonneg_right e0 (abs_nonneg _)
  · rw [show (k + 3) / 2 ^ 100 * |X * val z| = k / 2 ^ 100 * |X * val z| + 3 / 2 ^ 100 * |X * val z| by ring]
    clear h h2
    generalize |X * val z| = Q at *
    generalize |(val p.1 + val p.2) * val z| = R at *
    generalize k / 2 ^ 100 * Q = V at *
    generalize M / 2 ^ 870 = t at *
    norm_num at a3 ⊢; linarith

/-- A sum of numbers that are not negative, with absolute errors. -/
theorem Da.pos {p q : Pair} {X Y E G k : ℝ} (hp : Da E p X) (hq : Da G q Y) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hk : k ≤ 2 ^ 30) (h : E + G ≤ k / 2 ^ 100 * (X + Y))
    (h1 : X + Y ≤ 2 ^ 890) : Dw (k + 2) (pAd2 p q) (X + Y) ∧ Nm (pAd2 p q) := by
  have E0 := hp.E0
  have G0 := hq.E0
  have S0 : 0 ≤ X + Y := by linarith
  have k1 : k / 2 ^ 100 * (X + Y) ≤ 1 / 2 ^ 70 * (X + Y) := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; exact hk.trans (by norm_num)) S0
  have big : (2 : ℝ) ^ 890 * 2 ≤ 2 ^ 899 := by norm_num
  have S1 : E + G ≤ X + Y := by norm_num at k1; linarith
  obtain ⟨h2, h3⟩ := Da.add hp hq (by rw [abs_of_nonneg X0]; linarith) (by rw [abs_of_nonneg Y0]; linarith)
  rw [abs_of_nonneg X0, abs_of_nonneg Y0, abs_of_nonneg S0] at h3
  rw [abs_of_nonneg X0, abs_of_nonneg Y0] at h2
  refine ⟨h2.mono ?_, h3 (by norm_num at k1; linarith) (by norm_num; linarith)⟩
  rw [abs_of_nonneg S0, show (k + 2) / 2 ^ 100 * (X + Y) = k / 2 ^ 100 * (X + Y) + 2 / 2 ^ 100 * (X + Y) by ring]
  norm_num; linarith

theorem Rg.of {X : ℝ} (h0 : 1 / 2 ^ 890 ≤ X) (h1 : X ≤ 2 ^ 890) : Rg X := by
  have : 0 < X := lt_of_lt_of_le (by positivity) h0
  exact ⟨by rw [abs_of_pos this]; exact h0, by rw [abs_of_pos this]; exact h1⟩

/-- `f = 2^m`. -/
theorem F2P.f (h : F2P c r a b x w s σ m) : (1 : ℝ) ≤ 2 ^ m ∧ (2 : ℝ) ^ m ≤ 2 ^ 200 ∧ s * 2 ^ m * 2 ^ m = 1 ∧ 1 / 2 ^ 200 ≤ s * 2 ^ m ∧ s * 2 ^ m ≤ 1 := by
  have f1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have f2 : (2 : ℝ) ^ m ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) h.hm
  have e : s * 2 ^ m = 1 / 2 ^ m := by rw [h.sm, two_mul, pow_add]; field_simp
  refine ⟨f1, f2, by rw [e]; field_simp, ?_, ?_⟩
  · rw [e]; exact one_div_le_one_div_of_le (by positivity) f2
  · rw [e, div_le_one (by positivity)]; exact f1

/-- The sizes of the quotient. -/
theorem f2w_sz (h : F2P c r a b x w s σ m) {n : ℕ} (hn : n ≤ 4) :
    b * x * 2 ^ m ≤ 4 * a * ((b - n) * x * 2 ^ m / (a + 2 * n - 1)) ∧ (b - n) * x * 2 ^ m / (a + 2 * n - 1) ≤ 2 * 2 ^ m ∧ 0 < (b - n) * x * 2 ^ m / (a + 2 * n - 1) := by
  have a8 := h.D.H.a8
  have b8 := h.D.H.b8
  have x0 := h.D.H.x0
  have L0 := h.D.H.L0
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n4 : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have f0 : (0 : ℝ) < 2 ^ m := by positivity
  have d0 : 0 < a + 2 * n - 1 := by linarith
  have xf : 0 < x * 2 ^ m := mul_pos x0 f0
  have p : 0 < (b - n) * x * 2 ^ m := mul_pos (mul_pos (by linarith) x0) f0
  have bx : b * x ≤ a := by unfold f2L at L0; have := mul_pos (show 0 < a by linarith) x0; linarith
  refine ⟨?_, ?_, div_pos p d0⟩
  · rw [← mul_div_assoc, le_div_iff₀ d0]
    have h1 : b * (a + 2 * n - 1) ≤ 4 * a * (b - n) := by
      have := mul_le_mul_of_nonneg_left (show a + 2 * n - 1 ≤ 2 * a by linarith) (show 0 ≤ b by linarith)
      have := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b - 2 * n by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right h1 xf.le
    linarith
  · rw [div_le_iff₀ d0]
    have h1 : (b - n) * x ≤ 2 * (a + 2 * n - 1) := by have := mul_nonneg n0 x0.le; linarith
    have := mul_le_mul_of_nonneg_right h1 f0.le
    linarith

/-- The two parameters with a small integer. -/
theorem f2ab (h : F2P c r a b x w s σ m) {k : Binary64} {n : ℕ} (hn : n ≤ 4) (fk : Fin64 k) (vk : val k = n) :
    (Dw 0 (t2s c.bs (-k * c.e)) ((b - n) * s) ∧ Rg ((b - n) * s)) ∧ (Dw 0 (t2s c.as (k * c.e)) ((a + n) * s) ∧ Rg ((a + n) * s)) ∧
      Dw 0 (t2s c.as ((dK 2 * k - dK 1) * c.e)) ((a + 2 * n - 1) * s) ∧ Rg ((a + 2 * n - 1) * s) := by
  obtain ⟨sp, -⟩ := h.D.sp
  obtain ⟨s0, s1⟩ := h.D.hs.pos
  have a8 := h.D.H.a8
  have b8 := h.D.H.b8
  have a1 := h.D.a1
  have b1 := h.D.b1
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n4 : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have as0 : 0 ≤ a * s := mul_nonneg (by linarith) sp.le
  have bs0 : 0 ≤ b * s := mul_nonneg (by linarith) sp.le
  have ve : val c.e = 1 / 2 ^ (2 * m) := by rw [h.D.ve, h.sm]
  have m4 : 2 * m ≤ 400 := by have := h.hm; omega
  have big : (2 : ℝ) ^ 624 + 60 ≤ 2 ^ 890 := by norm_num
  have big' : (2 : ℝ) ^ 890 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- one of the pairs
  have key : ∀ {z k' : Binary64} {A : ℝ} {j : ℤ}, Fin64 z → val z = A * s → 8 ≤ A → A * s ≤ 2 ^ 624 → Fin64 k' → val k' = j → |j| ≤ 7 →
      Dw 0 (t2s z (k' * c.e)) ((A + j) * s) ∧ Rg ((A + j) * s) := by
    intro z k' A j fz vz hA hA1 fk' vk' hj
    have j7 : |(j : ℝ)| ≤ 7 := by exact_mod_cast hj
    obtain ⟨j1, j2⟩ := abs_le.1 j7
    obtain ⟨f, v⟩ := int_sc fk' vk' (hj.trans (by norm_num)) h.D.fe ve m4
    rw [← h.sm] at v
    have As0 : 0 ≤ A * s := mul_nonneg (by linarith) sp.le
    have js : |(j : ℝ) * s| ≤ 7 := by rw [abs_mul, abs_of_pos sp]; exact (mul_le_mul j7 s1 sp.le (by norm_num)).trans (by norm_num)
    have d := (Dw.two fz f (by rw [vz, abs_of_nonneg As0]; linarith) (by rw [v]; linarith [show (0 : ℝ) ≤ 2 ^ 624 by positivity])).1
    rw [vz, v, ← add_mul] at d
    refine ⟨d, Rg.of ?_ ?_⟩
    · exact le_trans (by norm_num) (s0.trans (le_mul_of_one_le_left sp.le (by linarith)))
    · rw [add_mul]; linarith [(abs_le.1 js).2]
  obtain ⟨ft, vt⟩ := dK_ok (k := 2) (by norm_num)
  obtain ⟨fo, vo⟩ := dK1
  have nz : ((n : ℕ) : ℤ) ≤ 4 := by exact_mod_cast hn
  have nz0 : (0 : ℤ) ≤ ((n : ℕ) : ℤ) := by positivity
  obtain ⟨-, f2, v2⟩ := int_op (m := ((2 : ℕ) : ℤ)) (j := (n : ℤ)) ft fk (by rw [vt]; norm_cast) (by rw [vk]; norm_cast) (by norm_num) (by rw [abs_of_nonneg nz0]; omega)
  obtain ⟨⟨f3, v3⟩, -⟩ := int_op (j := 1) f2 fo v2 (by rw [vo, Int.cast_one]) (by rw [abs_of_nonneg (by positivity)]; push_cast; omega) (by norm_num)
  have k1 := key (j := -(n : ℤ)) h.D.fbs h.D.vbs b8 b1 (neg_fin fk) (by rw [val_neg fk, vk]; push_cast; ring) (by rw [abs_neg, abs_of_nonneg nz0]; omega)
  have k2 := key (j := (n : ℤ)) h.D.fas h.D.vas a8 a1 fk (by rw [vk]; norm_cast) (by rw [abs_of_nonneg nz0]; omega)
  have k3 := key h.D.fas h.D.vas a8 a1 f3 v3 (by push_cast; rw [abs_le]; omega)
  rw [show b + ((-(n : ℤ) : ℤ) : ℝ) = b - n by push_cast; ring] at k1
  rw [show a + ((n : ℤ) : ℝ) = a + n by push_cast; ring] at k2
  rw [show a + ((((2 : ℕ) : ℤ) * (n : ℤ) - 1 : ℤ) : ℝ) = a + 2 * n - 1 by push_cast; ring] at k3
  exact ⟨k1, k2, k3⟩

/-- **The quotient.** -/
theorem f2w_ok (β : Bool) (h : F2P c r a b x w s σ m) {k : Binary64} {n : ℕ} (hn : n ≤ 4) (fk : Fin64 k) (vk : val k = n) :
    Dw 10 (f2w β c r.xs k) ((b - n) * x * 2 ^ m / (a + 2 * n - 1)) ∧ Rg ((b - n) * x * 2 ^ m / (a + 2 * n - 1)) := by
  obtain ⟨⟨h1, r1⟩, -, h3, r3⟩ := f2ab h hn fk vk
  obtain ⟨sp, σp⟩ := h.D.sp
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.f
  obtain ⟨w1, w2, w3⟩ := f2w_sz h hn
  have a8 := h.D.H.a8
  have b8 := h.D.H.b8
  have x0 := h.D.H.x0
  have x1 := h.D.H.x1
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n4 : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have f0 : (0 : ℝ) < 2 ^ m := by positivity
  have rx : Rg (x * 2 ^ m) := Rg.of (le_trans (by norm_num) h.xf) ((mul_le_of_le_one_left f0.le x1.le).trans (f2.trans (by norm_num)))
  have ry : Rg ((b - n) * s * (x * 2 ^ m)) := by
    refine Rg.of ?_ ?_
    · have t1 : 1 / 2 ^ 233 ≤ (b - n) * x := by
        have := mul_nonneg (show 0 ≤ b - 2 * n by linarith) x0.le
        have := h.A4
        have e : (1 : ℝ) / 2 ^ 232 = 2 * (1 / 2 ^ 233) := by norm_num
        rw [e] at this
        linarith
      have := mul_le_mul t1 f4 (by positivity) (le_trans (by positivity) t1)
      refine le_trans (by norm_num) (this.trans (le_of_eq (by ring)))
    · have t1 : (b - n) * s ≤ 2 ^ 624 := (mul_le_mul_of_nonneg_right (show b - n ≤ b by linarith) sp.le).trans h.D.b1
      exact (mul_le_mul t1 ((mul_le_of_le_one_left f0.le x1.le).trans f2) (mul_pos x0 f0).le (by positivity)).trans (by norm_num)
  have e : (b - n) * s * (x * 2 ^ m) / ((a + 2 * n - 1) * s) = (b - n) * x * 2 ^ m / (a + 2 * n - 1) := by field_simp
  have rw' : Rg ((b - n) * x * 2 ^ m / (a + 2 * n - 1)) := by
    refine Rg.of ?_ (w2.trans ((mul_le_mul_of_nonneg_left f2 (by norm_num)).trans (by norm_num)))
    have t1 : b * x * 2 ^ m * σ ≤ b * x * 2 ^ m := mul_le_of_le_one_right (mul_pos (mul_pos (by linarith) x0) f0).le h.D.s1
    have t2 := h.A3.trans (mul_le_mul_of_nonneg_left (t1.trans w1) (by positivity))
    have t3 : a * 1 ≤ a * (2 ^ 852 * ((b - n) * x * 2 ^ m / (a + 2 * n - 1))) := by
      refine le_trans (by linarith) (t2.trans (le_of_eq ?_))
      rw [show (2 : ℝ) ^ 852 = 2 ^ 850 * 4 by norm_num]; ring
    have t4 := le_of_mul_le_mul_left t3 (by linarith)
    refine le_trans (show (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 852 by norm_num) ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have p := (Dw.mul β h1 h.hxs (by norm_num) (by norm_num) r1 rx ry).1
  have q := (Dw.div β p h3 (by norm_num) (by norm_num) (by norm_num) le_rfl ry r3 (by rw [e]; exact rw')).1
  rw [e] at q
  exact ⟨q.mono (by norm_num), rw'⟩

end Mathri.Special.BetaincReg.F64
