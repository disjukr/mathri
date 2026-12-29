/-
The rounding error of the continued fraction (`Mathri.Special.GammaInc.Loops`), relatively: `cfF n` within `2^-30` of the
convergent (`cfF_near`).
-/
module

public import Mathri.Special.GammaInc.Loops
public import Mathri.Special.GammaInc.Frac
public import Mathri.Special.GammaInc.Ser
public import Mathri.Special.GammaInc.Rel

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem cN_spec {n : ℕ} (hn : n < 40) : Fin64 (cN n) ∧ val (cN n) = n := by
  have h := of_decodes (wN_ok n hn)
  exact ⟨h.1, h.2.trans (by push_cast; rfl)⟩

theorem cN_nr {n : ℕ} (hn : n < 40) (m : ℕ) : Nr m (cN n) n := by
  obtain ⟨f, v⟩ := cN_spec hn
  have := Nr.exact f (by rw [v]; positivity) m
  rwa [v] at this

private theorem pow11 {k : ℕ} (hk : k ≤ 81) : (2 : ℝ) ^ (11 * k) ≤ 2 ^ 891 := pow_le_pow_right₀ (by norm_num) (by omega)

/-! ## The continued fraction -/

/-- `y_(k+1) ≥ (k+1)·y_k` for `x ≥ a`, from any `0 ≤ y_0 ≤ y_1`, `1 ≤ y_1`. -/
theorem fr_grow {a x y0 y1 : ℝ} (ha : 0 < a) (hx : a ≤ x) (h0 : 0 ≤ y0) (h1 : y0 ≤ y1) (h2 : 1 ≤ y1) :
    ∀ n, 0 ≤ fr a x y0 y1 n ∧ 1 ≤ fr a x y0 y1 (n + 1) ∧ (n + 1) * fr a x y0 y1 n ≤ fr a x y0 y1 (n + 1)
  | 0 => by simpa [fr] using ⟨h0, h2, h1⟩
  | n + 1 => by
    obtain ⟨g0, g1, g2⟩ := fr_grow ha hx h0 h1 h2 n
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : ((n : ℝ) + 1 + 1) * fr a x y0 y1 (n + 1) ≤ fr a x y0 y1 (n + 2) := by
      rw [fr]
      rcases le_total ((n : ℝ) + 1) a with h | h
      · have k1 : 0 ≤ ((n : ℝ) + 1) * (a - (n + 1)) * fr a x y0 y1 n :=
          mul_nonneg (mul_nonneg (by linarith only [n0]) (by linarith only [h])) g0
        have k2 : 0 ≤ (x - a + n + 1) * fr a x y0 y1 (n + 1) := mul_nonneg (by linarith only [hx, n0]) (by linarith only [g1])
        linarith only [k1, k2]
      · have k1 := mul_le_mul_of_nonneg_left g2 (by linarith only [h] : 0 ≤ (n : ℝ) + 1 - a)
        have k2 : 0 ≤ x * fr a x y0 y1 (n + 1) := mul_nonneg (by linarith only [ha, hx]) (by linarith only [g1])
        linarith only [k1, k2]
    refine ⟨by linarith only [g1], ?_, by push_cast; exact key⟩
    have := mul_nonneg n0 (by linarith only [g1] : 0 ≤ fr a x y0 y1 (n + 1))
    linarith only [key, this, g1]

theorem fA_grw {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (n : ℕ) :
    0 ≤ fA a x n ∧ 1 ≤ fA a x (n + 1) ∧ (n + 1) * fA a x n ≤ fA a x (n + 1) :=
  fr_grow ha hx le_rfl zero_le_one le_rfl n

theorem fB_grw {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (n : ℕ) :
    0 ≤ fB a x n ∧ 1 ≤ fB a x (n + 1) ∧ (n + 1) * fB a x n ≤ fB a x (n + 1) :=
  fr_grow ha hx zero_le_one (by linarith only [hx]) (by linarith only [hx]) n

/-- `|k - a|`, and a little more. -/
noncomputable def ka (a : ℝ) (k : ℕ) : ℝ := |(k : ℝ) - a| + 1 / 2 ^ 60

private theorem ka_spec {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (hM : a + x ≤ 2000) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 15) :
    1 / 2 ^ 60 ≤ ka a k ∧ |(k : ℝ) - a| ≤ ka a k ∧ ka a k ≤ 2100 := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have k15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk
  have h0 := abs_nonneg ((k : ℝ) - a)
  have h : |(k : ℝ) - a| ≤ 2015 := abs_le.2 ⟨by linarith only [k1, hM, ha, hx], by linarith only [k15, ha]⟩
  have e0 : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
  have e1 : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
  unfold ka
  exact ⟨by linarith only [h0], by linarith only [e0], by linarith only [h, e1]⟩

/-- The sizes of a step's terms against its result. -/
private theorem step_size {a x y0 y1 : ℝ} (ha : 0 < a) (hx : a ≤ x) (hM : a + x ≤ 2000) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 15)
    (g0 : 1 ≤ y0) (g1 : k * y0 ≤ y1) :
    (x + 2 * k + 1 - a) * y1 + k * ka a k * y0 ≤ 3 * ((x + 2 * k + 1 - a) * y1 - k * (k - a) * y0) ∧
      (x + 2 * k + 1 - a) * y1 - k * (k - a) * y0 ≤ 2 ^ 11 * y1 ∧ 1 ≤ (x + 2 * k + 1 - a) * y1 - k * (k - a) * y0 := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have k15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk
  have ky : 1 ≤ k * y0 := one_le_mul_of_one_le_of_one_le k1 g0
  have y1' : 1 ≤ y1 := ky.trans g1
  have tiny : (k : ℝ) * (1 / 2 ^ 60) * y0 ≤ 1 / 2 ^ 60 * y1 := by
    have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60); linarith only [this]
  have top : (x + 2 * k + 1) * y1 ≤ 2 ^ 11 * y1 :=
    mul_le_mul_of_nonneg_right (by norm_num; linarith only [hM, k15, ha]) (by linarith only [y1'])
  have p3 : 0 ≤ (x - a) * y1 := mul_nonneg (by linarith only [hx]) (by linarith only [y1'])
  have p4 : y1 ≤ k * y1 := le_mul_of_one_le_left (by linarith only [y1']) k1
  have p7 : 0 ≤ a * y1 := mul_nonneg ha.le (by linarith only [y1'])
  rcases le_total (k : ℝ) a with h | h
  · have e : k * ka a k * y0 = (a - k) * (k * y0) + k * (1 / 2 ^ 60) * y0 := by
      unfold ka; rw [abs_of_nonpos (by linarith only [h])]; ring
    have p1 : 0 ≤ (a - k) * (k * y0) := mul_nonneg (by linarith only [h]) (by linarith only [ky])
    have p2 := mul_le_mul_of_nonneg_left g1 (by linarith only [h] : 0 ≤ a - k)
    rw [e]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [tiny, top, p1, p2, p3, p4, p7, y1']
  · have e : k * ka a k * y0 = (k - a) * (k * y0) + k * (1 / 2 ^ 60) * y0 := by
      unfold ka; rw [abs_of_nonneg (by linarith only [h])]; ring
    have p1 : 0 ≤ (k - a) * (k * y0) := mul_nonneg (by linarith only [h]) (by linarith only [ky])
    have p2 := mul_le_mul_of_nonneg_left g1 (by linarith only [h] : 0 ≤ k - a)
    rw [e]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [tiny, top, p1, p2, p3, p4, p7, y1']

private theorem p2k (n m : ℕ) (h : n ≤ m) : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h

/-- `d + 2k + 1` and `k - a`. -/
private theorem cf_coef {A D : Binary64} {a x : ℝ} (hA : Fin64 A ∧ val A = a) (hD : Fin64 D ∧ |val D - (x - a)| ≤ 1 / 2 ^ 53 * (x - a) + 1 / 2 ^ 1000)
    (ha : 0 < a) (hx : a ≤ x) (hM : a + x ≤ 2000) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 15) :
    Nr 4 (D + cN (2 * k + 1)) (x + 2 * k + 1 - a) ∧ Ab 1 (cN k - A) (k - a) (ka a k) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have k15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk
  have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 113 := one_div_le_one_div_of_le (by positivity) (p2k _ _ (by norm_num))
  constructor
  · have c := cN_nr (n := 2 * k + 1) (by omega) 1
    have d : Ab 1 D (x - a) (x - a + 1) := ⟨hD.1, by rw [abs_of_nonneg (by linarith only [hx])]; linarith only [], hD.2.trans (by
      push_cast; linarith only [e, hx])⟩
    have e : x - a + ((2 * k + 1 : ℕ) : ℝ) = x + 2 * k + 1 - a := by push_cast; ring
    have := d.addK (K := 2) (e := x + 2 * k + 1 - a) c (mid_ge (by linarith only [hx, k1]) (by
      refine le_trans ?_ (p2k 12 900 (by norm_num))
      norm_num; linarith only [hM, k15, ha])) (by rw [e, abs_of_pos (by linarith only [hx, k1])])
      (by push_cast; linarith only [hx, k1]) (by norm_num)
    rw [e] at this
    exact this.mono (by norm_num) le_rfl
  · obtain ⟨t0, t1, t2⟩ := ka_spec ha hx hM hk1 hk
    obtain ⟨f, v⟩ := cN_spec (n := k) (by omega)
    have b1 : |val (cN k) - val A| ≤ 2 ^ (1023 : ℤ) := by
      rw [v, hA.2]; refine t1.trans (t2.trans ?_)
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact le_trans (by norm_num) (p2k 12 1023 (by norm_num))
    have f2 := sub_fin f hA.1 b1
    refine ⟨f2, t1, ?_⟩
    rw [sub_val f2, v, hA.2]
    have r := rn64 ((k : ℝ) - a)
    push_cast
    linarith only [r, e, t1, t0]

/-- The difference that ends a step. -/
private theorem cf_sub {P Q : Binary64} {a x y0 y1 : ℝ} (ha : 0 < a) (hx : a ≤ x) (hM : a + x ≤ 2000) {k n : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ 15) (hn : n ≤ 2 ^ 21) (g0 : 1 ≤ y0) (g1 : k * y0 ≤ y1) (g2 : y1 ≤ 2 ^ 800)
    (hP : Nr n P ((x + 2 * k + 1 - a) * y1)) (hQ : Ab n Q (k * (k - a) * y0) (k * ka a k * y0)) :
    Nr (3 * n + 1) (P - Q) ((x + 2 * k + 1 - a) * y1 - k * (k - a) * y0) := by
  obtain ⟨s1, s2, s3⟩ := step_size ha hx hM hk1 hk g0 g1
  have big : (2 : ℝ) ^ 11 * 2 ^ 800 ≤ 2 ^ 900 := by rw [← pow_add]; exact p2k _ _ (by norm_num)
  exact hP.subK (K := 3) hQ (mid_ge s3 (by linarith only [s2, g2, big])) (abs_of_pos (by linarith only [s3])).le
    (by push_cast; exact s1) (by omega)

/-- One step. -/
private theorem cf_step {A D : Binary64} {a x : ℝ} (hA : Fin64 A ∧ val A = a) (hD : Fin64 D ∧ |val D - (x - a)| ≤ 1 / 2 ^ 53 * (x - a) + 1 / 2 ^ 1000)
    (ha : 0 < a) (hx : a ≤ x) (hM : a + x ≤ 2000) {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 15) (hn : n ≤ 2 ^ 20) {Y0 Y1 : Binary64}
    {y0 y1 : ℝ} (h0 : Nr n Y0 y0) (h1 : Nr n Y1 y1) (g0 : 1 ≤ y0) (g1 : k * y0 ≤ y1) (g2 : y1 ≤ 2 ^ 800) :
    Nr (3 * n + 16) ((D + cN (2 * k + 1)) * Y1 - cN k * (cN k - A) * Y0) ((x + 2 * k + 1 - a) * y1 - k * (k - a) * y0) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have k15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk
  have y1' : 1 ≤ y1 := (one_le_mul_of_one_le_of_one_le k1 g0).trans g1
  obtain ⟨hb, hs⟩ := cf_coef hA hD ha hx hM hk1 hk
  obtain ⟨t0, -, t2⟩ := ka_spec ha hx hM hk1 hk
  have s0 : 0 ≤ ka a k := le_trans (by positivity) t0
  have a1 : ka a k ≤ k * ka a k := le_mul_of_one_le_left s0 k1
  have a2 : k * ka a k ≤ k * ka a k * y0 := le_mul_of_one_le_right (by linarith only [a1, s0]) g0
  have a3 : k * ka a k * y0 ≤ 2100 * y1 := by
    have e1 := mul_le_mul_of_nonneg_left g1 s0
    have e2 := mul_le_mul_of_nonneg_right t2 (by linarith only [y1'] : 0 ≤ y1)
    linarith only [e1, e2]
  have big : (2 : ℝ) ^ 12 * 2 ^ 800 ≤ 2 ^ 900 := by rw [← pow_add]; exact p2k _ _ (by norm_num)
  have a4 : k * ka a k * y0 ≤ 2 ^ 900 := by linarith only [a3, big, g2, y1']
  have hc := (cN_nr (n := k) (by omega) 0).mul hs (mid_of (n := 60) (by norm_num) (t0.trans a1)
    (le_trans (mul_le_mul k15 t2 s0 (by norm_num)) (by norm_num))) (by norm_num)
  have m1 : (x + 2 * k + 1 - a) * y1 ≤ 2 ^ 12 * y1 :=
    mul_le_mul_of_nonneg_right (by norm_num; linarith only [hM, k15, ha]) (by linarith only [y1'])
  have hp := hb.mul h1 (mid_ge (one_le_mul_of_one_le_of_one_le (by linarith only [hx, k1]) y1') (by linarith only [m1, big, g2])) (by omega)
  have hq := hc.mul h0 (mid_of (n := 900) le_rfl
    ((one_div_le_one_div_of_le (by positivity) (p2k 60 900 (by norm_num))).trans (by linarith only [t0, a1, a2])) a4) (by omega)
  exact (cf_sub ha hx hM hk1 hk (n := n + 5) (by omega) g0 g1 g2 (hp.mono (by omega) le_rfl) (hq.mono (by omega) le_rfl)).mono
    (by omega) le_rfl

/-- The counts of the steps. -/
def cfC : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => cfC m (3 * n + 16)

private theorem cfC_le : ∀ (m n : ℕ), n ≤ cfC m n
  | 0, _ => le_rfl
  | m + 1, n => le_trans (by omega) (cfC_le m (3 * n + 16))

/-- The convergents, from the step `j + 1` on. -/
theorem cfG_near {A D : Binary64} {a x : ℝ} (hA : Fin64 A ∧ val A = a) (hD : Fin64 D ∧ |val D - (x - a)| ≤ 1 / 2 ^ 53 * (x - a) + 1 / 2 ^ 1000)
    (ha : 0 < a) (hx : a ≤ x) (hM : a + x ≤ 2000) :
    ∀ (m j n : ℕ) {A0 A1 B0 B1 : Binary64}, 1 ≤ j → j + 1 + m ≤ 16 → cfC m n ≤ 3 * 2 ^ 20 →
      Nr n A0 (fA a x j) → Nr n A1 (fA a x (j + 1)) → Nr n B0 (fB a x j) → Nr n B1 (fB a x (j + 1)) →
      fA a x (j + 1) ≤ 2 ^ (12 * (j + 1)) → fB a x (j + 1) ≤ 2 ^ (12 * (j + 1)) →
      Nr (2 * cfC m n + 1) (cfG A D m (j + 1) A0 A1 B0 B1) (fA a x (j + 1 + m) / fB a x (j + 1 + m))
  | 0, j, n, A0, A1, B0, B1, hj, hj2, hn, h1, h2, h3, h4, h5, h6 => by
    have gA := (fA_grw ha hx j).2.1
    have gB := (fB_grw ha hx j).2.1
    have b0 : 0 < fB a x (j + 1) := by linarith only [gB]
    simp only [cfC] at hn ⊢
    refine (h2.div h4 b0 ⟨?_, ?_⟩ (by omega)).mono (by omega) le_rfl
    · rw [div_le_div_iff₀ (by positivity) b0, one_mul]
      exact (h6.trans (p2k _ 900 (by omega))).trans (le_mul_of_one_le_left (by positivity) gA)
    · exact (div_le_self (by linarith only [gA]) gB).trans (h5.trans (p2k _ 900 (by omega)))
  | m + 1, j, n, A0, A1, B0, B1, hj, hj2, hn, h1, h2, h3, h4, h5, h6 => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have gA0 := (fA_grw ha hx i).2.1
    have gB0 := (fB_grw ha hx i).2.1
    have gA := (fA_grw ha hx (i + 1)).2.2
    have gB := (fB_grw ha hx (i + 1)).2.2
    rw [show ((i + 1 : ℕ) : ℝ) + 1 = ((i + 1 + 1 : ℕ) : ℝ) by push_cast; ring] at gA gB
    have hn' : n ≤ 2 ^ 20 := by
      have := cfC_le m (3 * n + 16)
      simp only [cfC] at hn; omega
    have big := p2k (12 * (i + 1 + 1)) 800 (by omega)
    have sA := cf_step hA hD ha hx hM (k := i + 1 + 1) (by omega) (by omega) hn' h1 h2 gA0 gA (h5.trans big)
    have sB := cf_step hA hD ha hx hM (k := i + 1 + 1) (by omega) (by omega) hn' h3 h4 gB0 gB (h6.trans big)
    have eA : (x + 2 * ((i + 1 + 1 : ℕ) : ℝ) + 1 - a) * fA a x (i + 1 + 1) - ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - a) * fA a x (i + 1) =
        fA a x (i + 1 + 1 + 1) := by rw [fA_two a x (i + 1)]; push_cast; ring
    have eB : (x + 2 * ((i + 1 + 1 : ℕ) : ℝ) + 1 - a) * fB a x (i + 1 + 1) - ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - a) * fB a x (i + 1) =
        fB a x (i + 1 + 1 + 1) := by rw [fB_two a x (i + 1)]; push_cast; ring
    have zA := (step_size ha hx hM (k := i + 1 + 1) (by omega) (by omega) gA0 gA).2.1
    have zB := (step_size ha hx hM (k := i + 1 + 1) (by omega) (by omega) gB0 gB).2.1
    rw [eA] at sA zA
    rw [eB] at sB zB
    have pe : (2 : ℝ) ^ (12 * (i + 1 + 1 + 1)) = 2 ^ 12 * 2 ^ (12 * (i + 1 + 1)) := by rw [← pow_add]; congr 1; ring
    have yA : 0 ≤ fA a x (i + 1 + 1) := le_trans (by positivity) gA
    have yB : 0 ≤ fB a x (i + 1 + 1) := le_trans (by positivity) gB
    have := cfG_near hA hD ha hx hM m (i + 1 + 1) (3 * n + 16) (by omega) (by omega) hn (h2.mono (by omega) le_rfl) sA
      (h4.mono (by omega) le_rfl) sB (by rw [pe]; linarith only [zA, h5, yA]) (by rw [pe]; linarith only [zB, h6, yB])
    rw [show i + 1 + 1 + 1 + m = i + 1 + 1 + (m + 1) by ring] at this
    exact this

/-- **The continued fraction**, twelve terms. -/
theorem cfF_near {A X : Binary64} (fA' : Fin64 A) (fX : Fin64 X) (ha : 0 < val A) (hx : val A ≤ val X)
    (hM : val A + val X ≤ 2000) :
    Nr 6000000 (cfF 10 A X) (fA (val A) (val X) 12 / fB (val A) (val X) 12) := by
  set a := val A
  set x := val X
  have bd : |x - a| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_nonneg (by linarith only [hx]), show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact le_trans (by norm_num; linarith only [hM, ha]) (p2k 11 1023 (by norm_num))
  have fD := sub_fin fX fA' bd
  have hD : Fin64 (X - A) ∧ |val (X - A) - (x - a)| ≤ 1 / 2 ^ 53 * (x - a) + 1 / 2 ^ 1000 :=
    ⟨fD, by rw [sub_val fD]; have := rn64 (x - a); rwa [abs_of_nonneg (by linarith only [hx] : 0 ≤ x - a)] at this⟩
  obtain ⟨hP, hs⟩ := cf_coef ⟨fA', rfl⟩ hD ha hx hM (k := 1) le_rfl (by norm_num)
  have e3 : x + 2 * ((1 : ℕ) : ℝ) + 1 - a = x + 3 - a := by push_cast; ring
  rw [e3] at hP
  -- `B1`
  have hB1 : Nr 2 (X - A + cN 1) (x + 1 - a) := by
    have c := cN_nr (n := 1) (by norm_num) 1
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 113 := one_div_le_one_div_of_le (by positivity) (p2k _ _ (by norm_num))
    have d : Ab 0 (X - A) (val (X - A)) (val (X - A)) := by
      refine Nr.exact fD ?_ 0
      rw [sub_val fD]; exact Model.roundAt_nonneg _ (by linarith only [hx])
    have b1 : |val (X - A) + 1| ≤ 2 ^ (1023 : ℤ) := by
      have := abs_le.1 hD.2
      rw [abs_le, show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
      have k := p2k 12 1023 (by norm_num)
      norm_num at k this
      constructor <;> linarith only [this.1, this.2, k, e, hx, hM, ha]
    obtain ⟨f1, v1⟩ := cN_spec (n := 1) (by norm_num)
    rw [Nat.cast_one] at v1
    have f := add_fin fD f1 (by rw [v1]; exact b1)
    have r := rn64 (val (X - A) + 1)
    refine ⟨f, (abs_of_pos (by linarith only [hx])).le, ?_⟩
    rw [add_val f, v1]
    have t := abs_sub_le (Model.roundAt fmt (val (X - A) + 1)) (val (X - A) + 1) (x + 1 - a)
    rw [show val (X - A) + 1 - (x + 1 - a) = val (X - A) - (x - a) by ring] at t
    have u := abs_le.1 hD.2
    have w : |val (X - A) + 1| ≤ 2 * (x + 1 - a) := by
      rw [abs_le]; norm_num at u e ⊢; constructor <;> linarith only [u.1, u.2, e, hx]
    push_cast
    linarith only [t, r, w, hD.2, e, hx]
  have b1 : 1 ≤ x + 1 - a := by linarith only [hx]
  have hPB := hP.mul hB1 (mid_ge (one_le_mul_of_one_le_of_one_le (by linarith only [hx]) b1) (by
    refine le_trans (mul_le_mul (?_ : _ ≤ (2 : ℝ) ^ 12) (?_ : _ ≤ (2 : ℝ) ^ 12) (by linarith only [b1]) (by positivity)) ?_
    · norm_num; linarith only [hM, ha]
    · norm_num; linarith only [hM, ha]
    · rw [← pow_add]; exact p2k _ _ (by norm_num))) (by norm_num)
  have c1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have hB2 := cf_sub (P := (X - A + cN 3) * (X - A + cN 1)) (Q := cN 1 - A) (y0 := 1) (y1 := x + 1 - a) (n := 7) ha hx hM (k := 1) le_rfl (by norm_num)
    (by norm_num) le_rfl (by rw [c1, one_mul]; exact b1) (by
      refine le_trans ?_ (p2k 12 800 (by norm_num)); norm_num; linarith only [hM, ha])
    (by rw [e3]; exact hPB) (by rw [c1, one_mul, one_mul, mul_one, mul_one]; rw [c1] at hs; exact hs.mono (by norm_num) le_rfl)
  have eB : (x + 2 * ((1 : ℕ) : ℝ) + 1 - a) * (x + 1 - a) - ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - a) * 1 = fB a x 2 := by
    rw [fB_two a x 0, fB_one, fB_zero]; push_cast; ring
  rw [eB] at hB2
  have eA : fA a x 2 = x + 3 - a := by rw [fA_two a x 0, fA_one, fA_zero]; push_cast; ring
  have o := cN_nr (n := 1) (by norm_num) 40
  rw [c1] at o
  have := cfG_near ⟨fA', rfl⟩ hD ha hx hM 10 1 40 le_rfl (by norm_num) (by decide) (by rw [fA_one]; exact o)
    (by rw [eA]; exact hP.mono (by norm_num) le_rfl) (by rw [fB_one]; exact hB1.mono (by norm_num) le_rfl) (hB2.mono (by norm_num) le_rfl)
    (by rw [eA]; refine le_trans ?_ (p2k 12 _ (by norm_num)); norm_num; linarith only [hM, ha]) (by
      rw [← eB]
      have := (step_size ha hx hM (k := 1) le_rfl (by norm_num) (y0 := 1) (y1 := x + 1 - a) le_rfl (by rw [c1, one_mul]; exact b1)).2.1
      refine this.trans ?_
      have k : (2 : ℝ) ^ (12 * (1 + 1)) = 2 ^ 11 * 2 ^ 13 := by rw [← pow_add]
      rw [k]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      norm_num; linarith only [hM, ha])
  exact this.mono (by decide) le_rfl

end Mathri.Special.GammaInc
