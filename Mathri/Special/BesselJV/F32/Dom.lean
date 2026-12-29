/-
The arguments of `jyV` (`Aj`), `d = x² - a²` and `m = a²` as computed, within `3.04·2^-53` and `1.01·2^-53` of themselves (`d_ok`, `m_ok`), and what the two
tests say about the exact values (`tsO_tt`, `tsO_ff`, `tsE_tt`, `tsE_ff`): the regions meet the hypotheses of `os_ok`, `ep_ok`, `tr_ok` and `sm_all` without a gap.
-/
module

public import Mathri.Special.BesselJV.F32.Fn
public import Mathri.Special.BesselV.F32.SmallArg
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.F32.Grid
public import Mathri.Special.BesselN.Exp
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a = |v|` and `x > 0`, from binary32. -/
structure Aj (a x : Binary64) : Prop where
  fa : Fin64 a
  fx : Fin64 x
  ga : F32.OnGrid (val a)
  gx : F32.OnGrid (val x)
  a0 : 0 ≤ val a
  a1 : val a ≤ 2 ^ 24
  x0 : 1 / 2 ^ 149 ≤ val x
  x1 : val x ≤ 2 ^ 128

/-- The grid of all binary32. -/
theorem g149 {z : ℝ} (h : F32.OnGrid z) : ∃ m : ℤ, z = m / 2 ^ 149 := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, e = i - 149 := ⟨(e + 149).toNat, by omega⟩
  refine ⟨m * 2 ^ i, ?_⟩
  rw [zpow_sub₀ two_ne_zero, zpow_natCast]; push_cast
  rw [show (2 : ℝ) ^ (149 : ℤ) = 2 ^ 149 by norm_cast]; ring

theorem g23 {z : ℝ} (h : F32.OnGrid z) (h1 : 1 ≤ z) : ∃ m : ℤ, z = m / 2 ^ 23 := by
  obtain ⟨m, hm⟩ := F32.exists_int_of_le h 0 (by rw [abs_of_nonneg (by linarith only [h1])]; simpa using h1)
  exact ⟨m, by rw [hm]; norm_num; ring⟩

private theorem low {z : ℝ} {G : ℕ} {m : ℤ} (h : z = m / 2 ^ G) : z = 0 ∨ 1 / 2 ^ G ≤ |z| := by
  rcases eq_or_ne m 0 with rfl | hm
  · left; rw [h]; simp
  · right
    rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ G)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm

variable {a x : Binary64}

theorem Aj.xp (h : Aj a x) : 0 < val x := lt_of_lt_of_le (by positivity) h.x0

theorem Aj.na (h : Aj a x) : val a = 0 ∨ 1 / 2 ^ 149 ≤ val a := by
  obtain ⟨m, hm⟩ := g149 h.ga
  have := low hm
  rwa [abs_of_nonneg h.a0] at this

theorem Aj.gr (h : Aj a x) : Gr (val a) := by
  rcases lt_or_ge (val a) (1 / 2 ^ 20) with c | c
  · exact .inl (h.na.imp_right fun n => ⟨n, c⟩)
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le h.ga (-20) (by rw [abs_of_nonneg h.a0]; exact le_trans (by norm_num) c)
    exact .inr ⟨n, by rw [hn]; norm_num; ring⟩

/-- `x²/4` is exact. -/
theorem Aj.sy (h : Aj a x) : Fin64 (syF x) ∧ val (syF x) = val x ^ 2 / 4 := by
  obtain ⟨m, e, hv, hm, he⟩ := h.gx
  have x2 := pow_le_pow_left₀ h.xp.le h.x1 2
  rw [← pow_mul] at x2
  have g : ∀ j : ℤ, -1000 ≤ j → OnGrid ((m * m : ℤ) * (2 : ℝ) ^ j) := fun j hj => onGrid_of_int _ _ (by
    rw [abs_mul]; exact (mul_lt_mul'' hm hm (abs_nonneg _) (abs_nonneg _)).trans (by norm_num)) (by omega)
  have e1 : val x * val x = (m * m : ℤ) * (2 : ℝ) ^ (2 * e) := by rw [hv, two_mul, zpow_add₀ two_ne_zero]; push_cast; ring
  have f1 : Fin64 (x * x) := mul_fin h.fx h.fx (by rw [← sq, abs_of_nonneg (sq_nonneg _)]; exact x2.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have v1 : val (x * x) = val x * val x := by rw [mul_val f1, e1]; exact roundAt_of_onGrid (g _ (by omega))
  obtain ⟨fq, vq⟩ : Fin64 (f64w 0x3fd0000000000000) ∧ val (f64w 0x3fd0000000000000) = 1 / 4 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
    exact ⟨f, by rw [f64w, v]; norm_num⟩
  have e2 : val x * val x * (1 / 4) = (m * m : ℤ) * (2 : ℝ) ^ (2 * e - 2) := by rw [e1, zpow_sub₀ two_ne_zero]; norm_num; ring
  have f2 : Fin64 (syF x) := mul_fin f1 fq (by
    rw [v1, vq, ← sq, abs_of_nonneg (by positivity)]
    have : (2 : ℝ) ^ (128 * 2) ≤ 2 ^ (1023 : ℤ) := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [sq_nonneg (val x), x2, this])
  exact ⟨f2, by rw [syF, mul_val f2, v1, vq, e2, roundAt_of_onGrid (g _ (by omega)), ← e2]; ring⟩

theorem m_ok (h : Aj a x) : Fin64 (a * a) ∧ Rl (val (a * a)) (val a ^ 2) (101 / 100) := by
  have := rl_mul h.fa h.fa (Rl.refl _) (Rl.refl _) le_rfl (by norm_num) (by norm_num) (h.na.imp (fun c => by rw [c, mul_zero]) fun c => by
    rw [abs_of_nonneg (by have := h.a0; positivity)]
    exact ⟨le_trans (by norm_num) (mul_le_mul c c (by positivity) h.a0), (mul_le_mul h.a1 h.a1 h.a0 (by positivity)).trans (by norm_num)⟩)
  rw [← sq] at this
  exact ⟨this.1, this.2.mono (by norm_num)⟩

theorem d_ok (h : Aj a x) : Fin64 (s2F x a) ∧ Rl (val (s2F x a)) (val x ^ 2 - val a ^ 2) (304 / 100) ∧
    (val x ^ 2 - val a ^ 2 = 0 ∨ 1 / 2 ^ 298 ≤ |val x ^ 2 - val a ^ 2|) := by
  have x0 := h.xp
  have x1 := h.x1
  have a0 := h.a0
  have a1 := h.a1
  obtain ⟨i, hi⟩ := g149 h.ga
  obtain ⟨j, hj⟩ := g149 h.gx
  have g1 := low (show val x - val a = (j - i : ℤ) / 2 ^ 149 by rw [hi, hj]; push_cast; ring)
  have g2 := low (show val x + val a = (j + i : ℤ) / 2 ^ 149 by rw [hi, hj]; push_cast; ring)
  have p : (2 : ℝ) ^ 24 ≤ 2 ^ 128 := by norm_num
  have p' : (2 : ℝ) ^ 129 = 2 * 2 ^ 128 := by norm_num
  have b1 : |val x - val a| ≤ 2 ^ 129 := by rw [abs_le]; constructor <;> linarith only [x0, x1, a0, a1, p, p']
  have b2 : |val x + val a| ≤ 2 ^ 129 := by rw [abs_le]; constructor <;> linarith only [x0, x1, a0, a1, p, p']
  have q : (2 : ℝ) ^ 129 ≤ 2 ^ (1023 : ℤ) := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f1 : Fin64 (x - a) := sub_fin h.fx h.fa (b1.trans q)
  have f2 : Fin64 (x + a) := add_fin h.fx h.fa (b2.trans q)
  have e1 : Rl (val (x - a)) (val x - val a) (1001 / 1000) := by rw [sub_val f1]; exact rl_rn (g1.imp_right (i2_le (by norm_num)).trans)
  have e2 : Rl (val (x + a)) (val x + val a) (1001 / 1000) := by rw [add_val f2]; exact rl_rn (g2.imp_right (i2_le (by norm_num)).trans)
  have g : (val x - val a) * (val x + val a) = 0 ∨ 1 / 2 ^ 298 ≤ |(val x - val a) * (val x + val a)| := by
    rcases g1 with g1 | g1
    · left; rw [g1, zero_mul]
    rcases g2 with g2 | g2
    · left; rw [g2, mul_zero]
    right; rw [abs_mul]; exact le_trans (by norm_num) (mul_le_mul g1 g2 (by positivity) (abs_nonneg _))
  obtain ⟨f, e⟩ := rl_mul f1 f2 e1 e2 (by norm_num) (by norm_num) (by norm_num) (g.imp_right fun g =>
    ⟨(i2_le (by norm_num)).trans g, by rw [abs_mul]; exact (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)).trans (by norm_num)⟩)
  rw [show val x ^ 2 - val a ^ 2 = (val x - val a) * (val x + val a) by ring]
  exact ⟨f, e.mono (by norm_num), g⟩

/-- `x² - a²` is 0 or not small for `a ≥ 6`. -/
theorem Aj.gap (h : Aj a x) (a6 : 6 ≤ val a) : val x ^ 2 - val a ^ 2 = 0 ∨ 1 / 2 ^ 60 ≤ |val x ^ 2 - val a ^ 2| := by
  have x0 := h.xp
  rcases lt_or_ge (val x) 1 with c | c
  · right
    have := pow_le_pow_left₀ (by norm_num) a6 2
    have := pow_le_pow_left₀ x0.le c.le 2
    rw [abs_of_neg (by linarith)]; norm_num; linarith
  · obtain ⟨i, hi⟩ := g23 h.ga (by linarith only [a6])
    obtain ⟨j, hj⟩ := g23 h.gx c
    refine (low (G := 46) (m := j ^ 2 - i ^ 2) (by rw [hi, hj]; push_cast; ring)).imp_right (i2_le (by norm_num)).trans

private theorem kO : (Fin64 (f64w 0x4040fffcb923a29c) ∧ |val (f64w 0x4040fffcb923a29c) - 339999 / 10000| ≤ 1 / 10 ^ 12) ∧
    (Fin64 (f64w 0x403900068db8bac7) ∧ |val (f64w 0x403900068db8bac7) - 250001 / 10000| ≤ 1 / 10 ^ 12) ∧
    (Fin64 (f64w 0x4010001a36e2eb1c) ∧ |val (f64w 0x4010001a36e2eb1c) - 40001 / 10000| ≤ 1 / 10 ^ 12) ∧ Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x4040fffcb923a29c) (q := 0x10fffcb923a29c / 2 ^ 47) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x403900068db8bac7) (q := 0x1900068db8bac7 / 2 ^ 48) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x4010001a36e2eb1c) (q := 0x10001a36e2eb1c / 2 ^ 50) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  refine ⟨⟨f1, ?_⟩, ⟨f2, ?_⟩, ⟨f3, ?_⟩, f4, ?_⟩
  · rw [f64w, v1, abs_le]; push_cast; norm_num
  · rw [f64w, v2, abs_le]; push_cast; norm_num
  · rw [f64w, v3, abs_le]; push_cast; norm_num
  · rw [f64w, v4]; norm_num

/-- `Rl` with a round constant. -/
private theorem rl9 {v V k : ℝ} (h : Rl v V k) (hk : k ≤ 1024) : |v - V| ≤ 1 / 10 ^ 9 * |V| :=
  le_trans h (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 2 ^ 53)).trans (by norm_num)) (abs_nonneg V))

private theorem cube {e d : Binary64} {D D' : ℝ} (fe : Fin64 e) (fd : Fin64 d) (he : Rl (val e) D' (304 / 100)) (hd : Rl (val d) D (304 / 100)) (hD : |D'| = |D|)
    (h0 : D = 0 ∨ 1 / 2 ^ 298 ≤ |D|) (h1 : |D| ≤ 2 ^ 257) : Fin64 (e * d * d) ∧ |val (e * d * d) - D' * D * D| ≤ 1 / 10 ^ 9 * |D' * D * D| := by
  have p := abs_nonneg D
  have z : D = 0 → D' = 0 := fun h => abs_nonpos_iff.1 (by rw [hD, h, abs_zero])
  obtain ⟨f1, e1⟩ := rl_mul fe fd he hd (by norm_num) (by norm_num) (by norm_num) (h0.imp (fun h => by rw [h, mul_zero]) fun h => by
    rw [abs_mul, hD]
    exact ⟨le_trans (by norm_num) (mul_le_mul h h (by positivity) p), (mul_le_mul h1 h1 p (by positivity)).trans (by norm_num)⟩)
  obtain ⟨f2, e2⟩ := rl_mul f1 fd e1 hd (by norm_num) (by norm_num) (by norm_num) (h0.imp (fun h => by rw [h, mul_zero]) fun h => by
    rw [abs_mul, abs_mul, hD]
    exact ⟨le_trans (by norm_num) (mul_le_mul (mul_le_mul h h (by positivity) p) h (by positivity) (by positivity)),
      (mul_le_mul (mul_le_mul h1 h1 p (by positivity)) h1 p (by positivity)).trans (by norm_num)⟩)
  exact ⟨f2, rl9 e2 (by norm_num)⟩

private theorem lim (h : Aj a x) {c : Binary64} (fc : Fin64 c) (c1 : 1 ≤ val c) (c2 : val c ≤ 40) :
    Fin64 (c * (a * a * (a * a))) ∧ |val (c * (a * a * (a * a))) - val c * val a ^ 4| ≤ 1 / 10 ^ 9 * (val c * val a ^ 4) := by
  obtain ⟨fm, em⟩ := m_ok h
  have s1 : val a ^ 2 * val a ^ 2 = val a ^ 4 := by ring
  have b : val a ^ 4 = 0 ∨ 1 / 2 ^ 596 ≤ val a ^ 4 ∧ val a ^ 4 ≤ 2 ^ 96 := h.na.imp (fun c => by rw [c]; norm_num) fun c =>
    ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) c 4), (pow_le_pow_left₀ h.a0 h.a1 4).trans (by norm_num)⟩
  have a4 : 0 ≤ val a ^ 4 := by positivity
  obtain ⟨f1, e1⟩ := rl_mul fm fm em em (by norm_num) (by norm_num) (by norm_num) (b.imp (fun h => by rw [s1, h]) fun b => by
    rw [s1, abs_of_nonneg a4]; exact ⟨(i2_le (by norm_num)).trans b.1, b.2.trans (p2_le (by norm_num))⟩)
  rw [s1] at e1
  have p : 0 ≤ val c * val a ^ 4 := mul_nonneg (by linarith only [c1]) a4
  obtain ⟨f2, e2⟩ := rl_mul fc f1 (Rl.refl _) e1 le_rfl (by norm_num) (by norm_num) (b.imp (fun h => by rw [h, mul_zero]) fun b => by
    rw [abs_of_nonneg p]
    refine ⟨(i2_le (by norm_num)).trans (b.1.trans (le_mul_of_one_le_left a4 c1)), (mul_le_mul c2 b.2 a4 (by norm_num)).trans (by norm_num)⟩)
  have := rl9 e2 (by norm_num)
  rw [abs_of_nonneg p] at this
  exact ⟨f2, this⟩

private theorem D_le (h : Aj a x) : |val x ^ 2 - val a ^ 2| ≤ 2 ^ 257 := by
  have x2 := pow_le_pow_left₀ h.xp.le h.x1 2
  have a2 := pow_le_pow_left₀ h.a0 h.a1 2
  have p1 := sq_nonneg (val x)
  have p2 := sq_nonneg (val a)
  rw [abs_le]; norm_num at x2 a2 ⊢; constructor <;> linarith only [x2, a2, p1, p2]

/-- **The test of the oscillating region.** -/
theorem tsO_tt (h : Aj a x) (t : tsO (s2F x a) (a * a) = true) :
    339995 / 10000 ≤ val x ^ 2 - val a ^ 2 ∧ 25 * val a ^ 4 ≤ (val x ^ 2 - val a ^ 2) ^ 3 := by
  obtain ⟨fd, ed, g⟩ := d_ok h
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := kO
  obtain ⟨u1, u2⟩ := abs_le.1 v1
  obtain ⟨u3, u4⟩ := abs_le.1 v2
  obtain ⟨f3, e3⟩ := cube fd fd ed ed rfl g (D_le h)
  obtain ⟨f4, e4⟩ := lim h f2 (by linarith only [u3]) (by linarith only [u4])
  have a4 : 0 ≤ val a ^ 4 := by positivity
  have e0 := rl9 ed (by norm_num)
  simp only [tsO, lt_iff fd f1, lt_iff f3 f4] at t
  set D := val x ^ 2 - val a ^ 2
  split_ifs at t with c1 c2
  have D0 : 0 < D := by
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at e0
    linarith only [(abs_le.1 e0).2, not_lt.1 c1, not_lt.1 c, u1]
  rw [abs_of_pos D0] at e0
  rw [abs_of_pos (mul_pos (mul_pos D0 D0) D0)] at e3
  refine ⟨by linarith only [(abs_le.1 e0).2, not_lt.1 c1, u1], ?_⟩
  have m1 := mul_le_mul_of_nonneg_right (show (25 : ℝ) + 9 / 10 ^ 5 ≤ val (f64w 0x403900068db8bac7) by linarith only [u3]) a4
  have D3 : D * D * D = D ^ 3 := by ring
  rw [D3] at e3
  linarith only [(abs_le.1 e3).2, (abs_le.1 e4).1, not_lt.1 c2, m1, a4]

theorem tsO_ff (h : Aj a x) (t : tsO (s2F x a) (a * a) = false) :
    val x ^ 2 - val a ^ 2 ≤ 3399991 / 100000 ∨ (val x ^ 2 - val a ^ 2) ^ 3 ≤ 25001 / 1000 * val a ^ 4 := by
  obtain ⟨fd, ed, g⟩ := d_ok h
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := kO
  obtain ⟨u1, u2⟩ := abs_le.1 v1
  obtain ⟨u3, u4⟩ := abs_le.1 v2
  obtain ⟨f3, e3⟩ := cube fd fd ed ed rfl g (D_le h)
  obtain ⟨f4, e4⟩ := lim h f2 (by linarith only [u3]) (by linarith only [u4])
  have a4 : 0 ≤ val a ^ 4 := by positivity
  have e0 := rl9 ed (by norm_num)
  simp only [tsO, lt_iff fd f1, lt_iff f3 f4] at t
  set D := val x ^ 2 - val a ^ 2
  rcases le_or_gt D 0 with D0 | D0
  · left; linarith only [D0]
  rw [abs_of_pos D0] at e0
  rw [abs_of_pos (mul_pos (mul_pos D0 D0) D0)] at e3
  split_ifs at t with c1 c2
  · left; linarith only [(abs_le.1 e0).1, c1, u2]
  · right
    have m1 := mul_le_mul_of_nonneg_right (show val (f64w 0x403900068db8bac7) ≤ 2500011 / 100000 by linarith only [u4]) a4
    have D3 : D * D * D = D ^ 3 := by ring
    rw [D3] at e3
    linarith only [(abs_le.1 e3).1, (abs_le.1 e4).2, c2, m1, a4]

/-- **The test of the region below the turning point.** -/
theorem tsE_tt (h : Aj a x) (t : tsE (s2F x a) (a * a) = true) : val x < val a ∧ BesselN.gE (val a) (val x) ≤ 499995 / 1000000 := by
  obtain ⟨fd, ed, g⟩ := d_ok h
  obtain ⟨-, -, ⟨f2, v2⟩, f0, v0⟩ := kO
  obtain ⟨u3, u4⟩ := abs_le.1 v2
  obtain ⟨f3, e3⟩ := cube (neg_fin fd) fd (D' := -(val x ^ 2 - val a ^ 2)) (by rw [val_neg fd, Rl, abs_neg, ← neg_sub', abs_neg]; exact ed) ed (abs_neg _) g (D_le h)
  obtain ⟨f4, e4⟩ := lim h f2 (by linarith only [u3]) (by linarith only [u4])
  have a4 : 0 ≤ val a ^ 4 := by positivity
  have e0 := rl9 ed (by norm_num)
  simp only [tsE, lt_iff fd f0, lt_iff f3 f4, v0] at t
  set D := val x ^ 2 - val a ^ 2 with hD
  split_ifs at t with c1 c2
  have D0 : D < 0 := by
    by_contra c
    rw [abs_of_nonneg (not_lt.1 c)] at e0
    linarith only [(abs_le.1 e0).1, c1, not_lt.1 c]
  have xa : val x < val a := by
    by_contra c
    have := pow_le_pow_left₀ h.a0 (not_lt.1 c) 2
    linarith only [this, D0, hD]
  refine ⟨xa, ?_⟩
  have D3 : -D * D * D = (-D) ^ 3 := by ring
  have P : 0 < (-D) ^ 3 := pow_pos (neg_pos.2 D0) 3
  rw [D3, abs_of_pos P] at e3
  have m1 := mul_le_mul_of_nonneg_right (show (400009 : ℝ) / 100000 ≤ val (f64w 0x4010001a36e2eb1c) by linarith only [u3]) a4
  have k : 40000899 / 10000000 * val a ^ 4 ≤ (-D) ^ 3 := by linarith only [(abs_le.1 e3).2, (abs_le.1 e4).1, not_lt.1 c2, m1, a4]
  have R : BesselN.rE (val a) (val x) ^ 2 = -D := by rw [hD, neg_sub]; exact Real.sq_sqrt (by linarith only [hD, D0])
  have R0 : 0 < BesselN.rE (val a) (val x) := Real.sqrt_pos.2 (by linarith only [hD, D0])
  rw [BesselN.gE, div_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  have : (BesselN.rE (val a) (val x) ^ 3) ^ 2 = (-D) ^ 3 := by rw [← R]; ring
  rw [mul_pow, this, show (val a ^ 2) ^ 2 = val a ^ 4 by ring]
  norm_num; linarith only [k, a4]

theorem tsE_ff (h : Aj a x) (t : tsE (s2F x a) (a * a) = false) : -(40004 / 10000) * val a ^ 4 ≤ (val x ^ 2 - val a ^ 2) ^ 3 := by
  obtain ⟨fd, ed, g⟩ := d_ok h
  obtain ⟨-, -, ⟨f2, v2⟩, f0, v0⟩ := kO
  obtain ⟨u3, u4⟩ := abs_le.1 v2
  obtain ⟨f3, e3⟩ := cube (neg_fin fd) fd (D' := -(val x ^ 2 - val a ^ 2)) (by rw [val_neg fd, Rl, abs_neg, ← neg_sub', abs_neg]; exact ed) ed (abs_neg _) g (D_le h)
  obtain ⟨f4, e4⟩ := lim h f2 (by linarith only [u3]) (by linarith only [u4])
  have a4 : 0 ≤ val a ^ 4 := by positivity
  have e0 := rl9 ed (by norm_num)
  simp only [tsE, lt_iff fd f0, lt_iff f3 f4, v0] at t
  set D := val x ^ 2 - val a ^ 2 with hD
  rcases le_or_gt 0 D with D0 | D0
  · have := pow_nonneg D0 3; linarith only [this, a4]
  rw [abs_of_neg D0] at e0
  rw [ite_eq_left (by linarith only [(abs_le.1 e0).2, D0])] at t
  split_ifs at t with c2
  have D3 : -D * D * D = -D ^ 3 := by ring
  have P : D ^ 3 < 0 := by rw [show D ^ 3 = -(-D) ^ 3 by ring]; exact neg_neg_of_pos (pow_pos (neg_pos.2 D0) 3)
  rw [D3, abs_neg, abs_of_neg P] at e3
  have m1 := mul_le_mul_of_nonneg_right (show val (f64w 0x4010001a36e2eb1c) ≤ 400011 / 100000 by linarith only [u4]) a4
  linarith only [(abs_le.1 e3).1, (abs_le.1 e4).2, c2, m1, a4]

/-- What `tsO` leaves for `a < 6`. -/
theorem tsO_small (h : Aj a x) (a6 : val a < 6) (t : tsO (s2F x a) (a * a) = false) : val x ^ 2 - val a ^ 2 ≤ 3399991 / 100000 := by
  rcases tsO_ff h t with c | c
  · linarith only [c]
  · by_contra n
    have n := pow_lt_pow_left₀ (not_le.1 n) (by norm_num) (n := 3) (by norm_num)
    have a4 := pow_le_pow_left₀ h.a0 a6.le 4
    norm_num at n a4; linarith only [n, a4, c]

end Mathri.Special.BesselJV.F32
