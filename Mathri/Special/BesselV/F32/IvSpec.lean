/-
`ivV` rounded once: `I_v` for `v ≥ 0` (`iv_pos`), and for `v < 0`, not an integer (`iv_neg`).
-/
module

public import Mathri.Special.BesselV.F32.Prog
public import Mathri.Special.BesselV.F32.SmallArg
public import Mathri.Special.BesselV.Lim
public import Mathri.Promise.Cond
import Mathri.Special.BesselV.F32.Sn
import Mathri.Special.BesselV.F32.NegSum
import Mathri.Special.BesselV.F32.KvSpec
import Mathri.Special.BesselV.F32.FarSpec
import Mathri.Special.BesselV.SmallLow
import Mathri.Special.BesselV.SmallSpec
import Mathri.Special.F32.RndCond
import Mathri.F64.Exact
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselN.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {a x : Binary64}

/-- **`I_a` for finite arguments**, `x > 0`. -/
theorem ic_pos (fma : Bool) (h : Ar a x) :
    F32.CondClose (rndF (icV fma a x (rV fma a x))) (iV (val a) (val x)) |iD (val a) (val x)| 0 := by
  obtain ⟨f, p0, -, hr, -⟩ := icV_ok fma h
  have a0 := h.a0
  have V0 := iV_pos (by linarith only [a0] : -1 < val a) h.xp
  rcases hr with e | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · refine rnd_cond f (abs_nonneg _) (e.trans ?_)
    change kI (val a) (val x) * _ ≤ _
    rw [abs_of_pos V0, abs_of_nonneg (iD_nonneg a0 h.xp)]
    rcases le_total (157 / 100 * 2 ^ 23) (aR (val a) (val x)) with c | c
    · have k := mul_le_mul_of_nonneg_right (kI_big a0 h.xp c).2 V0.le
      have g := iD_ge a0 h.xp
      have m := mul_le_mul_of_nonneg_right (by linarith only [aR_le' (x := val x) a0, c] :
        1 / 16 * aR (val a) (val x) ≤ √(val x ^ 2 + (val a + 1) ^ 2) - 1) V0.le
      linarith only [k, g, m]
    · have k := mul_le_mul_of_nonneg_right (kI_le a0 h.xp (by linarith only [c])).2 V0.le
      linarith only [k, V0, iD_nonneg a0 h.xp]
  · have : (2 : ℝ) ^ 130 ≤ 2 ^ 300 := p2_le (by norm_num)
    exact cond_big f (abs_nonneg _) (.inl ⟨this.trans h1, this.trans h2⟩)
  · have : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 200 := i2_le (by norm_num)
    exact cond_tiny f (abs_nonneg _) (by rw [abs_of_pos p0]; exact h1.trans this) (by rw [abs_of_pos V0]; exact h2.trans this)

/-- The two are not both large. -/
private theorem prod_le {v x : ℝ} (hv : 0 ≤ v) (hx : 1 / 2 ^ 149 ≤ x) : iV v x * kV v x ≤ 2 ^ 149 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have w := wr_ikD v x0
  have I0 := (iV_pos (by linarith only [hv] : -1 < v) x0).le
  have K0 := (kV_pos v x0).le
  have m1 := mul_nonneg (iD_nonneg hv x0) K0
  have m2 := mul_le_mul_of_nonneg_left (kD_le hv x0) I0
  have r : x ≤ √(x ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg v))
  have P0 := mul_nonneg I0 K0
  have m3 := mul_le_mul_of_nonneg_right (hx.trans r) P0
  have : 1 / 2 ^ 149 * (iV v x * kV v x) ≤ 1 := by linarith only [w, m1, m2, m3]
  rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul] at this

private theorem small {I K : ℝ} (I0 : 0 < I) (h : 2 ^ 300 ≤ K) (p : I * K ≤ 2 ^ 149) : I ≤ 1 / 2 ^ 151 := by
  have := (mul_le_mul_of_nonneg_left h I0.le).trans p
  rw [show (2 : ℝ) ^ 300 = 2 ^ 151 * 2 ^ 149 by rw [← pow_add], ← mul_assoc] at this
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact this) (by positivity : (0 : ℝ) < 2 ^ 149)

private theorem near1 {I I' κ : ℝ} (I0 : 0 < I) (hκ : κ ≤ 2 ^ 101 - 1) (h : I ≤ 1 / 2 ^ 151) (e : |I' - I| ≤ κ * I) : I' ≤ 1 := by
  have a := (abs_le.1 e).2
  have b := mul_le_mul_of_nonneg_right hκ I0.le
  have c := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ 101)
  have : (2 : ℝ) ^ 101 * (1 / 2 ^ 151) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; exact p2_le (by norm_num)
  linarith only [a, b, c, this]

/-- `I_a` is not small for a small `a`. -/
private theorem aE_small (h : Ar a x) (ha : val a < 1 / 2 ^ 20) : -1 / 2 ≤ aE (val a) (val x) := by
  obtain ⟨b1, b2⟩ := aR_bd h
  have a0 := h.a0
  have xp := h.xp
  have q : (val a + 1 / 2 + aR (val a) (val x)) / val x ≤ 2 ^ 280 := by
    rw [div_le_iff₀ xp]
    have := mul_le_mul_of_nonneg_left h.x0 (by positivity : (0 : ℝ) ≤ 2 ^ 280)
    rw [mul_one_div, show (2 : ℝ) ^ 280 = 2 ^ 131 * 2 ^ 149 by rw [← pow_add], mul_div_assoc, div_self (by positivity), mul_one] at this
    rw [show (2 : ℝ) ^ 280 = 2 ^ 131 * 2 ^ 149 by rw [← pow_add]]
    refine le_trans ?_ this
    linarith only [ha, b2]
  have l := Real.log_le_log (div_pos (by linarith only [a0, b1]) xp) q
  rw [Real.log_pow] at l
  push_cast at l
  have m := mul_le_mul_of_nonneg_left (l.trans (by linarith only [Real.log_two_lt_d9] : _ ≤ (256 : ℝ))) a0
  rw [aE]
  linarith only [m, ha, b1]

/-- `K_a` is not small where `I_a` is. -/
private theorem kV_ge (h : Ar a x) (ha : aE (val a) (val x) ≤ 0) : 1 / 2 ^ 75 ≤ kV (val a) (val x) := by
  by_cases hd : 2 ≤ val x ∨ 4 ≤ val a
  · obtain ⟨-, -, -, -, h1, -⟩ := kfV_ok false h hd
    have := Real.one_le_exp (neg_nonneg.2 ha)
    linarith only [h1, this]
  · rw [not_or, not_le, not_le] at hd
    have l := kLow (v := val a) h.xp hd.1.le
    have K0 := kV_pos (val a) h.xp
    have p : (val x / 2) ^ val a ≤ 1 := Real.rpow_le_one (by linarith only [h.xp]) (by linarith only [hd.1]) h.a0
    have g0 : 0 < gK 2 := gK_pos two_pos
    have k := kap_ge 0
    rw [kap, le_div_iff₀ g0] at k
    have g1 : 1 / 2 ^ 70 ≤ gK 2 := by
      have e : 1 / 9 ≤ Real.exp (-2) := by
        rw [Real.exp_neg, ← one_div]
        refine one_div_le_one_div_of_le (Real.exp_pos 2) ?_
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have := Real.exp_one_lt_d9
        exact (mul_le_mul this.le this.le (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      have s1 : 1 / 2 ≤ √(Real.pi / 2) := Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three])
      have s2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
      rw [gK]
      refine le_trans ?_ (mul_le_mul s1 (div_le_div₀ (Real.exp_pos _).le e (by positivity) s2) (by positivity) (by positivity))
      norm_num
    linarith only [l, mul_le_of_le_one_left K0.le p, k, g1]

private theorem ig (h : Ar a x) : (Good (kI (val a) (val x)) (aR (val a) (val x))) ∧ 0 ≤ kI (val a) (val x) := by
  refine ⟨⟨fun c => (kI_le h.a0 h.xp c).2, fun c => (kI_big h.a0 h.xp c).2⟩, ?_⟩
  rcases le_total (157 / 100 * 2 ^ 23) (aR (val a) (val x)) with c | c
  · exact (kI_big h.a0 h.xp c).1
  · exact (kI_le h.a0 h.xp (by linarith only [c])).1

/-- Good errors are not astronomical. -/
private theorem good_le {κ R : ℝ} (g : Good κ R) (hR : R ≤ 2 ^ 129) : κ ≤ 2 ^ 101 - 1 := by
  rcases le_total (157 / 100 * 2 ^ 23) R with c | c
  · linarith only [g.2 c, hR]
  · linarith only [g.1 (by linarith only [c])]

/-- **`I_{-a}` for finite arguments**, `x > 0`, `a < 2^23` not an integer. -/
theorem iv_neg (fma : Bool) (h : Ar a x) (hg : Gr (val a)) (a1 : val a ≤ 2 ^ 23) (hn : ∀ k : ℤ, val a ≠ k) {uv : BitVec 32} (hu : a1F uv a = a) :
    F32.CondClose (rndF (ivV fma uv a x)) (iV (-val a) (val x)) |iD (-val a) (val x)| 0 := by
  have xp := h.xp
  have ap : 0 < val a := h.a0.lt_of_ne' (by simpa using hn 0)
  obtain ⟨n, n1, fr, vr, pr, zr⟩ := near_ok h.fa (abs_le.2 ⟨by linarith only [ap], a1.trans (by norm_num)⟩)
  have hz : ¬ bt (frF a) <<< 1 = 0#64 := fun c => hn n (zr.1 c)
  obtain ⟨fI, I'0, I'1, hI, i1, i2⟩ := icV_ok fma h
  obtain ⟨fK, K'0, K'1, hK⟩ := kvV_ok fma h hg
  have I0 := iV_pos (by linarith only [ap] : -1 < val a) xp
  have K0 := kV_pos (val a) xp
  have pl := prod_le h.a0 h.x0
  obtain ⟨b1, b2⟩ := aR_bd h
  -- the rest `r`
  have r0 : 1 / 2 ^ 150 ≤ |val a - n| ∧ (1 / 2 ^ 20 ≤ val a → 1 / 2 ^ 43 ≤ |val a - n|) := by
    have mid : (∃ m : ℤ, val a = m / 2 ^ 43) → 1 / 2 ^ 43 ≤ |val a - n| := fun ⟨m, hm⟩ => by
      have e : val a - n = ((m - n * 2 ^ 43 : ℤ) : ℝ) / 2 ^ 43 := by rw [hm]; push_cast; ring
      have ne : m - n * 2 ^ 43 ≠ 0 := fun c => hn n (by
        rw [c, Int.cast_zero, zero_div] at e; linarith only [e])
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 43), ← Int.cast_abs]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs ne) (by positivity)
    rcases hg with (c | ⟨c1, c2⟩) | c
    · exact absurd c ap.ne'
    · have : n = 0 := by
        by_contra hc
        have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
        have t := abs_sub_abs_le_abs_sub (n : ℝ) (val a)
        rw [abs_sub_comm, abs_of_pos ap] at t
        linarith only [this, t, n1, c2]
      rw [this, Int.cast_zero, sub_zero, abs_of_pos ap]
      exact ⟨(i2_le (by norm_num)).trans c1, fun c => absurd c (not_le.2 c2)⟩
    · exact ⟨(i2_le (by norm_num)).trans (mid c), fun _ => mid c⟩
  rw [← vr] at r0 n1
  obtain ⟨fs, es, s0, s1⟩ := snF_ok fma fr n1 r0.1
  obtain ⟨f1, v1⟩ := fl_ok (mgF a) fs
  -- the sine
  have eσ := sin_half (val a) n
  rw [← vr] at eσ
  have par : (if ExecFloat.Binary.toNatBits (mgF a) % 2 = 0 then (1 : ℝ) else -1) = if n % 2 = 0 then 1 else -1 := by
    rw [pr]; congr 1; exact propext ⟨fun c => by omega, fun c => by omega⟩
  rw [par] at v1
  have hs : |val (flF (mgF a) (snF fma (frF a))) - 2 / Real.pi * Real.sin (Real.pi * val a)| ≤ 4 / 10 ^ 11 * |2 / Real.pi * Real.sin (Real.pi * val a)| := by
    rw [v1, eσ]
    split_ifs
    · rw [one_mul, one_mul]; exact es
    · rw [neg_one_mul, neg_one_mul, mul_neg, abs_neg, ← neg_sub', abs_neg]; exact es
  have σ0 : |val (frF a)| ≤ |2 / Real.pi * Real.sin (Real.pi * val a)| := by
    have : |Real.sin (Real.pi * val a)| = |Real.sin (Real.pi * val (frF a))| := by
      rw [eσ]; split_ifs
      · rw [one_mul]
      · rw [neg_one_mul, abs_neg]
    rw [abs_mul, this, abs_of_pos (div_pos two_pos Real.pi_pos)]
    have b2 : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith only [Real.pi_lt_four]
    linarith only [mul_le_mul_of_nonneg_right b2 (abs_nonneg (Real.sin (Real.pi * val (frF a)))), s1]
  have σ1 : |2 / Real.pi * Real.sin (Real.pi * val a)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (Real.abs_sin_le_one _)
    rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  have hy : ivV fma uv a x = maM .nearest fma (flF (mgF a) (snF fma (frF a))) (kvV fma a x) (icV fma a x (rV fma a x)) := by
    unfold ivV; simp only [hu]; rw [ite_eq_right hz]
  rw [hy]
  have eN := iV_neg (val a) xp
  set σ := 2 / Real.pi * Real.sin (Real.pi * val a)
  have σ' : |val (flF (mgF a) (snF fma (frF a)))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (flF (mgF a) (snF fma (frF a)))) σ
    linarith only [this, hs, σ1]
  have mX : |val (flF (mgF a) (snF fma (frF a))) * val (kvV fma a x)| ≤ 2 * val (kvV fma a x) := by
    rw [abs_mul, abs_of_pos K'0]; exact mul_le_mul_of_nonneg_right σ' K'0.le
  obtain ⟨fy, ey⟩ := mas_ok fma f1 fK fI (mX.trans (le_trans (mul_le_mul_of_nonneg_left K'1 zero_le_two) (by
    rw [← pow_succ']; exact p2_le (by norm_num)))) (by rw [abs_of_pos I'0]; exact I'1.trans (p2_le (by norm_num)))
  set s' := val (flF (mgF a) (snF fma (frF a)))
  set K' := val (kvV fma a x)
  set I' := val (icV fma a x (rV fma a x))
  set y := maM .nearest fma (flF (mgF a) (snF fma (frF a))) (kvV fma a x) (icV fma a x (rV fma a x))
  obtain ⟨E, hE⟩ : ∃ E, E = val y - (s' * K' + I') := ⟨_, rfl⟩
  rw [← hE] at ey
  have ty := abs_add_le (s' * K') I'
  have eE : |E| ≤ 1 / 2 ^ 51 * (|I'| + |s' * K'|) + 1 / 2 ^ 199 := by linarith only [ey, ty, abs_nonneg I', abs_nonneg (s' * K')]
  have yE : val y = I' + s' * K' + E := by rw [hE]; ring
  have i199 : (1 : ℝ) / 2 ^ 199 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have D0 := abs_nonneg (iD (-val a) (val x))
  obtain ⟨ig, ik⟩ := ig h
  have aI' : |I'| = I' := abs_of_pos I'0
  have p300 : (2 : ℝ) ^ 300 = 2 ^ 170 * 2 ^ 130 := by rw [← pow_add]
  have p301 : (2 : ℝ) ^ 300 = 2 ^ 151 * 2 ^ 149 := by rw [← pow_add]
  have o130 : (1 : ℝ) ≤ 2 ^ 130 := one_le_pow₀ (by norm_num)
  have p149 : (2 : ℝ) ^ 149 = 2 ^ 19 * 2 ^ 130 := by rw [← pow_add]
  have one149 : (1 : ℝ) ≤ 2 ^ 149 := one_le_pow₀ (by norm_num)
  have z151 : (1 : ℝ) / 2 ^ 151 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have t300 : (1 : ℝ) / 2 ^ 300 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have i150 : (1 : ℝ) / 2 ^ 150 = 2 * (1 / 2 ^ 151) := by rw [pow_succ' _ 150]; field_simp
  by_cases bigK : 2 ^ 300 ≤ K' ∧ 2 ^ 300 ≤ kV (val a) (val x)
  · obtain ⟨k1, k2⟩ := bigK
    have I1 := small I0 k2 pl
    have I2 : I' ≤ 1 := by
      rcases hI with e | e | e
      · exact near1 I0 (good_le ig b2) I1 e
      · linarith only [e.2.2, I1, p301, one149, z151]
      · linarith only [e.2.1, t300]
    have σl : 1 / 2 ^ 150 ≤ |σ| := r0.1.trans σ0
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    obtain ⟨e1, e2⟩ := abs_le.1 eE
    rw [aI'] at e1 e2
    have big : ∀ s k : ℝ, 1 / 2 ^ 151 ≤ s → 2 ^ 300 ≤ k → 2 ^ 149 ≤ s * k := fun s k hs hk =>
      le_trans (by rw [p301, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]) (mul_le_mul hs hk (by positivity) (le_trans (by positivity) hs))
    refine cond_big fy D0 ?_
    rw [yE, eN]
    rcases le_total 0 σ with s | s
    · left
      rw [abs_of_nonneg s] at σl h1
      have m1 := big s' K' (by rw [i150] at σl; linarith only [σl, h1]) k1
      have m2 := big σ _ (by rw [i150] at σl; linarith only [σl, s]) k2
      rw [abs_of_nonneg (le_trans (by positivity) m1)] at e1
      exact ⟨by linarith only [m1, e1, I'0, I2, i199, p149, o130], by linarith only [m2, I0, p149, o130]⟩
    · right
      rw [abs_of_nonpos s] at σl h2
      have m1 := big (-s') K' (by rw [i150] at σl; linarith only [σl, h2]) k1
      have m2 := big (-σ) _ (by rw [i150] at σl; linarith only [σl, s]) k2
      rw [neg_mul] at m1 m2
      rw [abs_of_nonpos (by linarith only [m1, one149])] at e2
      exact ⟨by linarith only [m1, e2, I'0, I2, i199, p149, o130], by linarith only [m2, I1, z151, p149, o130, p301, t300, one149]⟩
  by_cases bigI : 2 ^ 300 ≤ I' ∧ 2 ^ 300 ≤ iV (val a) (val x)
  · obtain ⟨k1, k2⟩ := bigI
    have K1 := small K0 k2 (by rw [mul_comm]; exact pl)
    have K2 : K' ≤ 1 := by
      rcases hK with ⟨κ, e, k0, -, k2, k3⟩ | e | e
      · exact near1 K0 (good_le (R := aR (val a) (val x)) ⟨k2 a1, k3⟩ b2) K1 e
      · linarith only [e.2, K1, p301, one149, z151]
      · linarith only [e.2.1, t300]
    obtain ⟨e1, e2⟩ := abs_le.1 eE
    rw [aI'] at e1
    have m1 := (abs_le.1 (mX.trans (mul_le_mul_of_nonneg_left K2 zero_le_two))).1
    have m2 := mul_le_mul σ1 (K1.trans z151) K0.le zero_le_one
    rw [← abs_of_pos K0, ← abs_mul] at m2
    refine cond_big fy D0 (.inl ?_)
    rw [yE, eN]
    exact ⟨by linarith only [k1, e1, m1, mX, K2, i199, p300, o130], by linarith only [k2, (abs_le.1 m2).1, p300, o130]⟩
  have hK2 : (∃ κ, Good κ (aR (val a) (val x)) ∧ 0 ≤ κ ∧ |K' - kV (val a) (val x)| ≤ κ * kV (val a) (val x)) ∨
      (300 ≤ aE (val a) (val x) ∧ |K'| ≤ 1 / 2 ^ 300 ∧ kV (val a) (val x) ≤ 1 / 2 ^ 300) := by
    rcases hK with ⟨κ, e, k0, -, k2, k3⟩ | c | c
    · exact .inl ⟨κ, ⟨k2 a1, k3⟩, k0, e⟩
    · exact absurd c bigK
    · exact .inr ⟨c.1, by rw [abs_of_pos K'0]; exact c.2.1, c.2.2⟩
  have hI2 : |I' - iV (val a) (val x)| ≤ kI (val a) (val x) * iV (val a) (val x) ∨
      (aE (val a) (val x) ≤ -300 ∧ |I'| ≤ 1 / 2 ^ 300 ∧ iV (val a) (val x) ≤ 1 / 2 ^ 300) := by
    rcases hI with e | c | c
    · exact .inl e
    · exact absurd c.2 bigI
    · exact .inr ⟨c.1, by rw [aI']; exact c.2.1, c.2.2⟩
  refine rnd_cond fy D0 ?_
  rw [yE]
  rcases le_total (-1) (aE (val a) (val x)) with c | c
  · have hI3 := hI2.resolve_right fun q => by linarith only [q.1, c]
    have I2 : 1 / 2 ^ 75 ≤ iV (val a) (val x) := by
      have e := Real.exp_le_exp.2 c
      have e1 : 1 / 3 ≤ Real.exp (-1) := le_trans (by norm_num) Real.exp_neg_one_gt_d9.le
      linarith only [i1, e, e1]
    rcases hK2 with ⟨κ, g, k0, e⟩ | q
    · exact sum_I ap a1 xp I2 ig ik hI3 hs (.inl ⟨g, k0, e⟩) eE
    · exact sum_I (κ₂ := 0) ap a1 xp I2 ig ik hI3 hs (.inr q.2) eE
  · have a20 : 1 / 2 ^ 20 ≤ val a := by
      by_contra hc
      linarith only [aE_small h (not_le.1 hc), c]
    obtain ⟨κ, g, k0, e⟩ := hK2.resolve_right fun q => by linarith only [q.1, c]
    exact sum_K (κ₁ := kI (val a) (val x)) ap a1 xp (kV_ge h (by linarith only [c])) ((r0.2 a20).trans σ0) g k0 e hs
      (hI2.imp (fun q => ⟨ig, ik, q⟩) fun q => q.2) eE

end Mathri.Special.BesselV.F32
