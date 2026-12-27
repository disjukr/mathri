/-
The arithmetic-geometric iteration of `Mathri.Special.Agm.itIR` (with `g(a, b) = √(ab)`) run in any
rounding mode (`itM`): a step is within `3 + 2^-9` units of `2^-53`, relative, of the exact one, and
`it_okM` is `it_ok` with these errors.
-/
module

public import Mathri.Special.Agm.Loop
public import Mathri.IR.Mode
public import Mathri.F64.Mode
import Mathri.F64.ModeSqrt
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `a/2 + b/2` in the mode. -/
noncomputable def amM (m : Mode) (a b : Binary64) : Binary64 :=
  add64M m (mul64M m a (d64 0x3fe0000000000000)) (mul64M m b (d64 0x3fe0000000000000))

/-- `√(ab)` in the mode. -/
noncomputable def gmM (m : Mode) (a b : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (mul64M m a b) m

/-- `n` steps from `(a, b)`, then the arithmetic mean, in the mode. -/
noncomputable def itM (m : Mode) : ℕ → Binary64 → Binary64 → Binary64
  | 0, a, b => amM m a b
  | n + 1, a, b => itM m n (amM m a b) (gmM m a b)

theorem itIR_evalM (m : Mode) (pool : Nat → Binary32) (n : ℕ) :
    ∀ {Γ : List Ty} (a b : Binary64) (ρ : Env Γ),
      (itIR false n).evalM m pool (.cons b (.cons a ρ)) = itM m n a b := by
  induction n with
  | zero => intro Γ a b ρ; rfl
  | succ n ih =>
    intro Γ a b ρ
    show (itIR false n).evalM m pool (.cons _ (.cons _ _)) = _
    rw [ih]
    rfl

/-- One rounding in any mode of a normal real. -/
theorem near_rm (m : Mode) {z : ℝ} (hz : (2 : ℝ) ^ (-900 : ℤ) ≤ |z|) :
    NearU 2 (Model.roundAt fmt z m) z := by
  have h := roundAtM_relErr m (z := z)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hz)
  unfold NearU
  rw [show u = 1 / 2 ^ 53 by norm_num] at h
  linarith only [h]

/-- The square root halves the error. -/
theorem near_sqrt_half {k a a' : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 16) (h0 : 0 ≤ a') (h : NearU k a a') :
    NearU (k / 2 + 1 / 2 ^ 40) (Real.sqrt a) (Real.sqrt a') := by
  obtain ⟨d, hd, rfl⟩ := (near_iff hk).1 h
  have hd16 : |d| ≤ 16 / 2 ^ 53 := hd.trans (by linarith only [hk'])
  obtain ⟨d1, d2⟩ := abs_le.1 hd16
  have hp : 0 ≤ 1 + d := by
    have : (16 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [d1, this]
  refine (near_iff (by positivity)).2 ⟨Real.sqrt (1 + d) - 1, ?_, by rw [Real.sqrt_mul h0]; ring⟩
  have hs := Real.sqrt_nonneg (1 + d)
  have hq := Real.mul_self_sqrt hp
  have hs1 : 0 < Real.sqrt (1 + d) + 1 := by linarith only [hs]
  have hl : 1 - 1 / 2 ^ 45 ≤ Real.sqrt (1 + d) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (1 - 1 / 2 ^ 45 : ℝ) ^ 2 ≤ 1 - 16 / 2 ^ 53 := by norm_num
    linarith only [this, d1]
  rw [show Real.sqrt (1 + d) - 1 = d / (Real.sqrt (1 + d) + 1) by
    rw [eq_div_iff hs1.ne']; linarith only [hq], abs_div, abs_of_pos hs1, div_le_iff₀ hs1]
  have h1 := mul_le_mul_of_nonneg_left (show 2 - 1 / 2 ^ 45 ≤ Real.sqrt (1 + d) + 1 by linarith only [hl])
    (show 0 ≤ (k / 2 + 1 / 2 ^ 40) / 2 ^ 53 by positivity)
  refine hd.trans (le_trans ?_ h1)
  have h2 : k * (1 / 2 ^ 45) ≤ 16 * (1 / 2 ^ 45) := mul_le_mul_of_nonneg_right hk' (by positivity)
  linarith only [h2]

variable {m : Mode}

private theorem Rng.posM {e e' : ℤ} {a : Binary64} (h : Rng e e' a) : 0 < val a :=
  lt_of_lt_of_le (by positivity) h.2.1

private theorem half_okM {e e' : ℤ} {a : Binary64} (h : Rng e e' a) (he : e ≤ 1000) (he' : e' ≤ 1023) :
    Fin64 (mul64M m a (d64 0x3fe0000000000000)) ∧
      val (mul64M m a (d64 0x3fe0000000000000)) = val a / 2 := by
  obtain ⟨fh, vh⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hp := h.posM
  have h1 : val a ≤ 2 ^ (1023 : ℤ) := h.2.2.trans (zpow_le_zpow_right₀ (by norm_num) he')
  have hr : |val a * val (d64 0x3fe0000000000000)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vh, abs_of_pos (by linarith only [hp])]
    exact le_trans (by linarith only [hp]) h1
  obtain ⟨m', k, hv, hm, hk⟩ := onGrid_val h.1
  have hg : OnGrid (val a / 2) := by
    refine ⟨m', k - 1, by rw [hv, zpow_sub_one₀ (by norm_num)]; ring, hm, ?_⟩
    by_contra hc
    have hk' : k = -1074 := by omega
    have l := h.2.1
    have hm' : (m' : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast (le_abs_self m').trans_lt hm
    rw [hv, hk'] at l
    have h3 := l.trans_lt (mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ)))
    rw [← zpow_add₀ (by norm_num), zpow_lt_zpow_iff_right₀ (by norm_num)] at h3
    omega
  have e2 : val a * val (d64 0x3fe0000000000000) = val a / 2 := by rw [vh]; ring
  have r := mulM_exact m h.1 fh hr (e2 ▸ hg)
  exact ⟨r.1, r.2.trans e2⟩

/-- The arithmetic mean: within `2` units. -/
theorem am_okM {e e' : ℤ} {a b : Binary64} (ha : Rng e e' a) (hb : Rng e e' b) (he : e ≤ 890)
    (he' : e' ≤ 1022) :
    Fin64 (amM m a b) ∧ NearU 2 (val (amM m a b)) ((val a + val b) / 2) := by
  obtain ⟨f1, v1⟩ := half_okM (m := m) ha (by omega) (by omega)
  obtain ⟨f2, v2⟩ := half_okM (m := m) hb (by omega) (by omega)
  have pa := ha.posM
  have pb := hb.posM
  have ub : (2 : ℝ) ^ e' ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have lb : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hs : val (mul64M m a (d64 0x3fe0000000000000)) + val (mul64M m b (d64 0x3fe0000000000000)) =
      (val a + val b) / 2 := by rw [v1, v2]; ring
  have r := addM_spec m f1 f2 (by
    rw [hs, abs_of_pos (by linarith only [pa, pb])]
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1022 : ℤ) ≤ 1023))
    linarith only [ha.2.2, hb.2.2, ub])
  refine ⟨r.1, ?_⟩
  unfold amM
  rw [r.2, hs]
  exact near_rm m (by
    rw [abs_of_pos (by linarith only [pa, pb])]; linarith only [ha.2.1, hb.2.1, lb])

/-- The error of a step, in units of `2^-53`. -/
noncomputable def stepM : ℝ := 3 + 1 / 2 ^ 9

private theorem near_pos {k y z : ℝ} (hk : k ≤ 4) (hz : 0 < z) (h : NearU k y z) :
    z / 2 ≤ y ∧ y ≤ 2 * z := by
  unfold NearU at h
  rw [abs_of_pos hz] at h
  have : k / 2 ^ 53 * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right (by linarith only [hk]) hz.le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith only [h1, h2, this, hz]

theorem gm_okM {e e' : ℤ} {a b : Binary64} (hl : Lim false e e') (ha : Rng e e' a)
    (hb : Rng e e' b) :
    Fin64 (gmM m a b) ∧ NearU stepM (val (gmM m a b)) (Real.sqrt (val a * val b)) := by
  obtain ⟨he0, he0', hl⟩ := hl
  simp only [Bool.false_eq_true, ite_false] at hl
  have pa := ha.posM
  have pb := hb.posM
  have p : (0 : ℝ) < 2 ^ (-e) := by positivity
  have hm : (2 : ℝ) ^ (-880 : ℤ) ≤ val a * val b := by
    refine le_trans ?_ (mul_le_mul ha.2.1 hb.2.1 p.le pa.le)
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hM : val a * val b ≤ 2 ^ (1022 : ℤ) := by
    refine le_trans (mul_le_mul ha.2.2 hb.2.2 pb.le (by positivity)) ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp := mul_pos pa pb
  obtain ⟨f, v⟩ := mulM_spec m ha.1 hb.1 (by
    rw [abs_of_pos hp]; exact hM.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have n1 : NearU 2 (val (mul64M m a b)) (val a * val b) := by
    rw [show val (mul64M m a b) = Model.roundAt fmt (val a * val b) m from v]
    exact near_rm m (by
      rw [abs_of_pos hp]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hm)
  have hv := (near_pos (by norm_num) hp n1).1
  have pv : 0 < val (mul64M m a b) := by linarith only [hv, hp]
  have s := sqrtM_spec m (a := mul64M m a b) f pv.le
  unfold gmM
  refine ⟨s.1, ?_⟩
  have n2 := near_sqrt_half (by norm_num) (by norm_num) hp.le n1
  have n3 : NearU 2 (val (ExecFloat.Binary.sqrt (mul64M m a b) m))
      (Real.sqrt (val (mul64M m a b))) := by
    rw [s.2]
    refine near_rm m ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← zpow_natCast, ← zpow_mul]
    refine le_trans ?_ hv
    rw [show (((-900 : ℤ)) * ((2 : ℕ) : ℤ)) = -1799 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]
    have : (2 : ℝ) ^ (-1799 : ℤ) ≤ 2 ^ (-880 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, hm]
  exact (n2.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3).mono
    (by norm_num [stepM])

/-- **The iteration in any mode**: along `l`, within `(stepM + 2^-10)n + 2 + 2^-9` units and `τ` of the
mean. -/
theorem it_okM {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2 ^ 13) :
    ∀ (l : List ℝ) (R : ℝ) (e e' : ℤ) (a b : Binary64), l.length ≤ 100 → Chain τ l R →
      Lim false (e + l.length) (e' + l.length) → 0 ≤ e → 0 ≤ e' → Rng e e' a → Rng e e' b →
      val a ≤ R * val b → val b ≤ R * val a →
      Fin64 (itM m l.length a b) ∧ |val (itM m l.length a b) - agmR (val a) (val b)| ≤
        (((stepM + 1 / 2 ^ 10) * l.length + (2 + 1 / 2 ^ 9)) / 2 ^ 53 + τ) * agmR (val a) (val b) := by
  have k0 : (2 : ℝ) ≤ stepM := by norm_num [stepM]
  have k4 : stepM ≤ 4 := by norm_num [stepM]
  intro l
  induction l with
  | nil =>
    intro R e e' a b _ hc hl he he' ha hb h1 h2
    have hl' : e ≤ 890 ∧ e' ≤ 1020 := by
      unfold Lim at hl; simp only [List.length_nil, Nat.cast_zero, add_zero] at hl
      split_ifs at hl <;> omega
    obtain ⟨f, n⟩ := am_okM (m := m) ha hb hl'.1 (by omega)
    refine ⟨f, ?_⟩
    have pa := ha.posM
    have pb := hb.posM
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    obtain ⟨r1, -⟩ := ratio_step (δ := 0) (R' := 1 + τ) (a' := (val a + val b) / 2)
      (b' := Real.sqrt (val a * val b)) pa pb hc.1 h1 h2 le_rfl (by norm_num) (by simp) (by simp)
      (by linarith only [hτ]) (by linarith only [hc.2]) (by linarith only [hτ])
    have gm : Real.sqrt (val a * val b) ≤ (val a + val b) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
      have := sq_nonneg (val a - val b); linarith only [this]
    have u1 := agmR_le_max hm.le hg.le
    have u2 := min_le_agmR hm.le hg.le
    rw [agmR_step pa.le pb.le, max_eq_left gm] at u1
    rw [agmR_step pa.le pb.le, min_eq_right gm] at u2
    show |val (amM m a b) - _| ≤ _
    generalize agmR (val a) (val b) = F at u1 u2 ⊢
    have hF : 0 < F := hg.trans_le u2
    have k1 : (val a + val b) / 2 ≤ (1 + τ) * F :=
      r1.trans (mul_le_mul_of_nonneg_left u2 (by linarith only [hτ]))
    unfold NearU at n
    rw [abs_of_pos hm] at n
    rw [List.length_nil, Nat.cast_zero, mul_zero, zero_add]
    have k3 := abs_le.1 n
    have k5 : 2 / 2 ^ 53 * ((val a + val b) / 2) ≤ (2 + 1 / 2 ^ 9) / 2 ^ 53 * F := by
      have : (1 + τ) * F ≤ (1 + 1 / 2 ^ 13) * F :=
        mul_le_mul_of_nonneg_right (by linarith only [hτ1]) hF.le
      linarith only [this, k1, hF]
    rw [abs_le]; constructor
    · have := mul_nonneg hτ hF.le; linarith only [k3.1, k5, u1, this]
    · linarith only [k3.2, k5, k1]
  | cons R' l ih =>
    intro R e e' a b hn hc hl he he' ha hb h1 h2
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hl' : Lim false e e' ∧ e ≤ 890 ∧ e' ≤ 1020 := by
      unfold Lim at hl ⊢; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
      split_ifs at hl ⊢ <;> omega
    obtain ⟨fa, na⟩ := am_okM (m := m) ha hb hl'.2.1 (by omega)
    obtain ⟨fg, ng⟩ := gm_okM (m := m) hl'.1 ha hb
    have pa := ha.posM
    have pb := hb.posM
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    obtain ⟨gl, gu⟩ := gm_bounds ha.2 hb.2
    have ra := step_rng (by norm_num) fa na (e := e) (e' := e') (by linarith only [ha.2.1, hb.2.1])
      (by linarith only [ha.2.2, hb.2.2])
    have rg := step_rng k4 fg ng gl gu
    replace na := na.mono k0
    have na4 := na.mono k4
    have ng4 := ng.mono k4
    unfold NearU at na4 ng4
    rw [abs_of_pos hm] at na4
    rw [abs_of_pos hg] at ng4
    unfold NearU at na ng
    rw [abs_of_pos hm] at na
    rw [abs_of_pos hg] at ng
    obtain ⟨r1, r2⟩ := ratio_step pa pb c1 h1 h2 (by positivity) (by norm_num) na4 ng4
      (le_trans (by norm_num) c3) c2 c3
    have hn' : l.length ≤ 99 := by rw [List.length_cons] at hn; omega
    obtain ⟨f, h⟩ := ih R' (e + 1) (e' + 1) (amM m a b) (gmM m a b) (by omega) c4 (by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
      rw [show e + 1 + (l.length : ℤ) = e + (l.length + 1) by ring,
        show e' + 1 + (l.length : ℤ) = e' + (l.length + 1) by ring]; exact hl)
      (by omega) (by omega) ra rg r1 r2
    refine ⟨f, ?_⟩
    have p := agmR_perturb (δ := stepM / 2 ^ 53) (by positivity) (by linarith only [k4]) na ng
    rw [agmR_step pa.le pb.le] at p
    show |val (itM m l.length (amM m a b) (gmM m a b)) - _| ≤ _
    have hF : 0 ≤ agmR (val a) (val b) := NNReal.coe_nonneg _
    have hn0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hL : (l.length : ℝ) ≤ 99 := by exact_mod_cast hn'
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize agmR (val (amM m a b)) (val (gmM m a b)) = G at h p
    generalize agmR (val a) (val b) = F at p hF ⊢
    generalize (l.length : ℝ) = n at h hL hn0 ⊢
    generalize stepM = κ at h p k0 k4 ⊢
    have hκ : (κ + 1 / 2 ^ 10) * n ≤ 5 * 99 :=
      mul_le_mul (by linarith only [k4]) hL hn0 (by norm_num)
    have hC : ((κ + 1 / 2 ^ 10) * n + (2 + 1 / 2 ^ 9)) / 2 ^ 53 + τ ≤ 1 / 2 ^ 12 := by
      linarith only [hκ, hτ1]
    have hC0 : 0 ≤ ((κ + 1 / 2 ^ 10) * n + (2 + 1 / 2 ^ 9)) / 2 ^ 53 + τ := by positivity
    have hG : G ≤ 2 * F := by
      have := mul_le_mul_of_nonneg_right (show κ / 2 ^ 53 ≤ 1 by linarith only [k4]) hF
      linarith only [(abs_le.1 p).2, this]
    have q1 := mul_le_mul_of_nonneg_left (show G - F ≤ 4 / 2 ^ 53 * F by
      have := mul_le_mul_of_nonneg_right (show κ / 2 ^ 53 ≤ 4 / 2 ^ 53 by linarith only [k4]) hF
      linarith only [(abs_le.1 p).2, this]) hC0
    have q2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 4 / 2 ^ 53 * F by positivity)
    have q3 := abs_sub_le (val (itM m l.length (amM m a b) (gmM m a b))) G F
    linarith only [h, p, q1, q2, q3]

end Mathri.Special.Agm
