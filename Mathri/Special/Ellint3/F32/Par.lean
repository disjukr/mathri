/-
The parameters of `ellint_3f` from `ν` and `m = k²`: with `n1 = ν - 1` and `u = 1 - ν`,

- `m < ν²` (`far`): `N = m/ν`, `1 - N = (ν - m)/ν` and `N - m = N·u`;
- otherwise: `N = ν`, `1 - N = u` and `N - m = ν - m`.

So `N < 1` and `N² ≤ m` (`par_spec`).
-/
module

public import Mathri.Special.Ellint3.F32.Core
public import Mathri.Special.Ellint3.F32.Tau
public import Mathri.Special.Ellint1.F32.Fn
import Mathri.Special.CompEllint3.F32.Proof
import Mathri.F32.Bits
import Mathri.F32.Dual
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ellint1.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

abbrev one : Binary64 := d64 0x3ff0000000000000

/-- `N`, `1 - N` and `N - m`. -/
def pN (v m : Binary64) : Binary64 := if m < v * v then m * (one / v) else v
def pO (v m : Binary64) : Binary64 := if m < v * v then (v - m) * (one / v) else one - v
def pD (v m : Binary64) : Binary64 := if m < v * v then m * (one / v) * (one - v) else v - m

/-- `N(1 - N)(N - m)·s2³`. -/
def pK (v m s2 : Binary64) : Binary64 := pN v m * pO v m * pD v m * (s2 * s2 * s2)

/-- `N`. -/
noncomputable def nR (ν m : ℝ) : ℝ := if m < ν ^ 2 then m / ν else ν

/-- `ν` and `m`. -/
structure PI (ν m : ℝ) (v mf : Binary64) : Prop where
  fv : Fin64 v
  ev : val v = ν
  esq : Fin64 (v * v) ∧ val (v * v) = ν ^ 2
  fm : Fin64 mf
  em : val mf = m
  m0 : 0 ≤ m
  m1 : m ≤ 1
  ml : m = 0 ∨ 1 / 2 ^ 298 ≤ m
  mh : m = 1 ∨ m ≤ 1 - 1 / 2 ^ 24
  νl : ν = 0 ∨ 1 / 2 ^ 149 ≤ |ν|
  νh : |ν| ≤ 2 ^ 128
  νa : ν < 1 → 1 / 2 ^ 25 ≤ 1 - ν
  νb : 1 < ν → 1 + 1 / 2 ^ 23 ≤ ν
  d0 : ν - m = 0 ∨ 1 / 2 ^ 298 ≤ |ν - m|
  ne : ¬(ν = 1 ∧ m = 1)

theorem one_v : Fin64 one ∧ val one = 1 := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by exact_mod_cast e⟩

/-- The square of a binary32 is exact, and a multiple of `2^-298`. -/
private theorem sq_ex {x : Binary32} (hx : F32.Fin32 x) :
    (Fin64 (extF x * extF x) ∧ val (extF x * extF x) = F32.val x ^ 2) ∧ (∃ a : ℤ, F32.val x ^ 2 = a / 2 ^ 298) ∧ ∃ a : ℤ, F32.val x = a / 2 ^ 298 := by
  obtain ⟨fk, ek⟩ := ext_spec hx
  obtain ⟨a, e, hv, ha, he⟩ := F32.onGrid_val hx
  have b1 := (F32.abs_val_lt x hx).le
  rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at b1
  have b : |val (extF x) * val (extF x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [ek, abs_mul]
    refine (mul_le_mul b1 b1 (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have fm := mul_fin fk fk b
  have ee : (a : ℝ) * 2 ^ e * (a * 2 ^ e) = ((a * a : ℤ) : ℝ) * 2 ^ (e + e) := by rw [zpow_add₀ (by norm_num)]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e = n - 149 := ⟨(e + 149).toNat, by omega⟩
  refine ⟨⟨fm, ?_⟩, ⟨a * a * 2 ^ (2 * n), ?_⟩, ⟨a * 2 ^ (n + 149), ?_⟩⟩
  · rw [mul_exact fm ?_, ek, sq]
    rw [ek, hv, ee]
    refine onGrid_of_int _ _ ?_ (by omega)
    rw [abs_mul]
    exact lt_of_lt_of_le (mul_lt_mul'' ha ha (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  · rw [sq, hv, ee, hn, eq_div_iff (by positivity), show (n : ℤ) - 149 + (n - 149) = ((2 * n : ℕ) : ℤ) - ((298 : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    push_cast; field_simp
  · rw [hv, hn, eq_div_iff (by positivity), show (n : ℤ) - 149 = ((n + 149 : ℕ) : ℤ) - ((298 : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    push_cast; field_simp

private theorem grid_lo {x : ℝ} {a : ℤ} (h : x = a / 2 ^ 298) : x = 0 ∨ 1 / 2 ^ 298 ≤ |x| := by
  rcases eq_or_ne a 0 with q | q
  · left; rw [h, q]; simp
  · right
    rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 298)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs q) (by positivity)

theorem PI.of {k n : Binary32} (hk : F32.Fin32 k) (hn : F32.Fin32 n) (h1 : |F32.val k| ≤ 1) (hne : ¬(F32.val n = 1 ∧ |F32.val k| = 1)) :
    PI (F32.val n) (F32.val k ^ 2) (extF n) (extF k * extF k) := by
  obtain ⟨hm, low⟩ := mm_of hk h1
  obtain ⟨a, b⟩ := CompEllint3.F32.near_one hn
  obtain ⟨-, ⟨g, hg⟩, -⟩ := sq_ex hk
  obtain ⟨s, -, ⟨g', hg'⟩⟩ := sq_ex hn
  have bn := (F32.abs_val_lt n hn).le
  rw [show (128 : ℤ) = ((128 : ℕ) : ℤ) by norm_num, zpow_natCast] at bn
  refine ⟨(ext_spec hn).1, (ext_spec hn).2, s, hm.fm, hm.em, hm.m0, hm.h1, ?_, ?_, ?_, bn, a, b, grid_lo (a := g' - g) (by rw [hg, hg']; push_cast; ring), ?_⟩
  · have := grid_lo hg; rwa [abs_of_nonneg hm.m0] at this
  · rcases h1.lt_or_eq with q | q
    · exact .inr (by linarith only [low q])
    · left; rw [← sq_abs, q]; norm_num
  · refine or_iff_not_imp_left.2 fun q => ?_
    have := F32.min_le_abs_val hn q
    rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by rw [zpow_neg, one_div]; norm_cast] at this
  · rintro ⟨q, q'⟩
    refine hne ⟨q, ?_⟩
    rw [← sq_abs] at q'
    nlinarith only [q', abs_nonneg (F32.val k)]

variable {ν m σ : ℝ} {v mf s2 : Binary64}

theorem PI.lt (h : PI ν m v mf) : mf < v * v ↔ m < ν ^ 2 := by rw [lt_iff h.fm h.esq.1, h.em, h.esq.2]

theorem PI.n1 (h : PI ν m v mf) : Rp 1 130 (v - one) (ν - 1) ∧ Rp 1 130 (one - v) (1 - ν) := by
  have a := abs_le.1 h.νh
  have l : ν - 1 = 0 ∨ 1 / 2 ^ 130 ≤ |ν - 1| := by
    rcases lt_trichotomy ν 1 with q | q | q
    · right; rw [abs_sub_comm, abs_of_pos (by linarith only [q])]; exact le_trans (by norm_num) (h.νa q)
    · left; rw [q, sub_self]
    · right; rw [abs_of_pos (by linarith only [q])]; have := h.νb q; norm_num at this ⊢; linarith only [this]
  have b : |ν - 1| ≤ 2 ^ 130 := by rw [abs_le]; norm_num at a ⊢; constructor <;> linarith only [a.1, a.2]
  exact ⟨Rp.sub_exact h.fv one_v.1 (by rw [h.ev, one_v.2]) l b (by norm_num),
    Rp.sub_exact one_v.1 h.fv (by rw [h.ev, one_v.2]) (by rw [abs_sub_comm 1 ν]; exact l.imp_left fun q => by linarith only [q]) (by rw [abs_sub_comm]; exact b) (by norm_num)⟩

/-- Where `m < ν²`. -/
theorem PI.far (h : PI ν m v mf) (q : m < ν ^ 2) : ν ≠ 0 ∧ 1 / 2 ^ 25 ≤ 1 - m / ν ∧ 1 - m / ν ≤ 2 ∧ (m / ν) ^ 2 ≤ m := by
  have ν0 : ν ≠ 0 := fun e => by rw [e] at q; norm_num at q; exact absurd h.m0 (not_le.2 q)
  have s0 : 0 < ν ^ 2 := by positivity
  have s : (m / ν) ^ 2 ≤ m := by
    rw [div_pow, div_le_iff₀ s0, sq]; exact mul_le_mul_of_nonneg_left q.le h.m0
  have a1 : |m / ν| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by have := h.m1; nlinarith only [s, this])
  refine ⟨ν0, ?_, by linarith only [(abs_le.1 a1).1], s⟩
  rcases lt_or_gt_of_ne ν0 with p | p
  · have := div_nonpos_of_nonneg_of_nonpos h.m0 p.le; norm_num; linarith only [this]
  rcases lt_trichotomy ν 1 with t | t | t
  · have := h.νa t
    have : m / ν ≤ ν := by rw [div_le_iff₀ p]; linarith only [q]
    linarith only [this, ‹1 / 2 ^ 25 ≤ 1 - ν›]
  · rw [t, div_one]
    have := h.mh.resolve_left fun e => h.ne ⟨t, e⟩
    norm_num at this ⊢; linarith only [this]
  · have b := h.νb t
    have : m / ν ≤ 1 / (1 + 1 / 2 ^ 23) := div_le_div₀ zero_le_one h.m1 (by positivity) b
    refine le_trans ?_ (sub_le_sub_left this 1); norm_num

theorem PI.N (h : PI ν m v mf) : nR ν m < 1 ∧ nR ν m ^ 2 ≤ m := by
  unfold nR
  split_ifs with q
  · obtain ⟨-, a, -, b⟩ := h.far q
    exact ⟨by linarith only [a, show (0 : ℝ) < 1 / 2 ^ 25 by positivity], b⟩
  · have q := not_lt.1 q
    refine ⟨lt_of_le_of_ne (by nlinarith only [q, h.m1]) fun e => h.ne ⟨e, ?_⟩, q⟩
    rw [e] at q; exact le_antisymm h.m1 (by linarith only [q])

/-- **The parameters.** -/
theorem PI.par (h : PI ν m v mf) : Rp 3 426 (pN v mf) (nR ν m) ∧ Ap 8 26 (pO v mf) (1 - nR ν m) ∧ Rp 6 460 (pD v mf) (nR ν m - m) := by
  obtain ⟨u1, u⟩ := h.n1
  obtain ⟨N1, N2⟩ := h.N
  have Na : |nR ν m| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by have := h.m1; nlinarith only [N2, this])
  have Na' := abs_le.1 Na
  unfold pN pO pD
  by_cases q : m < ν ^ 2
  · obtain ⟨ν0, a, b, -⟩ := h.far q
    have νl := h.νl.resolve_left ν0
    have νp := abs_pos.2 ν0
    simp only [ite_eq_left (h.lt.2 q)]
    have eN : nR ν m = m / ν := ite_eq_left q
    rw [eN] at N1 N2 Na Na' ⊢
    have iv : Rp 1 149 (one / v) (1 / ν) := by
      refine Rp.div_exact one_v.1 h.fv (by rw [h.ev]; exact ν0) (by rw [h.ev, one_v.2]) (.inr ?_) ?_ (by norm_num) <;> rw [abs_div, abs_one]
      · exact one_div_le_one_div_of_le νp (h.νh.trans (by norm_num))
      · rw [div_le_iff₀ νp]; have := mul_le_mul_of_nonneg_left νl (by positivity : (0 : ℝ) ≤ 2 ^ 149); rwa [mul_one_div_cancel (by positivity)] at this
    have hm : Rp 0 298 mf m := (Ap.exact h.fm h.em h.m0 h.ml (h.m1.trans (one_le_pow₀ (by norm_num)))).rp
    have n1 := hm.mul iv le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)
    rw [mul_one_div] at n1
    have lo : m / ν = 0 ∨ 1 / 2 ^ 426 ≤ |m / ν| := by
      refine h.ml.imp (fun e => by rw [e, zero_div]) fun e => ?_
      rw [abs_div, abs_of_nonneg h.m0, le_div_iff₀ νp]
      refine le_trans ?_ e
      refine (mul_le_mul_of_nonneg_left h.νh (by positivity)).trans (by norm_num)
    have n2 : Rp 3 426 (mf * (one / v)) (m / ν) := (n1.range lo (Na.trans (one_le_pow₀ (by norm_num)))).mono (by norm_num) le_rfl
    refine ⟨n2, ?_, ?_⟩
    · have o : ν - m = ν * (1 - m / ν) := by field_simp
      have op : 0 < 1 - m / ν := lt_of_lt_of_le (by positivity) a
      have d : Rp 1 180 (v - mf) (ν - m) := by
        refine Rp.sub_exact h.fv h.fm (by rw [h.ev, h.em]) (.inr ?_) ?_ (by norm_num) <;> rw [o, abs_mul, abs_of_pos op]
        · exact le_trans (by norm_num) (mul_le_mul νl a (by positivity) (abs_nonneg _))
        · exact (mul_le_mul h.νh b op.le (by positivity)).trans (by norm_num)
      have r := d.mul iv zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
      rw [mul_one_div, show (ν - m) / ν = 1 - m / ν by field_simp] at r
      exact ((r.ap op.le).range (le_trans (by norm_num) a) (b.trans (by norm_num))).mono (by norm_num) le_rfl
    · have r := n2.mul u (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num)
      rw [show m / ν * (1 - ν) = m / ν - m by field_simp] at r
      refine (r.range ?_ ?_).mono (by norm_num) le_rfl
      · rcases lo with e | e
        · left; rw [e]; have : m = 0 := by rcases div_eq_zero_iff.1 e with t | t; exacts [t, absurd t ν0]
          rw [this]; norm_num
        · rcases eq_or_ne ν 1 with t | t
          · left; rw [t]; ring
          · right
            rw [show m / ν - m = m / ν * (1 - ν) by field_simp, abs_mul]
            have : 1 / 2 ^ 25 ≤ |1 - ν| := by
              rcases lt_or_gt_of_ne t with t | t
              · exact (h.νa t).trans (le_abs_self _)
              · rw [abs_sub_comm]; have := h.νb t; refine le_trans ?_ (le_abs_self _); norm_num at this ⊢; linarith only [this]
            exact le_trans (by norm_num) (mul_le_mul e this (by positivity) (abs_nonneg _))
      · refine le_trans (abs_le.2 ⟨?_, ?_⟩) (show (2 : ℝ) ≤ 2 ^ 460 by norm_num) <;> linarith only [Na'.1, Na'.2, h.m0, h.m1]
  · simp only [ite_eq_right (mt h.lt.1 q)]
    have eN : nR ν m = ν := ite_eq_right q
    rw [eN] at N1 N2 Na Na' ⊢
    refine ⟨⟨h.fv, h.νl.imp_right fun e => le_trans (by norm_num) e, Na.trans (one_le_pow₀ (by norm_num)), by rw [h.ev, sub_self, abs_zero]; positivity⟩, ?_, ?_⟩
    · exact ((u.ap (by linarith only [N1])).range (le_trans (by norm_num) (h.νa N1)) (by norm_num; linarith only [Na'.1])).mono (by norm_num) le_rfl
    · refine (Rp.sub_exact h.fv h.fm (by rw [h.ev, h.em]) (h.d0.imp_right fun e => le_trans (by norm_num) e) ?_ (by norm_num : 460 ≤ 1000)).mono (by norm_num) le_rfl
      refine le_trans (abs_le.2 ⟨?_, ?_⟩) (show (2 : ℝ) ≤ 2 ^ 460 by norm_num) <;> linarith only [Na'.1, Na'.2, h.m0, h.m1]

/-- `Ks`. -/
theorem PI.Ks (h : PI ν m v mf) (hs : Ap 2050 128 s2 σ) (σ1 : σ ≤ 1) : KsOK (pK v mf s2) (nR ν m) m σ := by
  obtain ⟨a, b, c⟩ := h.par
  have p1 := a.mul b.rp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p2 := p1.mul c (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q1 := hs.mul hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q2 := q1.mul hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s0 := hs.nn
  obtain ⟨f, e⟩ := p2.mul_tiny q2 ((mul_le_mul (mul_le_mul σ1 σ1 s0 zero_le_one) σ1 s0 (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, e.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) _)⟩

end Mathri.Special.Ellint3.F32
