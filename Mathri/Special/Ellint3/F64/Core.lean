/-
`X(N, φ)` and `F(φ)` of the binary64 `ellint_3` for `φ` in the first quadrant, from pairs of `sin φ`, `cos φ` and of the parameters
(`core3`, `core3_ok`). `cXI` and `cXM` are the errors of `X` for `N ≤ 0` or `m ≤ N`, and between them, in units of `2^-100`; `cF`
that of `F`.
-/
module

public import Mathri.Special.Ellint3.F64.Half
public import Mathri.Special.Ellint3.F64.End
public import Mathri.Special.F64.EllStart
import Mathri.Special.Ellint3.F64.Zb
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- The parameters in pairs: `N`, `1 - N`, `1 - m`, `m` and `N - m`, the last one a pair of zeros where it is below `2^-200`. -/
structure POk (kp N m : ℝ) (Np P2 qp mp D : Pair) : Prop where
  n0 : N ≠ 0
  hN : N < 1
  N1 : -1 ≤ N
  hNm : N ^ 2 ≤ m
  m1 : m < 1
  wN : Wp kp 7 332 Np N
  wP : Wp kp 7 201 P2 (1 - N)
  wq : Wp kp 7 202 qp (1 - m)
  wm : Wp kp (9 / 8) 82 mp m
  wD : (Wp kp 7 470 D (N - m) ∧ (N = m ∨ 1 / 2 ^ 414 ≤ |N * (1 - N) * (N - m)|) ∧ 1 / 2 ^ 53 ≤ 1 - N) ∨
    (Z64 D.1 ∧ Z64 D.2 ∧ |N * (1 - N) * (N - m)| ≤ 1 / 2 ^ 400)

/-- `N (1 - N) (N - m) sin⁶φ`. -/
def kPr (b : Bool) (Np P2 D s2 : Pair) : Pair := pMul b (pMul b D (pMul b Np P2)) (pMul b (pMul b s2 s2) s2)

/-- `x`, `y`, `z`, `p` at the start. -/
def vPr (b : Bool) (P2 s2 c2 V2 : Pair) : HV := ⟨c2, V2, pAd2 s2 c2, pAd2 c2 (pMul b P2 s2)⟩

variable {N m kp σ : ℝ} {Np P2 qp mp D sn cn s2 c2 : Pair}

/-- `41·2^-64`. -/
noncomputable abbrev εa : ℝ := 41 * 2 ^ 36

theorem sq_ok (b : Bool) (hs : Wp εa (5 / 4) 62 sn √σ) (s0 : 0 < σ) : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 (pMul b sn sn) σ := by
  have := hs.mul b hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => absurd h (by
    have := (Real.sqrt_pos.2 s0).ne'
    tauto))
  rw [Real.mul_self_sqrt s0.le] at this
  exact this.mono (by linarith only []) le_rfl le_rfl

/-- `cos² + (1 - a) sin²`. -/
theorem onem_ok (b : Bool) {a : ℝ} {n : ℕ} {q : Pair} (hs : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 s2 σ) (hc : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 c2 (1 - σ))
    (s0 : 0 < σ) (s1 : 1 / 2 ^ 124 ≤ 1 - σ) (hq : Wp kp 7 n q (1 - a)) (hn : n ≤ 202) (k0 : 0 ≤ kp) (hk : kp ≤ 2 ^ 21) (a1 : a < 1) (a0 : -1 ≤ a) :
    Wp (2 * εa + kp + 2 ^ 17) (9 / 8) 130 (pAd2 c2 (pMul b q s2)) (1 - a * σ) := by
  have s1' : 0 < 1 - σ := lt_of_lt_of_le (by positivity) s1
  have a1' : 0 < 1 - a := sub_pos.2 a1
  have p := hq.mul b hs (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) (fun h => absurd h (by
    rintro (h | h)
    · exact a1'.ne' h
    · exact s0.ne' h))
  have r := (hc.mono (k' := 2 * εa + kp + 2 ^ 16) (n' := 326) (by linarith only [k0]) le_rfl (by norm_num)).ad2 (p.mono (by linarith only []) le_rfl (by omega))
    (by positivity) (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 - σ + (1 - a) * σ = 1 - a * σ by ring] at r
  have t0 : 0 < 1 - a * σ := by have := mul_pos a1' s0; linarith only [this, s1']
  refine (r.size (n' := 130) (.inr ?_) ?_).mono (by linarith only []) le_rfl le_rfl
  · rw [abs_of_pos t0]
    refine le_trans (le_trans (by norm_num) s1) ?_
    have := mul_pos a1' s0; linarith only [this]
  · rw [abs_of_pos t0]
    have := mul_le_mul_of_nonneg_right a0 s0.le
    norm_num; linarith only [this, s1']

/-- `K` and what does not change in the halvings. -/
theorem kPr_ok (b : Bool) (h : POk kp N m Np P2 qp mp D) (hs : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 s2 σ) (s0 : 0 < σ) (s1 : 1 / 2 ^ 124 ≤ 1 - σ) (hk : kp ≤ 2 ^ 21)
    (hZ : 1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 120 ≤ 1 - σ) :
    ∃ n, Cx (2 * εa + 2 ^ 22) (6 * εa + 2 ^ 24) n N m σ (kPr b Np P2 D s2) ∧
      ((1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 53 ≤ 1 - σ) → KT (6 * εa + 2 ^ 24) (9 / 8) 289 (kPr b Np P2 D s2) (N * (1 - N) * (N - m) * (σ * σ * σ)) ∧ n = 60) := by
  have hN := h.hN
  have N1 := h.N1
  have m0 : 0 < m := lt_of_lt_of_le (by have := h.n0; positivity) h.hNm
  have P0 : 0 < 1 - N := sub_pos.2 hN
  have s1' : 0 < 1 - σ := lt_of_lt_of_le (by positivity) s1
  have st : StZ m σ 1 := ⟨m0.le, h.m1.le, s0.le, one_pos, by linarith only [s1'], by have := mul_lt_mul_of_pos_right h.m1 s0; linarith only [this, s1']⟩
  have kr : 2 * εa + 2 ^ 22 ≤ 52 / 10 * 2 ^ 40 ∧ 6 * εa + 2 ^ 24 ≤ 2 ^ 44 := by norm_num
  have mk : ∀ {n : ℕ}, 1 / 2 ^ n ≤ 1 - N * σ → KOk (6 * εa + 2 ^ 24) n (kPr b Np P2 D s2) (N * (1 - N) * (N - m) * (σ * σ * σ)) →
      Cx (2 * εa + 2 ^ 22) (6 * εa + 2 ^ 24) n N m σ (kPr b Np P2 D s2) := fun hp hK =>
    ⟨st, by linarith only [s1'], hN, N1, hp, by norm_num, kr.1, by norm_num, kr.2, hK⟩
  have aN : |N| ≤ 1 := abs_le.2 ⟨N1, hN.le⟩
  have aP : |1 - N| ≤ 2 := by rw [abs_of_pos P0]; linarith only [N1]
  have σ1 : σ ≤ 1 := by linarith only [s1']
  -- `sin⁶φ`
  have s4 := hs.mul b hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => absurd h (by have := s0.ne'; tauto))
  have s6 := s4.mul b hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => absurd h (by have := s0.ne'; simp [this]))
  have s60 : 0 < σ * σ * σ := by positivity
  have s61 : σ * σ * σ ≤ 1 := (mul_le_mul ((mul_le_mul σ1 σ1 s0.le zero_le_one).trans_eq (mul_one 1)) σ1 s0.le zero_le_one).trans_eq (mul_one 1)
  -- `N (1 - N)`
  have a := h.wN.mul b h.wP (by norm_num at hk ⊢; linarith only [hk]) (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun g => absurd g (by have := h.n0; have := P0.ne'; tauto))
  have a1 : |N * (1 - N)| ≤ 2 := by rw [abs_mul]; exact (mul_le_mul aN aP (abs_nonneg _) zero_le_one).trans (by norm_num)
  have a0 : N * (1 - N) ≠ 0 := mul_ne_zero h.n0 P0.ne'
  have a2 : 1 / 2 ^ 334 ≤ |N * (1 - N)| := by
    obtain ⟨-, n1, -⟩ := h.wN.nz h.n0
    obtain ⟨-, n2, -⟩ := h.wP.nz P0.ne'
    rw [abs_of_pos P0] at n2
    rw [abs_mul, abs_of_pos P0]
    rcases le_total |N| (1 / 2) with g | g
    · have := mul_le_mul n1 (by linarith only [(abs_le.1 g).2] : 1 / 2 ≤ 1 - N) (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
    · exact le_trans (by norm_num) (mul_le_mul g n2 (by positivity) (abs_nonneg _))
  have a' := a.size (n' := 334) (.inr a2) (a1.trans (by norm_num))
  have lowN : (1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 53 ≤ 1 - σ) → (1 : ℝ) / 2 ^ 60 ≤ 1 - N * σ := fun dp => by
    rcases le_total N 0 with g | g
    · have := mul_nonneg (neg_nonneg.2 g) s0.le
      exact le_trans (by norm_num) (by linarith only [this] : (1 : ℝ) ≤ 1 - N * σ)
    · have := mul_le_mul_of_nonneg_left σ1 g
      have q := mul_le_mul_of_nonneg_right hN.le s0.le
      refine le_trans (by norm_num) (dp.elim (fun dp => dp.trans ?_) fun dp => dp.trans ?_)
      · linarith only [this]
      · linarith only [q]
  rcases h.wD with ⟨d, dz, dp⟩ | ⟨z1, z2, z3⟩
  · have p60 := lowN (.inl dp)
    have k : KT (6 * εa + 2 ^ 24) (9 / 8) 289 (kPr b Np P2 D s2) (N * (1 - N) * (N - m) * (σ * σ * σ)) := by
      have d1 : |N - m| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [N1, hN, m0, h.m1]
      have nm : |N * (1 - N) * (N - m)| ≤ 4 := (wp_bmul a1 d1).trans (by norm_num)
      have d' := d.size (n' := 415) (dz.imp (fun g => sub_eq_zero.2 g) fun g => by
        rw [abs_mul] at g
        have := mul_le_mul_of_nonneg_right a1 (abs_nonneg (N - m))
        have e : (1 : ℝ) / 2 ^ 415 = 1 / 2 ^ 414 / 2 := by norm_num
        rw [e]; linarith only [this, g]) (d1.trans (by norm_num))
      have c := d'.mul b a' (by norm_num at hk ⊢; linarith only [hk]) (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨d1.trans (by norm_num), a1.trans (by norm_num)⟩)
      rw [mul_comm (N - m)] at c
      have c' := c.size (n' := 414) (dz.imp_left fun g => by rw [sub_eq_zero.2 g, mul_zero]) (nm.trans (by norm_num))
      have r := c'.mul b s6 (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ => ⟨nm.trans (by norm_num), by rw [abs_of_pos s60]; exact s61.trans (by norm_num)⟩)
      have r2 : |N * (1 - N) * (N - m) * (σ * σ * σ)| ≤ 2 ^ 289 := by
        rw [abs_mul, abs_of_pos s60]
        exact (mul_le_mul nm s61 s60.le (by norm_num)).trans (by norm_num)
      exact KT.of_wp (r.mono (by norm_num at hk ⊢; linarith only [hk]) le_rfl le_rfl) (by norm_num) (by norm_num) r2
    exact ⟨60, mk p60 (.inl ⟨k, rfl⟩), fun _ => ⟨k, rfl⟩⟩
  · have a2 := pNrm_z (rMul_z b z1 z2 a' a0 (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num)).1
      (rMul_z b z1 z2 a' a0 (by norm_num at hk ⊢; linarith only [hk]) (by norm_num) (by norm_num)).2
    have a3 := rMul_z b a2.1 a2.2 s6 s60.ne' (by norm_num) (by norm_num) (by norm_num)
    have a4 := pNrm_z a3.1 a3.2
    have q : |N * (1 - N) * (N - m) * (σ * σ * σ)| ≤ 1 / 2 ^ 400 := by
      rw [abs_mul, abs_of_pos s60]
      exact (mul_le_mul z3 s61 s60.le (by positivity)).trans_eq (mul_one _)
    have k : KT (6 * εa + 2 ^ 24) (9 / 8) 289 (kPr b Np P2 D s2) (N * (1 - N) * (N - m) * (σ * σ * σ)) :=
      KT.of_z a4.1 a4.2 (q.trans (by norm_num))
    by_cases dp : 1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 53 ≤ 1 - σ
    · exact ⟨60, mk (lowN dp) (.inl ⟨k, rfl⟩), fun _ => ⟨k, rfl⟩⟩
    · have := mul_lt_mul_of_pos_right hN s0
      exact ⟨120, mk ((hZ.resolve_left fun h => dp (.inl h)).trans (by linarith only [this])) (.inr ⟨a4.1, a4.2, q, by norm_num, le_rfl⟩), fun g => absurd g dp⟩

/-! ## The arms -/

/-- The error of `V` by the signs, and a smaller one where the ten halvings run for sure. -/
def SCl (N m σ S : ℝ) : Prop :=
  (N ≤ 0 ∨ m ≤ N) ∧ S = 2587 / 10000 ∨ (0 ≤ N ∧ N ≤ m) ∧ S = 3759 / 10000 ∨ ((N ≤ 0 ∨ m ≤ N) ∧ 1 - m * σ ≤ 499 / 10000) ∧ S = 2219 / 10000

/-- `V2 = 1 - m sin²φ` chooses the arm. -/
def armF (b : Bool) (W : L64Words) (K s2 V2 : Pair) (v : HV) : HS × Binary64 :=
  if V2.1 < d64 0x3fa999999999999a then (halfH b W K v, wt 10) else halfN b W K s2 v

noncomputable abbrev κ0 : ℝ := 2 * εa + 2 ^ 22
noncomputable abbrev k60 : ℝ := 6 * εa + 2 ^ 24

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {n : ℕ} {K V2 : Pair} {v : HV} {S : ℝ}

theorem armF_ok (h : HOk κ0 (9 / 8) N m σ 1 v) (c : Cx κ0 k60 n N m σ K)
    (hK : (1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 53 ≤ 1 - σ) → KT k60 (9 / 8) 289 K (N * (1 - N) * (N - m) * (σ * σ * σ)) ∧ n = 60) (hNm : N ^ 2 ≤ m)
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (b : Bool) (s0 : 0 < σ) (hs2 : Wp (2 * εa + 2 ^ 15) (9 / 8) 124 s2 σ)
    (hV : Wp κ0 (9 / 8) 130 V2 (1 - m * σ)) (hx : 1 / 2 ^ 124 ≤ 1 - σ)
    (hS : SCl N m σ S) :
    ∃ (i : ℕ) (C sh : ℝ), i ≤ 10 ∧ (armF b W K s2 V2 v).2 = wt i ∧ ArmOk κ0 C sh n N m σ i (armF b W K s2 V2 v).1 ∧ 0 ≤ C ∧ C ≤ 2 ^ 46 - 2 ^ 12 ∧
      0 ≤ sh ∧ sh ≤ 1 / 16 ∧ C + sh * (3 / 2 * κ0 + 415 / 100 * 2 ^ 47) + 2 ^ 37 ≤ S * 2 ^ 47 := by
  have st := c.st
  obtain ⟨f5, v5⟩ : Fin64 (d64 0x3fa999999999999a) ∧ val (d64 0x3fa999999999999a) = 3602879701896397 / 2 ^ 56 := by
    have := of_decodes (w := 0x3fa999999999999a) (q := 3602879701896397 / 2 ^ 56) (by decide +kernel); push_cast at this; exact this
  have q0 : 0 < 1 - m * σ := by have := st.y; exact this
  have a := abs_le.1 (hV.head' (by norm_num) (by norm_num))
  rw [abs_of_pos q0] at a
  have dec := lt_iff hV.fh f5
  unfold armF
  split
  · rcases hS with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨⟨g, -⟩, rfl⟩
    · refine ⟨10, cT κ0 k60 (1721 / 10000), 1 / 100, le_rfl, rfl, halfH_ok h c hI b hx (.inr ⟨g, eZ_le st c.hN hNm (g.elim .inl fun g => .inr (.inl g))⟩) le_rfl
        (fun q => absurd g (by rintro (g | g) <;> linarith only [g, q.1, q.2])) ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩ <;>
      · unfold cT; norm_num
    · refine ⟨10, cL κ0 k60, 1 / 100, le_rfl, rfl, halfH_ok h c hI b hx (.inl g) ?_ (fun _ => le_rfl) ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩ <;>
      · first | unfold cT cL | unfold cL
        norm_num
    · refine ⟨10, cT κ0 k60 (1721 / 10000), 1 / 100, le_rfl, rfl, halfH_ok h c hI b hx (.inr ⟨g, eZ_le st c.hN hNm (g.elim .inl fun g => .inr (.inl g))⟩) le_rfl
        (fun q => absurd g (by rintro (g | g) <;> linarith only [g, q.1, q.2])) ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩ <;>
      · unfold cT; norm_num
  · next hn =>
    have hq : 499 / 10000 ≤ 1 - m * σ := by
      have := not_lt.1 (mt dec.2 hn)
      rw [v5] at this
      linarith only [this, a.2, mul_nonneg st.m0 s0.le, (by norm_num : (3602879701896397 / 2 ^ 56 : ℝ) ≥ 4999 / 100000)]
    have e1 := eZ_le st c.hN hNm (.inr (.inr hq))
    have dp : 1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 53 ≤ 1 - σ := by
      by_contra g
      obtain ⟨g1, g2⟩ := not_or.1 g
      have g1 := not_le.1 g1
      have g2 := not_le.1 g2
      have u : (1 : ℝ) / 2 ^ 53 ≤ 1 / 1000 := by norm_num
      have := mul_nonneg (by linarith only [g1, u] : 0 ≤ N - 999 / 1000) (by linarith only [g1, u] : 0 ≤ N + 999 / 1000)
      have m9 : 0 ≤ m - 998 / 1000 := by linarith only [this, hNm]
      have := mul_nonneg m9 (by linarith only [g2, u] : 0 ≤ σ - 999 / 1000)
      linarith only [this, hq, g2, u, m9]
    rcases hS with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨⟨-, h5⟩, -⟩
    · obtain ⟨i, i5, ew, A⟩ := halfN_ok (C := cT κ0 k60 (1255 / 10000)) h c (hK dp) hI b s0 hs2 (by norm_num) hq (e0_le st c.hN c.N1 hNm g hq) (by norm_num)
        (.inr le_rfl) le_rfl (by unfold cT cS; norm_num) (by unfold cT; norm_num)
      exact ⟨i, _, _, by omega, ew, A, by unfold cT; norm_num, by unfold cT; norm_num, by norm_num, by norm_num, by unfold cT; norm_num⟩
    · obtain ⟨i, i5, ew, A⟩ := halfN_ok (C := cT κ0 k60 (172 / 1000)) h c (hK dp) hI b s0 hs2 (by norm_num) hq e1 (by norm_num)
        (.inl g) le_rfl (by unfold cT cS; norm_num) (by unfold cT; norm_num)
      exact ⟨i, _, _, by omega, ew, A, by unfold cT; norm_num, by unfold cT; norm_num, by norm_num, by norm_num, by unfold cT; norm_num⟩
    · exfalso
      have := not_lt.1 (mt dec.2 hn)
      rw [v5] at this
      linarith only [this, a.2, h5, (by norm_num : (3602879701896397 / 2 ^ 56 : ℝ) ≥ 4999 / 100000)]

/-! ## The two integrals -/

/-- `X(N, φ)` and `F(φ)`. -/
def core3 (b : Bool) (W : L64Words) (sn cn Np P2 qp mp D : Pair) : Pair × Pair :=
  let s2 := pMul b sn sn
  let c2 := pMul b cn cn
  let V2 := pAd2 c2 (pMul b qp s2)
  let a := armF b W (kPr b Np P2 D s2) s2 V2 (vPr b P2 s2 c2 V2)
  let A3 := hA a.1.v
  (pMul b (pMul b Np s2) (pMul b sn (hEnd b s2 mp Np A3 a.2 a.1)), fEnd b sn s2 mp A3 a.2)

theorem core3_ok (h : POk kp N m Np P2 qp mp D) (hk0 : 0 ≤ kp) (hk : kp ≤ 2 ^ 21) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (b : Bool)
    (hs : Wp εa (5 / 4) 62 sn √σ) (hc : Wp εa (5 / 4) 62 cn √(1 - σ)) (s0 : 0 < σ) (hx' : 1 / 2 ^ 124 ≤ 1 - σ) (hZ : 1 / 2 ^ 53 ≤ 1 - N ∨ 1 / 2 ^ 120 ≤ 1 - σ)
    (hS : SCl N m σ S) :
    Wp ((S + 601 / 10000) * 2 ^ 47) (9 / 8) 700 (core3 b W sn cn Np P2 qp mp D).1 (incX N m (Real.arcsin √σ)) ∧
      Wp (773 / 10000 * 2 ^ 47) (9 / 8) 91 (core3 b W sn cn Np P2 qp mp D).2 (incF m (Real.arcsin √σ)) := by
  have s1 : 0 < 1 - σ := lt_of_lt_of_le (by positivity) hx'
  have hs2 := sq_ok b hs s0
  have hc2 := sq_ok b hc s1
  have m0 : 0 ≤ m := (sq_nonneg N).trans h.hNm
  have hkk := hk
  norm_num at hkk
  have hV := onem_ok b hs2 hc2 s0 hx' h.wq le_rfl hk0 hk h.m1 (by linarith only [m0])
  have hP := onem_ok b hs2 hc2 s0 hx' h.wP (by norm_num) hk0 hk h.hN h.N1
  have hz := hs2.ad2 hc2 (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show σ + (1 - σ) = 1 by ring] at hz
  obtain ⟨n, c, hK⟩ := kPr_ok b h hs2 s0 hx' hk hZ
  unfold core3
  extract_lets s2 c2 V2 a A3
  have hV' := hV.mono (k' := κ0) (by norm_num; linarith only [hkk]) le_rfl le_rfl
  have v : HOk κ0 (9 / 8) N m σ 1 (vPr b P2 s2 c2 V2) := ⟨hc2.mono (by norm_num) le_rfl (by norm_num), hV',
    hz.mono (by norm_num) le_rfl (by norm_num), hP.mono (by norm_num; linarith only [hkk]) le_rfl le_rfl⟩
  obtain ⟨i, C, sh, hi, ew, A, C0, C1, sh0, sh1, hC⟩ := armF_ok v c hK h.hNm hI b s0 hs2 hV' hx' hS
  have i1 : (i : ℝ) ≤ 10 := by exact_mod_cast hi
  obtain ⟨fw, vw⟩ := wt_ok hi
  change a.2 = wt i at ew
  rw [← ew] at fw vw
  have hs2' := hs2.mono (k' := 2 ^ 43) (n' := 332) (by norm_num) le_rfl (by norm_num)
  have hm' := h.wm.mono (k' := 2 ^ 43) (n' := 332) (by norm_num; linarith only [hkk]) le_rfl (by norm_num)
  constructor
  · obtain ⟨V, eV, V0, -, wV⟩ := hEnd_ok A.o c b s0 h.hNm hi fw vw A.z hs2' (by norm_num) hm' (h.wN.mono (by norm_num; linarith only [hkk]) le_rfl le_rfl)
      (by norm_num) C1 C0 A.S0 sh0 sh1 A.sh
    have R := Real.sqrt_pos.2 s0
    have n1 := c.n1
    have wV := wV.mono (k' := S * 2 ^ 47) (n' := 159) hC le_rfl (by omega)
    have S1 : S * 2 ^ 47 ≤ 376 / 1000 * 2 ^ 47 := mul_le_mul_of_nonneg_right (by rcases hS with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num) (by positivity)
    have a1 := h.wN.mul b hs2 (by norm_num; linarith only [hkk]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun q => absurd q (by have := h.n0; have := s0.ne'; tauto))
    have a2 := (hs.rmul b wV (by norm_num) (S1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun q => absurd q (by have := R.ne'; have := V0.ne'; tauto))).nrm (by norm_num at S1 ⊢; linarith only [S1]) (by norm_num) (by norm_num)
    have r := (a1.rmul b a2 (by norm_num; linarith only [hkk]) (by norm_num at S1 ⊢; linarith only [S1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun q => absurd q (by rw [not_or]; exact ⟨mul_ne_zero h.n0 s0.ne', mul_ne_zero R.ne' V0.ne'⟩))).nrm (by norm_num at S1 ⊢; linarith only [S1, hkk]) (by norm_num) (by norm_num)
    rw [show N * σ * (√σ * V) = N * (σ * √σ) * V by ring, ← eV] at r
    exact r.mono (by norm_num; linarith only [hkk]) le_rfl (by norm_num)
  · obtain ⟨w, w1, w2⟩ := hA_ok A.o.h c.st hi (by norm_num; linarith only [i1]) (by positivity) (by norm_num; linarith only [i1]) rfl
    have r := fEnd_ok b c.st s0 A.z rfl w1 w2 w (by positivity) (by norm_num; linarith only [i1]) hi hs2' (by norm_num) hm' (hs.mono (n' := 70) le_rfl le_rfl (by norm_num))
      (by norm_num) (by norm_num) fw vw
    exact r.mono (by norm_num; linarith only [i1]) le_rfl le_rfl

end Mathri.Special.Ellint3.F64
