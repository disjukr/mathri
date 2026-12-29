/-
The halvings with their sum (`Mathri.Special.Ellint3.F64.Halv`): a state is `x, y, z, p` and `S = ∑ 2^j R(e_j)/d_j` (`aSum`,
`sumX_eq`). A step takes the term by the series of one of the two lengths or by the logarithm (`hsT`, `hsS`, `hsL`). `StOk` is what
holds after `i` steps: the pairs of `x, y, z, p` keep the relative error `κ` they start with, `S` that of its worst term, `C`.
-/
module

public import Mathri.Special.Ellint3.F64.Term
public import Mathri.Special.Ellint3.F64.Log
public import Mathri.Special.Real.EllPCarl
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `x`, `y`, `z`, `p` and the sum. -/
structure HS where
  v : HV
  S : Pair

/-- A step with the first two terms of the series in pairs, of the weight `c`. -/
def hsT (b : Bool) (K : Pair) (c : Binary64) (s : HS) : HS :=
  let r := hRt b s.v.x s.v.y s.v.z s.v.p
  ⟨hMv r.1 s.v, rAdd s.S (pSc (tTay b r.2 (tE b K r.2)) c)⟩

/-- A step with the series in a double. -/
def hsS (b : Bool) (K : Pair) (c : Binary64) (s : HS) : HS :=
  let r := hRt b s.v.x s.v.y s.v.z s.v.p
  ⟨hMv r.1 s.v, rAdd s.S (pSc (tSer b K r.2) c)⟩

/-- A step for every `e`. -/
def hsL (b : Bool) (W : L64Words) (K : Pair) (c : Binary64) (s : HS) : HS :=
  let r := hRt b s.v.x s.v.y s.v.z s.v.p
  let e := tE b K r.2
  let v := hMv r.1 s.v
  ⟨v, rAdd s.S (pSc (if e.1 < d64 0xbfc604189374bc6a then tLog b W s.v.p v.p r.2 e else tTay b r.2 e) c)⟩

variable {z N m σ : ℝ}

/-- A term. -/
noncomputable def aT (N m σ : ℝ) (i : ℕ) : ℝ := 1 / dZ N m σ (zs m σ i) * rcI (eZ N m σ (zs m σ i))

/-- The sum of `n` terms. -/
noncomputable def aSum (N m σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => aSum N m σ n + aT N m σ n * 2 ^ n

theorem sumX_eq (h : StZ m σ 1) (hN : N < 1) : ∀ n, sumX N m σ n = σ * √σ * aSum N m σ n
  | 0 => by simp [sumX, aSum]
  | n + 1 => by
    rw [sumX, aSum, sumX_eq h hN n, term_eq (zs_st h n) hN, aT]; ring

theorem next_ge (h : StZ m σ z) : z ≤ nextZ m σ z ∧ nextZ m σ z ≤ 4 * z := by
  have a := Real.mul_self_sqrt h.z0.le
  have b := Real.sqrt_nonneg (z - σ)
  have c := Real.sqrt_nonneg (z - m * σ)
  have z0 := Real.sqrt_nonneg z
  have b' := Real.sqrt_le_sqrt (show z - σ ≤ z by linarith only [h.s0])
  have c' := Real.sqrt_le_sqrt (show z - m * σ ≤ z by linarith only [mul_nonneg h.m0 h.s0])
  unfold nextZ
  constructor
  · have := mul_nonneg z0 b
    have := mul_nonneg z0 c
    have := mul_nonneg b c
    nlinarith only [a, ‹0 ≤ √z * √(z - σ)›, ‹0 ≤ √z * √(z - m * σ)›, this]
  · have := mul_le_mul (add_le_add_right b' √z) (add_le_add_right c' √z) (by positivity) (by positivity)
    linarith only [this, a]

theorem zs_ge (h : StZ m σ 1) : ∀ i, 1 ≤ zs m σ i ∧ zs m σ i ≤ 4 ^ i
  | 0 => by simp [zs]
  | i + 1 => by
    have a := zs_ge h i
    have b := next_ge (zs_st h i)
    rw [pow_succ]
    exact ⟨a.1.trans b.1, b.2.trans (by linarith only [a.2])⟩

/-- The size of `1/d`. -/
theorem dZ_size {n : ℕ} (h : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) (hp : 1 / 2 ^ n ≤ 1 - N * σ) (hn : 40 ≤ n) {i : ℕ} (hi : i ≤ 10) :
    1 / 2 ^ n ≤ 1 / dZ N m σ (zs m σ i) ∧ 1 / dZ N m σ (zs m σ i) ≤ 2 ^ n := by
  obtain ⟨z1, z2⟩ := zs_ge h i
  have st := zs_st h i
  have d0 := dZ_pos st hN
  generalize zs m σ i = z at *
  have z3 : z ≤ 2 ^ 20 := z2.trans ((pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num))
  have p0 := st.p hN
  have pp := Real.mul_self_sqrt p0.le
  have P0 := Real.sqrt_pos.2 p0
  have Z1 := Real.one_le_sqrt.2 z1
  have X0 := Real.sqrt_nonneg (z - σ)
  have Y0 := Real.sqrt_nonneg (z - m * σ)
  have s0 := st.s0
  constructor
  · refine one_div_le_one_div_of_le d0 ?_
    have one : ∀ {a : ℝ}, a ≤ 2 ^ 21 → √a ≤ 2 ^ 11 := fun ha => Real.sqrt_le_iff.2 ⟨by norm_num, ha.trans (by norm_num)⟩
    have hb : (2 : ℝ) ^ 20 + 1 ≤ 2 ^ 21 := by norm_num
    have a1 := one (show z - N * σ ≤ 2 ^ 21 by
      have := mul_le_mul_of_nonneg_right N1 s0
      linarith only [this, z3, h.x, hb])
    have a2 := one (show z - σ ≤ 2 ^ 21 by linarith only [z3, hb, s0])
    have a3 := one (show z - m * σ ≤ 2 ^ 21 by linarith only [z3, hb, mul_nonneg h.m0 s0])
    have a4 := one (show z ≤ 2 ^ 21 by linarith only [z3, hb])
    have : dZ N m σ z ≤ (2 ^ 11 + 2 ^ 11) * (2 ^ 11 + 2 ^ 11) * (2 ^ 11 + 2 ^ 11) := by
      unfold dZ
      gcongr
    exact this.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn))
  · rw [div_le_iff₀ d0]
    have a : 1 / 2 ^ n ≤ dZ N m σ z := by
      have q : z - N * σ ≤ dZ N m σ z := by
        unfold dZ
        have a1 : √(z - N * σ) * √(z - N * σ) ≤ (√(z - N * σ) + √(z - σ)) * (√(z - N * σ) + √(z - m * σ)) :=
          mul_le_mul (by linarith only [X0]) (by linarith only [Y0]) P0.le (by positivity)
        have := mul_le_mul a1 (show 1 ≤ √(z - N * σ) + √z by linarith only [P0, Z1]) zero_le_one (by positivity)
        linarith only [this, pp]
      linarith only [q, hp, z1]
    have := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 2 ^ n)
    rwa [mul_one_div, div_self (by positivity)] at this

/-- `K = N(1 - N)(N - m)σ³`: a pair, or 0 for the least `1 - Nσ`. -/
def KOk (kK : ℝ) (n : ℕ) (K : Pair) (κ : ℝ) : Prop :=
  KT kK (9 / 8) 289 K κ ∧ n = 60 ∨ Z64 K.1 ∧ Z64 K.2 ∧ |κ| ≤ 1 / 2 ^ 400 ∧ 40 ≤ n ∧ n ≤ 120

/-- What does not change in the halvings. -/
structure Cx (κ kK : ℝ) (n : ℕ) (N m σ : ℝ) (K : Pair) : Prop where
  st : StZ m σ 1
  sx : σ < 1
  hN : N < 1
  N1 : -1 ≤ N
  hp : 1 / 2 ^ n ≤ 1 - N * σ
  k0 : 0 ≤ κ
  hk : κ ≤ 52 / 10 * 2 ^ 40
  j0 : 0 ≤ kK
  hj : kK ≤ 2 ^ 44
  hK : KOk kK n K (N * (1 - N) * (N - m) * (σ * σ * σ))

/-- **After `i` steps.** -/
structure StOk (κ C : ℝ) (n : ℕ) (N m σ : ℝ) (i : ℕ) (s : HS) : Prop where
  h : HOk (κ + i * 2 ^ 19) (9 / 8 + 12 * i) N m σ (zs m σ i) s.v
  S : Wp (C + 2 ^ 8 * i) (12 + 2 * i) (n + 27 + i) s.S (aSum N m σ i)

/-- What the roots give. -/
structure IdOk (κ kK : ℝ) (n : ℕ) (N m σ : ℝ) (i : ℕ) (b : Bool) (K : Pair) (s : HS) (r : Pair × Pair) : Prop where
  rt : RtOk (κ + i * 2 ^ 19) (9 / 8 + 12 * i) N m σ (zs m σ i) r
  I0 : 0 < 1 / dZ N m σ (zs m σ i)
  hi : Wp (3 / 2 * κ + 2 ^ 24) (9 / 8) n r.2 (1 / dZ N m σ (zs m σ i))
  he : KT (kK + 3 * κ + 2 ^ 26) (9 / 8) 158 (tE b K r.2) (eZ N m σ (zs m σ i))
  hv : HOk (κ + (i + 1 : ℕ) * 2 ^ 19) (9 / 8 + 12 * (i + 1 : ℕ)) N m σ (zs m σ (i + 1)) (hMv r.1 s.v)

variable {κ kK C : ℝ} {n i : ℕ} {K : Pair} {s : HS} {b : Bool}

theorem Cx.x (c : Cx κ kK n N m σ K) : ∀ i, σ < zs m σ i
  | 0 => c.sx
  | i + 1 => zs_lt c.st i

theorem Cx.n1 (c : Cx κ kK n N m σ K) : 40 ≤ n ∧ n ≤ 120 := by
  rcases c.hK with ⟨-, h⟩ | ⟨-, -, -, h⟩ <;> omega

/-- `x, y, z, p` and what a step makes of them. -/
theorem StOk.id (o : StOk κ C n N m σ i s) (c : Cx κ kK n N m σ K) (b : Bool) (hi : i ≤ 10) : IdOk κ kK n N m σ i b K s (hRt b s.v.x s.v.y s.v.z s.v.p) := by
  have st := zs_st c.st i
  have sx := c.x i
  have i1 : (i : ℝ) ≤ 10 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := by positivity
  have hk := c.hk
  have hj := c.hj
  have k0 := c.k0
  norm_num at hk hj
  have r := o.h.roots b st sx c.hN (by norm_num; linarith only [hk, i1]) (by positivity) (by norm_num; linarith only [i1])
  have d0 := dZ_pos st c.hN
  have I0 : 0 < 1 / dZ N m σ (zs m σ i) := by positivity
  obtain ⟨z1, z2⟩ := dZ_size c.st c.hN c.N1 c.hp c.n1.1 hi
  have hid : Wp (3 / 2 * κ + 2 ^ 24) (9 / 8) n (hRt b s.v.x s.v.y s.v.z s.v.p).2 (1 / dZ N m σ (zs m σ i)) :=
    (r.hd.size (.inr (by rw [abs_of_pos I0]; exact z1)) (by rw [abs_of_pos I0]; exact z2)).mono (by norm_num; linarith only [i1]) le_rfl le_rfl
  refine ⟨r, I0, hid, ?_, ?_⟩
  · have ee : eZ N m σ (zs m σ i) = N * (1 - N) * (N - m) * (σ * σ * σ) * (1 / dZ N m σ (zs m σ i)) * (1 / dZ N m σ (zs m σ i)) := by unfold eZ; ring
    rcases c.hK with ⟨hK, rfl⟩ | ⟨h1, h2, h3, -, h4⟩
    · have := tE_ok b hid I0 (by norm_num; linarith only [hk]) hK (by positivity) (by norm_num; linarith only [hk, hj]) (by rw [← ee]; exact eZ_abs st c.hN)
      rw [← ee] at this
      exact this.mono (by norm_num; linarith only []) le_rfl
    · refine (tE_z b (by omega) hid I0 (by norm_num; linarith only [hk]) h1 h2 ?_).mono (by linarith only [c.j0, k0]) le_rfl
      have z3 : 1 / dZ N m σ (zs m σ i) ≤ 2 ^ 120 := z2.trans (pow_le_pow_right₀ (by norm_num) h4)
      rw [ee, abs_mul, abs_mul, abs_of_pos I0]
      calc _ ≤ 1 / 2 ^ 400 * 2 ^ 120 * 2 ^ 120 :=
          mul_le_mul (mul_le_mul h3 z3 I0.le (by positivity)) z3 I0.le (by positivity)
        _ ≤ _ := by norm_num
  · have hz : nextZ m σ (zs m σ i) ≤ 2 ^ 100 := ((zs_ge c.st (i + 1)).2.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hi))).trans (by norm_num)
    have := o.h.next r st sx c.hN c.N1 c.st.x (by norm_num; linarith only [hk, i1]) (by positivity) (by norm_num; linarith only [i1]) hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact this.hx.mono (by push_cast; linarith only []) (by push_cast; linarith only []) le_rfl
    · exact this.hy.mono (by push_cast; linarith only []) (by push_cast; linarith only []) le_rfl
    · exact this.hz.mono (by push_cast; linarith only []) (by push_cast; linarith only []) le_rfl
    · exact this.hp.mono (by push_cast; linarith only []) (by push_cast; linarith only []) le_rfl

/-- The sum. -/
theorem StOk.add {t : Pair} {w : Binary64} {l : ℝ} {v : HV} (o : StOk κ C n N m σ i s) (hv : HOk (κ + (i + 1 : ℕ) * 2 ^ 19) (9 / 8 + 12 * (i + 1 : ℕ)) N m σ (zs m σ (i + 1)) v)
    (ht : Wp C l (n + 16) t (aT N m σ i)) (hl : l ≤ 12) (fw : Fin64 w) (hw : val w = 2 ^ i) (hC : C ≤ 2 ^ 46) (hi : i ≤ 10) (hn : n ≤ 120) (t0 : 0 ≤ aT N m σ i) (S0 : 0 ≤ aSum N m σ i) :
    StOk κ C n N m σ (i + 1) ⟨v, rAdd s.S (pSc t w)⟩ := by
  have i1 : (i : ℝ) ≤ 10 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := by positivity
  norm_num at hC
  have a := ht.sc fw hw (by norm_num; linarith only [hC]) (by norm_num; linarith only [hl]) (by omega)
  refine ⟨hv, ?_⟩
  exact (o.S.radd (a.mono (k' := C + 2 ^ 8 * i) (l' := 12 + 2 * i) (n' := n + 27 + i) (by linarith only [i0]) (by linarith only [hl, i0]) (by omega))
    (mul_nonneg S0 (by positivity)) (by norm_num; linarith only [hC, i1]) (by norm_num; linarith only [i1]) (by positivity) (by omega)).mono
    (by push_cast; linarith only []) (by push_cast; linarith only []) (by omega)

/-! ## The three steps -/

/-- The error of a term with the first two terms of the series in pairs, for `|e| ≤ E`. -/
noncomputable def cT (κ kK E : ℝ) : ℝ := 3 / 2 * κ + 36 / 100 * ((kK + 3 * κ) * E) + 7 / 2 * 2 ^ 47 * (E * E) + 2 ^ 33

/-- With the series in a double. -/
noncomputable def cS (κ : ℝ) : ℝ := 102 / 100 * (3 / 2 * κ) + 53 / 1000 * 2 ^ 47 + 2 ^ 33

/-- With the logarithm. -/
noncomputable def cL (κ kK : ℝ) : ℝ := 3 / 2 * κ + (1 + 1 / 2 ^ 30) * ((kK + 3 * κ) / 2 + 3 * κ * (100 / 88)) + 2 ^ 41 + 2 ^ 36

/-- The first term's `e` is the largest. -/
theorem Cx.e_le (c : Cx κ kK n N m σ K) (i : ℕ) : |eZ N m σ (zs m σ i)| ≤ |eZ N m σ 1| := by
  have := eZ_mono (N := N) c.st c.hN (zs_ge c.st i).1
  exact this

theorem aT_nn (c : Cx κ kK n N m σ K) (h : |eZ N m σ 1| ≤ 1722 / 10000) (i : ℕ) : 0 ≤ aT N m σ i :=
  mul_nonneg (one_div_nonneg.2 (dZ_pos (zs_st c.st i) c.hN).le) (by linarith only [(rcI_size ((c.e_le i).trans h)).1])

theorem hsT_ok (o : StOk κ C n N m σ i s) (c : Cx κ kK n N m σ K) (b : Bool) (hi : i ≤ 9) {w : Binary64} (fw : Fin64 w) (hw : val w = 2 ^ i) {E : ℝ}
    (hE : |eZ N m σ (zs m σ i)| ≤ E) (E1 : E ≤ 1722 / 10000) (hC : cT κ kK E ≤ C) (C1 : C ≤ 2 ^ 46) (S0 : 0 ≤ aSum N m σ i) :
    StOk κ C n N m σ (i + 1) (hsT b K w s) := by
  have d := o.id c b (by omega)
  have hk := c.hk
  have hj := c.hj
  have k0 := c.k0
  have j0 := c.j0
  have n1 := c.n1
  norm_num at hk hj
  have E0 := (abs_nonneg _).trans hE
  have t := tTay_ok b (n1.2.trans (by norm_num)) d.hi d.I0 (by norm_num; linarith only [hk]) d.he (by positivity) (by norm_num; linarith only [hk, hj]) (hE.trans E1)
  refine o.add d.hv (t.mono (l' := 5) (n' := n + 16) ?_ le_rfl (by omega)) (by norm_num) fw hw C1 (by omega) n1.2
    (mul_nonneg d.I0.le (by linarith only [(rcI_size (hE.trans E1)).1])) S0
  refine le_trans ?_ hC
  have a := mul_le_mul_of_nonneg_left hE (show 0 ≤ kK + 3 * κ + 2 ^ 26 by positivity)
  have b := mul_le_mul hE hE (abs_nonneg _) E0
  unfold cT
  generalize |eZ N m σ (zs m σ i)| = A at *
  norm_num at a ⊢
  linarith only [a, b, E1]

theorem hsS_ok (o : StOk κ C n N m σ i s) (c : Cx κ kK n N m σ K) (hK : KT kK (9 / 8) 289 K (N * (1 - N) * (N - m) * (σ * σ * σ)) ∧ n = 60) (b : Bool) (hi : i ≤ 9)
    {w : Binary64} (fw : Fin64 w) (hw : val w = 2 ^ i)
    (hE : |eZ N m σ (zs m σ i)| ≤ 1 / 100) (hC : cS κ ≤ C) (C1 : C ≤ 2 ^ 46) (S0 : 0 ≤ aSum N m σ i) :
    StOk κ C n N m σ (i + 1) (hsS b K w s) := by
  have d := o.id c b (by omega)
  have hk := c.hk
  have hj := c.hj
  have k0 := c.k0
  obtain ⟨hK, rfl⟩ := hK
  norm_num at hk hj
  have ee : eZ N m σ (zs m σ i) = N * (1 - N) * (N - m) * (σ * σ * σ) * (1 / dZ N m σ (zs m σ i)) * (1 / dZ N m σ (zs m σ i)) := by unfold eZ; ring
  have t := tSer_ok b d.hi d.I0 (by positivity) (by norm_num; linarith only [hk]) hK c.j0 (by norm_num; linarith only [hj]) (by rw [← ee]; exact hE)
  rw [← ee] at t
  refine o.add d.hv (t.mono (l' := 5) (n' := 60 + 16) ?_ (by norm_num) (by omega)) (by norm_num) fw hw C1 (by omega) (by norm_num)
    (mul_nonneg d.I0.le (by linarith only [(rcI_size (hE.trans (by norm_num))).1])) S0
  refine le_trans ?_ hC
  unfold cS
  norm_num
  linarith only [hE, k0]

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

theorem rcI_nn {e : ℝ} (h : -1 ≤ e) : 0 ≤ rcI e := by
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu => inv_nonneg.2 ?_
  have a := pow_le_one₀ hu.1 hu.2 (n := 2)
  have := mul_le_mul_of_nonneg_right h (sq_nonneg u)
  linarith only [this, a]

/-- A step for every `e` above the pole. -/
theorem hsL_ok (o : StOk κ C n N m σ i s) (c : Cx κ kK n N m σ K) (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hi : i ≤ 9) {w : Binary64}
    (fw : Fin64 w) (hw : val w = 2 ^ i) {E : ℝ} (hE : -(172 / 1000 + 1 / 2 ^ 50) ≤ eZ N m σ (zs m σ i) → |eZ N m σ (zs m σ i)| ≤ E) (E1 : E ≤ 1722 / 10000)
    (hC : cT κ kK E ≤ C)
    (hL : eZ N m σ (zs m σ i) < -(1719 / 10000) → cL κ kK ≤ C) (C1 : C ≤ 2 ^ 46) (S0 : 0 ≤ aSum N m σ i) :
    StOk κ C n N m σ (i + 1) (hsL b W K w s) ∧ 0 ≤ aT N m σ i := by
  have d := o.id c b (by omega)
  have hk := c.hk
  have hj := c.hj
  have k0 := c.k0
  have j0 := c.j0
  have n1 := c.n1
  have ea := eZ_abs (N := N) (zs_st c.st i) c.hN
  have one := eZ_one (N := N) (zs_st c.st i) c.hN
  norm_num at hk hj
  obtain ⟨fc, vc⟩ : Fin64 (d64 0xbfc604189374bc6a) ∧ val (d64 0xbfc604189374bc6a) = (-3098476543630901 / 2 ^ 54) := by
    have := of_decodes (w := 0xbfc604189374bc6a) (q := (-3098476543630901 / 2 ^ 54)) (by decide +kernel); push_cast at this; exact this
  have hd := (d.he.near (by positivity) (by norm_num)).2.2
  have hd : |val (tE b K (hRt b s.v.x s.v.y s.v.z s.v.p).2).1 - eZ N m σ (zs m σ i)| ≤ 1 / 2 ^ 52 := by
    have t := mul_le_mul_of_nonneg_left ea (show 0 ≤ 9 / 8 / 2 ^ 53 + (kK + 3 * κ + 2 ^ 26) / 2 ^ 100 by positivity)
    have u : 9 / 8 / 2 ^ 53 + (kK + 3 * κ + 2 ^ 26) / 2 ^ 100 ≤ 3 / 2 / 2 ^ 53 := by
      have : (kK + 3 * κ + 2 ^ 26) / 2 ^ 100 ≤ 3 / 8 / 2 ^ 53 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith only [hk, hj]
      linarith only [this]
    have v : (3 : ℝ) / 2 ^ 158 ≤ 1 / 4 / 2 ^ 53 := by norm_num
    norm_num at t u v hd ⊢
    linarith only [t, u, v, hd]
  have hd := abs_le.1 hd
  have dec := lt_iff d.he.fin.1 fc
  unfold hsL
  simp only
  set p := hRt b s.v.x s.v.y s.v.z s.v.p with hp
  set e := eZ N m σ (zs m σ i) with he
  have sN : (0 : ℝ) < 1 / 2 ^ 50 := by positivity
  split
  next h =>
    have h := dec.1 h
    rw [vc] at h
    have e1 : e ≤ -1719 / 10000 := by
      have : ((-3098476543630901 / 2 ^ 54) : ℝ) ≤ -17199 / 100000 := by norm_num
      have w : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100000 := by norm_num
      linarith only [hd.1, h, this, w]
    have i1 : (i : ℝ) ≤ 9 := by exact_mod_cast hi
    have P0 := (zs_st c.st i).p c.hN
    have P1 := (zs_st c.st (i + 1)).p c.hN
    have g := tLog_ok b hI o.h.hp d.hv.hp d.hi d.he P0 P1 d.I0 one e1 (by omega) (by positivity) (by norm_num; linarith only [hk, i1]) (by positivity)
      (by norm_num; linarith only [i1]) (by positivity) (by push_cast; norm_num; linarith only [hk, i1]) (by positivity) (by push_cast; norm_num; linarith only [i1])
      (by positivity) (by norm_num; linarith only [hk]) (by positivity) (by norm_num; linarith only [hk, hj])
    have t0 : 0 ≤ aT N m σ i := mul_nonneg d.I0.le (rcI_nn (abs_le.1 ea).1)
    refine ⟨o.add d.hv (g.mono ?_ le_rfl le_rfl) le_rfl fw hw C1 (by omega) n1.2 t0 S0, t0⟩
    refine le_trans ?_ (hL (by linarith only [e1, he, (by norm_num : (0 : ℝ) < 1 / 100000), hd.1, h, (by norm_num : ((-3098476543630901 / 2 ^ 54) : ℝ) ≤ -17199 / 100000), (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100000)]))
    unfold cL
    push_cast
    norm_num
    linarith only [i1, k0, hk, hj]
  next h =>
    have h := not_lt.1 (mt dec.2 h)
    rw [vc] at h
    have ae : |e| ≤ E := by
      have : -(172 / 1000 + 1 / 2 ^ 55) ≤ ((-3098476543630901 / 2 ^ 54) : ℝ) := by norm_num
      exact hE (by linarith only [hd.2, h, this, sN])
    have t0 : 0 ≤ aT N m σ i := mul_nonneg d.I0.le (by linarith only [(rcI_size (ae.trans E1)).1])
    exact ⟨hsT_ok o c b hi fw hw ae E1 hC C1 S0, t0⟩

end Mathri.Special.Ellint3.F64
