/-
The pieces in one tail put together (`chain`): from `λ = x₀` outward along `x₀, x₁, …, xₙ`, all at least 1 (`R`) or all at
most 1. The error `D(λ) = P(a, aλ) - F(aλ)` of the approximation changes by at most `ε` times what `T` does inside a piece,
`T = Q` on the right and `P` on the left, and by `e(a, λ)` times the difference of the two `s` from one piece to the next, where
`e(a, λ) ≤ max(1, λ)·T/0.98`. At `xₙ` both `T` and the approximation are negligible.
-/
module

public import Mathri.Special.GammaInc.Tail
public import Mathri.Special.GammaInc.Top
public import FloatLib.Numerics.Enclosure.Elementary.Image
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Mathri.Real

/-- The value at a rational. -/
def pq : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pq cs x

theorem pv_pq (x : ℚ) : ∀ p : List ℚ, pv p x = pq p x
  | [] => by simp [pq]
  | c :: cs => by simp only [pv_cons, pq, pv_pq x cs]; push_cast; ring

/-- The bound of `|Σ u^k·S_k(w)|`, `0 ≤ u ≤ u0`. -/
def jz (u0 : ℚ) : List (List ℚ) → ℚ → ℚ
  | [], _ => 0
  | q :: qs, w => |pq q w| + u0 * jz u0 qs w

/-- The bound of `|Σ u^k·(S_k(v) - S'_k(v'))|`. -/
def jd (u0 : ℚ) : List (List ℚ) → ℚ → List (List ℚ) → ℚ → ℚ
  | [], _, qs, w => jz u0 qs w
  | p :: ps, v, [], w => |pq p v| + u0 * jd u0 ps v [] w
  | p :: ps, v, q :: qs, w => |pq p v - pq q w| + u0 * jd u0 ps v qs w

private theorem jd_step {u x y A B : ℝ} {u0 : ℚ} (h0 : 0 ≤ u) (h : u ≤ u0) (h1 : |x| ≤ A) (h2 : |y| ≤ B) :
    |x + u * y| ≤ A + u0 * B := by
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul h h2 (abs_nonneg _) (h0.trans h)

theorem jz_spec {u : ℝ} {u0 : ℚ} (h0 : 0 ≤ u) (h : u ≤ u0) : ∀ (S : List (List ℚ)) (w : ℚ), |sm u S w| ≤ jz u0 S w
  | [], _ => by simp [sm, jz]
  | q :: qs, w => by
    simp only [sm, jz, pv_pq]; push_cast
    exact jd_step h0 h le_rfl (jz_spec h0 h qs w)

theorem jd_spec {u : ℝ} {u0 : ℚ} (h0 : 0 ≤ u) (h : u ≤ u0) : ∀ (S : List (List ℚ)) (v : ℚ) (S' : List (List ℚ)) (w : ℚ),
    |sm u S v - sm u S' w| ≤ jd u0 S v S' w
  | [], v, S', w => by
    simp only [sm, zero_sub, abs_neg, jd]; exact jz_spec h0 h S' w
  | p :: ps, v, [], w => by
    have ih := jd_spec h0 h ps v [] w
    simp only [sm, jd, pv_pq, sub_zero] at ih ⊢; push_cast
    exact jd_step h0 h le_rfl ih
  | p :: ps, v, q :: qs, w => by
    have ih := jd_spec h0 h ps v qs w
    simp only [sm, jd, pv_pq]; push_cast
    rw [show (pq p v : ℝ) + u * sm u ps v - (pq q w + u * sm u qs w) = (pq p v - pq q w) + u * (sm u ps v - sm u qs w) by ring]
    exact jd_step h0 h le_rfl ih

/-- A piece of a tail: `λ = c(1 + t)` from `lo` to `hi`, with what its conditions need (`Mathri.Special.GammaInc.tOK`). -/
structure TP where
  lo : ℚ
  hi : ℚ
  lc : ℚ
  h0 : ℚ
  p0 : ℚ
  ch : ℚ
  cp : ℚ
  S0 : List ℚ
  S : List (List ℚ)

def TP.c (T : TP) : ℚ := (T.lo + T.hi) / 2
def TP.r (T : TP) : ℚ := (T.hi - T.lo) / (T.lo + T.hi)
/-- The end near `1`, and the other. -/
def TP.near (T : TP) (R : Bool) : ℚ := if R then T.lo else T.hi
def TP.far (T : TP) (R : Bool) : ℚ := if R then T.hi else T.lo

/-- The bound of `|log c - lc|`. -/
def elc : ℚ := 1 / 2 ^ 70

def tpOK (γ : List ℚ) (u0 eG ε : ℚ) (R : Bool) (T : TP) : Bool :=
  tOK T.c T.r T.lc elc T.h0 T.p0 T.ch T.cp T.S0 &&
  decide (0 < T.lo ∧ T.lo ≤ T.hi ∧ T.c * (1 - T.r) ≤ T.lo ∧ T.hi ≤ T.c * (1 + T.r) ∧ (if R then 1 ≤ T.lo else T.hi ≤ 1) ∧
    γ.length = T.S.length ∧
    T.lc - elc ≤ (Enclosure.log T.c 120).lo ∧ (Enclosure.log T.c 120).hi ≤ T.lc + elc ∧
    (tb0 T.c T.r T.lc elc T.h0 T.p0 T.S0 + u0 * bnd (tN T.c) [1] (pmul [1] tθ) T.r u0 γ T.S T.S0) / 1 + eG ≤ ε * (98 / 100))

/-- `1` on the right, `-1` on the left. -/
def tauS (R : Bool) : ℝ := if R then 1 else -1

/-- `Q` on the right, `P` on the left. -/
noncomputable def TT (R : Bool) (a x : ℝ) : ℝ := if R then igammac a x else igamma a x

/-- `P` less its approximation. -/
noncomputable def DD (R : Bool) (a : ℝ) (S : List (List ℚ)) (v : ℝ → ℝ) (l : ℝ) : ℝ :=
  igamma a (a * l) - app (tauS R) a (fun l => sm (1 / a) S (v l)) (a * l) - (if R then 1 else 0)

theorem TT_diff (R : Bool) (a x y : ℝ) : |igamma a x - igamma a y| = |TT R a y - TT R a x| := by
  cases R <;> simp only [TT, igammac, ite_true, ite_false, Bool.false_eq_true]
  · exact abs_sub_comm _ _
  · congr 1; ring

theorem app_eq {a : ℝ} (ha : 0 < a) (τ : ℝ) (s : ℝ → ℝ) (l : ℝ) :
    app τ a s (a * l) = -(τ / 2) * erfc √(a * phi l) - ee a l * s l := by
  unfold app; rw [mul_div_cancel_left₀ l ha.ne']

theorem DD_sub {a : ℝ} (ha : 0 < a) (R : Bool) (S S' : List (List ℚ)) (v v' : ℝ → ℝ) (l : ℝ) :
    DD R a S v l - DD R a S' v' l = ee a l * (sm (1 / a) S (v l) - sm (1 / a) S' (v' l)) := by
  unfold DD; rw [app_eq ha, app_eq ha]; ring

theorem TT_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (R : Bool) : 0 ≤ TT R a x := by
  cases R
  · exact igamma_nonneg ha hx.le
  · exact (igammac_pos ha hx.le).le

theorem TT_anti {a l l' : ℝ} (ha : 0 < a) (hl : 0 < l) (hl' : 0 < l') (R : Bool) (h : if R then l ≤ l' else l' ≤ l) :
    TT R a (a * l') ≤ TT R a (a * l) := by
  have m : ∀ x y, 0 < x → x ≤ y → igamma a x ≤ igamma a y := fun x y hx hxy => by
    have := cmp ha hx hxy (F := fun _ => 0) (F' := fun _ => 0) (ε := 1) continuousOn_const
      (fun t _ => hasDerivAt_const t 0) (fun t ht => by
        rw [zero_sub, abs_neg, abs_of_pos (dens_pos ha (hx.trans ht.1)), one_mul])
    have h2 := (abs_nonneg _).trans this
    linarith only [h2]
  cases R
  · simp only [Bool.false_eq_true, ite_false] at h
    exact m _ _ (mul_pos ha hl') (mul_le_mul_of_nonneg_left h ha.le)
  · simp only [ite_true] at h
    have := m _ _ (mul_pos ha hl) (mul_le_mul_of_nonneg_left h ha.le)
    simp only [TT, igammac, ite_true]; linarith only [this]

/-- `e(a, λ) ≤ max(1, λ)·T/0.98`. -/
theorem ee_le {a l : ℝ} (ha : 1 ≤ a) (hl : 0 < l) (hG : 98 / 100 ≤ Real.exp (-lnG a)) (R : Bool) :
    ee a l ≤ 100 / 98 * max 1 l * TT R a (a * l) := by
  have a0 : 0 < a := by linarith only [ha]
  have hx := mul_pos a0 hl
  have hd := dens_eq a0 hl
  have e0 := ee_pos a0 l
  have h1 : 98 / 100 * ee a l ≤ l * dens a (a * l) := by
    rw [hd, show l * (ee a l / l * Real.exp (-lnG a)) = Real.exp (-lnG a) * ee a l by field_simp]
    exact mul_le_mul_of_nonneg_right hG e0.le
  have h2 : l * dens a (a * l) ≤ max 1 l * TT R a (a * l) := by
    cases R
    · have h3 := xdens_le_P a0 hx
      rw [show a * l * dens a (a * l) / a = l * dens a (a * l) by field_simp] at h3
      refine h3.trans ?_
      simp only [TT, Bool.false_eq_true, ite_false]
      exact le_mul_of_one_le_left (igamma_nonneg a0 hx.le) (le_max_left _ _)
    · have h3 := dens_le_Q ha hx
      simp only [TT, ite_true]
      exact mul_le_mul (le_max_right _ _) h3 (dens_pos a0 hx).le (by positivity)
  linarith only [h1, h2]

/-- Inside a piece. -/
theorem tp_step {γ : List ℚ} {u0 eG ε : ℚ} {R : Bool} {T : TP} (hk : tpOK γ u0 eG ε R T = true) (hu0 : 0 < u0) {a : ℝ}
    (ha0 : 0 < a) (ha : 1 / a ≤ u0) (hG : GOK γ eG a) :
    |DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) (T.near R)| ≤
      ε * (TT R a (a * T.near R) - TT R a (a * T.far R)) + |DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) (T.far R)| := by
  unfold tpOK at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨k1, k2⟩ := hk
  obtain ⟨l0, l1, c1, c2, hside, hlen, g1, g2, hε⟩ := of_decide_eq_true k2
  have c0 : 0 < T.c := by unfold TP.c; linarith only [l0, l1]
  have l0' : (0 : ℝ) < T.lo := by exact_mod_cast l0
  have hlc : |Real.log T.c - T.lc| ≤ elc := by
    obtain ⟨e1, e2⟩ := (Enclosure.converges_log c0).contains 120
    have g1' : (T.lc : ℝ) - elc ≤ (Enclosure.log T.c 120).lo := by exact_mod_cast g1
    have g2' : ((Enclosure.log T.c 120).hi : ℝ) ≤ T.lc + elc := by exact_mod_cast g2
    rw [abs_le]; constructor <;> linarith only [e1, e2, g1', g2']
  have C := tail_coord l0 l1 c0 c1 c2
  have hτ : ∀ l ∈ Ioo (T.lo : ℝ) T.hi, l ≠ 1 ∧ tauS R * (l - 1) = |l - 1| := fun l hl => by
    cases R
    · simp only [Bool.false_eq_true, ite_false] at hside
      have : (T.hi : ℝ) ≤ 1 := by exact_mod_cast hside
      have h : l - 1 < 0 := by linarith only [hl.2, this]
      exact ⟨by linarith only [h] |> fun h : l < 1 => h.ne, by rw [abs_of_neg h]; simp [tauS]⟩
    · simp only [ite_true] at hside
      have : (1 : ℝ) ≤ T.lo := by exact_mod_cast hside
      have h : 0 < l - 1 := by linarith only [hl.1, this]
      exact ⟨by linarith only [h] |> fun h : 1 < l => h.ne', by rw [abs_of_pos h]; simp [tauS]⟩
  have key := piece_poly C (τ := tauS R) (S0 := T.S0) hlen hu0 ha0 ha hG hτ (fun l hl => by
    have h := tail_near k1 hlc (C.abs l ⟨hl.1.le, hl.2.le⟩) (l := l) (by
      have : (T.c : ℝ) ≠ 0 := by exact_mod_cast c0.ne'
      field_simp; ring)
    have e1 : pv [1] (l / T.c - 1) = 1 := by simp
    rw [e1, one_mul]; exact h) hε
  set s := fun l : ℝ => sm (1 / a) (T.S0 :: T.S) (l / T.c - 1)
  have hm := TT_anti ha0 (l := (T.near R : ℝ)) (l' := (T.far R : ℝ))
    (by unfold TP.near; split_ifs; exacts [l0', l0'.trans_le (by exact_mod_cast l1)])
    (by unfold TP.far; split_ifs; exacts [l0'.trans_le (by exact_mod_cast l1), l0'])
    R (by cases R <;> simp only [TP.near, TP.far, ite_true, Bool.false_eq_true, ite_false] <;> exact_mod_cast l1)
  have e2 : igamma a (a * T.hi) - igamma a (a * T.lo) = TT R a (a * T.near R) - TT R a (a * T.far R) := by
    cases R <;> simp only [TP.near, TP.far, TT, igammac, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [e2] at key
  have tri : |DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) (T.near R)| ≤
      |(igamma a (a * T.hi) - app (tauS R) a s (a * T.hi)) - (igamma a (a * T.lo) - app (tauS R) a s (a * T.lo))| +
        |DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) (T.far R)| := by
    set X := igamma a (a * T.hi) - app (tauS R) a s (a * T.hi) with hX
    set Y := igamma a (a * T.lo) - app (tauS R) a s (a * T.lo) with hY
    cases R <;> simp only [DD, TP.near, TP.far, ite_true, Bool.false_eq_true, ite_false, sub_zero]
    · change |X| ≤ |X - Y| + |Y|
      have := abs_add_le (X - Y) Y
      rwa [sub_add_cancel] at this
    · change |Y - 1| ≤ |X - Y| + |X - 1|
      have := abs_sub_le Y X 1
      rwa [abs_sub_comm Y X] at this
  linarith only [key, tri]

/-- The conditions on the pieces from `x` on; `S` and `v` are the polynomials before `x` and their variable there. -/
def chOK (γ : List ℚ) (u0 eG ε : ℚ) (R : Bool) : List TP → ℚ → Bool
  | [], _ => true
  | T :: Ts, x => tpOK γ u0 eG ε R T && decide (T.near R = x) && chOK γ u0 eG ε R Ts (T.far R)

/-- The sum of the differences at the borders, relatively to `T`. -/
def chJ (u0 : ℚ) (R : Bool) : List TP → List (List ℚ) → ℚ → ℚ → ℚ
  | [], _, _, _ => 0
  | T :: Ts, S, v, x => 100 / 98 * max 1 x * jd u0 S v (T.S0 :: T.S) (x / T.c - 1) +
      chJ u0 R Ts (T.S0 :: T.S) (T.far R / T.c - 1) (T.far R)

/-- The last point, and the bound of `|s|` there. -/
def chX (R : Bool) : List TP → ℚ → ℚ
  | [], x => x
  | T :: Ts, _ => chX R Ts (T.far R)
def chB (u0 : ℚ) (R : Bool) : List TP → List (List ℚ) → ℚ → ℚ
  | [], S, v => jd u0 S v [] 0
  | T :: Ts, _, _ => chB u0 R Ts (T.S0 :: T.S) (T.far R / T.c - 1)

theorem jd_nonneg {u0 : ℚ} (h : 0 ≤ u0) (S : List (List ℚ)) (v : ℚ) (S' : List (List ℚ)) (w : ℚ) : 0 ≤ jd u0 S v S' w := by
  have := (abs_nonneg _).trans (jd_spec le_rfl (by exact_mod_cast h : (0 : ℝ) ≤ u0) S v S' w)
  exact_mod_cast this

/-- **The chain.** -/
theorem chain {γ : List ℚ} {u0 eG ε : ℚ} {R : Bool} (hu0 : 0 < u0) {a : ℝ} (ha1 : 1 ≤ a) (ha : 1 / a ≤ u0) (hG : GOK γ eG a) :
    ∀ (Ts : List TP) (S : List (List ℚ)) (v : ℝ → ℝ) (w x : ℚ), v x = w → 0 < x → chOK γ u0 eG ε R Ts x = true →
      0 < chX R Ts x ∧ |DD R a S v x| ≤ ε * (TT R a (a * x) - TT R a (a * chX R Ts x)) + chJ u0 R Ts S w x * TT R a (a * x) +
        (TT R a (a * chX R Ts x) + erfc √(a * phi (chX R Ts x)) / 2 + ee a (chX R Ts x) * chB u0 R Ts S w)
  | [], S, v, w, x, hv, hx, _ => by
    have a0 : 0 < a := by linarith only [ha1]
    have x0 : (0 : ℝ) < x := by exact_mod_cast hx
    refine ⟨hx, ?_⟩
    simp only [chX, chJ, chB, sub_self, mul_zero, zero_mul, zero_add, Rat.cast_zero]
    have h1 := jd_spec (u := 1 / a) (by positivity) ha S w [] 0
    simp only [sm, sub_zero] at h1
    have h2 := ee_pos a0 x
    have h3 := TT_nonneg a0 (mul_pos a0 x0) R
    have h4 := (erfc_pos √(a * phi x)).le
    have e : DD R a S v x = (if R then -1 else 1) * TT R a (a * x) + (if R then 1 else -1) * (erfc √(a * phi x) / 2) +
        ee a x * sm (1 / a) S w := by
      unfold DD
      rw [app_eq a0, hv]
      cases R <;> simp only [TT, tauS, igammac, ite_true, Bool.false_eq_true, ite_false] <;> ring
    rw [e]
    have k1 : |(if R then (-1 : ℝ) else 1) * TT R a (a * x)| = TT R a (a * x) := by
      cases R <;> simp [abs_of_nonneg h3]
    have k2 : |(if R then (1 : ℝ) else -1) * (erfc √(a * phi x) / 2)| = erfc √(a * phi x) / 2 := by
      cases R <;> simp [abs_of_nonneg h4, abs_div]
    have k3 : |ee a x * sm (1 / a) S w| ≤ ee a x * jd u0 S w [] 0 := by
      rw [abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_left h1 h2.le
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq (by rw [k1, k2]))) k3)
  | T :: Ts, S, v, w, x, hv, hx, hk => by
    have a0 : 0 < a := by linarith only [ha1]
    have x0 : (0 : ℝ) < x := by exact_mod_cast hx
    simp only [chOK, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨k1, k2⟩, k3⟩ := hk
    have hT := k1
    unfold tpOK at hT
    rw [Bool.and_eq_true] at hT
    obtain ⟨l0, l1, -⟩ := of_decide_eq_true hT.2
    have hf : 0 < T.far R := by unfold TP.far; split_ifs; exacts [l0.trans_le l1, l0]
    obtain ⟨p1, ih⟩ := chain hu0 ha1 ha hG Ts (T.S0 :: T.S) (fun l => l / T.c - 1) (T.far R / T.c - 1) (T.far R)
      (by push_cast; ring) hf k3
    refine ⟨p1, ?_⟩
    have h1 := tp_step k1 hu0 a0 ha hG
    rw [k2] at h1
    have h2 := DD_sub a0 R S (T.S0 :: T.S) v (fun l => l / T.c - 1) x
    have h3 := jd_spec (u := 1 / a) (by positivity) ha S w (T.S0 :: T.S) (x / T.c - 1)
    have h4 := ee_le ha1 x0 hG.2.1 R
    have h5 := ee_pos a0 x
    have hj := jd_nonneg hu0.le S w (T.S0 :: T.S) (x / T.c - 1)
    have hj' : (0 : ℝ) ≤ jd u0 S w (T.S0 :: T.S) (x / T.c - 1) := by exact_mod_cast hj
    rw [hv] at h2
    push_cast at h3
    have h6 : |DD R a S v x - DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) x| ≤
        100 / 98 * max 1 (x : ℝ) * TT R a (a * x) * jd u0 S w (T.S0 :: T.S) (x / T.c - 1) := by
      rw [h2, abs_mul, abs_of_pos h5]
      exact mul_le_mul h4 h3 (abs_nonneg _) (h5.le.trans h4)
    have h7 := abs_add_le (DD R a S v x - DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) x)
      (DD R a (T.S0 :: T.S) (fun l => l / T.c - 1) x)
    rw [sub_add_cancel] at h7
    -- `T` decreases outward
    have h8 : TT R a (a * T.far R) ≤ TT R a (a * x) := by
      rw [← k2]
      refine TT_anti a0 (by rw [k2]; exact x0) (by exact_mod_cast hf) R ?_
      cases R <;> simp only [TP.near, TP.far, ite_true, Bool.false_eq_true, ite_false] <;> exact_mod_cast l1
    have hJ : 0 ≤ chJ u0 R Ts (T.S0 :: T.S) (T.far R / T.c - 1) (T.far R) := chJ_nonneg hu0.le R Ts _ _ _
    have hJ' : (0 : ℝ) ≤ chJ u0 R Ts (T.S0 :: T.S) (T.far R / T.c - 1) (T.far R) := by exact_mod_cast hJ
    have h9 := mul_le_mul_of_nonneg_left h8 hJ'
    simp only [chX, chJ, chB]
    push_cast at ih h6 h9 ⊢
    linarith only [h1, h6, h7, ih, h9]
where
  chJ_nonneg {u0 : ℚ} (h : 0 ≤ u0) (R : Bool) : ∀ (Ts : List TP) (S : List (List ℚ)) (v x : ℚ), 0 ≤ chJ u0 R Ts S v x
    | [], _, _, _ => le_rfl
    | T :: Ts, S, v, x => add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))
        (jd_nonneg h _ _ _ _)) (chJ_nonneg h R Ts _ _ _)

/-- The end of a chain: with `φ(l) ≥ φ(l0) + 4`, `T` and the approximation at `l` are below `2^-34·e(a, l0)`. -/
theorem end_small {a l l0 B : ℝ} {R : Bool} (ha : 8 ≤ a) (hl : 0 < l) (hG : Real.exp (-lnG a) ≤ 102 / 100)
    (hR : if R then 10 ≤ l else l ≤ 1 / 100) (hB : B ≤ 1) (hφ : phi l0 + 4 ≤ phi l) (h00 : 0 ≤ phi l0) :
    TT R a (a * l) + erfc √(a * phi l) / 2 + ee a l * B ≤ 1 / 2 ^ 34 * ee a l0 := by
  have a0 : 0 < a := by linarith only [ha]
  have hx := mul_pos a0 hl
  have e0 := ee_pos a0 l
  have hd := dens_eq a0 hl
  have pi1 : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
  -- `T ≤ 1.1·e`
  have h1 : TT R a (a * l) ≤ 11 / 10 * ee a l := by
    have k : l * dens a (a * l) ≤ 102 / 100 * ee a l := by
      rw [hd, show l * (ee a l / l * Real.exp (-lnG a)) = Real.exp (-lnG a) * ee a l by field_simp]
      exact mul_le_mul_of_nonneg_right hG e0.le
    have d0 := dens_pos a0 hx
    cases R
    · simp only [Bool.false_eq_true, ite_false] at hR
      have h2 := P_le_xdens hx (a := a) (by nlinarith only [hR, a0])
      simp only [TT, Bool.false_eq_true, ite_false]
      refine h2.trans ?_
      have p : 0 < 1 - l := by linarith only [hR]
      rw [show a * l * dens a (a * l) / (a - a * l) = l * dens a (a * l) / (1 - l) by
        rw [show a - a * l = a * (1 - l) by ring]; field_simp, div_le_iff₀ p]
      nlinarith only [k, hR, e0]
    · simp only [ite_true] at hR
      have h2 := Q_le_dens (a := a) (x := a * l) (c := 2) (by linarith only [ha]) hx (by norm_num) (by
        have : (a - 1) / (a * l) ≤ 1 / 2 := by
          rw [div_le_iff₀ hx]; nlinarith only [hR, a0]
        linarith only [this])
      simp only [TT, ite_true]
      have : 10 * dens a (a * l) ≤ l * dens a (a * l) := mul_le_mul_of_nonneg_right hR d0.le
      linarith only [h2, this, k, e0]
  -- `erfc ≤ √(2πa)·e ≤ a·e`
  have hr : 0 < √(2 * Real.pi * a) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have h3 : erfc √(a * phi l) ≤ a * ee a l := by
    have hy : 1 ≤ a * phi l := by nlinarith only [ha, hφ, h00]
    have h4 := erfc_le_exp_neg_sq (x := √(a * phi l)) (Real.one_le_sqrt.2 hy)
    rw [Real.sq_sqrt (by linarith only [hy])] at h4
    refine h4.trans ?_
    have h5 : √(2 * Real.pi * a) ≤ a := by
      rw [Real.sqrt_le_left a0.le]; nlinarith only [pi1, ha]
    have h6 : Real.exp (-(a * phi l)) = √(2 * Real.pi * a) * ee a l := by unfold ee; field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_right h5 e0.le
  -- the decay
  have h7 : a * ee a l ≤ 1 / 2 ^ 34 * ee a l0 := by
    have k1 : a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
    have k2 : ee a l = Real.exp (-(a * (phi l - phi l0))) * ee a l0 := by
      unfold ee; rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
    have k3 : Real.exp a * Real.exp (-(a * (phi l - phi l0))) ≤ 1 / 2 ^ 34 := by
      rw [← Real.exp_add]
      have k4 : a + -(a * (phi l - phi l0)) ≤ -24 := by nlinarith only [ha, hφ]
      refine (Real.exp_le_exp.2 k4).trans ?_
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 24
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢
      linarith only [this]
    have e1 := ee_pos a0 l0
    calc a * ee a l ≤ Real.exp a * ee a l := mul_le_mul_of_nonneg_right k1 e0.le
      _ = Real.exp a * Real.exp (-(a * (phi l - phi l0))) * ee a l0 := by rw [k2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k3 e1.le
  have h8 := mul_le_mul_of_nonneg_left hB e0.le
  have h9 := mul_le_mul_of_nonneg_right ha e0.le
  linarith only [h1, h3, h7, h8, h9, e0]

end Mathri.Special.GammaInc
