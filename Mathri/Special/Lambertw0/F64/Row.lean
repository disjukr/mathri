/-
A row of the tables of the binary64 `lambertw0` and `lambertwm1` (docs/lambertw0.md), from checks by computation: the
sum `h0 + l` of the kernel is within an ulp of the branch, for an argument `c + Z` with `|Z| ≤ rn/2^40` that the program
has as `c + z`, `|z - Z| ≤ ez/2^256`.

The kinds of arguments `a` and the values `w > 0` (`W`, or `-W` for all but the first) are, with `Eqn` their equation:

    0   a = log x, w = W₀ x           log w + w = a
    1   a = -log(-x), w = -W₋₁ x      log w - w = -a
    2   a = x < 0, w = -W₀ x          log w - w = log(-a)
    3   a = √(2(ex + 1)), w = -W₀ x   log w - w = log(1 - a²/2) - 1
    4   the same, w = -W₋₁ x
-/
module

public import Mathri.Special.Lambertw0.F64.Near
public import Mathri.Special.Lambertw0.F64.Ker
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Lambertw0.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Erf Mathri.Atan Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- What the checks of a row are given: the kind, the radius in `2^-40`, the bound `D/2^G` of the polynomial of `S'`, the
bounds of the anchor and of the error of the polynomial in `2^-160`, those of the error of the argument and of the
rounding errors in `2^-256`, and `w ≥ 2^lw/2^64`. -/
structure RowCert where
  k : ℕ
  rn : ℕ
  G : ℕ
  D : ℕ
  b : ℕ
  η : ℕ
  ez : ℕ
  Er : ℕ
  lw : ℕ

namespace RowCert

def σ (C : RowCert) : ℚ := if C.k = 0 then 1 else -1

def r (C : RowCert) : ℚ := C.rn / 2 ^ 40

/-- `w`'s polynomial. -/
def P (C : RowCert) (ws : List ℕ) : List ℚ := psmul C.σ (ws.map dq)

def N (C : RowCert) (c : ℚ) : List ℚ := if C.k ≤ 1 then [-C.σ] else if C.k = 2 then [1] else [c, 1]
def M (C : RowCert) (c : ℚ) : List ℚ := if C.k ≤ 1 then [1] else if C.k = 2 then [-c, -1] else [1 - c ^ 2 / 2, -c, -1 / 2]

/-- `σ·P(0) + A(0)` less the logarithms. -/
def κ (C : RowCert) (c p0 : ℚ) : ℚ := if C.k ≤ 1 then C.σ * (p0 - c) else if C.k = 2 then -p0 else 1 - p0

/-- `A`, in the argument. -/
noncomputable def A (C : RowCert) (a : ℝ) : ℝ :=
  if C.k ≤ 1 then -C.σ * a else if C.k = 2 then -Real.log (-a) else 1 - Real.log (1 - a ^ 2 / 2)

/-- The slope of `S`. -/
def L (C : RowCert) (c : ℚ) (ws : List ℕ) : ℚ := C.D / 2 ^ C.G / (plow (C.P ws) C.r * plow (C.M c) C.r)

/-- The polynomial's part of the checks. -/
def polyOK (C : RowCert) (c : ℚ) (ws : List ℕ) : Bool :=
  decide (0 < plow (C.P ws) C.r) && decide (0 < plow (C.M c) C.r) && supQ C.G (dPoly C.σ (C.P ws) (C.N c) (C.M c)) C.rn C.D

/-- The anchor. -/
def anchorOK (C : RowCert) (c : ℚ) (ws : List ℕ) : Bool :=
  let p0 := (C.P ws).headD 0
  let m0 := (C.M c).headD 0
  decide (0 < p0 / m0) && (fun I : RationalInterval => decide (|I.lo + C.κ c p0| + (I.hi - I.lo) ≤ C.b / 2 ^ 160))
    (Enclosure.BinaryGrid.log (p0 / m0) 80 160)

/-- The error `η` from the size of `S`. -/
def nearOK (C : RowCert) (c : ℚ) (ws : List ℕ) : Bool :=
  let p := C.P ws
  let B := C.b / 2 ^ 160 + C.L c ws * C.r
  let e : ℚ := C.η / 2 ^ 160
  let m := p.headD 0 + C.r * pabs p.tail C.r + e
  if C.k = 0 then decide (B * m ≤ e * (1 + m))
  else if C.k = 2 ∨ C.k = 3 then decide (m < 1 ∧ B * m ≤ e * (1 - m))
  else decide (1 < plow p C.r - e ∧ B * (plow p C.r - e) ≤ e * (plow p C.r - e - 1))

end RowCert

/-- The check of a row with the center's word `wc` and the kernel's words `ws`. -/
def rowOK (wc : ℕ) (ws : List ℕ) (C : RowCert) : Bool :=
  wkOK (C.rn * 2 ^ 216) C.ez ws C.Er && isFinW wc && isFinW (ws.getD 0 0) && C.polyOK (dq wc) ws && C.anchorOK (dq wc) ws &&
    C.nearOK (dq wc) ws && decide ((2 : ℚ) ^ C.lw / 2 ^ 64 ≤ plow (C.P ws) C.r - C.η / 2 ^ 160) &&
    decide ((C.Er : ℚ) / 2 ^ 256 + C.η / 2 ^ 160 ≤ 2 ^ C.lw / 2 ^ 64 / 2 ^ 53) && decide (C.lw ≤ 80)

/-- `w` is the value at the argument `a`. -/
def Eqn (k : ℕ) (a w : ℝ) : Prop :=
  0 < w ∧ (if k = 0 then Real.log w + w = a else if k = 1 then Real.log w - w = -a ∧ 1 ≤ w
    else if k = 2 then Real.log w - w = Real.log (-a) ∧ w ≤ 1
    else Real.log w - w = Real.log (1 - a ^ 2 / 2) - 1 ∧ (if k = 3 then w ≤ 1 else 1 ≤ w))

theorem Eqn.eq {C : RowCert} {a w : ℝ} (h : Eqn C.k a w) : Real.log w + C.σ * w + C.A a = 0 := by
  obtain ⟨-, h⟩ := h
  unfold RowCert.σ RowCert.A RowCert.σ
  by_cases k0 : C.k = 0
  · rw [ite_eq_left k0] at h
    simp only [k0, ite_true, zero_le_one, Rat.cast_one]; linarith only [h]
  · rw [ite_eq_right k0] at h
    by_cases k1 : C.k = 1
    · rw [ite_eq_left k1] at h
      simp only [k1, one_ne_zero, ite_false, le_refl, ite_true]; push_cast; linarith only [h.1]
    · rw [ite_eq_right k1] at h
      have k01 : ¬ C.k ≤ 1 := by omega
      by_cases k2 : C.k = 2
      · rw [ite_eq_left k2] at h
        rw [ite_eq_right k0, ite_eq_right k01, ite_eq_left k2]
        push_cast; linarith only [h.1]
      · rw [ite_eq_right k2] at h
        simp only [k0, k01, k2, ite_false]
        push_cast; linarith only [h.1]

private theorem pv_hi {r : ℚ} {v : ℝ} (hv : |v| ≤ r) : ∀ p : List ℚ, pv p v ≤ ((p.headD 0 + r * pabs p.tail r : ℚ) : ℝ)
  | [] => by simp [pabs]
  | c :: cs => by
    have h := abs_pv_le hv cs
    have hr : (0 : ℝ) ≤ r := (abs_nonneg v).trans hv
    have h1 : |v * pv cs v| ≤ r * pabs cs r := by
      rw [abs_mul]; exact mul_le_mul hv h (abs_nonneg _) hr
    simp only [pv_cons, List.headD_cons, List.tail_cons]; push_cast
    linarith only [(abs_le.1 h1).2]

theorem RowCert.r_cast (C : RowCert) : ((C.r : ℚ) : ℝ) = C.rn / 2 ^ 40 := by unfold RowCert.r; push_cast; ring

/-- `S` near its value at the center. -/
theorem RowCert.polyOK_spec {C : RowCert} {c : ℚ} {ws : List ℕ} (h : C.polyOK c ws = true) {v : ℝ} (hv : |v| ≤ C.r) :
    (plow (C.P ws) C.r : ℝ) ≤ pv (C.P ws) v ∧ 0 < pv (C.P ws) v ∧ 0 ≤ (C.L c ws : ℝ) ∧
      0 < pv (C.P ws) 0 ∧ 0 < pv (C.M c) 0 ∧
      |Real.log (pv (C.P ws) v) + C.σ * pv (C.P ws) v + C.A (c + v) -
        (Real.log (pv (C.P ws) 0) + C.σ * pv (C.P ws) 0 + C.A c)| ≤ C.L c ws * |v| := by
  simp only [RowCert.polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hm⟩, hD⟩ := h
  have hp' : (0 : ℝ) < plow (C.P ws) C.r := by exact_mod_cast hp
  have hm' : (0 : ℝ) < plow (C.M c) C.r := by exact_mod_cast hm
  have hr : (0 : ℝ) ≤ C.r := (abs_nonneg v).trans hv
  have hP : ∀ x : ℝ, |x| ≤ C.r → 0 < pv (C.P ws) x := fun x hx => hp'.trans_le (plow_le hx _)
  have hM : ∀ x : ℝ, |x| ≤ C.r → 0 < pv (C.M c) x := fun x hx => hm'.trans_le (plow_le hx _)
  have eL : (C.L c ws : ℝ) = C.D / 2 ^ C.G / (plow (C.P ws) C.r * plow (C.M c) C.r) := by
    unfold RowCert.L; push_cast; ring
  have hL : 0 ≤ (C.L c ws : ℝ) := by rw [eL]; positivity
  have hD' : ∀ x : ℝ, |x| ≤ C.r → |pv (dPoly C.σ (C.P ws) (C.N c) (C.M c)) x| ≤
      C.L c ws * (pv (C.P ws) x * pv (C.M c) x) := fun x hx => by
    refine (supQ_spec hD (by rw [← C.r_cast]; exact hx)).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul (plow_le hx (C.P ws)) (plow_le hx (C.M c)) hm'.le (hP x hx).le) hL
    refine le_trans (le_of_eq ?_) this
    rw [eL, div_mul_cancel₀ _ (mul_pos hp' hm').ne']
  have hA : ∀ x : ℝ, |x| ≤ C.r → HasDerivAt (fun v => C.A (c + v)) (pv (C.N c) x / pv (C.M c) x) x := by
    intro x hx
    have hMx := hM x hx
    unfold RowCert.A RowCert.N RowCert.M at *
    by_cases k1 : C.k ≤ 1
    · simp only [k1, ite_true, pv_cons, pv_nil]
      refine (((hasDerivAt_id x).const_add (c : ℝ)).const_mul (-(C.σ : ℝ))).congr_deriv ?_
      push_cast; ring
    · by_cases k2 : C.k = 2
      · rw [ite_eq_right k1, ite_eq_left k2] at hMx
        simp only [ite_eq_right k1, ite_eq_left k2]
        simp only [pv_cons, pv_nil] at hMx ⊢
        push_cast at hMx ⊢
        have e : -((c : ℝ) + x) = -c + x * (-1 + x * 0) := by ring
        refine ((((hasDerivAt_id x).const_add (c : ℝ)).neg.log ?_).neg).congr_deriv ?_
        · simp only [id, Pi.neg_apply]; rw [e]; exact hMx.ne'
        · simp only [id, Pi.neg_apply]; rw [e]; field_simp; ring
      · simp only [k1, k2, ite_false, pv_cons, pv_nil] at hMx ⊢
        push_cast at hMx ⊢
        have e : 1 - ((c : ℝ) + x) ^ 2 / 2 = 1 - (c : ℝ) ^ 2 / 2 + x * (-c + x * (-1 / 2 + x * 0)) := by ring
        rw [← e] at hMx ⊢
        have h1 := (((hasDerivAt_id x).const_add (c : ℝ)).pow 2).div_const 2
        refine (((h1.const_sub 1).log (by simpa using hMx.ne')).const_sub 1).congr_deriv ?_
        simp only [id, Pi.pow_apply]
        rw [← neg_div, neg_neg]
        congr 1
        push_cast; ring
  have k := core (A := fun v => C.A (c + v)) hP hM hA hD' hv
  simp only [add_zero] at k
  exact ⟨plow_le hv _, hP v hv, hL, hP 0 (by rw [abs_zero]; exact hr), hM 0 (by rw [abs_zero]; exact hr), k⟩

theorem RowCert.anchorOK_spec {C : RowCert} {c : ℚ} {ws : List ℕ} (h : C.anchorOK c ws = true) (hP : 0 < pv (C.P ws) 0)
    (hM : 0 < pv (C.M c) 0) : |Real.log (pv (C.P ws) 0) + C.σ * pv (C.P ws) 0 + C.A c| ≤ C.b / 2 ^ 160 := by
  simp only [RowCert.anchorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h⟩ := h
  have hc := Enclosure.BinaryGrid.contains_log ((C.P ws).headD 0 / (C.M c).headD 0) 80 160 h0
  obtain ⟨c1, c2⟩ := hc
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h' c1 c2
  rw [pv_zero] at hP hM ⊢
  rw [Real.log_div hP.ne' hM.ne'] at c1 c2
  set I := Enclosure.BinaryGrid.log ((C.P ws).headD 0 / (C.M c).headD 0) 80 160
  set p0 := (C.P ws).headD 0
  have e : Real.log p0 + C.σ * p0 + C.A c = (Real.log p0 - Real.log ((C.M c).headD 0)) + C.κ c p0 := by
    unfold RowCert.A RowCert.κ RowCert.M
    by_cases k1 : C.k ≤ 1
    · simp only [k1, ite_true, List.headD_cons, Rat.cast_one, Real.log_one]; push_cast; ring
    · have k0 : C.k ≠ 0 := by omega
      by_cases k2 : C.k = 2
      · simp only [RowCert.σ, k2, show ¬ (2 : ℕ) ≤ 1 by norm_num, show (2 : ℕ) ≠ 0 by norm_num, ite_true, ite_false,
          List.headD_cons]
        push_cast; ring
      · simp only [RowCert.σ, k0, k1, k2, ite_false, List.headD_cons]; push_cast; ring
  rw [e]
  have t := abs_add_le ((I.lo : ℝ) + C.κ c p0) (Real.log p0 - Real.log ((C.M c).headD 0) - I.lo)
  rw [show (I.lo : ℝ) + C.κ c p0 + (Real.log p0 - Real.log ((C.M c).headD 0) - I.lo) =
    Real.log p0 - Real.log ((C.M c).headD 0) + C.κ c p0 by ring,
    abs_of_nonneg (by linarith only [c1] : 0 ≤ Real.log p0 - Real.log ((C.M c).headD 0) - I.lo)] at t
  linarith only [t, h', c2]

theorem RowCert.nearOK_spec {C : RowCert} {c : ℚ} {ws : List ℕ} (h : C.nearOK c ws = true) {v w : ℝ} (hv : |v| ≤ C.r)
    (hw : Eqn C.k (c + v) w) (hp : 0 < pv (C.P ws) v)
    (hS : |Real.log (pv (C.P ws) v) + C.σ * pv (C.P ws) v + C.A (c + v)| ≤ C.b / 2 ^ 160 + C.L c ws * C.r) :
    |pv (C.P ws) v - w| ≤ C.η / 2 ^ 160 := by
  have he := hw.eq
  obtain ⟨w0, hb⟩ := hw
  have hi := pv_hi hv (C.P ws)
  have lo := plow_le hv (C.P ws)
  have η0 : (0 : ℝ) ≤ C.η / 2 ^ 160 := by positivity
  unfold RowCert.nearOK at h
  dsimp only at h
  push_cast at hi
  by_cases k0 : C.k = 0
  · rw [ite_eq_left k0] at h
    have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at h'
    have s1 : (C.σ : ℝ) = 1 := by unfold RowCert.σ; rw [ite_eq_left k0, Rat.cast_one]
    rw [s1, one_mul] at he hS
    exact near_add hp w0 (by linarith only [he]) hS η0 (by linarith only [hi]) h'
  have s1 : (C.σ : ℝ) = -1 := by unfold RowCert.σ; rw [ite_eq_right k0]; push_cast; ring
  rw [s1] at he hS
  rw [ite_eq_right k0] at h hb
  by_cases k2 : C.k = 2 ∨ C.k = 3
  · rw [ite_eq_left k2] at h
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have h1' := (Rat.cast_lt (K := ℝ)).2 h1
    have h2' := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at h1' h2'
    have w1 : w ≤ 1 := by
      rw [ite_eq_right (by omega)] at hb
      rcases k2 with k | k
      · rw [ite_eq_left k] at hb; exact hb.2
      · rw [ite_eq_right (by omega), ite_eq_left k] at hb; exact hb.2
    exact near_lo hp w0 w1 (by linarith only [he]) hS η0 (by linarith only [hi]) h1' h2'
  · rw [ite_eq_right k2] at h
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have h1' := (Rat.cast_lt (K := ℝ)).2 h1
    have h2' := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at h1' h2'
    have w1 : 1 ≤ w := by
      by_cases k1 : C.k = 1
      · rw [ite_eq_left k1] at hb; exact hb.2
      · rw [ite_eq_right k1, ite_eq_right (by omega), ite_eq_right (by omega)] at hb; exact hb.2
    exact near_hi w1 (by linarith only [he]) hS η0 (by linarith only [lo]) h1' h2'

/-- The last addition: `v` near `V`, `2^(lw-64) ≤ |V|`. -/
theorem sum_ulp {h0 l : Binary64} {V : ℝ} {lw : ℕ} (f0 : Fin64 h0) (fl : Fin64 l) (hw : (2 : ℝ) ^ lw / 2 ^ 64 ≤ |V|)
    (h : |val h0 + val l - V| ≤ 2 ^ lw / 2 ^ 64 / 2 ^ 53) (hV : |V| ≤ 2 ^ 63) :
    Fin64 (h0 + l) ∧ |val (h0 + l) - V| ≤ ulp V := by
  have h1 := abs_le_of_sub h
  have hs : (2 : ℝ) ^ lw / 2 ^ 64 / 2 ^ 53 ≤ 2 ^ 63 := by
    refine (div_le_self (by positivity) (by norm_num)).trans (hw.trans hV)
  obtain ⟨f, v⟩ := add_ok f0 fl (h1.trans (by
    refine (add_le_add hV hs).trans ?_; norm_num))
  refine ⟨f, ?_⟩
  rw [v]
  refine faithful (h.trans ?_)
  have e : (2 : ℝ) ^ lw / 2 ^ 64 = 2 ^ ((lw : ℤ) - 64) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [e] at hw
  have hu := ulp_ge_pow hw
  have e2 : (2 : ℝ) ^ lw / 2 ^ 64 / 2 ^ 53 = 2 ^ ((lw : ℤ) - 64 - 52) / 2 := by
    rw [e, zpow_sub₀ (by norm_num) ((lw : ℤ) - 64) 52]; norm_num; ring
  rw [e2]; linarith only [hu]

theorem pv_split {ws : List ℕ} (hl : ws.length = 13) (Z : ℝ) :
    (dq (ws.getD 0 0) : ℝ) + pv (wkPoly ws) Z = pv (ws.map dq) Z := by
  cases ws with
  | nil => simp at hl
  | cons w ws => simp [wkPoly, pv_cons]

/-- **A row**: `h0 + l` within an ulp of `σ·w`. -/
theorem rowOK_spec (f : Bool) {wc : ℕ} {ws : List ℕ} {C : RowCert} (h : rowOK wc ws C = true) {z : Binary64} {Z w : ℝ}
    (fz : Fin64 z) (hZ : |Z| ≤ (C.rn : ℝ) / 2 ^ 40) (hz : |val z - Z| ≤ C.ez / 2 ^ 256) (hw : Eqn C.k (dq wc + Z) w)
    (hw1 : w ≤ 2 ^ 63) :
    Fin64 (SL.word (ws.getD 0 0) + wk f ws z) ∧
      |val (SL.word (ws.getD 0 0) + wk f ws z) - C.σ * w| ≤ ulp (C.σ * w) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, -⟩, f0⟩, hp⟩, ha⟩, hn⟩, hl⟩, hE⟩, -⟩ := h
  have hlen : ws.length = 13 := by
    simp only [wkOK, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.1
  have hZ' : |Z| ≤ C.r := by rw [C.r_cast]; exact hZ
  obtain ⟨fl, el⟩ := wk_close f hk fz (Z := Z) (by
    rw [le_div_iff₀ (by positivity)] at hZ
    push_cast
    linarith only [hZ]) (by rwa [le_div_iff₀ (by positivity)] at hz)
  obtain ⟨g0, v0⟩ := of_decodes (decodes_dq f0)
  obtain ⟨p1, p2, pL, p3, p4, p5⟩ := C.polyOK_spec hp hZ'
  have a1 := C.anchorOK_spec ha p3 p4
  have hS : |Real.log (pv (C.P ws) Z) + C.σ * pv (C.P ws) Z + C.A (dq wc + Z)| ≤ C.b / 2 ^ 160 + C.L (dq wc) ws * C.r := by
    have t := abs_sub_abs_le_abs_sub (Real.log (pv (C.P ws) Z) + C.σ * pv (C.P ws) Z + C.A (dq wc + Z))
      (Real.log (pv (C.P ws) 0) + C.σ * pv (C.P ws) 0 + C.A (dq wc))
    have := mul_le_mul_of_nonneg_left hZ' pL
    linarith only [t, p5, a1, this]
  have n1 := C.nearOK_spec hn hZ' hw p2 hS
  have hl' := (Rat.cast_le (K := ℝ)).2 hl
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hl' hE'
  have w0 := hw.1
  have hσ : (C.σ : ℝ) = 1 ∨ (C.σ : ℝ) = -1 := by unfold RowCert.σ; split_ifs <;> norm_num
  have hσa : |(C.σ : ℝ)| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ2 : (C.σ : ℝ) * C.σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hV : |C.σ * w| = w := by rw [abs_mul, hσa, one_mul, abs_of_pos w0]
  have eP : pv (ws.map dq) Z = C.σ * pv (C.P ws) Z := by
    unfold RowCert.P; rw [pv_psmul, ← mul_assoc, hσ2, one_mul]
  have g0' : Fin64 (SL.word (ws.getD 0 0)) := g0
  have v0' : val (SL.word (ws.getD 0 0)) = dq (ws.getD 0 0) := v0
  refine sum_ulp (lw := C.lw) g0' fl ?_ ?_ (by rw [hV]; exact hw1)
  · rw [hV]; linarith only [hl', p1, (abs_le.1 n1).2]
  · refine le_trans ?_ hE'
    rw [v0', show (dq (ws.getD 0 0) : ℝ) + val (wk f ws z) - C.σ * w =
      (val (wk f ws z) - pv (wkPoly ws) Z) + (((dq (ws.getD 0 0) : ℝ) + pv (wkPoly ws) Z) - C.σ * w) by ring,
      pv_split hlen, eP, ← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add el ?_)
    rw [abs_mul, hσa, one_mul]; exact n1

/-! ## The first row around `-1/e` -/

/-- The check of the row with the center `0`: `h0 = -1`, `|S| ≤ L·|Z|`, and the polynomial of `w` less its slope `∓1`. -/
def row0OK (wc : ℕ) (ws : List ℕ) (C : RowCert) : Bool :=
  wkOK (C.rn * 2 ^ 216) C.ez ws C.Er && isFinW wc && isFinW (ws.getD 0 0) && decide (dq wc = 0) &&
    decide (C.k = 3 ∨ C.k = 4) && C.polyOK 0 ws && decide ((C.P ws).headD 0 = 1) &&
    decide ((C.P ws).tail.headD 0 = if C.k = 3 then -1 else 1) && decide (C.r * pabs (C.P ws).tail.tail C.r ≤ 1 / 2) &&
    decide (8 * C.L 0 ws ≤ C.η / 2 ^ 160) && decide (C.η ≤ 2 ^ 100) && decide (C.r ≤ 1 / 16) &&
    decide ((C.Er : ℚ) / 2 ^ 256 + C.η / 2 ^ 160 ≤ 1 / 2 ^ 54)

theorem row0OK_spec (f : Bool) {wc : ℕ} {ws : List ℕ} {C : RowCert} (h : row0OK wc ws C = true) {z : Binary64} {Z w : ℝ}
    (fz : Fin64 z) (hZ0 : 1 / 2 ^ 32 ≤ Z) (hZ : Z ≤ (C.rn : ℝ) / 2 ^ 40) (hz : |val z - Z| ≤ C.ez / 2 ^ 256)
    (hw : Eqn C.k Z w) (hw1 : w ≤ 2 ^ 63) :
    Fin64 (SL.word (ws.getD 0 0) + wk f ws z) ∧ |val (SL.word (ws.getD 0 0) + wk f ws z) - -w| ≤ ulp (-w) := by
  simp only [row0OK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, -⟩, f0⟩, -⟩, hk34⟩, hp⟩, hP0⟩, hP1⟩, hP2⟩, hL8⟩, hη⟩, hr16⟩, hE⟩ := h
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ0
  have hZa : |Z| = Z := abs_of_pos Z0
  have hlen : ws.length = 13 := by
    simp only [wkOK, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.1.1
  have hZ' : |Z| ≤ C.r := by rw [C.r_cast, hZa]; exact hZ
  obtain ⟨fl, el⟩ := wk_close f hk fz (Z := Z) (by
    rw [le_div_iff₀ (by positivity)] at hZ
    rw [hZa]; push_cast
    linarith only [hZ]) (by rwa [le_div_iff₀ (by positivity)] at hz)
  obtain ⟨g0, v0⟩ := of_decodes (decodes_dq f0)
  obtain ⟨p1, p2, pL, p3, p4, p5⟩ := C.polyOK_spec hp hZ'
  have hσ : C.σ = -1 := by unfold RowCert.σ; rw [ite_eq_right (by omega)]
  have hσr : (C.σ : ℝ) = -1 := by rw [hσ]; norm_num
  have hS : |Real.log (pv (C.P ws) Z) - pv (C.P ws) Z - (Real.log w - w)| ≤ C.L 0 ws * Z := by
    have he := hw.eq
    have a0 : C.A ((0 : ℚ) : ℝ) = 1 := by
      unfold RowCert.A; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    rw [pv_zero, hP0, a0, hσr, hZa, Rat.cast_zero, zero_add, Rat.cast_one, Real.log_one] at p5
    rw [hσr] at he
    refine le_trans (le_of_eq ?_) p5
    congr 1; linarith only [he]
  -- the polynomial is `1 ∓ Z·(1 - …)`
  have hq : |pv (C.P ws) Z - (1 + Z * (if C.k = 3 then -1 else 1))| ≤ Z / 2 := by
    have hd : ∃ q, C.P ws = 1 :: (if C.k = 3 then -1 else 1) :: q ∧ (C.P ws).tail.tail = q := by
      match h1 : C.P ws with
      | [] => rw [h1] at hP0; simp at hP0
      | [a] => rw [h1] at hP1; simp only [List.tail_cons, List.headD_nil] at hP1; split_ifs at hP1 <;> norm_num at hP1
      | a :: b :: q =>
        rw [h1] at hP0 hP1
        simp only [List.tail_cons, List.headD_cons] at hP0 hP1
        exact ⟨q, by rw [hP0, hP1], rfl⟩
    obtain ⟨q, e1, e2⟩ := hd
    rw [e2] at hP2
    have k := abs_pv_le hZ' q
    have k2 := (Rat.cast_le (K := ℝ)).2 hP2
    push_cast at k2
    have k3 : |Z * pv q Z| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hZ' k (abs_nonneg _) ((abs_nonneg _).trans hZ')).trans k2
    rw [e1, pv_cons, pv_cons, show ((1 : ℚ) : ℝ) + Z * (((if C.k = 3 then -1 else 1 : ℚ) : ℝ) + Z * pv q Z) -
      (1 + Z * (if C.k = 3 then -1 else 1)) = Z * (Z * pv q Z) by split_ifs <;> push_cast <;> ring, abs_mul, hZa]
    have := mul_le_mul_of_nonneg_left k3 Z0.le
    linarith only [this]
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have h8 := (Rat.cast_le (K := ℝ)).2 hL8
  have hr' := (Rat.cast_le (K := ℝ)).2 hr16
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at h8 hE' hr'
  have hη' : (C.η : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hη
  have ηs : (C.η : ℝ) / 2 ^ 160 ≤ Z / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hη', hZ0]
  have η0 : (0 : ℝ) ≤ C.η / 2 ^ 160 := by positivity
  have hZr : Z ≤ 1 / 16 := by rw [← hZa]; exact hZ'.trans hr'
  have w0 := hw.1
  set p := pv (C.P ws) Z
  set e := (C.η : ℝ) / 2 ^ 160
  have hB : (C.L 0 ws : ℝ) * Z ≤ e * Z / 8 := by
    have := mul_le_mul_of_nonneg_right h8 Z0.le; linarith only [this]
  have hw2 := hw.2
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hw2
  have n1 : |p - w| ≤ e ∧ 1 / 2 + 1 / 2 ^ 40 ≤ w := by
    rcases hk34 with k3 | k4
    · rw [ite_eq_left k3] at hw2 q1 q2
      have n : |p - w| ≤ e := near_lo p2 w0 hw2.2 (S := Real.log p - p - (Real.log w - w)) (by ring) hS η0 (m := 1 - Z / 4)
        (by linarith only [q2, ηs, Z0]) (by linarith only [Z0]) (by
          have a := mul_nonneg pL Z0.le
          have b : (C.L 0 ws : ℝ) * Z * (1 - Z / 4) ≤ C.L 0 ws * Z := by nlinarith only [a, Z0]
          linarith only [b, hB, mul_nonneg η0 Z0.le])
      exact ⟨n, by linarith only [(abs_le.1 n).2, q1, ηs, hZr]⟩
    · have k3 : C.k ≠ 3 := by omega
      rw [ite_eq_right k3] at hw2 q1 q2
      refine ⟨near_hi hw2.2 (S := Real.log p - p - (Real.log w - w)) (by ring) hS η0 (m := 1 + Z / 4)
        (by linarith only [q1, ηs, Z0]) (by linarith only [Z0]) ?_, by linarith only [hw2.2]⟩
      have a := mul_nonneg pL Z0.le
      have b : (C.L 0 ws : ℝ) * Z * (1 + Z / 4) ≤ C.L 0 ws * Z * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hZr]) a
      linarith only [b, hB]
  obtain ⟨n1, n2⟩ := n1
  have eP : pv (ws.map dq) Z = -p := by
    have : p = pv (C.P ws) Z := rfl
    rw [this]; unfold RowCert.P; rw [pv_psmul, hσr]; ring
  have g0' : Fin64 (SL.word (ws.getD 0 0)) := g0
  have v0' : val (SL.word (ws.getD 0 0)) = dq (ws.getD 0 0) := v0
  have hV : |(-w)| = w := by rw [abs_neg, abs_of_pos w0]
  refine sum_ulp (lw := 63) g0' fl (by rw [hV]; norm_num; linarith only [n2]) ?_ (by rw [hV]; exact hw1)
  rw [show (2 : ℝ) ^ 63 / 2 ^ 64 / 2 ^ 53 = 1 / 2 ^ 54 by norm_num]
  refine le_trans ?_ hE'
  rw [v0', show (dq (ws.getD 0 0) : ℝ) + val (wk f ws z) - -w =
    (val (wk f ws z) - pv (wkPoly ws) Z) + (((dq (ws.getD 0 0) : ℝ) + pv (wkPoly ws) Z) + w) by ring,
    pv_split hlen, eP, show -p + w = -(p - w) by ring]
  refine (abs_add_le _ _).trans (add_le_add el ?_)
  rw [abs_neg]; exact n1

end Mathri.Special.Lambertw0.F64
