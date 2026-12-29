/-
A row of the binary64 `digamma` (docs/digamma.md), with FMA or without: the kernel `Mathri.Erf.rowKerF` on the words
of the row against `ψ(c + z)`, `c = a/2^t` its center, from checks by computation:

* `rowOK`, `rowOK_spec`: within `E/2^100` for `z` between `(u - v)/2^s` and `(u + v)/2^s`, and a lower bound of `|ψ|`;
* `zeroOK`, `zeroOK_spec`: the row whose center is the double next to the zero of `ψ`, for `1/2^(k+1) ≤ |z| ≤ 1/2^k`, an
  error relative to `|z|`.
-/
module

public import Mathri.Special.Digamma.Encl
public import Mathri.Special.Digamma.Tay
public import Mathri.Special.F64.RowTay
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.Digamma.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Special.F64 Mathri.Poly FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the checks of a row are given. The center is `a/2^t`, `z` is between `(u - v)/2^s` and `(u + v)/2^s`, below
`b/2^s`; `Z` and `z` are the Taylor coefficients (`tayOK`), `E1` the error of the polynomial in `2^-160·|z|`,
`y` is `2^120·ψ(c)`; `Er`, `Lm` are the bounds of the rounding errors and of the low part in `2^-256`, `E` the whole error and
`lo` the least `|ψ|`, in `2^-100`. -/
structure RowCert where
  t : ℕ
  a : ℕ
  s : ℕ
  u : ℤ
  v : ℤ
  b : ℕ
  Z : List ℤ
  z : ℤ
  E1 : ℕ
  y : ℤ
  Er : ℕ
  Lm : ℕ
  E : ℕ
  lo : ℕ

/-- The bounds of `z` for the check of the rounding errors: `|z| ≤ b/2^s`, a multiple of `2^-g`. -/
def zAV (s b g : ℕ) : SL.AV := ⟨b * 2 ^ (256 - s), 0, 0, 0, g⟩

theorem zAV_good {s b g : ℕ} (hs : s ≤ 256) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ (b : ℝ) / 2 ^ s)
    (hg : ∃ k : ℤ, val z * 2 ^ g = k) : (zAV s b g).Good 1 z (val z) := by
  refine ⟨fz, ?_, by simp [zAV, mul_nonneg (abs_nonneg _) SL.S_pos.le], by simp [zAV], fun _ => hg⟩
  rw [SL.S_eq]; unfold zAV; push_cast
  have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
  rw [pow_zero, mul_one]
  refine this.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc]; congr 1
  rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hs]

/-- The polynomial and the constant of a row. -/
def polyOK (ws : List ℕ) (C : RowCert) : Bool :=
  tayOK C.t C.a 48 C.b C.s C.Z C.z && rowTayOK ws (alt C.Z) C.s C.u C.v C.E1 &&
    psiNear 120 C.t C.a 200 80 160 (2 ^ 10) C.y (2 ^ 13) &&
    decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) && decide (C.b ≤ 2 ^ C.s ∧ C.s ≤ 256)

/-- The error of the constant. -/
def errC (ws : List ℕ) (C : RowCert) : ℚ :=
  |dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 107

/-- The error of the polynomial, relative to `|z|`. -/
def errP (C : RowCert) : ℚ := C.E1 / 2 ^ 160 + 4 / 2 ^ 64

/-- The check of a row. -/
def rowOK (ws : List ℕ) (C : RowCert) : Bool :=
  polyOK ws C && rowKerOK2 rowCfg (zAV C.s C.b 112) (zAV C.s C.b 112) ws 0 C.Er C.Lm &&
    decide ((C.Er : ℚ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C ≤ C.E / 2 ^ 100) &&
    decide (C.E ≤ 2 ^ 44) && decide (C.Lm ≤ 2 ^ 247) &&
    decide (C.lo = 0 ∨ (C.lo : ℚ) / 2 ^ 100 + 1 / 2 ^ 107 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + C.b / 2 ^ C.s * errP C ≤ |(C.y : ℚ)| / 2 ^ 120)

theorem polyOK_spec {ws : List ℕ} {C : RowCert} (h : polyOK ws C = true) {z : Binary64}
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    ws.length = 12 ∧ |val z| ≤ (C.b : ℝ) / 2 ^ C.s ∧ |val z| ≤ 1 ∧
      |wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        errC ws C + |val z| * errP C ∧
      |psi ((C.a : ℝ) / 2 ^ C.t) - C.y / 2 ^ 120| ≤ 1 / 2 ^ 107 ∧
      |psi ((C.a : ℝ) / 2 ^ C.t + val z) - psi ((C.a : ℝ) / 2 ^ C.t) - pv (rowPoly ws) (val z)| ≤ |val z| * errP C := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht, hr⟩, hy⟩, hl⟩, f0⟩, f1⟩, b1⟩, b2⟩, b3, -⟩ := h
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have b3' : (C.b : ℝ) ≤ 2 ^ C.s := by exact_mod_cast b3
  have hz : |val z| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans h1,
      h2.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
  have hz1 : |val z| ≤ 1 := hz.trans (by rw [div_le_one hs]; exact b3')
  have k1 := tayOK_spec ht hz
  have k2 := rowTayOK_spec hr h1 h2
  have k3 := psiNear_spec hy
  have hfin : rowFin ws = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hr; exact hr.1.1
  have eR : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have := rowP_eq hfin (z := val z) (σ := 1); rwa [one_mul, one_mul] at this
  rw [wv_dq f0, wv_dq f1, eR]
  have k3' : |psi ((C.a : ℝ) / 2 ^ C.t) - C.y / 2 ^ 120| ≤ 1 / 2 ^ 107 := k3.trans (by norm_num)
  have eC : ((errC ws C : ℚ) : ℝ) = |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 107 := by
    unfold errC; push_cast; ring
  have eP : ((errP C : ℚ) : ℝ) = (C.E1 : ℝ) / 2 ^ 160 + 4 / 2 ^ 64 := by unfold errP; push_cast; ring
  rw [eC, eP]
  set P := pv (rowPoly ws) (val z)
  set c := (C.a : ℝ) / 2 ^ C.t
  have k4 : |psi (c + val z) - psi c - P| ≤ |val z| * ((C.E1 : ℝ) / 2 ^ 160 + 4 / 2 ^ 64) := by
    rw [show psi (c + val z) - psi c - P = (psi (c + val z) - psi c - val z * (ev (alt C.Z) (val z) / 2 ^ 100)) -
      (P - val z * (ev (alt C.Z) (val z) / 2 ^ 100)) by ring, mul_add]
    refine (abs_sub _ _).trans ?_
    linarith only [k1, k2]
  refine ⟨hl, hz, hz1, ?_, k3', k4⟩
  rw [show (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + P - psi (c + val z) =
    (dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120) - (psi c - C.y / 2 ^ 120) - (psi (c + val z) - psi c - P) by ring]
  refine (abs_sub _ _).trans ?_
  have := abs_sub ((dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120) (psi c - C.y / 2 ^ 120)
  linarith only [this, k3', k4]

/-- **A row**: the pair `s + l` within `E/2^100` of `ψ(c + z)`. -/
theorem rowOK_spec (f : Bool) {ws : List ℕ} {C : RowCert} (h : rowOK ws C = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤ C.E / 2 ^ 100 ∧
      |val (rowKerF f ws z z).2| ≤ 1 / 2 ^ 9 ∧ (C.E : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 56 ∧
      (C.lo : ℝ) / 2 ^ 100 ≤ |psi ((C.a : ℝ) / 2 ^ C.t + val z)| := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hk⟩, hE⟩, hE2⟩, hL⟩, hlo⟩ := h
  have hs256 : C.s ≤ 256 := by
    simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, hz1, k1, k2, k3⟩ := polyOK_spec hp h1 h2
  have g := zAV_good hs256 fz hz hg
  obtain ⟨fs, fl, r1, r2⟩ := kerF_close f rowCfg_ok (by norm_num) hl hk g g hz1
  rw [pow_zero, mul_one] at r1 r2
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hPa := abs_pv_le (r := C.b / 2 ^ C.s) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  have hL' : (C.Lm : ℝ) ≤ 2 ^ 247 := by exact_mod_cast hL
  have hE2' : (C.E : ℝ) ≤ 2 ^ 44 := by exact_mod_cast hE2
  refine ⟨fs, fl, ?_, r2.trans ?_, ?_, ?_⟩
  · rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, k1, hE', m1]
  · refine (div_le_div_of_nonneg_right hL' (by positivity)).trans (by norm_num)
  · refine (div_le_div_of_nonneg_right hE2' (by positivity)).trans (by norm_num)
  · rcases hlo with h0 | hlo
    · rw [h0, Nat.cast_zero, zero_div]; exact abs_nonneg _
    have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast at hlo'
    set c := (C.a : ℝ) / 2 ^ C.t
    set P := pv (rowPoly ws) (val z)
    have e : (C.y : ℝ) / 2 ^ 120 = psi (c + val z) - (psi c - C.y / 2 ^ 120) - (psi (c + val z) - psi c - P) - P := by ring
    have t1 := abs_sub (psi (c + val z) - (psi c - C.y / 2 ^ 120) - (psi (c + val z) - psi c - P)) P
    have t2 := abs_sub (psi (c + val z) - (psi c - C.y / 2 ^ 120)) (psi (c + val z) - psi c - P)
    have t3 := abs_sub (psi (c + val z)) (psi c - C.y / 2 ^ 120)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, t3, k2, k3, m1, hlo', hPa]

/-! ## Near the zero -/

/-- The bounds of `1/2^(k+1) ≤ |z| ≤ 1/2^k`, a multiple of `2^-52`. -/
def zoAV (k : ℕ) : SL.AV := ⟨2 ^ (256 - k), 2 ^ (255 - k), 0, 0, 52⟩

theorem zoAV_good {k : ℕ} (hk : k ≤ 255) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 2 ^ k)
    (hz' : 1 / 2 ^ (k + 1) ≤ |val z|) (hg : ∃ n : ℤ, val z * 2 ^ 52 = n) : (zoAV k).Good 1 z (val z) := by
  have e1 : (2 : ℝ) ^ (256 - k) = 1 / 2 ^ k * 2 ^ 256 := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  have e2 : (2 : ℝ) ^ (255 - k) = 1 / 2 ^ (k + 1) * 2 ^ 256 := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  refine ⟨fz, ?_, ?_, by simp [zoAV], fun _ => hg⟩
  · rw [SL.S_eq]; unfold zoAV; push_cast
    rw [pow_zero, mul_one, e1]; exact mul_le_mul_of_nonneg_right hz (by positivity)
  · rw [SL.S_eq]; unfold zoAV; push_cast
    rw [pow_zero, mul_one, e2]; exact mul_le_mul_of_nonneg_right hz' (by positivity)

/-- The check for one `k`: the error is below `2^-54` of `|ψ|`, `|ψ(c + z)| ≥ g·|z| - |ψ(c)|` with `g = m/2^10`. -/
def zeroOK (ws : List ℕ) (C : RowCert) (m : ℕ) (k Er Lm : ℕ) : Bool :=
  decide (k ≤ 255) && rowKerOK2 rowCfg (zoAV k) (zoAV k) ws 0 Er Lm &&
    decide (((Er : ℚ) / 2 ^ 256 + errC ws C) * 2 ^ (k + 1) + errP C ≤
      1 / 2 ^ 54 * (m / 2 ^ 10 - errP C - (|(C.y : ℚ)| / 2 ^ 120 + 1 / 2 ^ 107) * 2 ^ (k + 1)))

/-- `|p(z)| ≥ g·|z|` for the polynomial of the row. -/
def slopeOK (ws : List ℕ) (C : RowCert) (m : ℕ) : Bool :=
  match rowPoly ws with
  | _ :: q1 :: qs => decide ((m : ℚ) / 2 ^ 10 + C.b / 2 ^ C.s * pabs qs (C.b / 2 ^ C.s) ≤ q1)
  | _ => false

theorem slopeOK_spec {ws : List ℕ} {C : RowCert} {m : ℕ} (h : slopeOK ws C m = true) {z : ℝ}
    (hz : |z| ≤ (C.b : ℝ) / 2 ^ C.s) : (m : ℝ) / 2 ^ 10 * |z| ≤ |pv (rowPoly ws) z| := by
  have h0 : (rowPoly ws).headD 0 = 0 := rfl
  unfold slopeOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i q0 q1 qs heq
  rw [heq] at h0 ⊢
  obtain rfl : q0 = 0 := h0
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have hP := abs_pv_le (r := C.b / 2 ^ C.s) (s := z) (by push_cast; exact hz) qs
  rw [pv_cons, pv_cons, Rat.cast_zero, zero_add, abs_mul, mul_comm _ |z|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg z)
  have t := abs_sub_abs_le_abs_sub (q1 : ℝ) (-(z * pv qs z))
  rw [abs_neg, sub_neg_eq_add, abs_mul] at t
  have m1 := mul_le_mul hz hP (abs_nonneg _) (by positivity)
  linarith only [t, m1, h', le_abs_self (q1 : ℝ)]

/-- **Near the zero**: `s + l` within `2^-54·|ψ|`. -/
theorem zeroOK_spec (f : Bool) {ws : List ℕ} {C : RowCert} {m k Er Lm : ℕ} (hp : polyOK ws C = true)
    (hm : slopeOK ws C m = true) (h : zeroOK ws C m k Er Lm = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ n : ℤ, val z * 2 ^ 52 = n) (hk1 : |val z| ≤ 1 / 2 ^ k) (hk2 : 1 / 2 ^ (k + 1) ≤ |val z|)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        1 / 2 ^ 54 * |psi ((C.a : ℝ) / 2 ^ C.t + val z)| := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hr⟩, hE⟩ := h
  obtain ⟨hl, hz, hz1, k1, k2, k3⟩ := polyOK_spec hp h1 h2
  have g := zoAV_good hk fz hk1 hk2 hg
  obtain ⟨fs, fl, r1, -⟩ := kerF_close f rowCfg_ok (by norm_num) hl hr g g hz1
  rw [pow_zero, mul_one] at r1
  refine ⟨fs, fl, ?_⟩
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hs := slopeOK_spec hm hz
  rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
  refine (abs_add_le _ _).trans ((add_le_add r1 k1).trans ?_)
  set c := (C.a : ℝ) / 2 ^ C.t
  set P := pv (rowPoly ws) (val z)
  have low : (m : ℝ) / 2 ^ 10 * |val z| - |val z| * errP C - (|(C.y : ℝ)| / 2 ^ 120 + 1 / 2 ^ 107) ≤ |psi (c + val z)| := by
    have e : P = psi (c + val z) - (psi (c + val z) - psi c - P) - (psi c - C.y / 2 ^ 120) - C.y / 2 ^ 120 := by ring
    have t1 := abs_sub (psi (c + val z) - (psi (c + val z) - psi c - P) - (psi c - C.y / 2 ^ 120)) ((C.y : ℝ) / 2 ^ 120)
    have t2 := abs_sub (psi (c + val z) - (psi (c + val z) - psi c - P)) (psi c - C.y / 2 ^ 120)
    have t3 := abs_sub (psi (c + val z)) (psi (c + val z) - psi c - P)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, t3, k2, k3, hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num))
  have hw : 1 ≤ 2 ^ (k + 1) * |val z| := by
    rw [div_le_iff₀ (by positivity)] at hk2; linarith only [hk2]
  have hA : 0 ≤ (Er : ℝ) / 2 ^ 256 + errC ws C := by
    have : (0 : ℝ) ≤ errC ws C := by unfold errC; push_cast; positivity
    positivity
  have hB : 0 ≤ |(C.y : ℝ)| / 2 ^ 120 + 1 / 2 ^ 107 := by positivity
  have p1 := mul_le_mul_of_nonneg_left hw hA
  have p2 := mul_le_mul_of_nonneg_left hw hB
  have p3 := mul_le_mul_of_nonneg_right hE' (abs_nonneg (val z))
  linarith only [p1, p2, p3]

/-! ## The cells -/

/-- Whether the row `j`, of the arguments from the word `(0x3ff0 + j)·2^48` on, has them all between its ends, `2^-40`
apart, and the words `12` and `13` are `c` and `c - 1`; `|z| ≤ c/20`. -/
def rngOK (j w12 w13 : ℕ) (C : RowCert) : Bool :=
  decide (20 * (C.b * 2 ^ C.t) ≤ C.a * 2 ^ C.s ∧ 2 ^ C.t ≤ C.a) && isFinW w12 && isFinW w13 && decide (dq w12 = C.a / 2 ^ C.t) && decide (dq w13 = C.a / 2 ^ C.t - 1) &&
    decide (((C.u : ℚ) - C.v) / 2 ^ C.s + 1 / 2 ^ 40 ≤ dq ((0x3ff0 + j) * 2 ^ 48) - C.a / 2 ^ C.t) &&
    decide (dq ((0x3ff0 + (j + 1)) * 2 ^ 48) - C.a / 2 ^ C.t ≤ ((C.u : ℚ) + C.v) / 2 ^ C.s - 1 / 2 ^ 40)

/-- A regular row: `E` is below `2^-54` of the least `|ψ|`. -/
def cellOK (j : ℕ) (ws : List ℕ) (w12 w13 : ℕ) (C : RowCert) : Bool :=
  rowOK ws C && rngOK j w12 w13 C && decide (2 ^ 54 * C.E ≤ C.lo)

end Mathri.Special.Digamma.F64
