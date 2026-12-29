/-
A row of the kernel `Mathri.Erf.rowKerF` for any function `F` around a center `c`, from what is known of `F` there
(`Tay`: its value and a Taylor polynomial with integer coefficients) and checks by computation:

* `rowOK`, `rowOK_spec`: the kernel's pair within `E/2^100` for `z` between `(u - v)/2^s` and `(u + v)/2^s`, and a
  lower bound of `|F|`;
* `zeroOK`, `zeroOK_spec`: the row whose center is the double next to a zero of `F`, for `1/2^(k+1) ≤ |z| ≤ 1/2^k`, an
  error relative to `|z|`;
* `rngOK`: the row's words of its center, and the arguments it serves.

`Mathri.Special.F64.LogRow` has the same for a function given by a power series and a logarithm.
-/
module

public import Mathri.Special.F64.LogRow
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.F64.TayRow

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Special.F64 Mathri.Poly FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the checks of a row are given: `z` is between `(u - v)/2^s` and `(u + v)/2^s`, below `b/2^s`; `S` are the
coefficients of `(F(c + z) - F(c))/z` in `2^-100`, `E1` the error of the row's polynomial against them in `2^-160·|z|`,
`y` is `2^120·F(c)`; `Er`, `Lm` are the bounds of the rounding errors and of the low part in `2^-256`, `E` the whole error
and `lo` the least `|F|`, in `2^-100`. -/
structure RowC where
  s : ℕ
  u : ℤ
  v : ℤ
  b : ℕ
  S : List ℤ
  E1 : ℕ
  y : ℤ
  Er : ℕ
  Lm : ℕ
  E : ℕ
  lo : ℕ

/-- What is known of `F` around `c`. -/
structure Tay (F : ℝ → ℝ) (c : ℝ) (C : RowC) : Prop where
  cen : |F c - C.y / 2 ^ 120| ≤ 1 / 2 ^ 107
  tay : ∀ z : ℝ, ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ z → z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s →
    |F (c + z) - F c - z * (ev C.S z / 2 ^ 100)| ≤ |z| * (4 / 2 ^ 64)

/-- The polynomial and the constant of a row. -/
def polyOK (ws : List ℕ) (C : RowC) : Bool :=
  rowTayOK ws C.S C.s C.u C.v C.E1 &&
    decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) && decide (C.b ≤ 2 ^ C.s ∧ C.s ≤ 256)

/-- The error of the constant. -/
def errC (ws : List ℕ) (C : RowC) : ℚ :=
  |dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 107

/-- The error of the polynomial, relative to `|z|`. -/
def errP (C : RowC) : ℚ := C.E1 / 2 ^ 160 + 4 / 2 ^ 64

/-- The check of a row. -/
def rowOK (ws : List ℕ) (C : RowC) : Bool :=
  polyOK ws C && LogRow.rowKerOKW2 rowCfg (LogRow.zAV C.s C.b 112) (LogRow.zAV C.s C.b 112) ws 0 C.Er C.Lm &&
    decide ((C.Er : ℚ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C ≤ C.E / 2 ^ 100) &&
    decide (C.lo = 0 ∨ (C.lo : ℚ) / 2 ^ 100 + 1 / 2 ^ 107 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + C.b / 2 ^ C.s * errP C ≤
      |(C.y : ℚ)| / 2 ^ 120)

theorem polyOK_spec {F : ℝ → ℝ} {c : ℝ} {ws : List ℕ} {C : RowC} (hF : Tay F c C) (h : polyOK ws C = true) {z : Binary64}
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    ws.length = 12 ∧ |val z| ≤ (C.b : ℝ) / 2 ^ C.s ∧ |val z| ≤ 1 ∧
      |wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - F (c + val z)| ≤ errC ws C + |val z| * errP C ∧
      |F (c + val z) - C.y / 2 ^ 120 - pv (rowPoly ws) (val z)| ≤ 1 / 2 ^ 107 + |val z| * errP C := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hr, hl⟩, f0⟩, f1⟩, b1⟩, b2⟩, b3, -⟩ := h
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have b3' : (C.b : ℝ) ≤ 2 ^ C.s := by exact_mod_cast b3
  have hz : |val z| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans h1,
      h2.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
  have hz1 : |val z| ≤ 1 := hz.trans (by rw [div_le_one hs]; exact b3')
  have k0 := hF.cen
  have k1 := hF.tay _ h1 h2
  have k2 := rowTayOK_spec hr h1 h2
  have hfin : rowFin ws = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hr; exact hr.1.1
  have eR : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have := rowP_eq hfin (z := val z) (σ := 1); rwa [one_mul, one_mul] at this
  rw [wv_dq f0, wv_dq f1, eR]
  have eC : ((errC ws C : ℚ) : ℝ) = |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 107 := by
    unfold errC; push_cast; ring
  have eP : ((errP C : ℚ) : ℝ) = (C.E1 : ℝ) / 2 ^ 160 + 4 / 2 ^ 64 := by unfold errP; push_cast; ring
  rw [eC, eP]
  set Pz := pv (rowPoly ws) (val z)
  have k4 : |F (c + val z) - C.y / 2 ^ 120 - Pz| ≤ 1 / 2 ^ 107 + |val z| * ((C.E1 : ℝ) / 2 ^ 160 + 4 / 2 ^ 64) := by
    rw [show F (c + val z) - C.y / 2 ^ 120 - Pz = (F c - C.y / 2 ^ 120) + (F (c + val z) - F c - val z * (ev C.S (val z) / 2 ^ 100)) -
      (Pz - val z * (ev C.S (val z) / 2 ^ 100)) by ring, mul_add]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith only [k0, k1, k2]
  refine ⟨hl, hz, hz1, ?_, k4⟩
  rw [show (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + Pz - F (c + val z) =
    (dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120) - (F (c + val z) - C.y / 2 ^ 120 - Pz) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [k4]

/-- **A row**: the pair `s + l` within `E/2^100` of `F(c + z)`. -/
theorem rowOK_spec {F : ℝ → ℝ} {c : ℝ} (f : Bool) {ws : List ℕ} {C : RowC} (hF : Tay F c C) (h : rowOK ws C = true)
    {z : Binary64} (fz : Fin64 z) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - F (c + val z)| ≤ C.E / 2 ^ 100 ∧
      (C.lo : ℝ) / 2 ^ 100 ≤ |F (c + val z)| := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hk⟩, hE⟩, hlo⟩ := h
  have hs256 : C.s ≤ 256 := by
    simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, hz1, k1, k3⟩ := polyOK_spec hF hp h1 h2
  have g := LogRow.zAV_good hs256 fz hz hg
  obtain ⟨fs, fl, r1, -⟩ := LogRow.kerW_close f rowCfg_ok (by norm_num) hl hk g g hz1
  rw [pow_zero, mul_one] at r1
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hPa := abs_pv_le (r := C.b / 2 ^ C.s) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  refine ⟨fs, fl, ?_, ?_⟩
  · rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, k1, hE', m1]
  · rcases hlo with h0 | hlo
    · rw [h0, Nat.cast_zero, zero_div]; exact abs_nonneg _
    have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast at hlo'
    set p := pv (rowPoly ws) (val z)
    have e : (C.y : ℝ) / 2 ^ 120 = F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - p) - p := by ring
    have t1 := abs_sub (F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - p)) p
    have t2 := abs_sub (F (c + val z)) (F (c + val z) - C.y / 2 ^ 120 - p)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, k3, m1, hlo', hPa]

/-! ## Near a zero -/

/-- The check for one `k`: the error is below `2^-54` of `|F|`, `|F(c + z)| ≥ g·|z| - |F(c)|` with `g = m/2^10`. -/
def zeroOK (ws : List ℕ) (C : RowC) (m : ℕ) (k Er Lm : ℕ) : Bool :=
  decide (k ≤ 255) && LogRow.rowKerOKW2 rowCfg (LogRow.zoAV k) (LogRow.zoAV k) ws 0 Er Lm &&
    decide (((Er : ℚ) / 2 ^ 256 + errC ws C) * 2 ^ (k + 1) + errP C ≤
      1 / 2 ^ 54 * (m / 2 ^ 10 - errP C - (|(C.y : ℚ)| / 2 ^ 120 + 1 / 2 ^ 107) * 2 ^ (k + 1)))

/-- `|p(z)| ≥ g·|z|` for the polynomial of the row. -/
def slopeOK (ws : List ℕ) (C : RowC) (m : ℕ) : Bool :=
  match rowPoly ws with
  | _ :: q1 :: qs => decide ((m : ℚ) / 2 ^ 10 + C.b / 2 ^ C.s * pabs qs (C.b / 2 ^ C.s) ≤ |q1|)
  | _ => false

theorem slopeOK_spec {ws : List ℕ} {C : RowC} {m : ℕ} (h : slopeOK ws C m = true) {z : ℝ}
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
  linarith only [t, m1, h']

/-- **Near a zero**: `s + l` within `2^-54·|F|`. -/
theorem zeroOK_spec {F : ℝ → ℝ} {c : ℝ} (f : Bool) {ws : List ℕ} {C : RowC} (hF : Tay F c C) {m k Er Lm : ℕ}
    (hp : polyOK ws C = true) (hm : slopeOK ws C m = true) (h : zeroOK ws C m k Er Lm = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ n : ℤ, val z * 2 ^ 54 = n) (hk1 : |val z| ≤ 1 / 2 ^ k) (hk2 : 1 / 2 ^ (k + 1) ≤ |val z|)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - F (c + val z)| ≤ 1 / 2 ^ 54 * |F (c + val z)| := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hr⟩, hE⟩ := h
  obtain ⟨hl, hz, hz1, k1, k3⟩ := polyOK_spec hF hp h1 h2
  have g := LogRow.zoAV_good hk fz hk1 hk2 hg
  obtain ⟨fs, fl, r1, -⟩ := LogRow.kerW_close f rowCfg_ok (by norm_num) hl hr g g hz1
  rw [pow_zero, mul_one] at r1
  refine ⟨fs, fl, ?_⟩
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hs := slopeOK_spec hm hz
  rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
  refine (abs_add_le _ _).trans ((add_le_add r1 k1).trans ?_)
  set P := pv (rowPoly ws) (val z)
  have low : (m : ℝ) / 2 ^ 10 * |val z| - |val z| * errP C - (|(C.y : ℝ)| / 2 ^ 120 + 1 / 2 ^ 107) ≤ |F (c + val z)| := by
    have e : P = F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - P) - C.y / 2 ^ 120 := by ring
    have t1 := abs_sub (F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - P)) ((C.y : ℝ) / 2 ^ 120)
    have t2 := abs_sub (F (c + val z)) (F (c + val z) - C.y / 2 ^ 120 - P)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, k3, hs]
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

/-! ## The arguments of a row -/

/-- Whether the word `wc` of the row is its center `c`, and `[l + 2^-40, r - 2^-40]` around it covers the arguments
between `lo` and `hi`. -/
def rngOK (wc : ℕ) (c lo hi : ℚ) (C : RowC) : Bool :=
  isFinW wc && decide (dq wc = c) && decide (((C.u : ℚ) - C.v) / 2 ^ C.s + 1 / 2 ^ 40 ≤ lo - c) &&
    decide (hi - c ≤ ((C.u : ℚ) + C.v) / 2 ^ C.s - 1 / 2 ^ 40)

/-- A regular row: `E` is below `2^-54` of the least `|F|`. -/
def cellOK (ws : List ℕ) (wc : ℕ) (c lo hi : ℚ) (C : RowC) : Bool :=
  rowOK ws C && rngOK wc c lo hi C && decide (2 ^ 54 * C.E ≤ C.lo)

theorem rngOK_spec {wc : ℕ} {c lo hi : ℚ} {C : RowC} (h : rngOK wc c lo hi C = true) :
    Fin64 (SL.word wc) ∧ val (SL.word wc) = c ∧ ∀ x : ℝ, (lo : ℝ) - 1 / 2 ^ 40 ≤ x → x ≤ hi + 1 / 2 ^ 40 →
      ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ x - c ∧ x - c ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s := by
  simp only [rngOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨f, v⟩, u1⟩, u2⟩ := h
  obtain ⟨g, w⟩ := of_decodes (decodes_dq f)
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  push_cast at u1' u2'
  refine ⟨g, by rw [← v]; exact w, fun x h1 h2 => ⟨?_, ?_⟩⟩
  · linarith only [u1', h1]
  · linarith only [u2', h2]

/-- **A regular row**, with its sum of the two parts rounded once left to the caller. -/
theorem cellOK_spec {F : ℝ → ℝ} {c lo hi : ℚ} (f : Bool) {ws : List ℕ} {wc : ℕ} {C : RowC} (hF : Tay F c C)
    (h : cellOK ws wc c lo hi C = true) {z : Binary64} (fz : Fin64 z) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (h1 : (lo : ℝ) - 1 / 2 ^ 40 ≤ c + val z) (h2 : c + val z ≤ (hi : ℝ) + 1 / 2 ^ 40) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - F (c + val z)| ≤ 1 / 2 ^ 54 * |F (c + val z)| := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hg'⟩, hE⟩ := h
  obtain ⟨k1, k2⟩ := (rngOK_spec hg').2.2 _ h1 h2
  rw [add_sub_cancel_left] at k1 k2
  obtain ⟨a1, a2, a3, a4⟩ := rowOK_spec f hF hr fz hg k1 k2
  refine ⟨a1, a2, a3.trans ((le_trans ?_ (mul_le_mul_of_nonneg_left a4 (by norm_num))))⟩
  have hE' : (2 : ℝ) ^ 54 * C.E ≤ C.lo := by exact_mod_cast hE
  linarith only [hE']

end Mathri.Special.F64.TayRow
