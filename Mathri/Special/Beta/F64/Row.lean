/-
A row of the table of `log Γ` for the binary64 `beta` and `lbeta` (docs/beta64.md), with FMA or without: the kernel
`Mathri.Erf.rowKerF` on the words of the row against `log Γ(c + z)`, `c = a/2^t` its center, from checks by computation
(`rowOK`, `rowOK_spec`): within `E/2^100` for `z` between `(u - v)/2^s` and `(u + v)/2^s`.
-/
module

public import Mathri.Special.Beta.F64.Tay
public import Mathri.Special.Digamma.F64.Row

@[expose] public section

namespace Mathri.Special.Beta.F64

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Special.F64 Mathri.Poly FloatLib.Floats
open Mathri.Special.Digamma.F64 (zAV zAV_good)

set_option exponentiation.threshold 2000

/-- What the checks of a row are given. The center is `a/2^t`, `z` is between `(u - v)/2^s` and `(u + v)/2^s`, below
`b/2^s`; `Z`, `z`, `y1`, `W` are the coefficients (`lgTayOK`), `E1` the error of the polynomial in `2^-160·|z|`,
`y` is `2^120·log Γ(c)`; `Er`, `Lm` are the bounds of the rounding errors and of the low part in `2^-256`, `E` the whole
error in `2^-100`. -/
structure RowCert where
  t : ℕ
  a : ℕ
  s : ℕ
  u : ℤ
  v : ℤ
  b : ℕ
  Z : List ℤ
  z : ℤ
  y1 : ℤ
  W : List ℤ
  E1 : ℕ
  y : ℤ
  Er : ℕ
  Lm : ℕ
  E : ℕ

/-- The polynomial and the constant of a row. -/
def polyOK (ws : List ℕ) (C : RowCert) : Bool :=
  lgTayOK C.t C.a 48 C.b C.s C.Z C.z C.y1 C.W && rowTayOK ws C.W C.s C.u C.v C.E1 && lgNear C.t C.a C.y &&
    decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) && decide (C.b ≤ 2 ^ C.s ∧ C.s ≤ 256)

/-- The error of the constant. -/
def errC (ws : List ℕ) (C : RowCert) : ℚ :=
  |dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 80

/-- The error of the polynomial, relative to `|z|`. -/
def errP (C : RowCert) : ℚ := C.E1 / 2 ^ 160 + 3 / 2 ^ 64

/-- `c1h + 2·k0·z` against `ψ(c + z)`: within `1/(64·c)`. -/
def slopeOK (ws : List ℕ) (C : RowCert) : Bool :=
  isFinW (ws.getD 0 0) && isFinW (ws.getD 2 0) && Nat.beq (z160 (dq (ws.getD 0 0))).den 1 &&
    Nat.beq (z160 (2 * dq (ws.getD 2 0))).den 1 && decide (2 ^ 98 * C.a ≤ 2 ^ (154 + C.t)) &&
    decide (|dq (ws.getD 0 0)| ≤ 4 ∧ |dq (ws.getD 2 0)| ≤ 4) &&
    force (add [(z160 (dq (ws.getD 0 0))).num, (z160 (2 * dq (ws.getD 2 0))).num] (smul (-2 ^ 60) (dL 1 C.W))) fun D =>
      supIv C.s C.u C.v D (2 ^ (154 + C.t) / C.a - 2 ^ 98)

/-- The check of a row. -/
def rowOK (ws : List ℕ) (C : RowCert) : Bool :=
  polyOK ws C && rowKerOK2 rowCfg (zAV C.s C.b 122) (zAV C.s C.b 122) ws 0 C.Er C.Lm &&
    decide ((C.Er : ℚ) / 2 ^ 256 + errC ws C + C.b / 2 ^ C.s * errP C ≤ C.E / 2 ^ 100) &&
    slopeOK ws C && decide (C.Lm ≤ 135 * 2 ^ 242)

theorem polyOK_spec {ws : List ℕ} {C : RowCert} (h : polyOK ws C = true) {z : Binary64}
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    ws.length = 12 ∧ |val z| ≤ (C.b : ℝ) / 2 ^ C.s ∧ |val z| ≤ 1 ∧
      |wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - lG ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        errC ws C + |val z| * errP C := by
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
  have k1 := lgTayOK_spec ht hz
  have k2 := rowTayOK_spec hr h1 h2
  have k3 := lgNear_spec hy
  have hfin : rowFin ws = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hr; exact hr.1.1
  have eR : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have := rowP_eq hfin (z := val z) (σ := 1); rwa [one_mul, one_mul] at this
  rw [wv_dq f0, wv_dq f1, eR]
  have eC : ((errC ws C : ℚ) : ℝ) = |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + 1 / 2 ^ 80 := by
    unfold errC; push_cast; ring
  have eP : ((errP C : ℚ) : ℝ) = (C.E1 : ℝ) / 2 ^ 160 + 3 / 2 ^ 64 := by unfold errP; push_cast; ring
  refine ⟨hl, hz, hz1, ?_⟩
  rw [eC, eP, mul_add]
  set P := pv (rowPoly ws) (val z)
  set c := (C.a : ℝ) / 2 ^ C.t
  set Q := val z * (ev C.W (val z) / 2 ^ 100)
  rw [show (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + P - lG (c + val z) =
    (dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120) - (lG c - C.y / 2 ^ 120) + ((P - Q) - (lG (c + val z) - lG c - Q)) by ring]
  have t1 := abs_add_le (((dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120) - (lG c - C.y / 2 ^ 120))
    ((P - Q) - (lG (c + val z) - lG c - Q))
  have t2 := abs_sub ((dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120) (lG c - C.y / 2 ^ 120)
  have t3 := abs_sub (P - Q) (lG (c + val z) - lG c - Q)
  linarith only [t1, t2, t3, k1, k2, k3]

private theorem z160_num {q : ℚ} (h : Nat.beq (z160 q).den 1 = true) : (((z160 q).num : ℤ) : ℝ) = q * 2 ^ 160 := by
  have hd : (z160 q).den = 1 := Nat.eq_of_beq_eq_true h
  have : ((z160 q).num : ℚ) = z160 q := by
    conv_rhs => rw [← Rat.num_div_den (z160 q), hd]
    simp
  have := congrArg (Rat.cast (K := ℝ)) this
  rw [Rat.cast_intCast] at this
  rw [this]; unfold z160; push_cast; ring

/-- **The slope**. -/
theorem slopeOK_spec {ws : List ℕ} {C : RowCert} (h : slopeOK ws C = true) (hp : polyOK ws C = true) {z : ℝ}
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ z) (h2 : z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) (hz : |z| ≤ (C.b : ℝ) / 2 ^ C.s) :
    |wv (ws.getD 0 0) + 2 * wv (ws.getD 2 0) * z - Mathri.Special.Digamma.psi ((C.a : ℝ) / 2 ^ C.t + z)| ≤
      1 / (64 * ((C.a : ℝ) / 2 ^ C.t)) ∧ |wv (ws.getD 0 0)| ≤ 4 ∧ |wv (ws.getD 2 0)| ≤ 4 := by
  simp only [polyOK, Bool.and_eq_true] at hp
  have ht := hp.1.1.1.1.1.1.1.1
  have k1 := lgTayOK_psi ht hz
  obtain ⟨c0, -, -⟩ := lgTayOK_size ht
  simp only [slopeOK, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨f0, f2⟩, d0⟩, d2⟩, hE⟩, b0, b2⟩, hs⟩ := h
  have k := supIv_spec hs h1 h2
  rw [ev_add, ev_smul, ev_dL] at k
  simp only [ev, mul_zero, add_zero] at k
  rw [z160_num d0, z160_num d2] at k
  rw [wv_dq f0, wv_dq f2]
  refine ⟨?_, by exact_mod_cast b0, by exact_mod_cast b2⟩
  have t0 : (0 : ℝ) < 2 ^ C.t := by positivity
  have a0 : (0 : ℝ) < C.a := by
    rcases div_pos_iff.1 c0 with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 t0.le)
  have hN : ((2 ^ (154 + C.t) / C.a - 2 ^ 98 : ℕ) : ℝ) + 2 ^ 98 ≤ 2 ^ 154 / ((C.a : ℝ) / 2 ^ C.t) := by
    have a0' : 0 < C.a := by exact_mod_cast a0
    have n1 : 2 ^ 98 ≤ 2 ^ (154 + C.t) / C.a := (Nat.le_div_iff_mul_le a0').2 hE
    have n2 : (2 ^ (154 + C.t) / C.a - 2 ^ 98) + 2 ^ 98 = 2 ^ (154 + C.t) / C.a := Nat.sub_add_cancel n1
    have n3 : ((2 ^ (154 + C.t) / C.a : ℕ) : ℝ) ≤ ((2 ^ (154 + C.t) : ℕ) : ℝ) / C.a := Nat.cast_div_le
    have n4 : (((2 ^ (154 + C.t) / C.a - 2 ^ 98) + 2 ^ 98 : ℕ) : ℝ) = ((2 ^ (154 + C.t) / C.a : ℕ) : ℝ) := by rw [n2]
    have n5 : ((2 ^ (154 + C.t) : ℕ) : ℝ) = 2 ^ 154 * 2 ^ C.t := by rw [Nat.cast_pow, pow_add]; norm_num
    have n6 : (2 : ℝ) ^ 154 / ((C.a : ℝ) / 2 ^ C.t) = 2 ^ 154 * 2 ^ C.t / C.a := by field_simp
    rw [n6, ← n5]
    refine le_trans (le_of_eq ?_) n3
    have n7 : ((2 ^ 98 : ℕ) : ℝ) = 2 ^ 98 := by rw [Nat.cast_pow]; rfl
    rw [← n4, Nat.cast_add, n7]
  generalize ((2 ^ (154 + C.t) / C.a - 2 ^ 98 : ℕ) : ℝ) = N at *
  have e : 1 / (64 * ((C.a : ℝ) / 2 ^ C.t)) = 2 ^ 154 / ((C.a : ℝ) / 2 ^ C.t) / 2 ^ 160 := by
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [e]
  push_cast at k
  obtain ⟨p1, p2⟩ := abs_le.1 k
  obtain ⟨p3, p4⟩ := abs_le.1 k1
  rw [abs_le]
  constructor <;> linarith only [p1, p2, p3, p4, hN]

/-- **A row**: the pair `s + l` within `E/2^100` of `log Γ(c + z)`. -/
theorem rowOK_spec (f : Bool) {ws : List ℕ} {C : RowCert} (h : rowOK ws C = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ k : ℤ, val z * 2 ^ 122 = k)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - lG ((C.a : ℝ) / 2 ^ C.t + val z)| ≤ (C.E : ℝ) / 2 ^ 100 ∧
      |val (rowKerF f ws z z).2| ≤ 135 / 2 ^ 14 ∧
      |wv (ws.getD 0 0) + 2 * wv (ws.getD 2 0) * val z - Mathri.Special.Digamma.psi ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        1 / (64 * ((C.a : ℝ) / 2 ^ C.t)) ∧ |wv (ws.getD 0 0)| ≤ 4 ∧ |wv (ws.getD 2 0)| ≤ 4 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hk⟩, hE⟩, hE2⟩, hL⟩ := h
  have hs256 : C.s ≤ 256 := by
    simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, hz1, k1⟩ := polyOK_spec hp h1 h2
  have g := zAV_good hs256 fz hz hg
  obtain ⟨fs, fl, r1, r2⟩ := kerF_close f rowCfg_ok (by norm_num) hl hk g g hz1
  rw [pow_zero, mul_one] at r1 r2
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hL' : (C.Lm : ℝ) ≤ 135 * 2 ^ 242 := by exact_mod_cast hL
  refine ⟨fs, fl, ?_, r2.trans ?_, slopeOK_spec hE2 hp h1 h2 hz⟩
  · rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, k1, hE', m1]
  · refine (div_le_div_of_nonneg_right hL' (by positivity)).trans (by norm_num)

/-- The error of a row. -/
def capE (j : ℕ) : ℕ := if j < 16 then 3 * 2 ^ 39 else if j < 64 then 4 * 2 ^ 43 / 5 else 27 * 2 ^ 43 / 25

/-- Whether the row `j`, of the arguments from the word `(0x3ff0 + j)·2^48` on, has them all between its ends, `2^-40`
apart, and the words `12` and `13` are `c` and `c - 1`. -/
def rngOK (j w12 w13 : ℕ) (C : RowCert) : Bool :=
  decide (C.E ≤ capE j ∧ (j < 16 → 31 * C.b ≤ 2 ^ C.s)) &&
  decide (2 ^ C.t ≤ C.a ∧ C.b * 2 ^ C.t * 15 ≤ C.a * 2 ^ C.s) && isFinW w12 && isFinW w13 && decide (dq w12 = C.a / 2 ^ C.t) &&
    decide (dq w13 = C.a / 2 ^ C.t - 1) &&
    decide (((C.u : ℚ) - C.v) / 2 ^ C.s + 1 / 2 ^ 40 ≤ dq ((0x3ff0 + j) * 2 ^ 48) - C.a / 2 ^ C.t) &&
    decide (dq ((0x3ff0 + (j + 1)) * 2 ^ 48) - C.a / 2 ^ C.t ≤ ((C.u : ℚ) + C.v) / 2 ^ C.s - 1 / 2 ^ 40)

end Mathri.Special.Beta.F64
