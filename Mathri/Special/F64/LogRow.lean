/-
A row of the kernel `Mathri.Erf.rowKerF` for a function `F(x) = λ·log x + U(x)`, `U` a power series (the exponential,
hyperbolic and trigonometric integrals; `LogFn`), around the center `c = a/2^t` of the row, from checks by computation:

* `tayOK`, `tayOK_spec`: a Taylor polynomial of `F(c + z)`, from the shifted series and that of the logarithm;
* `rowOK`, `rowOK_spec`: the kernel's pair within `E/2^100` for `z` between `(u - v)/2^s` and `(u + v)/2^s`, and a
  lower bound of `|F|`;
* `zeroOK`, `zeroOK_spec`: the row whose center is the double next to a zero of `F`, for `1/2^(k+1) ≤ |z| ≤ 1/2^k`, an
  error relative to `|z|`.
-/
module

public import Mathri.Special.Real.CompFast
public import Mathri.Special.F64.RowTay
public import Mathri.Special.F64.RowKerWide
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.F64.LogRow

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Special.F64 Mathri.Poly FloatLib.Floats
  FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## The function -/

/-- `lam·log x + U(x)/2^P` up to `e` on `(0, X]`. -/
structure Ser where
  lam : ℤ
  P : ℕ
  U : List ℤ
  X : ℚ
  e : ℚ

/-- `F` is what `D` describes. -/
def LogFn (F : ℝ → ℝ) (D : Ser) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ D.X → |F x - D.lam * Real.log x - ev D.U x / 2 ^ D.P| ≤ D.e

/-! ## Taylor's polynomial -/

/-- A bound of `|p|` for `|x| ≤ 2^-q`. -/
def ab (q : ℕ) : List ℤ → ℕ
  | [] => 0
  | a :: p => Nat.add a.natAbs (Nat.succ (Nat.div (ab q p) (Nat.pow 2 q)))

theorem ab_spec {q : ℕ} {x : ℝ} (hx : |x| ≤ 1 / 2 ^ q) : ∀ p : List ℤ, |ev p x| ≤ ab q p
  | [] => by simp [ev, ab]
  | a :: p => by
    have h := ab_spec hx p
    have h2 : |(a : ℝ)| = a.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
    have hq : 0 < 2 ^ q := by positivity
    have h3 := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := ab q p) hq).le
    have h4 : |x * ev p x| ≤ (ab q p / 2 ^ q : ℕ) + 1 := by
      rw [abs_mul]
      refine (mul_le_mul hx h (abs_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      push_cast at h3 ⊢; linarith only [h3]
    have e : ((ab q (a :: p) : ℕ) : ℝ) = a.natAbs + ((ab q p / 2 ^ q : ℕ) + 1) := by
      have : ab q (a :: p) = a.natAbs + (ab q p / 2 ^ q + 1) := rfl
      rw [this]; push_cast; ring
    rw [e, ← h2, ev]
    exact (abs_add_le _ _).trans (add_le_add_right h4 _)

/-- `Z_j ≈ 2^100·lam·(-1)^(j+k)/((j + k + 1)·c^(j+k+1))`: the coefficients of `lam·(log (c + z) - log c)/z`. -/
def logOK (t a : ℕ) : ℤ → ℕ → List ℤ → Bool
  | _, _, [] => true
  | g, k, z :: Z => Nat.ble (Int.natAbs (Int.sub (Int.mul z (Int.ofNat (Nat.mul (Nat.succ k) (Nat.pow a (Nat.succ k)))))
      (Int.mul g (Int.ofNat (Nat.pow 2 (Nat.add 100 (Nat.mul t (Nat.succ k)))))))) (Nat.mul (Nat.succ k) (Nat.pow a (Nat.succ k))) &&
    logOK t a (Int.neg g) (Nat.succ k) Z

theorem logOK_spec {t a : ℕ} (ha : 0 < a) {h : ℝ} (hh : |h| ≤ 1 / 2) : ∀ {g : ℤ} {k : ℕ} {Z : List ℤ},
    logOK t a g k Z = true →
    |∑ j ∈ Finset.range Z.length, g * (-1) ^ j / ((j + k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (j + k + 1)) * h ^ j -
      ev Z h / 2 ^ 100| ≤ 2 / 2 ^ 100
  | g, k, [], _ => by simp only [ev, List.length_nil, Finset.range_zero, Finset.sum_empty, zero_div, sub_self, abs_zero]; positivity
  | g, k, z :: Z, hk => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
    have a2 := logOK_spec ha hh h2
    have h1' : (z * ((k + 1) * a ^ (k + 1) : ℕ) - g * (2 ^ (100 + t * (k + 1)) : ℕ)).natAbs ≤ (k + 1) * a ^ (k + 1) :=
      Nat.le_of_ble_eq_true h1
    have h1r := (Nat.cast_le (α := ℝ)).2 h1'
    rw [Nat.cast_natAbs, Int.cast_abs] at h1r
    push_cast at h1r
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hd : (0 : ℝ) < ((k : ℝ) + 1) * (a : ℝ) ^ (k + 1) := by positivity
    have a1 : |(g : ℝ) / ((k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (k + 1)) - z / 2 ^ 100| ≤ 1 / 2 ^ 100 := by
      have e : (g : ℝ) / ((k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (k + 1)) - z / 2 ^ 100 =
          -(z * (((k : ℝ) + 1) * (a : ℝ) ^ (k + 1)) - g * 2 ^ (100 + t * (k + 1))) /
            ((((k : ℝ) + 1) * (a : ℝ) ^ (k + 1)) * 2 ^ 100) := by
        rw [div_pow, ← pow_mul, pow_add]; push_cast; field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos (mul_pos hd (by positivity : (0 : ℝ) < 2 ^ 100)), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h1r]
    rw [List.length_cons, Finset.sum_range_succ', ev]
    have e : ∑ j ∈ Finset.range Z.length, (g : ℝ) * (-1) ^ (j + 1) / ((j + 1 + k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (j + 1 + k + 1)) * h ^ (j + 1) =
        h * ∑ j ∈ Finset.range Z.length, ((Int.neg g : ℤ) : ℝ) * (-1) ^ j / ((j + Nat.succ k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (j + Nat.succ k + 1)) * h ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show j + 1 + k + 1 = j + Nat.succ k + 1 by omega, show ((Int.neg g : ℤ) : ℝ) = -g by
        rw [show Int.neg g = -g from rfl]; push_cast; rfl]
      ring
    rw [e]
    simp only [pow_zero, mul_one, zero_add]
    set Y := ∑ j ∈ Finset.range Z.length, ((Int.neg g : ℤ) : ℝ) * (-1) ^ j / ((j + Nat.succ k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (j + Nat.succ k + 1)) * h ^ j
    rw [show h * Y + (g : ℝ) / ((k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (k + 1)) - ((z : ℝ) + h * ev Z h) / 2 ^ 100 =
      h * (Y - ev Z h / 2 ^ 100) + ((g : ℝ) / ((k + 1 : ℕ) * ((a : ℝ) / 2 ^ t) ^ (k + 1)) - z / 2 ^ 100) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a3 := mul_le_mul hh a2 (abs_nonneg _) (by norm_num)
    linarith only [a1, a3]

/-- The logarithm around `c`, relative to `|z|`. -/
theorem log_near {t a : ℕ} (ha : 0 < a) {lam : ℤ} {Z : List ℤ} (h : logOK t a lam 0 Z = true) {r ε : ℝ} {z : ℝ}
    (hz : |z| ≤ r) (hr : r ≤ 1 / 2) (hrc : r ≤ (a : ℝ) / 2 ^ t / 2)
    (hT : |(lam : ℝ)| * (2 * r ^ Z.length / ((a : ℝ) / 2 ^ t) ^ (Z.length + 1)) ≤ ε) :
    |lam * Real.log ((a : ℝ) / 2 ^ t + z) - lam * Real.log ((a : ℝ) / 2 ^ t) - z * (ev Z z / 2 ^ 100)| ≤
      |z| * (ε + 2 / 2 ^ 100) := by
  have k1 := logOK_spec ha (hz.trans hr) h
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ t := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  set c := (a : ℝ) / 2 ^ t
  have hu : |-z / c| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hc, div_le_iff₀ hc]; linarith only [hz, hrc]
  have k2 := Real.abs_log_sub_add_sum_range_le (x := -z / c) (by linarith only [hu]) Z.length
  have e1 : Real.log (1 - -z / c) = Real.log (c + z) - Real.log c := by
    have hcz : 0 < c + z := by have := (abs_le.1 hz).1; linarith only [this, hrc, hc]
    rw [← Real.log_div hcz.ne' hc.ne']; congr 1; field_simp; ring
  rw [e1] at k2
  set Y := ∑ j ∈ Finset.range Z.length, (lam : ℝ) * (-1) ^ j / ((j + 0 + 1 : ℕ) * c ^ (j + 0 + 1)) * z ^ j
  have e2 : lam * ∑ i ∈ Finset.range Z.length, (-z / c) ^ (i + 1) / ((i : ℝ) + 1) = -(z * Y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, neg_pow, add_zero, pow_succ (-1 : ℝ), pow_succ z]; push_cast
    field_simp
  have k3 := mul_le_mul_of_nonneg_left k2 (abs_nonneg (lam : ℝ))
  rw [← abs_mul, mul_add, e2] at k3
  have hr0 := (abs_nonneg z).trans hz
  have k4 : |(lam : ℝ)| * (|-z / c| ^ (Z.length + 1) / (1 - |-z / c|)) ≤ |z| * ε := by
    have s1 : |-z / c| ^ (Z.length + 1) / (1 - |-z / c|) ≤ |-z / c| ^ (Z.length + 1) * 2 := by
      rw [div_le_iff₀ (by linarith only [hu])]
      nlinarith only [hu, pow_nonneg (abs_nonneg (-z / c)) (Z.length + 1)]
    have s2 : |-z / c| ^ (Z.length + 1) * 2 ≤ |z| * (2 * r ^ Z.length / c ^ (Z.length + 1)) := by
      rw [abs_div, abs_neg, abs_of_pos hc, div_pow, pow_succ |z|]
      have := pow_le_pow_left₀ (abs_nonneg z) hz Z.length
      rw [show |z| ^ Z.length * |z| / c ^ (Z.length + 1) * 2 = |z| * (2 * |z| ^ Z.length / c ^ (Z.length + 1)) by ring]
      gcongr
    have s3 := mul_le_mul_of_nonneg_left (s1.trans s2) (abs_nonneg (lam : ℝ))
    have s4 := mul_le_mul_of_nonneg_left hT (abs_nonneg z)
    linarith only [s3, s4]
  rw [show lam * Real.log (c + z) - lam * Real.log c - z * (ev Z z / 2 ^ 100) =
    (-(z * Y) + lam * (Real.log (c + z) - Real.log c)) + z * (Y - ev Z z / 2 ^ 100) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul z]
  have k5 := mul_le_mul_of_nonneg_left k1 (abs_nonneg z)
  linarith only [k3, k4, k5]

/-- What the checks of a row are given. The center is `a/2^t`, `z` is between `(u - v)/2^s` and `(u + v)/2^s`, below
`b/2^s ≤ 2^-q`; `S` and `L` are the coefficients of `(F(c + z) - F(c))/z` and of its logarithm (`tayOK`), `E1` the error
of the row's polynomial in `2^-160·|z|`, `y` is `2^120·F(c)`; `Er`, `Lm` are the bounds of the rounding errors and of the
low part in `2^-256`, `E` the whole error and `lo` the least `|F|`, in `2^-100`. -/
structure RowCert where
  t : ℕ
  a : ℕ
  s : ℕ
  u : ℤ
  v : ℤ
  b : ℕ
  q : ℕ
  S : List ℤ
  L : List ℤ
  E1 : ℕ
  y : ℤ
  Er : ℕ
  Lm : ℕ
  E : ℕ
  lo : ℕ

/-- `lam·log c + v0/2^Q ≈ y/2^120`. -/
def cenOK (lam : ℤ) (t a : ℕ) (v0 : ℤ) (Q : ℕ) (y : ℤ) : Bool :=
  if lam = 0 then decide (|(v0 : ℚ) / 2 ^ Q - y / 2 ^ 120| ≤ 1 / 2 ^ 108)
  else (fun I : RationalInterval => decide (0 < a) &&
      decide (|lam * I.lo + v0 / 2 ^ Q - y / 2 ^ 120| + |(lam : ℚ)| * (I.hi - I.lo) ≤ 1 / 2 ^ 108))
    (Enclosure.BinaryGrid.log ((a : ℚ) / 2 ^ t) 80 160)

theorem cenOK_spec {lam : ℤ} {t a : ℕ} {v0 : ℤ} {Q : ℕ} {y : ℤ} (h : cenOK lam t a v0 Q y = true) :
    |lam * Real.log ((a : ℝ) / 2 ^ t) + v0 / 2 ^ Q - y / 2 ^ 120| ≤ 1 / 2 ^ 108 := by
  unfold cenOK at h
  split_ifs at h with h0
  · have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at this
    rw [h0, Int.cast_zero, zero_mul, zero_add]; exact this
  · obtain ⟨ha, h⟩ := Bool.and_eq_true_iff.1 h
    replace ha := of_decide_eq_true ha
    have hd := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at hd
    have hq : (0 : ℚ) < (a : ℚ) / 2 ^ t := by
      have : (0 : ℚ) < a := by exact_mod_cast ha
      positivity
    have hc := Enclosure.BinaryGrid.contains_log ((a : ℚ) / 2 ^ t) 80 160 hq
    push_cast at hc
    obtain ⟨c1, c2⟩ := hc
    set I := Enclosure.BinaryGrid.log ((a : ℚ) / 2 ^ t) 80 160
    set l := Real.log ((a : ℝ) / 2 ^ t)
    rw [show (lam : ℝ) * l + v0 / 2 ^ Q - y / 2 ^ 120 = (lam * I.lo + v0 / 2 ^ Q - y / 2 ^ 120) + lam * (l - I.lo) by ring]
    refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) hd)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith only [c1])]; linarith only [c2]

/-- The check of the Taylor polynomial. -/
def tayOK (D : Ser) (C : RowCert) : Bool :=
  decide (C.b * 2 ^ C.q ≤ 2 ^ C.s ∧ 1 ≤ C.q ∧ (C.a : ℚ) / 2 ^ C.t + C.b / 2 ^ C.s ≤ D.X ∧ 100 ≤ D.P) &&
    decide (D.lam = 0 ∧ C.L = [] ∨ 0 < C.a ∧ 2 * (C.b * 2 ^ C.t) ≤ C.a * 2 ^ C.s) &&
    logOK C.t C.a D.lam 0 C.L &&
    decide (|(D.lam : ℚ)| * (2 * (C.b / 2 ^ C.s : ℚ) ^ C.L.length / ((C.a : ℚ) / 2 ^ C.t) ^ (C.L.length + 1)) ≤ 1 / 2 ^ 64) &&
    force (compP C.t C.a (2 ^ C.t) D.U) fun
      | [] => false
      | v0 :: W => forceN (Nat.add D.P (Nat.mul C.t (Nat.pred D.U.length))) fun Q =>
        cenOK D.lam C.t C.a v0 Q C.y &&
          Nat.ble (ab C.q (add W (smul (-(2 ^ (Q - 100) : ℕ)) (add C.S (smul (-1) C.L))))) (Nat.pow 2 (Nat.sub Q 65))

/-- **Taylor's polynomial** of `F` around `c`. -/
theorem tayOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {C : RowCert}
    (h : tayOK D C = true) {z : ℝ} (hz : |z| ≤ (C.b : ℝ) / 2 ^ C.s)
    (hcz : 0 < (C.a : ℝ) / 2 ^ C.t + z) :
    |F ((C.a : ℝ) / 2 ^ C.t + z) - C.y / 2 ^ 120 - z * (ev C.S z / 2 ^ 100)| ≤ D.e + 1 / 2 ^ 108 + |z| * (4 / 2 ^ 64) := by
  simp only [tayOK, force_eq, compP_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, hq1, hX, hP⟩, hB⟩, hL⟩, hT⟩, h⟩ := h
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have ht : (0 : ℝ) < 2 ^ C.t := by positivity
  have hq' : (C.b : ℝ) * 2 ^ C.q ≤ 2 ^ C.s := by exact_mod_cast hq
  have hcX := (Rat.cast_le (K := ℝ)).2 hX
  push_cast at hcX
  have hT' := (Rat.cast_le (K := ℝ)).2 hT
  push_cast at hT'
  have hrq : (C.b : ℝ) / 2 ^ C.s ≤ 1 / 2 ^ C.q := by
    rw [div_le_div_iff₀ hs (by positivity)]; linarith only [hq']
  have hr : (C.b : ℝ) / 2 ^ C.s ≤ 1 / 2 := by
    refine hrq.trans ?_
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [this]
  have k1 : |D.lam * Real.log ((C.a : ℝ) / 2 ^ C.t + z) - D.lam * Real.log ((C.a : ℝ) / 2 ^ C.t) -
      z * (ev C.L z / 2 ^ 100)| ≤ |z| * (1 / 2 ^ 64 + 2 / 2 ^ 100) := by
    rcases hB with ⟨hl, hL0⟩ | ⟨ha, h2⟩
    · rw [hl, hL0]; simp only [ev, Int.cast_zero, zero_mul, zero_div, mul_zero, sub_self, abs_zero]; positivity
    · have h2' : 2 * ((C.b : ℝ) * 2 ^ C.t) ≤ C.a * 2 ^ C.s := by exact_mod_cast h2
      refine log_near ha hL hz hr ?_ hT'
      rw [div_div, div_le_div_iff₀ hs (by positivity)]; linarith only [h2']
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have k2 := hF ((C.a : ℝ) / 2 ^ C.t + z) hcz (by linarith only [z2, hcX])
  have eV := ev_comp C.t C.a (2 ^ C.t) z D.U
  obtain ⟨lam, P, U, X, e⟩ := D
  dsimp only at *
  cases U with
  | nil => simp [comp] at h
  | cons u0 U' =>
  rw [show ((((C.a : ℕ) : ℤ) : ℝ) + ((2 ^ C.t : ℤ) : ℝ) * z) / 2 ^ C.t = (C.a : ℝ) / 2 ^ C.t + z by
    push_cast; field_simp, List.length_cons, mul_add, mul_one, pow_add, mul_comm ((2 : ℝ) ^ (C.t * U'.length)), mul_assoc] at eV
  have eV := mul_left_cancel₀ ht.ne' eV
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i v0 W hV
  rw [forceN_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hy, hA⟩ := h
  have k3 := cenOK_spec hy
  have k4 := ab_spec (hz.trans hrq) _ |>.trans ((Nat.cast_le (α := ℝ)).2 hA)
  rw [hV] at eV
  rw [ev_add, ev_smul, ev_add, ev_smul] at k4
  rw [ev] at eV
  have eQ : Nat.add P (Nat.mul C.t (Nat.pred (u0 :: U').length)) = P + C.t * U'.length := rfl
  rw [eQ] at k3 k4
  set Q := P + C.t * U'.length with hQ
  have q1 : (2 : ℝ) ^ Q = 2 ^ (Q - 100) * 2 ^ 100 := by rw [← pow_add]; congr 1; omega
  have q2 : (2 : ℝ) ^ (Q - 65) = 2 ^ Q / 2 ^ 65 := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  have q3 : (2 : ℝ) ^ Q = 2 ^ P * 2 ^ (C.t * U'.length) := by rw [hQ, pow_add]
  have Q0 : (0 : ℝ) < 2 ^ Q := by positivity
  set c := (C.a : ℝ) / 2 ^ C.t
  have eU : ev (u0 :: U') (c + z) / 2 ^ P = v0 / 2 ^ Q + z * (ev W z / 2 ^ Q) := by
    rw [q3]; field_simp
    linarith only [eV]
  have k5 : |ev W z / 2 ^ Q - (ev C.S z - ev C.L z) / 2 ^ 100| ≤ 1 / 2 ^ 65 := by
    have e1 : ev W z / 2 ^ Q - (ev C.S z - ev C.L z) / 2 ^ 100 =
        (ev W z + ((-(2 ^ (Q - 100) : ℕ) : ℤ) : ℝ) * (ev C.S z + ((-1 : ℤ) : ℝ) * ev C.L z)) / 2 ^ Q := by
      rw [q1]; push_cast; field_simp; ring
    rw [e1, abs_div, abs_of_pos Q0, div_le_iff₀ Q0]
    refine k4.trans (le_of_eq ?_)
    rw [show Nat.pow 2 (Nat.sub Q 65) = 2 ^ (Q - 65) from rfl]; push_cast; rw [q2]; ring
  rw [eU] at k2
  rw [show F (c + z) - C.y / 2 ^ 120 - z * (ev C.S z / 2 ^ 100) =
    (F (c + z) - lam * Real.log (c + z) - (v0 / 2 ^ Q + z * (ev W z / 2 ^ Q))) +
    (lam * Real.log c + v0 / 2 ^ Q - C.y / 2 ^ 120) + ((lam * Real.log (c + z) - lam * Real.log c - z * (ev C.L z / 2 ^ 100)) +
      z * (ev W z / 2 ^ Q - (ev C.S z - ev C.L z) / 2 ^ 100)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  rw [abs_mul z]
  have k6 := mul_le_mul_of_nonneg_left k5 (abs_nonneg z)
  norm_num at k1 k2 k3 k6 ⊢
  linarith only [k1, k2, k3, k6, abs_nonneg z]

/-! ## The row -/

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
def polyOK (D : Ser) (ws : List ℕ) (C : RowCert) : Bool :=
  tayOK D C && rowTayOK ws C.S C.s C.u C.v C.E1 &&
    decide (ws.length = 12) && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) &&
    decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) && decide (C.b ≤ 2 ^ C.s ∧ C.s ≤ 256)

/-- The error of the constant. -/
def errC (D : Ser) (ws : List ℕ) (C : RowCert) : ℚ :=
  |dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + (D.e + 1 / 2 ^ 108)

/-- The error of the polynomial, relative to `|z|`. -/
def errP (C : RowCert) : ℚ := C.E1 / 2 ^ 160 + 4 / 2 ^ 64

/-- The check of a row. -/
def rowOK (D : Ser) (ws : List ℕ) (C : RowCert) : Bool :=
  polyOK D ws C && rowKerOKW2 rowCfg (zAV C.s C.b 112) (zAV C.s C.b 112) ws 0 C.Er C.Lm &&
    decide ((C.Er : ℚ) / 2 ^ 256 + errC D ws C + C.b / 2 ^ C.s * errP C ≤ C.E / 2 ^ 100) &&
    decide (C.lo = 0 ∨ (C.lo : ℚ) / 2 ^ 100 + (D.e + 1 / 2 ^ 108) + pabs (rowPoly ws) (C.b / 2 ^ C.s) + C.b / 2 ^ C.s * errP C ≤ |(C.y : ℚ)| / 2 ^ 120)

theorem polyOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D)
    {ws : List ℕ} {C : RowCert} (h : polyOK D ws C = true) {z : Binary64}
    (hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z) (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    ws.length = 12 ∧ |val z| ≤ (C.b : ℝ) / 2 ^ C.s ∧ |val z| ≤ 1 ∧
      |wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - F ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        errC D ws C + |val z| * errP C ∧
      |F ((C.a : ℝ) / 2 ^ C.t + val z) - C.y / 2 ^ 120 - pv (rowPoly ws) (val z)| ≤ D.e + 1 / 2 ^ 108 + |val z| * errP C := by
  simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ht, hr⟩, hl⟩, f0⟩, f1⟩, b1⟩, b2⟩, b3, -⟩ := h
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
  have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
  have b3' : (C.b : ℝ) ≤ 2 ^ C.s := by exact_mod_cast b3
  have hz : |val z| ≤ (C.b : ℝ) / 2 ^ C.s := by
    rw [abs_le, ← neg_div]
    exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans h1,
      h2.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
  have hz1 : |val z| ≤ 1 := hz.trans (by rw [div_le_one hs]; exact b3')
  have k1 := tayOK_spec hF ht hz hcz
  have k2 := rowTayOK_spec hr h1 h2
  have hfin : rowFin ws = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hr; exact hr.1.1
  have eR : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have := rowP_eq hfin (z := val z) (σ := 1); rwa [one_mul, one_mul] at this
  rw [wv_dq f0, wv_dq f1, eR]
  have eC : ((errC D ws C : ℚ) : ℝ) = |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) - C.y / 2 ^ 120| + (D.e + 1 / 2 ^ 108) := by
    unfold errC; push_cast; ring
  have eP : ((errP C : ℚ) : ℝ) = (C.E1 : ℝ) / 2 ^ 160 + 4 / 2 ^ 64 := by unfold errP; push_cast; ring
  rw [eC, eP]
  set Pz := pv (rowPoly ws) (val z)
  set c := (C.a : ℝ) / 2 ^ C.t
  have k4 : |F (c + val z) - C.y / 2 ^ 120 - Pz| ≤ D.e + 1 / 2 ^ 108 + |val z| * ((C.E1 : ℝ) / 2 ^ 160 + 4 / 2 ^ 64) := by
    rw [show F (c + val z) - C.y / 2 ^ 120 - Pz = (F (c + val z) - C.y / 2 ^ 120 - val z * (ev C.S (val z) / 2 ^ 100)) -
      (Pz - val z * (ev C.S (val z) / 2 ^ 100)) by ring, mul_add]
    refine (abs_sub _ _).trans ?_
    linarith only [k1, k2]
  refine ⟨hl, hz, hz1, ?_, k4⟩
  rw [show (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0) + Pz - F (c + val z) =
    (dq (ws.getD 10 0) + dq (ws.getD 11 0) - C.y / 2 ^ 120) - (F (c + val z) - C.y / 2 ^ 120 - Pz) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [k4]

/-- **A row**: the pair `s + l` within `E/2^100` of `F(c + z)`. -/
theorem rowOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) (f : Bool)
    {ws : List ℕ} {C : RowCert} (h : rowOK D ws C = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z) (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - F ((C.a : ℝ) / 2 ^ C.t + val z)| ≤ C.E / 2 ^ 100 ∧
      |val (rowKerF f ws z z).2| ≤ C.Lm / 2 ^ 256 ∧
      (C.lo : ℝ) / 2 ^ 100 ≤ |F ((C.a : ℝ) / 2 ^ C.t + val z)| := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hk⟩, hE⟩, hlo⟩ := h
  have hs256 : C.s ≤ 256 := by
    simp only [polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.2
  obtain ⟨hl, hz, hz1, k1, k3⟩ := polyOK_spec hF hp hcz h1 h2
  have g := zAV_good hs256 fz hz hg
  obtain ⟨fs, fl, r1, r2⟩ := kerW_close f rowCfg_ok (by norm_num) hl hk g g hz1
  rw [pow_zero, mul_one] at r1 r2
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hPa := abs_pv_le (r := C.b / 2 ^ C.s) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  refine ⟨fs, fl, ?_, r2, ?_⟩
  · rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [r1, k1, hE', m1]
  · rcases hlo with h0 | hlo
    · rw [h0, Nat.cast_zero, zero_div]; exact abs_nonneg _
    have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast at hlo'
    set c := (C.a : ℝ) / 2 ^ C.t
    set p := pv (rowPoly ws) (val z)
    have e : (C.y : ℝ) / 2 ^ 120 = F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - p) - p := by ring
    have t1 := abs_sub (F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - p)) p
    have t2 := abs_sub (F (c + val z)) (F (c + val z) - C.y / 2 ^ 120 - p)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, k3, m1, hlo', hPa]

/-! ## Near the zero -/

/-- The bounds of `1/2^(k+1) ≤ |z| ≤ 1/2^k`, a multiple of `2^-54`. -/
def zoAV (k : ℕ) : SL.AV := ⟨2 ^ (256 - k), 2 ^ (255 - k), 0, 0, 54⟩

theorem zoAV_good {k : ℕ} (hk : k ≤ 255) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 2 ^ k)
    (hz' : 1 / 2 ^ (k + 1) ≤ |val z|) (hg : ∃ n : ℤ, val z * 2 ^ 54 = n) : (zoAV k).Good 1 z (val z) := by
  have e1 : (2 : ℝ) ^ (256 - k) = 1 / 2 ^ k * 2 ^ 256 := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  have e2 : (2 : ℝ) ^ (255 - k) = 1 / 2 ^ (k + 1) * 2 ^ 256 := by
    rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  refine ⟨fz, ?_, ?_, by simp [zoAV], fun _ => hg⟩
  · rw [SL.S_eq]; unfold zoAV; push_cast
    rw [pow_zero, mul_one, e1]; exact mul_le_mul_of_nonneg_right hz (by positivity)
  · rw [SL.S_eq]; unfold zoAV; push_cast
    rw [pow_zero, mul_one, e2]; exact mul_le_mul_of_nonneg_right hz' (by positivity)

/-- The check for one `k`: the error is below `2^-54` of `|F|`, `|F(c + z)| ≥ g·|z| - |F(c)|` with `g = m/2^10`. -/
def zeroOK (D : Ser) (ws : List ℕ) (C : RowCert) (m : ℕ) (k Er Lm : ℕ) : Bool :=
  decide (k ≤ 255 ∧ 0 ≤ D.e) && rowKerOKW2 rowCfg (zoAV k) (zoAV k) ws 0 Er Lm &&
    decide (((Er : ℚ) / 2 ^ 256 + errC D ws C) * 2 ^ (k + 1) + errP C ≤
      1 / 2 ^ 54 * (m / 2 ^ 10 - errP C - (|(C.y : ℚ)| / 2 ^ 120 + (D.e + 1 / 2 ^ 108)) * 2 ^ (k + 1)))

/-- `|p(z)| ≥ g·|z|` for the polynomial of the row. -/
def slopeOK (ws : List ℕ) (C : RowCert) (m : ℕ) : Bool :=
  match rowPoly ws with
  | _ :: q1 :: qs => decide ((m : ℚ) / 2 ^ 10 + C.b / 2 ^ C.s * pabs qs (C.b / 2 ^ C.s) ≤ |q1|)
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
  linarith only [t, m1, h']

/-- **Near the zero**: `s + l` within `2^-54·|F|`. -/
theorem zeroOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) (f : Bool)
    {ws : List ℕ} {C : RowCert} {m k Er Lm : ℕ} (hp : polyOK D ws C = true)
    (hm : slopeOK ws C m = true) (h : zeroOK D ws C m k Er Lm = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ n : ℤ, val z * 2 ^ 54 = n) (hk1 : |val z| ≤ 1 / 2 ^ k) (hk2 : 1 / 2 ^ (k + 1) ≤ |val z|)
    (hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z) (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    Fin64 (rowKerF f ws z z).1 ∧ Fin64 (rowKerF f ws z z).2 ∧
      |val (rowKerF f ws z z).1 + val (rowKerF f ws z z).2 - F ((C.a : ℝ) / 2 ^ C.t + val z)| ≤
        1 / 2 ^ 54 * |F ((C.a : ℝ) / 2 ^ C.t + val z)| := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, he0⟩, hr⟩, hE⟩ := h
  have he0 : (0 : ℝ) ≤ D.e := by exact_mod_cast he0
  obtain ⟨hl, hz, hz1, k1, k3⟩ := polyOK_spec hF hp hcz h1 h2
  have g := zoAV_good hk fz hk1 hk2 hg
  obtain ⟨fs, fl, r1, -⟩ := kerW_close f rowCfg_ok (by norm_num) hl hr g g hz1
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
  have low : (m : ℝ) / 2 ^ 10 * |val z| - |val z| * errP C - (|(C.y : ℝ)| / 2 ^ 120 + (D.e + 1 / 2 ^ 108)) ≤ |F (c + val z)| := by
    have e : P = F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - P) - C.y / 2 ^ 120 := by ring
    have t1 := abs_sub (F (c + val z) - (F (c + val z) - C.y / 2 ^ 120 - P)) ((C.y : ℝ) / 2 ^ 120)
    have t2 := abs_sub (F (c + val z)) (F (c + val z) - C.y / 2 ^ 120 - P)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, k3, hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num))
  have hw : 1 ≤ 2 ^ (k + 1) * |val z| := by
    rw [div_le_iff₀ (by positivity)] at hk2; linarith only [hk2]
  have hA : 0 ≤ (Er : ℝ) / 2 ^ 256 + errC D ws C := by
    have : (0 : ℝ) ≤ errC D ws C := by unfold errC; push_cast; positivity
    positivity
  have hB : 0 ≤ |(C.y : ℝ)| / 2 ^ 120 + (D.e + 1 / 2 ^ 108) := by positivity
  have p1 := mul_le_mul_of_nonneg_left hw hA
  have p2 := mul_le_mul_of_nonneg_left hw hB
  have p3 := mul_le_mul_of_nonneg_right hE' (abs_nonneg (val z))
  linarith only [p1, p2, p3]

end Mathri.Special.F64.LogRow
