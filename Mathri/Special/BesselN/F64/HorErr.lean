/-
The rounding errors of the polynomials of the kernels (`horD`, `triD`), by computation, with and without FMA. `horI b K cs x` runs Estrin's
scheme on intervals `IV` in units of `2^-K`: an interval of the real number that a double stands for and a bound of its error. Each rounding
costs half an ulp at the top of its interval. `horI_good`: the result holds for `horD b cs x` against the polynomial with the coefficients that
the words of `cs` stand for, at the real that `x` stands for.
-/
module

public import Mathri.Special.BesselN.F64.Run
public import Mathri.Special.RiemannZeta.Words
import Mathri.F64.EFT
import Mathri.F64.TwoSum
import Mathri.F64.Quick
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.RiemannZeta (wz)

set_option exponentiation.threshold 2000

/-! ## Half an ulp -/

/-- What a rounding costs a real of at most `M` units. -/
def rdI (M : ℕ) : ℕ := 2 ^ Nat.log2 M / 2 ^ 53 + 1

private theorem near_grid {c : ℤ} (hc : -1074 ≤ c) {z : ℝ} (h : |z| ≤ 2 ^ 53 * 2 ^ c) : |Model.roundAt fmt z - z| ≤ 2 ^ c / 2 := by
  have u0 : (0 : ℝ) < 2 ^ c := by positivity
  set n := round (z / 2 ^ c) with hn
  have a := abs_sub_round (z / 2 ^ c)
  rw [← hn] at a
  have b : |z / 2 ^ c| ≤ 2 ^ 53 := by rwa [abs_div, abs_of_pos u0, div_le_iff₀ u0]
  have m : |n| ≤ 2 ^ 53 := by
    have h1 : |(n : ℝ)| < 2 ^ 53 + 1 := by
      have t := abs_sub_abs_le_abs_sub (n : ℝ) (z / 2 ^ c)
      rw [abs_sub_comm] at t
      linarith only [t, a, b]
    have h2 : |n| < 2 ^ 53 + 1 := by exact_mod_cast h1
    omega
  refine (round_nearest (onGrid_of_int_le n c m hc) z).trans ?_
  have e : (n : ℝ) * 2 ^ c - z = -((z / 2 ^ c - n) * 2 ^ c) := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos u0]
  calc _ ≤ 1 / 2 * (2 : ℝ) ^ c := mul_le_mul_of_nonneg_right a u0.le
    _ = _ := by ring

theorem rdI_ok {K M : ℕ} (hK : K ≤ 1000) {z : ℝ} (h : |z| * 2 ^ K ≤ M) : |Model.roundAt fmt z - z| * 2 ^ K ≤ rdI M := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  set k := Nat.log2 M with hk
  have h1 : (M : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_log2_self (n := M)).le
  have h2 : |z| ≤ 2 ^ ((k : ℤ) + 1 - K) := by
    rw [zpow_sub₀ two_ne_zero, le_div_iff₀ (by positivity), zpow_natCast]
    exact h.trans (h1.trans (le_of_eq (by rw [← zpow_natCast]; norm_num)))
  have h3 : (2 : ℝ) ^ ((k : ℤ) - 53) ≤ (2 ^ k / 2 ^ 53 : ℕ) + 1 := by
    rcases le_total 53 k with c | c
    · rw [Nat.pow_div c (by norm_num), show (k : ℤ) - 53 = ((k - 53 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; linarith only
    · have := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (show (k : ℤ) - 53 ≤ 0 by omega)
      have p : (0 : ℝ) ≤ (2 ^ k / 2 ^ 53 : ℕ) := Nat.cast_nonneg _
      linarith only [this, p]
  unfold rdI; rw [← hk]; push_cast at h3 ⊢
  rcases le_total (-1074) ((k : ℤ) + 1 - K - 53) with c | c
  · have r := near_grid c (z := z) (h2.trans (le_of_eq (by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring)))
    refine (mul_le_mul_of_nonneg_right r K0.le).trans (le_trans (le_of_eq ?_) h3)
    rw [show (k : ℤ) + 1 - K - 53 = (k : ℤ) - 53 + 1 - K by ring, zpow_sub₀ two_ne_zero, zpow_add_one₀ two_ne_zero, zpow_natCast]; field_simp
  · have r := near_grid (c := -1074) le_rfl (z := z) (h2.trans ((zpow_le_zpow_right₀ (by norm_num) (by omega : _ ≤ (-1021 : ℤ))).trans
      (le_of_eq (by rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num))))
    refine (mul_le_mul_of_nonneg_right r K0.le).trans ?_
    have a : (2 : ℝ) ^ K ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) hK
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) / 2)
    have d : (2 : ℝ) ^ (-1074 : ℤ) / 2 * 2 ^ 1000 ≤ 1 := by norm_num
    have p : (0 : ℝ) ≤ ((2 ^ k / 2 ^ 53 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at p
    linarith only [b, d, p]

/-! ## Intervals -/

/-- In units of `2^-K`: an interval of the real number that a double stands for, and a bound of its error. -/
structure IV where
  lo : ℤ
  hi : ℤ
  e : ℕ
  deriving Repr, DecidableEq

structure IV.Good (K : ℕ) (a : IV) (v : Binary64) (X : ℝ) : Prop where
  fin : Fin64 v
  lo : (a.lo : ℝ) ≤ X * 2 ^ K
  hi : X * 2 ^ K ≤ a.hi
  e : |val v - X| * 2 ^ K ≤ a.e

/-- A bound of the magnitude. -/
def mg (l h : ℤ) : ℕ := max l.natAbs h.natAbs

private theorem mg_ok {l h : ℤ} {x : ℝ} (h1 : (l : ℝ) ≤ x) (h2 : x ≤ h) : |x| ≤ mg l h := by
  have a : ((l.natAbs : ℕ) : ℝ) = |(l : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have b : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  unfold mg
  rw [Nat.cast_max, a, b]
  exact abs_le_max_abs_abs h1 h2

/-- The products of the ends, in units of `2^-K`, rounded outward. -/
def loP (K : ℕ) (a b : IV) : ℤ := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) / 2 ^ K
def hiP (K : ℕ) (a b : IV) : ℤ := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) / 2 ^ K + 1
def erP (K : ℕ) (a b : IV) : ℕ := (a.e * (mg b.lo b.hi + b.e) + mg a.lo a.hi * b.e) / 2 ^ K + 1

private theorem lin_le {a b x p : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : min (a * p) (b * p) ≤ x * p ∧ x * p ≤ max (a * p) (b * p) := by
  rcases le_total 0 p with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h), (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h), (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩

private theorem prod_iv {K : ℕ} {a b : IV} {X Y : ℝ} (h1 : (a.lo : ℝ) ≤ X * 2 ^ K) (h2 : X * 2 ^ K ≤ a.hi) (h3 : (b.lo : ℝ) ≤ Y * 2 ^ K)
    (h4 : Y * 2 ^ K ≤ b.hi) : (loP K a b : ℝ) ≤ X * Y * 2 ^ K ∧ X * Y * 2 ^ K ≤ hiP K a b := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  have p := lin_le (p := Y * 2 ^ K) h1 h2
  have q1 := lin_le (p := (a.lo : ℝ)) h3 h4
  have q2 := lin_le (p := (a.hi : ℝ)) h3 h4
  have e : X * 2 ^ K * (Y * 2 ^ K) = X * Y * 2 ^ K * 2 ^ K := by ring
  rw [e, mul_comm (a.lo : ℝ) (Y * 2 ^ K), mul_comm (a.hi : ℝ) (Y * 2 ^ K)] at p
  constructor
  · set m := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) with hm
    have m1 : (m : ℝ) ≤ X * Y * 2 ^ K * 2 ^ K := by
      refine le_trans ?_ ((min_le_min q1.1 q2.1).trans p.1)
      rw [hm]; push_cast; exact le_of_eq (by simp only [mul_comm])
    have d : m / 2 ^ K * 2 ^ K ≤ m := Int.ediv_mul_le _ (by positivity)
    have d' : ((m / 2 ^ K : ℤ) : ℝ) * 2 ^ K ≤ m := by exact_mod_cast d
    exact le_of_mul_le_mul_right (d'.trans m1) K0
  · set m := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) with hm
    have m1 : X * Y * 2 ^ K * 2 ^ K ≤ m := by
      refine (p.2.trans (max_le_max q1.2 q2.2)).trans ?_
      rw [hm]; push_cast; exact le_of_eq (by simp only [mul_comm])
    have d : m ≤ (m / 2 ^ K + 1) * 2 ^ K := (Int.lt_ediv_add_one_mul_self m (by positivity)).le
    have d' : (m : ℝ) ≤ ((m / 2 ^ K : ℤ) + 1) * 2 ^ K := by exact_mod_cast d
    show _ ≤ ((m / 2 ^ K + 1 : ℤ) : ℝ)
    push_cast at d' ⊢
    exact le_of_mul_le_mul_right (m1.trans d') K0

private theorem prod_err {K : ℕ} {a b : IV} {v w : Binary64} {X Y : ℝ} (ha : a.Good K v X) (hb : b.Good K w Y) :
    |val v * val w - X * Y| * 2 ^ K ≤ erP K a b := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  have mx := mg_ok ha.lo ha.hi
  have my := mg_ok hb.lo hb.hi
  rw [abs_mul, abs_of_pos K0] at mx my
  have w1 : |val w| * 2 ^ K ≤ mg b.lo b.hi + b.e := by
    have := mul_le_mul_of_nonneg_right (abs_add_le (val w - Y) Y) K0.le
    rw [sub_add_cancel, add_mul] at this; linarith only [this, my, hb.e]
  have e : val v * val w - X * Y = (val v - X) * val w + X * (val w - Y) := by ring
  have t := abs_add_le ((val v - X) * val w) (X * (val w - Y))
  rw [← e, abs_mul, abs_mul] at t
  have p1 := mul_le_mul ha.e w1 (by positivity) (Nat.cast_nonneg _)
  have p2 := mul_le_mul mx hb.e (by positivity) (Nat.cast_nonneg _)
  set n := a.e * (mg b.lo b.hi + b.e) + mg a.lo a.hi * b.e with hn
  have d : n ≤ (n / 2 ^ K + 1) * 2 ^ K := by
    have := Nat.lt_div_mul_add (a := n) (b := 2 ^ K) (by positivity)
    rw [add_mul, one_mul]; exact this.le
  have d' : (n : ℝ) ≤ ((n / 2 ^ K + 1 : ℕ) : ℝ) * 2 ^ K := by exact_mod_cast d
  show _ ≤ ((n / 2 ^ K + 1 : ℕ) : ℝ)
  refine le_of_mul_le_mul_right (le_trans ?_ d') K0
  rw [hn]; push_cast
  have t2 := mul_le_mul_of_nonneg_right t (mul_pos K0 K0).le
  rw [← mul_assoc] at t2
  refine t2.trans (le_trans (le_of_eq ?_) (add_le_add p1 p2)); ring

/-- A rounded value, from the interval and the error of the real that is rounded. -/
def rdV (K : ℕ) (l h : ℤ) (e : ℕ) : Option IV := if mg l h + e ≤ 2 ^ (K + 900) then some ⟨l, h, e + rdI (mg l h + e)⟩ else none

private theorem rdV_ok {K : ℕ} (hK : K ≤ 1000) {l h : ℤ} {e : ℕ} {r : IV} (H : rdV K l h e = some r) {z X : ℝ} (h1 : (l : ℝ) ≤ X * 2 ^ K)
    (h2 : X * 2 ^ K ≤ h) (h3 : |z - X| * 2 ^ K ≤ e) :
    |z| ≤ 2 ^ 1000 ∧ ∀ v : Binary64, Fin64 v → val v = Model.roundAt fmt z → r.Good K v X := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  unfold rdV at H
  split at H
  case isFalse => simp at H
  rename_i hM
  simp only [Option.some.injEq] at H; subst H
  have mx := mg_ok h1 h2
  rw [abs_mul, abs_of_pos K0] at mx
  have m : |z| * 2 ^ K ≤ (mg l h + e : ℕ) := by
    have := mul_le_mul_of_nonneg_right (abs_add_le (z - X) X) K0.le
    rw [sub_add_cancel, add_mul] at this; push_cast; linarith only [this, mx, h3]
  refine ⟨?_, fun v fv hv => ⟨fv, h1, h2, ?_⟩⟩
  · have a : ((mg l h + e : ℕ) : ℝ) ≤ 2 ^ (K + 900) := by exact_mod_cast hM
    rw [pow_add, mul_comm ((2 : ℝ) ^ K)] at a
    exact (le_of_mul_le_mul_right (m.trans a) K0).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · have r := rdI_ok hK m
    have t := mul_le_mul_of_nonneg_right (abs_add_le (Model.roundAt fmt z - z) (z - X)) K0.le
    rw [sub_add_sub_cancel, ← hv, add_mul] at t
    rw [← hv] at r
    push_cast at r ⊢
    linarith only [t, r, h3]

/-- A product. -/
def mulI (K : ℕ) (a b : IV) : Option IV := rdV K (loP K a b) (hiP K a b) (erP K a b)

/-- `a*p + c`. -/
def maI (b : Bool) (K : ℕ) (a p c : IV) : Option IV :=
  if b then rdV K (loP K a p + c.lo) (hiP K a p + c.hi) (erP K a p + c.e)
  else (mulI K a p).bind fun r => rdV K (r.lo + c.lo) (r.hi + c.hi) (r.e + c.e)

theorem mulI_ok {K : ℕ} (hK : K ≤ 1000) {a b r : IV} (H : mulI K a b = some r) {v w : Binary64} {X Y : ℝ} (ha : a.Good K v X) (hb : b.Good K w Y) :
    r.Good K (v * w) (X * Y) := by
  obtain ⟨p1, p2⟩ := prod_iv ha.lo ha.hi hb.lo hb.hi
  obtain ⟨m, g⟩ := rdV_ok hK H p1 p2 (prod_err ha hb)
  obtain ⟨f, h, -⟩ := op_mul ha.fin hb.fin m
  exact g _ f h

private theorem add_iv {K : ℕ} {l h l' h' : ℤ} {e e' : ℕ} {z z' X X' : ℝ} (h1 : (l : ℝ) ≤ X * 2 ^ K) (h2 : X * 2 ^ K ≤ h) (h3 : |z - X| * 2 ^ K ≤ e)
    (h1' : (l' : ℝ) ≤ X' * 2 ^ K) (h2' : X' * 2 ^ K ≤ h') (h3' : |z' - X'| * 2 ^ K ≤ e') :
    ((l + l' : ℤ) : ℝ) ≤ (X + X') * 2 ^ K ∧ (X + X') * 2 ^ K ≤ (h + h' : ℤ) ∧ |z + z' - (X + X')| * 2 ^ K ≤ (e + e' : ℕ) := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  push_cast
  refine ⟨by linarith only [h1, h1'], by linarith only [h2, h2'], ?_⟩
  have := mul_le_mul_of_nonneg_right (abs_add_le (z - X) (z' - X')) K0.le
  rw [show z - X + (z' - X') = z + z' - (X + X') by ring, add_mul] at this
  linarith only [this, h3, h3']

theorem maI_ok {b : Bool} {K : ℕ} (hK : K ≤ 1000) {a p c r : IV} (H : maI b K a p c = some r) {x y z : Binary64} {X Y Z : ℝ}
    (hx : a.Good K x X) (hy : p.Good K y Y) (hz : c.Good K z Z) : r.Good K (maD b x y z) (Z + Y * X) := by
  rw [show Z + Y * X = X * Y + Z by ring]
  cases b
  · simp only [maI, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at H
    obtain ⟨r', h1, h2⟩ := H
    have g := mulI_ok hK h1 hx hy
    obtain ⟨a1, a2, a3⟩ := add_iv g.lo g.hi g.e hz.lo hz.hi hz.e
    obtain ⟨m, k⟩ := rdV_ok hK h2 a1 a2 a3
    obtain ⟨f, h, -⟩ := op_add g.fin hz.fin m
    exact k _ f h
  · simp only [maI, ite_true] at H
    obtain ⟨p1, p2⟩ := prod_iv hx.lo hx.hi hy.lo hy.hi
    obtain ⟨a1, a2, a3⟩ := add_iv p1 p2 (prod_err hx hy) hz.lo hz.hi hz.e
    obtain ⟨m, k⟩ := rdV_ok hK H a1 a2 a3
    have f := fma_fin hx.fin hy.fin hz.fin (m.trans big900)
    exact k _ f (fma_val f)

/-! ## Estrin's scheme -/

/-- `Σ cs[i]·x^i`. -/
def pvR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * pvR l x

/-- The bounds hold for values and what they stand for. -/
def GoodL (K : ℕ) : List IV → List Binary64 → List ℝ → Prop
  | [], [], [] => True
  | a :: as, v :: vs, X :: Xs => a.Good K v X ∧ GoodL K as vs Xs
  | _, _, _ => False

def pairsI (b : Bool) (K : ℕ) (p : IV) : List IV → Option (List IV)
  | x :: y :: l => (maI b K y p x).bind fun r => (pairsI b K p l).bind fun l => some (r :: l)
  | l => some l

/-- The square; the interval of the real does not go below 0. -/
def sqI (K : ℕ) (x : IV) : Option IV :=
  rdV K (max 0 (loP K x x)) (hiP K x x) (erP K x x)

/-- Estrin's scheme, `n` rounds, the power `p`. -/
def estI (b : Bool) (K : ℕ) : ℕ → IV → List IV → Option IV
  | 0, _, cs => cs.head?
  | 1, p, cs => (pairsI b K p cs).bind fun r => r.head?
  | n + 2, p, cs => (pairsI b K p cs).bind fun r => (sqI K p).bind fun q => estI b K (n + 1) q r

/-- The bounds of `horD b cs x`. -/
def horI (b : Bool) (K : ℕ) (cs : List IV) (x : IV) : Option IV := estI b K (B.lg cs.length) x cs

private def pairsR (p : ℝ) : List ℝ → List ℝ
  | x :: y :: l => (x + p * y) :: pairsR p l
  | l => l

private theorem pairs_good {b : Bool} {K : ℕ} (hK : K ≤ 1000) {p : IV} {v : Binary64} {P : ℝ} (hp : p.Good K v P) :
    ∀ {as : List IV} {vs : List Binary64} {Xs : List ℝ} {r : List IV}, GoodL K as vs Xs → pairsI b K p as = some r →
      GoodL K r (pairsD b v vs) (pairsR P Xs)
  | [], [], [], _, _, h => by simp only [pairsI, Option.some.injEq] at h; subst h; trivial
  | [_], [_], [_], _, g, h => by simp only [pairsI, Option.some.injEq] at h; subst h; exact g
  | [_], [_], _ :: _ :: _, _, g, _ => g.2.elim
  | [_], _ :: _ :: _, [_], _, g, _ => g.2.elim
  | [_], _ :: _ :: _, _ :: _ :: _, _, g, _ => g.2.elim
  | _ :: _ :: _, [_], [_], _, g, _ => g.2.elim
  | _ :: _ :: _, [_], _ :: _ :: _, _, g, _ => g.2.elim
  | _ :: _ :: _, _ :: _ :: _, [_], _, g, _ => g.2.elim
  | a :: c :: as, x :: y :: vs, X :: Y :: Xs, _, g, h => by
    simp only [pairsI, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, h1, l, h2, rfl⟩ := h
    exact ⟨maI_ok hK h1 g.2.1 hp g.1, pairs_good hK hp g.2.2 h2⟩

private theorem pairsR_ev (x : ℝ) : ∀ l : List ℝ, pvR (pairsR x l) (x * x) = pvR l x
  | [] => rfl
  | [_] => by simp [pairsR, pvR]
  | a :: b :: l => by simp only [pairsR, pvR, pairsR_ev x l]; ring

private theorem pairsR_len (x : ℝ) : ∀ l : List ℝ, (pairsR x l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairsR]
  | a :: b :: l => by simp only [pairsR, List.length_cons, pairsR_len x l]; omega

theorem sqI_ok {K : ℕ} (hK : K ≤ 1000) {a r : IV} (H : sqI K a = some r) {v : Binary64} {X : ℝ} (ha : a.Good K v X) : r.Good K (v * v) (X * X) := by
  obtain ⟨p1, p2⟩ := prod_iv ha.lo ha.hi ha.lo ha.hi
  obtain ⟨m, g⟩ := rdV_ok hK H (by push_cast; exact max_le (mul_nonneg (mul_self_nonneg X) (by positivity)) p1) p2 (prod_err ha ha)
  obtain ⟨f, h, -⟩ := op_mul ha.fin ha.fin m
  exact g _ f h

private theorem head_good {K : ℕ} : ∀ {as : List IV} {vs : List Binary64} {Xs : List ℝ} {r : IV} {x : ℝ}, GoodL K as vs Xs → as.head? = some r →
    Xs.length ≤ 1 → r.Good K (vs.headD (Mathri.IR.SL.word 0)) (pvR Xs x)
  | a :: _, _ :: _, [X], r, x, g, h, _ => by
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    simpa [pvR] using g.1

private theorem est_good {b : Bool} {K : ℕ} (hK : K ≤ 1000) : ∀ {n : ℕ} {p : IV} {v : Binary64} {P : ℝ} {as : List IV} {vs : List Binary64}
    {Xs : List ℝ} {r : IV}, p.Good K v P → GoodL K as vs Xs → Xs.length ≤ 2 ^ n → estI b K n p as = some r →
      r.Good K (estD b (powsD v n) vs) (pvR Xs P)
  | 0, _, _, _, _, _, _, _, _, g, hl, h => head_good g h hl
  | 1, p, v, P, as, vs, Xs, r, hp, g, hl, h => by
    simp only [estI, Option.bind_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    have := head_good (x := P * P) (pairs_good hK hp g h1) h2 (by rw [pairsR_len]; omega)
    rwa [pairsR_ev] at this
  | n + 2, p, v, P, as, vs, Xs, r, hp, g, hl, h => by
    simp only [estI, Option.bind_eq_some_iff] at h
    obtain ⟨t, h1, q, h2, h3⟩ := h
    have := est_good hK (n := n + 1) (sqI_ok hK h2 hp) (pairs_good hK hp g h1) (by rw [pairsR_len]; rw [pow_succ] at hl; omega) h3
    rwa [pairsR_ev] at this

private theorem lg_le (m : ℕ) : m ≤ 2 ^ B.lg m := by
  unfold B.lg
  split
  · simpa using ‹m ≤ 1›
  · have := Nat.lt_log2_self (n := m - 1); omega

private theorem GoodL.len {K : ℕ} : ∀ {as : List IV} {vs : List Binary64} {Xs : List ℝ}, GoodL K as vs Xs → as.length = vs.length ∧ vs.length = Xs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, g => by simp only [List.length_cons, g.2.len.1, g.2.len.2, and_self]

/-- **The bounds of a polynomial.** -/
theorem horI_good {b : Bool} {K : ℕ} (hK : K ≤ 1000) {cs : List IV} {x r : IV} (h : horI b K cs x = some r) {vs : List Binary64} {Xs : List ℝ}
    {v : Binary64} {X : ℝ} (hc : GoodL K cs vs Xs) (hx : x.Good K v X) : r.Good K (horD b vs v) (pvR Xs X) := by
  unfold horI at h; rw [hc.len.1] at h
  exact est_good hK hx hc (by rw [← hc.len.2]; exact lg_le _) h

/-! ## Two variables -/

/-- The polynomials of the rows, of the lengths `L`. -/
def rowsR (x : ℝ) : List ℕ → List ℝ → List ℝ
  | [], _ => []
  | m :: L, cs => pvR (cs.take m) x :: rowsR x L (cs.drop m)

/-- The bounds of the rows; no row is longer than `2^n`. -/
def rowsI (b : Bool) (K n : ℕ) (x : IV) : List ℕ → List IV → Option (List IV)
  | [], _ => some []
  | m :: L, cs => if B.lg m ≤ n then (estI b K (B.lg m) x (cs.take m)).bind fun r => (rowsI b K n x L (cs.drop m)).bind fun l => some (r :: l) else none

/-- The bounds of `triD b L cs x y`. -/
def triI (b : Bool) (K : ℕ) (L : List ℕ) (cs : List IV) (x y : IV) : Option IV :=
  (rowsI b K (B.lg (L.headD 0)) x L cs).bind fun r => estI b K (B.lg L.length) y r

private theorem GoodL.take {K : ℕ} : ∀ {as : List IV} {vs : List Binary64} {Xs : List ℝ} (m : ℕ), GoodL K as vs Xs →
    GoodL K (as.take m) (vs.take m) (Xs.take m) ∧ GoodL K (as.drop m) (vs.drop m) (Xs.drop m)
  | [], [], [], m, _ => by simp [GoodL]
  | _ :: _, _ :: _, _ :: _, 0, g => ⟨trivial, g⟩
  | _ :: _, _ :: _, _ :: _, m + 1, g => ⟨⟨g.1, (GoodL.take m g.2).1⟩, (GoodL.take m g.2).2⟩

private theorem pows_take (x : Binary64) : ∀ {j n : ℕ}, j ≤ n → (powsD x n).take j = powsD x j
  | 0, _, _ => by simp [powsD]
  | j + 1, n + 1, h => by rw [powsD, powsD, List.take_succ_cons, pows_take _ (Nat.le_of_succ_le_succ h)]

private theorem rows_good {b : Bool} {K n : ℕ} (hK : K ≤ 1000) {x : IV} {v : Binary64} {X : ℝ} (hx : x.Good K v X) :
    ∀ {L : List ℕ} {as : List IV} {vs : List Binary64} {Xs : List ℝ} {r : List IV}, GoodL K as vs Xs → rowsI b K n x L as = some r →
      GoodL K r (rowsD b (powsD v n) L vs) (rowsR X L Xs)
  | [], _, _, _, _, _, h => by simp only [rowsI, Option.some.injEq] at h; subst h; trivial
  | m :: L, as, vs, Xs, r, g, h => by
    unfold rowsI at h
    split at h
    case isFalse => simp at h
    rename_i hm
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, h1, l, h2, rfl⟩ := h
    refine ⟨?_, rows_good hK hx (g.take m).2 h2⟩
    rw [pows_take v hm]
    exact est_good hK hx (g.take m).1 ((List.length_take_le _ _).trans (lg_le m)) h1

private theorem rowsR_len (x : ℝ) : ∀ (L : List ℕ) (Xs : List ℝ), (rowsR x L Xs).length = L.length
  | [], _ => rfl
  | m :: L, Xs => by simp only [rowsR, List.length_cons, rowsR_len x L]

/-- **The bounds of a polynomial in two variables.** -/
theorem triI_good {b : Bool} {K : ℕ} (hK : K ≤ 1000) {L : List ℕ} {cs : List IV} {x y r : IV} (h : triI b K L cs x y = some r)
    {vs : List Binary64} {Xs : List ℝ} {v w : Binary64} {X Y : ℝ} (hc : GoodL K cs vs Xs) (hx : x.Good K v X) (hy : y.Good K w Y) :
    r.Good K (triD b L vs v w) (pvR (rowsR X L Xs) Y) := by
  simp only [triI, Option.bind_eq_some_iff] at h
  obtain ⟨t, h1, h2⟩ := h
  exact est_good hK hy (rows_good hK hx hc h1) (by rw [rowsR_len]; exact lg_le _) h2

/-! ## Coefficients -/

/-- The word `w` as it is: a double that is a multiple of `2^-K`. -/
def wI (K w : ℕ) : IV := ⟨wz K w, wz K w, 0⟩

theorem wI_good {K w : ℕ} (h : decodes w (mkRat (wz K w) (2 ^ K)) = true) :
    (wI K w).Good K (ExecFloat.Binary.ofNatBits w) (val (ExecFloat.Binary.ofNatBits w : Binary64)) := by
  obtain ⟨f, v⟩ := of_decodes h
  have e : val (ExecFloat.Binary.ofNatBits w : Binary64) * 2 ^ K = (wz K w : ℤ) := by
    rw [v, Rat.mkRat_eq_div]; push_cast; field_simp
  exact ⟨f, e.ge, e.le, by simp [wI]⟩

theorem goodL_words {K : ℕ} : ∀ {ws : List ℕ}, (ws.all fun w => decodes w (mkRat (wz K w) (2 ^ K))) = true →
    GoodL K (ws.map (wI K)) (ws.map fun w => (ExecFloat.Binary.ofNatBits w : Binary64))
      (ws.map fun w => val (ExecFloat.Binary.ofNatBits w : Binary64))
  | [], _ => trivial
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨wI_good h.1, goodL_words h.2⟩

end Mathri.Special.BesselN.F64
