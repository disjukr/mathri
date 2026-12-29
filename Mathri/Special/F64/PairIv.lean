/-
Programs on pairs of binary64 numbers `h + l` and bounds of their errors, by computation. A program `PE` is made of products and
sums of pairs, without renormalizing them:

    (a, a')·(b, b'):  h = a·b,  l = (a·b - h) + (a·b' + a'·b)
    (a, a') + (b, b'): h = a + b,  l = (a + b - h) + (a' + b')

`PE.run` is its value, `PE.real` what it stands for and `PE.iv` bounds in units of `2^-256` (`PV`): of what it stands for, of `l`
and of the error of `h + l`. `PE.sound`: the bounds hold.
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.F64.TwoSum
public import Mathri.F64.Word
public import Mathri.IR.SL.Bound
import Mathri.IR.SL.Sound
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.TwoProd
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.F64

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A product and its error, but for `2^-300`. -/
theorem mulE_err300 (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 64) (hy : |val y| ≤ 2 ^ 64)
    (hxy : |val x * val y| ≤ 2 ^ 11) :
    Fin64 (mulE b x y (x * y)) ∧ |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300 := by
  have z64 : (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) := by norm_num
  cases b
  · obtain ⟨-, f, e⟩ := dkP_near fx fy (z64 ▸ hx) (z64 ▸ hy) (hxy.trans (by norm_num))
    exact ⟨f, e⟩
  · show Fin64 (ExecFloat.Binary.fma x y (-(x * y))) ∧ |val (ExecFloat.Binary.fma x y (-(x * y))) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 300
    obtain ⟨fp, vp⟩ := mul_ok fx fy (hxy.trans (by norm_num))
    have ep := rn_err (val x * val y)
    have ep' := roundAt_err (val x * val y)
    rw [← vp] at ep ep'
    have h0 := abs_nonneg (val x * val y)
    have e1 : val x * val y + val (-(x * y)) = -(val (x * y) - val x * val y) := by rw [val_neg fp]; ring
    have e3 : val x * val y - val (x * y) = val x * val y + val (-(x * y)) := by rw [val_neg fp]; ring
    have f : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin fp) (by
      rw [e1, abs_neg]
      have : (2 : ℝ) ^ 12 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [ep, hxy, this, h0])
    refine ⟨f, ?_⟩
    rw [e3]
    by_cases hs : |val x * val y| ≤ 1 / 2 ^ 350
    · have e2 := roundAt_err (val x * val y + val (-(x * y)))
      rw [← fma_val f, u_val] at e2
      rw [u_val] at ep'
      have hη : η ≤ 1 / 2 ^ 350 := by norm_num [η]
      have b1 : |val x * val y + val (-(x * y))| ≤ 1 / 2 ^ 349 := by
        rw [e1, abs_neg]; norm_num at hs hη ep' ⊢; linarith only [hs, hη, ep']
      refine e2.trans ?_
      norm_num at hη b1 ⊢; linarith only [hη, b1]
    · rw [not_le] at hs
      have low : ∀ {a c : ℝ}, |c| ≤ 2 ^ 64 → 1 / 2 ^ 350 < |a * c| → (2 : ℝ) ^ (-420 : ℤ) ≤ |a| := fun {a c} hc h => by
        rw [abs_mul] at h
        have := mul_le_mul_of_nonneg_left hc (abs_nonneg a)
        have h2 : (1 : ℝ) / 2 ^ 350 < |a| * 2 ^ 64 := lt_of_lt_of_le h this
        have h3 : (2 : ℝ) ^ (-420 : ℤ) * 2 ^ 64 ≤ 1 / 2 ^ 350 := by norm_num
        exact (lt_of_mul_lt_mul_right (h3.trans_lt h2) (by positivity)).le
      have g := onGrid_neg (mul_err_onGrid (onGrid_val fx) (onGrid_val fy) (low hy hs) (low hx (by rwa [mul_comm])) (by norm_num))
      rw [neg_sub, ← vp, e3] at g
      rw [fma_exact f g, sub_self, abs_zero]; positivity

/-- Bounds of what a pair stands for, of its low word and of its error, in units of `2^-256`. -/
structure PV where
  m : ℕ
  l : ℕ
  e : ℕ

/-- The bounds hold. -/
structure PV.Good (a : PV) (x : Binary64 × Binary64) (X : ℝ) : Prop where
  f1 : Fin64 x.1
  f2 : Fin64 x.2
  m : |X| * 2 ^ 256 ≤ a.m
  l : |val x.2| * 2 ^ 256 ≤ a.l
  e : |val x.1 + val x.2 - X| * 2 ^ 256 ≤ a.e

/-- The rounding error of a value below `M`. -/
def rd (M : ℕ) : ℕ := M / 2 ^ 53 + 2

theorem rd_ok {v : ℝ} {M : ℕ} (h : |v| * 2 ^ 256 ≤ M) : |Model.roundAt fmt v - v| * 2 ^ 256 ≤ rd M := by
  have k := roundAt_err v
  rw [u_val] at k
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have k1 := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := M) (b := 2 ^ 53) (by positivity)).le
  have k2 := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  unfold rd
  push_cast at k1 ⊢
  have k3 : η * 2 ^ 256 ≤ 1 := (mul_le_mul_of_nonneg_right hη (by positivity)).trans (by norm_num)
  norm_num at k1 k2 k3 h ⊢
  linarith only [k1, k2, k3, h]

/-- A product of bounds. -/
theorem mul_bd {x y : ℝ} {A B : ℕ} (hx : |x| * 2 ^ 256 ≤ A) (hy : |y| * 2 ^ 256 ≤ B) : |x * y| * 2 ^ 256 ≤ ((A * B / 2 ^ 256 + 1 : ℕ) : ℝ) := by
  have k1 := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := A * B) (b := 2 ^ 256) (by positivity)).le
  have k2 := mul_le_mul hx hy (by positivity) (Nat.cast_nonneg _)
  push_cast at k1 ⊢
  rw [abs_mul]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  linarith only [k1, k2]

theorem add_bd {x y : ℝ} {A B : ℕ} (hx : |x| * 2 ^ 256 ≤ A) (hy : |y| * 2 ^ 256 ≤ B) : |x + y| * 2 ^ 256 ≤ ((A + B : ℕ) : ℝ) := by
  have := mul_le_mul_of_nonneg_right (abs_add_le x y) (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  push_cast; linarith only [hx, hy, this]

/-- A bound of the high word. -/
def PV.hi (a : PV) : ℕ := a.m + a.l + a.e

theorem PV.Good.hi {a : PV} {x : Binary64 × Binary64} {X : ℝ} (h : a.Good x X) : |val x.1| * 2 ^ 256 ≤ a.hi := by
  have := add_bd (add_bd h.e h.m) (show |-val x.2| * 2 ^ 256 ≤ a.l by rw [abs_neg]; exact h.l)
  rw [show val x.1 + val x.2 - X + X + -val x.2 = val x.1 by ring] at this
  refine this.trans (le_of_eq ?_); unfold PV.hi; push_cast; ring

/-! ## The product -/

def pmul (b : Bool) (x y : Binary64 × Binary64) : Binary64 × Binary64 :=
  (x.1 * y.1, mulE b x.1 y.1 (x.1 * y.1) + (x.1 * y.2 + x.2 * y.1))

/-- The bounds of a product; they need `PV.mulOK`. -/
def PV.mul (a b : PV) : PV :=
  let u := a.hi * b.l / 2 ^ 256 + 1
  let v := a.l * b.hi / 2 ^ 256 + 1
  let w := u + rd u + (v + rd v)
  let t := rd (a.hi * b.hi / 2 ^ 256 + 1) + 1 + (w + rd w)
  ⟨a.m * b.m / 2 ^ 256 + 1, t + rd t, 1 + rd u + rd v + rd w + rd t + (a.l * b.l / 2 ^ 256 + 1) + (a.e * (b.m + b.e) / 2 ^ 256 + 1) + (a.m * b.e / 2 ^ 256 + 1)⟩

def PV.mulOK (a b : PV) : Bool := decide (a.hi ≤ 2 ^ 261) && decide (b.hi ≤ 2 ^ 261) && decide (a.l ≤ 2 ^ 261) && decide (b.l ≤ 2 ^ 261)

private theorem small_of {x : ℝ} {A n : ℕ} (h : |x| * 2 ^ 256 ≤ A) (hA : A ≤ 2 ^ (256 + n)) : |x| ≤ 2 ^ n := by
  have : |x| * 2 ^ 256 ≤ 2 ^ n * 2 ^ 256 := h.trans ((Nat.cast_le (α := ℝ)).2 hA |>.trans (le_of_eq (by push_cast; rw [pow_add]; ring)))
  exact le_of_mul_le_mul_right this (by positivity)

private theorem mulr {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A B : ℕ} (hx : |val x| * 2 ^ 256 ≤ A) (hy : |val y| * 2 ^ 256 ≤ B)
    (hA : A ≤ 2 ^ 261) (hB : B ≤ 2 ^ 261) : Fin64 (x * y) ∧ |val (x * y) - val x * val y| * 2 ^ 256 ≤ rd (A * B / 2 ^ 256 + 1) ∧
      |val (x * y)| * 2 ^ 256 ≤ ((A * B / 2 ^ 256 + 1 + rd (A * B / 2 ^ 256 + 1) : ℕ) : ℝ) := by
  have h1 := small_of (n := 5) hx hA
  have h2 := small_of (n := 5) hy hB
  have h3 : |val x * val y| ≤ 2 ^ 64 := by
    rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f, v⟩ := mul_ok fx fy h3
  have b := mul_bd hx hy
  have r := rd_ok b
  rw [← v] at r
  refine ⟨f, r, ?_⟩
  have := add_bd b r
  rwa [show val x * val y + (val (x * y) - val x * val y) = val (x * y) by ring] at this

private theorem addr {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) {A B : ℕ} (hx : |val x| * 2 ^ 256 ≤ A) (hy : |val y| * 2 ^ 256 ≤ B)
    (hAB : A + B ≤ 2 ^ (256 + 64)) : Fin64 (x + y) ∧ |val (x + y) - (val x + val y)| * 2 ^ 256 ≤ rd (A + B) ∧
      |val (x + y)| * 2 ^ 256 ≤ ((A + B + rd (A + B) : ℕ) : ℝ) := by
  have b := add_bd hx hy
  obtain ⟨f, v⟩ := add_ok fx fy (small_of (n := 64) b hAB)
  have r := rd_ok b
  rw [← v] at r
  refine ⟨f, r, ?_⟩
  have := add_bd b r
  rwa [show val x + val y + (val (x + y) - (val x + val y)) = val (x + y) by ring] at this

private theorem rd_le {M n : ℕ} (h : M ≤ 2 ^ n) : rd M ≤ 2 ^ n + 2 := by
  unfold rd; exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans h) 2

theorem PV.mul_good (b : Bool) {a c : PV} {x y : Binary64 × Binary64} {X Y : ℝ} (hx : a.Good x X) (hy : c.Good y Y)
    (h : a.mulOK c = true) : (a.mul c).Good (pmul b x y) (X * Y) := by
  simp only [PV.mulOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have a1 := small_of (n := 5) hx.hi h1
  have a2 := small_of (n := 5) hy.hi h2
  have q : ∀ {A B : ℕ}, A ≤ 2 ^ 261 → B ≤ 2 ^ 261 → A * B / 2 ^ 256 + 1 ≤ 2 ^ 267 := fun {A B} hA hB => by
    have : A * B / 2 ^ 256 ≤ 2 ^ 266 := by
      refine Nat.div_le_of_le_mul ((Nat.mul_le_mul hA hB).trans (by norm_num))
    exact (Nat.add_le_add_right this 1).trans (by norm_num)
  obtain ⟨fu, eu, bu⟩ := mulr hx.f1 hy.f2 hx.hi hy.l h1 h4
  obtain ⟨fv, ev, bv⟩ := mulr hx.f2 hy.f1 hx.l hy.hi h3 h2
  obtain ⟨fp, ep, -⟩ := mulr hx.f1 hy.f1 hx.hi hy.hi h1 h2
  have h3' : |val x.1 * val y.1| ≤ 2 ^ 11 := by
    rw [abs_mul]; exact (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fe, ee⟩ := mulE_err300 b hx.f1 hy.f1 (a1.trans (by norm_num)) (a2.trans (by norm_num)) h3'
  have ee' : |val (mulE b x.1 y.1 (x.1 * y.1)) - (val x.1 * val y.1 - val (x.1 * y.1))| * 2 ^ 256 ≤ ((1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_right ee (by positivity)).trans (by norm_num)
  have be := add_bd (by rw [abs_sub_comm] at ep; exact ep) ee'
  rw [show val x.1 * val y.1 - val (x.1 * y.1) + (val (mulE b x.1 y.1 (x.1 * y.1)) - (val x.1 * val y.1 - val (x.1 * y.1))) =
    val (mulE b x.1 y.1 (x.1 * y.1)) by ring] at be
  have b1 := q h1 h4
  have b2 := q h3 h2
  have b3 := q h1 h2
  simp only [PV.mul]
  generalize a.hi * c.l / 2 ^ 256 + 1 = u at eu bu b1 ⊢
  generalize a.l * c.hi / 2 ^ 256 + 1 = v at ev bv b2 ⊢
  generalize a.hi * c.hi / 2 ^ 256 + 1 = p at ep be b3 ⊢
  have c1 := rd_le b1
  have c2 := rd_le b2
  have c3 := rd_le b3
  have w1 : u + rd u + (v + rd v) ≤ 2 ^ 270 := by
    refine (Nat.add_le_add (Nat.add_le_add b1 c1) (Nat.add_le_add b2 c2)).trans (by norm_num)
  obtain ⟨fw, ew, bw⟩ := addr fu fv bu bv (w1.trans (by norm_num))
  generalize u + rd u + (v + rd v) = w at ew bw w1 ⊢
  have c4 := rd_le w1
  have t1 : rd p + 1 + (w + rd w) ≤ 2 ^ (256 + 64) := by
    refine (Nat.add_le_add (Nat.add_le_add_right c3 1) (Nat.add_le_add w1 c4)).trans (by norm_num)
  obtain ⟨ft, et, bt⟩ := addr fe fw be bw t1
  generalize rd p + 1 + (w + rd w) = t at et bt ⊢
  have r1 := mul_bd hx.l hy.l
  have r2 := mul_bd hx.e (show |val y.1 + val y.2| * 2 ^ 256 ≤ ((c.m + c.e : ℕ) : ℝ) by
    have := add_bd hy.m hy.e; rwa [show Y + (val y.1 + val y.2 - Y) = val y.1 + val y.2 by ring] at this)
  have r3 := mul_bd hx.m hy.e
  refine ⟨fp, ft, mul_bd hx.m hy.m, bt, ?_⟩
  have e := add_bd (add_bd (add_bd (add_bd (add_bd (add_bd (add_bd ee' eu) ev) ew) et)
    (show |-(val x.2 * val y.2)| * 2 ^ 256 ≤ _ by rw [abs_neg]; exact r1)) r2) r3
  refine le_trans (le_of_eq ?_) e
  congr 2
  simp only [pmul]
  ring

/-! ## The sum -/

def padd (x y : Binary64 × Binary64) : Binary64 × Binary64 := ((t2s x.1 y.1).1, (t2s x.1 y.1).2 + (x.2 + y.2))

/-- The bounds of a sum; they need `PV.addOK`. -/
def PV.add (a b : PV) : PV :=
  let w := a.l + b.l
  let t := rd (a.hi + b.hi) + (w + rd w)
  ⟨a.m + b.m, t + rd t, rd w + rd t + a.e + b.e⟩

def PV.addOK (a b : PV) : Bool := decide (a.hi + b.hi ≤ 2 ^ 300)

theorem PV.add_good {a c : PV} {x y : Binary64 × Binary64} {X Y : ℝ} (hx : a.Good x X) (hy : c.Good y Y)
    (h : a.addOK c = true) : (a.add c).Good (padd x y) (X + Y) := by
  have h := of_decide_eq_true h
  have hl : a.l + c.l ≤ 2 ^ 300 := le_trans (by unfold PV.hi; omega) h
  have h1 := small_of (n := 44) (hx.hi.trans (Nat.cast_le.2 (Nat.le_add_right _ c.hi))) h
  have h2 := small_of (n := 44) (hy.hi.trans (Nat.cast_le.2 (Nat.le_add_left _ a.hi))) h
  obtain ⟨fs, ft, vs, vt⟩ := t2s_spec hx.f1 hy.f1 (h1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have es := rd_ok (add_bd hx.hi hy.hi)
  rw [← vs, abs_sub_comm, ← vt, add_sub_cancel_left] at es
  obtain ⟨fw, ew, bw⟩ := addr hx.f2 hy.f2 hx.l hy.l (hl.trans (by norm_num))
  simp only [PV.add]
  generalize a.l + c.l = w at ew bw hl ⊢
  have c1 := rd_le h
  have c2 := rd_le hl
  generalize a.hi + c.hi = p at es c1 ⊢
  obtain ⟨fr, er, br⟩ := addr ft fw es bw ((Nat.add_le_add c1 (Nat.add_le_add hl c2)).trans (by norm_num))
  refine ⟨fs, fr, add_bd hx.m hy.m, br, ?_⟩
  refine le_trans (le_of_eq ?_) (add_bd (add_bd (add_bd ew er) hx.e) hy.e)
  congr 2
  simp only [padd]
  linear_combination vt

/-! ## The programs -/

/-- A program on pairs: a variable, a constant of two words, a product, a sum, a binding. -/
inductive PE where
  | v (i : ℕ)
  | c (h l : ℕ)
  | mul (a b : PE)
  | add (a b : PE)
  | lt (a b : PE)

def PE.run (b : Bool) : PE → List (Binary64 × Binary64) → Binary64 × Binary64
  | .v i, xs => xs.getD i (SL.word 0, SL.word 0)
  | .c h l, _ => (SL.word h, SL.word l)
  | .mul p q, xs => pmul b (p.run b xs) (q.run b xs)
  | .add p q, xs => padd (p.run b xs) (q.run b xs)
  | .lt p q, xs => q.run b (p.run b xs :: xs)

noncomputable def PE.real : PE → List ℝ → ℝ
  | .v i, Xs => Xs.getD i 0
  | .c h l, _ => val (SL.word h) + val (SL.word l)
  | .mul p q, Xs => p.real Xs * q.real Xs
  | .add p q, Xs => p.real Xs + q.real Xs
  | .lt p q, Xs => q.real (p.real Xs :: Xs)

/-- The bounds of a word. -/
def cW (w : ℕ) : Option ℕ := (SL.cst w).bind fun a => if a.p = 0 then some a.m else none

def PE.iv : PE → List PV → Option PV
  | .v i, as => as[i]?
  | .c h l, _ => (cW h).bind fun a => (cW l).bind fun b => some ⟨a + b, b, 0⟩
  | .mul p q, as => (p.iv as).bind fun a => (q.iv as).bind fun b => if a.mulOK b then some (a.mul b) else none
  | .add p q, as => (p.iv as).bind fun a => (q.iv as).bind fun b => if a.addOK b then some (a.add b) else none
  | .lt p q, as => (p.iv as).bind fun a => q.iv (a :: as)

/-- The bounds hold for the variables. -/
def Goods : List PV → List (Binary64 × Binary64) → List ℝ → Prop
  | [], [], [] => True
  | a :: as, x :: xs, X :: Xs => a.Good x X ∧ Goods as xs Xs
  | _, _, _ => False

theorem Goods.get : ∀ {as : List PV} {xs : List (Binary64 × Binary64)} {Xs : List ℝ} {i : ℕ} {a : PV}, Goods as xs Xs → as[i]? = some a →
    a.Good (xs.getD i (SL.word 0, SL.word 0)) (Xs.getD i 0)
  | _ :: _, _ :: _, _ :: _, 0, _, h, e => by simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact h.1
  | _ :: _, _ :: _, _ :: _, i + 1, _, h, e => by
    simp only [List.getElem?_cons_succ] at e; simpa only [List.getD_cons_succ] using h.2.get e
  | [], _, _, _, _, _, e => by simp at e

theorem cW_ok {w m : ℕ} (h : cW w = some m) : Fin64 (SL.word w) ∧ |val (SL.word w)| * 2 ^ 256 ≤ m := by
  unfold cW at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    have g := SL.cst_good (ρ := 1) w ha
    have k := g.2.m
    rw [one_pow, mul_one, SL.S_eq, h] at k
    exact ⟨g.1, k⟩
  · exact absurd h (by simp)

/-- **The bounds of a program hold.** -/
theorem PE.sound (b : Bool) : ∀ (p : PE) {as : List PV} {xs : List (Binary64 × Binary64)} {Xs : List ℝ} {r : PV}, Goods as xs Xs →
    p.iv as = some r → r.Good (p.run b xs) (p.real Xs)
  | .v i, _, _, _, _, g, h => g.get h
  | .c h l, as, xs, Xs, r, g, e => by
    simp only [PE.iv, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨m1, h1, m2, h2, rfl⟩ := e
    obtain ⟨f1, k1⟩ := cW_ok h1
    obtain ⟨f2, k2⟩ := cW_ok h2
    exact ⟨f1, f2, add_bd k1 k2, k2, by simp [PE.run, PE.real]⟩
  | .mul p q, as, xs, Xs, r, g, e => by
    simp only [PE.iv, Option.bind_eq_some_iff] at e
    obtain ⟨a, h1, c, h2, e⟩ := e
    split at e
    · rename_i hk
      simp only [Option.some.injEq] at e; subst e
      exact PV.mul_good b (p.sound b g h1) (q.sound b g h2) hk
    · exact absurd e (by simp)
  | .add p q, as, xs, Xs, r, g, e => by
    simp only [PE.iv, Option.bind_eq_some_iff] at e
    obtain ⟨a, h1, c, h2, e⟩ := e
    split at e
    · rename_i hk
      simp only [Option.some.injEq] at e; subst e
      exact PV.add_good (p.sound b g h1) (q.sound b g h2) hk
    · exact absurd e (by simp)
  | .lt p q, as, xs, Xs, r, g, e => by
    simp only [PE.iv, Option.bind_eq_some_iff] at e
    obtain ⟨a, h1, h2⟩ := e
    exact q.sound b (as := a :: as) (xs := p.run b xs :: xs) (Xs := p.real Xs :: Xs) ⟨p.sound b g h1, g⟩ h2

end Mathri.Special.F64
