/-
Lommel's formula: a solution of order `n` is `P_n(1/x)·f₁ + Q_n(1/x)·f₀`, `P_n` and `Q_n` with integer coefficients (`lomP`, `lomQ`, `sN_lom`),
and its amplification of the errors of `f₀` and `f₁` where the program uses it (`amp_ok`): with `f = f_n` and `D = x·f_n'`

    A/2^12·(|P_n| + |Q_n|) + 2^-9 ≤ 97/100·max((|f| + |D|)/2, |D|).

The check (`lomC`) is one cell `|x - a/16| ≤ 1/16` at a time: `f` and `D` at the centre from the enclosures of `f₀` and `f₁` there, and on
the cell from the equation `(x·f')' = -(x² - n²)·f/x` (`osc`).
-/
module

public import Mathri.Special.BesselN.Order
public import Mathri.Special.BesselN.F64.Fit
public import Mathri.Special.BesselJ.F64.Rows
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly Mathri.Special.BesselJ Mathri.Special.Ball

/-! ## The formula -/

def lomP : ℕ → List ℤ
  | 0 => []
  | 1 => [1]
  | n + 2 => add (0 :: smul (2 * (n + 1)) (lomP (n + 1))) (smul (-1) (lomP n))

def lomQ : ℕ → List ℤ
  | 0 => [1]
  | 1 => []
  | n + 2 => add (0 :: smul (2 * (n + 1)) (lomQ (n + 1))) (smul (-1) (lomQ n))

theorem sN_lom (f₀ f₁ : ℝ → ℝ) (x : ℝ) : ∀ n : ℕ, sN f₀ f₁ n x = ev (lomP n) (1 / x) * f₁ x + ev (lomQ n) (1 / x) * f₀ x
  | 0 => by simp [sN, lomP, lomQ, ev]
  | 1 => by simp [sN, lomP, lomQ, ev]
  | n + 2 => by
    rw [sN_rec, sN_lom f₀ f₁ x (n + 1), sN_lom f₀ f₁ x n, lomP, lomQ]
    simp only [ev_add, ev_smul, ev]
    push_cast; ring

/-! ## A cell -/

/-- `v^(length)·p(u/v)`. -/
def hm (u v : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c * v ^ (p.length + 1) + u * hm u v p

theorem hm_ev (u : ℤ) {v : ℤ} (hv : v ≠ 0) : ∀ p : List ℤ, (hm u v p : ℝ) = v ^ p.length * ev p (u / v)
  | [] => by simp [hm, ev]
  | c :: p => by
    have v0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    rw [hm, List.length_cons, ev]; push_cast; rw [hm_ev u hv p]; field_simp; ring

/-- The ball of `f_n(a/16)` from those of `f₀` and `f₁`. -/
def fB (P Q : List ℤ) (a : ℕ) (F0 F1 : B) : B :=
  lin (hm 16 a P * a ^ Q.length) (hm 16 a Q * a ^ P.length) (a ^ (P.length + Q.length)) F1 F0

/-- What `lomC` checks of the numbers: `F`, `G` balls of `f` and `D` at `a/16`, `S/2^20` a bound of `|P| + |Q|`. -/
def lomNum (A K n a S : ℕ) (F G : B) : Bool :=
  forceN (max (4 * ((a + 1) ^ 2 - 256 * n ^ 2) / (a + 1)) (4 * (256 * n ^ 2 - (a - 1) ^ 2) / (a - 1)) + 1) fun k =>
  forceN (F.m.natAbs + F.r) fun Fh => forceN (G.m.natAbs + G.r) fun Gh =>
  forceN ((1024 * (a - 1) * Fh + 1024 * Gh) / (1024 * (a - 1) - k) + 1) fun m =>
  forceZ ((F.m.natAbs : ℤ) - F.r - ((Gh + (k * m / 1024 + 1)) / (a - 1) + 1 : ℕ)) fun f0 =>
  forceZ (max ((G.m.natAbs : ℤ) - G.r - (k * m / 1024 + 1 : ℕ)) 0) fun d0 =>
  forceN (100 * (A * S + 2 ^ 23) * 2 ^ K) fun T =>
  decide (k < 1024 * (a - 1)) && (decide ((2 * T : ℕ) ≤ 97 * 2 ^ 32 * (f0 + d0)) || decide ((T : ℕ) ≤ 97 * 2 ^ 32 * d0))

/-- A bound of `|p(1/x)|` on the cell, in units of `2^-20`. -/
def sB (a : ℕ) (p : List ℤ) : ℕ := cmpF ((a ^ 2 - 1 : ℕ) : ℤ) (16 * a) 16 p l1 * 2 ^ 20 / (a ^ 2 - 1) ^ p.length + 1

def lomC (A K : ℕ) (P Q P' Q' : List ℤ) (n a : ℕ) (F0 F1 : B) : Bool :=
  decide (2 ≤ a) && forceB (fB P Q a F0 F1) fun F => forceB (lin (16 * n) (-a) 16 F (fB P' Q' a F0 F1)) fun G =>
    forceN (sB a P + sB a Q) fun S => lomNum A K n a S F G

/-- What the program needs at `x`. -/
def Amp (A : ℕ) (f₀ f₁ : ℝ → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  A / 2 ^ 12 * (|ev (lomP n) (1 / x)| + |ev (lomQ n) (1 / x)|) + 1 / 2 ^ 9 ≤
    97 / 100 * max ((|sN f₀ f₁ n x| + |dN f₀ f₁ n x|) / 2) |dN f₀ f₁ n x|

/-- `f` and `D = x·f'` near `c`, from their values at `c`. -/
private theorem osc {f D : ℝ → ℝ} {n c h lam k F G m : ℝ} (hl : 0 < c - h) (h0 : 0 ≤ h)
    (hf : ∀ x, 0 < x → HasDerivAt f (D x / x) x) (hD : ∀ x, 0 < x → HasDerivAt D ((n ^ 2 - x ^ 2) * f x / x) x)
    (hF : |f c| ≤ F) (hG : |D c| ≤ G) (hk : ∀ x, c - h ≤ x → x ≤ c + h → |n ^ 2 - x ^ 2| / x * h ≤ k) (hlam : h / (c - h) ≤ lam)
    (hm : F + lam * (G + k * m) ≤ m) (h1 : lam * k < 1) {x : ℝ} (x0 : c - h ≤ x) (x1 : x ≤ c + h) :
    |f x - f c| ≤ lam * (G + k * m) ∧ |D x - D c| ≤ k * m := by
  set I := Set.Icc (c - h) (c + h) with hI
  have cI : c ∈ I := ⟨by linarith only [h0], by linarith only [h0]⟩
  have pos : ∀ y ∈ I, 0 < y := fun y hy => hl.trans_le hy.1
  have l0 : 0 ≤ lam := (div_nonneg h0 hl.le).trans hlam
  have k0 : 0 ≤ k := (mul_nonneg (div_nonneg (abs_nonneg _) (pos c cI).le) h0).trans (hk c cI.1 cI.2)
  have ab : ∀ y ∈ I, |y - c| ≤ h := fun y hy => abs_le.2 ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  obtain ⟨p, pI, hp⟩ := isCompact_Icc.exists_isMaxOn ⟨c, cI⟩
    (fun y hy => ((hf y (pos y hy)).continuousAt.abs).continuousWithinAt : ContinuousOn (fun y => |f y|) I)
  set s := |f p| with hs
  have s0 : 0 ≤ s := abs_nonneg _
  have hp : ∀ y ∈ I, |f y| ≤ s := hp
  have dD : ∀ y ∈ I, |D y - D c| ≤ k * s := by
    intro y hy
    rcases h0.eq_or_lt with e | hpos
    · have : y = c := by have := ab y hy; rw [← e] at this; linarith only [abs_nonpos_iff.1 this]
      rw [this, sub_self, abs_zero]; exact mul_nonneg k0 s0
    have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := D) (f' := fun z => (n ^ 2 - z ^ 2) * f z / z) (C := k * s / h) (s := I)
      (fun z hz => (hD z (pos z hz)).hasDerivWithinAt) (fun z hz => by
        rw [Real.norm_eq_abs, le_div_iff₀ hpos, abs_div, abs_mul, abs_of_pos (pos z hz)]
        have := mul_le_mul (hk z hz.1 hz.2) (hp z hz) (abs_nonneg _) k0
        refine le_trans (le_of_eq ?_) this; ring) (convex_Icc _ _) cI hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at b
    refine b.trans ((mul_le_mul_of_nonneg_left (ab y hy) (by positivity)).trans (le_of_eq (by field_simp)))
  have G0 : 0 ≤ G := (abs_nonneg _).trans hG
  have df : ∀ y ∈ I, |f y - f c| ≤ lam * (G + k * s) := by
    intro y hy
    have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun z => D z / z) (C := (G + k * s) / (c - h)) (s := I)
      (fun z hz => (hf z (pos z hz)).hasDerivWithinAt) (fun z hz => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos z hz)]
        refine div_le_div₀ (by positivity) ?_ hl hz.1
        have := abs_add_le (D z - D c) (D c)
        rw [sub_add_cancel] at this
        linarith only [this, dD z hz, hG]) (convex_Icc _ _) cI hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at b
    refine b.trans ((mul_le_mul_of_nonneg_left (ab y hy) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm lam]
    exact mul_le_mul_of_nonneg_left hlam (by positivity)
  have sm : s ≤ m := by
    have a := df p pI
    have b := abs_add_le (f p - f c) (f c)
    rw [sub_add_cancel, ← hs] at b
    have q : (1 - lam * k) * (s - m) ≤ 0 := by linarith only [a, b, hF, hm]
    by_contra hc
    exact absurd q (not_le.2 (mul_pos (by linarith only [h1]) (by linarith only [hc])))
  have km := mul_le_mul_of_nonneg_left sm k0
  exact ⟨(df x ⟨x0, x1⟩).trans (mul_le_mul_of_nonneg_left (by linarith only [km]) l0), (dD x ⟨x0, x1⟩).trans km⟩

/-- The bound of a polynomial on the cell. -/
theorem sB_ok {a : ℕ} (ha : 2 ≤ a) (p : List ℤ) {x : ℝ} (h0 : ((a : ℝ) - 1) / 16 ≤ x) (h1 : x ≤ (a + 1) / 16) :
    |ev p (1 / x)| ≤ sB a p / 2 ^ 20 := by
  have aR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have x0 : 0 < x := lt_of_lt_of_le (by linarith only [aR]) h0
  set N : ℕ := a ^ 2 - 1 with hN
  have eNR : (N : ℝ) = (a : ℝ) ^ 2 - 1 := by
    have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [hN]; push_cast [Nat.cast_sub this]; ring
  have N0 : (0 : ℝ) < N := by rw [eNR]; nlinarith only [aR]
  -- the point of `[-1, 1]`
  set w := ((N : ℝ) / x - 16 * a) / 16 with hw
  have w1 : |w| ≤ 1 := by
    have e1 : (N : ℝ) / x ≤ 16 * (a + 1) := by
      rw [div_le_iff₀ x0, eNR]
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 16 * (a + 1))
      linarith only [this]
    have e2 : 16 * ((a : ℝ) - 1) ≤ (N : ℝ) / x := by
      rw [le_div_iff₀ x0, eNR]
      have := mul_le_mul_of_nonneg_left h1 (by linarith only [aR] : (0 : ℝ) ≤ 16 * (a - 1))
      linarith only [this]
    rw [hw, abs_le]; constructor <;> linarith only [e1, e2]
  have c := cmp_ev (N := (N : ℤ)) (by exact_mod_cast N0.ne') (16 * a) 16 w p
  have b := ev_le_l1 (cmp (N : ℤ) (16 * a) 16 p) w1
  rw [c] at b
  push_cast at b
  rw [show (16 * (a : ℝ) + 16 * w) / N = 1 / x by rw [hw]; field_simp; ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ p.length)] at b
  unfold sB
  rw [cmpF_eq, ← hN]
  set L := l1 (cmp (N : ℤ) (16 * a) 16 p) with hL
  have d : L * 2 ^ 20 ≤ (L * 2 ^ 20 / N ^ p.length + 1) * N ^ p.length := by
    have := Nat.lt_div_mul_add (a := L * 2 ^ 20) (b := N ^ p.length) (Nat.pow_pos (by exact_mod_cast N0))
    rw [add_mul, one_mul]; exact this.le
  have d' : (L : ℝ) * 2 ^ 20 ≤ ((L * 2 ^ 20 / N ^ p.length + 1 : ℕ) : ℝ) * N ^ p.length := by exact_mod_cast d
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (a := (N : ℝ) ^ p.length) ?_ (by positivity)
  have := mul_le_mul_of_nonneg_right b (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  linarith only [this, d']

private theorem nd (a b : ℕ) (hb : 0 < b) : (a : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) * b := by
  have := Nat.lt_div_mul_add (a := a) hb
  have h : a ≤ (a / b + 1) * b := by rw [add_mul, one_mul]; exact this.le
  exact_mod_cast h

/-- The numbers of a cell. -/
theorem numC_ok {A K n a S : ℕ} {F G : B} (H : lomNum A K n a S F G = true) (ha : 2 ≤ a) {f D : ℝ → ℝ}
    (hf : ∀ x, 0 < x → HasDerivAt f (D x / x) x) (hD : ∀ x, 0 < x → HasDerivAt D ((n ^ 2 - x ^ 2) * f x / x) x)
    (iF : In K F (f (a / 16))) (iG : In K G (D (a / 16))) {x : ℝ} (h0 : ((a : ℝ) - 1) / 16 ≤ x) (h1 : x ≤ (a + 1) / 16) :
    A / 2 ^ 12 * ((S : ℝ) / 2 ^ 20) + 1 / 2 ^ 9 ≤ 97 / 100 * max ((|f x| + |D x|) / 2) |D x| := by
  simp only [lomNum, forceN_eq, forceZ_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at H
  set k := max (4 * ((a + 1) ^ 2 - 256 * n ^ 2) / (a + 1)) (4 * (256 * n ^ 2 - (a - 1) ^ 2) / (a - 1)) + 1 with hk
  set Fh := F.m.natAbs + F.r with hFh
  set Gh := G.m.natAbs + G.r with hGh
  set m := (1024 * (a - 1) * Fh + 1024 * Gh) / (1024 * (a - 1) - k) + 1 with hm
  set c := k * m / 1024 + 1 with hc
  set e := (Gh + c) / (a - 1) + 1 with he
  obtain ⟨hk1, H⟩ := H
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
  rw [Nat.add_sub_cancel] at *
  have a0 : 0 < a := by omega
  have aR : (0 : ℝ) < a := by exact_mod_cast a0
  push_cast at h0 h1 iF iG
  rw [add_sub_cancel_right] at h0
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  have ab : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have up : ∀ {B : B} {v : ℝ}, In K B v → |v| ≤ ((B.m.natAbs + B.r : ℕ) : ℝ) / 2 ^ K ∧ ((B.m.natAbs : ℤ) - B.r : ℝ) / 2 ^ K ≤ |v| := by
    intro B v h
    unfold In at h
    have e : |v| * 2 ^ K = |2 ^ K * v| := by rw [abs_mul, abs_of_pos K0, mul_comm]
    have t1 := abs_sub_abs_le_abs_sub (2 ^ K * v) B.m
    have t2 := abs_sub_abs_le_abs_sub (B.m : ℝ) (2 ^ K * v)
    rw [abs_sub_comm] at t2
    rw [le_div_iff₀ K0, div_le_iff₀ K0, e]
    push_cast
    rw [ab]
    constructor <;> linarith only [h, t1, t2]
  obtain ⟨F1, F0⟩ := up iF
  obtain ⟨G1, G0⟩ := up iG
  rw [← hFh] at F1
  rw [← hGh] at G1
  have kR : (k : ℝ) < 1024 * a := by exact_mod_cast hk1
  -- the bound of the magnitude
  have m1 : (1024 * a * Fh + 1024 * Gh : ℝ) ≤ m * (1024 * a - k) := by
    have := nd (1024 * a * Fh + 1024 * Gh) (1024 * a - k) (by omega)
    rw [← hm] at this
    push_cast [Nat.cast_sub hk1.le] at this; exact this
  have c1 : (k * m : ℝ) ≤ c * 1024 := by have := nd (k * m) 1024 (by norm_num); rw [← hc] at this; push_cast at this ⊢; exact_mod_cast this
  have e1 : (Gh + c : ℝ) ≤ e * a := by have := nd (Gh + c) a a0; rw [← he] at this; push_cast at this ⊢; exact_mod_cast this
  have key := osc (f := f) (D := D) (n := n) (c := ((a : ℝ) + 1) / 16) (h := 1 / 16) (lam := 1 / a) (k := k / 1024) (F := Fh / 2 ^ K) (G := Gh / 2 ^ K)
    (m := m / 2 ^ K) (x := x) (by rw [← sub_div, add_sub_cancel_right]; positivity) (by norm_num) hf hD F1 G1
    (fun y y0 y1 => by
      rw [← sub_div, add_sub_cancel_right] at y0
      have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
      have u1 : 4 * (((a : ℝ) + 2) ^ 2 - 256 * n ^ 2) ≤ k * (a + 2) := by
        have q := nd (4 * ((a + 1 + 1) ^ 2 - 256 * n ^ 2)) (a + 1 + 1) (by omega)
        have q2 : 4 * ((a + 1 + 1) ^ 2 - 256 * n ^ 2) / (a + 1 + 1) + 1 ≤ k := Nat.succ_le_succ (le_max_left _ _)
        have q3 : ((4 * ((a + 1 + 1) ^ 2 - 256 * n ^ 2) / (a + 1 + 1) + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast q2
        have q4 := mul_le_mul_of_nonneg_right q3 (by positivity : (0 : ℝ) ≤ ((a + 1 + 1 : ℕ) : ℝ))
        have q5 : 4 * ((((a + 1 + 1) ^ 2 : ℕ) : ℝ) - ((256 * n ^ 2 : ℕ) : ℝ)) ≤ ((4 * ((a + 1 + 1) ^ 2 - 256 * n ^ 2) : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; push_cast
          exact mul_le_mul_of_nonneg_left (by have := le_tsub_add (b := (a + 1 + 1) ^ 2) (a := 256 * n ^ 2)
                                              have r : (((a + 1 + 1) ^ 2 : ℕ) : ℝ) ≤ ((a + 1 + 1) ^ 2 - 256 * n ^ 2 : ℕ) + (256 * n ^ 2 : ℕ) := by exact_mod_cast this
                                              push_cast at r; linarith only [r]) (by norm_num)
        push_cast at q q4 q5 ⊢
        linarith only [q, q4, q5]
      have u2 : 4 * (256 * (n : ℝ) ^ 2 - (a : ℝ) ^ 2) ≤ k * a := by
        have q := nd (4 * (256 * n ^ 2 - a ^ 2)) a a0
        have q2 : 4 * (256 * n ^ 2 - a ^ 2) / a + 1 ≤ k := Nat.succ_le_succ (le_max_right _ _)
        have q3 : ((4 * (256 * n ^ 2 - a ^ 2) / a + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast q2
        have q4 := mul_le_mul_of_nonneg_right q3 aR.le
        have this := le_tsub_add (b := 256 * n ^ 2) (a := a ^ 2)
        have r : ((256 * n ^ 2 : ℕ) : ℝ) ≤ (256 * n ^ 2 - a ^ 2 : ℕ) + (a ^ 2 : ℕ) := by exact_mod_cast this
        push_cast at q q4 r ⊢
        linarith only [q, q4, r]
      rw [mul_one_div, div_div, div_le_iff₀ (by positivity), abs_le]
      have z1 : y ≤ (a + 2) / 16 := y1.trans (le_of_eq (by ring))
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      constructor
      · -- `y² - n² ≤ k y/128`: convex, at the right end
        have t : 4 * ((16 * y) ^ 2 - 256 * n ^ 2) ≤ k * (16 * y) := by
          have p1 : 0 ≤ (a + 2 - 16 * y) := by linarith only [z1]
          have p2 := mul_nonneg p1 (by positivity : (0 : ℝ) ≤ 16 * y)
          have n0 : (0 : ℝ) ≤ 256 * n ^ 2 := by positivity
          refine le_of_mul_le_mul_right (a := (a : ℝ) + 2) ?_ (by positivity)
          have p3 := mul_le_mul_of_nonneg_right u1 (by positivity : (0 : ℝ) ≤ 16 * y)
          have p4 := mul_nonneg p1 n0
          have p5 := mul_nonneg p2 (by positivity : (0 : ℝ) ≤ (a : ℝ) + 2)
          nlinarith only [p3, p4, p5]
        linarith only [t]
      · have t : 4 * (256 * (n : ℝ) ^ 2 - (16 * y) ^ 2) ≤ k * (16 * y) := by
          have p1 : (0 : ℝ) ≤ 16 * y - a := by linarith only [y0]
          have p2 := mul_nonneg p1 (by linarith only [p1, aR] : (0 : ℝ) ≤ 16 * y + a)
          have p3 := mul_nonneg k0 p1
          linarith only [u2, p2, p3]
        linarith only [t])
    (le_of_eq (by rw [← sub_div, add_sub_cancel_right]; field_simp))
    (by
      rw [show (Fh : ℝ) / 2 ^ K + 1 / a * (Gh / 2 ^ K + k / 1024 * (m / 2 ^ K)) = (1024 * a * Fh + 1024 * Gh + k * m) / (1024 * a) / 2 ^ K by
        field_simp; ring, div_le_div_iff_of_pos_right K0, div_le_iff₀ (by positivity)]
      linarith only [m1])
    (by rw [one_div_mul_eq_div, div_lt_one aR, div_lt_iff₀ (by norm_num)]; linarith only [kR])
    (by linarith only [h0]) (by linarith only [h1])
  obtain ⟨k1, k2⟩ := key
  have kc : (k : ℝ) / 1024 * (m / 2 ^ K) ≤ c / 2 ^ K := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right K0]; linarith only [c1]
  have ke : 1 / (a : ℝ) * (Gh / 2 ^ K + k / 1024 * (m / 2 ^ K)) ≤ e / 2 ^ K := by
    refine (mul_le_mul_of_nonneg_left (add_le_add_right kc _) (by positivity)).trans ?_
    rw [← add_div, one_div_mul_eq_div, div_right_comm, div_le_div_iff_of_pos_right K0, div_le_iff₀ aR]; exact e1
  have lf : ((F.m.natAbs : ℤ) - F.r - e : ℝ) ≤ |f x| * 2 ^ K := by
    have t := abs_sub_abs_le_abs_sub (f ((a + 1) / 16)) (f x)
    rw [abs_sub_comm] at t
    have t' := t.trans (k1.trans ke)
    rw [div_le_iff₀ K0] at F0
    have := mul_le_mul_of_nonneg_right t' K0.le
    rw [div_mul_cancel₀ _ K0.ne'] at this
    linarith only [this, F0]
  have ld : ((max ((G.m.natAbs : ℤ) - G.r - c) 0 : ℤ) : ℝ) ≤ |D x| * 2 ^ K := by
    rw [Int.cast_max, Int.cast_zero]
    refine max_le ?_ (by positivity)
    have t := abs_sub_abs_le_abs_sub (D ((a + 1) / 16)) (D x)
    rw [abs_sub_comm] at t
    have t' := t.trans (k2.trans kc)
    rw [div_le_iff₀ K0] at G0
    have := mul_le_mul_of_nonneg_right t' K0.le
    rw [div_mul_cancel₀ _ K0.ne'] at this
    push_cast at this G0 ⊢
    linarith only [this, G0]
  have fin : ∀ {M : ℝ}, ((100 * (A * S + 2 ^ 23) * 2 ^ K : ℕ) : ℝ) ≤ 97 * 2 ^ 32 * (M * 2 ^ K) →
      A / 2 ^ 12 * ((S : ℝ) / 2 ^ 20) + 1 / 2 ^ 9 ≤ 97 / 100 * M := fun {M} h => by
    push_cast at h
    rw [← mul_assoc] at h
    have := le_of_mul_le_mul_right h K0
    linarith only [this]
  rcases H with h | h
  · refine (fin (M := (|f x| + |D x|) / 2) ?_).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have h' : ((2 * (100 * (A * S + 2 ^ 23) * 2 ^ K) : ℕ) : ℝ) ≤ 97 * 2 ^ 32 * (((F.m.natAbs : ℤ) - F.r - e : ℝ) + ((max ((G.m.natAbs : ℤ) - G.r - c) 0 : ℤ) : ℝ)) := by
      exact_mod_cast h
    rw [Nat.cast_mul] at h'
    push_cast at h' lf ld ⊢
    linarith only [h', lf, ld]
  · refine (fin (M := |D x|) ?_).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have h' : ((100 * (A * S + 2 ^ 23) * 2 ^ K : ℕ) : ℝ) ≤ 97 * 2 ^ 32 * ((max ((G.m.natAbs : ℤ) - G.r - c) 0 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h' ld ⊢
    linarith only [h', ld]

theorem lomC_ok {f₀ f₁ : ℝ → ℝ} (hs : Sol f₀ f₁) {A K n a : ℕ} {F0 F1 : B} (H : lomC A K (lomP n) (lomQ n) (lomP (n + 1)) (lomQ (n + 1)) n a F0 F1 = true)
    (i0 : In K F0 (f₀ (a / 16))) (i1 : In K F1 (f₁ (a / 16))) {x : ℝ} (h0 : ((a : ℝ) - 1) / 16 ≤ x) (h1 : x ≤ (a + 1) / 16) : Amp A f₀ f₁ n x := by
  simp only [lomC, forceB_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨ha, H⟩ := H
  have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have az : (a : ℤ) ≠ 0 := by exact_mod_cast a0.ne'
  have fb : ∀ k, In K (fB (lomP k) (lomQ k) a F0 F1) (sN f₀ f₁ k (a / 16)) := fun k => by
    refine in_eq (lin_ok i1 i0 _ _ (by positivity)) ?_
    rw [sN_lom, one_div_div]
    push_cast
    rw [hm_ev 16 az, hm_ev 16 az]
    push_cast
    rw [pow_add]; field_simp
  have gb : In K (lin (16 * n) (-a) 16 (fB (lomP n) (lomQ n) a F0 F1) (fB (lomP (n + 1)) (lomQ (n + 1)) a F0 F1)) (dN f₀ f₁ n (a / 16)) := by
    refine in_eq (lin_ok (fb n) (fb (n + 1)) _ _ (by norm_num)) ?_
    rw [dN]; push_cast; ring
  have := numC_ok H ha (fun x hx => sN_has hs hx n) (fun x hx => dN_has hs hx n) (fb n) gb h0 h1
  refine le_trans ?_ this
  have p := sB_ok ha (lomP n) h0 h1
  have q := sB_ok ha (lomQ n) h0 h1
  push_cast
  have := mul_le_mul_of_nonneg_left (add_le_add p q) (by positivity : (0 : ℝ) ≤ A / 2 ^ 12)
  linarith only [this]

/-- The orders from `n` on at one centre; those with `X n ≥ a + 1` do not come here. -/
def goN (A K a : ℕ) (F0 F1 : B) (X : ℕ → ℕ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | 0, _, _, _, _, _ => true
  | k + 1, n, P, Q, P', Q' => (decide (a + 1 ≤ X n) || lomC A K P Q P' Q' n a F0 F1) &&
    force (add (0 :: smul (2 * (n + 1)) P') (smul (-1) P)) fun P2 => force (add (0 :: smul (2 * (n + 1)) Q') (smul (-1) Q)) fun Q2 =>
      goN A K a F0 F1 X k (n + 1) P' Q' P2 Q2

theorem goN_spec {A K a : ℕ} {F0 F1 : B} {X : ℕ → ℕ} : ∀ {k n : ℕ}, goN A K a F0 F1 X k n (lomP n) (lomQ n) (lomP (n + 1)) (lomQ (n + 1)) = true →
    ∀ i < k, X (n + i) < a + 1 → lomC A K (lomP (n + i)) (lomQ (n + i)) (lomP (n + i + 1)) (lomQ (n + i + 1)) (n + i) a F0 F1 = true
  | 0, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, n, h, i, hi, hx => by
    simp only [goN, force_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1.resolve_left (not_le.2 hx)
    | succ i =>
      have := goN_spec (n := n + 1) (by simpa only [lomP, lomQ] using h.2) i (Nat.lt_of_succ_lt_succ hi) (by rwa [show n + 1 + i = n + (i + 1) by omega])
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

end Mathri.Special.BesselN.F64
