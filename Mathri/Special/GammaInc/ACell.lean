/-
The polynomials that the kernel certifies for all `a ≥ 1` of an interval at once, `1/a = (A + B·t)/2^i`, `|t| ≤ 2` (`AC`), and what follows
for `P(a, x)` and `Q(a, x)`: the series for `x ≤ a/H` (`AC.ser`), the fraction for `x ≥ H'·a` (`AC.frac`) and Temme's form between
(`AC.right`, `AC.left`). All polynomials are integers over `2^86`, and all approximations are multiples of `e(a, x/a)`; they hold
relatively up to one factor `K` for the cell, and Temme's form gives `|K - 1| ≤ 2^-62` (`AC.norm`).
-/
module

public import Mathri.Special.GammaInc.SerCell
public import Mathri.Special.GammaInc.FracCell
public import Mathri.Special.GammaInc.TemCell
public import Mathri.Special.GammaInc.TemEnd
import Mathri.Special.GammaInc.Top

@[expose] public section

namespace Mathri.Special.GammaInc

open FloatLib.Numerics Set Cheb

/-- `f` in the variable `mz f1 f2 fH` of `x/a`, `c` in `mz c1 c2 cH` of `a/x`, `s` and `s0` in `wz α β N`; `h` for `1/G`, `r` and `l` for
`J` at `λ = cH` and `λ = 1/fH`. -/
structure AC where
  A : Int
  B : Int
  i : ℕ
  fH : ℕ
  f1 : ℕ
  f2 : ℕ
  cH : ℕ
  c1 : ℕ
  c2 : ℕ
  α : Int
  β : Int
  N : Int
  f : Poly
  c : Poly
  s : Poly
  s0 : Row
  h : Row
  r : Row
  l : Row

/-- The shape: what the lemmas ask of the parameters. -/
def AC.okP (K : AC) : Bool := decide (0 < K.fH ∧ 0 < K.f1 ∧ 0 < K.f2 ∧ 0 < K.cH ∧ 0 < K.c1 ∧ 0 < K.c2 ∧ 0 < K.β ∧ 0 < K.N ∧
  9 * 2 ^ 86 ≤ 10 * rlow (rE K.h) ∧
  -- the ends of `w`
  (K.α + 2 * K.β) * (K.cH + 1) = K.N * (K.cH - 1) ∧ (K.α - 2 * K.β) * (K.fH + 1) = K.N * (1 - K.fH) ∧ K.cH ≤ 4)
def AC.okF (K : AC) : Bool := decide (pmag (pE (fres K.A K.B K.i K.fH K.f1 K.f2 K.h K.f)) * 2 ^ 64 ≤
  16 * min K.f1 K.f2 * K.f1 * K.fH * 2 ^ K.i * rlow (rE K.h))
def AC.okC (K : AC) : Bool := decide (pmag (pE (cres K.A K.B K.i K.cH K.c1 K.c2 K.h K.c)) * 2 ^ 64 ≤
  16 * min K.c1 K.c2 * K.c1 * K.cH * 2 ^ K.i * rlow (rE K.h))
def AC.okS (K : AC) : Bool := decide (pmag (pE (sres K.A K.B K.α K.β K.N K.i 86 K.s K.s0 K.h)) * 2 ^ 64 ≤
  2 * K.N ^ 3 * K.β * 2 ^ (86 + K.i))
/-- The ends of Temme's form. -/
def AC.okE (K : AC) : Bool :=
  decide (rmag (rE (radd (rsc K.cH (radd K.r (pat 2 K.s))) (rsc (-1) (pat 2 K.c)))) ≤ 2 ^ (86 - 67) ∧
    rmag (rE (radd (radd K.l (rsc (-1) (pat (-2) K.s))) (rsc (-1) (pat 2 K.f)))) ≤ 2 ^ (86 - 67))

/-- `a` in the interval, with its `t`. -/
def AC.In (K : AC) (a t : ℝ) : Prop := 1 ≤ a ∧ |t| ≤ 2 ∧ 1 / a = (K.A + K.B * t) / 2 ^ K.i

/-- The factor. -/
noncomputable def AC.k (K : AC) (a t : ℝ) : ℝ := Real.exp (-lnG a) / rv K.h t * 2 ^ 86

noncomputable def AC.F (K : AC) (t l : ℝ) : ℝ := ev K.f t (mz K.f1 K.f2 K.fH l) / 2 ^ 86
noncomputable def AC.C (K : AC) (t l : ℝ) : ℝ := ev K.c t (mz K.c1 K.c2 K.cH (1 / l)) / 2 ^ 86
noncomputable def AC.S (K : AC) (t l : ℝ) : ℝ := ev K.s t (wz K.α K.β K.N l) / 2 ^ 86

/-- What `Mathri.Special.GammaInc.root_cell` gives for `s0`. -/
def AC.Root (K : AC) : Prop := ∀ l : ℝ, 0 < l → l ≠ 1 → |wz K.α K.β K.N l| ≤ 2 →
  |(1 - cw l) * gg l - (1 - cw l) + 2 * cw l * (rv K.s0 (wz K.α K.β K.N l) / 2 ^ 86)| ≤ 1 / 2 ^ 70

theorem h_low {K : AC} (H : K.okP = true) {a t : ℝ} (h : K.In a t) :
    0 < rv K.h t ∧ 9 / 10 ≤ rv K.h t / 2 ^ 86 ∧ (rlow (rE K.h) : ℝ) ≤ rv K.h t := by
  obtain ⟨-, -, -, -, -, -, -, -, b, -⟩ := of_decide_eq_true H
  have b' : (9 * 2 ^ 86 : ℝ) ≤ 10 * (rlow (rE K.h) : ℝ) := by exact_mod_cast b
  have k := rlow_le h.2.1 K.h
  generalize h86 : (2 : ℝ) ^ 86 = Y at *
  have Y0 : 0 < Y := by rw [← h86]; positivity
  refine ⟨by linarith only [b', k, Y0], ?_, k⟩
  rw [le_div_iff₀ Y0]; linarith only [b', k]

private theorem eps_of {M : ℕ} {R c b : ℝ} {r : Int} (H : (M : ℝ) * 2 ^ 64 ≤ b * r) (hr : (r : ℝ) ≤ c) (b0 : 0 ≤ b) (e : R = b * c) :
    (M : ℝ) ≤ 1 / 2 ^ 64 * R := by
  have := mul_le_mul_of_nonneg_left hr b0
  rw [e, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith only [H, this]

/-- The series. -/
theorem AC.ser {K : AC} (HP : K.okP = true) (H : K.okF = true) {a x t : ℝ} (h : K.In a t) (x0 : 0 < x) (hx : K.fH * x ≤ a) :
    |K.k a t * (ee a (x / a) * K.F t (x / a)) - igamma a x| ≤ 1 / 2 ^ 64 * igamma a x := by
  have a0 : 0 < a := by linarith only [h.1]
  obtain ⟨p1, p2, p3, -⟩ := of_decide_eq_true HP
  obtain ⟨c0, -, hl⟩ := h_low HP h
  have H' : ((pmag (pE (fres K.A K.B K.i K.fH K.f1 K.f2 K.h K.f)) : ℕ) : ℝ) * 2 ^ 64 ≤
      (16 * (min K.f1 K.f2 : ℕ) * K.f1 * K.fH * 2 ^ K.i) * (rlow (rE K.h) : ℝ) := by
    exact_mod_cast of_decide_eq_true H
  have := fcell (m := min K.f1 K.f2) a0 x0 hx h.2.1 h.2.2 p1 p2 p3 (min_le_left _ _) (min_le_right _ _) c0 (by positivity) le_rfl
    (eps_of H' hl (by positivity) rfl)
  have d := dens_eq (l := x / a) a0 (div_pos x0 a0)
  rw [show a * (x / a) = x by field_simp] at d
  rw [d] at this
  refine le_trans (le_of_eq ?_) this
  unfold AC.k AC.F
  congr 2
  field_simp

/-- The fraction. -/
theorem AC.frac {K : AC} (HP : K.okP = true) (H : K.okC = true) {a x t : ℝ} (h : K.In a t) (hx : K.cH * a ≤ x) :
    |K.k a t * (ee a (x / a) / (x / a) * K.C t (x / a)) - igammac a x| ≤ 1 / 2 ^ 64 * igammac a x := by
  have a0 : 0 < a := by linarith only [h.1]
  obtain ⟨-, -, -, p1, p2, p3, -⟩ := of_decide_eq_true HP
  have x0 : 0 < x := lt_of_lt_of_le (mul_pos (by exact_mod_cast p1) a0) hx
  obtain ⟨c0, -, hl⟩ := h_low HP h
  have H' : ((pmag (pE (cres K.A K.B K.i K.cH K.c1 K.c2 K.h K.c)) : ℕ) : ℝ) * 2 ^ 64 ≤
      (16 * (min K.c1 K.c2 : ℕ) * K.c1 * K.cH * 2 ^ K.i) * (rlow (rE K.h) : ℝ) := by
    exact_mod_cast of_decide_eq_true H
  have := cell (m := min K.c1 K.c2) a0 hx h.2.1 h.2.2 p1 p2 p3 (min_le_left _ _) (min_le_right _ _) c0 (by positivity) le_rfl
    (eps_of H' hl (by positivity) rfl)
  have d := dens_eq (l := x / a) a0 (div_pos x0 a0)
  rw [show a * (x / a) = x by field_simp] at d
  rw [d] at this
  refine le_trans (le_of_eq ?_) this
  unfold AC.k AC.C
  rw [one_div_div]
  congr 2
  field_simp

/-- `w` stays in the interval between the ends. -/
private theorem wz_in {K : AC} (H : K.okP = true) {l : ℝ} (l0 : 0 < l) (h1 : 1 ≤ K.fH * l) (h2 : l ≤ K.cH) :
    |wz K.α K.β K.N l| ≤ 2 ∧ 2 / 5 ≤ 1 - cw l := by
  obtain ⟨f0, -, -, c0, -, -, b0, n0, -, e1, e2, c4⟩ := of_decide_eq_true H
  have f0' : (0 : ℝ) < K.fH := by exact_mod_cast f0
  have c0' : (0 : ℝ) < K.cH := by exact_mod_cast c0
  have b0' : (0 : ℝ) < K.β := by exact_mod_cast b0
  have n0' : (0 : ℝ) < K.N := by exact_mod_cast n0
  have e1' : ((K.α : ℝ) + 2 * K.β) * (K.cH + 1) = K.N * (K.cH - 1) := by exact_mod_cast e1
  have e2' : ((K.α : ℝ) - 2 * K.β) * (K.fH + 1) = K.N * (1 - K.fH) := by exact_mod_cast e2
  have c4' : (K.cH : ℝ) ≤ 4 := by exact_mod_cast c4
  have l1 : 0 < l + 1 := by linarith only [l0]
  have u : K.N * cw l ≤ K.α + 2 * K.β := by
    rw [show (K.α : ℝ) + 2 * K.β = K.N * ((K.cH - 1) / (K.cH + 1)) by rw [← mul_div_assoc, ← e1']; field_simp]
    refine mul_le_mul_of_nonneg_left ?_ n0'.le
    unfold cw
    rw [div_le_div_iff₀ l1 (by positivity)]
    linarith only [h2]
  have d : K.α - 2 * K.β ≤ K.N * cw l := by
    rw [show (K.α : ℝ) - 2 * K.β = K.N * ((1 - K.fH) / (K.fH + 1)) by rw [← mul_div_assoc, ← e2']; field_simp]
    refine mul_le_mul_of_nonneg_left ?_ n0'.le
    unfold cw
    rw [div_le_div_iff₀ (by positivity) l1]
    linarith only [h1]
  constructor
  · unfold wz
    rw [abs_le, le_div_iff₀ b0', div_le_iff₀ b0']
    constructor <;> linarith only [u, d]
  · have : cw l ≤ 3 / 5 := by unfold cw; rw [div_le_iff₀ l1]; linarith only [h2, c4']
    linarith only [this]

private theorem pc {K : AC} (H : K.okP = true) (HS : K.okS = true) (HR : K.Root) {a t τ lo hi : ℝ} (h : K.In a t) (l0 : 0 < lo)
    (h1 : 1 ≤ K.fH * lo) (hl : lo ≤ hi) (h2 : hi ≤ K.cH) (hτ : ∀ l ∈ Ioo lo hi, l ≠ 1 ∧ τ * (l - 1) = |l - 1|) :
    |(igamma a (a * hi) - Real.exp (-lnG a) / (rv K.h t / 2 ^ 86) * app τ a (K.S t) (a * hi)) -
        (igamma a (a * lo) - Real.exp (-lnG a) / (rv K.h t / 2 ^ 86) * app τ a (K.S t) (a * lo))| ≤
      1 / 2 ^ 62 * (igamma a (a * hi) - igamma a (a * lo)) := by
  have a0 : 0 < a := by linarith only [h.1]
  obtain ⟨f0, -, -, -, -, -, b0, n0, -⟩ := of_decide_eq_true H
  obtain ⟨c0, c9, -⟩ := h_low H h
  have f0' : (0 : ℝ) < K.fH := by exact_mod_cast f0
  have b0' : (0 : ℝ) < K.β := by exact_mod_cast b0
  have n0' : (0 : ℝ) < K.N := by exact_mod_cast n0
  have rng : ∀ l ∈ Icc lo hi, |wz K.α K.β K.N l| ≤ 2 ∧ 2 / 5 ≤ 1 - cw l := fun l hl =>
    wz_in H (l0.trans_le hl.1) (h1.trans (mul_le_mul_of_nonneg_left hl.1 f0'.le)) (hl.2.trans h2)
  have H' : ((pmag (pE (sres K.A K.B K.α K.β K.N K.i 86 K.s K.s0 K.h)) : ℕ) : ℝ) * 2 ^ 64 ≤ 2 * K.N ^ 3 * K.β * 2 ^ (86 + K.i) := by
    exact_mod_cast of_decide_eq_true HS
  refine tcell a0 l0 hl b0 n0 h.2.1 h.2.2 (fun l hl => (rng l hl).1) (fun l hl => (rng l hl).2) (by norm_num) hτ
    (fun l hl => HR l (l0.trans hl.1) (hτ l hl).1 (rng l ⟨hl.1.le, hl.2.le⟩).1) c0 le_rfl ?_
  have M : ((pmag (pE (sres K.A K.B K.α K.β K.N K.i 86 K.s K.s0 K.h)) : ℕ) : ℝ) / (2 * K.N ^ 3 * K.β * 2 ^ (86 + K.i)) ≤ 1 / 2 ^ 64 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [H']
  refine (add_le_add le_rfl M).trans ?_
  have := mul_le_mul_of_nonneg_left c9 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62 * (2 / 5))
  refine le_trans (by norm_num) (this.trans (le_of_eq (by ring)))

/-- `J` at the two ends is what `r` and `l` say. -/
def AC.JNear (K : AC) (a t : ℝ) : Prop :=
  |jj (phi K.cH) a - rv K.r t / 2 ^ 86| ≤ 1 / 2 ^ 66 ∧ |jj (phi (1 / K.fH)) a - rv K.l t / 2 ^ 86| ≤ 1 / 2 ^ 64

private theorem wz_end {K : AC} (H : K.okP = true) : wz K.α K.β K.N K.cH = (2 : Int) ∧ wz K.α K.β K.N (1 / K.fH) = (-2 : Int) := by
  obtain ⟨f0, -, -, c0, -, -, b0, n0, -, e1, e2, -⟩ := of_decide_eq_true H
  have f0' : (0 : ℝ) < K.fH := by exact_mod_cast f0
  have c0' : (0 : ℝ) < K.cH := by exact_mod_cast c0
  have b0' : (0 : ℝ) < K.β := by exact_mod_cast b0
  have e1' : ((K.α : ℝ) + 2 * K.β) * (K.cH + 1) = K.N * (K.cH - 1) := by exact_mod_cast e1
  have e2' : ((K.α : ℝ) - 2 * K.β) * (K.fH + 1) = K.N * (1 - K.fH) := by exact_mod_cast e2
  constructor
  · unfold wz cw
    rw [div_eq_iff b0'.ne', ← mul_div_assoc, ← e1']; push_cast; field_simp; ring
  · unfold wz cw
    rw [div_eq_iff b0'.ne', show ((1 : ℝ) / K.fH - 1) / (1 / K.fH + 1) = (1 - K.fH) / (K.fH + 1) by field_simp; ring,
      ← mul_div_assoc, ← e2']; push_cast; field_simp; ring

private theorem mz_end {r1 r2 H : ℕ} (h1 : 0 < r1) (hH : 0 < H) : mz r1 r2 H (1 / H) = (2 : Int) := by
  have p1 : (0 : ℝ) < r1 := by exact_mod_cast h1
  have pH : (0 : ℝ) < H := by exact_mod_cast hH
  unfold mz
  rw [mul_one_div_cancel pH.ne', mul_one, mul_one, div_eq_iff (by ring_nf; exact p1.ne')]
  push_cast; ring

/-- Temme's form for `Q`. -/
theorem AC.right {K : AC} (HP : K.okP = true) (HC : K.okC = true) (HS : K.okS = true) (HE : K.okE = true) (HR : K.Root) {a x t : ℝ}
    (h : K.In a t) (hJ : K.JNear a t) (hx : a ≤ x) (hx2 : x ≤ K.cH * a) :
    |K.k a t * (erfc √(a * phi (x / a)) / 2 + ee a (x / a) * K.S t (x / a)) - igammac a x| ≤ 1 / 2 ^ 62 * igammac a x := by
  have a0 : 0 < a := by linarith only [h.1]
  obtain ⟨f0, -, -, c0, c1, -⟩ := of_decide_eq_true HP
  obtain ⟨h0, h9, -⟩ := h_low HP h
  have f1 : (1 : ℝ) ≤ K.fH := by exact_mod_cast f0
  have L1 : (1 : ℝ) ≤ K.cH := by exact_mod_cast c0
  have c0' : (0 : ℝ) < K.cH := by linarith only [L1]
  have L4 : (K.cH : ℝ) ≤ 4 := by exact_mod_cast (of_decide_eq_true HP).2.2.2.2.2.2.2.2.2.2.2
  have F := AC.frac HP HC h (x := K.cH * a) le_rfl
  have d := dens_eq (l := (K.cH : ℝ)) a0 c0'
  have E := (abs_rv_le h.2.1 (radd (rsc K.cH (radd K.r (pat 2 K.s))) (rsc (-1) (pat 2 K.c)))).trans
    (by exact_mod_cast (of_decide_eq_true HE).1 : _ ≤ ((2 ^ (86 - 67) : ℕ) : ℝ))
  simp only [rv_radd, rv_rsc, rv_pat] at E
  have key := tem_right (L := K.cH) (c := rv K.h t / 2 ^ 86) (C := K.C t K.cH) (J := rv K.r t / 2 ^ 86) (s := K.S t) (ε := 1 / 2 ^ 62)
    (ε' := 1 / 2 ^ 64) (η := 1 / 2 ^ 66) (η' := 1 / 2 ^ 67) h.1 L1 (by positivity) hx hx2
    (fun lo hi l1 l2 l3 => pc HP HS HR h (by linarith only [l1]) (by nlinarith only [l1, f1]) l2 l3 fun l hl => by
      have : 1 < l := l1.trans_lt hl.1
      exact ⟨this.ne', by rw [one_mul, abs_of_pos (by linarith only [this])]⟩)
    (by
      rw [mul_div_assoc, div_self a0.ne', mul_one] at F
      refine le_trans (le_of_eq ?_) F
      rw [mul_comm (K.cH : ℝ) a, d]
      unfold AC.k
      congr 2
      field_simp)
    hJ.1 (by
      unfold AC.S AC.C
      rw [(wz_end HP).1, mz_end c1 c0]
      generalize rv K.r t = R at *
      generalize ev K.s t (2 : Int) = V at *
      generalize ev K.c t (2 : Int) = W at *
      have e : R / 2 ^ 86 + V / 2 ^ 86 - W / 2 ^ 86 / K.cH = (((K.cH : Int) : ℝ) * (R + V) + ((-1 : Int) : ℝ) * W) / (2 ^ 86 * K.cH) := by
        push_cast; field_simp; ring
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86 * K.cH), div_le_iff₀ (by positivity)]
      refine E.trans ?_
      push_cast
      have := mul_le_mul_of_nonneg_left L1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 67 * 2 ^ 86)
      refine le_trans (by norm_num) (this.trans (le_of_eq (by ring))))
    (by
      have k1 := mul_le_mul_of_nonneg_right L4 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 66 + 1 / 2 ^ 67)
      have k2 := mul_le_mul_of_nonneg_left h9 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62 - 1 / 2 ^ 64)
      refine k1.trans (le_trans (by norm_num) k2))
  refine le_trans (le_of_eq ?_) key
  unfold AC.k
  congr 3
  field_simp

/-- Temme's form for `P`. -/
theorem AC.left {K : AC} (HP : K.okP = true) (HF : K.okF = true) (HS : K.okS = true) (HE : K.okE = true) (HR : K.Root) {a x t : ℝ}
    (h : K.In a t) (hJ : K.JNear a t) (hx : a ≤ K.fH * x) (hx2 : x ≤ a) :
    |K.k a t * (erfc √(a * phi (x / a)) / 2 - ee a (x / a) * K.S t (x / a)) - igamma a x| ≤ 1 / 2 ^ 62 * igamma a x := by
  have a0 : 0 < a := by linarith only [h.1]
  obtain ⟨f0, f1, -, c0, -⟩ := of_decide_eq_true HP
  obtain ⟨h0, h9, -⟩ := h_low HP h
  have f0' : (0 : ℝ) < K.fH := by exact_mod_cast f0
  have L1 : (1 : ℝ) ≤ K.cH := by exact_mod_cast c0
  have F := AC.ser HP HF h (x := 1 / K.fH * a) (by positivity) (le_of_eq (by field_simp))
  have d := dens_eq (l := (1 / K.fH : ℝ)) a0 (by positivity)
  have E := (abs_rv_le h.2.1 (radd (radd K.l (rsc (-1) (pat (-2) K.s))) (rsc (-1) (pat 2 K.f)))).trans
    (by exact_mod_cast (of_decide_eq_true HE).2 : _ ≤ ((2 ^ (86 - 67) : ℕ) : ℝ))
  simp only [rv_radd, rv_rsc, rv_pat] at E
  have key := tem_left (l := 1 / K.fH) (c := rv K.h t / 2 ^ 86) (C := K.F t (1 / K.fH)) (J := rv K.l t / 2 ^ 86) (s := K.S t)
    (ε := 1 / 2 ^ 62) (ε' := 1 / 2 ^ 64) (η := 1 / 2 ^ 64) (η' := 1 / 2 ^ 67) a0 (by positivity) (by positivity)
    (by rw [one_div, ← div_eq_inv_mul, div_le_iff₀ f0', mul_comm]; exact hx) hx2
    (fun lo hi l1 l2 l3 => pc HP HS HR h (lt_of_lt_of_le (by positivity) l1)
      (by have := mul_le_mul_of_nonneg_left l1 f0'.le; rwa [mul_one_div_cancel f0'.ne'] at this) l2 (l3.trans L1) fun l hl => by
        have : l < 1 := hl.2.trans_le l3
        exact ⟨this.ne, by rw [abs_of_neg (by linarith only [this])]; ring⟩)
    (by
      rw [mul_div_assoc, div_self a0.ne', mul_one] at F
      refine le_trans (le_of_eq ?_) F
      rw [mul_comm (1 / K.fH : ℝ) a, d]
      unfold AC.k
      congr 2
      field_simp)
    hJ.2 (by
      unfold AC.S AC.F
      rw [(wz_end HP).2, mz_end f1 f0]
      generalize rv K.l t = R at *
      generalize ev K.s t (-2 : Int) = V at *
      generalize ev K.f t (2 : Int) = W at *
      have e : R / 2 ^ 86 - V / 2 ^ 86 - W / 2 ^ 86 = (R + ((-1 : Int) : ℝ) * V + ((-1 : Int) : ℝ) * W) / 2 ^ 86 := by push_cast; ring
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 86), div_le_iff₀ (by positivity)]
      exact E.trans (by norm_num))
    (by
      have k2 := mul_le_mul_of_nonneg_left h9 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62 - 1 / 2 ^ 64)
      exact le_trans (by norm_num) k2)
  refine le_trans (le_of_eq ?_) key
  unfold AC.k
  congr 3
  field_simp

theorem AC.norm {K : AC} (HP : K.okP = true) (HF : K.okF = true) (HC : K.okC = true) (HS : K.okS = true) (HE : K.okE = true)
    (HR : K.Root) {a t : ℝ} (h : K.In a t) (hJ : K.JNear a t) : |K.k a t - 1| ≤ 1 / 2 ^ 62 := by
  have a0 : 0 < a := by linarith only [h.1]
  obtain ⟨f0, -, -, c0, -⟩ := of_decide_eq_true HP
  have f1 : (1 : ℝ) ≤ K.fH := by exact_mod_cast f0
  have L1 : (1 : ℝ) ≤ K.cH := by exact_mod_cast c0
  exact tem_norm (AC.right HP HC HS HE HR h hJ le_rfl (le_mul_of_one_le_left a0.le L1))
    (AC.left HP HF HS HE HR h hJ (le_mul_of_one_le_left a0.le f1) le_rfl) a0

/-! ## Without the factor -/

structure AC.Ok (K : AC) : Prop where
  P : K.okP = true
  F : K.okF = true
  C : K.okC = true
  S : K.okS = true
  E : K.okE = true
  R : K.Root

private theorem no_k {k A V : ℝ} (V0 : 0 ≤ V) (h : |k * A - V| ≤ 1 / 2 ^ 62 * V) (hk : |k - 1| ≤ 1 / 2 ^ 62) : |A - V| ≤ 1 / 2 ^ 60 * V := by
  have k1 : 1 / 2 ≤ k := by
    have := (abs_le.1 hk).1
    have e : (1 / 2 ^ 62 : ℝ) ≤ 1 / 2 := by norm_num
    linarith only [this, e]
  have e : k * (A - V) = (k * A - V) - (k - 1) * V := by ring
  have b : |k * (A - V)| ≤ 2 / 2 ^ 62 * V := by
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg V0]
    have := mul_le_mul_of_nonneg_right hk V0
    linarith only [h, this]
  rw [abs_mul, abs_of_pos (by linarith only [k1])] at b
  have := mul_le_mul_of_nonneg_right k1 (abs_nonneg (A - V))
  have e2 : (1 / 2 ^ 60 : ℝ) * V = 2 * (2 / 2 ^ 62 * V) := by ring
  rw [e2]; linarith only [b, this]

theorem AC.Ok.ser {K : AC} (H : K.Ok) {a x t : ℝ} (h : K.In a t) (hJ : K.JNear a t) (x0 : 0 < x) (hx : K.fH * x ≤ a) :
    |ee a (x / a) * K.F t (x / a) - igamma a x| ≤ 1 / 2 ^ 60 * igamma a x := by
  have i0 := igamma_nonneg (by linarith only [h.1] : 0 < a) x0.le
  exact no_k i0 ((AC.ser H.P H.F h x0 hx).trans (mul_le_mul_of_nonneg_right (by norm_num) i0)) (AC.norm H.P H.F H.C H.S H.E H.R h hJ)

theorem AC.Ok.frac {K : AC} (H : K.Ok) {a x t : ℝ} (h : K.In a t) (hJ : K.JNear a t) (hx : K.cH * a ≤ x) :
    |ee a (x / a) / (x / a) * K.C t (x / a) - igammac a x| ≤ 1 / 2 ^ 60 * igammac a x := by
  have a0 : 0 < a := by linarith only [h.1]
  have x0 : 0 < x := lt_of_lt_of_le (mul_pos (by exact_mod_cast (of_decide_eq_true H.P).2.2.2.1) a0) hx
  have i0 : 0 ≤ igammac a x := (dens_pos a0 x0).le.trans (dens_le_Q h.1 x0)
  exact no_k i0 ((AC.frac H.P H.C h hx).trans (mul_le_mul_of_nonneg_right (by norm_num) i0)) (AC.norm H.P H.F H.C H.S H.E H.R h hJ)

theorem AC.Ok.right {K : AC} (H : K.Ok) {a x t : ℝ} (h : K.In a t) (hJ : K.JNear a t) (hx : a ≤ x) (hx2 : x ≤ K.cH * a) :
    |erfc √(a * phi (x / a)) / 2 + ee a (x / a) * K.S t (x / a) - igammac a x| ≤ 1 / 2 ^ 60 * igammac a x := by
  have a0 : 0 < a := by linarith only [h.1]
  have x0 := a0.trans_le hx
  exact no_k ((dens_pos a0 x0).le.trans (dens_le_Q h.1 x0)) (AC.right H.P H.C H.S H.E H.R h hJ hx hx2)
    (AC.norm H.P H.F H.C H.S H.E H.R h hJ)

theorem AC.Ok.left {K : AC} (H : K.Ok) {a x t : ℝ} (h : K.In a t) (hJ : K.JNear a t) (hx : a ≤ K.fH * x) (hx2 : x ≤ a) :
    |erfc √(a * phi (x / a)) / 2 - ee a (x / a) * K.S t (x / a) - igamma a x| ≤ 1 / 2 ^ 60 * igamma a x := by
  have a0 : 0 < a := by linarith only [h.1]
  have x0 : 0 < x := by
    by_contra hc
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ K.fH) (neg_nonneg.2 (not_lt.1 hc))
    linarith only [this, hx, a0]
  exact no_k (igamma_nonneg a0 x0.le) (AC.left H.P H.F H.S H.E H.R h hJ hx hx2) (AC.norm H.P H.F H.C H.S H.E H.R h hJ)

end Mathri.Special.GammaInc
