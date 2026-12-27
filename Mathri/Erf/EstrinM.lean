/-
The schemes of `Mathri.Erf.Estrin` in any rounding mode, each `x·y + z` a product and a sum (`Tr.fltM`):
`Tr.bndM` bounds them as `Tr.bnd` does, every operation rounding within `2u·|z| + 2η`; `Tr.specM`: it
is right.
-/
module

public import Mathri.Erf.EstrinF
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- Its value on binary64 in the mode `m`, without FMA. -/
def Tr.fltM (m : Mode) (h : Binary64) (ws : List ℕ) : Tr → Binary64
  | .h => h
  | .c i => f64w (ws.getD i 0)
  | .mul a b => ExecFloat.Binary.mul (a.fltM m h ws) (b.fltM m h ws) m
  | .fma a b d => ExecFloat.Binary.add (ExecFloat.Binary.mul (a.fltM m h ws) (b.fltM m h ws) m)
      (d.fltM m h ws) m

/-- One rounding in any mode on top of the error `e0`. -/
def erndM (lo hi e0 : ℚ) : Bnd :=
  ⟨lo, hi, e0 + (max |lo| |hi| + e0) / 2 ^ 52 + 1 / 2 ^ 200⟩

/-- The bounds of `x·y`. -/
def bmulM (x y : Bnd) : Bnd := erndM (imul x y).1 (imul x y).2 (emul x y)

/-- The bounds of `x + y`. -/
def baddM (x y : Bnd) : Bnd := erndM (x.lo + y.lo) (x.hi + y.hi) (x.e + y.e)

/-- The bounds of a scheme for `a ≤ h ≤ b`, in any mode. -/
def Tr.bndM (a b : ℚ) (cs : List ℚ) : Tr → Bnd
  | .h => ⟨a, b, 0⟩
  | .c i => ⟨cs.getD i 0, cs.getD i 0, 0⟩
  | .mul x y => bmulM (x.bndM a b cs) (y.bndM a b cs)
  | .fma x y z => baddM (bmulM (x.bndM a b cs) (y.bndM a b cs)) (z.bndM a b cs)

/-- No operation overflows. -/
def Tr.okM (a b : ℚ) (cs : List ℚ) : Tr → Bool
  | .h => true
  | .c _ => true
  | .mul x y => x.okM a b cs && y.okM a b cs && (x.bndM a b cs).small && (y.bndM a b cs).small
  | .fma x y z => x.okM a b cs && y.okM a b cs && z.okM a b cs && (x.bndM a b cs).small &&
      (y.bndM a b cs).small && (z.bndM a b cs).small

private theorem glueM {v z r w M E n H : ℝ} (ht : |v - r| ≤ |v - z| + |z - r|)
    (he : |v - z| ≤ w * |z| + n) (hu : w * |z| ≤ w * (M + E)) (h0 : |z - r| ≤ E) (hn : n ≤ H) :
    |v - r| ≤ E + w * (M + E) + H := by linarith only [ht, he, hu, h0, hn]

/-- The value of `erndM`'s bound. -/
private theorem erndM_holds {lo hi e : ℚ} {v : Binary64} {z r : ℝ} (hf : Fin64 v) (h1 : lo ≤ r)
    (h2 : r ≤ hi) (h0 : |z - r| ≤ e) (hv : |val v - z| ≤ 2 * u * |z| + 2 * η) :
    (erndM lo hi e).Holds v r := by
  refine ⟨hf, h1, h2, ?_⟩
  have hr : |r| ≤ ((max |lo| |hi| : ℚ) : ℝ) := by push_cast; exact abs_le_max_abs_abs h1 h2
  have hz : |z| ≤ ((max |lo| |hi| : ℚ) : ℝ) + e := by
    have := abs_sub_abs_le_abs_sub z r
    linarith only [this, h0, hr]
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by
    have h1 : (2 : ℝ) ^ 201 ≤ 2 ^ 1075 := pow_le_pow_right₀ one_le_two (by omega)
    have h2 : η ≤ 1 / 2 ^ 201 := by
      rw [show η = 1 / 2 ^ 1075 by unfold η; rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
      exact one_div_le_one_div_of_le (by positivity) h1
    have h3 : (2 : ℝ) * (1 / 2 ^ 201) = 1 / 2 ^ 200 := by rw [pow_succ _ 200]; field_simp
    linarith only [h2, h3]
  have hu53 : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have ht := abs_sub_le (val v) z r
  have hu : 2 * u * |z| ≤ 2 * u * (((max |lo| |hi| : ℚ) : ℝ) + e) :=
    mul_le_mul_of_nonneg_left hz (by norm_num)
  have hB : (((erndM lo hi e).e : ℚ) : ℝ) = (e : ℝ) +
      2 * u * (((max |lo| |hi| : ℚ) : ℝ) + e) + 1 / 2 ^ 200 := by
    unfold erndM; rw [hu53]; push_cast; ring
  rw [hB]; exact glueM ht hv hu h0 hη

private theorem small_le {q : Bnd} (h : q.small = true) : ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := by
  have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this

/-- One product. -/
theorem bmulM_spec (m : Mode) {x y : Bnd} {a b : Binary64} {r s : ℝ} (hx : x.Holds a r)
    (hy : y.Holds b s) (sx : x.small = true) (sy : y.small = true) :
    (bmulM x y).Holds (ExecFloat.Binary.mul a b m) (r * s) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨-, i1, i2, -⟩ := bmul_spec hx hy sx sy
  replace i1 : (((imul x y).1 : ℚ) : ℝ) ≤ r * s := by simpa only [bfma, ernd, add_zero] using i1
  replace i2 : r * s ≤ (((imul x y).2 : ℚ) : ℝ) := by simpa only [bfma, ernd, add_zero] using i2
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  obtain ⟨hf, he, -⟩ := rm_mul m fa fb (vx.trans (small_le sx)) (vy.trans (small_le sy)) (by norm_num)
  have h0 : |val a * val b - r * s| ≤ ((emul x y : ℚ) : ℝ) := by
    have e : val a * val b - r * s =
        (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) := by ring
    rw [e]; unfold emul; push_cast
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      rw [abs_mul]
    · exact mul_le_mul x3 ry (abs_nonneg _) ex
    · exact mul_le_mul y3 rx (abs_nonneg _) ey
    · exact mul_le_mul x3 y3 (abs_nonneg _) ex
  exact erndM_holds hf i1 i2 h0 he

/-- One sum. -/
theorem baddM_spec (m : Mode) {x y : Bnd} {a b : Binary64} {r s : ℝ} (hx : x.Holds a r)
    (hy : y.Holds b s) (sx : x.mag + x.e ≤ 2 ^ 41) (sy : y.small = true) :
    (baddM x y).Holds (ExecFloat.Binary.add a b m) (r + s) := by
  obtain ⟨-, vx, ex⟩ := hx.abs_le
  obtain ⟨-, vy, ey⟩ := hy.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  have sx' : ((x.mag : ℚ) : ℝ) + x.e ≤ 2 ^ 41 := by
    have := (Rat.cast_le (K := ℝ)).2 sx; push_cast at this; exact this
  obtain ⟨hf, he, -⟩ := rm_add m fa fb (vx.trans sx') (vy.trans (small_le sy)) (by norm_num)
  have h0 : |val a + val b - (r + s)| ≤ ((x.e + y.e : ℚ) : ℝ) := by
    have e : val a + val b - (r + s) = (val a - r) + (val b - s) := by ring
    rw [e]; push_cast; exact (abs_add_le _ _).trans (add_le_add x3 y3)
  exact erndM_holds hf (by push_cast; linarith only [x1, y1]) (by push_cast; linarith only [x2, y2])
    h0 he

/-- The bound of a product of small factors. -/
private theorem bmulM_le {x y : Bnd} {a b : Binary64} {r s : ℝ} (hx : x.Holds a r)
    (hy : y.Holds b s) (sx : x.small = true) (sy : y.small = true) :
    (bmulM x y).mag + (bmulM x y).e ≤ 2 ^ 41 := by
  obtain ⟨-, -, ex⟩ := hx.abs_le
  obtain ⟨-, -, ey⟩ := hy.abs_le
  have ex' : 0 ≤ x.e := by exact_mod_cast ex
  have ey' : 0 ≤ y.e := by exact_mod_cast ey
  have hx' := of_decide_eq_true sx
  have hy' := of_decide_eq_true sy
  have mx : (0 : ℚ) ≤ x.mag := (abs_nonneg x.lo).trans (le_max_left _ _)
  have my : (0 : ℚ) ≤ y.mag := (abs_nonneg y.lo).trans (le_max_left _ _)
  have hp : ∀ c d : ℚ, |c| ≤ x.mag → |d| ≤ y.mag → |c * d| ≤ x.mag * y.mag := fun c d hc hd => by
    rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) mx
  have l1 : |x.lo| ≤ x.mag := le_max_left _ _
  have l2 : |x.hi| ≤ x.mag := le_max_right _ _
  have l3 : |y.lo| ≤ y.mag := le_max_left _ _
  have l4 : |y.hi| ≤ y.mag := le_max_right _ _
  have himul : |(imul x y).1| ≤ x.mag * y.mag ∧ |(imul x y).2| ≤ x.mag * y.mag := by
    have mn : ∀ c d M : ℚ, |c| ≤ M → |d| ≤ M → |min c d| ≤ M ∧ |max c d| ≤ M := fun c d M hc hd =>
      ⟨by rcases min_choice c d with h | h <;> rw [h] <;> with_reducible assumption,
        by rcases max_choice c d with h | h <;> rw [h] <;> with_reducible assumption⟩
    have h13 := hp _ _ l1 l3
    have h14 := hp _ _ l1 l4
    have h23 := hp _ _ l2 l3
    have h24 := hp _ _ l2 l4
    exact ⟨(mn _ _ _ (mn _ _ _ h13 h14).1 (mn _ _ _ h23 h24).1).1,
      (mn _ _ _ (mn _ _ _ h13 h14).2 (mn _ _ _ h23 h24).2).2⟩
  have hm : (bmulM x y).mag ≤ x.mag * y.mag := by
    unfold bmulM erndM Bnd.mag; exact max_le himul.1 himul.2
  have he : emul x y ≤ x.e * y.mag + y.e * x.mag + x.e * y.e := le_of_eq rfl
  have hee : (bmulM x y).e = emul x y + ((bmulM x y).mag + emul x y) / 2 ^ 52 + 1 / 2 ^ 200 := rfl
  have h1 : x.mag * y.mag + emul x y ≤ (x.mag + x.e) * (y.mag + y.e) := le_of_eq (by unfold emul; ring)
  have h2 : (x.mag + x.e) * (y.mag + y.e) ≤ 2 ^ 20 * 2 ^ 20 :=
    mul_le_mul hx' hy' (by linarith only [my, ey']) (by positivity)
  have h3 : (0 : ℚ) ≤ emul x y := by
    unfold emul; exact add_nonneg (add_nonneg (mul_nonneg ex' my) (mul_nonneg ey' mx)) (mul_nonneg ex' ey')
  have h4 : ((bmulM x y).mag + emul x y) / 2 ^ 52 ≤ (2 ^ 20 * 2 ^ 20) / 2 ^ 52 :=
    div_le_div_of_nonneg_right (by linarith only [hm, h1, h2]) (by positivity)
  have h5 : (2 ^ 20 * 2 ^ 20 : ℚ) / 2 ^ 52 + 1 / 2 ^ 200 + 2 ^ 20 * 2 ^ 20 ≤ 2 ^ 41 := by norm_num
  rw [hee]; linarith only [hm, h1, h2, h4, h5]

/-- **The bounds are right.** -/
theorem Tr.specM (m : Mode) {a b : ℚ} {cs : List ℚ} {ws : List ℕ} {h : Binary64} (hf : Fin64 h)
    (h1 : a ≤ val h) (h2 : val h ≤ b)
    (hc : ∀ i, Fin64 (f64w (ws.getD i 0)) ∧ val (f64w (ws.getD i 0)) = cs.getD i 0) :
    ∀ t : Tr, t.okM a b cs = true → (t.bndM a b cs).Holds (t.fltM m h ws) (t.real (val h) cs)
  | .h, _ => ⟨hf, h1, h2, by simp [Tr.fltM, Tr.real, Tr.bndM]⟩
  | .c i, _ => ⟨(hc i).1, le_of_eq rfl, le_of_eq rfl, by
      simp only [Tr.fltM, Tr.real, Tr.bndM, (hc i).2, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .mul x y, ok => by
    simp only [Tr.okM, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨ox, oy⟩, sx⟩, sy⟩ := ok
    exact bmulM_spec m (Tr.specM m hf h1 h2 hc x ox) (Tr.specM m hf h1 h2 hc y oy) sx sy
  | .fma x y z, ok => by
    simp only [Tr.okM, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨ox, oy⟩, oz⟩, sx⟩, sy⟩, sz⟩ := ok
    have hx := Tr.specM m hf h1 h2 hc x ox
    have hy := Tr.specM m hf h1 h2 hc y oy
    exact baddM_spec m (bmulM_spec m hx hy sx sy) (Tr.specM m hf h1 h2 hc z oz)
      (bmulM_le hx hy sx sy) sz

end Mathri.Erf
