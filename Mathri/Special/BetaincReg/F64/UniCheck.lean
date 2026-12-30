/-
The checks of the uniform form of `I_x(a, b)` (`Mathri.Special.BetaincReg.Unif`) to the accuracy of binary64, for `a, b ≥ 32`: as
`Mathri.Special.BetaincReg.UniCheck`, with the tables as arguments, in units of `2^-100`, and the exponent `e` of the tolerance.
`c = 1/a + 1/b`, `m = (b-a)/(a+b)`, `w ≤ 0`.
-/
module

public import Mathri.Special.BetaincReg.F64.Big
public import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

section
variable {α : Type} (A : Alg α)

/-- `y³ + σ·2^e·((y - w·y')·(1-m·w)·(1-w²) - y³)`. -/
def yE (σ : ℤ) (e : ℕ) (w m y y' : α) : α :=
  A.fo (A.mul y (A.mul y y)) fun y3 =>
    A.add y3 (A.sm (σ * (2 ^ e : ℕ)) (A.sub (A.sm (2 ^ 200 : ℕ) (A.mul (A.sub y (A.mul w y')) (mP A w m))) y3))

/-- `2G(1-mw) + σ·2^e·(2G(1-mw) - 2y - c(1-mw)(1-w²)S' + 4wS)`. -/
def sE' (σ : ℤ) (e : ℕ) (w m c g y s s' : α) : α :=
  A.fo (A.sm 2 (A.mul g (l1P A w m))) fun a =>
    A.add a (A.sm (σ * (2 ^ e : ℕ)) (A.add (A.sub a (A.sm 2 y)) (A.sub (A.sm 4 (A.mul w s)) (A.mul c (A.mul (mP A w m) s')))))
end

/-- `y` solves its equation, `0 < y ≤ 3(1-mw)`. -/
def yBox (Y : List (List ℤ)) (e T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun w => forceD (dy b) fun m => forceD (t2 (Alg.du b) w m Y) fun y =>
    hnS b T (yE (Alg.hp b) 1 e w.v m.v y.v y.d) && hnS b T (yE (Alg.hp b) (-1) e w.v m.v y.v y.d) && hnS b T (hadd b y.v (hc (-1))) &&
      hnS b T ((Alg.hp b).sub ((Alg.hp b).sm (3 * 2 ^ 100 : ℕ) (l1P (Alg.hp b) w.v m.v)) y.v)

/-- `S` solves its equation. -/
def sBox (S : List (List (List ℤ))) (Y G : List (List ℤ)) (e T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun w => forceD (dy b) fun m => forceD (dz b) fun c =>
    forceD (t2 (Alg.du b) w m Y) fun y => forceD (t2 (Alg.du b) c m G) fun g => forceD (t3 (Alg.du b) c w m S) fun s =>
      hnS b T (sE' (Alg.hp b) 1 e w.v m.v c.v g.v y.v s.v s.d) && hnS b T (sE' (Alg.hp b) (-1) e w.v m.v c.v g.v y.v s.v s.d)

/-- `y` and `z` agree within `2^-e·y`. -/
def yJ (Y Z : List (List ℤ)) (e T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun w => forceH (hy b) fun m => forceH (t2 (Alg.hp b) w m Y) fun y =>
    forceH ((Alg.hp b).sm (2 ^ e : ℕ) ((Alg.hp b).sub y (t2 (Alg.hp b) w m Z))) fun d =>
      hnS b T ((Alg.hp b).add y d) && hnS b T ((Alg.hp b).sub y d)

/-- `S` and `R` agree within `2^-e`. -/
def sJ (S R : List (List (List ℤ))) (e T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun w => forceH (hy b) fun m => forceH (hz b) fun c =>
    forceH ((Alg.hp b).sm (2 ^ e : ℕ) ((Alg.hp b).sub (t3 (Alg.hp b) c w m S) (t3 (Alg.hp b) c w m R))) fun d =>
      hnS b T ((Alg.hp b).add ((Alg.hp b).c (2 ^ 100 : ℕ)) d) && hnS b T ((Alg.hp b).sub ((Alg.hp b).c (2 ^ 100 : ℕ)) d)

noncomputable def yT (Y : List (List ℤ)) (w m : ℝ) : ℝ := t2 Alg.re w m Y / 2 ^ 100
noncomputable def sT (S : List (List (List ℤ))) (c w m : ℝ) : ℝ := t3 Alg.re c w m S / 2 ^ 100

private theorem abs_two {R T : ℝ} {k : ℝ} (hk : 0 < k) (h1 : 0 ≤ T + 1 * k * R) (h2 : 0 ≤ T + -1 * k * R) : |R| ≤ T * (1 / k) := by
  have e : |R| * k = |R * k| := by rw [abs_mul, abs_of_pos hk]
  rw [mul_one_div, le_div_iff₀ hk, e, abs_le]; constructor <;> linarith only [h1, h2]

theorem yBox_spec {Y : List (List ℤ)} {e T : ℕ} {b : Bx} (h : yBox Y e T b = true) (hB : 0 < b.B) {w m z : ℝ} (hw : b.X.In w) (hm : b.Y.In m)
    (hz : b.Z.In z) : ∃ y', HasDerivAt (fun w => yT Y w m) y' w ∧
      |(yT Y w m - w * y') * ((1 - w * m) * (1 - w * w)) - yT Y w m ^ 3| ≤ yT Y w m ^ 3 * (1 / 2 ^ e) ∧ 0 < yT Y w m ∧
        yT Y w m ≤ 3 * (1 - w * m) := by
  simp only [yBox, forceD_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
  have w1 := dx_ok (b := b)
  have m1 := dy_ok (b := b)
  obtain ⟨y', y1, y2, y3⟩ := t2_ok w1 m1 Y
  obtain ⟨-, w2, -, -⟩ := w1
  obtain ⟨-, m2, -, -⟩ := m1
  have ok : ∀ σ : ℤ, IsH b (fun u v t => yE Alg.re σ e u v (t2 Alg.re u v Y) (y' u v t))
      (yE (Alg.hp b) σ e (dx b).v (dy b).v (t2 (Alg.du b) (dx b) (dy b) Y).v (t2 (Alg.du b) (dx b) (dy b) Y).d) := by
    intro σ
    simp only [yE, hp_fo, re_fo, Alg.sub, mP, l1P]
    hp_go
  have ok4 : IsH b (fun u v _ => Alg.re.sub (Alg.re.sm (3 * 2 ^ 100 : ℕ) (l1P Alg.re u v)) (t2 Alg.re u v Y))
      ((Alg.hp b).sub ((Alg.hp b).sm (3 * 2 ^ 100 : ℕ) (l1P (Alg.hp b) (dx b).v (dy b).v)) (t2 (Alg.du b) (dx b) (dy b) Y).v) := by
    simp only [Alg.sub, l1P]
    hp_go
  have b1 := hnS_spec (ok 1) a1 hB hw hm hz
  have b2 := hnS_spec (ok (-1)) a2 hB hw hm hz
  have b3 := hnS_spec (hadd_ok y1 (hc_ok (-1))) a3 hB hw hm hz
  have b4 := hnS_spec ok4 a4 hB hw hm hz
  simp only [yE, re_fo, Alg.sub, mP, l1P, re_add, re_mul, re_sm, re_c] at b1 b2 b4
  push_cast at b1 b2 b3 b4
  refine ⟨y' w m z / 2 ^ 100, (y3 w m z).div_const _, abs_two (by positivity) ?_ ?_, div_pos (by linarith only [b3]) (by norm_num), ?_⟩
  · refine nonneg_of_mul_nonneg_right (a := ((2 : ℝ) ^ 100) ^ 3) (le_of_le_of_eq b1 ?_) (by norm_num)
    unfold yT; ring
  · refine nonneg_of_mul_nonneg_right (a := ((2 : ℝ) ^ 100) ^ 3) (le_of_le_of_eq b2 ?_) (by norm_num)
    unfold yT; ring
  · unfold yT; rw [div_le_iff₀ (by norm_num)]; linarith only [b4]

theorem sBox_spec {S : List (List (List ℤ))} {Y G : List (List ℤ)} {e T : ℕ} {b : Bx} (h : sBox S Y G e T b = true) (hB : 0 < b.B)
    {w m c : ℝ} (hw : b.X.In w) (hm : b.Y.In m) (hc : b.Z.In c) :
    ∃ s', HasDerivAt (fun w => sT S c w m) s' w ∧
      |2 * yT G c m * (1 - w * m) - 2 * yT Y w m + (4 * (w * sT S c w m) - c * ((1 - w * m) * (1 - w * w) * s'))| ≤
        2 * yT G c m * (1 - w * m) * (1 / 2 ^ e) := by
  simp only [sBox, forceD_eq, Bool.and_eq_true] at h
  obtain ⟨a1, a2⟩ := h
  have w1 := dx_ok (b := b)
  have m1 := dy_ok (b := b)
  have c1 := dz_ok (b := b)
  obtain ⟨-, y1, -, -⟩ := t2_ok w1 m1 Y
  obtain ⟨-, g1, -, -⟩ := t2_ok c1 m1 G
  obtain ⟨s', s1, s2, s3⟩ := t3_ok c1 w1 m1 S
  obtain ⟨-, w2, -, -⟩ := w1
  obtain ⟨-, m2, -, -⟩ := m1
  obtain ⟨-, c2, -, -⟩ := c1
  have ok : ∀ σ : ℤ, IsH b (fun u v t => sE' Alg.re σ e u v t (t2 Alg.re t v G) (t2 Alg.re u v Y) (t3 Alg.re t u v S) (s' u v t))
      (sE' (Alg.hp b) σ e (dx b).v (dy b).v (dz b).v (t2 (Alg.du b) (dz b) (dy b) G).v (t2 (Alg.du b) (dx b) (dy b) Y).v
        (t3 (Alg.du b) (dz b) (dx b) (dy b) S).v (t3 (Alg.du b) (dz b) (dx b) (dy b) S).d) := by
    intro σ
    simp only [sE', hp_fo, re_fo, Alg.sub, mP, l1P]
    hp_go
  have b1 := hnS_spec (ok 1) a1 hB hw hm hc
  have b2 := hnS_spec (ok (-1)) a2 hB hw hm hc
  simp only [sE', re_fo, Alg.sub, mP, l1P, re_add, re_mul, re_sm, re_c] at b1 b2
  push_cast at b1 b2
  refine ⟨s' w m c / 2 ^ 100, (s3 w m c).div_const _, abs_two (by positivity) ?_ ?_⟩
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 100) (le_of_le_of_eq b1 ?_) (by norm_num)
    unfold yT sT; ring
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 100) (le_of_le_of_eq b2 ?_) (by norm_num)
    unfold yT sT; ring

private theorem tab_hp {b : Bx} {β : Type} {x : ℝ → ℝ → ℝ → ℝ} {X : HP} (hX : IsH b x X) {F : β → HP} {r : β → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a, IsH b (r a) (F a)) :
    ∀ l : List β, IsH b (fun u v s => tab Alg.re (x u v s) (fun a => r a u v s) l) (tab (Alg.hp b) X F l)
  | [] => hp_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tab, hp_fo]
    · exact hp_add (h a) (hp_mul hX (tab_hp hX h (c :: l)))
    · simp

theorem t2_hp {b : Bx} (Y : List (List ℤ)) : IsH b (fun u v _ => t2 Alg.re u v Y) (t2 (Alg.hp b) (hx b) (hy b) Y) :=
  tab_hp hx_ok (r := fun a _ v _ => t1 Alg.re v a) (tab_hp hy_ok (r := fun a _ _ _ => Alg.re.c a) hp_c) Y

theorem t3_hp {b : Bx} (S : List (List (List ℤ))) : IsH b (fun u v s => t3 Alg.re s u v S) (t3 (Alg.hp b) (hz b) (hx b) (hy b) S) :=
  tab_hp hz_ok (r := fun a u v _ => t2 Alg.re u v a) t2_hp S

theorem yJ_spec {Y Z : List (List ℤ)} {e T : ℕ} {b : Bx} (h : yJ Y Z e T b = true) (hB : 0 < b.B) {w m z : ℝ} (hw : b.X.In w)
    (hm : b.Y.In m) (hz : b.Z.In z) : |yT Y w m - yT Z w m| ≤ yT Y w m * (1 / 2 ^ e) := by
  have k1 := t2_hp (b := b) Y
  have k2 := t2_hp (b := b) Z
  simp only [yJ, forceH_eq, Bool.and_eq_true] at h
  have kd := hp_sm (2 ^ e : ℕ) (hp_add k1 (hp_sm (-1) k2))
  have b1 := hnS_spec (hp_add k1 kd) h.1 hB hw hm hz
  have b2 := hnS_spec (hp_add k1 (hp_sm (-1) kd)) h.2 hB hw hm hz
  simp only [re_add, re_sm] at b1 b2
  push_cast at b1 b2
  refine abs_two (by positivity) ?_ ?_
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 100) (le_of_le_of_eq b1 ?_) (by norm_num)
    unfold yT; ring
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 100) (le_of_le_of_eq b2 ?_) (by norm_num)
    unfold yT; ring

theorem sJ_spec {S R : List (List (List ℤ))} {e T : ℕ} {b : Bx} (h : sJ S R e T b = true) (hB : 0 < b.B) {w m c : ℝ} (hw : b.X.In w)
    (hm : b.Y.In m) (hc : b.Z.In c) : |sT S c w m - sT R c w m| ≤ 1 / 2 ^ e := by
  have k1 := t3_hp (b := b) S
  have k2 := t3_hp (b := b) R
  simp only [sJ, forceH_eq, Bool.and_eq_true] at h
  have kd := hp_sm (2 ^ e : ℕ) (hp_add k1 (hp_sm (-1) k2))
  have b1 := hnS_spec (hp_add (hp_c (2 ^ 100 : ℕ)) kd) h.1 hB hw hm hc
  have b2 := hnS_spec (hp_add (hp_c (2 ^ 100 : ℕ)) (hp_sm (-1) kd)) h.2 hB hw hm hc
  simp only [re_add, re_sm, re_c] at b1 b2
  push_cast at b1 b2
  rw [← one_mul (1 / (2 : ℝ) ^ e)]
  refine abs_two (by positivity) ?_ ?_
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 100) (le_of_le_of_eq b1 ?_) (by norm_num)
    unfold sT; ring
  · refine nonneg_of_mul_nonneg_right (a := (2 : ℝ) ^ 100) (le_of_le_of_eq b2 ?_) (by norm_num)
    unfold sT; ring

end Mathri.Special.BetaincReg.F64
