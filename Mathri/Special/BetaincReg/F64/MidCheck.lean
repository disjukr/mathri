/-
The polynomials of the binary64 `betainc_reg` for one parameter `A ≥ 8` and the other `B ≤ 1`: with `λ = A + (B-1)/2`, `n = 1/λ²` and
`t = (1+x)/(1+x+2λ(1-x))`, so that `1/t - 1 = R = 2λ(1-x)/(1+x)`,

    I_x(A, B) = x^A·(1-x)^B/B(A, B) · F(n, B, t)/(λ(1-x)),
    (1-t)·(4t² - n(1-t)²)·F_t + 4F·(1 - Bt) = 4(1-t).

`mBox` checks a table `T`, `2^130` times its coefficients of `n^i·B^j·t^k`, in this equation on a box, within `2^-e` of its right side;
`jBox` checks that two tables agree within `2^-e` of the first one's value.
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

/-- `4(1-t) + σ·2^e·(the left side - the right side)`, times `2^130`. -/
def mChk (σ : ℤ) (e : ℕ) (t B n f f' : α) : α :=
  A.fo (A.sub (A.c 1) t) fun u =>
    A.fo (A.add (A.mul (A.mul u (A.sub (A.sm 4 (A.mul t t)) (A.mul n (A.mul u u)))) f') (A.sm 4 (A.mul f (l1P A B t)))) fun l =>
      A.fo (A.sm (4 * 2 ^ 130 : ℕ) u) fun r => A.add r (A.sm (σ * (2 ^ e : ℕ)) (A.sub l r))
end

def mBox (P : List (List (List ℤ))) (e T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun t => forceD (dy b) fun B => forceD (dz b) fun n => forceD (t3 (Alg.du b) n B t P) fun f =>
    hnS b T (mChk (Alg.hp b) 1 e t.v B.v n.v f.v f.d) && hnS b T (mChk (Alg.hp b) (-1) e t.v B.v n.v f.v f.d)

/-- The function of a table. -/
noncomputable def mR (P : List (List (List ℤ))) (n B t : ℝ) : ℝ := t3 Alg.re n B t P / 2 ^ 130

theorem mBox_spec {P : List (List (List ℤ))} {e T : ℕ} {b : Bx} (h : mBox P e T b = true) (hB : 0 < b.B) {t B n : ℝ} (ht : b.X.In t) (hy : b.Y.In B) (hn : b.Z.In n) :
    ∃ f', HasDerivAt (fun t => mR P n B t) f' t ∧
      |(1 - t) * (4 * t ^ 2 - n * (1 - t) ^ 2) * f' + 4 * mR P n B t * (1 - B * t) - 4 * (1 - t)| ≤ 4 * (1 - t) * (1 / 2 ^ e) := by
  have t1 := dx_ok (b := b)
  have B1 := dy_ok (b := b)
  have n1 := dz_ok (b := b)
  obtain ⟨f', k1, k2, k3⟩ := t3_ok n1 B1 t1 P
  obtain ⟨-, t2, -, -⟩ := t1
  obtain ⟨-, B2, -, -⟩ := B1
  obtain ⟨-, n2, -, -⟩ := n1
  have ok : ∀ σ : ℤ, IsH b (fun u v s => mChk Alg.re σ e u v s (t3 Alg.re s v u P) (f' u v s))
      (mChk (Alg.hp b) σ e (dx b).v (dy b).v (dz b).v (t3 (Alg.du b) (dz b) (dy b) (dx b) P).v (t3 (Alg.du b) (dz b) (dy b) (dx b) P).d) := by
    intro σ
    simp only [mChk, hp_fo, re_fo, Alg.sub, l1P]
    hp_go
  simp only [mBox, forceD_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have b1 := hnS_spec (ok 1) h1 hB ht hy hn
  have b2 := hnS_spec (ok (-1)) h2 hB ht hy hn
  simp only [mChk, re_fo, Alg.sub, l1P, re_add, re_mul, re_sm, re_c] at b1 b2
  push_cast at b1 b2
  refine ⟨f' t B n / 2 ^ 130, (k3 t B n).div_const _, ?_⟩
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  unfold mR
  generalize t3 Alg.re n B t P = f at *
  generalize f' t B n = d at *
  generalize (2 : ℝ) ^ e = E at *
  have ha : ∀ z : ℝ, |z| * E = |z * E| := fun z => by rw [abs_mul, abs_of_pos E0]
  rw [mul_one_div, le_div_iff₀ E0, ha, abs_le]
  constructor
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130) ?_ (by norm_num); linarith only [b1]
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130) ?_ (by norm_num); linarith only [b2]

def jBox (P Q : List (List (List ℤ))) (e T : ℕ) (b : Bx) : Bool :=
  forceH (hx b) fun t => forceH (hy b) fun B => forceH (hz b) fun n => forceH (t3 (Alg.hp b) n B t P) fun f =>
    forceH (t3 (Alg.hp b) n B t Q) fun g => forceH ((Alg.hp b).sub f g) fun d =>
      hnS b T ((Alg.hp b).add f ((Alg.hp b).sm (2 ^ e : ℕ) d)) && hnS b T ((Alg.hp b).add f ((Alg.hp b).sm (-(2 ^ e : ℕ)) d))

private theorem tab_hp {b : Bx} {β : Type} {x : ℝ → ℝ → ℝ → ℝ} {X : HP} (hX : IsH b x X) {F : β → HP} {r : β → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a, IsH b (r a) (F a)) :
    ∀ l : List β, IsH b (fun u v s => tab Alg.re (x u v s) (fun a => r a u v s) l) (tab (Alg.hp b) X F l)
  | [] => hp_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tab, hp_fo]
    · exact hp_add (h a) (hp_mul hX (tab_hp hX h (c :: l)))
    · simp

private theorem t3_hp {b : Bx} (P : List (List (List ℤ))) :
    IsH b (fun u v s => t3 Alg.re s v u P) (t3 (Alg.hp b) (hz b) (hy b) (hx b) P) :=
  tab_hp hz_ok (r := fun a u v _ => t2 Alg.re v u a)
    (tab_hp hy_ok (r := fun a u _ _ => t1 Alg.re u a) (tab_hp hx_ok (r := fun a _ _ _ => Alg.re.c a) hp_c)) P

theorem jBox_spec {P Q : List (List (List ℤ))} {e T : ℕ} {b : Bx} (h : jBox P Q e T b = true) (hB : 0 < b.B) {t B n : ℝ}
    (ht : b.X.In t) (hy : b.Y.In B) (hn : b.Z.In n) : |mR P n B t - mR Q n B t| ≤ mR P n B t * (1 / 2 ^ e) := by
  have k1 := t3_hp (b := b) P
  have l1 := t3_hp (b := b) Q
  have ok : ∀ s : ℤ, IsH b (fun u v w => Alg.re.add (t3 Alg.re w v u P) (Alg.re.sm s (Alg.re.sub (t3 Alg.re w v u P) (t3 Alg.re w v u Q))))
      ((Alg.hp b).add (t3 (Alg.hp b) (hz b) (BetaincReg.hy b) (hx b) P)
        ((Alg.hp b).sm s ((Alg.hp b).sub (t3 (Alg.hp b) (hz b) (BetaincReg.hy b) (hx b) P) (t3 (Alg.hp b) (hz b) (BetaincReg.hy b) (hx b) Q)))) := by
    intro s
    simp only [Alg.sub]
    hp_go
  simp only [jBox, forceH_eq, Bool.and_eq_true] at h
  have b1 := hnS_spec (ok _) h.1 hB ht hy hn
  have b2 := hnS_spec (ok _) h.2 hB ht hy hn
  simp only [Alg.sub, re_add, re_sm] at b1 b2
  push_cast at b1 b2
  have E0 : (0 : ℝ) < 2 ^ e := by positivity
  unfold mR
  generalize t3 Alg.re n B t P = f at *
  generalize t3 Alg.re n B t Q = g at *
  generalize (2 : ℝ) ^ e = E at *
  have ha : ∀ z : ℝ, |z| * E = |z * E| := fun z => by rw [abs_mul, abs_of_pos E0]
  rw [mul_one_div, le_div_iff₀ E0, ha, abs_le]
  constructor
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130) ?_ (by norm_num); linarith only [b1]
  · refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ 130) ?_ (by norm_num); linarith only [b2]

end Mathri.Special.BetaincReg.F64
