/-
`Γ(l + (1+B)/2)/Γ(l + (1-B)/2)` by its series in `1/l²` (`GamSerData`): the check on polynomials (`gsBox`) that the steps `l → l + 1` of the two
sides differ in one direction only after `±c/l^34` is added (`gsBox_spec`). `Mathri.Special.BetaincReg.F64.GamSerSum` adds the steps.
-/
module

public import Mathri.Special.BetaincReg.Cert.UniG
public import Mathri.Special.BetaincReg.F64.Big
public import Mathri.Special.BetaincReg.F64.GamSerData
import Mathri.Special.BetaincReg.UniSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

/-- Row `i` times `i + j`. -/
def sclT : ℕ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | j, r :: l => r.map (· * j) :: sclT (j + 1) l

def gsE : List (List ℤ) := sclT 1 gsT

/-- The derivative in `x = 1/l` of a step, over `x` and times positive factors, and that of the step of `C/gsD·x^34`; `w = B²`. -/
def gsP {α β : Type} (A : Alg α) (C : ℕ) (x w : α) (k : α → α → β) : β :=
  A.fo (A.add (A.c 1) x) fun r => A.fo (A.mul x x) fun u => A.fo (A.mul r r) fun rr =>
    A.fo (pwA A rr 17) fun r34 => A.fo (A.mul r r34) fun r35 => A.fo (A.add (A.c 1) (A.sm (-1) w)) fun z =>
      A.fo (A.add (A.sm 4 r) (A.mul z u)) fun q =>
        A.fo (A.add (A.mul rr (tabH A u rr (t1 A w) gsE)) (A.sm (-1) (A.mul r35 (tab A u (t1 A w) gsE)))) fun e =>
          A.fo (A.add (A.sm (-gsD) (A.mul (A.mul z x) r34)) (A.sm (-2) (A.mul q e))) fun a =>
            k a (A.sm (C * 34) (A.mul (A.mul q (pwA A u 16)) (A.add (A.c 1) (A.sm (-1) r35))))

def gsBox (C T : ℕ) (b : Bx) : Bool :=
  gsP (Alg.hp b) C (hx b) (hy b) fun p s =>
    hnS b T ((Alg.hp b).add p ((Alg.hp b).sm (-1) s)) && hnS b T ((Alg.hp b).add ((Alg.hp b).sm (-1) p) ((Alg.hp b).sm (-1) s))

/-- The series, `Σ_k c_k(w)·x^(2k)`. -/
noncomputable def gsV (w x : ℝ) : ℝ := x ^ 2 * tab Alg.re (x ^ 2) (t1 Alg.re w) gsT / gsD

/-! The check over the reals. -/

theorem gs_tab_hp {b : Bx} {β : Type} {x : ℝ → ℝ → ℝ → ℝ} {X : HP} (hX : IsH b x X) {F : β → HP} {r : β → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a, IsH b (r a) (F a)) :
    ∀ l : List β, IsH b (fun u v s => tab Alg.re (x u v s) (fun a => r a u v s) l) (tab (Alg.hp b) X F l)
  | [] => hp_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tab, hp_fo]
    · exact hp_add (h a) (hp_mul hX (gs_tab_hp hX h (c :: l)))
    · simp

theorem gs_pwA_hp {b : Bx} {d : ℝ → ℝ → ℝ → ℝ} {D : HP} (h : IsH b d D) :
    ∀ n, IsH b (fun u v s => pwA Alg.re (d u v s) n) (pwA (Alg.hp b) D n)
  | 0 => hp_c 1
  | n + 1 => hp_mul (gs_pwA_hp h n) h

theorem gs_tabH_hp {b : Bx} {β : Type} {x d : ℝ → ℝ → ℝ → ℝ} {X D : HP} (hX : IsH b x X) (hD : IsH b d D) {F : β → HP}
    {r : β → ℝ → ℝ → ℝ → ℝ} (h : ∀ a, IsH b (r a) (F a)) :
    ∀ l : List β, IsH b (fun u v s => tabH Alg.re (x u v s) (d u v s) (fun a => r a u v s) l) (tabH (Alg.hp b) X D F l)
  | [] => hp_c 0
  | [a] => h a
  | a :: c :: l => by
    rw [tabH, hp_fo]
    · exact hp_add (hp_mul (h a) (gs_pwA_hp hD _)) (hp_mul hX (gs_tabH_hp hX hD h (c :: l)))
    · simp

theorem gs_pwA_re (d : ℝ) : ∀ n, pwA Alg.re d n = d ^ n
  | 0 => by simp [pwA, re_c]
  | n + 1 => by rw [pwA, gs_pwA_re d n, re_mul, pow_succ]

theorem gs_tabH_re {β : Type} (x : ℝ) {d : ℝ} (hd : d ≠ 0) (F : β → ℝ) :
    ∀ l : List β, tabH Alg.re x d F l = d ^ (l.length - 1) * tab Alg.re (x / d) F l
  | [] => by simp [tabH, tab, re_c]
  | [a] => by simp [tabH, tab]
  | a :: c :: l => by
    rw [tabH, tab, re_fo, re_fo, gs_tabH_re x hd F (c :: l), gs_pwA_re, re_add, re_mul, re_mul, re_add, re_mul]
    · simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ]; field_simp
    · simp
    · simp

/-- The derivative of the difference of the steps over `B`, and that of `x^34 - (x/(1+x))^34`. -/
noncomputable def gsD1 (w x : ℝ) : ℝ :=
  1 / (1 + x + (1 - w) / 4 * x ^ 2) - 1 / (1 + x) -
    (2 * (x / (1 + x)) * tab Alg.re ((x / (1 + x)) ^ 2) (t1 Alg.re w) gsE / (1 + x) ^ 2 - 2 * x * tab Alg.re (x ^ 2) (t1 Alg.re w) gsE) / gsD
noncomputable def gsD2 (x : ℝ) : ℝ := 34 * x ^ 33 * (1 - 1 / (1 + x) ^ 35)

theorem gsBox_spec {C T : ℕ} {b : Bx} (h : gsBox C T b = true) (hB : 0 < b.B) {x w z : ℝ} (hx : b.X.In x) (hw : b.Y.In w) (hz : b.Z.In z)
    (x0 : 0 ≤ x) (q0 : 0 < 1 + x + (1 - w) / 4 * x ^ 2) : |gsD1 w x| ≤ C / gsD * gsD2 x := by
  have kr := hp_add (hp_c (b := b) 1) (hx_ok (b := b))
  have ku := hp_mul (hx_ok (b := b)) hx_ok
  have krr := hp_mul kr kr
  have k34 := gs_pwA_hp krr 17
  have k35 := hp_mul kr k34
  have kz := hp_add (hp_c (b := b) 1) (hp_sm (-1) (hy_ok (b := b)))
  have kq := hp_add (hp_sm 4 kr) (hp_mul kz ku)
  have kw : ∀ a : List ℤ, IsH b (fun _ v _ => t1 Alg.re v a) (t1 (Alg.hp b) (hy b) a) := gs_tab_hp hy_ok (r := fun a _ _ _ => Alg.re.c a) hp_c
  have ke := hp_add (hp_mul krr (gs_tabH_hp ku krr (r := fun a _ v _ => t1 Alg.re v a) kw gsE))
    (hp_sm (-1) (hp_mul k35 (gs_tab_hp ku (r := fun a _ v _ => t1 Alg.re v a) kw gsE)))
  have ka := hp_add (hp_sm (-gsD) (hp_mul (hp_mul kz hx_ok) k34)) (hp_sm (-2) (hp_mul kq ke))
  have ks := hp_sm (C * 34) (hp_mul (hp_mul kq (gs_pwA_hp ku 16)) (hp_add (hp_c 1) (hp_sm (-1) k35)))
  simp only [gsBox, gsP, hp_fo, Bool.and_eq_true] at h
  have b1 := hnS_spec (hp_add ka (hp_sm (-1) ks)) h.1 hB hx hw hz
  have b2 := hnS_spec (hp_add (hp_sm (-1) ka) (hp_sm (-1) ks)) h.2 hB hx hw hz
  have r0 : 0 < 1 + x := by linarith only [x0]
  have D0 : (0 : ℝ) < gsD := by norm_num [gsD]
  simp only [re_add, re_sm, re_mul, re_c, gs_pwA_re] at b1 b2
  rw [gs_tabH_re _ (by push_cast; positivity)] at b1 b2
  rw [show gsE.length - 1 = 15 by decide] at b1 b2
  push_cast at b1 b2
  rw [show x * x / ((1 + x) * (1 + x)) = (x / (1 + x)) ^ 2 by rw [div_pow]; ring, show x * x = x ^ 2 by ring] at b1 b2
  unfold gsD1 gsD2
  generalize tab Alg.re ((x / (1 + x)) ^ 2) (t1 Alg.re w) gsE = E1 at *
  generalize tab Alg.re (x ^ 2) (t1 Alg.re w) gsE = E2 at *
  have hr : ∃ r, r = 1 + x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hr
  rw [← hr] at b1 b2 r0 q0 ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = r + (1 - w) / 4 * x ^ 2 := ⟨_, rfl⟩
  rw [← hq] at q0 ⊢
  have qe : 4 * r + (1 + -1 * w) * x ^ 2 = 4 * q := by rw [hq]; ring
  rw [qe] at b1 b2
  have hz' : (1 + -1 * w) * x ^ 2 = 4 * (q - r) := by rw [hq]; ring
  have K0 : 0 < 4 * q * r ^ 35 * gsD := by positivity
  rcases x0.eq_or_lt with e | xp
  · have : q = 1 := by rw [hq, hr, ← e]; ring
    have r1 : r = 1 := by rw [hr, ← e]; ring
    rw [← e, this, r1]; norm_num
  have e1 : (1 / q - 1 / r - (2 * (x / r) * E1 / r ^ 2 - 2 * x * E2) / gsD) * (4 * q * r ^ 35 * gsD) =
      x * (-(gsD : ℝ) * ((1 + -1 * w) * x * (r * r) ^ 17) + -2 * (4 * q * (r * r * ((r * r) ^ 15 * E1) + -1 * (r * (r * r) ^ 17 * E2)))) := by
    have : (1 / q - 1 / r) * (4 * q * r ^ 35 * gsD) = -(gsD : ℝ) * ((1 + -1 * w) * x ^ 2) * r ^ 34 := by rw [hz']; field_simp; ring
    rw [sub_mul, this]
    field_simp; ring
  have e2 : C / gsD * (34 * x ^ 33 * (1 - 1 / r ^ 35)) * (4 * q * r ^ 35 * gsD) =
      x * (-(C * 34 * (4 * q * (x ^ 2) ^ 16 * (1 + -1 * (r * (r * r) ^ 17))))) := by
    field_simp; ring
  have a : ∀ X : ℝ, |X| * (4 * q * r ^ 35 * gsD) = |X * (4 * q * r ^ 35 * gsD)| := fun X => by rw [abs_mul, abs_of_pos K0]
  rw [← mul_le_mul_iff_of_pos_right K0, e2, a, e1, abs_mul, abs_of_pos xp]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) xp.le
  · linarith only [b1]
  · linarith only [b2]

end Mathri.Special.BetaincReg.F64
