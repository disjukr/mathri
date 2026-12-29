/-
Polynomials of any length by Estrin's scheme: `estG` adds neighbours, `c0 + c1·w`, and goes on with `w²`, which the
caller has computed (`Pw`). As binary64 values, as a MathriIR expression (`estIR_eval`), as reals (`estR_eq`), and the
rounding error against `Σ b_i·W^i`, `|c_i| ≤ b_i` and `|w| ≤ W` (`est_near`).
-/
module

public import Mathri.IR
public import Mathri.F64.Ops
public import Mathri.Special.GammaInc.Rel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `c0 + c1·w` of each pair, by `f`. -/
def pairsG {α : Type} (f : α → α → α) : List α → List α
  | c0 :: c1 :: cs => f c0 c1 :: pairsG f cs
  | cs => cs

/-- The polynomial with the coefficients `cs` at the first of `ws`, its successive squares. -/
def estG {α β : Type} (f : β → α → α → α) (z : α) : List β → List α → α
  | w :: ws, cs => estG f z ws (pairsG (f w) cs)
  | [], c :: _ => c
  | [], [] => z

def estF : List Binary64 → List Binary64 → Binary64 := estG (fun w a b => a + b * w) (ExecFloat.Binary.ofNatBits 0)

def estIR {Γ : List Ty} : List (Var Γ .f64) → List (Exp Γ .f64) → Exp Γ .f64 :=
  estG (fun w a b => .add64 a (.mul64 b (.var w))) (.f64 0)

noncomputable def estR : List ℝ → List ℝ → ℝ := estG (fun w a b => a + b * w) 0

theorem pairsG_map {α β : Type} (f : α → α → α) (g : β → β → β) (e : α → β) (h : ∀ a b, e (f a b) = g (e a) (e b)) :
    ∀ cs : List α, (pairsG f cs).map e = pairsG g (cs.map e)
  | [] => rfl
  | [_] => rfl
  | c0 :: c1 :: cs => by simp only [pairsG, List.map_cons, h, pairsG_map f g e h cs]

theorem estIR_eval (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) : ∀ (ws : List (Var Γ .f64)) (cs : List (Exp Γ .f64)),
    (estIR ws cs).evalP pool ρ = estF (ws.map ρ.get) (cs.map fun c => c.evalP pool ρ)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | w :: ws, cs => by
    change (estIR ws (pairsG _ cs)).evalP pool ρ = estF (ws.map ρ.get) (pairsG _ _)
    rw [estIR_eval pool ρ ws, pairsG_map _ (fun a b => a + b * ρ.get w)]
    intro a b; rfl

/-- `Σ c_i·w^i`. -/
noncomputable def pr : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, w => c + w * pr cs w

theorem pr_pairs (w : ℝ) : ∀ cs : List ℝ, pr (pairsG (fun a b => a + b * w) cs) (w ^ 2) = pr cs w
  | [] => rfl
  | [_] => by simp [pairsG, pr]
  | c0 :: c1 :: cs => by simp only [pairsG, pr, pr_pairs w cs]; ring

theorem length_pairs {α : Type} (f : α → α → α) : ∀ (cs : List α) (n : ℕ), cs.length ≤ 2 * n → (pairsG f cs).length ≤ n
  | [], _, _ => Nat.zero_le _
  | [_], n, h => by simp [pairsG] at h ⊢; omega
  | _ :: _ :: cs, n, h => by
    simp only [List.length_cons] at h
    have := length_pairs f cs (n - 1) (by omega)
    simp only [pairsG, List.length_cons]; omega

/-- The coefficients `Cs`, within `n·2^-52·b` each, `2^-60 ≤ b ≤ 2^m`. -/
inductive Al (n m : ℕ) : List Binary64 → List ℝ → List ℝ → Prop
  | nil : Al n m [] [] []
  | cons {C : Binary64} {c b : ℝ} {Cs : List Binary64} {cs bs : List ℝ} (h1 : Ab n C c b) (h2 : 1 / 2 ^ 60 ≤ b) (h3 : b ≤ 2 ^ m)
    (h : Al n m Cs cs bs) : Al n m (C :: Cs) (c :: cs) (b :: bs)

/-- `w` and its successive squares, `|w| ≤ W`. -/
def Pw : List Binary64 → ℝ → ℝ → ℕ → Prop
  | [], _, _, _ => True
  | V :: Vs, w, W, n => (Ab n V w W ∧ 1 / 2 ^ 60 ≤ W ∧ W ≤ 1) ∧ Pw Vs (w ^ 2) (W ^ 2) (2 * n + 1)

private theorem Al.pairs {V : Binary64} {w W : ℝ} {n m k : ℕ} (hV : Ab k V w W) (W0 : 1 / 2 ^ 60 ≤ W) (W1 : W ≤ 1)
    (hn : n + k + 2 ≤ 2 ^ 22) (hm : m ≤ 700) : ∀ {Cs : List Binary64} {cs bs : List ℝ}, Al n m Cs cs bs →
      Al (n + k + 2) (m + 1) (pairsG (fun a b => a + b * V) Cs) (pairsG (fun a b => a + b * w) cs) (pairsG (fun a b => a + b * W) bs)
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 h3 .nil => .cons (h1.mono (by omega) le_rfl) h2 (h3.trans (pow_le_pow_right₀ (by norm_num) (by omega))) .nil
  | _, _, _, .cons (b := b0) h1 h2 h3 (.cons (b := b1) h4 h5 h6 h7) => by
    have p : (0 : ℝ) < 1 / 2 ^ 60 := by positivity
    have q1 : 1 / 2 ^ 120 ≤ b1 * W := by
      have := mul_le_mul h5 W0 p.le (p.le.trans h5)
      refine le_trans (le_of_eq ?_) this
      rw [one_div_mul_one_div, ← pow_add]
    have q2 : b1 * W ≤ 2 ^ m := (mul_le_of_le_one_right (p.le.trans h5) W1).trans h6
    have q3 : (2 : ℝ) ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have q4 : (2 : ℝ) ^ (m + 1) ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by omega)
    have q5 : (0 : ℝ) < 2 ^ m := by positivity
    have q6 : (0 : ℝ) < 1 / 2 ^ 120 := by positivity
    have t := h4.mul hV ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans q1,
      by linarith only [q2, q3, q4, q5]⟩ (by omega)
    have M : Mid (b0 + b1 * W) := ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans
      (show 1 / 2 ^ 60 ≤ _ by linarith only [h2, q1, q6]), by linarith only [q2, q3, q4, h3]⟩
    have s := (h1.mono (m := n + k + 1) (by omega) le_rfl).addK (K := 1) (t.mono (by omega) le_rfl) M
      ((abs_add_le _ _).trans (add_le_add h1.2.1 t.2.1)) (by push_cast; linarith only []) (by omega)
    rw [one_mul] at s
    exact .cons s (by linarith only [h2, q1, q6]) (by linarith only [h3, q2, q3]) (Al.pairs hV W0 W1 hn hm h7)

/-- The count of the errors. -/
def estC : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | l + 1, n, k => estC l (n + k + 2) (2 * k + 1)

private theorem estC_le : ∀ (l n k : ℕ), n ≤ estC l n k
  | 0, _, _ => le_rfl
  | l + 1, n, k => le_trans (by omega) (estC_le l (n + k + 2) (2 * k + 1))

/-- **The error of Estrin's scheme.** -/
theorem est_near : ∀ (Vs : List Binary64) (w W : ℝ) (n m k : ℕ) (Cs : List Binary64) (cs bs : List ℝ), cs ≠ [] →
    cs.length ≤ 2 ^ Vs.length → estC Vs.length n k ≤ 2 ^ 22 → m + Vs.length ≤ 700 → Al n m Cs cs bs → Pw Vs w W k →
      Ab (estC Vs.length n k) (estF Vs Cs) (pr cs w) (pr bs W)
  | [], _, _, _, _, _, _, _, _, h0, hl, _, _, hA, _ => by
    cases hA with
    | nil => exact absurd rfl h0
    | cons h1 _ _ h =>
      cases h with
      | nil => simpa [pr, estF, estG, estC] using h1
      | cons _ _ _ _ => simp at hl
  | V :: Vs, w, W, n, m, k, Cs, cs, bs, h0, hl, hn, hm, hA, ⟨⟨hV, W0, W1⟩, hP⟩ => by
    simp only [List.length_cons, estC] at hn hm hl ⊢
    have := est_near Vs (w ^ 2) (W ^ 2) (n + k + 2) (m + 1) (2 * k + 1) _ _ _ (by
      cases cs with
      | nil => exact absurd rfl h0
      | cons c cs => cases cs <;> simp [pairsG]) (length_pairs _ cs _ (by rw [pow_succ] at hl; omega)) hn (by omega)
      (Al.pairs hV W0 W1 ((estC_le _ _ _).trans hn) (by omega) hA) hP
    rw [pr_pairs, pr_pairs] at this
    exact this

/-- `V`, `V²`, … -/
def sqs (V : Binary64) : ℕ → List Binary64
  | 0 => []
  | n + 1 => V :: sqs (V * V) n

end Mathri.Special.GammaInc
