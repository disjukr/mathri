/-
The error of a row of a table against a polynomial with integer coefficients (`fitOK`): the row is a polynomial whose first coefficients are pairs
of words (`rv`), and the difference is bounded by its Bernstein coefficients on tiles. Its coefficients from
one on, where they no longer matter, are bounded once for all tiles (`tl`).
-/
module

public import Mathri.Special.BesselN.BoxAbs
public import Mathri.Special.RiemannZeta.Estrin
public import Mathri.Special.RiemannZeta.Words
public import Mathri.Real.PolyBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta FloatLib.Floats

/-- The polynomial of the words, whose first `m` coefficients are sums of two. -/
noncomputable def rv : ℕ → List ℕ → ℝ → ℝ
  | m + 1, a :: b :: l, h => val (ExecFloat.Binary.ofNatBits a : Binary64) + val (ExecFloat.Binary.ofNatBits b : Binary64) + h * rv m l h
  | _, [], _ => 0
  | m, a :: l, h => val (ExecFloat.Binary.ofNatBits a : Binary64) + h * rv (m - 1) l h

/-- Its integers. -/
def mrg : ℕ → List ℤ → List ℤ
  | m + 1, a :: b :: l => Int.add a b :: mrg m l
  | _, [] => []
  | m, a :: l => a :: mrg (m - 1) l

theorem mrg_ev {K : ℕ} : ∀ (m : ℕ) {ws : List ℕ} {P : List ℤ}, wordsOK K ws P = true → ∀ h : ℝ, ev (mrg m P) h = 2 ^ K * rv m ws h
  | m, [], [], _, h => by cases m <;> simp [mrg, rv, ev]
  | _, [], _ :: _, H, _ => by simp [wordsOK] at H
  | _, _ :: _, [], H, _ => by simp [wordsOK] at H
  | 0, w :: ws, p :: ps, H, h => by
    have a := (wordsOK_get H).2 0 (by simp)
    simp only [List.getD_cons_zero] at a
    simp only [wordsOK, Bool.and_eq_true] at H
    have ih := mrg_ev 0 H.2 h
    simp only [mrg, rv, ev, ih, mul_add, a.2]; ring
  | m + 1, [w], [p], H, h => by
    have a := (wordsOK_get H).2 0 (by simp)
    simp only [List.getD_cons_zero] at a
    simp only [mrg, rv, ev, mul_add, a.2]; cases m <;> simp
  | _ + 1, [_], _ :: _ :: _, H, _ => by simp [wordsOK] at H
  | _ + 1, _ :: _ :: _, [_], H, _ => by simp [wordsOK] at H
  | m + 1, w :: v :: ws, p :: q :: ps, H, h => by
    have a := (wordsOK_get H).2 0 (by simp)
    have b := (wordsOK_get H).2 1 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at a b
    simp only [wordsOK, Bool.and_eq_true] at H
    have ih := mrg_ev m H.2.2 h
    simp only [mrg, rv, ev, ih, mul_add, a.2, b.2, Int.add_def]; push_cast; ring

/-- `N^n·a((p + q·x)/N)`, `n` the length. -/
def cmp (N p q : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: a => add [Int.mul c (N ^ (a.length + 1))] (mulLin p q (cmp N p q a))

theorem cmp_ev {N : ℤ} (hN : N ≠ 0) (p q : ℤ) (x : ℝ) : ∀ a : List ℤ, ev (cmp N p q a) x = N ^ a.length * ev a ((p + q * x) / N)
  | [] => by simp [cmp, ev]
  | c :: a => by
    have n0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    rw [cmp, ev_add, ev_mulLin, cmp_ev hN p q x a, List.length_cons]
    simp only [ev, Int.mul_def]; push_cast; field_simp; ring

/-- `cmp`, every list evaluated once. -/
def cmpF {α : Type} (N p q : ℤ) : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | c :: a, k => cmpF N p q a fun r => force (add [Int.mul c (N ^ (a.length + 1))] (mulLin p q r)) k

theorem cmpF_eq {α : Type} (N p q : ℤ) : ∀ (a : List ℤ) (k : List ℤ → α), cmpF N p q a k = k (cmp N p q a)
  | [], _ => rfl
  | c :: a, k => by rw [cmpF, cmpF_eq N p q a]; simp only [force_eq, cmp]

/-- `|f| ≤ B` on `[l, h]/D`, on the tiles of the edges `E`, which end at `h`. -/
def tiles (D : ℤ) (f : List ℤ) (B l h : ℤ) (E : List ℤ) : Bool :=
  cuts h (fun l₂ h₂ => absT f.length D 0 1 [1] (B :: List.replicate (f.length - 1) 0) [f] l₂ h₂) l E

theorem ev1_eq (x : ℝ) : ∀ p : List ℤ, ev1 x p = ev p x
  | [] => rfl
  | c :: p => by rw [ev1, ev, ev1_eq x p]

theorem tiles_spec {D : ℤ} {f : List ℤ} {B l h : ℤ} {E : List ℤ} (H : tiles D f B l h E = true) (hl : l < h) {x : ℝ}
    (h0 : (l : ℝ) ≤ D * x) (h1 : (D : ℝ) * x ≤ h) : |ev f x| ≤ B := by
  obtain ⟨l₂, h₂, -, k, a, b⟩ := cuts_spec E l H h0 h1 (.inr hl)
  have z := absT_spec k (a := 0) (b := x) (by simp) (by simp) a b
  rwa [ev2, zero_mul, add_zero, ev1_eq, ev1_const] at z

/-- `∑ᵢ |gᵢ|·2^(-q·i)`, rounded up. -/
def tl (q : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: g => forceZ (tl q g) fun t => Int.ofNat c.natAbs + t / 2 ^ q + 1

theorem tl_spec {q : ℕ} {x : ℝ} (hx : |x| ≤ 1 / 2 ^ q) : ∀ g : List ℤ, |ev g x| ≤ tl q g
  | [] => by simp [ev, tl]
  | c :: g => by
    have ih := tl_spec hx g
    rw [ev, tl, forceZ_eq]
    have h2 : ((tl q g : ℤ) : ℝ) / 2 ^ q ≤ (tl q g / 2 ^ q : ℤ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : tl q g ≤ (tl q g / 2 ^ q + 1) * 2 ^ q := by
        have := Int.lt_ediv_add_one_mul_self (tl q g) (show (0 : ℤ) < 2 ^ q by positivity)
        exact this.le
      exact_mod_cast this
    have h3 : |x * ev g x| ≤ (tl q g : ℝ) / 2 ^ q := by
      rw [abs_mul, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul ih hx (abs_nonneg _) ((abs_nonneg _).trans ih)
    have h4 : ((Int.ofNat c.natAbs : ℤ) : ℝ) = |(c : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    push_cast at h2 ⊢
    rw [h4]
    linarith only [abs_add_le (c : ℝ) (x * ev g x), h2, h3]

theorem ev_split (x : ℝ) : ∀ (J : ℕ) (f : List ℤ), ev f x = ev (f.take J) x + x ^ J * ev (f.drop J) x
  | 0, f => by simp [ev]
  | J + 1, [] => by simp [ev]
  | J + 1, c :: f => by rw [List.take_succ_cons, List.drop_succ_cons, ev, ev, ev_split x J f]; ring

/-- `|f| ≤ B` on `[l, h]/D`, within `[-2^-q, 2^-q]`: `J` coefficients on tiles and a bound of the others. -/
def tilesT (J q : ℕ) (D : ℤ) (f : List ℤ) (B l h : ℤ) (E : List ℤ) : Bool :=
  decide (0 < D) && decide (-D ≤ l * 2 ^ q) && decide (h * 2 ^ q ≤ D) &&
    force (f.take J) fun f₀ => forceZ (B - (tl q (f.drop J) / 2 ^ (q * J) + 1)) fun B₀ => tiles D f₀ B₀ l h E

theorem tilesT_spec {J q : ℕ} {D : ℤ} {f : List ℤ} {B l h : ℤ} {E : List ℤ} (H : tilesT J q D f B l h E = true) (hl : l < h) {x : ℝ}
    (h0 : (l : ℝ) ≤ D * x) (h1 : (D : ℝ) * x ≤ h) : |ev f x| ≤ B := by
  simp only [tilesT, force_eq, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hD, a⟩, b⟩, H⟩ := H
  have t := tiles_spec H hl h0 h1
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have q0 : (0 : ℝ) < 2 ^ q := by positivity
  have a' : -(D : ℝ) ≤ l * 2 ^ q := by exact_mod_cast a
  have b' : (h : ℝ) * 2 ^ q ≤ D := by exact_mod_cast b
  have hx : |x| ≤ 1 / 2 ^ q := by
    rw [le_div_iff₀ q0, ← abs_of_pos q0, ← abs_mul, abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ D0
      linarith only [mul_le_mul_of_nonneg_right h0 q0.le, a']
    · refine le_of_mul_le_mul_left ?_ D0
      linarith only [mul_le_mul_of_nonneg_right h1 q0.le, b']
  have g := tl_spec hx (f.drop J)
  set T := tl q (f.drop J)
  have h2 : (T : ℝ) / 2 ^ (q * J) ≤ (T / 2 ^ (q * J) : ℤ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have := (Int.lt_ediv_add_one_mul_self T (show (0 : ℤ) < 2 ^ (q * J) by positivity)).le
    exact_mod_cast this
  have h3 : |x ^ J * ev (f.drop J) x| ≤ (T : ℝ) / 2 ^ (q * J) := by
    rw [abs_mul, abs_pow, div_eq_mul_one_div, mul_comm, pow_mul]
    refine mul_le_mul g ?_ (by positivity) ((abs_nonneg _).trans g)
    calc |x| ^ J ≤ (1 / 2 ^ q) ^ J := pow_le_pow_left₀ (abs_nonneg _) hx J
      _ = _ := by rw [div_pow, one_pow]
  rw [ev_split x J f]
  push_cast at t h2
  linarith only [abs_add_le (ev (f.take J) x) (x ^ J * ev (f.drop J) x), t, h2, h3]

/-- The row `ws` with `m` pairs is within `e/2^K` of `s/2^S·a((p + q·w)/N)/2^P` for `w` in `[l, h]/D`, within `[-2^-r, 2^-r]`; every word a
multiple of `2^-K`. The coefficients from `J` on are bounded without tiles. -/
def fitOK (K P S J r : ℕ) (N p q s : ℤ) (a : List ℤ) (m : ℕ) (ws : List ℕ) (e : ℕ) (D l h : ℤ) (E : List ℤ) : Bool :=
  force (ws.map (wz K)) fun W => wordsOK K ws W && decide (0 < N) && decide (0 < D) && decide (l < h) &&
    cmpF N p q a fun c => forceZ (2 ^ (P + S) * N ^ a.length) fun M =>
      force (add (smul M (mrg m W)) (smul (-(s * 2 ^ K)) c)) fun f => forceZ (e * M) fun B => tilesT J r D f B l h E

theorem fitOK_spec {K P S J r : ℕ} {N p q s : ℤ} {a : List ℤ} {m : ℕ} {ws : List ℕ} {e : ℕ} {D l h : ℤ} {E : List ℤ}
    (H : fitOK K P S J r N p q s a m ws e D l h E = true) {w : ℝ} (h0 : (l : ℝ) ≤ D * w) (h1 : (D : ℝ) * w ≤ h) :
    |rv m ws w - s / 2 ^ S * (ev a ((p + q * w) / N) / 2 ^ P)| ≤ e / 2 ^ K := by
  simp only [fitOK, force_eq, cmpF_eq, forceZ_eq, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨hw, hN⟩, hD⟩, hl⟩, H⟩ := H
  have t := tilesT_spec H hl h0 h1
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [ev_add, ev_smul, ev_smul, mrg_ev m hw, cmp_ev hN.ne'] at t
  push_cast at t
  set A := ev a ((p + q * w) / N)
  set R := rv m ws w
  have M0 : (0 : ℝ) < 2 ^ (P + S) * N ^ a.length := by positivity
  have e1 : (2 : ℝ) ^ (P + S) * N ^ a.length * (2 ^ K * R) + -(s * 2 ^ K) * (N ^ a.length * A) =
      2 ^ (P + S) * N ^ a.length * (2 ^ K * (R - s / 2 ^ S * (A / 2 ^ P))) := by rw [pow_add]; field_simp; ring
  rw [e1, abs_mul, abs_of_pos M0, mul_comm (e : ℝ)] at t
  have t := le_of_mul_le_mul_left t M0
  rw [abs_mul, abs_of_pos (by positivity)] at t
  rwa [le_div_iff₀ (by positivity), mul_comm]

end Mathri.Special.BesselN.F64
