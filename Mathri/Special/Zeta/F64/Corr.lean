/-
The corrections of Euler–Maclaurin's formula in binary64 (`corrF`), `a(b_1 + g_1(b_2 + g_2(…)))` with
`g_k = a² + (4k-1)av + (2k-1)2k v²`, by pairs of steps, and their error against a majorant (`corr_app`): the terms
after the first are tiny relatively to it where they matter, so their weights in the majorant are larger (`Bw`),
for a smaller count of roundings.
-/
module

public import Mathri.Special.Zeta.F64.Data
public import Mathri.Special.Zeta.F64.Em
public import Mathri.Special.Zeta.App
import Mathri.Special.Zeta.F64.Ops
public import Mathri.IR
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Zeta.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `g_k`, from `a²`, `av` and `v²`. -/
def gF (b : Bool) (aa av vv : Binary64) (k : ℕ) : Binary64 := ma b vv (d64 (wH k)) (ma b av (d64 (wG k)) aa)

/-- `b_k + g_k(b_(k+1) + g_(k+1)·p)`. -/
def stepF (b : Bool) (aa av vv : Binary64) (k : ℕ) (p : Binary64) : Binary64 :=
  ma b (gF b aa av vv k * gF b aa av vv (k + 1)) p (ma b (gF b aa av vv k) (d64 (wB (k + 1))) (d64 (wB k)))

/-- `b_3 + g_3(b_4 + …)`. -/
def p3F (b : Bool) (aa av vv : Binary64) : Binary64 :=
  stepF b aa av vv 3 (stepF b aa av vv 5 (stepF b aa av vv 7 (stepF b aa av vv 9 (stepF b aa av vv 11 (d64 (wB 13))))))

/-- `b_1 + g_1(b_2 + …)`. -/
def pF (b : Bool) (a v : Binary64) : Binary64 := stepF b (a * a) (a * v) (v * v) 1 (p3F b (a * a) (a * v) (v * v))

/-- The corrections. -/
def corrF (b : Bool) (a v : Binary64) : Binary64 := a * pF b a v

/-- `gF`. -/
def gIR (b : Bool) {Γ : List Ty} (aa av vv : Exp Γ .f64) (k : ℕ) : Exp Γ .f64 :=
  maIR b vv (.f64 (wH k)) (maIR b av (.f64 (wG k)) aa)

/-- `corrF`, a function of `(a, v)`: on `[v, a]`. -/
def corrIR (b : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "a(b1 + g1(b2 + g2(... + g12 b13))), bk = B_2k/(2k)!, gk = (a + (2k-1)v)(a + 2k v)") <|
  .note (.rem "= aa + (4k-1)av + (2k-1)2k vv, two steps at a time.") <|
  .let_ "aa" (.mul64 (v# 1) (v# 1)) <|
  .let_ "av" (.mul64 (v# 2) (v# 1)) <|
  .let_ "vv" (.mul64 (v# 2) (v# 2)) <|
  .let_ "p" (.f64 (wB 13)) <|
  .let_ "g11" (gIR b (v# 3) (v# 2) (v# 1) 11) <|
  .let_ "g12" (gIR b (v# 4) (v# 3) (v# 2) 12) <|
  .let_ "p" (maIR b (.mul64 (v# 1) (v# 0)) (v# 2) (maIR b (v# 1) (.f64 (wB 12)) (.f64 (wB 11)))) <|
  .let_ "g9" (gIR b (v# 6) (v# 5) (v# 4) 9) <|
  .let_ "g10" (gIR b (v# 7) (v# 6) (v# 5) 10) <|
  .let_ "p" (maIR b (.mul64 (v# 1) (v# 0)) (v# 2) (maIR b (v# 1) (.f64 (wB 10)) (.f64 (wB 9)))) <|
  .let_ "g7" (gIR b (v# 9) (v# 8) (v# 7) 7) <|
  .let_ "g8" (gIR b (v# 10) (v# 9) (v# 8) 8) <|
  .let_ "p" (maIR b (.mul64 (v# 1) (v# 0)) (v# 2) (maIR b (v# 1) (.f64 (wB 8)) (.f64 (wB 7)))) <|
  .let_ "g5" (gIR b (v# 12) (v# 11) (v# 10) 5) <|
  .let_ "g6" (gIR b (v# 13) (v# 12) (v# 11) 6) <|
  .let_ "p" (maIR b (.mul64 (v# 1) (v# 0)) (v# 2) (maIR b (v# 1) (.f64 (wB 6)) (.f64 (wB 5)))) <|
  .let_ "g3" (gIR b (v# 15) (v# 14) (v# 13) 3) <|
  .let_ "g4" (gIR b (v# 16) (v# 15) (v# 14) 4) <|
  .let_ "p" (maIR b (.mul64 (v# 1) (v# 0)) (v# 2) (maIR b (v# 1) (.f64 (wB 4)) (.f64 (wB 3)))) <|
  .let_ "g1" (gIR b (v# 18) (v# 17) (v# 16) 1) <|
  .let_ "g2" (gIR b (v# 19) (v# 18) (v# 17) 2) <|
  .let_ "p" (maIR b (.mul64 (v# 1) (v# 0)) (v# 2) (maIR b (v# 1) (.f64 (wB 2)) (.f64 (wB 1)))) <|
  .mul64 (v# 23) (v# 0)

private theorem maIR_eval (b : Bool) {Γ : List Ty} (x y z : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (maIR b x y z).evalP pool ρ = ma b (x.evalP pool ρ) (y.evalP pool ρ) (z.evalP pool ρ) := by cases b <;> rfl

theorem corrIR_eval (b : Bool) (a v : Binary64) :
    (corrIR b).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons v (.cons a .nil)) = corrF b a v := by
  simp only [corrIR, gIR, maIR_eval, Exp.evalP, Env.get]
  rfl

/-! ## The error -/

private theorem small200 {m : ℝ} (h : m ≤ 2 ^ 180) : m ≤ 2 ^ 200 := h.trans (by norm_num)

/-- A larger majorant for a smaller count. -/
theorem _root_.Mathri.Special.Zeta.App.scale {x : Binary64} {v m m' : ℝ} {j k : ℕ} (h : App x v m j) (hm : m ≤ m')
    (hi : m' ≤ 2 ^ 200) (e : (j : ℝ) * m ≤ k * m') : App x v m' k :=
  ⟨h.fin, h.abs.trans hm, h.lo.trans hm, hi, h.err.trans (by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right e (by positivity))⟩

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) {c : ℝ} (e : (q : ℝ) = c) (lo : 1 ≤ c) (hi : c ≤ 2 ^ 20) :
    App (d64 w) c c 1 :=
  App.const h c c (abs_of_pos (by linarith only [lo])).le ((by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1).trans lo)
    (hi.trans (by norm_num)) (by rw [e, sub_self, abs_zero]; exact mul_nonneg (by positivity) (by linarith only [lo]))

private theorem gc : ∀ k, 1 ≤ k → k ≤ 12 → App (d64 (wG k)) (4 * k - 1 : ℝ) (4 * k - 1 : ℝ) 1 ∧
    App (d64 (wH k)) ((2 * k - 1) * (2 * k) : ℝ) ((2 * k - 1) * (2 * k) : ℝ) 1 := by
  have h : ∀ k, 1 ≤ k → k ≤ 12 → decodes (wG k) (4 * k - 1) = true ∧ decodes (wH k) ((2 * k - 1) * (2 * k)) = true := by
    decide +kernel
  intro k h1 h2
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have k2 : (k : ℝ) ≤ 12 := by exact_mod_cast h2
  exact ⟨cst (h k h1 h2).1 (by push_cast; ring) (by linarith only [k1]) (by linarith only [k2]),
    cst (h k h1 h2).2 (by push_cast; ring) (by nlinarith only [k1]) (by nlinarith only [k1, k2])⟩

/-- `g_k`: ten roundings at most. -/
private theorem g_app (b : Bool) {aa av vv : Binary64} {a v : ℝ} (a0 : 0 < a) (v0 : 0 < v) (a1 : a ≤ 300) (v1 : v ≤ 1)
    (haa : App aa (a * a) (a * a) 7) (hav : App av (a * v) (a * v) 6) (hvv : App vv (v * v) (v * v) 5) {k : ℕ}
    (k1 : 1 ≤ k) (k2 : k ≤ 12) : App (gF b aa av vv k) (gk a v k) (gk a v k) 10 := by
  obtain ⟨h1, h2⟩ := gc k k1 k2
  have K1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have K2 : (k : ℝ) ≤ 12 := by exact_mod_cast k2
  have av0 := mul_pos a0 v0
  have av1 : a * v ≤ 2 ^ 9 := (mul_le_mul a1 v1 v0.le (by norm_num)).trans (by norm_num)
  have aa1 : a * a ≤ 2 ^ 18 := (mul_le_mul a1 a1 a0.le (by norm_num)).trans (by norm_num)
  have vv1 : v * v ≤ 1 := (mul_le_mul v1 v1 v0.le (by positivity)).trans (by norm_num)
  have i1 : a * v * (4 * k - 1) ≤ 2 ^ 9 * 47 := mul_le_mul av1 (by linarith only [K2]) (by linarith only [K1]) (by positivity)
  have i2 : v * v * ((2 * k - 1) * (2 * k)) ≤ 1 * 552 :=
    mul_le_mul vv1 (by nlinarith only [K1, K2]) (by nlinarith only [K1]) (by positivity)
  have t1 := App.ma b hav h1 haa (by norm_num) (by norm_num) (by
    refine small200 ?_; norm_num at i1 aa1 ⊢; linarith only [i1, aa1])
  have t2 := App.ma b hvv h2 t1 (by norm_num) (by norm_num) (by
    refine small200 ?_; norm_num at i1 i2 aa1 ⊢; linarith only [i1, i2, aa1])
  have e : v * v * ((2 * k - 1) * (2 * k)) + (a * v * (4 * k - 1) + a * a) = gk a v k := by unfold gk; ring
  rw [e] at t2
  exact t2

private theorem gk_bnd {a v : ℝ} (a0 : 0 < a) (v0 : 0 < v) (a1 : a ≤ 300) (v1 : v ≤ 1) {k : ℕ} (k1 : 1 ≤ k)
    (k2 : k ≤ 12) : 0 < gk a v k ∧ gk a v k ≤ 2 ^ 17 := by
  have K1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have K2 : (k : ℝ) ≤ 12 := by exact_mod_cast k2
  have h1 : 0 < a + (2 * k - 1 : ℝ) * v := add_pos a0 (mul_pos (by linarith only [K1]) v0)
  have h2 : 0 < a + (2 * k : ℝ) * v := add_pos a0 (mul_pos (by linarith only [K1]) v0)
  have h3 : a + (2 * k - 1 : ℝ) * v ≤ 324 := by
    have := mul_le_mul (show (2 * k - 1 : ℝ) ≤ 24 by linarith only [K2]) v1 v0.le (by norm_num); linarith only [this, a1]
  have h4 : a + (2 * k : ℝ) * v ≤ 324 := by
    have := mul_le_mul (show (2 * k : ℝ) ≤ 24 by linarith only [K2]) v1 v0.le (by norm_num); linarith only [this, a1]
  exact ⟨mul_pos h1 h2, (mul_le_mul h3 h4 h2.le (by norm_num)).trans (by norm_num)⟩

/-- The coefficients. -/
theorem b_app : ∀ k, 1 ≤ k → k ≤ 13 → App (d64 (wB k)) ((bq.getD (k - 1) 0 : ℚ) : ℝ) |((bq.getD (k - 1) 0 : ℚ) : ℝ)| 1 := by
  have h : ∀ k, 1 ≤ k → k ≤ 13 → (decodes (wB k) ((ExecFloat.Binary.toRat? (d64 (wB k))).getD 0) = true ∧
      |(ExecFloat.Binary.toRat? (d64 (wB k))).getD 0 - bq.getD (k - 1) 0| ≤ 1 / 2 ^ 52 * |bq.getD (k - 1) 0| ∧
      1 / 2 ^ 100 ≤ |bq.getD (k - 1) 0| ∧ |bq.getD (k - 1) 0| ≤ 1) := by
    decide +kernel
  intro k h1 h2
  obtain ⟨a, b, c, d⟩ := h k h1 h2
  refine App.const a _ _ le_rfl ?_ ?_ ?_
  · have : (1 / 2 ^ 100 : ℝ) ≤ |((bq.getD (k - 1) 0 : ℚ) : ℝ)| := by
      have := (Rat.cast_le (K := ℝ)).2 c
      push_cast at this ⊢; exact this
    exact le_trans (by norm_num) this
  · have : |((bq.getD (k - 1) 0 : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast d
    exact this.trans (by norm_num)
  · have := (Rat.cast_le (K := ℝ)).2 b
    push_cast at this ⊢; exact this

/-- One pair of steps. -/
private theorem step_app (b : Bool) {aa av vv p : Binary64} {a v : ℝ} {k : ℕ}
    (G1 : App (gF b aa av vv k) (gk a v k) (gk a v k) 10)
    (G2 : App (gF b aa av vv (k + 1)) (gk a v (k + 1)) (gk a v (k + 1)) 10)
    (g1 : gk a v k ≤ 2 ^ 17) (g2 : gk a v (k + 1) ≤ 2 ^ 17) (l1 : 1 / 2 ^ 200 ≤ gk a v k)
    (l2 : 1 / 2 ^ 200 ≤ gk a v (k + 1)) {P M b1 b2 : ℝ} {j : ℕ} (hj : j ≤ 8)
    (hp : App p P M j) (hM : M ≤ 2 ^ 140) (h1 : App (d64 (wB k)) b1 |b1| 1) (h2 : App (d64 (wB (k + 1))) b2 |b2| 1)
    (b1' : |b1| ≤ 1) (b2' : |b2| ≤ 1) :
    App (stepF b aa av vv k p) (b1 + gk a v k * (b2 + gk a v (k + 1) * P))
      (|b1| + gk a v k * (|b2| + gk a v (k + 1) * M)) (23 + j) := by
  have p1 := G1.pos
  have p2 := G2.pos
  have pM := hp.pos
  have c1 : gk a v k * gk a v (k + 1) ≤ 2 ^ 17 * 2 ^ 17 := mul_le_mul g1 g2 p2.le (by norm_num)
  have c2 : gk a v k * |b2| ≤ 2 ^ 17 * 1 := mul_le_mul g1 b2' (abs_nonneg _) (by norm_num)
  have c3 : gk a v k * gk a v (k + 1) * M ≤ 2 ^ 17 * 2 ^ 17 * 2 ^ 140 := mul_le_mul c1 hM pM.le (by norm_num)
  have gg := App.mul G1 G2 (by norm_num) (by
      exact le_trans (by norm_num) (mul_le_mul l1 l2 (by positivity) p1.le)) (c1.trans (by norm_num))
  have I := App.ma b G1 h2 h1 (by norm_num) (by norm_num) (by
    norm_num at c2 ⊢; linarith only [c2, b1'])
  have R := App.ma b gg hp I (by omega) (by norm_num) (by
    norm_num at c2 c3 ⊢; linarith only [c2, c3, b1'])
  have e1 : gk a v k * gk a v (k + 1) * P + (gk a v k * b2 + b1) = b1 + gk a v k * (b2 + gk a v (k + 1) * P) := by ring
  have e2 : gk a v k * gk a v (k + 1) * M + (gk a v k * |b2| + |b1|) =
      |b1| + gk a v k * (|b2| + gk a v (k + 1) * M) := by ring
  rw [e1, e2] at R
  exact R.weaken (by omega)

private theorem step_le {g1 g2 b1 b2 M β m : ℝ} (h1 : g1 ≤ 2 ^ 17) (g0' : 0 < g2) (h2 : g2 ≤ 2 ^ 17)
    (hb1 : |b1| ≤ β) (hb2 : |b2| ≤ β) (M0 : 0 ≤ M) (hM : M ≤ m) :
    |b1| + g1 * (|b2| + g2 * M) ≤ β * (1 + 2 ^ 17) + 2 ^ 34 * m := by
  have a1 := mul_le_mul h2 hM M0 (by norm_num)
  have a2 := mul_le_mul h1 (add_le_add hb2 a1) (add_nonneg (abs_nonneg _) (mul_nonneg g0'.le M0)) (by norm_num)
  linarith only [a2, hb1]

/-- The weights of the majorant. -/
def Bw : List ℝ := [1, 10, 651, 651, 2604, 2604, 10416, 10416, 41664, 41664, 166656, 166656, 166656]

/-- The coefficients, real. -/
abbrev bR : List ℝ := bq.map (fun q : ℚ => (q : ℝ))

/-- Their magnitudes, weighted. -/
abbrev bM : List ℝ := List.zipWith (fun w b => w * |b|) Bw bR

/-- The pieces of the last pair of steps, and what they add up to. -/
private theorem parts (b : Bool) {a' v' : Binary64} {a v : ℝ} (ha : App a' a a 3) (hv : App v' v v 2) (a1 : a ≤ 300)
    (v1 : v ≤ 1) (v2 : 1 / 2 ^ 90 ≤ v) (a2 : 1 / 2 ^ 90 ≤ a) :
    ∃ g G P M : ℝ, App (gF b (a' * a') (a' * v') (v' * v') 1) g (10 * g) 1 ∧
      App (gF b (a' * a') (a' * v') (v' * v') 1 * gF b (a' * a') (a' * v') (v' * v') 2) G (21 * G) 1 ∧
      App (p3F b (a' * a') (a' * v') (v' * v')) P M 1 ∧ 0 < g ∧ g ≤ 2 ^ 17 ∧ 0 < G ∧ G ≤ 2 ^ 34 ∧ M ≤ 2 ^ 150 ∧
      em a v bR 1 = G * P + (g * (-1 / 720) + 1 / 12) ∧ em a v bM 1 = 21 * G * M + (10 * g * (1 / 720) + 1 / 12) := by
  have a0 := ha.pos
  have v0 := hv.pos
  have haa := App.mul ha ha (by norm_num) (le_trans (by norm_num) (mul_le_mul a2 a2 (by positivity) a0.le))
    ((mul_le_mul a1 a1 a0.le (by norm_num)).trans (by norm_num))
  have hav := App.mul ha hv (by norm_num) (le_trans (by norm_num) (mul_le_mul a2 v2 (by positivity) a0.le))
    ((mul_le_mul a1 v1 v0.le (by norm_num)).trans (by norm_num))
  have hvv := App.mul hv hv (by norm_num) (le_trans (by norm_num) (mul_le_mul v2 v2 (by positivity) v0.le))
    ((mul_le_mul v1 v1 v0.le (by norm_num)).trans (by norm_num))
  have G : ∀ k, 1 ≤ k → k ≤ 12 → App (gF b (a' * a') (a' * v') (v' * v') k) (gk a v k) (gk a v k) 10 :=
    fun k h1 h2 => g_app b a0 v0 a1 v1 haa hav hvv h1 h2
  have g : ∀ k, 1 ≤ k → k ≤ 12 → 0 < gk a v k ∧ gk a v k ≤ 2 ^ 17 := fun k h1 h2 => gk_bnd a0 v0 a1 v1 h1 h2
  have l : ∀ k, 1 ≤ k → k ≤ 12 → 1 / 2 ^ 200 ≤ gk a v k := fun k h1 h2 => by
    have K1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have e1 : a ≤ a + (2 * k - 1 : ℝ) * v := le_add_of_nonneg_right (mul_nonneg (by linarith only [K1]) v0.le)
    have e2 : a ≤ a + (2 * k : ℝ) * v := le_add_of_nonneg_right (mul_nonneg (by linarith only [K1]) v0.le)
    exact le_trans (by norm_num) (mul_le_mul (a2.trans e1) (a2.trans e2) (by positivity) (a0.le.trans e1))
  have β : ∀ k, 1 ≤ k → k ≤ 13 → |((bq.getD (k - 1) 0 : ℚ) : ℝ)| ≤ 1 ∧ (11 ≤ k → |((bq.getD (k - 1) 0 : ℚ) : ℝ)| ≤ 1 / 2 ^ 40) := by
    have h : ∀ k, 1 ≤ k → k ≤ 13 → |bq.getD (k - 1) 0| ≤ 1 ∧ (11 ≤ k → |bq.getD (k - 1) 0| ≤ 1 / 2 ^ 40) := by
      decide +kernel
    intro k h1 h2
    obtain ⟨x, y⟩ := h k h1 h2
    exact ⟨by exact_mod_cast x, fun h3 => by
      have := (Rat.cast_le (K := ℝ)).2 (y h3)
      push_cast at this ⊢; exact this⟩
  -- the coefficients
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k => ((bq.getD (k - 1) 0 : ℚ) : ℝ) := ⟨_, rfl⟩
  have B : ∀ k, 1 ≤ k → k ≤ 13 → App (d64 (wB k)) (c k) |c k| 1 := by rw [hc]; exact b_app
  have e1 : c 1 = 1 / 12 := by rw [hc]; norm_num [bq]
  have e2 : c 2 = -1 / 720 := by rw [hc]; norm_num [bq]
  have β1 : ∀ k, 1 ≤ k → k ≤ 13 → |c k| ≤ 1 := by rw [hc]; exact fun k h1 h2 => (β k h1 h2).1
  have β2 : ∀ k, 11 ≤ k → k ≤ 13 → |c k| ≤ 1 / 2 ^ 40 := by rw [hc]; exact fun k h1 h2 => (β k (by omega) h2).2 h1
  have eR : bR = [c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13] := by rw [hc]; rfl
  have eM : bM = [1 * |c 1|, 10 * |c 2|, 651 * |c 3|, 651 * |c 4|, 2604 * |c 5|, 2604 * |c 6|, 10416 * |c 7|,
      10416 * |c 8|, 41664 * |c 9|, 41664 * |c 10|, 166656 * |c 11|, 166656 * |c 12|, 166656 * |c 13|] := by
    rw [hc]; rfl
  rw [eR, eM]
  clear eR eM β hc
  have s11 : App _ _ (|c 11| + gk a v 11 * (|c 12| + gk a v 12 * |c 13|)) 24 := step_app b (G 11 (by norm_num) (by norm_num)) (G 12 (by norm_num) (by norm_num)) (g 11 (by norm_num) (by norm_num)).2 (g 12 (by norm_num) (by norm_num)).2
    (l 11 (by norm_num) (by norm_num)) (l 12 (by norm_num) (by norm_num)) (by norm_num) (B 13 (by norm_num) (by norm_num)) ((β1 13 (by norm_num) (by norm_num)).trans (by norm_num)) (B 11 (by norm_num) (by norm_num)) (B 12 (by norm_num) (by norm_num))
    (β1 11 (by norm_num) (by norm_num)) (β1 12 (by norm_num) (by norm_num))
  have m11 : |c 11| + gk a v 11 * (|c 12| + gk a v 12 * |c 13|) ≤ _ := step_le (β := (1 / 2 ^ 40)) (g 11 (by norm_num) (by norm_num)).2 (g 12 (by norm_num) (by norm_num)).1 (g 12 (by norm_num) (by norm_num)).2
    (β2 11 (by norm_num) (by norm_num)) (β2 12 (by norm_num) (by norm_num)) (B 13 (by norm_num) (by norm_num)).pos.le (β2 13 (by norm_num) (by norm_num))
  have M11 := s11.pos
  generalize hM11 : |c 11| + gk a v 11 * (|c 12| + gk a v 12 * |c 13|) = N11 at s11 m11 M11
  have n11 : 4 * N11 ≤ 1 / 2 ^ 2 := by norm_num at m11 ⊢; linarith only [m11]
  have r11 := s11.scale (m' := 4 * N11) (k := 6) (by linarith only [M11]) (n11.trans (by norm_num))
    (by push_cast; linarith only [M11])
  have s9 : App _ _ (|c 9| + gk a v 9 * (|c 10| + gk a v 10 * (4 * N11))) 29 := step_app b (G 9 (by norm_num) (by norm_num)) (G 10 (by norm_num) (by norm_num)) (g 9 (by norm_num) (by norm_num)).2 (g 10 (by norm_num) (by norm_num)).2
    (l 9 (by norm_num) (by norm_num)) (l 10 (by norm_num) (by norm_num)) (by norm_num) r11 (n11.trans (by norm_num)) (B 9 (by norm_num) (by norm_num)) (B 10 (by norm_num) (by norm_num))
    (β1 9 (by norm_num) (by norm_num)) (β1 10 (by norm_num) (by norm_num))
  have m9 : |c 9| + gk a v 9 * (|c 10| + gk a v 10 * (4 * N11)) ≤ _ := step_le (β := 1) (g 9 (by norm_num) (by norm_num)).2 (g 10 (by norm_num) (by norm_num)).1 (g 10 (by norm_num) (by norm_num)).2
    (β1 9 (by norm_num) (by norm_num)) (β1 10 (by norm_num) (by norm_num)) r11.pos.le n11
  have M9 := s9.pos
  generalize hM9 : |c 9| + gk a v 9 * (|c 10| + gk a v 10 * (4 * N11)) = N9 at s9 m9 M9
  have n9 : 4 * N9 ≤ 2 ^ 35 := by norm_num at m9 ⊢; linarith only [m9]
  have r9 := s9.scale (m' := 4 * N9) (k := 8) (by linarith only [M9]) (n9.trans (by norm_num))
    (by push_cast; linarith only [M9])
  have s7 : App _ _ (|c 7| + gk a v 7 * (|c 8| + gk a v 8 * (4 * N9))) 31 := step_app b (G 7 (by norm_num) (by norm_num)) (G 8 (by norm_num) (by norm_num)) (g 7 (by norm_num) (by norm_num)).2 (g 8 (by norm_num) (by norm_num)).2
    (l 7 (by norm_num) (by norm_num)) (l 8 (by norm_num) (by norm_num)) (by norm_num) r9 (n9.trans (by norm_num)) (B 7 (by norm_num) (by norm_num)) (B 8 (by norm_num) (by norm_num))
    (β1 7 (by norm_num) (by norm_num)) (β1 8 (by norm_num) (by norm_num))
  have m7 : |c 7| + gk a v 7 * (|c 8| + gk a v 8 * (4 * N9)) ≤ _ := step_le (β := 1) (g 7 (by norm_num) (by norm_num)).2 (g 8 (by norm_num) (by norm_num)).1 (g 8 (by norm_num) (by norm_num)).2
    (β1 7 (by norm_num) (by norm_num)) (β1 8 (by norm_num) (by norm_num)) r9.pos.le n9
  have M7 := s7.pos
  generalize hM7 : |c 7| + gk a v 7 * (|c 8| + gk a v 8 * (4 * N9)) = N7 at s7 m7 M7
  have n7 : 4 * N7 ≤ 2 ^ 72 := by norm_num at m7 ⊢; linarith only [m7]
  have r7 := s7.scale (m' := 4 * N7) (k := 8) (by linarith only [M7]) (n7.trans (by norm_num))
    (by push_cast; linarith only [M7])
  have s5 : App _ _ (|c 5| + gk a v 5 * (|c 6| + gk a v 6 * (4 * N7))) 31 := step_app b (G 5 (by norm_num) (by norm_num)) (G 6 (by norm_num) (by norm_num)) (g 5 (by norm_num) (by norm_num)).2 (g 6 (by norm_num) (by norm_num)).2
    (l 5 (by norm_num) (by norm_num)) (l 6 (by norm_num) (by norm_num)) (by norm_num) r7 (n7.trans (by norm_num)) (B 5 (by norm_num) (by norm_num)) (B 6 (by norm_num) (by norm_num))
    (β1 5 (by norm_num) (by norm_num)) (β1 6 (by norm_num) (by norm_num))
  have m5 : |c 5| + gk a v 5 * (|c 6| + gk a v 6 * (4 * N7)) ≤ _ := step_le (β := 1) (g 5 (by norm_num) (by norm_num)).2 (g 6 (by norm_num) (by norm_num)).1 (g 6 (by norm_num) (by norm_num)).2
    (β1 5 (by norm_num) (by norm_num)) (β1 6 (by norm_num) (by norm_num)) r7.pos.le n7
  have M5 := s5.pos
  generalize hM5 : |c 5| + gk a v 5 * (|c 6| + gk a v 6 * (4 * N7)) = N5 at s5 m5 M5
  have n5 : 4 * N5 ≤ 2 ^ 109 := by norm_num at m5 ⊢; linarith only [m5]
  have r5 := s5.scale (m' := 4 * N5) (k := 8) (by linarith only [M5]) (n5.trans (by norm_num))
    (by push_cast; linarith only [M5])
  have s3 : App _ _ (|c 3| + gk a v 3 * (|c 4| + gk a v 4 * (4 * N5))) 31 := step_app b (G 3 (by norm_num) (by norm_num)) (G 4 (by norm_num) (by norm_num)) (g 3 (by norm_num) (by norm_num)).2 (g 4 (by norm_num) (by norm_num)).2
    (l 3 (by norm_num) (by norm_num)) (l 4 (by norm_num) (by norm_num)) (by norm_num) r5 (n5.trans (by norm_num)) (B 3 (by norm_num) (by norm_num)) (B 4 (by norm_num) (by norm_num))
    (β1 3 (by norm_num) (by norm_num)) (β1 4 (by norm_num) (by norm_num))
  have m3 : |c 3| + gk a v 3 * (|c 4| + gk a v 4 * (4 * N5)) ≤ _ := step_le (β := 1) (g 3 (by norm_num) (by norm_num)).2 (g 4 (by norm_num) (by norm_num)).1 (g 4 (by norm_num) (by norm_num)).2
    (β1 3 (by norm_num) (by norm_num)) (β1 4 (by norm_num) (by norm_num)) r5.pos.le n5
  have M3 := s3.pos
  generalize hM3 : |c 3| + gk a v 3 * (|c 4| + gk a v 4 * (4 * N5)) = N3 at s3 m3 M3
  have n3 : 31 * N3 ≤ 2 ^ 150 := by norm_num at m3 ⊢; linarith only [m3]
  have r3 := s3.scale (m' := 31 * N3) (k := 1) (by linarith only [M3]) (n3.trans (by norm_num))
    (by push_cast; linarith only [M3])
  -- the last pair, whose first term is all of the result nearly
  have g1 := g 1 (by norm_num) (by norm_num)
  have g2 := g 2 (by norm_num) (by norm_num)
  have c12 : gk a v 1 * gk a v 2 ≤ 2 ^ 17 * 2 ^ 17 := mul_le_mul g1.2 g2.2 g2.1.le (by norm_num)
  have p12 := mul_pos g1.1 g2.1
  have l12 := mul_le_mul (l 1 (by norm_num) (by norm_num)) (l 2 (by norm_num) (by norm_num)) (by positivity) g1.1.le
  have gg := (App.mul (G 1 (by norm_num) (by norm_num)) (G 2 (by norm_num) (by norm_num)) (by norm_num)
    (le_trans (by norm_num) l12) (c12.trans (by norm_num))).scale (m' := 21 * (gk a v 1 * gk a v 2)) (k := 1)
    (by linarith only [p12]) (by norm_num at c12 ⊢; linarith only [c12]) (by push_cast; linarith only [p12])
  have g10 := (G 1 (by norm_num) (by norm_num)).scale (m' := 10 * gk a v 1) (k := 1) (by linarith only [g1.1])
    (by have := g1.2; norm_num at this ⊢; linarith only [this]) (by push_cast; linarith only [g1.1])
  refine ⟨_, _, _, _, g10, gg, r3, g1.1, g1.2, p12, c12.trans (by norm_num), n3, ?_, ?_⟩
  · simp only [em, e1, e2]; ring
  · simp only [em, ← hM3, ← hM5, ← hM7, ← hM9, ← hM11, e1, e2]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12), abs_of_neg (by norm_num : (-1 / 720 : ℝ) < 0)]; ring

private theorem bB : App (d64 (wB 1)) (1 / 12) (1 / 12) 1 ∧ App (d64 (wB 2)) (-1 / 720) (1 / 720) 1 := by
  have h1 := b_app 1 (by norm_num) (by norm_num)
  have h2 := b_app 2 (by norm_num) (by norm_num)
  norm_num [bq] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- **The corrections**: nine roundings at most, against the weighted majorant. -/
theorem corr_app (b : Bool) {a' v' : Binary64} {a v : ℝ} (ha : App a' a a 3) (hv : App v' v v 2) (a1 : a ≤ 300)
    (v1 : v ≤ 1) (v2 : 1 / 2 ^ 90 ≤ v) (a2 : 1 / 2 ^ 90 ≤ a) :
    App (corrF b a' v') (a * em a v bR 1) (a * em a v bM 1) 9 := by
  have a0 := ha.pos
  obtain ⟨g, G, P, M, h1, h2, h3, g0, g1, G0, G1, M1, e1, e2⟩ := parts b ha hv a1 v1 v2 a2
  have M0 := h3.pos
  have h13 : 21 * G * M ≤ 21 * 2 ^ 34 * 2 ^ 150 := mul_le_mul (by linarith only [G1]) M1 M0.le (by norm_num)
  have I := App.ma b h1 bB.2 bB.1 (by norm_num) (by norm_num) (by norm_num at g1 ⊢; linarith only [g1])
  have R := App.ma b h2 h3 I (by norm_num) (by norm_num) (by norm_num at g1 h13 ⊢; linarith only [g1, h13])
  have p := mul_pos (show 0 < 21 * G by linarith only [G0]) M0
  have F := App.mul ha R (by norm_num) (by
      exact le_trans (by norm_num) (mul_le_mul a2 (show 1 / 12 ≤ _ from by linarith only [p, g0]) (by positivity) a0.le)) (by
      refine (mul_le_mul a1 (show _ ≤ (2 : ℝ) ^ 190 from ?_) (by linarith only [p, g0]) (by norm_num)).trans (by norm_num)
      norm_num at g1 h13 ⊢; linarith only [g1, h13])
  rw [e1, e2]
  exact F

/-- The majorant is no large number. -/
theorem corr_size (b : Bool) {a' v' : Binary64} {a v : ℝ} (ha : App a' a a 3) (hv : App v' v v 2) (a1 : a ≤ 300)
    (v1 : v ≤ 1) (v2 : 1 / 2 ^ 90 ≤ v) (a2 : 1 / 2 ^ 90 ≤ a) : 1 / 12 ≤ em a v bM 1 ∧ a * em a v bM 1 ≤ 2 ^ 200 := by
  have a0 := ha.pos
  obtain ⟨g, G, P, M, h1, h2, h3, g0, g1, G0, G1, M1, e1, e2⟩ := parts b ha hv a1 v1 v2 a2
  have p := mul_pos (show 0 < 21 * G by linarith only [G0]) h3.pos
  refine ⟨by rw [e2]; linarith only [p, g0], ?_⟩
  have h13 : 21 * G * M ≤ 21 * 2 ^ 34 * 2 ^ 150 := mul_le_mul (by linarith only [G1]) M1 h3.pos.le (by norm_num)
  refine (mul_le_mul a1 (show _ ≤ (2 : ℝ) ^ 190 from ?_) (by rw [e2]; linarith only [p, g0]) (by norm_num)).trans (by norm_num)
  rw [e2]
  norm_num at g1 h13 ⊢; linarith only [g1, h13]

/-- A product of two approximations. -/
private theorem pr2 {x y : Binary64} {v w m n : ℝ} (hx : App x v m 1) (hy : App y w n 1) :
    |val x * val y - v * w| ≤ 201 / 100 / 2 ^ 52 * (m * n) ∧ |val x * val y| ≤ 101 / 100 * (m * n) := by
  have m0 := hx.pos
  have n0 := hy.pos
  have p := mul_pos m0 n0
  have a := pm hx.err (hy.bnd (by norm_num))
  have b := pm hx.abs hy.err
  have e : |val x * val y - v * w| ≤ 201 / 100 / 2 ^ 52 * (m * n) := by
    rw [show val x * val y - v * w = (val x - v) * val y + v * (val y - w) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at a b ⊢
    linarith only [a, b, p]
  refine ⟨e, ?_⟩
  have t := abs_le_of_sub e
  have c := pm hx.abs hy.abs
  linarith only [t, c, p]

/-- **The corrections, sharper**: `7/2` roundings of `a/12` and those of `a`, and little of the rest. -/
theorem corr_sharp (b : Bool) {a' v' : Binary64} {a v α : ℝ} (ha : App a' a a 3) (hv : App v' v v 2) (a1 : a ≤ 300)
    (v1 : v ≤ 1) (v2 : 1 / 2 ^ 90 ≤ v) (a2 : 1 / 2 ^ 90 ≤ a) (hα : |val a' - a| ≤ α * a)
    (α1 : α ≤ 3 / 2 ^ 52) :
    |val (corrF b a' v') - a * em a v bR 1| ≤
      (α + 352 / 100 / 2 ^ 53) * (a / 12) + 10 / 2 ^ 52 * (a * (em a v bM 1 - 1 / 12)) := by
  have a0 := ha.pos
  obtain ⟨g, G, P, M, h1, h2, h3, g0, g1, G0, G1, M1, e1, e2⟩ := parts b ha hv a1 v1 v2 a2
  have M0 := h3.pos
  have h13 : 21 * G * M ≤ 21 * 2 ^ 34 * 2 ^ 150 := mul_le_mul (by linarith only [G1]) M1 M0.le (by norm_num)
  have p := mul_pos (show 0 < 21 * G by linarith only [G0]) M0
  obtain ⟨m1, m2⟩ := pr2 h1 bB.2
  obtain ⟨m3, m4⟩ := pr2 h2 h3
  obtain ⟨B1, vB1⟩ : Fin64 (d64 (wB 1)) ∧ |val (d64 (wB 1)) - 1 / 12| ≤ 51 / 100 / 2 ^ 53 * (1 / 12) := by
    have := of_decodes (w := wB 1) (q := 6004799503160661 / 72057594037927936) (by decide +kernel)
    refine ⟨this.1, ?_⟩
    rw [show val (d64 (wB 1)) = ((6004799503160661 / 72057594037927936 : ℚ) : ℝ) from this.2]
    push_cast; rw [abs_le]; constructor <;> norm_num
  have n : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = 10 * g * (1 / 720) := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ r3, r3 = 21 * G * M := ⟨_, rfl⟩
  have r20 : 0 < r2 := by rw [hr2]; linarith only [g0]
  have r21 : r2 ≤ 2 ^ 17 := by rw [hr2]; linarith only [g1]
  rw [← hr2] at m1 m2
  rw [← hr3] at m3 m4 h13 p
  have b1 := abs_le_of_sub vB1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at b1
  -- the two last steps
  obtain ⟨fI, eI⟩ := ma_rn b h1.fin bB.2.fin B1 (M := 2 ^ 20) (m2.trans (by norm_num at r21 ⊢; linarith only [r21]))
    (b1.trans (by norm_num)) (by norm_num)
  have sI := abs_add_le (val (gF b (a' * a') (a' * v') (v' * v') 1) * val (d64 (wB 2))) (val (d64 (wB 1)))
  have tI := abs_sub_le (val (F64.ma b (gF b (a' * a') (a' * v') (v' * v') 1) (d64 (wB 2)) (d64 (wB 1))))
    (val (gF b (a' * a') (a' * v') (v' * v') 1) * val (d64 (wB 2)) + val (d64 (wB 1))) (g * (-1 / 720) + 1 / 12)
  have uI := abs_add_le (val (gF b (a' * a') (a' * v') (v' * v') 1) * val (d64 (wB 2)) - g * (-1 / 720))
    (val (d64 (wB 1)) - 1 / 12)
  rw [show val (gF b (a' * a') (a' * v') (v' * v') 1) * val (d64 (wB 2)) - g * (-1 / 720) + (val (d64 (wB 1)) - 1 / 12) =
    val (gF b (a' * a') (a' * v') (v' * v') 1) * val (d64 (wB 2)) + val (d64 (wB 1)) - (g * (-1 / 720) + 1 / 12) by ring] at uI
  have zI : |g * (-1 / 720) + 1 / 12| ≤ r2 + 1 / 12 := by
    rw [abs_le]; constructor <;> linarith only [hr2, g0]
  have EI : |val (F64.ma b (gF b (a' * a') (a' * v') (v' * v') 1) (d64 (wB 2)) (d64 (wB 1))) - (g * (-1 / 720) + 1 / 12)| ≤
      1512 / 1000 / 2 ^ 53 * (1 / 12) + 31 / 10 / 2 ^ 52 * r2 := by
    linarith only [tI, uI, eI, sI, m1, m2, vB1, b1, n, r20]
  have bI := abs_le_of_sub EI
  obtain ⟨fp, ep⟩ := ma_rn b h2.fin h3.fin fI (M := 2 ^ 200) (m4.trans (by norm_num at h13 ⊢; linarith only [h13]))
    (by norm_num at r21 ⊢; linarith only [bI, zI, r21]) (by norm_num)
  change Fin64 (pF b a' v') at fp
  change |val (pF b a' v') - _| ≤ _ at ep
  generalize val (F64.ma b (gF b (a' * a') (a' * v') (v' * v') 1) (d64 (wB 2)) (d64 (wB 1))) = I at *
  generalize val (gF b (a' * a') (a' * v') (v' * v') 1 * gF b (a' * a') (a' * v') (v' * v') 2) *
    val (p3F b (a' * a') (a' * v') (v' * v')) = J at *
  have sp := abs_add_le J I
  have tp := abs_sub_le (val (pF b a' v')) (J + I) (em a v bR 1)
  have up := abs_add_le (J - G * P) (I - (g * (-1 / 720) + 1 / 12))
  rw [show J - G * P + (I - (g * (-1 / 720) + 1 / 12)) = J + I - em a v bR 1 by rw [e1]; ring] at up
  have Ep : |val (pF b a' v') - em a v bR 1| ≤ 2514 / 1000 / 2 ^ 53 * (1 / 12) + 4 / 2 ^ 52 * (r2 + r3) := by
    linarith only [tp, up, ep, sp, m3, m4, EI, bI, zI, n, r20, p]
  have eM : em a v bM 1 - 1 / 12 = r2 + r3 := by rw [e2, hr2, hr3]; ring
  have zP : |em a v bR 1| ≤ 1 / 12 + (r2 + r3) := by
    rw [e1]
    have := abs_add_le (G * P) (g * (-1 / 720) + 1 / 12)
    have q : |G * P| ≤ 21 * G * M := (abs_mul _ _).le.trans (mul_le_mul h2.abs h3.abs (abs_nonneg _) (by linarith only [G0]))
    linarith only [this, q, zI, hr3]
  rw [eM]
  have R0 : 0 < r2 + r3 := add_pos r20 p
  have R1 : r2 + r3 ≤ 2 ^ 195 := by norm_num at r21 h13 ⊢; linarith only [r21, h13]
  generalize r2 + r3 = R at *
  generalize em a v bR 1 = Q at *
  clear h1 h2 h3 m1 m2 m3 m4 eI sI tI uI zI EI bI ep sp tp up eM e1 e2 hr2 hr3 h13
  -- the product with `a`
  unfold corrF
  generalize pF b a' v' = p' at *
  have bp := abs_le_of_sub Ep
  have ba := ha.bnd (by norm_num)
  have q1 : |val p'| ≤ 1 / 12 * (1 + 1 / 2 ^ 50) + 101 / 100 * R := by linarith only [bp, zP, R0]
  have ma := mul_le_mul ba q1 (abs_nonneg _) (by linarith only [a0])
  rw [← abs_mul] at ma
  have aR := mul_pos a0 R0
  have ub : a * R ≤ 300 * 2 ^ 195 := mul_le_mul a1 R1 R0.le (by norm_num)
  have f : Fin64 (a' * p') := mul_fin ha.fin fp (by
    refine le_trans (ma.trans (show _ ≤ (2 : ℝ) ^ 1000 from ?_)) big900
    norm_num at ub ⊢; linarith only [ub, a1])
  have r := rerr (val a' * val p')
  rw [← mul_val f] at r
  have s1 := pm hα q1
  have s2 := mul_le_mul_of_nonneg_left Ep a0.le
  rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0] at s2
  have t1 := abs_sub_le (val (a' * p')) (val a' * val p') (a * Q)
  have t2 := abs_add_le ((val a' - a) * val p') (a * (val p' - Q))
  rw [show (val a' - a) * val p' + a * (val p' - Q) = val a' * val p' - a * Q by ring] at t2
  have w1 := mul_le_mul_of_nonneg_right α1 a0.le
  have w2 := mul_le_mul_of_nonneg_right α1 aR.le
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 * a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a2 (by positivity))
    rw [div_mul_div_comm, one_mul, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t3 := abs_le_of_sub t2
  have t4 := mul_le_mul_of_nonneg_left zP a0.le
  rw [← abs_of_pos a0, ← abs_mul, abs_of_pos a0] at t4
  have E : |val a' * val p' - a * Q| ≤ (α + 2516 / 1000 / 2 ^ 53) * (a / 12) + 8 / 2 ^ 52 * (a * R) := by
    linarith only [t2, s1, s2, w1, w2, aR, a0]
  have t5 := abs_le_of_sub E
  have w3 : (α + 2516 / 1000 / 2 ^ 53) * (a / 12) ≤ 1 / 2 ^ 49 * (a / 12) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith only [a0]); linarith only [α1]
  linarith only [t1, r, E, t5, t4, w3, aR, a0, n2]

end Mathri.Special.Zeta.F64
