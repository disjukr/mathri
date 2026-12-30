/-
The tables of `ejK` and `eyK` against the form below the transition (`wQ`), by computation. On a cell `a = c·ω - j`, `b = N·g - m` of the form the
program's polynomial is written in `a` and `b` (`difM`), and the difference, times `ω·g`, bounded on strips of `b` (`strOK`); `cover` finds the strip of
a point.
-/
module

public import Mathri.Special.BesselN.Tay
public import Mathri.Special.BesselN.BoxPack
public import Mathri.Special.BesselN.ExpRes
public import Mathri.Special.BesselN.F64.HorErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpFit

open Mathri.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.BesselN.F64 FloatLib.Floats
open Mathri.Special.RiemannZeta (wz)

set_option exponentiation.threshold 2000

/-- `k M e`, with the matrix and the error evaluated first. -/
def frcM {α : Type} (T : List (List ℤ) × ℕ) (k : List (List ℤ) → ℕ → α) : α := force2 T.1 fun M => forceN T.2 fun e => k M e

@[simp] theorem frcM_eq {α : Type} (T : List (List ℤ) × ℕ) (k : List (List ℤ) → ℕ → α) : frcM T k = k T.1 T.2 := by rw [frcM, force2_eq, forceN_eq]

/-- `2^P·v` is within the error of the polynomial. -/
def MIn (P : ℕ) (T : List (List ℤ) × ℕ) (a b v : ℝ) : Prop := |2 ^ P * v - ev2 a b T.1| ≤ T.2

def shM (E : ℕ) (M : List (List ℤ)) : List (List ℤ) := M.map fun r => r.map (Int.shiftRight · E)
def cnt : List (List ℤ) → ℕ
  | [] => 0
  | r :: M => Nat.add r.length (cnt M)

theorem shM_err (E : ℕ) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ∀ M : List (List ℤ), |ev2 a b M - 2 ^ E * ev2 a b (shM E M)| ≤ 2 ^ E * cnt M
  | [] => by simp [ev2, shM, cnt]
  | r :: M => by
    have ih := shM_err E a0 a1 b0 b1 M
    have h := shr_ev E b0 b1 r
    rw [shM, List.map_cons, ev2, ev2, ← shM, cnt, show Nat.add r.length (cnt M) = r.length + cnt M from rfl]
    rw [show ev1 b r + a * ev2 a b M - 2 ^ E * (ev1 b (r.map (Int.shiftRight · E)) + a * ev2 a b (shM E M)) =
      (ev1 b r - 2 ^ E * ev1 b (r.map (Int.shiftRight · E))) + a * (ev2 a b M - 2 ^ E * ev2 a b (shM E M)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg a0]
    have := (mul_le_of_le_one_left (abs_nonneg _) a1).trans ih
    push_cast; linarith only [this, h]

/-- `Σ tⁱ·Rᵢ(b)` for `t = (t₀ + t₁·a)/2^E`, `|t| ≤ τ`. -/
def hornM (E : ℕ) (t₀ t₁ : ℤ) (τ : ℕ) : List Ta → List (List ℤ) × ℕ
  | [] => ([], 0)
  | R :: L => frcM (hornM E t₀ t₁ τ L) fun M e => force2 (adM (smM t₀ M) ([] :: smM t₁ M)) fun X => (adM [R.p] (shM E X), Nat.add R.e (Nat.add (Nat.mul τ e) (cnt X)))

/-- `Rᵢ` holds the row `i`. -/
def RowsIn (P : ℕ) (b : ℝ) : List Ta → List ℝ → Prop
  | [], [] => True
  | R :: L, v :: vs => TIn P R b v ∧ RowsIn P b L vs
  | _, _ => False

theorem hornM_in {P E : ℕ} {t₀ t₁ : ℤ} {τ : ℕ} {a b t : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (ht : t = (t₀ + t₁ * a) / 2 ^ E) (hτ : |t| ≤ τ) :
    ∀ (L : List Ta) (vs : List ℝ), RowsIn P b L vs → MIn P (hornM E t₀ t₁ τ L) a b (pvR vs t)
  | [], [], _ => by simp [MIn, hornM, pvR, ev2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | R :: L, v :: vs, h => by
    have ih := hornM_in a0 a1 b0 b1 ht hτ L vs h.2
    have h1 := h.1
    rw [hornM, frcM_eq, force2_eq, MIn, pvR]
    rw [MIn] at ih
    rw [TIn] at h1
    generalize hornM E t₀ t₁ τ L = T at *
    obtain ⟨M, e⟩ := T
    simp only at ih ⊢
    set X := adM (smM t₀ M) ([] :: smM t₁ M) with hX
    have k0 : (0 : ℝ) < 2 ^ E := by positivity
    have c := shM_err E a0 a1 b0 b1 X
    have x : ev2 a b X = 2 ^ E * (t * ev2 a b M) := by
      rw [hX, adM_ev, ev2, smM_ev, smM_ev, ht, ev1]; field_simp; ring
    rw [x, ← mul_sub, abs_mul, abs_of_pos k0] at c
    have c := le_of_mul_le_mul_left c k0
    have d : |t * (2 ^ P * pvR vs t - ev2 a b M)| ≤ τ * e := by rw [abs_mul]; exact mul_le_mul hτ ih (abs_nonneg _) (Nat.cast_nonneg _)
    rw [adM_ev, ev2, ev2, show Nat.add R.e (Nat.add (Nat.mul τ e) (cnt X)) = R.e + (τ * e + cnt X) from rfl]
    rw [show 2 ^ P * (v + t * pvR vs t) - (ev1 b R.p + a * 0 + ev2 a b (shM E X)) =
      (2 ^ P * v - ev1 b R.p) + (t * (2 ^ P * pvR vs t - ev2 a b M) + (t * ev2 a b M - ev2 a b (shM E X))) by ring]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (t * (2 ^ P * pvR vs t - ev2 a b M)) (t * ev2 a b M - ev2 a b (shM E X))
    push_cast; linarith only [this, c, d, h1]

/-- The value of a word. -/
noncomputable def vW (w : ℕ) : ℝ := val (ExecFloat.Binary.ofNatBits w : Binary64)

/-- The words are multiples of `2^-P`. -/
def wsOK (P : ℕ) (ws : List ℕ) : Bool := ws.all fun w => decodes w (mkRat (wz P w) (2 ^ P))

theorem vW_eq {P w : ℕ} (h : decodes w (mkRat (wz P w) (2 ^ P)) = true) : vW w = wz P w / 2 ^ P := by
  rw [vW, (of_decodes h).2, Rat.mkRat_eq_div]; push_cast; ring

private theorem pv_ev {P : ℕ} (x : ℝ) : ∀ ws : List ℕ, wsOK P ws = true → pvR (ws.map vW) x = ev1 x (ws.map (wz P)) / 2 ^ P
  | [], _ => by simp [pvR, ev1]
  | w :: ws, h => by
    rw [wsOK, List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, pvR, ev1, pv_ev x ws h.2, vW_eq h.1]; ring

/-- The rows, of the lengths `L`, at `S`, from the coefficients in units of `2^-P`. -/
def rowsT (P : ℕ) (S : Ta) : List ℕ → List ℤ → List Ta
  | [], _ => []
  | m :: L, zs => (force (zs.take m) fun r => Ta.ev P m S r).frc fun R => force (zs.drop m) fun r => R :: rowsT P S L r

private theorem wsOK_take {P : ℕ} {ws : List ℕ} (m : ℕ) (h : wsOK P ws = true) : wsOK P (ws.take m) = true ∧ wsOK P (ws.drop m) = true := by
  simp only [wsOK, List.all_eq_true] at *
  exact ⟨fun x hx => h x (List.mem_of_mem_take hx), fun x hx => h x (List.mem_of_mem_drop hx)⟩

theorem rowsT_in {P : ℕ} {S : Ta} {b s : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (hS : TIn P S b s) :
    ∀ (L ws : List ℕ), wsOK P ws = true → RowsIn P b (rowsT P S L (ws.map (wz P))) (rowsR s L (ws.map vW))
  | [], _, _ => trivial
  | m :: L, ws, h => by
    have t := wsOK_take m h
    rw [rowsT, Ta.frc_eq, force_eq, force_eq, rowsR, ← List.map_take, ← List.map_drop, ← List.map_take, ← List.map_drop, pv_ev s _ t.1]
    exact ⟨hS.ev m b0 b1 _, rowsT_in b0 b1 hS L _ t.2⟩

/-- The program's polynomial. -/
noncomputable def eP (L ws : List ℕ) (s t : ℝ) : ℝ := pvR (rowsR s L (ws.map vW)) t

/-- `((m + b)/N - G)·q`, `G` and `q` words. -/
def sTa (N m : ℕ) (G q : ℕ) : Ta := ⟨[((m * 2 ^ 160 - N * wz 160 G) * wz 160 q) / (N * 2 ^ 160 : ℕ), wz 160 q / (N : ℤ)], 2⟩

theorem sTa_in {N m G q : ℕ} (hN : 0 < N) (hG : decodes G (mkRat (wz 160 G) (2 ^ 160)) = true) (hq : decodes q (mkRat (wz 160 q) (2 ^ 160)) = true) {b : ℝ}
    (b0 : 0 ≤ b) (b1 : b ≤ 1) : TIn 160 (sTa N m G q) b (((m + b) / N - vW G) * vW q) := by
  have fl : ∀ (z : ℤ) (d : ℕ), 0 < d → |(z : ℝ) / d - ((z / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := fun z d hd => by
    have d0 : (0 : ℤ) < d := by exact_mod_cast hd
    have d0' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 := Int.emod_nonneg z d0.ne'
    have h2 := (Int.emod_lt_of_pos z d0).le
    rw [Int.emod_def] at h1 h2
    have h1 : (0 : ℝ) ≤ z - d * ((z / (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have h2 : (z : ℝ) - d * ((z / (d : ℤ) : ℤ) : ℝ) ≤ d := by exact_mod_cast h2
    rw [show (z : ℝ) / d - ((z / (d : ℤ) : ℤ) : ℝ) = (z - d * ((z / (d : ℤ) : ℤ) : ℝ)) / d by field_simp, abs_of_nonneg (div_nonneg h1 d0'.le), div_le_one d0']
    exact h2
  have h1 := fl ((m * 2 ^ 160 - N * wz 160 G) * wz 160 q) (N * 2 ^ 160) (by positivity)
  have h2 := fl (wz 160 q) N hN
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [TIn, sTa, vW_eq hG, vW_eq hq]; simp only [ev1]
  generalize ((m * 2 ^ 160 - N * wz 160 G) * wz 160 q) / ((N * 2 ^ 160 : ℕ) : ℤ) = A at *
  generalize wz 160 q / (N : ℤ) = B at *
  push_cast at h1 ⊢
  generalize (wz 160 G : ℝ) = G at *
  generalize (wz 160 q : ℝ) = q at *
  rw [show 2 ^ 160 * (((m + b) / N - G / 2 ^ 160) * (q / 2 ^ 160)) - (A + b * (B + b * 0)) =
    ((m * 2 ^ 160 - N * G) * q / (N * 2 ^ 160) - A) + b * (q / N - B) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg b0]
  have := (mul_le_of_le_one_left (abs_nonneg _) b1).trans h2
  linarith only [this, h1]

/-- `ω ↦ (ω - C)·r` for `ω = (j + a)/c` is `(t₀ + t₁·a)/2^130`, at most `τ`. -/
def tOK (c j C r : ℕ) (t₀ t₁ : ℤ) (τ : ℕ) : Bool :=
  decodes C (mkRat (wz 160 C) (2 ^ 160)) && decodes r (mkRat (wz 160 r) (2 ^ 160)) && decide (t₀ * c * 2 ^ 190 = (j * 2 ^ 160 - c * wz 160 C) * wz 160 r) &&
    decide (t₁ * c * 2 ^ 30 = wz 160 r) && decide (t₀.natAbs + t₁.natAbs ≤ τ * 2 ^ 130)

theorem tOK_in {c j C r : ℕ} {t₀ t₁ : ℤ} {τ : ℕ} (hc : 0 < c) (h : tOK c j C r t₀ t₁ τ = true) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    ((j + a) / c - vW C) * vW r = (t₀ + t₁ * a) / 2 ^ 130 ∧ |((j + a) / c - vW C) * vW r| ≤ τ := by
  simp only [tOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h3 : (t₀ : ℝ) * c * 2 ^ 190 = (j * 2 ^ 160 - c * wz 160 C) * wz 160 r := by exact_mod_cast h3
  have h4 : (t₁ : ℝ) * c * 2 ^ 30 = wz 160 r := by exact_mod_cast h4
  have h5 : ((t₀.natAbs : ℕ) : ℝ) + (t₁.natAbs : ℕ) ≤ τ * 2 ^ 130 := by exact_mod_cast h5
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h5
  have e : ((j + a) / c - vW C) * vW r = (t₀ + t₁ * a) / 2 ^ 130 := by
    rw [vW_eq h1, vW_eq h2]
    generalize (wz 160 C : ℝ) = C at *
    generalize (wz 160 r : ℝ) = r at *
    have e₀ : (t₀ : ℝ) = (j * 2 ^ 160 - c * C) * r / (c * 2 ^ 190) := by rw [eq_div_iff (by positivity)]; linarith only [h3]
    have e₁ : (t₁ : ℝ) = r / (c * 2 ^ 30) := by rw [eq_div_iff (by positivity)]; linarith only [h4]
    rw [e₀, e₁]; field_simp; ring
  refine ⟨e, ?_⟩
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 130), div_le_iff₀ (by positivity)]
  have := abs_add_le (t₀ : ℝ) (t₁ * a)
  rw [abs_mul, abs_of_nonneg a0] at this
  have := mul_le_of_le_one_right (abs_nonneg (t₁ : ℝ)) a1
  linarith only [this, h5, ‹|(t₀ : ℝ) + t₁ * a| ≤ _›]

/-- What a table is on a cell of the form: the grid `c`, `N`, the cell `j`, `m`, the lengths of the rows, the words, and their scales. -/
structure Tab where
  (c N j m : ℕ)
  L : List ℕ
  ws : List ℕ
  (C r G q : ℕ)
  (t₀ t₁ : ℤ)
  τ : ℕ

def Tab.ok (T : Tab) : Bool :=
  Nat.blt 0 T.c && Nat.blt 0 T.N && wsOK 160 T.ws && decodes T.G (mkRat (wz 160 T.G) (2 ^ 160)) && decodes T.q (mkRat (wz 160 T.q) (2 ^ 160)) &&
    tOK T.c T.j T.C T.r T.t₀ T.t₁ T.τ

/-- `1 + E` of the program. -/
noncomputable def Tab.v (T : Tab) (w g : ℝ) : ℝ := 1 + eP T.L T.ws ((g - vW T.G) * vW T.q) ((w - vW T.C) * vW T.r)

/-- `M/2^100 - 1 - E` in units of `2^-100`. -/
def Tab.dif (T : Tab) (M : List (List ℤ)) : List (List ℤ) × ℕ :=
  force (T.ws.map (wz 160)) fun zs => (sTa T.N T.m T.G T.q).frc fun S => frcM (hornM 130 T.t₀ T.t₁ T.τ (rowsT 160 S T.L zs)) fun H e =>
    force2 (adM (smM (2 ^ 60) M) (adM [[-2 ^ 160]] (smM (-1) H))) fun X => (shM 60 X, Nat.add (Nat.add (e / 2 ^ 60) 1) (cnt X))

theorem Tab.dif_in {T : Tab} (h : T.ok = true) (M : List (List ℤ)) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    MIn 100 (T.dif M) a b (ev2 a b M / 2 ^ 100 - T.v ((T.j + a) / T.c) ((T.m + b) / T.N)) := by
  simp only [Tab.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1 : 0 < T.c := by simpa using h1
  have h2 : 0 < T.N := by simpa using h2
  obtain ⟨t1, t2⟩ := tOK_in h1 h6 a0 a1
  have k := hornM_in a0 a1 b0 b1 t1 t2 _ _ (rowsT_in b0 b1 (sTa_in (m := T.m) h2 h4 h5 b0 b1) T.L T.ws h3)
  rw [MIn, Tab.dif, force_eq, Ta.frc_eq, frcM_eq, force2_eq, Tab.v, eP]
  rw [MIn] at k
  generalize pvR _ _ = v at *
  generalize hornM _ _ _ _ _ = H at *
  obtain ⟨H, e⟩ := H
  simp only at k ⊢
  set X := adM (smM (2 ^ 60) M) (adM [[-2 ^ 160]] (smM (-1) H)) with hX
  have c := shM_err 60 a0 a1 b0 b1 X
  have x : ev2 a b X = 2 ^ 60 * ev2 a b M - 2 ^ 160 - ev2 a b H := by
    rw [hX, adM_ev, adM_ev, smM_ev, smM_ev, ev2, ev2, ev1, ev1]; push_cast; ring
  rw [x] at c
  have q : (e : ℝ) ≤ 2 ^ 60 * ((e / 2 ^ 60 : ℕ) : ℝ) + 2 ^ 60 := by
    have := (Nat.lt_div_mul_add (a := e) (b := 2 ^ 60) (by positivity)).le
    rw [mul_comm] at this; exact_mod_cast this
  rw [show Nat.add (Nat.add (e / 2 ^ 60) 1) (cnt X) = e / 2 ^ 60 + 1 + cnt X from rfl]
  have k0 : (0 : ℝ) < 2 ^ 60 := by positivity
  refine le_of_mul_le_mul_left ?_ k0
  rw [← abs_of_pos k0, ← abs_mul, abs_of_pos k0]
  rw [show (2 : ℝ) ^ 60 * (2 ^ 100 * (ev2 a b M / 2 ^ 100 - (1 + v)) - ev2 a b (shM 60 X)) =
    (2 ^ 60 * ev2 a b M - 2 ^ 160 - ev2 a b H - 2 ^ 60 * ev2 a b (shM 60 X)) - (2 ^ 160 * v - ev2 a b H) by ring]
  refine (abs_sub _ _).trans ((add_le_add c k).trans ?_)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  generalize (((e / 2 ^ 60 : ℕ) : ℕ) : ℝ) = f at *
  linarith only [q]

/-- `|D·ω·g| ≤ 5/4·2^-55` for `a` in `[l, h]/2^s`, in boxes at the edges `E`, and `b` in `[l₂, h₂]/2^s`; `n` columns, digits below `2^t`,
`q` powers of `b`. -/
def strOK (T : Tab) (D : List (List ℤ) × ℕ) (s t n q c : ℕ) (E : List ℕ) (l h l₂ h₂ : ℕ) : Bool :=
  frcM D fun D e => Nat.blt 0 (T.m * 2 ^ s + h₂) && forceN (T.c * (5 * 2 ^ 45) * 2 ^ s * T.N / (4 * (T.m * 2 ^ s + h₂))) fun F => Nat.ble ((T.j + 1) * e) F &&
    forceN (F - (T.j + 1) * e) fun K => forceZ (Int.ofNat T.j) fun j => force2 ((adM (smM j D) ([] :: D)).map (padL n)) fun M => packT s t n q c M K l h E l₂ h₂

theorem strOK_in {T : Tab} (ht : T.ok = true) {M : List (List ℤ)} {s t n q c : ℕ} {E : List ℕ} {l h l₂ h₂ : ℕ} (H : strOK T (T.dif M) s t n q c E l h l₂ h₂ = true)
    {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (la : (l : ℝ) ≤ 2 ^ s * a) (ha : 2 ^ s * a ≤ h) (lb : (l₂ : ℝ) ≤ 2 ^ s * b) (hb : 2 ^ s * b ≤ h₂) :
    |ev2 a b M / 2 ^ 100 - T.v ((T.j + a) / T.c) ((T.m + b) / T.N)| * ((T.j + a) / T.c * ((T.m + b) / T.N)) ≤ 5 / 4 / 2 ^ 55 := by
  have k := Tab.dif_in ht M a0 a1 b0 b1
  simp only [Tab.ok, Bool.and_eq_true] at ht
  have h1 : 0 < T.c := by simpa using ht.1.1.1.1.1
  have h2 : 0 < T.N := by simpa using ht.1.1.1.1.2
  have c0 : (0 : ℝ) < T.c := by exact_mod_cast h1
  have N0 : (0 : ℝ) < T.N := by exact_mod_cast h2
  rw [MIn] at k
  simp only [strOK, frcM_eq, forceN_eq, force2_eq, forceZ_eq, Bool.and_eq_true] at H
  generalize ev2 a b M / 2 ^ 100 - T.v ((T.j + a) / T.c) ((T.m + b) / T.N) = v at *
  generalize T.dif M = D at *
  obtain ⟨D, e⟩ := D
  simp only at k H
  have d0 : (0 : ℝ) < 2 ^ s := by positivity
  have h3 : 0 < T.m * 2 ^ s + h₂ := by simpa using H.1
  have h3' : (0 : ℝ) < T.m * 2 ^ s + h₂ := by exact_mod_cast h3
  have h4 := Nat.le_of_ble_eq_true H.2.1
  have t := packT_spec H.2.2 la ha lb hb
  rw [padM_ev, adM_ev, smM_ev, ev2, ev1] at t
  have f : ((T.c * (5 * 2 ^ 45) * 2 ^ s * T.N / (4 * (T.m * 2 ^ s + h₂)) : ℕ) : ℝ) ≤ T.c * (5 * 2 ^ 45) * 2 ^ s * T.N / (4 * (T.m * 2 ^ s + h₂)) := by
    refine Nat.cast_div_le.trans (le_of_eq (by push_cast; norm_num))
  generalize T.c * (5 * 2 ^ 45) * 2 ^ s * T.N / (4 * (T.m * 2 ^ s + h₂)) = F at *
  rw [Nat.cast_sub h4, show ((Int.ofNat T.j : ℤ) : ℝ) = T.j from Int.cast_natCast _, zero_add, ← add_mul] at t
  push_cast at t
  have j0 : (0 : ℝ) ≤ T.j + a := add_nonneg (Nat.cast_nonneg _) a0
  have m0 : (0 : ℝ) ≤ T.m + b := add_nonneg (Nat.cast_nonneg _) b0
  have u1 : (T.j + a) * |2 ^ 100 * v| ≤ F := by
    have s := abs_add_le (2 ^ 100 * v - ev2 a b D) (ev2 a b D)
    rw [sub_add_cancel] at s
    have s := mul_le_mul_of_nonneg_left s j0
    rw [abs_mul, abs_of_nonneg j0] at t
    have p1 := mul_le_mul_of_nonneg_left k j0
    have p2 := mul_le_mul_of_nonneg_right (by linarith only [a1] : (T.j : ℝ) + a ≤ T.j + 1) (Nat.cast_nonneg e)
    linarith only [s, t, p1, p2]
  have u2 := u1.trans f
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100), le_div_iff₀ (by positivity)] at u2
  have u3 : (T.m + b) * 2 ^ s ≤ T.m * 2 ^ s + h₂ := by linarith only [hb]
  have w0 : 0 ≤ (T.j + a) * (2 ^ 100 * |v|) * 4 := by positivity
  have u4 := mul_le_mul_of_nonneg_left u3 w0
  have u5 : (T.j + a) * |v| * (T.m + b) * 2 ^ 55 * 4 ≤ T.c * T.N * 5 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 45 * 2 ^ s)
    linarith only [u4, u2]
  rw [show |v| * ((T.j + a) / T.c * ((T.m + b) / T.N)) = (T.j + a) * |v| * (T.m + b) / (T.c * T.N) by field_simp, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [u5]

/-! ## The strips of a cell -/

/-- The part of the plane where the program uses a table: bounds of `g` and `ω·g` in units of `10^-9`, and what the region gives. -/
structure Dom (g₀ g₁ u₀ u₁ : ℕ) (w g : ℝ) : Prop where
  gl : (g₀ : ℝ) < 10 ^ 9 * g ∨ g₀ = 0
  gh : 10 ^ 9 * g < g₁
  ul : (u₀ : ℝ) < 10 ^ 9 * (w * g) ∨ u₀ = 0
  uh : 10 ^ 9 * (w * g) < u₁
  r₁ : 510 * g ^ 2 < 5 * w + 1
  r₂ : 255 * (g ^ 2 * w ^ 3) < 1

/-- `ω` is above `(j + l/d)/c`. -/
def loS (c N j m d u₀ : ℕ) (b₀ b₁ l : ℕ) : Bool :=
  Nat.ble ((5 * (j * d + l) + c * d) * (N * d) ^ 2) (510 * (m * d + b₀) ^ 2 * (c * d)) || Nat.ble ((j * d + l) * (m * d + b₁) * 10 ^ 9) (u₀ * (c * d) * (N * d))

/-- `ω` is below `(j + h/d)/c`. -/
def hiS (c N j m d u₁ : ℕ) (b₀ h : ℕ) : Bool :=
  Nat.ble ((c * d) ^ 3 * (N * d) ^ 2) (255 * (m * d + b₀) ^ 2 * (j * d + h) ^ 3) || Nat.ble (u₁ * (c * d) * (N * d)) ((j * d + h) * (m * d + b₀) * 10 ^ 9)

theorem loS_ok {c N j m d g₀ g₁ u₀ u₁ b₀ b₁ l : ℕ} (hc : 0 < c * d) (hN : 0 < N * d) (h : loS c N j m d u₀ b₀ b₁ l = true) {w g : ℝ} (w0 : 0 < w) (g0 : 0 < g) (D : Dom g₀ g₁ u₀ u₁ w g)
    (h0 : (m * d + b₀ : ℝ) ≤ N * d * g) (h1 : N * d * g ≤ m * d + b₁) : (j * d + l : ℝ) < c * d * w := by
  have hc : (0 : ℝ) < c * d := by exact_mod_cast hc
  have hN : (0 : ℝ) < N * d := by exact_mod_cast hN
  rw [loS, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  rcases h with h | h
  · have h : ((5 * (j * d + l) + c * d) * (N * d) ^ 2 : ℝ) ≤ 510 * (m * d + b₀) ^ 2 * (c * d) := by exact_mod_cast h
    have a := pow_le_pow_left₀ (by positivity) h0 2
    have b := mul_le_mul_of_nonneg_right a hc.le
    have c' := mul_lt_mul_of_pos_right D.r₁ (by positivity : (0 : ℝ) < (N * d) ^ 2 * (c * d))
    have : (5 * (j * d + l) + c * d : ℝ) * (N * d) ^ 2 < (5 * (c * d * w) + c * d) * (N * d) ^ 2 := by
      linarith only [h, b, c']
    have := lt_of_mul_lt_mul_right this (by positivity)
    linarith only [this]
  · have h : ((j * d + l) * (m * d + b₁) * 10 ^ 9 : ℝ) ≤ u₀ * (c * d) * (N * d) := by exact_mod_cast h
    have u : (0 : ℝ) < 10 ^ 9 * (w * g) := by positivity
    have q0 : (0 : ℝ) < N * d * g := by positivity
    by_contra e
    have e := not_lt.1 e
    have p1 := mul_le_mul e h1 q0.le (by positivity)
    rcases D.ul with k | k
    · have p2 := mul_lt_mul_of_pos_right k (mul_pos hc hN)
      linarith only [p1, p2, h]
    · rw [k, Nat.cast_zero, zero_mul, zero_mul] at h
      have := mul_pos u (mul_pos hc hN)
      linarith only [p1, h, this]

theorem hiS_ok {c N j m d g₀ g₁ u₀ u₁ b₀ h : ℕ} (hc : 0 < c * d) (hN : 0 < N * d) (H : hiS c N j m d u₁ b₀ h = true) {w g : ℝ} (w0 : 0 < w) (g0 : 0 < g) (D : Dom g₀ g₁ u₀ u₁ w g)
    (h0 : (m * d + b₀ : ℝ) ≤ N * d * g) : c * d * w < (j * d + h : ℝ) := by
  have hc : (0 : ℝ) < c * d := by exact_mod_cast hc
  have hN : (0 : ℝ) < N * d := by exact_mod_cast hN
  rw [hiS, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at H
  by_contra e
  have e := not_lt.1 e
  rcases H with H | H
  · have H : ((c * d) ^ 3 * (N * d) ^ 2 : ℝ) ≤ 255 * (m * d + b₀) ^ 2 * (j * d + h) ^ 3 := by exact_mod_cast H
    have a := pow_le_pow_left₀ (by positivity) h0 2
    have b := pow_le_pow_left₀ (by positivity) e 3
    have p := mul_le_mul a b (by positivity) (by positivity)
    have q := mul_lt_mul_of_pos_right D.r₂ (by positivity : (0 : ℝ) < (c * d) ^ 3 * (N * d) ^ 2)
    have r : 255 * (g ^ 2 * w ^ 3) * ((c * d) ^ 3 * (N * d) ^ 2) = 255 * ((N * d * g) ^ 2 * (c * d * w) ^ 3) := by ring
    rw [r] at q
    linarith only [p, q, H]
  · have H : (u₁ * (c * d) * (N * d) : ℝ) ≤ (j * d + h) * (m * d + b₀) * 10 ^ 9 := by exact_mod_cast H
    have p := mul_le_mul e h0 (by positivity) (by positivity)
    have q := mul_lt_mul_of_pos_right D.uh (mul_pos hc hN)
    have r : 10 ^ 9 * (w * g) * (c * d * (N * d)) = 10 ^ 9 * (c * d * w * (N * d * g)) := by ring
    rw [r] at q
    linarith only [p, q, H]

/-- The strips `[b₀, b₁]/d` of a chain, each with the bounds `l`, `h` of `a`, up to `d` or a point above `g₁`; a strip with `h ≤ l` holds no point. -/
def covS (c N j m d g₁ u₀ u₁ : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | b₀, [] => Nat.beq b₀ d || Nat.ble (g₁ * (N * d)) ((m * d + b₀) * 10 ^ 9)
  | b₀, (b₁, l, h) :: S => (Nat.beq l 0 || loS c N j m d u₀ b₀ b₁ l) && (Nat.beq h d || hiS c N j m d u₁ b₀ h) && (Nat.blt 0 l || Nat.blt h d || Nat.blt l h) &&
      covS c N j m d g₁ u₀ u₁ b₁ S

/-- The strips with their lower ends. -/
def strips : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | _, [] => []
  | b₀, (b₁, l, h) :: S => (b₀, b₁, l, h) :: strips b₁ S

theorem cover {c N j m d g₀ g₁ u₀ u₁ : ℕ} (hc : 0 < c * d) (hN : 0 < N * d) {w g : ℝ} (w0 : 0 < w) (g0 : 0 < g) (D : Dom g₀ g₁ u₀ u₁ w g)
    (a0 : (j * d : ℝ) ≤ c * d * w) (a1 : c * d * w ≤ j * d + d) (b1 : N * d * g ≤ m * d + d) : ∀ (S : List (ℕ × ℕ × ℕ)) (b₀ : ℕ),
      covS c N j m d g₁ u₀ u₁ b₀ S = true → (m * d + b₀ : ℝ) ≤ N * d * g → (S = [] → b₀ = d → (m * d + b₀ : ℝ) < N * d * g) →
        ∃ s ∈ strips b₀ S, s.2.2.1 < s.2.2.2 ∧ (m * d + s.1 : ℝ) ≤ N * d * g ∧
          N * d * g ≤ m * d + s.2.1 ∧ (j * d + s.2.2.1 : ℝ) ≤ c * d * w ∧ c * d * w ≤ j * d + s.2.2.2
  | [], b₀, H, h, h' => by
    rw [covS, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at H
    rcases H with H | H
    · have := h' rfl H
      subst H; exact absurd b1 (not_le.2 this)
    · have H : (g₁ * (N * d) : ℝ) ≤ (m * d + b₀) * 10 ^ 9 := by exact_mod_cast H
      have p := mul_lt_mul_of_pos_right D.gh (by exact_mod_cast hN : (0 : ℝ) < N * d)
      exact absurd h (not_le.2 (by linarith only [H, p]))
  | (b₁, l, h) :: S, b₀, H, h0, _ => by
    simp only [covS, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at H
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
    rcases le_or_gt (N * d * g) (m * d + b₁) with k | k
    · refine ⟨(b₀, b₁, l, h), List.mem_cons_self, ?_⟩
      have hl : (j * d + l : ℝ) ≤ c * d * w ∧ (0 < l → (j * d + l : ℝ) < c * d * w) := by
        rcases h1 with e | e
        · subst e; exact ⟨by push_cast; linarith only [a0], fun e => absurd e (lt_irrefl _)⟩
        · have := loS_ok hc hN e w0 g0 D h0 k
          exact ⟨this.le, fun _ => this⟩
      have hh : (c * d * w : ℝ) ≤ j * d + h ∧ (h < d → (c * d * w : ℝ) < j * d + h) := by
        rcases h2 with e | e
        · subst e; exact ⟨a1, fun e => absurd e (lt_irrefl _)⟩
        · have := hiS_ok hc hN e w0 g0 D h0
          exact ⟨this.le, fun _ => this⟩
      refine ⟨?_, h0, k, hl.1, hh.1⟩
      have q : (l : ℝ) < h ∨ l < h := by
        rcases h3 with (e | e) | e
        · left; have := hl.2 (by simpa using e); linarith only [this, hh.1]
        · left; have := hh.2 (by simpa using e); linarith only [this, hl.1]
        · right; simpa using e
      rcases q with q | q
      · exact_mod_cast q
      · exact q
    · obtain ⟨s, hs, r⟩ := cover hc hN w0 g0 D a0 a1 b1 S b₁ h4 k.le fun _ _ => k
      exact ⟨s, List.mem_cons_of_mem _ hs, r⟩

/-- Every strip that holds a point is checked. -/
def AllS (P : ℕ → ℕ → ℕ → ℕ → Prop) : ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | b₀, (b₁, l, h) :: S => (l < h → P b₀ b₁ l h) ∧ AllS P b₁ S

private theorem allS_mem {P : ℕ → ℕ → ℕ → ℕ → Prop} : ∀ (S : List (ℕ × ℕ × ℕ)) (b₀ : ℕ), AllS P b₀ S → ∀ s ∈ strips b₀ S, s.2.2.1 < s.2.2.2 → P s.1 s.2.1 s.2.2.1 s.2.2.2
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (_, _, _) :: S, _, H, s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact H.1
    · exact allS_mem S _ H.2 s h

/-- The strip `s` of the table `T` against `M`, on the grid `2^-11`. -/
def StrP (T : Tab) (M : List (List ℤ)) (b₀ b₁ l h : ℕ) : Prop := ∃ (t n q c : ℕ) (E : List ℕ), strOK T (T.dif M) 11 t n q c E l h b₀ b₁ = true

/-- The strips cover the part of the cell where the program uses the table. -/
def covOK (T : Tab) (g₀ g₁ u₀ u₁ b₀ : ℕ) (S : List (ℕ × ℕ × ℕ)) : Bool :=
  T.ok && (Nat.beq b₀ 0 || Nat.ble ((T.m * 2 ^ 11 + b₀) * 10 ^ 9) (g₀ * (T.N * 2 ^ 11))) && covS T.c T.N T.j T.m (2 ^ 11) g₁ u₀ u₁ b₀ S

/-- **The table against the form on a cell.** -/
theorem fit_le {T : Tab} {M : List (List ℤ)} {g₀ g₁ u₀ u₁ b₀ : ℕ} {S : List (ℕ × ℕ × ℕ)} (H : covOK T g₀ g₁ u₀ u₁ b₀ S = true) (A : AllS (StrP T M) b₀ S)
    {w g : ℝ} (w0 : 0 < w) (g0 : 0 < g) (D : Dom g₀ g₁ u₀ u₁ w g) (a0 : (T.j : ℝ) ≤ T.c * w) (a1 : T.c * w ≤ T.j + 1) (b0 : (T.m : ℝ) ≤ T.N * g)
    (b1 : T.N * g ≤ T.m + 1) : |ev2 (T.c * w - T.j) (T.N * g - T.m) M / 2 ^ 100 - T.v w g| * (w * g) ≤ 5 / 4 / 2 ^ 55 := by
  simp only [covOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at H
  obtain ⟨⟨ht, hs⟩, H⟩ := H
  have ht' := ht
  simp only [Tab.ok, Bool.and_eq_true] at ht'
  have h1 : 0 < T.c := by simpa using ht'.1.1.1.1.1
  have h2 : 0 < T.N := by simpa using ht'.1.1.1.1.2
  have c0 : (0 : ℝ) < T.c := by exact_mod_cast h1
  have N0 : (0 : ℝ) < T.N := by exact_mod_cast h2
  have hs' : (T.m * 2 ^ 11 + b₀ : ℝ) ≤ T.N * 2 ^ 11 * g ∧ (b₀ = 2 ^ 11 → (T.m * 2 ^ 11 + b₀ : ℝ) < T.N * 2 ^ 11 * g) := by
    rcases hs with e | e
    · subst e; exact ⟨by push_cast; linarith only [b0], fun e => absurd e (by norm_num)⟩
    · have e : ((T.m * 2 ^ 11 + b₀) * 10 ^ 9 : ℝ) ≤ g₀ * (T.N * 2 ^ 11) := by exact_mod_cast (Nat.le_of_ble_eq_true e)
      rcases D.gl with k | k
      · have := mul_lt_mul_of_pos_right k (by positivity : (0 : ℝ) < T.N * 2 ^ 11)
        have : (T.m * 2 ^ 11 + b₀ : ℝ) < T.N * 2 ^ 11 * g := by linarith only [this, e]
        exact ⟨this.le, fun _ => this⟩
      · rw [k, Nat.cast_zero, zero_mul] at e
        have z : (0 : ℝ) ≤ T.m * 2 ^ 11 + b₀ := by positivity
        have p : (0 : ℝ) < T.N * 2 ^ 11 * g := by positivity
        have : (T.m * 2 ^ 11 + b₀ : ℝ) < T.N * 2 ^ 11 * g := by linarith only [e, p]
        exact ⟨this.le, fun _ => this⟩
  obtain ⟨s, m, e1, e2, e3, e4, e5⟩ := cover (d := 2 ^ 11) (by positivity) (by positivity) w0 g0 D (by push_cast; linarith only [a0]) (by push_cast; linarith only [a1])
    (by push_cast; linarith only [b1]) S b₀ H (by push_cast; linarith only [hs'.1]) fun _ e => by push_cast; linarith only [hs'.2 e]
  obtain ⟨t, n, q, c, E, X⟩ := allS_mem S b₀ A s m e1
  push_cast at e2 e3 e4 e5
  have r := strOK_in ht X (a := T.c * w - T.j) (b := T.N * g - T.m) (by linarith only [a0]) (by linarith only [a1]) (by linarith only [b0]) (by linarith only [b1])
    (by linarith only [e4]) (by linarith only [e5]) (by linarith only [e2]) (by linarith only [e3])
  rwa [show ((T.j : ℝ) + (T.c * w - T.j)) / T.c = w by field_simp; ring, show ((T.m : ℝ) + (T.N * g - T.m)) / T.N = g by field_simp; ring] at r

end Mathri.Special.BesselN.F64.ExpFit
