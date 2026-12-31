/-
A quotient `y = E·p(t)/a`, `t = K/a - C`, in any rounding mode, on a binary32 `a` (`za` its binary64),
for a binary64 `E` close to a real `X`: the kernel of `shi` for large `a`, where `X = e^a`. `far_err`:
`y` is within `2^-44·X/a` of `X·p(K/a - C)/a`.
-/
module

public import Mathri.Erf.F32.Poly
public import Mathri.Exp10m1.HornerFma
public import Mathri.Erfc.F32.ExpFma
public import Mathri.Special.Erfcx.F32.Asym
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.Grid
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv decodes_dq)
open Mathri.Special.Erfcx (pvL)

set_option exponentiation.threshold 2000

/-! ## With FMA or without -/

/-- Horner's scheme, with one FMA per step (`fm`) or without. -/
def hornC (fm : Bool) (m : Mode) (r : Binary64) (ws : List Nat) : Binary64 :=
  if fm then Exp10m1.hornerFM m r ws else hornerM m r ws

def hornCIR (fm : Bool) {Γ : List Ty} (r : Exp Γ .f64) (ws : List Nat) : Exp Γ .f64 :=
  if fm then Exp10m1.hornerFIR r ws else hornerIR r ws

theorem hornCIR_evalM (fm : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (ρ : Env Γ) (ws : List Nat) :
    (hornCIR fm r ws).evalM m pool ρ = hornC fm m (r.evalM m pool ρ) ws := by
  cases fm
  · exact hornerIR_evalM m pool r ρ ws
  · exact Exp10m1.hornerFIR_evalM m pool r ρ ws

theorem hornC_HornerErr (fm : Bool) : Erf.HornerErr (hornC fm) := by
  cases fm
  · exact Erf.hornerM_HornerErr
  · intro m R hR hR2 r hr hrR ws cs hw hb hne
    exact Exp10m1.hornerFM_err m hR hR2 hr hrR hw hb hne

/-- `e^x`, the last step one FMA (`fm`) or not. -/
noncomputable def expC (fm : Bool) (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if fm then Erfc.expEF T m x else Exp.expE T m x

def expCIR (fm : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  if fm then Erfc.expEFIR T else Exp.expEIR T

theorem expCIR_evalM (fm : Bool) (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64))
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (expCIR fm T).evalM m pool (.cons x ρ) = expC fm T m x := by
  cases fm
  · exact Exp.expEIR_evalM m pool T x ρ
  · exact Erfc.expEFIR_evalM m pool T x ρ

theorem expC_spec (fm : Bool) {T : List (BitVec 64)} (htab : Exp2.anyTabOK T = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 (expC fm T m x) ∧ |val (expC fm T m x) - Real.exp (val x)| ≤
      5 / 2 ^ 54 * Real.exp (val x) ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
  cases fm
  · exact Exp.expE_spec htab m hx hxa
  · exact Erfc.expEF_spec htab m hx hxa

/-! ## The quotient -/

/-- The model, on `za` and `E`. -/
def farM (m : Mode) (K C : Nat) (P : List Nat) (za E : Binary64) : Binary64 :=
  div64M m (mul64M m E (hornerM m (sub64M m (div64M m (f64w K) za) (f64w C)) P)) za

/-- The program, on `[E, za, …]`. -/
def farIR (K C : Nat) (P : List Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "" (.sub64 (.div64 (.f64 K) (v# 1)) (.f64 C)) <|
  .div64 (.mul64 (v# 1) (hornerIR (v# 0) P)) (v# 2)

theorem farIR_evalM (m : Mode) (pool : Nat → Binary32) (K C : Nat) (P : List Nat) {Γ : List Ty}
    (E za : Binary64) (ρ : Env Γ) :
    (farIR K C P (Γ := Γ)).evalM m pool (.cons E (.cons za ρ)) = farM m K C P za E := by
  simp only [farIR, farM, Exp.evalM, Env.get, hornerIR_evalM, f64w]

/-- `farM` with the Horner scheme of `fm`. -/
def farCM (fm : Bool) (m : Mode) (K C : Nat) (P : List Nat) (za E : Binary64) : Binary64 :=
  div64M m (mul64M m E (hornC fm m (sub64M m (div64M m (f64w K) za) (f64w C)) P)) za

def farCIR (fm : Bool) (K C : Nat) (P : List Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "" (.sub64 (.div64 (.f64 K) (v# 1)) (.f64 C)) <|
  .div64 (.mul64 (v# 1) (hornCIR fm (v# 0) P)) (v# 2)

theorem farCIR_evalM (fm : Bool) (m : Mode) (pool : Nat → Binary32) (K C : Nat) (P : List Nat)
    {Γ : List Ty} (E za : Binary64) (ρ : Env Γ) :
    (farCIR fm K C P (Γ := Γ)).evalM m pool (.cons E (.cons za ρ)) = farCM fm m K C P za E := by
  simp only [farCIR, farCM, Exp.evalM, Env.get, hornCIR_evalM, f64w]

/-- What the constants of the kernel satisfy. -/
def farOK (K C : Nat) (P : List Nat) : Bool :=
  isFinW K && isFinW C && decide (0 < dq K) && decide (dq K ≤ 64) && decide (|dq C| ≤ 1) &&
    decide (1 / 1024 ≤ dq K) &&
    P.all isFinW && decide (P ≠ []) && (P.map dq).all (fun q => decide (|q| ≤ 8)) &&
    decide (hornerE (1 / 2) (P.map dq) ≤ 1 / 2 ^ 48) && decide (pvL (1 / 2) (P.map dq) ≤ 4) &&
    decide (pabs (P.map dq) (1 / 2) ≤ 2)

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]

private theorem hη : 2 * η ≤ 1 / 2 ^ 700 := by norm_num [η]

/-- The errors put together, on reals. -/
private theorem far_real {X E S G z y a : ℝ} (ha : 0 < a) (hX : 0 < X) (hXa : 1 / 2 ^ 600 ≤ X / a)
    (hXl : 1 / 2 ^ 600 ≤ X)
    (hE : |E - X| ≤ 5 / 2 ^ 54 * X) (hS : |S - G| ≤ 1 / 2 ^ 46) (hG : |G| ≤ 2)
    (hz : |z - E * S| ≤ 2 * u * |E * S| + 2 * η) (hy : |y - z / a| ≤ 2 * u * |z / a| + 2 * η) :
    |y - X * G / a| ≤ 1 / 2 ^ 44 * (X / a) := by
  rw [hu] at hz hy
  have hS3 : |S| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub S G
    have hs : (1 : ℝ) / 2 ^ 46 ≤ 1 := by norm_num
    linarith only [this, hS, hG, hs]
  have h1 : |(E - X) * S| ≤ 5 / 2 ^ 54 * X * 3 := by
    rw [abs_mul]; exact mul_le_mul hE hS3 (abs_nonneg _) (by positivity)
  have h2 : |X * (S - G)| ≤ X * (1 / 2 ^ 46) := by
    rw [abs_mul, abs_of_pos hX]; exact mul_le_mul_of_nonneg_left hS hX.le
  have h3 : |E * S - X * G| ≤ 5 / 2 ^ 54 * X * 3 + X * (1 / 2 ^ 46) := by
    have := abs_add_le ((E - X) * S) (X * (S - G))
    rw [show (E - X) * S + X * (S - G) = E * S - X * G by ring] at this
    linarith only [this, h1, h2]
  have h4 : |X * G| ≤ 2 * X := by
    rw [abs_mul, abs_of_pos hX, mul_comm 2]; exact mul_le_mul_of_nonneg_left hG hX.le
  have h5 : |E * S| ≤ 3 * X := by
    have := abs_sub_abs_le_abs_sub (E * S) (X * G)
    linarith only [this, h3, h4, hX]
  have hη1 : 2 * η ≤ 1 / 2 ^ 100 * X := by
    have : (1 : ℝ) / 2 ^ 700 = 1 / 2 ^ 100 * (1 / 2 ^ 600) := by norm_num
    linarith only [this, hXl, hη]
  have hη2 : 2 * η ≤ 1 / 2 ^ 100 * (X / a) := by
    have : (1 : ℝ) / 2 ^ 700 = 1 / 2 ^ 100 * (1 / 2 ^ 600) := by norm_num
    linarith only [this, hXa, hη]
  have h6 : |z - X * G| ≤ 5 / 2 ^ 48 * X := by
    have := abs_sub_le z (E * S) (X * G)
    linarith only [this, hz, h5, h3, hη1, hX]
  have h7 : |z| ≤ 3 * X := by
    have := abs_sub_abs_le_abs_sub z (X * G)
    linarith only [this, h6, h4, hX]
  have h8 : |z / a - X * G / a| ≤ 5 / 2 ^ 48 * (X / a) := by
    rw [← sub_div, abs_div, abs_of_pos ha, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h6 ha.le
  have h9 : |z / a| ≤ 3 * (X / a) := by
    rw [abs_div, abs_of_pos ha, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h7 ha.le
  have h10 := abs_sub_le y (z / a) (X * G / a)
  have hXa0 : 0 < X / a := div_pos hX ha
  linarith only [h10, hy, h9, h8, hη2, hXa0]

/-- **The quotient**, with either Horner scheme. -/
theorem far_errC (fm : Bool) {K C : Nat} {P : List Nat} (hok : farOK K C P = true) (m : Mode) {a : Binary32}
    (ha : F32.Fin32 a) (h1 : 1 ≤ F32.val a) (h2 : F32.val a ≤ 1024) {E : Binary64} (hE : Fin64 E)
    {X : ℝ} (hX1 : 1 / 2 ^ 500 ≤ X) (hX2 : X ≤ 2 ^ 500) (hEX : |val E - X| ≤ 5 / 2 ^ 54 * X)
    (ht : |(dq K : ℝ) / F32.val a - dq C| ≤ 15 / 32) :
    Fin64 (farCM fm m K C P (extM m a) E) ∧
      |val (farCM fm m K C P (extM m a) E) -
        X * pv (P.map dq) ((dq K : ℝ) / F32.val a - dq C) / F32.val a| ≤
        1 / 2 ^ 44 * (X / F32.val a) := by
  simp only [farOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kf, cf⟩, k0⟩, k1⟩, c1⟩, k2⟩, pf⟩, pne⟩, p8⟩, pE⟩, pL⟩, pA⟩ := hok
  obtain ⟨zf, zv⟩ := extM_spec m ha
  obtain ⟨Kf, Kv⟩ := of_decodes (decodes_dq kf)
  obtain ⟨Cf, Cv⟩ := of_decodes (decodes_dq cf)
  change Fin64 (f64w K) at Kf
  change val (f64w K) = _ at Kv
  change Fin64 (f64w C) at Cf
  change val (f64w C) = _ at Cv
  set b := F32.val a
  have hb0 : 0 < b := by linarith only [h1]
  have k0' : (0 : ℝ) < dq K := by exact_mod_cast k0
  have k1' : (dq K : ℝ) ≤ 64 := by exact_mod_cast k1
  have c1' : |(dq C : ℝ)| ≤ 1 := by exact_mod_cast c1
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have hq0 : 0 < (dq K : ℝ) / b := div_pos k0' hb0
  have hq1 : (dq K : ℝ) / b ≤ 64 := (div_le_self k0'.le h1).trans k1'
  have hq2 : (dq K : ℝ) / b ≤ 2 := by
    have := (abs_le.1 ht).2; have := (abs_le.1 c1').2
    linarith only [(abs_le.1 ht).2, (abs_le.1 c1').2]
  have hη' : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  -- w = K/a
  obtain ⟨wf, we⟩ := divM_err (m := m) Kf zf (by rw [zv]; exact hb0.ne')
    (by rw [Kv, zv, abs_of_pos hq0, h1023]; exact hq1.trans (by norm_num))
  rw [Kv, zv, abs_of_pos hq0, hu] at we
  set w := ExecFloat.Binary.div (f64w K) (extM m a) m
  have we' : |val w - dq K / b| ≤ 5 / 2 ^ 53 := by linarith only [we, hq2, hη']
  have hd1 : |val w - dq C - (dq K / b - dq C)| ≤ 5 / 2 ^ 53 := by
    rw [sub_sub_sub_cancel_right]; exact we'
  have hd2 : |val w - dq C| ≤ 31 / 64 := by
    have := abs_sub_abs_le_abs_sub (val w - dq C) (dq K / b - dq C)
    have hs : (5 : ℝ) / 2 ^ 53 ≤ 1 / 64 := by norm_num
    linarith only [this, hd1, ht, hs]
  -- t = w - C
  obtain ⟨tf, te⟩ := subM_err (m := m) wf Cf
    (by rw [Cv, h1023]; exact hd2.trans (by norm_num))
  rw [Cv, hu] at te
  set t := ExecFloat.Binary.sub w (f64w C) m
  have te' : |val t - (dq K / b - dq C)| ≤ 7 / 2 ^ 53 := by
    have := abs_sub_le (val t) (val w - dq C) (dq K / b - dq C)
    linarith only [this, te, hd1, hd2, hη']
  have htR : |val t| ≤ ((1 / 2 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val t) (dq K / b - dq C)
    have hs : (7 : ℝ) / 2 ^ 53 ≤ 1 / 64 := by norm_num
    push_cast; linarith only [this, te', ht, hs]
  have ht' : |(dq K : ℝ) / b - dq C| ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith only [ht]
  -- S
  obtain ⟨Sf, Se⟩ := hornC_HornerErr fm m (R := 1 / 2) (by norm_num) (by norm_num) tf htR
    (forall₂_dq pf) (fun c hc => of_decide_eq_true (List.all_eq_true.1 p8 c hc)) (by simpa using pne)
  rw [hornerR_eq_pv] at Se
  have pE' := (Rat.cast_le (K := ℝ)).2 pE
  have pL' := (Rat.cast_le (K := ℝ)).2 pL
  have pA' := (Rat.cast_le (K := ℝ)).2 pA
  push_cast at pE' pL' pA'
  have hG := abs_pv_le ht' (P.map dq)
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le htR ht' (P.map dq)
  have hL2 := mul_le_mul_of_nonneg_left pL' (abs_nonneg (val t - (dq K / b - dq C)))
  set G := pv (P.map dq) (dq K / b - dq C)
  have hS : |val (hornC fm m t P) - G| ≤ 1 / 2 ^ 46 := by
    have := abs_sub_le (val (hornC fm m t P)) (pv (P.map dq) (val t)) G
    linarith only [this, Se, pE', hL, hL2, te']
  have hG' : |G| ≤ 2 := by linarith only [hG, pA']
  have hSb : |val (hornC fm m t P)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (hornC fm m t P)) G
    have hs : (1 : ℝ) / 2 ^ 46 ≤ 1 := by norm_num
    linarith only [this, hS, hG', hs]
  have hEb : |val E| ≤ 2 * 2 ^ 500 := by
    have := abs_sub_abs_le_abs_sub (val E) X
    rw [abs_of_pos hX0] at this
    linarith only [this, hEX, hX2, hX0]
  have hESb : |val E * val (hornC fm m t P)| ≤ 2 * 2 ^ 500 * 3 := by
    rw [abs_mul]; exact mul_le_mul hEb hSb (abs_nonneg _) (by positivity)
  obtain ⟨yf, ye⟩ := mulM_err (m := m) hE Sf (hESb.trans (by rw [h1023]; norm_num))
  set y := ExecFloat.Binary.mul E (hornC fm m t P) m
  have hyb : |val y| ≤ 2 ^ 510 := by
    have := abs_sub_abs_le_abs_sub (val y) (val E * val (hornC fm m t P))
    rw [hu] at ye
    have h9 : (2 : ℝ) * 2 ^ 500 * 3 * 2 + 1 ≤ 2 ^ 510 := by norm_num
    linarith only [this, ye, hESb, hη', h9]
  have hyb2 : |val y / b| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_div, abs_of_pos hb0, h1023]
    exact (div_le_self (abs_nonneg _) h1).trans (hyb.trans (by norm_num))
  obtain ⟨rf, re⟩ := divM_err (m := m) yf zf (by rw [zv]; exact hb0.ne') (by rw [zv]; exact hyb2)
  rw [zv] at re
  refine ⟨rf, far_real hb0 hX0 ?_ (le_trans (by norm_num) hX1) hEX hS hG' ye re⟩
  calc (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 500 / 1024 := by norm_num
    _ ≤ _ := div_le_div₀ hX0.le hX1 hb0 h2

/-- **The quotient**, without FMA. -/
theorem far_err {K C : Nat} {P : List Nat} (hok : farOK K C P = true) (m : Mode) {a : Binary32}
    (ha : F32.Fin32 a) (h1 : 1 ≤ F32.val a) (h2 : F32.val a ≤ 1024) {E : Binary64} (hE : Fin64 E)
    {X : ℝ} (hX1 : 1 / 2 ^ 500 ≤ X) (hX2 : X ≤ 2 ^ 500) (hEX : |val E - X| ≤ 5 / 2 ^ 54 * X)
    (ht : |(dq K : ℝ) / F32.val a - dq C| ≤ 15 / 32) :
    Fin64 (farM m K C P (extM m a) E) ∧
      |val (farM m K C P (extM m a) E) -
        X * pv (P.map dq) ((dq K : ℝ) / F32.val a - dq C) / F32.val a| ≤
        1 / 2 ^ 44 * (X / F32.val a) :=
  far_errC false hok m ha h1 h2 hE hX1 hX2 hEX ht

end Mathri.Special.Shi
