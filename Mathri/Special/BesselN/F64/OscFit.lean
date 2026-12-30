/-
The tables of `serO` against the form `P`, `Q` of the oscillating region (`Cert.Osc.pO`, `qO`), by computation: with `u = 463·a/2^13` and
`g = 254·b/2^13` both are polynomials in `a` and `b`, and `packT` bounds the difference on strips of `b`.
-/
module

public import Mathri.Special.BesselN.F64.Osc
public import Mathri.Special.BesselN.F64.ExpFit
public import Mathri.Special.BesselN.F64.ProgData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64.OscFit

open Mathri.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.ExpFit FloatLib.Floats
open Mathri.Special.RiemannZeta (wz)

set_option exponentiation.threshold 2000

/-! ## The form at `625/512` times the variables -/

/-- `2^(9(k - 1))·p(625/512·y)`, `k` the length. -/
def sc : List ℤ → List ℤ
  | [] => []
  | c :: p => c * 2 ^ (9 * p.length) :: smul 625 (sc p)

def scM : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: M => smul (2 ^ (9 * M.length)) (sc r) :: smM 625 (scM M)

private theorem sc_ev (y : ℝ) : ∀ p : List ℤ, ev1 y (sc p) * 2 ^ 9 = 2 ^ (9 * p.length) * ev1 (625 / 512 * y) p
  | [] => by simp [sc, ev1]
  | c :: p => by
    have ih := sc_ev y p
    rw [sc, ev1, ev1, smL_ev, List.length_cons, Nat.mul_succ, pow_add]
    push_cast
    linear_combination 625 * y * ih

private theorem scM_ev (x y : ℝ) (m : ℕ) : ∀ M : List (List ℤ), (∀ r ∈ M, r.length = m) →
    ev2 x y (scM M) * 2 ^ 18 = 2 ^ (9 * M.length + 9 * m) * ev2 (625 / 512 * x) (625 / 512 * y) M
  | [], _ => by simp [scM, ev2]
  | r :: M, h => by
    have ih := scM_ev x y m M fun r hr => h r (List.mem_cons_of_mem _ hr)
    have k := sc_ev y r
    rw [h r List.mem_cons_self] at k
    rw [scM, ev2, ev2, smL_ev, smM_ev, List.length_cons, Nat.mul_succ]
    rw [show 9 * M.length + 9 + 9 * m = 9 * M.length + 9 * m + 9 by ring, pow_add _ _ 9, pow_add]
    rw [pow_add] at ih
    push_cast
    linear_combination 2 ^ (9 * M.length) * 2 ^ 9 * k + 625 * x * ih

private theorem rowF_one : ∀ (r : List ℤ) (e : ℕ), rowF (fun e => (e : ℤ) ^ 0) e r = r
  | [], _ => rfl
  | c :: r, e => by rw [rowF, rowF_one r, pow_zero, one_mul]

private theorem matF_one : ∀ (M : List (List ℤ)) (e : ℕ), matF (fun e => (e : ℤ) ^ 0) e M = M
  | [], _ => rfl
  | r :: M, e => by rw [matF, rowF_one, matF_one M]

/-! ## The difference -/

/-- What is compared: the lengths of the rows, the words, 1 if the table leaves out the 1 of `P`, and the form. -/
structure Tb where
  L : List ℕ
  ws : List ℕ
  o : ℤ
  M : List (List ℤ)

def C₀ : ℕ := 0x3f965fd8adab9f56
def C₁ : ℕ := 0x4046e21fa2452038
def C₂ : ℕ := 0x3f88adab9f559b3d
def C₃ : ℕ := 0x4054bf340cbf340d

/-- The value of the table. -/
noncomputable def Tb.v (T : Tb) (u g : ℝ) : ℝ := eP T.L T.ws ((g - vW C₂) * vW C₃) ((u - vW C₀) * vW C₁)

/-- `(z·a/2^13 - C)·r` in units of `2^-160`. -/
def ln (z : ℕ) (C r : ℕ) : ℤ × ℤ := (-(wz 160 C * wz 160 r) / 2 ^ 160, z * wz 160 r / 2 ^ 13)

def lnOK (z : ℕ) (C r : ℕ) : Bool :=
  decodes C (mkRat (wz 160 C) (2 ^ 160)) && decodes r (mkRat (wz 160 r) (2 ^ 160)) && decide ((ln z C r).1 * 2 ^ 160 = -(wz 160 C * wz 160 r)) &&
    decide ((ln z C r).2 * 2 ^ 13 = z * wz 160 r)

private theorem ln_eq {z C r : ℕ} (h : lnOK z C r = true) (a : ℝ) : 2 ^ 160 * ((z * a / 2 ^ 13 - vW C) * vW r) = (ln z C r).1 + (ln z C r).2 * a := by
  simp only [lnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h3 : ((ln z C r).1 : ℝ) * 2 ^ 160 = -(wz 160 C * wz 160 r) := by exact_mod_cast h3
  have h4 : ((ln z C r).2 : ℝ) * 2 ^ 13 = z * wz 160 r := by exact_mod_cast h4
  have e3 := (eq_div_iff (by positivity : (2 : ℝ) ^ 160 ≠ 0)).2 h3
  have e4 := (eq_div_iff (by positivity : (2 : ℝ) ^ 13 ≠ 0)).2 h4
  rw [vW_eq h1, vW_eq h2, e3, e4]
  field_simp; ring

private theorem okU : lnOK 463 C₀ C₁ = true := by decide +kernel
private theorem okG : lnOK 254 C₂ C₃ = true := by decide +kernel

/-- Table minus form in units of `2^-100`. -/
def Tb.dif (T : Tb) : List (List ℤ) × ℕ :=
  force (T.ws.map (wz 160)) fun zs => (Ta.mk [(ln 254 C₂ C₃).1, (ln 254 C₂ C₃).2] 0).frc fun S => frcM (hornM 160 (ln 463 C₀ C₁).1 (ln 463 C₀ C₁).2 2 (rowsT 160 S T.L zs)) fun H e =>
    force2 (scM T.M) fun F => force2 (adM (smM (2 ^ 264) H) (adM [[T.o * 2 ^ 424]] (smM (-1) F))) fun X => (shM 324 X, Nat.add (Nat.add (e / 2 ^ 60) 1) (cnt X))

def Tb.ok (T : Tb) : Bool := wsOK 160 T.ws && T.M.all (fun r => Nat.beq r.length 20) && Nat.beq T.M.length 18

private theorem U_le {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) : |(463 * a / 2 ^ 13 - vW C₀) * vW C₁| ≤ 2 := by
  have h := ln_eq okU a
  have e1 : (ln 463 C₀ C₁).1 = -1461501637330902955544259975319032020492550668288 := by decide +kernel
  have e2 : (ln 463 C₀ C₁).2 = 3780410078506060643672893152055122378704293986304 := by decide +kernel
  rw [e1, e2] at h
  push_cast at h
  rw [abs_le]
  constructor <;> linarith only [h, a0, a1]

theorem Tb.dif_in {T : Tb} (h : T.ok = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    MIn 100 T.dif a b (T.v (463 * a / 2 ^ 13) (254 * b / 2 ^ 13) + T.o - ev2 (10000 / 463 * (463 * a / 2 ^ 13)) (10000 / 254 * (254 * b / 2 ^ 13)) T.M / 2 ^ 100) := by
  simp only [Tb.ok, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hU := ln_eq okU a
  have hG := ln_eq okG b
  have k := hornM_in (P := 160) a0 a1 b0 b1 (E := 160) (t := (463 * a / 2 ^ 13 - vW C₀) * vW C₁) (t₀ := (ln 463 C₀ C₁).1) (t₁ := (ln 463 C₀ C₁).2) (τ := 2)
    (by rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast hU) (by exact_mod_cast U_le a0 a1) _ _
    (rowsT_in b0 b1 (S := ⟨[(ln 254 C₂ C₃).1, (ln 254 C₂ C₃).2], 0⟩) (s := (254 * b / 2 ^ 13 - vW C₂) * vW C₃)
      (by rw [TIn]; simp only [ev1]; push_cast at hG ⊢; rw [hG]; simp [mul_comm]) T.L T.ws h1)
  have q := scM_ev a b 20 T.M h2
  rw [h3] at q
  rw [MIn, Tb.dif, force_eq, Ta.frc_eq, frcM_eq, force2_eq, force2_eq, Tb.v, eP]
  rw [MIn] at k
  generalize pvR _ _ = v at *
  generalize hornM _ _ _ _ _ = H at *
  obtain ⟨H, e⟩ := H
  simp only at k ⊢
  set X := adM (smM (2 ^ 264) H) (adM [[T.o * 2 ^ 424]] (smM (-1) (scM T.M))) with hX
  have c := shM_err 324 a0 a1 b0 b1 X
  rw [show 10000 / 463 * (463 * a / 2 ^ 13) = 625 / 512 * a by ring, show 10000 / 254 * (254 * b / 2 ^ 13) = 625 / 512 * b by ring]
  generalize ev2 (625 / 512 * a) (625 / 512 * b) T.M = m at *
  have q : ev2 a b (scM T.M) = 2 ^ 324 * m := by
    norm_num at q ⊢; linarith only [q]
  have x : ev2 a b X = 2 ^ 264 * ev2 a b H + T.o * 2 ^ 424 - 2 ^ 324 * m := by
    rw [hX, adM_ev, adM_ev, smM_ev, smM_ev, q, ev2, ev2, ev1, ev1]; push_cast; ring
  rw [x] at c
  have q : (e : ℝ) ≤ 2 ^ 60 * ((e / 2 ^ 60 : ℕ) : ℝ) + 2 ^ 60 := by
    have := (Nat.lt_div_mul_add (a := e) (b := 2 ^ 60) (by positivity)).le
    rw [mul_comm] at this; exact_mod_cast this
  rw [show Nat.add (Nat.add (e / 2 ^ 60) 1) (cnt X) = e / 2 ^ 60 + 1 + cnt X from rfl]
  have k0 : (0 : ℝ) < 2 ^ 324 := by positivity
  have k1 : (0 : ℝ) < 2 ^ 264 := by positivity
  have k := mul_le_mul_of_nonneg_left k k1.le
  have q := mul_le_mul_of_nonneg_left q k1.le
  refine le_of_mul_le_mul_left ?_ k0
  rw [← abs_of_pos k0, ← abs_mul, abs_of_pos k0]
  rw [← abs_of_pos k1, ← abs_mul, abs_of_pos k1] at k
  rw [show (2 : ℝ) ^ 324 * (2 ^ 100 * (v + T.o - m / 2 ^ 100) - ev2 a b (shM 324 X)) =
    (2 ^ 264 * ev2 a b H + T.o * 2 ^ 424 - 2 ^ 324 * m - 2 ^ 324 * ev2 a b (shM 324 X)) + 2 ^ 264 * (2 ^ 160 * v - ev2 a b H) by ring]
  refine (abs_add_le _ _).trans ((add_le_add c k).trans ?_)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  generalize (((e / 2 ^ 60 : ℕ) : ℕ) : ℝ) = f at *
  rw [show (2 : ℝ) ^ 324 = 2 ^ 264 * 2 ^ 60 by norm_num]
  linarith only [q]

/-- The table is within `K·2^-100` of the form. -/
def Near (T : Tb) (K : ℕ) (a b : ℝ) : Prop :=
  |T.v (463 * a / 2 ^ 13) (254 * b / 2 ^ 13) + T.o - ev2 (10000 / 463 * (463 * a / 2 ^ 13)) (10000 / 254 * (254 * b / 2 ^ 13)) T.M / 2 ^ 100| ≤ (K : ℝ) / 2 ^ 100

/-- The difference is at most `K·2^-100` for `a` up to `h/2^10`, in boxes at the edges `E`, and `b` in `[l₂, h₂]/2^10`; digits below `2^t`. -/
def str (D : List (List ℤ) × ℕ) (t K h : ℕ) (E : List ℕ) (l₂ h₂ : ℕ) : Bool :=
  Nat.ble h 1024 && frcM D fun D e => Nat.ble e K && forceN (K - e) fun K => force2 (D.map (padL 20)) fun M => packT 10 t 20 20 1 M K 0 h E l₂ h₂

theorem str_in {T : Tb} (ht : T.ok = true) {t K h : ℕ} {E : List ℕ} {l₂ h₂ : ℕ} (H : str T.dif t K h E l₂ h₂ = true) {a b : ℝ} (a0 : 0 ≤ a) (a1 : 2 ^ 10 * a ≤ h)
    (b0 : (l₂ : ℝ) ≤ 2 ^ 10 * b) (b1 : 2 ^ 10 * b ≤ h₂) (hh : h₂ ≤ 1024) : Near T K a b := by
  rw [Near]
  have hh : (h₂ : ℝ) ≤ 1024 := by exact_mod_cast hh
  have l0 : (0 : ℝ) ≤ l₂ := Nat.cast_nonneg _
  have ha : (h : ℝ) ≤ 1024 := by rw [str, Bool.and_eq_true, Nat.ble_eq] at H; exact_mod_cast H.1
  have k := Tb.dif_in ht (a := a) (b := b) a0 (by linarith only [a1, ha]) (by linarith only [b0, l0]) (by linarith only [b1, hh])
  rw [MIn] at k
  simp only [str, frcM_eq, forceN_eq, force2_eq, Bool.and_eq_true] at H
  obtain ⟨-, H⟩ := H
  generalize T.v (463 * a / 2 ^ 13) (254 * b / 2 ^ 13) + T.o - ev2 (10000 / 463 * (463 * a / 2 ^ 13)) (10000 / 254 * (254 * b / 2 ^ 13)) T.M / 2 ^ 100 = v at k ⊢
  rcases hD : T.dif with ⟨D, e⟩
  simp only [hD] at k H
  have h4 := Nat.le_of_ble_eq_true H.1
  have t := packT_spec H.2 (a := a) (b := b) (by push_cast; linarith only [a0]) a1 b0 b1
  rw [padM_ev, Nat.cast_sub h4] at t
  have s := abs_add_le (2 ^ 100 * v - ev2 a b D) (ev2 a b D)
  rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity)] at s
  rw [le_div_iff₀ (by positivity)]
  linarith only [s, k, t]

def LP : List ℕ := [13, 12, 12, 11, 10, 10, 9, 8, 7, 7, 6]
def LQ : List ℕ := [12, 11, 11, 10, 9, 8, 8, 7, 6, 6]
def tP : Tb := ⟨LP, (ProgData.OscM.map BitVec.toNat).take 105, 1, OscData.oP⟩
def tQ : Tb := ⟨LQ, (ProgData.OscP.map BitVec.toNat).take 88, 0, OscData.oQ⟩

theorem tP_ok : tP.ok = true := by decide +kernel
theorem tQ_ok : tQ.ok = true := by decide +kernel

theorem tP_form (u g : ℝ) : ev2 (10000 / 463 * u) (10000 / 254 * g) tP.M / 2 ^ 100 = pe 0 Cert.Osc.pO u g := by
  rw [Cert.Osc.pO, polS_pe, matF_one]; push_cast; rfl
theorem tQ_form (u g : ℝ) : ev2 (10000 / 463 * u) (10000 / 254 * g) tQ.M / 2 ^ 100 = pe 0 Cert.Osc.qO u g := by
  rw [Cert.Osc.qO, polS_pe, matF_one]; push_cast; rfl

end Mathri.Special.BesselN.F64.OscFit
