/-
The arguments of the polynomials `ejK` and `eyK` (`Mathri.Special.BesselN.F64.ExpFn`) as intervals: `(z - C)·r` for words `C` and `r`, of a double near the
real number `z` (`argI`), and the error of a series on a box (`serOK`).
-/
module

public import Mathri.Special.BesselN.F64.ExpRel
public import Mathri.Special.BesselN.F64.ExpTab
public import Mathri.Special.BesselN.F64.HorErr
import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpFit

open Mathri.F64 FloatLib.Floats
open Mathri.Special.RiemannZeta (wz)
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- `(z - C)·r` for `l ≤ 10^5·z ≤ h`, the double of `z` within `m/100` units. -/
def argI (C r l h m : ℕ) : IV :=
  let a := (l * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r / (10 ^ 5 * 2 ^ 160)
  let b := (h * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r / (10 ^ 5 * 2 ^ 160) + 1
  ⟨a, b, (m * h * (wz 160 r).toNat / 10 ^ 7 + 21 * mg a b / 10) / 2 ^ 53 + 2⟩

def argOK (C r : ℕ) : Bool :=
  decodes C (mkRat (wz 160 C) (2 ^ 160)) && decodes r (mkRat (wz 160 r) (2 ^ 160)) && decide (0 < wz 160 r) && decide (wz 160 r ≤ 2 ^ 170) && decide (|wz 160 C| ≤ 2 ^ 160)

theorem arg_ok {C r l h m : ℕ} (H : argOK C r = true) (hm : m ≤ 2000) (h1 : h ≤ 10 ^ 5) {z : ℝ} {v : Binary64} (fv : Fin64 v) (z0 : 0 ≤ z) (hv : |val v - z| ≤ (m - 1) / 100 / 2 ^ 53 * z)
    (lz : (l : ℝ) ≤ 10 ^ 5 * z) (zh : 10 ^ 5 * z ≤ h) : (argI C r l h m).Good 160 ((v - word C) * word r) ((z - vW C) * vW r) := by
  simp only [argOK, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨dC, dr⟩, r0⟩, r1⟩, C1⟩ := H
  have eC := vW_eq dC
  have er := vW_eq dr
  have fC : Fin64 (word C) := (of_decodes dC).1
  have fr : Fin64 (word r) := (of_decodes dr).1
  have r0' : (0 : ℝ) < wz 160 r := by exact_mod_cast r0
  have r1' : (wz 160 r : ℝ) ≤ 2 ^ 170 := by exact_mod_cast r1
  have C1' : |(wz 160 C : ℝ)| ≤ 2 ^ 160 := by exact_mod_cast C1
  have h1' : (h : ℝ) ≤ 10 ^ 5 := by exact_mod_cast h1
  have m1' : (m : ℝ) ≤ 2000 := by exact_mod_cast hm
  have z1 : z ≤ 1 := by linarith only [zh, h1']
  have fl : ∀ (a : ℤ), ((a / (10 ^ 5 * 2 ^ 160) : ℤ) : ℝ) * (10 ^ 5 * 2 ^ 160) ≤ a ∧ (a : ℝ) ≤ ((a / (10 ^ 5 * 2 ^ 160) + 1 : ℤ) : ℝ) * (10 ^ 5 * 2 ^ 160) := fun a => by
    have p : (0 : ℤ) < 10 ^ 5 * 2 ^ 160 := by norm_num
    exact ⟨by exact_mod_cast Int.ediv_mul_le a p.ne', by exact_mod_cast (Int.lt_ediv_add_one_mul_self a p).le⟩
  have lo := (fl ((l * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r)).1
  have hi := (fl ((h * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r)).2
  unfold argI
  dsimp only
  set a := (l * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r / (10 ^ 5 * 2 ^ 160)
  set b := (h * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r / (10 ^ 5 * 2 ^ 160) + 1
  push_cast at lo hi
  have X : (z - vW C) * vW r * 2 ^ 160 * (10 ^ 5 * 2 ^ 160) = (10 ^ 5 * z * 2 ^ 160 - 10 ^ 5 * wz 160 C) * wz 160 r := by rw [eC, er]; field_simp
  have q : (0 : ℝ) < 10 ^ 5 * 2 ^ 160 := by norm_num
  have L : (a : ℝ) ≤ (z - vW C) * vW r * 2 ^ 160 := by
    refine le_of_mul_le_mul_right (lo.trans ?_) q
    rw [X]; exact mul_le_mul_of_nonneg_right (by linarith only [lz]) r0'.le
  have U : (z - vW C) * vW r * 2 ^ 160 ≤ b := by
    refine le_of_mul_le_mul_right (le_trans ?_ hi) q
    rw [X]; exact mul_le_mul_of_nonneg_right (by linarith only [zh]) r0'.le
  have Mg : |(z - vW C) * vW r * 2 ^ 160| ≤ ((mg a b : ℕ) : ℝ) := by
    have e1 : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have e2 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [mg, Nat.cast_max, e1, e2]; exact abs_le_max_abs_abs L U
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160)] at Mg
  -- the error
  have T : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ 1000 := by norm_num
  have vC : |vW C| ≤ 1 := by rw [eC, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160), div_le_one₀ (by positivity)]; exact C1'
  have R0 : 0 < vW r := by rw [er]; positivity
  have R1 : vW r ≤ 2 ^ 10 := by rw [er, div_le_iff₀ (by positivity)]; exact r1'.trans (by norm_num)
  have hz : |z| ≤ 1 := by rw [abs_of_nonneg z0]; exact z1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmz := mul_le_mul_of_nonneg_right m1' z0
  have b1 : |val v - vW C| ≤ |z - vW C| + (m - 1) / 100 / 2 ^ 53 * z := by have := tri2 hv (le_refl |z - vW C|); rw [show val v - z + (z - vW C) = val v - vW C by ring] at this; linarith only [this]
  have z2 : |z - vW C| ≤ 2 := (abs_sub _ _).trans (by linarith only [hz, vC])
  obtain ⟨f1, -, e1⟩ := op_sub fv fC (show |val v - vW C| ≤ _ by linarith only [b1, z2, hmz, z1, big, z0])
  rw [show val (word C) = vW C from rfl] at e1
  have E1 : |val (v - word C) - (z - vW C)| ≤ 1 / 2 ^ 53 * |z - vW C| + (m - 1 + 1 / 2 ^ 20) / 100 / 2 ^ 53 * z + 1 / 2 ^ 1000 := by
    have := tri2 e1 hv; rw [show val (v - word C) - (val v - vW C) + (val v - z) = val (v - word C) - (z - vW C) by ring] at this
    linarith only [this, b1, hmz, z0]
  have k1 := mul_le_mul_of_nonneg_right E1 R0.le
  have k0 := mul_nonneg z0 R0.le
  have kx := mul_nonneg (abs_nonneg (z - vW C)) R0.le
  have kz := mul_le_mul_of_nonneg_right z2 R0.le
  have kzz := mul_le_mul_of_nonneg_right z1 R0.le
  have kmz := mul_le_mul_of_nonneg_right hmz R0.le
  have E2 : |val (v - word C) * vW r - (z - vW C) * vW r| ≤ (1 / 2 ^ 53 * |z - vW C| + (m - 1 + 1 / 2 ^ 20) / 100 / 2 ^ 53 * z + 1 / 2 ^ 1000) * vW r := by
    rw [← sub_mul, abs_mul, abs_of_pos R0]; exact k1
  have B2 : |val (v - word C) * vW r| ≤ |z - vW C| * vW r + (1 / 2 ^ 53 * |z - vW C| + (m - 1 + 1 / 2 ^ 20) / 100 / 2 ^ 53 * z + 1 / 2 ^ 1000) * vW r := by
    have := tri2 E2 (le_of_eq (by rw [abs_mul, abs_of_pos R0] : |(z - vW C) * vW r| = _)); rw [sub_add_cancel] at this; linarith only [this]
  obtain ⟨f2, -, e2⟩ := op_mul (b := word r) f1 fr (show |val (v - word C) * vW r| ≤ _ by linarith only [B2, kz, kzz, kmz, R1, k0, big, T, R0])
  rw [show val (word r) = vW r from rfl] at e2
  refine ⟨f2, L, U, ?_⟩
  have F := tri2 e2 E2
  rw [show val ((v - word C) * word r) - val (v - word C) * vW r + (val (v - word C) * vW r - (z - vW C) * vW r) = val ((v - word C) * word r) - (z - vW C) * vW r by ring] at F
  have F' : |val ((v - word C) * word r) - (z - vW C) * vW r| ≤ 1 / 2 ^ 53 * (m / 100 * (z * vW r) + 21 / 10 * (|z - vW C| * vW r)) + 1 / 2 ^ 180 := by
    linarith only [F, B2, kmz, k0, kx, kz, kzz, R1, R0, T]
  -- the integer bound
  have g : ∀ x : ℕ, (x : ℝ) / 2 ^ 53 ≤ ((x / 2 ^ 53 + 1 : ℕ) : ℝ) := fun x => by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (Nat.lt_div_mul_add (a := x) (b := 2 ^ 53) (by norm_num)).le.trans (by rw [Nat.add_mul, one_mul])
  have g1 : ∀ x d : ℕ, 0 < d → (x : ℝ) / d - 1 ≤ ((x / d : ℕ) : ℝ) := fun x d hd => by
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd
    have : (x : ℝ) ≤ ((x / d : ℕ) : ℝ) * d + d := by exact_mod_cast (Nat.lt_div_mul_add (a := x) hd).le
    rw [sub_le_iff_le_add, div_le_iff₀ d0, add_mul, one_mul]; exact this
  have tn : (((wz 160 r).toNat : ℕ) : ℝ) = wz 160 r := by exact_mod_cast Int.toNat_of_nonneg r0.le
  have g2 := g1 (m * h * (wz 160 r).toNat) (10 ^ 7) (by norm_num)
  have g3 := g1 (21 * mg a b) 10 (by norm_num)
  have g4 := g (m * h * (wz 160 r).toNat / 10 ^ 7 + 21 * mg a b / 10)
  show _ ≤ (((m * h * (wz 160 r).toNat / 10 ^ 7 + 21 * mg a b / 10) / 2 ^ 53 + 2 : ℕ) : ℝ)
  generalize m * h * (wz 160 r).toNat / 10 ^ 7 = n1 at *
  generalize 21 * mg a b / 10 = n2 at *
  generalize (n1 + n2) / 2 ^ 53 = n3 at *
  push_cast [tn] at g2 g3 g4 ⊢
  have k3 : z * vW r * 2 ^ 160 = z * wz 160 r := by rw [er]; field_simp
  have k4 : m * (z * vW r) * 2 ^ 160 * 10 ^ 5 ≤ m * h * wz 160 r := by
    rw [mul_assoc (m : ℝ), k3]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zh r0'.le) m0
    linarith only [this]
  have M' : |z - vW C| * vW r * 2 ^ 160 ≤ mg a b := by rwa [abs_mul, abs_of_pos R0] at Mg
  have := mul_le_mul_of_nonneg_right F' (by positivity : (0 : ℝ) ≤ 2 ^ 160)
  linarith only [this, k4, M', g2, g3, g4]

/-- The polynomial of the row `k`. -/
def serV (b y : Bool) (k : ℕ) (g w : Binary64) : Binary64 :=
  triD b (if y then eyL else ejL) ((if y then eyW k else ejW k).map word) ((g - word (scW k 2)) * word (scW k 3)) ((w - word (scW k 0)) * word (scW k 1))

/-- The error of the series on a box is below `e/100` units. -/
def serOK (b y : Bool) (k gl gh wl wh e : ℕ) : Bool :=
  argOK (scW k 2) (scW k 3) && argOK (scW k 0) (scW k 1) && Nat.ble gh (10 ^ 5) && Nat.ble wh (10 ^ 5) &&
    (if y then eyW k else ejW k).all (fun w => decodes w (mkRat (wz 160 w) (2 ^ 160))) &&
    (triI b 160 (if y then eyL else ejL) ((if y then eyW k else ejW k).map (wI 160)) (argI (scW k 2) (scW k 3) gl gh 1006) (argI (scW k 0) (scW k 1) wl wh 503)).any fun r => Nat.ble (100 * r.e) (e * 2 ^ 107)

theorem ser_ok {b y : Bool} {k gl gh wl wh e : ℕ} (H : serOK b y k gl gh wl wh e = true) {g w : ℝ} {gv wv : Binary64} (hg : Rl gv g (1005 / 100)) (hw : Rl wv w (502 / 100))
    (g1 : (gl : ℝ) ≤ 10 ^ 5 * g) (g2 : 10 ^ 5 * g ≤ gh) (w1 : (wl : ℝ) ≤ 10 ^ 5 * w) (w2 : 10 ^ 5 * w ≤ wh) :
    Fin64 (serV b y k gv wv) ∧ |val (serV b y k gv wv) - eP (if y then eyL else ejL) (if y then eyW k else ejW k) ((g - vW (scW k 2)) * vW (scW k 3)) ((w - vW (scW k 0)) * vW (scW k 1))| ≤ e / 100 / 2 ^ 53 := by
  simp only [serOK, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := H
  obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 a6
  have G := arg_ok (m := 1006) a1 (by norm_num) a3 hg.f hg.p.le (hg.e.trans (le_of_eq (by norm_num))) g1 g2
  have W := arg_ok (m := 503) a2 (by norm_num) a4 hw.f hw.p.le (hw.e.trans (le_of_eq (by norm_num))) w1 w2
  have t := triI_good (by norm_num) h1 (goodL_words a5) G W
  refine ⟨t.fin, le_of_mul_le_mul_right (t.e.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 160)⟩
  have h2 : (100 * r.e : ℝ) ≤ e * 2 ^ 107 := by exact_mod_cast Nat.le_of_ble_eq_true h2
  rw [show (e : ℝ) / 100 / 2 ^ 53 * 2 ^ 160 = e * 2 ^ 107 / 100 by ring]
  linarith only [h2]

end Mathri.Special.BesselN.F64.ExpFit
