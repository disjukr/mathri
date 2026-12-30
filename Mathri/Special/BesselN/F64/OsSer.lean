/-
`P` and `Q` of the oscillating region as the program computes them (`osP`, `osQ`), against the polynomials of the form at the exact `u = 1/r` and `g = n²/r³`:
the fits (`Cert.OscF`) and the rounding errors, those of `u` and `g` included (`osPQ_ok`, and `osP_far` for small `u` and `g`).
-/
module

public import Mathri.Special.BesselN.F64.OscFit
public import Mathri.Special.BesselN.F64.Run
import Mathri.Special.BesselN.F64.Cert.OscF
import Mathri.Special.BesselN.F64.ExpArgs
import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselN.F64.OscFit Mathri.Special.BesselN.F64.ExpFit
open Mathri.Special.RiemannZeta (wz)
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- The scaled arguments. -/
def osU (u : Binary64) : Binary64 := (u - word C₀) * word C₁
def osG (g : Binary64) : Binary64 := (g - word C₂) * word C₃
/-- `P - 1` and `Q`. -/
def osP (b : Bool) (u g : Binary64) : Binary64 := triD b LP (tP.ws.map word) (osG g) (osU u)
def osQ (b : Bool) (u g : Binary64) : Binary64 := triD b LQ (tQ.ws.map word) (osG g) (osU u)

/-- `argI` with an absolute error of `2^-150` in the argument. -/
private def arg2 (C r l h m : ℕ) : IV := let a := argI C r l h m; ⟨a.lo, a.hi, a.e + 2 ^ 21⟩

private theorem arg2_ok {C r l h m : ℕ} (H : argOK C r = true) (hr : vW r ≤ 2 ^ 7) (hm : m ≤ 2000) (h1 : h ≤ 10 ^ 5) {z : ℝ} {v : Binary64} (fv : Fin64 v) (z0 : 0 ≤ z)
    (hv : |val v - z| ≤ (m - 1) / 100 / 2 ^ 53 * z + 1 / 2 ^ 150) (lz : (l : ℝ) ≤ 10 ^ 5 * z) (zh : 10 ^ 5 * z ≤ h) :
    (arg2 C r l h m).Good 160 ((v - word C) * word r) ((z - vW C) * vW r) := by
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
  unfold arg2 argI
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
  have hz : |z| ≤ 1 := by rw [abs_of_nonneg z0]; exact z1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmz := mul_le_mul_of_nonneg_right m1' z0
  have b1 : |val v - vW C| ≤ |z - vW C| + (m - 1) / 100 / 2 ^ 53 * z + 1 / 2 ^ 150 := by have := tri2 hv (le_refl |z - vW C|); rw [show val v - z + (z - vW C) = val v - vW C by ring] at this; linarith only [this]
  have z2 : |z - vW C| ≤ 2 := (abs_sub _ _).trans (by linarith only [hz, vC])
  obtain ⟨f1, -, e1⟩ := op_sub fv fC (show |val v - vW C| ≤ _ by linarith only [b1, z2, hmz, z1, big, z0])
  rw [show val (word C) = vW C from rfl] at e1
  have E1 : |val (v - word C) - (z - vW C)| ≤ 1 / 2 ^ 53 * |z - vW C| + (m - 1 + 1 / 2 ^ 20) / 100 / 2 ^ 53 * z + 1 / 2 ^ 149 := by
    have := tri2 e1 hv; rw [show val (v - word C) - (val v - vW C) + (val v - z) = val (v - word C) - (z - vW C) by ring] at this
    linarith only [this, b1, hmz, z0, T]
  have k1 := mul_le_mul_of_nonneg_right E1 R0.le
  have k0 := mul_nonneg z0 R0.le
  have kx := mul_nonneg (abs_nonneg (z - vW C)) R0.le
  have kz := mul_le_mul_of_nonneg_right z2 R0.le
  have kzz := mul_le_mul_of_nonneg_right z1 R0.le
  have kmz := mul_le_mul_of_nonneg_right hmz R0.le
  have E2 : |val (v - word C) * vW r - (z - vW C) * vW r| ≤ (1 / 2 ^ 53 * |z - vW C| + (m - 1 + 1 / 2 ^ 20) / 100 / 2 ^ 53 * z + 1 / 2 ^ 149) * vW r := by
    rw [← sub_mul, abs_mul, abs_of_pos R0]; exact k1
  have B2 : |val (v - word C) * vW r| ≤ |z - vW C| * vW r + (1 / 2 ^ 53 * |z - vW C| + (m - 1 + 1 / 2 ^ 20) / 100 / 2 ^ 53 * z + 1 / 2 ^ 149) * vW r := by
    have := tri2 E2 (le_of_eq (by rw [abs_mul, abs_of_pos R0] : |(z - vW C) * vW r| = _)); rw [sub_add_cancel] at this; linarith only [this]
  obtain ⟨f2, -, e2⟩ := op_mul (b := word r) f1 fr (show |val (v - word C) * vW r| ≤ _ by linarith only [B2, kz, kzz, kmz, hr, k0, big, T, R0])
  rw [show val (word r) = vW r from rfl] at e2
  refine ⟨f2, L, U, ?_⟩
  have F := tri2 e2 E2
  rw [show val ((v - word C) * word r) - val (v - word C) * vW r + (val (v - word C) * vW r - (z - vW C) * vW r) = val ((v - word C) * word r) - (z - vW C) * vW r by ring] at F
  have F' : |val ((v - word C) * word r) - (z - vW C) * vW r| ≤ 1 / 2 ^ 53 * (m / 100 * (z * vW r) + 21 / 10 * (|z - vW C| * vW r)) + 1 / 2 ^ 141 := by
    linarith only [F, B2, kmz, k0, kx, kz, kzz, hr, R0, T]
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
  show _ ≤ (((m * h * (wz 160 r).toNat / 10 ^ 7 + 21 * mg a b / 10) / 2 ^ 53 + 2 + 2 ^ 21 : ℕ) : ℝ)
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

/-- The rounding error on `[0, uh]×[0, gh]` in units of `10^-5` is below `e·2^-20` units. -/
private def serB (b : Bool) (T : Tb) (gh uh e : ℕ) : Bool :=
  (triI b 160 T.L (T.ws.map (wI 160)) (arg2 C₂ C₃ 0 gh 1006) (arg2 C₀ C₁ 0 uh 202)).any fun x => Nat.ble x.e (e * 2 ^ 87)

private theorem ser2 {b : Bool} {T : Tb} {gh uh e : ℕ} (H : serB b T gh uh e = true) (hw : (T.ws.all fun w => decodes w (mkRat (wz 160 w) (2 ^ 160))) = true)
    (h1 : gh ≤ 10 ^ 5) (h2 : uh ≤ 10 ^ 5) {u g : ℝ} {uv gv : Binary64} (fu : Fin64 uv) (fg : Fin64 gv) (u0 : 0 ≤ u) (g0 : 0 ≤ g)
    (eu : |val uv - u| ≤ 201 / 100 / 2 ^ 53 * u + 1 / 2 ^ 150) (eg : |val gv - g| ≤ 1005 / 100 / 2 ^ 53 * g + 1 / 2 ^ 150) (u1 : 10 ^ 5 * u ≤ uh) (g1 : 10 ^ 5 * g ≤ gh) :
    Fin64 (triD b T.L (T.ws.map word) (osG gv) (osU uv)) ∧ |val (triD b T.L (T.ws.map word) (osG gv) (osU uv)) - T.v u g| ≤ e / 2 ^ 20 / 2 ^ 53 := by
  obtain ⟨x, H, he⟩ := (Option.any_eq_true _ _).1 H
  have he := Nat.le_of_ble_eq_true he
  have a1 : argOK C₂ C₃ = true := by decide +kernel
  have a2 : argOK C₀ C₁ = true := by decide +kernel
  have r3 : vW C₃ ≤ 2 ^ 7 := by
    have := (of_decodes (w := C₃) (q := 5839729807275021 / 70368744177664) (by decide +kernel)).2
    rw [vW, this]; norm_num
  have r1 : vW C₁ ≤ 2 ^ 7 := by
    have := (of_decodes (w := C₁) (q := 805134372742151 / 17592186044416) (by decide +kernel)).2
    rw [vW, this]; norm_num
  have G := arg2_ok (m := 1006) (l := 0) a1 r3 (by norm_num) h1 fg g0 (eg.trans (le_of_eq (by norm_num))) (by push_cast; linarith only [g0]) g1
  have U := arg2_ok (m := 202) (l := 0) a2 r1 (by norm_num) h2 fu u0 (eu.trans (le_of_eq (by norm_num))) (by push_cast; linarith only [u0]) u1
  have t := triI_good (by norm_num) H (goodL_words hw) G U
  refine ⟨t.fin, le_of_mul_le_mul_right (t.e.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 160)⟩
  have h2 : (x.e : ℝ) ≤ e * 2 ^ 87 := by exact_mod_cast he
  rw [show (e : ℝ) / 2 ^ 20 / 2 ^ 53 * 2 ^ 160 = e * 2 ^ 87 by ring]
  exact h2

private theorem wP : (tP.ws.all fun w => decodes w (mkRat (wz 160 w) (2 ^ 160))) = true := by decide +kernel
private theorem wQ : (tQ.ws.all fun w => decodes w (mkRat (wz 160 w) (2 ^ 160))) = true := by decide +kernel
private theorem pB (b : Bool) : serB b tP 2401 4369 16600 = true := by cases b <;> decide +kernel
private theorem pF (b : Bool) : serB b tP 2 1 2300 = true := by cases b <;> decide +kernel
private theorem qB (b : Bool) : serB b tQ 2401 4369 139000 = true := by cases b <;> decide +kernel

private theorem fit {T : Tb} {K : ℕ} {u g F : ℝ} (e : ev2 (10000 / 463 * u) (10000 / 254 * g) T.M / 2 ^ 100 = F)
    (h : Near T K (2 ^ 13 * u / 463) (2 ^ 13 * g / 254)) : |T.v u g + T.o - F| ≤ (K : ℝ) / 2 ^ 100 := by
  rw [Near, show 463 * (2 ^ 13 * u / 463) / 2 ^ 13 = u by ring, show 254 * (2 ^ 13 * g / 254) / 2 ^ 13 = g by ring, e] at h
  exact h

section
variable (b : Bool) {u g : ℝ} {uv gv : Binary64} (fu : Fin64 uv) (fg : Fin64 gv) (u0 : 0 ≤ u) (g0 : 0 ≤ g)
  (eu : |val uv - u| ≤ 201 / 100 / 2 ^ 53 * u + 1 / 2 ^ 150) (eg : |val gv - g| ≤ 1005 / 100 / 2 ^ 53 * g + 1 / 2 ^ 150)
include fu fg u0 g0 eu eg

/-- **`P` and `Q`** on the whole region. -/
theorem osPQ_ok (u1 : u ≤ 4369 / 10 ^ 5) (g1 : g ≤ 2401 / 10 ^ 5) :
    (Fin64 (osP b uv gv) ∧ |1 + val (osP b uv gv) - pe 0 Cert.Osc.pO u g| ≤ 162 / 1000 / 2 ^ 53) ∧
      Fin64 (osQ b uv gv) ∧ |val (osQ b uv gv) - pe 0 Cert.Osc.qO u g| ≤ 364 / 100 / 2 ^ 53 := by
  have p := ser2 (pB b) wP (by norm_num) (by norm_num) fu fg u0 g0 eu eg (by push_cast; linarith only [u1]) (by push_cast; linarith only [g1])
  have q := ser2 (qB b) wQ (by norm_num) (by norm_num) fu fg u0 g0 eu eg (by push_cast; linarith only [u1]) (by push_cast; linarith only [g1])
  have a0 : 0 ≤ 2 ^ 13 * u / 463 := by positivity
  have b0 : 0 ≤ 2 ^ 13 * g / 254 := by positivity
  have a1 : 2 ^ 10 * (2 ^ 13 * u / 463) ≤ 792 := by linarith only [u1]
  have b1 : 2 ^ 10 * (2 ^ 13 * g / 254) ≤ 793 := by linarith only [g1]
  have p' := fit (tP_form u g) (Cert.OscF.P a0 a1 b0 b1)
  have q' := fit (tQ_form u g) (Cert.OscF.Q a0 a1 b0 b1)
  rw [show tP.o = 1 from rfl] at p'
  rw [show tQ.o = 0 from rfl] at q'
  refine ⟨⟨p.1, ?_⟩, q.1, ?_⟩
  · have := tri2 p.2 p'
    rw [show ∀ x y z : ℝ, x - y + (y + ((1 : ℤ) : ℝ) - z) = 1 + x - z from fun x y z => by push_cast; ring] at this
    exact this.trans (by norm_num)
  · have := tri2 q.2 q'
    rw [show ∀ x y z : ℝ, x - y + (y + ((0 : ℤ) : ℝ) - z) = x - z from fun x y z => by push_cast; ring] at this
    exact this.trans (by norm_num)

/-- `P` for small `u` and `g`. -/
theorem osP_far (u1 : u ≤ 1 / 2 ^ 20) (g1 : g ≤ 1 / 2 ^ 16) : |1 + val (osP b uv gv) - pe 0 Cert.Osc.pO u g| ≤ 4 / 100 / 2 ^ 53 := by
  have p := ser2 (pF b) wP (by norm_num) (by norm_num) fu fg u0 g0 eu eg (by push_cast; linarith only [u1]) (by push_cast; linarith only [g1])
  have a0 : 0 ≤ 2 ^ 13 * u / 463 := by positivity
  have b0 : 0 ≤ 2 ^ 13 * g / 254 := by positivity
  have p' := fit (tP_form u g) (str_in tP_ok Cert.OscF.p a0 (by push_cast; linarith only [u1]) (by push_cast; linarith only [b0]) (by push_cast; linarith only [g1]) (by norm_num))
  rw [show tP.o = 1 from rfl] at p'
  have := tri2 p.2 p'
  rw [show ∀ x y z : ℝ, x - y + (y + ((1 : ℤ) : ℝ) - z) = 1 + x - z from fun x y z => by push_cast; ring] at this
  exact this.trans (by norm_num)

end

end Mathri.Special.BesselN.F64
