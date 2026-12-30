/-
The coefficients of the steps in pairs with their errors (`f2a_ok`, `f2t_ok`), for two parameters of at least 8.
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2J
public import Mathri.Special.BetaincReg.F64.Frac2H
import Mathri.Special.BetaincReg.F64.Frac1D
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {r : F2K} {a b x w s σ : ℝ} {m : ℕ}

/-- `n - 1`. -/
theorem f2k1 {k : Binary64} {N : ℕ} (hN : N ≤ 27) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ)) : Fin64 (k - dK 1) ∧ val (k - dK 1) = N := by
  obtain ⟨fo, vo⟩ := dK1
  obtain ⟨⟨f1, v1⟩, -⟩ := int_op (m := ((N + 1 : ℕ) : ℤ)) (j := 1) fk fo (by rw [vk]; norm_cast) (by rw [vo, Int.cast_one])
      (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num)
  exact ⟨f1, by rw [v1]; push_cast; ring⟩

/-- `(a + n - 1)/(a + 2n - 1)`. -/
private theorem e1_ok (β : Bool) (h : F2P c r a b x w s σ m) {k : Binary64} {N : ℕ} (hN : N ≤ 3) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ)) :
    Dw 6 (pDivN β (t2s c.as ((k - dK 1) * c.e)) (t2s c.as ((dK 2 * k - dK 1) * c.e))) ((a + N) / (a + 2 * N + 1)) ∧
      1 / 2 ≤ (a + N) / (a + 2 * N + 1) ∧ (a + N) / (a + 2 * N + 1) ≤ 1 := by
  obtain ⟨sp, -⟩ := h.D.sp
  have a8 := h.D.H.a8
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  obtain ⟨fK, vK⟩ := f2k1 (by omega) fk vk
  obtain ⟨-, ⟨h1, r1⟩, -⟩ := f2ab h (n := N) (by omega) fK vK
  obtain ⟨-, -, h2, r2⟩ := f2ab h (n := N + 1) (by omega) fk vk
  have e : (a + N) * s / ((a + 2 * (N + 1 : ℕ) - 1) * s) = (a + N) / (a + 2 * N + 1) := by push_cast; rw [mul_div_mul_right _ _ sp.ne']; congr 1; ring
  have g1 : 1 / 2 ≤ (a + N) / (a + 2 * N + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have g2 : (a + N) / (a + 2 * N + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have q := (Dw.div β h1 h2 (by norm_num) (by norm_num) le_rfl le_rfl r1 r2 (by rw [e]; exact Rg.of (le_trans (by norm_num) g1) (g2.trans (by norm_num)))).1
  rw [e] at q
  exact ⟨q.mono (by norm_num), g1, g2⟩

theorem Dw.mulD' {p : Pair} {z : Binary64} {X Z k : ℝ} (β : Bool) (hp : Dw k p X) (fz : Fin64 z) (vz : val z = Z) (hk : k ≤ 2 ^ 40) (rX : Rg X) (rY : Rg Z)
    (rXY : Rg (X * Z)) :
    Dw (k + 1) (pMulD β p z) (X * Z) := by
  subst vz; exact (Dw.mulD β hp fz hk rX rY rXY).1

/-- `(a + b)·x·σ` is not small. -/
private theorem xσ_lo (h : F2P c r a b x w s σ m) (N : ℕ) : 1 / 2 ^ 431 ≤ (a + b + N) * x * σ * (s * 2 ^ m) := by
  obtain ⟨-, σp⟩ := h.D.sp
  obtain ⟨-, -, -, f4, -⟩ := h.f
  have x0 := h.D.H.x0
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have t1 : 1 / 2 ^ 230 ≤ (a + b + N) * x * σ := by
    have p := mul_le_mul_of_nonneg_right h.A2 σp.le
    have p2 := h.A5.trans p
    have q : 0 ≤ N * x * σ := by positivity
    have e : (1 : ℝ) / 2 ^ 230 ≤ (a + b) * x * σ := by rw [div_le_iff₀ (by positivity)]; norm_num at p2 ⊢; linarith
    linarith
  exact le_trans (by norm_num) (mul_le_mul t1 f4 (by positivity) (le_trans (by positivity) t1))

/-- `(a + b + n)·x`, scaled. -/
private theorem rx_ok (β : Bool) (h : F2P c r a b x w s σ m) {k : Binary64} {N : ℕ} (hN : N ≤ 3) (fk : Fin64 k) (vk : val k = N) :
    Dw 9 (pMulD β (pAd2 r.rx (pMulD β r.xs (k * c.e))) c.is) ((a + b + N) * x * s * 2 ^ m * σ) ∧ Rg ((a + b + N) * x * s * 2 ^ m * σ) := by
  obtain ⟨sp, σp⟩ := h.D.sp
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.f
  have a8 := h.D.H.a8
  have b8 := h.D.H.b8
  have x0 := h.D.H.x0
  have x1 := h.D.H.x1
  have L0 := h.D.H.L0
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have n3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN
  have f0 : (0 : ℝ) < 2 ^ m := by positivity
  have xf0 : 0 < x * 2 ^ m := mul_pos x0 f0
  have xf1 : x * 2 ^ m ≤ 2 ^ 200 := (mul_le_of_le_one_left f0.le x1.le).trans f2
  have m4 : 2 * m ≤ 400 := by have := h.hm; omega
  obtain ⟨fz, vz⟩ := int_sc (n := (N : ℤ)) (j := 2 * m) fk (by rw [vk]; norm_cast) (by rw [abs_of_nonneg (by positivity)]; omega) h.D.fe (by rw [h.D.ve, h.sm]) m4
  rw [← h.sm, Int.cast_natCast] at vz
  have z0 : 0 ≤ N * s := mul_nonneg n0 sp.le
  have z1 : N * s ≤ 3 := (mul_le_mul n3 h.D.hs.pos.2 sp.le (by norm_num)).trans (by norm_num)
  have p0 : 0 ≤ x * 2 ^ m * (N * s) := mul_nonneg xf0.le z0
  have p1 : x * 2 ^ m * (N * s) ≤ 2 ^ 200 * 3 := mul_le_mul xf1 z1 z0 (by positivity)
  have h1 := Dw.mulA β h.hxs (by norm_num) fz (M := 2 ^ 201) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    (by rw [abs_of_pos xf0]; exact (mul_le_mul_of_nonneg_left xf1 (by norm_num)).trans (by norm_num)) (by rw [vz, abs_of_nonneg z0]; exact z1.trans (by norm_num))
    (by rw [vz, abs_of_nonneg p0]; exact (mul_le_mul_of_nonneg_left p1 (by norm_num)).trans (by norm_num))
  rw [vz, abs_of_nonneg p0] at h1
  -- `(a + b)·x`
  have R0 : 1 / 2 ^ 430 ≤ (a + b) * x * s * 2 ^ m := by
    have t1 : 1 / 2 ^ 229 ≤ (a + b) * x := by rw [div_le_iff₀ (by positivity)]; linarith [h.A2]
    have := mul_le_mul t1 f4 (by positivity) (le_trans (by positivity) t1)
    exact le_trans (by norm_num) (this.trans (le_of_eq (by ring)))
  have R1 : (a + b) * x * s * 2 ^ m ≤ 2 ^ 824 := by
    have t1 : (a + b) * x * s ≤ a * s := mul_le_mul_of_nonneg_right (by unfold f2L at L0; linarith) sp.le
    exact (mul_le_mul (t1.trans h.D.a1) f2 f0.le (by positivity)).trans (by norm_num)
  have e : (a + b) * x * s * 2 ^ m + x * 2 ^ m * (N * s) = (a + b + N) * x * s * 2 ^ m := by ring
  have hr := h.hr
  rw [Dw, abs_of_pos (lt_of_lt_of_le (by positivity) R0)] at hr
  have t := (Da.pos (k := 6) hr h1 (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 430 by positivity]) p0 (by norm_num) (by
    have : (2 : ℝ) ^ 201 / 2 ^ 870 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 430) := by norm_num
    have := mul_le_mul_of_nonneg_left R0 (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
    rw [show (2 + 3 : ℝ) / 2 ^ 100 * (x * 2 ^ m * (N * s)) = 5 * (1 / 2 ^ 100 * (x * 2 ^ m * (N * s))) by ring,
      show (4 : ℝ) / 2 ^ 100 * ((a + b) * x * s * 2 ^ m) = 4 * (1 / 2 ^ 100 * ((a + b) * x * s * 2 ^ m)) by ring,
      show (6 : ℝ) / 2 ^ 100 * ((a + b) * x * s * 2 ^ m + x * 2 ^ m * (N * s)) =
        6 * (1 / 2 ^ 100 * ((a + b) * x * s * 2 ^ m)) + 6 * (1 / 2 ^ 100 * (x * 2 ^ m * (N * s))) by ring]
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity) p0
    linarith) ((add_le_add R1 p1).trans (by norm_num))).1
  rw [e] at t
  have S0 : 1 / 2 ^ 430 ≤ (a + b + N) * x * s * 2 ^ m := by rw [← e]; linarith
  have S1 : (a + b + N) * x * s * 2 ^ m ≤ 2 ^ 826 := by rw [← e]; exact (add_le_add R1 p1).trans (by norm_num)
  have rS : Rg ((a + b + N) * x * s * 2 ^ m) := Rg.of (le_trans (by norm_num) S0) (S1.trans (by norm_num))
  have rσ : Rg σ := Rg.of (le_trans (by norm_num) h.D.s0) (h.D.s1.trans (one_le_pow₀ (by norm_num)))
  have rT : Rg ((a + b + N) * x * s * 2 ^ m * σ) := by
    refine Rg.of ?_ ((mul_le_of_le_one_right (le_trans (by positivity) S0) h.D.s1).trans (S1.trans (by norm_num)))
    have q := xσ_lo h N
    exact le_trans (by norm_num) (q.trans (le_of_eq (by ring)))
  exact ⟨(Dw.mulD' β t h.D.fis h.D.vis (by norm_num) rS rσ rT).mono (by norm_num), rT⟩

/-- **`α_n·σ²` in pairs.** -/
theorem f2a_ok (β : Bool) (h : F2P c r a b x w s σ m) {k : Binary64} {N : ℕ} (hN : N ≤ 3) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ)) {W : Pair}
    (hW : Dw 10 W ((b - (N + 1 : ℕ)) * x * 2 ^ m / (a + 2 * (N + 1 : ℕ) - 1))) :
    Dw 31 (f2a β c r k W) (σ ^ 2 * al a b x (N + 1 : ℕ)) ∧ Rg (σ ^ 2 * al a b x (N + 1 : ℕ)) := by
  obtain ⟨sp, σp⟩ := h.D.sp
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.f
  have a8 := h.D.H.a8
  have b8 := h.D.H.b8
  have x0 := h.D.H.x0
  have L0 := h.D.H.L0
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have n3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN
  have f0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨fK, vK⟩ := f2k1 (by omega) fk vk
  obtain ⟨g1, G0, G1⟩ := e1_ok β h hN fk vk
  obtain ⟨g2, r2⟩ := rx_ok β h hN fK vK
  obtain ⟨w1, w2, w3⟩ := f2w_sz h (n := N + 1) (by omega)
  -- the second factor
  have hWσ : Rg ((b - (N + 1 : ℕ)) * x * 2 ^ m / (a + 2 * (N + 1 : ℕ) - 1) * σ) := by
    refine Rg.of ?_ ((mul_le_of_le_one_right w3.le h.D.s1).trans (w2.trans ((mul_le_mul_of_nonneg_left f2 (by norm_num)).trans (by norm_num))))
    have t2 := h.A3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w1 σp.le) (by positivity))
    have t3 : a * 1 ≤ a * (2 ^ 852 * ((b - (N + 1 : ℕ)) * x * 2 ^ m / (a + 2 * (N + 1 : ℕ) - 1) * σ)) := by
      refine le_trans (by linarith) (t2.trans (le_of_eq ?_))
      rw [show (2 : ℝ) ^ 852 = 2 ^ 850 * 4 by norm_num]; ring
    have t4 := le_of_mul_le_mul_left t3 (by linarith)
    refine le_trans (show (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 852 by norm_num) ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have rσ : Rg σ := Rg.of (le_trans (by norm_num) h.D.s0) (h.D.s1.trans (one_le_pow₀ (by norm_num)))
  have rW : Rg ((b - (N + 1 : ℕ)) * x * 2 ^ m / (a + 2 * (N + 1 : ℕ) - 1)) := by
    refine Rg.of ?_ (w2.trans ((mul_le_mul_of_nonneg_left f2 (by norm_num)).trans (by norm_num)))
    have := hWσ.lo
    rw [abs_of_pos (mul_pos w3 σp)] at this
    exact this.trans (mul_le_of_le_one_right w3.le h.D.s1)
  have h3 := Dw.mulD' β hW h.D.fis h.D.vis (by norm_num) rW rσ hWσ
  -- the first factor
  have lo2 := r2.lo
  have Y0 : 0 < (a + b + N) * x * s * 2 ^ m * σ := mul_pos (mul_pos (mul_pos (mul_pos (by linarith) x0) sp) f0) σp
  rw [abs_of_pos Y0] at lo2
  have Y1 : 1 / 2 ^ 762 ≤ (a + b + N) * x * s * 2 ^ m * σ := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      ((xσ_lo h N).trans (le_of_eq (by ring)))
  have Y2 : (a + b + N) * x * s * 2 ^ m * σ ≤ 2 ^ 827 := by
    have t1 : (a + b + N) * x * s ≤ 2 ^ 624 * 2 := by
      have q : (a + b + N) * x ≤ 2 * a := by unfold f2L at L0; have := mul_le_mul_of_nonneg_left h.D.H.x1.le n0; linarith
      have := mul_le_mul_of_nonneg_right q sp.le
      have := h.D.a1
      linarith
    have := mul_le_mul (mul_le_mul t1 f2 f0.le (by positivity)) h.D.s1 σp.le (by positivity)
    exact this.trans (by norm_num)
  have rG : Rg ((a + N) / (a + 2 * N + 1)) := Rg.of (le_trans (by norm_num) G0) (G1.trans (by norm_num))
  generalize hG : (a + N) / (a + 2 * N + 1) = G at *
  generalize hY : (a + b + N) * x * s * 2 ^ m * σ = Y at *
  have GY0 : 1 / 2 ^ 763 ≤ G * Y := le_trans (by norm_num) (mul_le_mul G0 Y1 (by positivity) (by linarith))
  have GY1 : G * Y ≤ 2 ^ 827 := (mul_le_of_le_one_left Y0.le G1).trans Y2
  have rGY : Rg (G * Y) := Rg.of (le_trans (by norm_num) GY0) (GY1.trans (by norm_num))
  have q1 := (Dw.mul β g1 g2 (by norm_num) (by norm_num) rG r2 rGY).1
  have vk' : val k = N + 1 := by rw [vk]; push_cast; ring
  have rk : Rg ((N : ℝ) + 1) := Rg.of (le_trans (by norm_num) (show (1 : ℝ) ≤ N + 1 by linarith)) (le_trans (show (N : ℝ) + 1 ≤ 4 by linarith) (by norm_num))
  have GYk0 : 1 / 2 ^ 763 ≤ G * Y * (N + 1) := GY0.trans (le_mul_of_one_le_right (le_trans (by positivity) GY0) (by linarith))
  have rGYk : Rg (G * Y * (N + 1)) :=
    Rg.of (le_trans (by norm_num) GYk0) ((mul_le_mul GY1 (show (N : ℝ) + 1 ≤ 4 by linarith) (by linarith) (by positivity)).trans (by norm_num))
  have q2 := Dw.mulD' β q1 fk vk' (by norm_num) rGY rk rGYk
  -- the product
  have eA : G * Y * (N + 1) * ((b - (N + 1 : ℕ)) * x * 2 ^ m / (a + 2 * (N + 1 : ℕ) - 1) * σ) = σ ^ 2 * al a b x (N + 1 : ℕ) := by
    rw [← hG, ← hY]
    have d : a + 2 * ((N : ℝ) + 1) - 1 = a + 2 * N + 1 := by ring
    have e : ∀ P : ℝ, P * s * 2 ^ m * 2 ^ m = P := fun P => by rw [mul_assoc, mul_assoc, ← mul_assoc s, f3, mul_one]
    unfold al
    push_cast
    rw [d, ← e (σ ^ 2 * _)]
    field_simp
    ring
  have rA : Rg (σ ^ 2 * al a b x (N + 1 : ℕ)) := by
    have hm1 : 1 / 2 ^ 231 ≤ (a + b + N) * x / (a + 2 * N + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have := h.A2; have := mul_nonneg n0 x0.le
      have e : (1 : ℝ) / 2 ^ 231 * (a + 2 * N + 1) ≤ 1 / 2 ^ 231 * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 := mul_le_mul_of_nonneg_left h.A2 (show (0 : ℝ) ≤ 1 / 2 ^ 230 by positivity)
      have e3 : (1 : ℝ) / 2 ^ 230 * (2 ^ 229 * ((a + b) * x)) = 1 / 2 * ((a + b) * x) := by rw [← mul_assoc]; norm_num
      have e4 : (1 : ℝ) / 2 ^ 231 * (2 * a) = 1 / 2 ^ 230 * a := by ring
      have : 0 ≤ (a + b) * x := mul_nonneg (by linarith) x0.le
      linarith
    have hm2 : (a + b + N) * x / (a + 2 * N + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; unfold f2L at L0; have := mul_le_mul_of_nonneg_left h.D.H.x1.le n0; linarith
    have hb1 : 1 / 2 ^ 601 ≤ (b - (N + 1)) * x * σ ^ 2 := by
      have := mul_nonneg (mul_nonneg (show 0 ≤ b - 2 * (N + 1) by linarith) x0.le) (sq_nonneg σ)
      have := h.A1
      have e : (1 : ℝ) / 2 ^ 600 = 2 * (1 / 2 ^ 601) := by norm_num
      rw [e] at this
      linarith
    have hb2 : (b - (N + 1)) * x * σ ^ 2 ≤ 2 := by
      have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ N + 1 by linarith) x0.le) (sq_nonneg σ)
      have := h.D.sb
      linarith
    have e : σ ^ 2 * al a b x (N + 1 : ℕ) = G * ((a + b + N) * x / (a + 2 * N + 1)) * ((N + 1) * ((b - (N + 1)) * x * σ ^ 2)) := by
      have d : a + 2 * ((N : ℝ) + 1) - 1 = a + 2 * N + 1 := by ring
      rw [← hG]; unfold al; push_cast; rw [d]; field_simp; ring
    generalize (a + b + N) * x / (a + 2 * N + 1) = M at *
    generalize (b - (N + 1)) * x * σ ^ 2 = B at *
    have B0 : 0 ≤ B := le_trans (by positivity) hb1
    have M0 : 0 ≤ M := le_trans (by positivity) hm1
    rw [e]
    refine Rg.of ?_ ?_
    · have := mul_le_mul (mul_le_mul G0 hm1 (by positivity) (by linarith)) (hb1.trans (le_mul_of_one_le_left B0 (show (1 : ℝ) ≤ N + 1 by linarith))) (by positivity)
        (mul_nonneg (by linarith) M0)
      exact le_trans (by norm_num) this
    · have := mul_le_mul (mul_le_mul G1 hm2 M0 zero_le_one) (mul_le_mul (show (N : ℝ) + 1 ≤ 4 by linarith) hb2 B0 (by norm_num)) (mul_nonneg (by linarith) B0)
          (by norm_num)
      exact this.trans (by norm_num)
  have q3 := (Dw.mul β q2 h3 (by norm_num) (by norm_num) rGYk hWσ (by rw [eA]; exact rA)).1
  rw [eA] at q3
  exact ⟨q3.mono (by norm_num), rA⟩

/-- **`β_(n-1)·σ` in pairs.** -/
theorem f2t_ok (β : Bool) (h : F2P c r a b x w s σ m) {k : Binary64} {N : ℕ} (hN : N ≤ 3) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ)) {W : Pair}
    (hW : Dw 10 W ((b - N) * x * 2 ^ m / (a + 2 * N - 1))) :
    Dw 4120 (f2t β c r k W) (σ * bt a b x N) ∧ Rg (σ * bt a b x N) := by
  obtain ⟨sp, σp⟩ := h.D.sp
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.f
  have a8 := h.D.H.a8
  have b8 := h.D.H.b8
  have x0 := h.D.H.x0
  have x1 := h.D.H.x1
  have L0 := h.D.H.L0
  have L1 := h.D.L1
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have n3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN
  have f0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨fK, vK⟩ := f2k1 (by omega) fk vk
  obtain ⟨g1, G0, G1⟩ := e1_ok β h hN fk vk
  obtain ⟨-, w2, w3⟩ := f2w_sz h (n := N) (by omega)
  obtain ⟨fo, vo⟩ := dK1
  have o1 := (Dw.single (z := d64 0) fo d64_zero.1 d64_zero.2).1
  have o2 := (Dw.single (z := d64 0) fK d64_zero.1 d64_zero.2).1
  rw [vo] at o1
  rw [vK] at o2
  have big : (2 : ℝ) ≤ 2 ^ 890 := by norm_num
  -- `2 - x`
  have t1 := (Dw.add o1 h.hy (by linarith) (m := 2) (by norm_num) le_rfl (by norm_num) (by rw [abs_one]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)).1
  have u0 : 0 ≤ (1 + (1 - x)) * N := mul_nonneg (by linarith) n0
  have u1 : (1 + (1 - x)) * N ≤ 6 := (mul_le_mul (show 1 + (1 - x) ≤ 2 by linarith) n3 n0 (by norm_num)).trans (by norm_num)
  have t2 := Dw.mulA β t1 (by norm_num) fK (M := 4) (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [vK, abs_of_nonneg n0]; linarith)
    (by rw [vK, abs_of_nonneg u0]; exact le_trans (by linarith) (show (12 : ℝ) ≤ 2 ^ 890 by norm_num))
  rw [vK, abs_of_nonneg u0] at t2
  -- `L + 1 + n(2 - x)`
  have hl := h.hl
  rw [Dw, abs_of_nonneg (show 0 ≤ f2L a b x + 1 by linarith)] at hl
  have M1 : f2L a b x + 1 + (1 + (1 - x)) * N ≤ 2 ^ 522 := (add_le_add (add_le_add_left L1 1) u1).trans (by norm_num)
  have t3 := (Da.pos (k := 4097) hl t2 (by linarith) u0 (by norm_num) (by
    generalize (1 + (1 - x)) * N = U at *
    generalize f2L a b x = L at *
    norm_num; linarith) (M1.trans (by norm_num))).1
  have rM : Rg (f2L a b x + 1 + (1 + (1 - x)) * N) := Rg.of (le_trans (show (1 : ℝ) / 2 ^ 890 ≤ 1 by norm_num) (by linarith)) (M1.trans (by norm_num))
  have rG : Rg ((a + N) / (a + 2 * N + 1)) := Rg.of (le_trans (by norm_num) G0) (G1.trans (by norm_num))
  have hbt : (a + N) / (a + 2 * N + 1) * (f2L a b x + 1 + (1 + (1 - x)) * N) + N + (b - N) * x * 2 ^ m / (a + 2 * N - 1) * (N * (1 / 2 ^ m)) = bt a b x N := by
    have : a + 2 * (N : ℝ) - 1 ≠ 0 := by have : 0 < a + 2 * (N : ℝ) - 1 := by linarith
                                         exact this.ne'
    unfold bt f2L
    field_simp
    ring
  generalize hG : (a + N) / (a + 2 * N + 1) = G at *
  generalize hM : f2L a b x + 1 + (1 + (1 - x)) * N = M at *
  have M0 : 1 ≤ M := by rw [← hM]; linarith
  have GM0 : 1 / 2 ≤ G * M := le_trans (by norm_num) (mul_le_mul G0 M0 zero_le_one (by linarith))
  have GM1 : G * M ≤ 2 ^ 522 := (mul_le_of_le_one_left (by linarith) G1).trans M1
  have t4 := (Dw.mul β g1 t3 (by norm_num) (by norm_num) rG rM (Rg.of (le_trans (by norm_num) GM0) (GM1.trans (by norm_num)))).1
  have t5 := (Dw.add t4 o2 (mul_nonneg (by linarith) n0) (m := 4110) (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg (by linarith)]; exact GM1.trans (by norm_num))
    (by rw [abs_of_nonneg n0]; linarith)).1
  -- the last term
  obtain ⟨fz, vz⟩ := int_sc (n := (N : ℤ)) (j := m) fK (by rw [vK]; norm_cast) (by rw [abs_of_nonneg (by positivity)]; omega) h.fg h.vg (by have := h.hm; omega)
  rw [Int.cast_natCast] at vz
  have i1 : (1 : ℝ) / 2 ^ m ≤ 1 := by rw [div_le_one f0]; exact f1
  have i0 : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
  have z0 : 0 ≤ N * (1 / (2 : ℝ) ^ m) := mul_nonneg n0 i0
  have z1 : N * (1 / (2 : ℝ) ^ m) ≤ 3 := (mul_le_mul n3 i1 i0 (by norm_num)).trans (by norm_num)
  generalize hW' : (b - N) * x * 2 ^ m / (a + 2 * N - 1) = V at *
  have V1 : V ≤ 2 ^ 201 := w2.trans ((mul_le_mul_of_nonneg_left f2 (by norm_num)).trans (by norm_num))
  have v0 : 0 ≤ V * (N * (1 / 2 ^ m)) := mul_nonneg w3.le z0
  have v1 : V * (N * (1 / 2 ^ m)) ≤ 6 := by
    have := mul_le_mul_of_nonneg_right w2 z0
    refine this.trans ?_
    rw [show 2 * 2 ^ m * (N * (1 / (2 : ℝ) ^ m)) = 2 * N by field_simp]; linarith
  have t6 := Dw.mulA β hW (by norm_num) fz (M := 2 ^ 202) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    (by rw [abs_of_pos w3]; exact (mul_le_mul_of_nonneg_left V1 (by norm_num)).trans (by norm_num)) (by rw [vz, abs_of_nonneg z0]; exact z1.trans (by norm_num))
    (by rw [vz, abs_of_nonneg v0]; exact le_trans (by linarith) (show (12 : ℝ) ≤ 2 ^ 890 by norm_num))
  rw [vz, abs_of_nonneg v0] at t6
  have S0 : 1 / 2 ≤ G * M + N := by linarith
  have S1 : G * M + N ≤ 2 ^ 523 := (add_le_add GM1 n3).trans (by norm_num)
  rw [Dw, abs_of_nonneg (show 0 ≤ G * M + N by linarith)] at t5
  have t7 := (Da.pos (k := 4113) t5 t6 (by linarith) v0 (by norm_num) (by
    have e : (2 : ℝ) ^ 202 / 2 ^ 870 ≤ 1 / 2 ^ 100 * (1 / 2) := by norm_num
    generalize (2 : ℝ) ^ 202 / 2 ^ 870 = τ at *
    generalize V * (N * (1 / 2 ^ m)) = U at *
    generalize G * M + N = S at *
    norm_num at e ⊢; linarith) ((add_le_add S1 v1).trans (by norm_num))).1
  rw [hbt] at t7
  have B0 : 1 / 2 ≤ bt a b x N := by rw [← hbt]; linarith
  have B1 : bt a b x N ≤ 2 ^ 524 := by rw [← hbt]; exact (add_le_add S1 v1).trans (by norm_num)
  have rB : Rg (bt a b x N) := Rg.of (le_trans (by norm_num) B0) (B1.trans (by norm_num))
  have rσ : Rg σ := Rg.of (le_trans (by norm_num) h.D.s0) (h.D.s1.trans (one_le_pow₀ (by norm_num)))
  have rP : Rg (bt a b x N * σ) := by
    rw [mul_comm]
    exact Rg.of (le_trans (by norm_num) (h.D.lo N)) ((h.D.hi (n := N) (by omega)).trans (by norm_num))
  have t8 := Dw.mulD' β t7 h.D.fis h.D.vis (by norm_num) rB rσ rP
  rw [mul_comm (bt a b x N)] at t8 rP
  exact ⟨t8.mono (by norm_num), rP⟩

end Mathri.Special.BetaincReg.F64
