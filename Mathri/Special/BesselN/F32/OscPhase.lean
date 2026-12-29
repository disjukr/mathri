/-
The computed `u` and `g` (`ug_err`) and the computed phase (`ph_ok`): within 8.6e-5 of `Mathri.Special.BesselN.thN` modulo `2π`, and within
`1e-12/(u + g)`.
-/
module

public import Mathri.Special.BesselN.F32.OscSf
public import Mathri.Special.BesselN.F32.OscTst
import Mathri.Special.BesselN.F32.RowsLog
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Sin Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem mid_of {V : ℝ} {a b : ℕ} (h1 : 1 / 2 ^ a ≤ V) (h2 : V ≤ 2 ^ b) (ha : a ≤ 990) (hb : b ≤ 1000) : Mid V := .inr (by
  have : 0 < V := (by positivity : (0 : ℝ) < 1 / 2 ^ a).trans_le h1
  rw [abs_of_pos this]
  exact ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)).trans h1, h2.trans (pow_le_pow_right₀ (by norm_num) hb)⟩)

private theorem le_one2 {a b : ℝ} (ha : a ≤ 1) (b0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb b0 zero_le_one).trans (le_of_eq (mul_one 1))

private theorem w1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

private theorem w3 : Fin64 (f64w 0x4008000000000000) ∧ val (f64w 0x4008000000000000) = 3 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4008000000000000) (q := 3) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- `r`, `u` and `g` as computed. -/
theorem ug_err {s m : Binary64} {S M : ℝ} (fs : Fin64 s) (fm : Fin64 m) (es : Rl (val s) S (304 / 100)) (em : Rl (val m) M (101 / 100))
    (S1 : 64 ≤ S) (S2 : S ≤ 2 ^ 256) (s1 : 64 ≤ val s) (M1 : 1 ≤ M) (M2 : M ≤ 2 ^ 64) :
    let r := ExecFloat.Binary.sqrt s
    let u := f64w 0x3ff0000000000000 / r
    Fin64 r ∧ Rl (val r) (√S) (254 / 100) ∧ Fin64 u ∧ Rl (val u) (1 / √S) 4 ∧ val u ≤ 1 / 8 ∧
      Fin64 (m * u * (u * u)) ∧ Rl (val (m * u * (u * u))) (M * (1 / √S) ^ 3) 16 := by
  intro r u
  have S0 : 0 < S := by linarith only [S1]
  have R1 : 8 ≤ √S := Real.le_sqrt_of_sq_le (by linarith only [S1])
  have R0 : 0 < √S := by linarith only [R1]
  have R2 : √S ≤ 2 ^ 128 := by
    refine (Real.sqrt_le_sqrt S2).trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by rw [← pow_mul]]; exact Real.sqrt_sq (by positivity)
  obtain ⟨fr, er⟩ := rl_sqrt fs es (by norm_num) S0 (mid_of (a := 0) (b := 128) (by rw [pow_zero]; linarith only [R1]) R2 (by norm_num) (by norm_num))
  have er := er.mono (show (304 / 100 / 2 + 101 / 100 : ℝ) ≤ 254 / 100 by norm_num)
  have e1 : Rl (val (f64w 0x3ff0000000000000)) 1 0 := by rw [w1.2]; exact Rl.refl _
  have U1 : 1 / √S ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) R1
  have U2 : 1 / 2 ^ 128 ≤ 1 / √S := one_div_le_one_div_of_le R0 R2
  have U0 : 0 < 1 / √S := by positivity
  obtain ⟨fu, eu⟩ := rl_div w1.1 fr e1 er le_rfl (by norm_num) (by norm_num) (by norm_num) R0.ne'
    (mid_of (b := 0) U2 (by rw [pow_zero]; linarith only [U1]) (by norm_num) (by norm_num))
  have eu := eu.mono (show (0 + 254 / 100 + 101 / 100 : ℝ) ≤ 355 / 100 by norm_num)
  generalize 1 / √S = U at *
  have r8 : 8 ≤ val r := by
    have g8 : OnGrid 8 := ⟨8, 0, by norm_num, by norm_num, by norm_num⟩
    change 8 ≤ val (ExecFloat.Binary.sqrt s)
    rw [sqrt_val fs (by linarith only [s1])]
    exact rn_ge g8 (Real.le_sqrt_of_sq_le (by linarith only [s1]))
  have u8 : val u ≤ 1 / 8 := by
    have g8 : OnGrid (1 / 8) := ⟨1, -3, by norm_num, by norm_num, by norm_num⟩
    change val (f64w 0x3ff0000000000000 / r) ≤ _
    rw [div_val fr fu, w1.2]
    exact rn_le g8 (one_div_le_one_div_of_le (by norm_num) r8)
  have MU1 : 1 / 2 ^ 128 ≤ M * U := U2.trans (le_mul_of_one_le_left U0.le M1)
  have MU2 : M * U ≤ 2 ^ 64 := (mul_le_mul M2 (U1.trans (by norm_num)) U0.le (by positivity)).trans (le_of_eq (mul_one _))
  obtain ⟨f2, e2⟩ := rl_mul fm fu em eu (by norm_num) (by norm_num) (by norm_num) (mid_of MU1 MU2 (by norm_num) (by norm_num))
  have UU1 : 1 / 2 ^ 256 ≤ U * U := (by rw [div_mul_div_comm, one_mul, ← pow_add] : (1 : ℝ) / 2 ^ 256 = 1 / 2 ^ 128 * (1 / 2 ^ 128)).trans_le
    (mul_le_mul U2 U2 (by positivity) U0.le)
  have UU2 : U * U ≤ 2 ^ 0 := by rw [pow_zero]; exact le_one2 (U1.trans (by norm_num)) U0.le (U1.trans (by norm_num))
  obtain ⟨f3, e3⟩ := rl_mul fu fu eu eu (by norm_num) (by norm_num) (by norm_num) (mid_of UU1 UU2 (by norm_num) (by norm_num))
  obtain ⟨f4, e4⟩ := rl_mul f2 f3 e2 e3 (by norm_num) (by norm_num) (by norm_num) (mid_of (a := 384) (b := 64)
    ((by rw [div_mul_div_comm, one_mul, ← pow_add] : (1 : ℝ) / 2 ^ 384 = 1 / 2 ^ 128 * (1 / 2 ^ 256)).trans_le (mul_le_mul MU1 UU1 (by positivity) (by positivity)))
    ((mul_le_mul MU2 UU2 (by positivity) (by positivity)).trans (by rw [pow_zero, mul_one])) (by norm_num) (by norm_num))
  refine ⟨fr, er, fu, eu.mono (by norm_num), u8, f4, ?_⟩
  rw [show M * U ^ 3 = M * U * (U * U) by ring]
  exact e4.mono (by norm_num)

/-- `-π/4`, less `π/2` for `Y`. -/
noncomputable def dY (y : Bool) : ℝ := -(Real.pi / 4) - (if y then Real.pi / 2 else 0)

private theorem phD_val (y : Bool) : Fin64 (phF (phD y)) ∧ |val (phF (phD y))| ≤ 1 ∧ |Real.pi * val (phF (phD y)) - dY y| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f, h1, h2⟩ := phF_spec (phD y)
  refine ⟨f, h1, ?_⟩
  have e : Real.pi * (((phD y).toInt : ℝ) / 2 ^ 63) = dY y := by
    cases y
    · rw [show (phD false).toInt = -2 ^ 61 by decide, dY]; push_cast; norm_num; ring
    · rw [show (phD true).toInt = -(3 * 2 ^ 61) by decide, dY]; push_cast; norm_num; ring
  rw [← e, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  refine (mul_le_mul Real.pi_lt_four.le h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem pi_abs (z : ℝ) : Real.pi * |z| = |Real.pi * z| := by rw [abs_mul, abs_of_pos Real.pi_pos]

/-- `thN` where `r` is small against `n`. -/
theorem thN_low {n : ℕ} {x : ℝ} (δ : ℝ) (hn : 0 < n) (hx : 0 < x) (h : (n : ℝ) ^ 2 < x ^ 2) :
    thN n δ x = -(n * (Real.arctan (√(x ^ 2 - (n : ℝ) ^ 2) / n) - √(x ^ 2 - (n : ℝ) ^ 2) / n)) + δ := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [thN, Real.arccos_eq_arctan (div_pos n0 hx)]
  have e : √(1 - (n / x) ^ 2) / (n / x) = √(x ^ 2 - (n : ℝ) ^ 2) / n := by
    rw [show 1 - ((n : ℝ) / x) ^ 2 = (x ^ 2 - (n : ℝ) ^ 2) / x ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hx.le]
    field_simp
  rw [e]; field_simp; ring

/-- The two forms give a phase near `thN`. -/
structure Ph (s : Binary64) (θ w : ℝ) : Prop where
  f : Fin64 s
  l : |val s| ≤ 2 ^ 40
  e : ∃ (m : ℤ) (e : ℝ), |Real.pi * val s + 2 * Real.pi * m - θ| ≤ e ∧ e ≤ 86 / 10 ^ 6 ∧ e * w ≤ 1 / 10 ^ 12

/-- The form for `3r² < n²`. -/
theorem ph_low (fma y : Bool) {r N : Binary64} {n : ℕ} {X R : ℝ} (fr : Fin64 r) (fN : Fin64 N) (vN : val N = n) (er : Rl (val r) R (254 / 100))
    (n1 : 1 ≤ n) (n2 : (n : ℝ) ≤ 2 ^ 32) (X0 : 0 < X) (hR : R = √(X ^ 2 - (n : ℝ) ^ 2)) (R1 : 8 ≤ R) (hc : 3 * R ^ 2 ≤ (n : ℝ) ^ 2 * (1 + 1 / 2 ^ 41))
    (hg : (n : ℝ) ^ 2 * (1 / R) ^ 3 ≤ 101 / 1000) :
    Ph (sF fma true (N * (r / N)) (r / N * (r / N)) (phF (phD y))) (thN n (dY y) X) (1 / R + (n : ℝ) ^ 2 * (1 / R) ^ 3) := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have R0 : 0 < R := by linarith only [R1]
  have np : (0 : ℝ) < n := by linarith only [n0]
  have T2 : (R / n) ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := sq_nonneg (n : ℝ)
    norm_num at hc ⊢; linarith only [hc, this]
  have T1 : R / n ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (T2.trans (by norm_num))
  have Tl : 1 / 2 ^ 32 ≤ R / n := by
    rw [div_le_div_iff₀ (by positivity) np, one_mul]
    exact n2.trans (le_mul_of_one_le_left (by positivity) (by linarith only [R1]))
  have T0 : 0 < R / n := by positivity
  have eN : Rl (val N) n 0 := by rw [vN]; exact Rl.refl _
  obtain ⟨ft, et⟩ := rl_div fr fN er eN (by norm_num) le_rfl (by norm_num) (by norm_num) np.ne' (mid_of (b := 0) Tl (by rwa [pow_zero]) (by norm_num) (by norm_num))
  have nT : (n : ℝ) * (R / n) = R := by field_simp
  have R2 : R ≤ 2 ^ 32 := by rw [← nT]; exact (mul_le_mul n2 T1 T0.le (by positivity)).trans (le_of_eq (mul_one _))
  obtain ⟨fy, ey⟩ := rl_mul fN ft eN et le_rfl (by norm_num) (by norm_num) (by
    rw [nT]; exact mid_of (a := 0) (b := 32) (by rw [pow_zero]; linarith only [R1]) R2 (by norm_num) (by norm_num))
  obtain ⟨fw, ew⟩ := rl_mul ft ft et et (by norm_num) (by norm_num) (by norm_num) (mid_of (a := 64) (b := 0)
    ((by norm_num : (1 : ℝ) / 2 ^ 64 = 1 / 2 ^ 32 * (1 / 2 ^ 32)).trans_le (mul_le_mul Tl Tl (by positivity) T0.le))
    (by rw [pow_zero]; exact le_one2 T1 T0.le T1) (by norm_num) (by norm_num))
  obtain ⟨fF, hF, eF⟩ := phD_val y
  obtain ⟨f, l, e⟩ := sF_ok fma true (T := R / n) (N := n) fy fw fF hF n0 n2 ((by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 32).trans Tl) T2
    (ey.mono (by norm_num)) (by rw [sq]; exact ew.mono (by norm_num))
  refine ⟨f, l, 0, R * ((R / n) ^ 2 * (48 / 10 ^ 15)) + 1 / 2 ^ 46, ?_, ?_, ?_⟩
  · have hN : (n : ℝ) ^ 2 < X ^ 2 := by
      have := Real.sqrt_pos.1 (hR ▸ R0); linarith only [this]
    rw [thN_low (dY y) n1 X0 hN, ← hR]
    have kpi : Real.pi * kap true = -1 := by rw [kap, ite_eq_left rfl]; field_simp
    have akp : Real.pi * |kap true| = 1 := by
      have := Real.pi_pos
      rw [kap, ite_eq_left rfl, abs_neg, abs_of_pos (by positivity)]; field_simp
    rw [ite_eq_left rfl, zero_mul, zero_mul, add_zero, add_zero, nT] at e
    generalize val (sF _ _ _ _ _) = v at *
    generalize val (phF (phD y)) = F at *
    have e2 := mul_le_mul_of_nonneg_left e Real.pi_pos.le
    rw [pi_abs] at e2
    have r1 : Real.pi * (|kap true| * R * ((R / n) ^ 2 * (48 / 10 ^ 15)) + 1 / 2 ^ 49) = R * ((R / n) ^ 2 * (48 / 10 ^ 15)) + Real.pi * (1 / 2 ^ 49) := by
      linear_combination R * ((R / n) ^ 2 * (48 / 10 ^ 15)) * akp
    rw [r1] at e2
    rw [show Real.pi * v + 2 * Real.pi * ((0 : ℤ) : ℝ) - (-(n * (Real.arctan (R / n) - R / n)) + dY y) =
      Real.pi * (v - (kap true * (n * (Real.arctan (R / n) - R / n)) + F)) + (Real.pi * F - dY y) by
        push_cast; linear_combination (n * (Real.arctan (R / n) - R / n)) * kpi]
    refine (abs_add_le _ _).trans ((add_le_add e2 eF).trans ?_)
    have := Real.pi_lt_four
    norm_num; linarith only [this]
  · have a := mul_le_mul R2 T2 (by positivity) (by positivity)
    have a' : R ≤ 58 / 100 * 2 ^ 32 := by
      have h58 : R / n ≤ 58 / 100 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (T2.trans (by norm_num))
      rw [← nT, mul_comm]; exact mul_le_mul h58 n2 np.le (by norm_num)
    have a := mul_le_mul a' T2 (by positivity) (by positivity)
    norm_num at a ⊢; linarith only [a]
  · have U1 : 1 / R ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) R1
    have e1 : R * ((R / n) ^ 2 * (48 / 10 ^ 15)) * (1 / R + (n : ℝ) ^ 2 * (1 / R) ^ 3) = ((R / n) ^ 2 + 1) * (48 / 10 ^ 15) := by field_simp
    rw [add_mul, e1]
    have := add_le_add U1 hg
    norm_num at T2 this ⊢; linarith only [T2, this]

/-- `T = n/(x + r)` where `3r² ≥ n²`. -/
private theorem high_T {n X R T : ℝ} (n0 : 0 < n) (X0 : 0 < X) (R0 : 0 < R) (h : R ^ 2 = X ^ 2 - n ^ 2) (hT : T = n / (X + R))
    (hc : n ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * R ^ 2) : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3 ∧ n * T ≤ R * (1 + 1 / 1000) := by
  have D0 : 0 < X + R := by positivity
  have T0 : 0 < T := hT ▸ div_pos n0 D0
  have e1 : n = T * (X + R) := by rw [hT]; field_simp
  have e2 : 2 * R = (X + R) * (1 - T ^ 2) := by
    refine mul_right_cancel₀ D0.ne' ?_
    have : (X + R) * (1 - T ^ 2) * (X + R) = (X + R) ^ 2 - (T * (X + R)) ^ 2 := by ring
    rw [this, ← e1]; linear_combination h
  have t1 : T ^ 2 < 1 := by
    have : 0 < (X + R) * (1 - T ^ 2) := by rw [← e2]; positivity
    linarith only [(mul_pos_iff_of_pos_left D0).1 this]
  have c1 : 4 * T ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * (1 - T ^ 2) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (X + R) ^ 2)
    calc _ = 4 * ((T * (X + R)) ^ 2 * (1 - 1 / 2 ^ 41)) := by ring
      _ ≤ 4 * (3 * R ^ 2) := by rw [← e1]; linarith only [hc]
      _ = 3 * (2 * R) ^ 2 := by ring
      _ = _ := by rw [e2]; ring
  have t2 : T ^ 2 ≤ (1 + 1 / 2 ^ 40) / 3 := by
    by_contra hh
    rw [not_le] at hh
    have : (1 - T ^ 2) ^ 2 ≤ (1 - (1 + 1 / 2 ^ 40) / 3) ^ 2 := pow_le_pow_left₀ (by linarith only [t1]) (by linarith only [hh]) 2
    norm_num at this c1 hh; linarith only [this, c1, hh]
  refine ⟨t2, ?_⟩
  -- `n·T = T²·(x + r)`, `r = (x + r)(1 - T²)/2`
  have : n * T = T ^ 2 * (X + R) := by rw [e1]; ring
  rw [this, show R = (X + R) * (1 - T ^ 2) / 2 by linarith only [e2]]
  rw [show (X + (X + R) * (1 - T ^ 2) / 2) = X + R by linarith only [e2]]
  rw [show T ^ 2 * (X + R) = (X + R) * T ^ 2 by ring, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ D0.le
  norm_num at t2 ⊢; linarith only [t2]

/-- The form for `3r² ≥ n²`. -/
theorem ph_high (fma y : Bool) {r N x : Binary64} {z : Binary32} {n : BitVec 32} {R : ℝ} (fr : Fin64 r) (fN : Fin64 N) (vN : val N = n.toNat)
    (er : Rl (val r) R (254 / 100)) (n1 : 1 ≤ n.toNat) (hx : Xs x) (fz : F32.Fin32 z) (vz : |F32.val z| = val x)
    (hR : R = √(val x ^ 2 - (n.toNat : ℝ) ^ 2)) (R1 : 8 ≤ R) (hc : (n.toNat : ℝ) ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * R ^ 2) (hg : (n.toNat : ℝ) ^ 2 * (1 / R) ^ 3 ≤ 101 / 1000) :
    Ph (sF fma false (N * (N / (x + r))) (N / (x + r) * (N / (x + r))) (phF (phU (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) n))) (thN n.toNat (dY y) (val x)) (1 / R + (n.toNat : ℝ) ^ 2 * (1 / R) ^ 3) := by
  have n0 : (1 : ℝ) ≤ n.toNat := by exact_mod_cast n1
  have n2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have np : (0 : ℝ) < n.toNat := by linarith only [n0]
  have R0 : 0 < R := by linarith only [R1]
  have R2 : R ^ 2 = val x ^ 2 - (n.toNat : ℝ) ^ 2 := by rw [hR]; exact Real.sq_sqrt (Real.sqrt_pos.1 (hR ▸ R0)).le
  have nx : (n.toNat : ℝ) ≤ val x := le_of_pow_le_pow_left₀ two_ne_zero hx.p.le (by linarith only [R2, sq_nonneg R])
  have Rx : R ≤ val x := le_of_pow_le_pow_left₀ two_ne_zero hx.p.le (by linarith only [R2, sq_nonneg (n.toNat : ℝ)])
  have X1 := hx.l
  obtain ⟨fF, hF, m, eF⟩ := ph_spec fz (by rw [vz]; linarith only [Rx, R1]) n y
  have th := thN_eq (dY y) hx.p nx
  rw [← hR] at th
  obtain ⟨T2, nT⟩ := high_T np hx.p R0 R2 rfl hc
  set F := phF (phU (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) n) with hFd
  set n' : ℝ := (n.toNat : ℝ) with hn'
  have D0 : 0 < val x + R := by linarith only [hx.p, R0]
  have D1 : val x + R ≤ 2 ^ 129 := by norm_num at X1 ⊢; linarith only [X1, Rx]
  set T := n' / (val x + R) with hT
  have T0 : 0 < T := div_pos np D0
  have T1 : T ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (T2.trans (by norm_num))
  have Tl : 1 / 2 ^ 129 ≤ T := div_le_div₀ np.le n0 D0 D1
  have eN : Rl (val N) n' 0 := by rw [vN]; exact Rl.refl _
  obtain ⟨fd, ed⟩ := rl_add hx.f fr ((Rl.refl _).mono (by norm_num)) er (by norm_num) hx.p.le R0.le
    (mid_of (a := 0) (by rw [pow_zero]; linarith only [R1, hx.p]) D1 (by norm_num) (by norm_num))
  obtain ⟨ft, et⟩ := rl_div fN fd eN ed le_rfl (by norm_num) (by norm_num) (by norm_num) D0.ne' (mid_of (b := 0) Tl (by rwa [pow_zero]) (by norm_num) (by norm_num))
  rw [← hT] at et
  have NTl : 1 / 2 ^ 129 ≤ n' * T := Tl.trans (le_mul_of_one_le_left T0.le n0)
  obtain ⟨fy, ey⟩ := rl_mul fN ft eN et le_rfl (by norm_num) (by norm_num) (mid_of (b := 32) NTl
    ((mul_le_mul n2 T1 T0.le (by positivity)).trans (le_of_eq (mul_one _))) (by norm_num) (by norm_num))
  obtain ⟨fw, ew⟩ := rl_mul ft ft et et (by norm_num) (by norm_num) (by norm_num) (mid_of (a := 258) (b := 0)
    ((by rw [div_mul_div_comm, one_mul, ← pow_add] : (1 : ℝ) / 2 ^ 258 = 1 / 2 ^ 129 * (1 / 2 ^ 129)).trans_le (mul_le_mul Tl Tl (by positivity) T0.le))
    (by rw [pow_zero]; exact le_one2 T1 T0.le T1) (by norm_num) (by norm_num))
  obtain ⟨f, l, e⟩ := sF_ok fma false (T := T) (N := n') fy fw fF hF n0 n2
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans Tl) T2
    (ey.mono (by norm_num)) (by rw [sq]; exact ew.mono (by norm_num))
  have nT0 : 0 < n' * T := by positivity
  have h58 : T ≤ 5774 / 10000 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (T2.trans (by norm_num))
  refine ⟨f, l, m, n' * T * (2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15)) + 1 / 2 ^ 44, ?_, ?_, ?_⟩
  · rw [th]
    have kpi : Real.pi * kap false = 2 := by rw [kap, ite_eq_right (by decide)]; field_simp
    have akp : Real.pi * |kap false| = 2 := by
      have := Real.pi_pos
      rw [kap, ite_eq_right (by decide), abs_of_pos (by positivity)]; field_simp
    rw [ite_eq_right (by decide)] at e
    rw [vz] at eF
    generalize val (sF _ _ _ _ _) = v at *
    generalize val F = F at *
    have e2 := mul_le_mul_of_nonneg_left e Real.pi_pos.le
    rw [pi_abs] at e2
    have r1 : Real.pi * (|kap false| * (n' * T) * (T ^ 2 * (48 / 10 ^ 15) + 1 / 2 * (2 / 10 ^ 15)) + 1 / 2 ^ 49) =
        n' * T * (2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15)) + Real.pi * (1 / 2 ^ 49) := by
      linear_combination n' * T * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15) * akp
    rw [r1] at e2
    rw [show Real.pi * v + 2 * Real.pi * m - (val x - n' * (Real.pi / 2) + n' * (2 * Real.arctan T - T) + dY y) =
      Real.pi * (v - (kap false * (n' * (Real.arctan T - T) + 1 / 2 * (n' * T)) + F)) +
        (Real.pi * F + 2 * Real.pi * m - (val x - n' * (Real.pi / 2) - Real.pi / 4 - (if y then Real.pi / 2 else 0))) by
        rw [dY]; linear_combination (n' * (Real.arctan T - T) + 1 / 2 * (n' * T)) * kpi]
    refine (abs_add_le _ _).trans ((add_le_add e2 eF).trans ?_)
    have := Real.pi_lt_four
    norm_num; linarith only [this]
  · have a := mul_le_mul n2 h58 T0.le (by positivity)
    have b : 2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15) ≤ 3401 / 10 ^ 17 := by norm_num at T2 ⊢; linarith only [T2]
    have c := mul_le_mul a b (by positivity) (by positivity)
    norm_num at c ⊢; linarith only [c]
  · have U1 : 1 / R ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) R1
    have b : 2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15) ≤ 4 / 10 ^ 14 := by norm_num at T2 ⊢; linarith only [T2]
    have a1 : n' * T * (1 / R) ≤ 1001 / 1000 := by
      rw [mul_one_div, div_le_iff₀ R0]; linarith only [nT]
    have a2 : n' ^ 2 * (1 / R) ^ 2 ≤ 31 / 10 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; norm_num at hc ⊢; linarith only [hc, sq_nonneg n']
    have a3 : n' * T * (1 / R + n' ^ 2 * (1 / R) ^ 3) ≤ 5 := by
      have := mul_le_mul a1 a2 (by positivity) (by norm_num)
      calc _ = n' * T * (1 / R) + n' * T * (1 / R) * (n' ^ 2 * (1 / R) ^ 2) := by ring
        _ ≤ _ := by norm_num at this a1 ⊢; linarith only [this, a1]
    have a4 := mul_le_mul a3 b (by positivity) (by norm_num)
    have a5 := add_le_add U1 hg
    calc _ = n' * T * (1 / R + n' ^ 2 * (1 / R) ^ 3) * (2 * (T ^ 2 * (48 / 10 ^ 15) + 1 / 10 ^ 15)) + 1 / 2 ^ 44 * (1 / R + n' ^ 2 * (1 / R) ^ 3) := by ring
      _ ≤ _ := by norm_num at a4 a5 ⊢; linarith only [a4, a5]

end Mathri.Special.BesselN.F32
