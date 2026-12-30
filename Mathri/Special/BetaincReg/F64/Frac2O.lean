/-
The fraction for two parameters of at least 8 as computed (`f2Q`): `is⁻¹·p/q` of the 27th convergent within `5.27 u`, for `a ≤ b` within `4.06 u`
(`f2Q_ok`).
-/
module

public import Mathri.Special.BetaincReg.F64.Frac2M
public import Mathri.Special.BetaincReg.F64.Frac2N
public import Mathri.Special.BetaincReg.F64.Frac2K
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

variable {c : F2C} {r : F2K} {a b x w s σ : ℝ} {m : ℕ}

/-- The four steps in pairs and the quotient. -/
def f2Q (β : Bool) (c : F2C) (r : F2K) (p q : Binary64) : Pair :=
  let z := f2P β c r (dK 1) (f2P β c r (dK 2) (f2P β c r (dK 3) (f2P β c r (dK 4) ⟨(p, d64 0), (q, d64 0), f2w β c r.xs (dK 4)⟩)))
  pDivN β z.q z.p

/-- A product of pairs that may be small. -/
theorem Dw.mulP {p q : Pair} {X Y k j M : ℝ} (β : Bool) (hp : Dw k p X) (hq : Dw j q Y) (hk : k ≤ 2 ^ 40) (hj : j ≤ 2 ^ 40) (hM : 1 ≤ M) (hM' : M ≤ 2 ^ 700)
    (hX : 2 * |X| ≤ M) (hY : 2 * |Y| ≤ M) (h2 : 2 * |X * Y| ≤ 2 ^ 890) : Da ((k + j + 3) / 2 ^ 100 * |X * Y| + M / 2 ^ 870) (pMul β p q) (X * Y) := by
  have X0 := abs_nonneg X
  have Y0 := abs_nonneg Y
  have a1 := abs_add_le (val p.1 + val p.2 - X) X
  have b1 := abs_add_le (val q.1 + val q.2 - Y) Y
  rw [sub_add_cancel] at a1 b1
  have kx := small_k hk X
  have ky := small_k hj Y
  have ex := hp.err
  have ey := hq.err
  have P := prod_err hk ex ey hj
  have a3 := abs_add_le ((val p.1 + val p.2) * (val q.1 + val q.2) - X * Y) (X * Y)
  rw [sub_add_cancel] at a3
  have k3 : (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| ≤ 1 / 2 ^ 50 * |X * Y| :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; norm_num at hk hj ⊢; linarith) (abs_nonneg _)
  have h := pMul_wide β (Da.self hp) (Da.self hq) hM hM' (by norm_num at kx; linarith) (by norm_num at ky; linarith) (by
    have Q0 := abs_nonneg (X * Y)
    have k3' := P.trans k3
    clear P k3
    generalize |X * Y| = Q at *
    generalize |(val p.1 + val p.2) * (val q.1 + val q.2) - X * Y| = R at *
    generalize |(val p.1 + val p.2) * (val q.1 + val q.2)| = R' at *
    norm_num at k3' ⊢; linarith)
  refine (Da.to h P).mono ?_
  clear h
  rw [show (k + j + 3) / 2 ^ 100 * |X * Y| = (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| + (3 - 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| by ring]
  have Q0 := abs_nonneg (X * Y)
  generalize (k + j + 1 / 2 ^ 10) / 2 ^ 100 * |X * Y| = V at *
  generalize |X * Y| = Q at *
  generalize |(val p.1 + val p.2) * (val q.1 + val q.2)| = R at *
  generalize M / 2 ^ 870 = t at *
  norm_num at a3 k3 ⊢; linarith

theorem al_pos5 (h : F2In a b x w) {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) : 0 < al a b x n := by
  have a8 := h.a8
  have b8 := h.b8
  have x0 := h.x0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast h5
  unfold al
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (pow_pos x0 2)) (pow_pos (by linarith) 2)

/-- `α_1·σ²` is not large. -/
theorem f2A1_le (h : F2D c a b x w s σ) : σ ^ 2 * al a b x (1 : ℕ) ≤ 8 := by
  have a8 := h.H.a8
  have b8 := h.H.b8
  have x0 := h.H.x0
  have L0 := h.H.L0
  have d0 : 0 < a + 1 := by linarith
  have e : σ ^ 2 * al a b x (1 : ℕ) = a / (a + 1) * ((a + b) * x / (a + 1)) * ((b - 1) * x * σ ^ 2) := by
    have d : a + 2 * (1 : ℝ) - 1 = a + 1 := by ring
    unfold al; push_cast; rw [d]; field_simp; ring
  have g1 : a / (a + 1) ≤ 1 := by rw [div_le_one d0]; linarith
  have g2 : (a + b) * x / (a + 1) ≤ 1 := by rw [div_le_one d0]; unfold f2L at L0; linarith
  have g3 : (b - 1) * x * σ ^ 2 ≤ 2 := by have := mul_nonneg x0.le (sq_nonneg σ); have := h.sb; linarith
  have g4 : 0 ≤ (b - 1) * x * σ ^ 2 := mul_nonneg (mul_nonneg (by linarith) x0.le) (sq_nonneg σ)
  have m1 := mul_le_mul g1 g2 (div_nonneg (mul_nonneg (by linarith) x0.le) d0.le) zero_le_one
  have m2 := mul_le_mul m1 g3 g4 (by norm_num)
  rw [e]; exact m2.trans (by norm_num)

/-- A state of the steps in pairs. -/
structure F2Zs (a b x : ℝ) (m : ℕ) (n i : ℕ) (K P Q : ℝ) (z : F2Z) : Prop where
  hp : Dw K z.p P
  hq : Dw K z.q Q
  hw : Dw 10 z.w ((b - n) * x * 2 ^ m / (a + 2 * n - 1))
  p0 : 1 / 2 ^ (140 + 4 * i) ≤ P
  p1 : P ≤ 2 ^ (240 + 8 * i)
  q0 : 1 / 2 ^ (140 + 4 * i) ≤ Q
  q1 : Q ≤ 2 ^ (240 + 8 * i)

/-- **One step in pairs.** -/
theorem f2P_ok (β : Bool) (h : F2P c r a b x w s σ m) {k : Binary64} {N i : ℕ} (hN : N ≤ 3) (hi : i ≤ 3) (fk : Fin64 k) (vk : val k = (N + 1 : ℕ)) {K P Q : ℝ} {z : F2Z}
    (hK : K ≤ 2 ^ 20) (hz : F2Zs a b x m (N + 1) i K P Q z) :
    F2Zs a b x m N (i + 1) (K + 4130) (σ * bt a b x N * P + σ ^ 2 * al a b x (N + 1 : ℕ) * Q) P (f2P β c r k z) := by
  obtain ⟨fK, vK⟩ := f2k1 (by omega) fk vk
  obtain ⟨hw, -⟩ := f2w_ok β h (n := N) (by omega) fK vK
  obtain ⟨ha, ra⟩ := f2a_ok β h hN fk vk hz.hw
  obtain ⟨ht, rt⟩ := f2t_ok β h hN fk vk hw
  have lo := h.D.lo N
  have hi' := h.D.hi (n := N) (by omega)
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hz.p0
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) hz.q0
  have A0 : 0 ≤ σ ^ 2 * al a b x (N + 1 : ℕ) := (mul_pos (pow_pos h.D.sp.2 2) (al_pos5 h.D.H (n := N + 1) (by omega) (by omega))).le
  have A1 : σ ^ 2 * al a b x (N + 1 : ℕ) ≤ 8 := by
    have e : σ ^ 2 * al a b x (N + 1 : ℕ) = (N + 1) * ((a + N) / (a + 2 * N + 1)) * ((a + b + N) * x / (a + 2 * N + 1)) * ((b - (N + 1)) * x * σ ^ 2) := by
      have a8 := h.D.H.a8
      have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
      have : 0 < a + 2 * (N : ℝ) + 1 := by linarith
      have d : a + 2 * ((N : ℝ) + 1) - 1 = a + 2 * N + 1 := by ring
      unfold al; push_cast; rw [d]; field_simp; ring
    have a8 := h.D.H.a8
    have b8 := h.D.H.b8
    have x0 := h.D.H.x0
    have L0 := h.D.H.L0
    have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have n3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN
    have d0 : 0 < a + 2 * (N : ℝ) + 1 := by linarith
    have g1 : (a + N) / (a + 2 * N + 1) ≤ 1 := by rw [div_le_one d0]; linarith
    have g2 : (a + b + N) * x / (a + 2 * N + 1) ≤ 1 := by
      rw [div_le_one d0]; unfold f2L at L0; have := mul_le_mul_of_nonneg_left h.D.H.x1.le n0; linarith
    have g3 : (b - (N + 1)) * x * σ ^ 2 ≤ 2 := by
      have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ N + 1 by linarith) x0.le) (sq_nonneg σ)
      have := h.D.sb
      linarith
    have m1 : (N + 1) * ((a + N) / (a + 2 * N + 1)) ≤ 4 * 1 := mul_le_mul (by linarith) g1 (div_nonneg (by linarith) d0.le) (by norm_num)
    have m2 := mul_le_mul m1 g2 (div_nonneg (mul_nonneg (by linarith) x0.le) d0.le) (by norm_num)
    have m3 := mul_le_mul m2 g3 (mul_nonneg (mul_nonneg (by linarith) x0.le) (sq_nonneg σ)) (by norm_num)
    rw [e]; exact m3.trans (by norm_num)
  generalize σ ^ 2 * al a b x (N + 1 : ℕ) = A at *
  generalize σ * bt a b x N = B at *
  have B0 : 0 < B := by linarith
  have e0 : 140 + 4 * (i + 1) = 140 + 4 * i + 4 := by ring
  have e1 : 240 + 8 * (i + 1) = 240 + 8 * i + 8 := by ring
  have p0 := hz.p0
  have p1 := hz.p1
  have q0 := hz.q0
  have q1 := hz.q1
  have t0 : (1 : ℝ) / 2 ^ 152 ≤ 1 / 2 ^ (140 + 4 * i) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have t1 : (2 : ℝ) ^ (240 + 8 * i) ≤ 2 ^ 264 := pow_le_pow_right₀ (by norm_num) (by omega)
  have BP0 : 1 / 16 * P ≤ B * P := mul_le_mul_of_nonneg_right lo P0.le
  have BP1 : B * P ≤ 160 * P := mul_le_mul_of_nonneg_right hi' P0.le
  have AQ0 : 0 ≤ A * Q := mul_nonneg A0 Q0.le
  have AQ1 : A * Q ≤ 8 * Q := mul_le_mul_of_nonneg_right A1 Q0.le
  have big : (2 : ℝ) ^ 264 * 1024 ≤ 2 ^ 700 := by norm_num
  have big2 : (2 : ℝ) ^ 700 ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have one : (1 : ℝ) ≤ 2 ^ 264 := one_le_pow₀ (by norm_num)
  have m1 := Dw.mulP β ht hz.hp (by norm_num) (hK.trans (by norm_num)) (M := 2 ^ 264 * 1024) (by linarith) big (by rw [abs_of_pos B0]; linarith)
      (by rw [abs_of_pos P0]; linarith)
    (by rw [abs_of_pos (mul_pos B0 P0)]; linarith)
  have m2 := Dw.mulP β ha hz.hq (by norm_num) (hK.trans (by norm_num)) (M := 2 ^ 264 * 1024) (by linarith) big (by rw [abs_of_nonneg A0]; linarith)
      (by rw [abs_of_pos Q0]; linarith)
    (by rw [abs_of_nonneg AQ0]; linarith)
  rw [abs_of_pos (mul_pos B0 P0)] at m1
  rw [abs_of_nonneg AQ0] at m2
  have m3 := (Da.pos (k := K + 4128) m1 m2 (mul_pos B0 P0).le AQ0 (by norm_num at hK ⊢; linarith) (by
    have g : (2 : ℝ) ^ 264 * 1024 / 2 ^ 870 ≤ 1 / 2 ^ 100 * (1 / 16 * (1 / 2 ^ 152)) := by norm_num
    have g' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (t0.trans p0) (show (0 : ℝ) ≤ 1 / 16 by norm_num)).trans BP0)
        (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
    rw [show (4120 + K + 3) / 2 ^ 100 * (B * P) = 4123 * (1 / 2 ^ 100 * (B * P)) + K * (1 / 2 ^ 100 * (B * P)) by ring,
      show (31 + K + 3) / 2 ^ 100 * (A * Q) = 34 * (1 / 2 ^ 100 * (A * Q)) + K * (1 / 2 ^ 100 * (A * Q)) by ring,
      show (K + 4128) / 2 ^ 100 * (B * P + A * Q) = 4128 * (1 / 2 ^ 100 * (B * P)) + 4128 * (1 / 2 ^ 100 * (A * Q)) + K * (1 / 2 ^ 100 * (B * P)) + K * (1 / 2 ^ 100 *
          (A * Q)) by ring]
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity) AQ0
    linarith) (by linarith)).1
  have d0 : (1 : ℝ) / 2 ^ (140 + 4 * i + 4) = 1 / 16 * (1 / 2 ^ (140 + 4 * i)) := by rw [pow_add]; ring
  have d1 : (2 : ℝ) ^ (240 + 8 * i + 8) = 256 * 2 ^ (240 + 8 * i) := by rw [pow_add]; ring
  refine ⟨m3.mono (by linarith), hz.hp.mono (by linarith), hw, ?_, ?_, ?_, ?_⟩
  · rw [e0, d0]; linarith
  · rw [e1, d1]; linarith
  · rw [e0, d0]; linarith [show (0 : ℝ) < 1 / 2 ^ (140 + 4 * i) by positivity]
  · rw [e1, d1]; linarith

/-- A quotient from its denominator. -/
private theorem quot_near {T R0 R1 V : ℝ} (hT : 0 < T) (h1 : 0 < R1) (V0 : 0 ≤ V) (V1 : V ≤ 1 / 2 ^ 40) (h : |R0 - T * R1| ≤ V * (T * R1)) :
    0 < R0 ∧ |R1 / R0 - 1 / T| ≤ (1 + 1 / 2 ^ 30) * V * (1 / T) := by
  have P := mul_pos hT h1
  have q := mul_le_mul_of_nonneg_right V1 P.le
  have l := (abs_le.1 h).1
  have l' : (1 - 1 / 2 ^ 40) * (T * R1) ≤ R0 := by linarith
  have r0 : 0 < R0 := lt_of_lt_of_le (mul_pos (by norm_num) P) l'
  refine ⟨r0, ?_⟩
  rw [div_sub_div _ _ r0.ne' hT.ne', abs_div, abs_of_pos (mul_pos r0 hT), show R1 * T - R0 * 1 = -(R0 - T * R1) by ring, abs_neg, div_le_iff₀ (mul_pos r0 hT)]
  refine h.trans ?_
  rw [show (1 + 1 / 2 ^ 30) * V * (1 / T) * (R0 * T) = V * ((1 + 1 / 2 ^ 30) * R0) by field_simp]
  exact mul_le_mul_of_nonneg_left (by norm_num at l' ⊢; linarith) V0

/-- The end in reals. -/
private theorem f2_end {T0 T1 T2 T3 T4 T5 B0 B1 B2 B3 A1 A2 A3 A4 A5 p q C4 C5 R3 R2 R1 : ℝ} (t0 : 0 < T0) (t1 : 0 < T1) (t2 : 0 < T2) (t3 : 0 < T3) (t4 : 0 < T4)
    (t5 : 0 < T5) (b1 : 0 < B1) (b2 : 0 < B2) (b3 : 0 < B3) (a1 : 0 < A1) (a2 : 0 < A2) (a3 : 0 < A3) (a4 : 0 < A4) (a5 : 0 < A5)
    (e3 : T3 * T4 = B3 * T4 + A4) (e2 : T2 * T3 = B2 * T3 + A3) (e1 : T1 * T2 = B1 * T2 + A2) (e0 : T0 * T1 = B0 * T1 + A1) (q0 : 0 < q)
    (hd : |p - T4 * q| * (T4 * T5) ≤ 1 / 2 ^ 53 * (136 / 10 * (T4 * T5) + 43 * A5) * (T4 * q)) (h5 : A5 ≤ 2 * (T4 * T5))
    (W4 : A1 * A2 * A3 * A4 ≤ C4 * (T0 * T1 * (T1 * T2) * (T2 * T3) * (T3 * T4)))
    (W5 : A1 * A2 * A3 * A4 * A5 ≤ C5 * (T0 * T1 * (T1 * T2) * (T2 * T3) * (T3 * T4) * (T4 * T5))) (V0 : 0 ≤ 136 / 10 * C4 + 43 * C5) (V1 : 136 / 10 * C4 + 43 * C5 ≤ 6)
    (r3 : R3 = B3 * p + A4 * q) (r2 : R2 = B2 * R3 + A3 * p) (r1 : R1 = B1 * R2 + A2 * R3) :
    |R1 / (B0 * R1 + A1 * R2) - 1 / T0| ≤ (1 + 1 / 2 ^ 28) * (1 / 2 ^ 53 * (136 / 10 * C4 + 43 * C5)) * (1 / T0) := by
  have tt : 0 < T4 * T5 := mul_pos t4 t5
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / 2 ^ 53 * (136 / 10 + 43 * (A5 / (T4 * T5))) := ⟨_, rfl⟩
  have k5 : A5 / (T4 * T5) ≤ 2 := by rw [div_le_iff₀ tt]; exact h5
  have hd' : |p - T4 * q| ≤ ε * (T4 * q) := by
    refine le_of_mul_le_mul_right (hd.trans (le_of_eq ?_)) tt
    rw [hε]; field_simp
  have ε1 : ε ≤ 1 / 2 ^ 40 := by rw [hε]; norm_num; linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 / 2 ^ 53 * (136 / 10 * C4 + 43 * C5) := ⟨_, rfl⟩
  have v0 : 0 ≤ V := by rw [hV]; positivity
  have key : A1 * A2 * A3 * A4 * ε ≤ V * (T0 * T1 * (T1 * T2) * (T2 * T3) * (T3 * T4)) := by
    have w : A1 * A2 * A3 * A4 * (A5 / (T4 * T5)) ≤ C5 * (T0 * T1 * (T1 * T2) * (T2 * T3) * (T3 * T4)) := by
      rw [← mul_div_assoc, div_le_iff₀ tt, mul_assoc C5]; exact W5
    rw [hε, hV, show A1 * A2 * A3 * A4 * (1 / 2 ^ 53 * (136 / 10 + 43 * (A5 / (T4 * T5)))) =
      1 / 2 ^ 53 * (136 / 10 * (A1 * A2 * A3 * A4) + 43 * (A1 * A2 * A3 * A4 * (A5 / (T4 * T5)))) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ (136 / 10 * C4 + 43 * C5) * (T0 * T1 * (T1 * T2) * (T2 * T3) * (T3 * T4)) by linarith) (by positivity))
        (le_of_eq (by ring))
  obtain ⟨m1, -, m3⟩ := f2_moeb t0 t1 t2 t3 t4 b1 b2 b3 a1 a2 a3 a4 e3 e2 e1 e0 q0 hd' ε1 key r3 r2 r1 v0
  have R1p : 0 < R1 := lt_of_lt_of_le (mul_pos (by norm_num) (by positivity)) m1
  have V2 : V ≤ 6 / 2 ^ 53 := by rw [hV]; norm_num; linarith
  obtain ⟨-, n⟩ := quot_near t0 R1p (V := (1 + 1 / 2 ^ 30) * V) (by positivity) (by norm_num at V2 ⊢; linarith) m3
  rw [← hV]
  refine n.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  norm_num; linarith

/-- The error of `f2Q`. -/
noncomputable def f2V (a b : ℝ) : ℝ := if a ≤ b then 406 / 100 else 527 / 100

/-- **The fraction as computed.** -/
theorem f2Q_ok (β : Bool) (h : F2P c r a b x w s σ m) :
    Da (f2V a b / 2 ^ 53 * (1 / f2U a b x σ 26)) (f2Q β c r (f2DL β c).1 (f2DL β c).2) (1 / f2U a b x σ 26) ∧ 1 / 1024 ≤ 1 / f2U a b x σ 26 ∧
      1 / f2U a b x σ 26 ≤ 32 := by
  have H := h.D.H
  obtain ⟨-, σp⟩ := h.D.sp
  have σ2 : 0 < σ ^ 2 := pow_pos σp 2
  obtain ⟨fp, fq, p0, p1, q0, q1, hd⟩ := f2L_ok β h.D
  generalize hP : (f2DL β c).1 = P at *
  generalize hQ : (f2DL β c).2 = Q at *
  clear hP hQ
  -- the exact tails
  have T : ∀ i ≤ 26, 0 < f2U a b x σ i := fun i hi => mul_pos σp (f2T_pos H hi)
  have B : ∀ n : ℕ, 0 < σ * bt a b x n := fun n => mul_pos σp (f2bt_pos H n)
  have A : ∀ n : ℕ, 1 ≤ n → n ≤ 5 → 0 < σ ^ 2 * al a b x n := fun n h1 h5 => mul_pos σ2 (al_pos5 H h1 h5)
  have M : ∀ i < 26, f2U a b x σ (i + 1) * f2U a b x σ i = σ * bt a b x (25 - i : ℕ) * f2U a b x σ i + σ ^ 2 * al a b x (26 - i : ℕ) := fun i hi => by
    have := f2T_mul H hi
    unfold f2U; linear_combination σ ^ 2 * this
  have e3 : f2U a b x σ 23 * f2U a b x σ 22 = σ * bt a b x (3 : ℕ) * f2U a b x σ 22 + σ ^ 2 * al a b x (4 : ℕ) := M 22 (by norm_num)
  have e2 : f2U a b x σ 24 * f2U a b x σ 23 = σ * bt a b x (2 : ℕ) * f2U a b x σ 23 + σ ^ 2 * al a b x (3 : ℕ) := M 23 (by norm_num)
  have e1 : f2U a b x σ 25 * f2U a b x σ 24 = σ * bt a b x (1 : ℕ) * f2U a b x σ 24 + σ ^ 2 * al a b x (2 : ℕ) := M 24 (by norm_num)
  have e0 : f2U a b x σ 26 * f2U a b x σ 25 = σ * bt a b x (0 : ℕ) * f2U a b x σ 25 + σ ^ 2 * al a b x (1 : ℕ) := M 25 (by norm_num)
  obtain ⟨C4, C5, W4, W5, hV⟩ : ∃ C4 C5 : ℝ,
      al a b x (1 : ℕ) * al a b x (2 : ℕ) * al a b x (3 : ℕ) * al a b x (4 : ℕ) ≤
        C4 * ((f2T a b x 26 * f2T a b x 25) * (f2T a b x 25 * f2T a b x 24) * (f2T a b x 24 * f2T a b x 23) * (f2T a b x 23 * f2T a b x 22)) ∧
      al a b x (1 : ℕ) * al a b x (2 : ℕ) * al a b x (3 : ℕ) * al a b x (4 : ℕ) * al a b x (5 : ℕ) ≤
        C5 * ((f2T a b x 26 * f2T a b x 25) * (f2T a b x 25 * f2T a b x 24) * (f2T a b x 24 * f2T a b x 23) * (f2T a b x 23 * f2T a b x 22) *
          (f2T a b x 22 * f2T a b x 21)) ∧ 0 ≤ 136 / 10 * C4 + 43 * C5 ∧ 136 / 10 * C4 + 43 * C5 ≤ f2V a b - 1 / 1000 ∧ f2V a b ≤ 6 := by
    unfold f2V
    by_cases hab : a ≤ b
    · exact ⟨_, _, f2w4 H (Or.inr ⟨hab, rfl⟩), f2w5 H (Or.inr ⟨hab, rfl⟩), by norm_num, by rw [ite_eq_left hab]; norm_num, by rw [ite_eq_left hab]; norm_num⟩
    · exact ⟨_, _, f2w4 H (Or.inl rfl), f2w5 H (Or.inl rfl), by norm_num, by rw [ite_eq_right hab]; norm_num, by rw [ite_eq_right hab]; norm_num⟩
  obtain ⟨V0, V1, V2⟩ := hV
  obtain ⟨V, hVe⟩ : ∃ V, V = 1 / 2 ^ 53 * (136 / 10 * C4 + 43 * C5) := ⟨_, rfl⟩
  have W5' : σ ^ 2 * al a b x (1 : ℕ) * (σ ^ 2 * al a b x (2 : ℕ)) * (σ ^ 2 * al a b x (3 : ℕ)) * (σ ^ 2 * al a b x (4 : ℕ)) * (σ ^ 2 * al a b x (5 : ℕ)) ≤
      C5 * ((f2U a b x σ 26 * f2U a b x σ 25) * (f2U a b x σ 25 * f2U a b x σ 24) * (f2U a b x σ 24 * f2U a b x σ 23) * (f2U a b x σ 23 * f2U a b x σ 22) *
          (f2U a b x σ 22 * f2U a b x σ 21)) := by
    have := mul_le_mul_of_nonneg_left W5 (pow_pos σp 10).le
    unfold f2U
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have W4' : σ ^ 2 * al a b x (1 : ℕ) * (σ ^ 2 * al a b x (2 : ℕ)) * (σ ^ 2 * al a b x (3 : ℕ)) * (σ ^ 2 * al a b x (4 : ℕ)) ≤
      C4 * ((f2U a b x σ 26 * f2U a b x σ 25) * (f2U a b x σ 25 * f2U a b x σ 24) * (f2U a b x σ 24 * f2U a b x σ 23) * (f2U a b x σ 23 * f2U a b x σ 22)) := by
    have := mul_le_mul_of_nonneg_left W4 (pow_pos σp 8).le
    unfold f2U
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have A5' : σ ^ 2 * al a b x (5 : ℕ) ≤ 2 * (f2U a b x σ 22 * f2U a b x σ 21) := by
    obtain ⟨-, -, -, -, q, -⟩ := f2sz h.D (i := 21) le_rfl
    exact (le_abs_self _).trans q
  -- the doubles
  have z4 : F2Zs a b x m 4 0 0 (val P) (val Q) ⟨(P, d64 0), (Q, d64 0), f2w β c r.xs (dK 4)⟩ := by
    obtain ⟨f4, v4⟩ := dK_ok (k := 4) (by norm_num)
    exact ⟨(Dw.single fp d64_zero.1 d64_zero.2).1, (Dw.single fq d64_zero.1 d64_zero.2).1, (f2w_ok β h (n := 4) le_rfl f4 v4).1, p0, p1, q0, q1⟩
  obtain ⟨k4, v4⟩ := dK_ok (k := 4) (by norm_num)
  obtain ⟨k3, v3⟩ := dK_ok (k := 3) (by norm_num)
  obtain ⟨k2, v2⟩ := dK_ok (k := 2) (by norm_num)
  obtain ⟨k1, v1⟩ := dK_ok (k := 1) (by norm_num)
  have z3 := f2P_ok β h (N := 3) (i := 0) (by norm_num) (by norm_num) k4 v4 (by norm_num) z4
  have z2 := f2P_ok β h (N := 2) (i := 1) (by norm_num) (by norm_num) k3 v3 (by norm_num) z3
  have z1 := f2P_ok β h (N := 1) (i := 2) (by norm_num) (by norm_num) k2 v2 (by norm_num) z2
  have z0 := f2P_ok β h (N := 0) (i := 3) (by norm_num) (by norm_num) k1 v1 (by norm_num) z1
  unfold f2Q
  dsimp only
  generalize f2P β c r (dK 1) (f2P β c r (dK 2) (f2P β c r (dK 3) (f2P β c r (dK 4) ⟨(P, d64 0), (Q, d64 0), f2w β c r.xs (dK 4)⟩))) = Z at *
  have q00 : 0 < val Q := lt_of_lt_of_le (by positivity) q0
  have hz1 := z0.hp
  have hz2 := z0.hq
  have r10 := z0.q0
  have r11 := z0.q1
  have r00 := z0.p0
  have r01 := z0.p1
  clear z0 z1 z2 z3 z4 W4 W5 M
  change Dw _ Z.p (σ * bt a b x (0 : ℕ) * (σ * bt a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) +
    σ ^ 2 * al a b x (3 : ℕ) * val P) + σ ^ 2 * al a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q)) +
    σ ^ 2 * al a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x (3 : ℕ) * val P)) at hz1
  have L0 := h.D.lo 0
  have L1 := h.D.lo 1
  have H0 := h.D.hi (n := 0) (by norm_num)
  have t0 := T 26 (by norm_num)
  have t1 := T 25 (by norm_num)
  have t2 := T 24 (by norm_num)
  have t3 := T 23 (by norm_num)
  have t4 := T 22 (by norm_num)
  have t5 := T 21 (by norm_num)
  have a1 := A 1 (by norm_num) (by norm_num)
  have a2 := A 2 (by norm_num) (by norm_num)
  have a3 := A 3 (by norm_num) (by norm_num)
  have a4 := A 4 (by norm_num) (by norm_num)
  have a5 := A 5 (by norm_num) (by norm_num)
  have b0 := B 0
  have b1 := B 1
  have b2 := B 2
  have b3 := B 3
  have A1' := f2A1_le h.D
  clear A B T
  change Dw _ Z.q (σ * bt a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x (3 : ℕ) * val P)
      + σ ^ 2 * al a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q)) at hz2
  change (1 : ℝ) / 2 ^ 156 ≤ (σ * bt a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x
      (3 : ℕ) * val P) + σ ^ 2 * al a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q)) at r10
  change (σ * bt a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x (3 : ℕ) * val P) + σ ^ 2 *
      al a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q)) ≤ (2 : ℝ) ^ 272 at r11
  change (1 : ℝ) / 2 ^ 156 ≤ (σ * bt a b x (0 : ℕ) * (σ * bt a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) +
      σ ^ 2 * al a b x (3 : ℕ) * val P) + σ ^ 2 * al a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q)) + σ ^ 2 * al a b x (1 : ℕ) *
      (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x (3 : ℕ) * val P)) at r00
  change (σ * bt a b x (0 : ℕ) * (σ * bt a b x (1 : ℕ) * (σ * bt a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x
      (3 : ℕ) * val P) + σ ^ 2 * al a b x (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q)) + σ ^ 2 * al a b x (1 : ℕ) * (σ * bt a b x
      (2 : ℕ) * (σ * bt a b x (3 : ℕ) * val P + σ ^ 2 * al a b x (4 : ℕ) * val Q) + σ ^ 2 * al a b x (3 : ℕ) * val P)) ≤ (2 : ℝ) ^ 272 at r01
  generalize σ * bt a b x (0 : ℕ) = B0 at *
  generalize σ * bt a b x (1 : ℕ) = B1 at *
  generalize σ * bt a b x (2 : ℕ) = B2 at *
  generalize σ * bt a b x (3 : ℕ) = B3 at *
  generalize σ ^ 2 * al a b x (1 : ℕ) = A1 at *
  generalize σ ^ 2 * al a b x (2 : ℕ) = A2 at *
  generalize σ ^ 2 * al a b x (3 : ℕ) = A3 at *
  generalize σ ^ 2 * al a b x (4 : ℕ) = A4 at *
  generalize σ ^ 2 * al a b x (5 : ℕ) = A5 at *
  have E := f2_end t0 t1 t2 t3 t4 t5 b1 b2 b3 a1 a2 a3 a4 a5 e3 e2 e1 e0 q00 hd A5' W4' W5' V0 (by linarith) rfl rfl rfl
  have U0 : 1 / 16 ≤ f2U a b x σ 26 := by
    have : 1 / 16 * f2U a b x σ 25 ≤ f2U a b x σ 26 * f2U a b x σ 25 := by rw [e0]; have := mul_le_mul_of_nonneg_right L0 t1.le; linarith
    exact le_of_mul_le_mul_right this t1
  have U1 : f2U a b x σ 26 ≤ 1024 := by
    have q1 : 1 / 16 * f2U a b x σ 24 ≤ f2U a b x σ 25 * f2U a b x σ 24 := by rw [e1]; have := mul_le_mul_of_nonneg_right L1 t2.le; linarith
    have q2 := le_of_mul_le_mul_right q1 t2
    have q3 : f2U a b x σ 26 * f2U a b x σ 25 ≤ 1024 * f2U a b x σ 25 := by
      rw [e0]; have := mul_le_mul_of_nonneg_right H0 t1.le
      linarith
    exact le_of_mul_le_mul_right q3 t1
  have i0 : 1 / 1024 ≤ 1 / f2U a b x σ 26 := one_div_le_one_div_of_le t0 U1
  have i1 : 1 / f2U a b x σ 26 ≤ 32 := by rw [div_le_iff₀ t0]; linarith
  refine ⟨?_, i0, i1⟩
  generalize 1 / f2U a b x σ 26 = I at *
  generalize B1 * (B2 * (B3 * val P + A4 * val Q) + A3 * val P) + A2 * (B3 * val P + A4 * val Q) = R1 at *
  generalize B0 * R1 + A1 * (B2 * (B3 * val P + A4 * val Q) + A3 * val P) = R0 at *
  have I0 : 0 < I := by linarith
  have E' : |R1 / R0 - I| ≤ (f2V a b - 1 / 2000) / 2 ^ 53 * I := by
    refine E.trans (mul_le_mul_of_nonneg_right ?_ I0.le)
    norm_num at V0 V1 ⊢; linarith
  have n1 : |R1 / R0 - I| ≤ 1 / 2 * I := by
    refine E'.trans (mul_le_mul_of_nonneg_right ?_ I0.le)
    norm_num; linarith
  obtain ⟨n2, n3⟩ := abs_le.1 n1
  have rq := (Dw.div β hz2 hz1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Rg.of (le_trans (by norm_num) r10) (r11.trans (by norm_num)))
    (Rg.of (le_trans (by norm_num) r00) (r01.trans (by norm_num)))
    (Rg.of (le_trans (show (1 : ℝ) / 2 ^ 890 ≤ 1 / 2048 by norm_num) (by linarith)) (le_trans (show R1 / R0 ≤ 48 by linarith) (by norm_num)))).1
  rw [Dw, abs_of_pos (show 0 < R1 / R0 by linarith)] at rq
  refine (Da.to rq E').mono ?_
  generalize R1 / R0 = ρ at *
  norm_num; linarith

end Mathri.Special.BetaincReg.F64
