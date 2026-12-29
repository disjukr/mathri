/-
The core of `ellint_3f`: from `c = |cos r|`, `q = 1 - m sin²r`, `s2 = sin²r`, `m = k²`, `m1 = 1 - m`, a parameter `N < 1` with `N² ≤ m`,
`p = 1 - N sin²r` and `Ks = N(1 - N)(N - m) sin⁶r`, both `F(r)/sin r` and `X(N, r)/(N sin³r)` (`corP`, `corP_spec`): three halvings of the
angle, or six for `q < 0.05`.
-/
module

public import Mathri.Special.Ellint3.F32.End
public import Mathri.Special.Ellint3.F32.Rc
import Mathri.Special.Real.EllSerT
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.EllSer Mathri.Special.Ellint1.F32 FloatLib.Floats
open Mathri.Special.Ellint2.F32 (one_le_zs c5_ap)

/-- One arm, of `n + 1` halvings: `F/s` and `B`. -/
def armP (b : Bool) (R : Binary64 → Binary64 → Binary64) (n C C5 : ℕ) (c q s2 m m1 N p Ks : Binary64) : Binary64 × Binary64 :=
  let s := halvP R Ks n c (ExecFloat.Binary.sqrt q) p
  (endF (fun t => p3 b t m m1) C (s.x, s.y, s.z) s2, endP (fun t => je b t m N) C5 s s2)

def corP (b : Bool) (c q s2 m m1 N p Ks : Binary64) : Binary64 × Binary64 :=
  if q < d64 0x3fa999999999999a then armP b (rcG b) 5 0x405bb67ae8584caa 0x40865c55827df1d2 c q s2 m m1 N p Ks
  else armP b (rcH b) 2 0x402bb67ae8584caa 0x40565c55827df1d2 c q s2 m m1 N p Ks

variable {m σ N : ℝ} {c q s2 mf m1 Nf p Ks : Binary64}

/-- What the arguments approximate. -/
structure CorP (m σ N : ℝ) (c q s2 mf m1 Nf p Ks : Binary64) : Prop extends CorIn m σ c q s2 mf m1 where
  hN : N < 1
  hNm : N ^ 2 ≤ m
  fN : Fin64 Nf
  eN : |val Nf - N| ≤ 1 / 2 ^ 50
  hp : Ap 8192 140 p (1 - N * σ)
  hK : KsOK Ks N m σ

theorem CorP.N1 (h : CorP m σ N c q s2 mf m1 Nf p Ks) : |N| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by have := h.hNm; have := h.st.m1; nlinarith only [h.hNm, h.st.m1])

/-- What a core gives. -/
structure CorOut (m σ N : ℝ) (r : Binary64 × Binary64) (F B V : ℝ) : Prop where
  eF : incF m (Real.arcsin √σ) = √σ * F
  eX : incX N m (Real.arcsin √σ) = N * σ * √σ * B
  F1 : 1 ≤ F
  F2 : F ≤ 21
  fF : Fin64 r.1
  hF : |val r.1 - F| ≤ 4 / 10 ^ 10 * F
  hV : Ap 540012 300 r.2 V
  hB : |V - B| ≤ 9 / 10 ^ 10

private theorem ser_one {a b : ℝ} {X Y : ℚ} (h : LeL [a, b] [X, Y]) (hb : bdM [X, Y] (serF3.tail) ≤ 1 / 10) : |itM [a, b] 0 serF3 - 1| ≤ 2 / 100 := by
  have := itM_le h 0 2 (l := serF3.tail) (by decide)
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb' this
  rw [show serF3 = (1, [0, 0], 0) :: serF3.tail from rfl, itM_cons,
    show ((1 : ℚ) : ℝ) * mon [a, b] [0, 0] / (2 * ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) = 1 by norm_num [mon], add_sub_cancel_left]
  refine this.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hb']

private theorem serP_third {a b c d : ℝ} {X Y Z U : ℚ} (h : LeL [a, b, c, d] [X, Y, Z, U]) (hb : bdM [X, Y, Z, U] (serP.tail) ≤ 1 / 10) :
    3 / 10 ≤ itM [a, b, c, d] 2 serP ∧ itM [a, b, c, d] 2 serP ≤ 4 / 10 := by
  have := itM_le h 2 2 (l := serP.tail) (by decide)
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb' this
  rw [show serP = (1, [0, 0, 0, 0], 0) :: serP.tail from rfl, itM_cons,
    show ((1 : ℚ) : ℝ) * mon [a, b, c, d] [0, 0, 0, 0] / (2 * ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + 1) = 1 / 3 by norm_num [mon]]
  have t := this.trans (show _ ≤ (1 / 70 : ℝ) by rw [div_le_iff₀ (by norm_num)]; linarith only [hb'])
  have t := abs_le.1 t
  constructor <;> linarith only [t.1, t.2]

private theorem ab_le {T t : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (T0 : 0 ≤ T) (hT : T ≤ t) :
    |3 * (1 - m + m ^ 2) * T ^ 2| ≤ 3 * t ^ 2 ∧ |(2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3| ≤ 2 * t ^ 3 := by
  have p2 := pow_le_pow_left₀ T0 hT 2
  have p3 := pow_le_pow_left₀ T0 hT 3
  have q0 : 0 ≤ 1 - m + m ^ 2 := by nlinarith only [m0, m1]
  have q1 : 1 - m + m ^ 2 ≤ 1 := by nlinarith only [m0, m1]
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [q1]) p2 (by positivity) (by norm_num)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg T0 3)]
    refine mul_le_mul ?_ p3 (by positivity) (by norm_num)
    have e : (2 - m) * (1 - 2 * m) * (1 + m) = (2 + m * (1 - m)) * (1 - 2 * m) := by ring
    have a0 := mul_nonneg m0 (sub_nonneg.2 m1)
    rw [e, abs_le]
    constructor
    · nlinarith only [mul_nonneg a0 m0, mul_nonneg a0 (sub_nonneg.2 m1), m1, m0, a0]
    · nlinarith only [mul_nonneg a0 m0, mul_nonneg a0 (sub_nonneg.2 m1), m1, m0, a0]

/-- The first half of an arm. -/
private theorem armF' (b : Bool) (h : CorIn m σ c q s2 mf m1) (s0 : 0 < σ) {n C : ℕ} {k ks : ℝ} {j ns : ℕ} {s : St5}
    (H : StOK N m σ (n + 1) k ks j ns s) (k0 : 0 ≤ k) (hk : k ≤ 10000) (hj : j ≤ 75) (hj' : 8 ≤ j) {δ t : ℝ} {X Y : ℚ}
    (hC : Ap 1 8 (d64 C) (2 ^ (n + 1) * √3)) (t0 : 0 < t) (t1 : t ≤ 18 / 100)
    (hz : 1 / t ≤ 3 * zs m σ (n + 1) - (1 + m) * σ) (hR : (2 ^ (n + 1) * √3) ^ 2 ≤ 400 * (3 * zs m σ (n + 1) - (1 + m) * σ))
    (hX : 3 * t ^ 2 ≤ X) (hY : 2 * t ^ 3 ≤ Y)
    (hs : ∀ a b : ℝ, LeL [a, b] [X, Y] → |(∫ w in (0 : ℝ)..1, w ^ 0 * (√(1 - (a * (w ^ 2) ^ 2 + b * (w ^ 2) ^ 3)))⁻¹) - itM [a, b] 0 serF3| ≤ δ)
    (hδ : δ ≤ 3 / 10 ^ 10) (hb : bdM [X, Y] (serF3.tail) ≤ 1 / 10) :
    ∃ F, incF m (Real.arcsin √σ) = √σ * F ∧ 1 ≤ F ∧ F ≤ 21 ∧ Fin64 (endF (fun t => p3 b t mf m1) C (s.x, s.y, s.z) s2) ∧
      |val (endF (fun t => p3 b t mf m1) C (s.x, s.y, s.z) s2) - F| ≤ 4 / 10 ^ 10 * F := by
  have hx := zs_lt h.st n
  have e := F_ser h.st n rfl
  have m0 := h.st.m0
  have m1' := h.st.m1
  set Δ := 3 * zs m σ (n + 1) - (1 + m) * σ with hΔ
  set T := σ / Δ with hT
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hz
  have T0 : 0 ≤ T := div_nonneg h.st.s0 Δ0.le
  have T1 : T ≤ t := by
    rw [hT, div_le_iff₀ Δ0]
    rw [div_le_iff₀ t0] at hz
    linarith only [hz, h.st.x]
  obtain ⟨b1, b2⟩ := ab_le m0 m1' T0 T1
  have L : LeL [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] [X, Y] := ⟨b1.trans hX, b2.trans hY, trivial⟩
  have k1 := hs _ _ L
  have k2 := abs_le.1 (ser_one L hb)
  set Pv := itM [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] 0 serF3
  set I := ∫ w in (0 : ℝ)..1, w ^ 0 *
    (√(1 - (3 * (1 - m + m ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3 * (w ^ 2) ^ 3)))⁻¹
  have R1 : 2 ^ (n + 1) * √3 / √Δ ≤ 20 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 Δ0), ← Real.sqrt_sq (by positivity : 0 ≤ 2 ^ (n + 1) * √3),
      show (20 : ℝ) = √(20 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (hR.trans (by norm_num))
  have E := endF_spec (P := fun t => p3 b t mf m1) (C := C) (n := n + 1) (Pv := Pv) (r := (s.x, s.y, s.z)) H.tri h.hs hC hx k0 hk hj hj' hΔ hT (T1.trans t1)
    (fun u fu hu => p3_spec b ⟨fu, h.fm, h.f1, T0, T1.trans t1, hu, h.em, m0, m1', h.e1⟩) (by linarith only [k2.1]) (by linarith only [k2.2]) rfl R1
  set R := 2 ^ (n + 1) * √3 / √Δ
  have R0 : 0 ≤ R := by positivity
  have F1 := one_le_F h.st s0 e
  have a1 : |R * Pv - R * I| ≤ R * (3 / 10 ^ 10) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg R0, abs_sub_comm]; exact mul_le_mul_of_nonneg_left (k1.trans hδ) R0
  have a2 := abs_le.1 (k1.trans hδ)
  have a3 : R * (979 / 1000) ≤ R * I := mul_le_mul_of_nonneg_left (by linarith only [a2.1, k2.1]) R0
  have a4 : R * I ≤ R * (1021 / 1000) := mul_le_mul_of_nonneg_left (by linarith only [a2.2, k2.2]) R0
  have a5 : R * Pv ≤ R * (102 / 100) := mul_le_mul_of_nonneg_left (by linarith only [k2.2]) R0
  refine ⟨R * I, e, F1, by linarith only [a4, R1], E.1, (abs_sub_le _ (R * Pv) _).trans ?_⟩
  linarith only [E.2, a1, a3, a5, R0]

/-- The second half. -/
private theorem armX (b : Bool) (h : CorP m σ N c q s2 mf m1 Nf p Ks) (s0 : 0 < σ) {n C5 : ℕ} {k ks : ℝ} {j ns : ℕ} {s : St5}
    (H : StOK N m σ (n + 1) k ks j ns s) (k0 : 0 ≤ k) (hk : k ≤ 10000) (hj : j ≤ 70) (hks : 540000 ≤ ks) (hks' : ks ≤ 540008) (hns : 240 ≤ ns) (hns' : ns ≤ 298)
    {δ t κ : ℝ} {X2 X3 X4 X5 : ℚ} (hC : Ap 1 12 (d64 C5) (2 ^ (n + 1) * (5 * √5))) (t0 : 0 < t) (t1 : t ≤ 273 / 10000)
    (hz : 1 / t ≤ 5 * zs m σ (n + 1) - (1 + m + 2 * N) * σ) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 3 / 2)
    (hK : (2 ^ (n + 1) * (5 * √5)) ^ 2 ≤ κ ^ 2 * (5 * zs m σ (n + 1) - (1 + m + 2 * N) * σ) ^ 3)
    (hL : ∀ T β : ℝ, β = (1 + m + 2 * N) / 5 → 0 ≤ T → T ≤ 5 * t →
      LeL [eE2 N m β * T ^ 2, eE3 N m β * T ^ 3, eE4 N m β * T ^ 4, eE5 N m β * T ^ 5] [X2, X3, X4, X5])
    (hs : ∀ a b c d : ℝ, LeL [a, b, c, d] [X2, X3, X4, X5] → |(∫ w in (0 : ℝ)..1, w ^ 2 * (√(1 - (-(a * (w ^ 2) ^ 2 + b * (w ^ 2) ^ 3 +
      c * (w ^ 2) ^ 4 + d * (w ^ 2) ^ 5))))⁻¹) - itM [a, b, c, d] 2 serP| ≤ δ)
    (hδ : κ * δ + 1 / 2 ^ 35 ≤ 9 / 10 ^ 10) (hb : bdM [X2, X3, X4, X5] (serP.tail) ≤ 1 / 10) :
    ∃ B V, incX N m (Real.arcsin √σ) = N * σ * √σ * B ∧ Ap 540012 300 (endP (fun t => je b t mf Nf) C5 s s2) V ∧ |V - B| ≤ 9 / 10 ^ 10 := by
  have hx := zs_lt h.st n
  have r5 := Real.sqrt_nonneg 5
  set W := 5 * zs m σ (n + 1) - (1 + m + 2 * N) * σ with hW
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) hz
  have e := X_ser h.st s0 h.hN h.hNm n hW W0
  set T := σ / W with hT
  have T0 : 0 ≤ T := div_nonneg h.st.s0 W0.le
  have T1 : T ≤ t := by
    rw [hT, div_le_iff₀ W0]
    rw [div_le_iff₀ t0] at hz
    linarith only [hz, h.st.x]
  have L := hL (5 * T) _ rfl (by positivity) (by linarith only [T1])
  have k1 := hs _ _ _ _ L
  obtain ⟨q0, q1⟩ := serP_third L hb
  have K1 : 2 ^ (n + 1) * (5 * √5) / (W * √W) ≤ κ := by
    have rw0 := Real.sqrt_pos.2 W0
    rw [div_le_iff₀ (mul_pos W0 rw0)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow κ, mul_pow W, Real.sq_sqrt W0.le, ← pow_succ]; exact hK
  obtain ⟨V, a, v⟩ := endP_spec (Q := fun t => je b t mf Nf) (n := n + 1) H h.hs hC hx h.hN k0 hk hj hks (by norm_num; linarith only [hks']) hns (by omega) hW hT (T1.trans t1)
    (fun u fu hu => je_spec b fu h.fm h.fN T0 (T1.trans t1) hu h.em h.eN h.N1 h.st.m0 h.st.m1 rfl) q0 q1 rfl (K1.trans κ1)
  refine ⟨_, _, e, a.mono (by linarith only [hks']) (by omega), ?_⟩
  set K := 2 ^ (n + 1) * (5 * √5) / (W * √W)
  have K0 : 0 ≤ K := by positivity
  change |intP N m T - _| ≤ δ at k1
  generalize intP N m T = I at *
  generalize itM _ 2 serP = Qv at *
  have v2 : |K * Qv - K * I| ≤ κ * δ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg K0, abs_sub_comm]
    exact mul_le_mul K1 k1 (abs_nonneg _) κ0
  rw [show 2 * sumR N m σ (n + 1) + V - (2 * sumR N m σ (n + 1) + K * I) = (V - K * Qv) + (K * Qv - K * I) by ring]
  exact (abs_add_le _ _).trans (by linarith only [v, v2, hδ])

/-- The argument of `R_C` stays small. -/
private theorem eZ_all (h : StZ m σ 1) (hN : N < 1) (hNm : N ^ 2 ≤ m) (i : ℕ) :
    eZ N m σ (zs m σ i) ≤ 172 / 1000 ∧ (499 / 10000 ≤ 1 - m * σ → |eZ N m σ (zs m σ i)| ≤ 172 / 1000) := by
  have mo := eZ_mono h hN (one_le_zs h i)
  refine ⟨?_, fun hq => mo.trans (eZ_le h hN hNm (.inr (.inr hq)))⟩
  rcases le_or_gt N 0 with a | a
  · exact (le_abs_self _).trans (mo.trans (eZ_le h hN hNm (.inl a)))
  rcases le_or_gt m N with b | b
  · exact (le_abs_self _).trans (mo.trans (eZ_le h hN hNm (.inr (.inl b))))
  · have k : N * (1 - N) * (N - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a.le (by linarith only [hN])) (by linarith only [b])
    have k2 : 0 ≤ σ * σ * σ * ((1 / dZ N m σ (zs m σ i)) * (1 / dZ N m σ (zs m σ i))) :=
      mul_nonneg (by have := h.s0; positivity) (mul_self_nonneg _)
    have := mul_nonpos_of_nonpos_of_nonneg k k2
    unfold eZ
    linarith only [this]

/-- **The core.** -/
theorem corP_spec (b : Bool) (h : CorP m σ N c q s2 mf m1 Nf p Ks) (s0 : 0 < σ) : ∃ F B V, CorOut m σ N (corP b c q s2 mf m1 Nf p Ks) F B V := by
  have r3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have ms : (1 + m) * σ ≤ 2 := (mul_le_mul (by linarith only [h.st.m1] : 1 + m ≤ 2) h.st.x h.st.s0 (by norm_num)).trans (by norm_num)
  have ns : (1 + m + 2 * N) * σ ≤ 4 := (mul_le_mul_of_nonneg_right (by linarith only [h.st.m1, h.hN] : 1 + m + 2 * N ≤ 4) h.st.s0).trans (by linarith only [h.st.x])
  have D := (h.hq.mono le_rfl (by norm_num : 64 ≤ 2 * 32)).sqrt (by norm_num) (by norm_num)
  have D := D.mono (by norm_num : (8192 : ℝ) / 2 + 2 ≤ 4098) (by norm_num : 32 ≤ 64)
  have N1 := (abs_le.1 h.N1).1
  have ez := eZ_all h.st h.hN h.hNm
  unfold corP
  split_ifs with hq
  · have z := z_ge6 h.st h.q0
    have w : 618 / 10 ≤ 5 * zs m σ 6 - (1 + m + 2 * N) * σ := by linarith only [z, ns]
    have w3 := pow_le_pow_left₀ (by norm_num) w 3
    have H := halvP_spec h.st h.hN N1 h.hK (fun i => rcG_ok b (ez i).1) h.hc D h.hp (n := 5) le_rfl
    obtain ⟨F, f1, f2, f3, f4, f5⟩ := armF' b h.toCorIn s0 (n := 5) (C := 0x405bb67ae8584caa) (t := 1 / (3748 / 100)) (X := 43 / 20000) (Y := 39 / 1000000) H (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (c3_ap (Q := 3900231685776981 / 35184372088832) (by decide +kernel) (by norm_num) le_rfl) (by norm_num) (by norm_num)
      (by rw [one_div_one_div]; linarith only [z, ms]) (by rw [mul_pow, r3]; norm_num; linarith only [z, ms])
      (by norm_num) (by norm_num) (fun a b L => serF3s_err L) (by norm_num) (by decide +kernel)
    obtain ⟨B, V, x1, x2, x3⟩ := armX b h s0 (n := 5) (C5 := 0x40865c55827df1d2) (t := 1 / (618 / 10)) (κ := 3 / 2) H (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (c5_ap (Q := 3146985909450985 / 4398046511104) (by decide +kernel) (by norm_num) le_rfl) (by norm_num) (by norm_num)
      (by rw [one_div_one_div]; exact w) (by norm_num) le_rfl (by rw [mul_pow, mul_pow 5, r5]; norm_num at w3 ⊢; linarith only [w3])
      (fun T β hβ T0 T1 => serPs_le h.hN.le h.hNm h.st.m1 hβ T0 (T1.trans (by norm_num))) (fun a b c d L => serPs_err L) (by norm_num) (by decide +kernel)
    exact ⟨F, B, V, f1, x1, f2, f3, f4, f5, x2, x3⟩
  · have q5 : 499 / 10000 ≤ 1 - m * σ := by
      obtain ⟨f5, e5⟩ := of_decodes (w := 0x3fa999999999999a) (q := 3602879701896397 / 72057594037927936) (by decide +kernel)
      have a := not_lt.1 (mt (lt_iff h.hq.fin f5).2 hq)
      rw [e5] at a
      push_cast at a
      have b := (abs_le.1 h.hq.err).2
      have : (8192 : ℝ) / 2 ^ 52 * (1 - m * σ) ≤ 1 / 2 ^ 20 * 1 := mul_le_mul (by norm_num)
        (by linarith only [mul_nonneg h.st.m0 h.st.s0]) h.hq.nn (by positivity)
      linarith only [a, b, this]
    have z := z_ge3 h.st q5
    have w : 3675 / 100 ≤ 5 * zs m σ 3 - (1 + m + 2 * N) * σ := by linarith only [z, ns]
    have w3 := pow_le_pow_left₀ (by norm_num) w 3
    have H := halvP_spec h.st h.hN N1 h.hK (fun i => rcH_ok b ((ez i).2 q5)) h.hc D h.hp (n := 2) (by norm_num)
    obtain ⟨F, f1, f2, f3, f4, f5⟩ := armF' b h.toCorIn s0 (n := 2) (C := 0x402bb67ae8584caa) (t := 1 / (2245 / 100)) (X := 47 / 5000) (Y := 177 / 500000) H (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (c3_ap (Q := 3900231685776981 / 281474976710656) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (by rw [one_div_one_div]; linarith only [z, ms]) (by rw [mul_pow, r3]; norm_num; linarith only [z, ms])
      (by norm_num) (by norm_num) (fun a b L => serF3_err L) (by norm_num) (by decide +kernel)
    obtain ⟨B, V, x1, x2, x3⟩ := armX b h s0 (n := 2) (C5 := 0x40565c55827df1d2) (t := 1 / (3675 / 100)) (κ := 402 / 1000) H (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (c5_ap (Q := 3146985909450985 / 35184372088832) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (by rw [one_div_one_div]; exact w) (by norm_num) (by norm_num) (by rw [mul_pow, mul_pow 5, r5]; norm_num at w3 ⊢; linarith only [w3])
      (fun T β hβ T0 T1 => serP_le h.hN.le h.hNm h.st.m1 hβ T0 (T1.trans (by norm_num))) (fun a b c d L => serP_err L) (by norm_num) (by decide +kernel)
    exact ⟨F, B, V, f1, x1, f2, f3, f4, f5, x2, x3⟩

end Mathri.Special.Ellint3.F32
