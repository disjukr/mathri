/-
The angle after two steps from the angle before, for `b₀ ≥ 5/11` (`k ≤ 57/64`): `atPair (fastT …)` is within
`(0.414·s²c + 0.069)·2^-53·s` of the difference (`fast_angle`).
-/
module

public import Mathri.Special.F64.EllFin
public import Mathri.Special.F64.EllStart
public import Mathri.Special.F64.EllFast
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {ps ps2 pc : Pair} {r K : ℝ} {b₀ V : ℝ} {w : EndV}

/-- The last state as `Mathri.Real.GLast`, `a ≥ 7/10`. -/
theorem last_two (h : SCOK ps pc r) (z : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) (hb : 5 / 11 ≤ b₀) {a₁ b₁ U₁ V₁ C₁ : ℝ}
    (ha₁ : a₁ = (1 + b₀) / 2) (hb₁ : b₁ = √(1 * b₀)) (hU₁ : U₁ = (scN ps pc + V) / 2) (hV₁ : V₁ = gV (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc))
    (hC₁ : C₁ = gC (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) :
    GLast (pv2 ps) (pv2 pc) (scN ps pc) ((a₁ + b₁) / 2) ((U₁ + V₁) / 2) (gC (pv2 ps) a₁ b₁ U₁ V₁ C₁) ∧ 7 / 10 ≤ (a₁ + b₁) / 2 ∧ (a₁ + b₁) / 2 ≤ 1 ∧
      (U₁ + V₁) / 2 ≤ 9 / 8 := by
  have m0 := start_mid h z hb
  have m1 := m0.next
  have r1 := z.C_ratio
  have r2 := m1.toGSt.C_ratio
  rw [← ha₁, ← hb₁, ← hU₁, ← hV₁, ← hC₁] at m1
  rw [← hC₁, ← hb₁] at r1
  rw [← ha₁, ← hb₁, ← hU₁, ← hV₁, ← hC₁] at r2
  have m2 := m1.next
  obtain ⟨N0, N2, N1, -⟩ := h.norm
  have p2 := h.hc.pos
  have b0 := z.b0
  have bb : b₁ ^ 2 = b₀ := by rw [hb₁, Real.sq_sqrt (by linarith only [b0]), one_mul]
  have b1 : 674 / 1000 ≤ b₁ := by
    rw [hb₁]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith only [hb])
  have a2 : (a₁ + b₁) / 2 ≤ 1 := m2.a1
  have cu := C_two (β := b₁) (b₁ := √(a₁ * b₁)) (C₁ := C₁) (C₂ := gC (pv2 ps) a₁ b₁ U₁ V₁ C₁) (c := pv2 pc) (a := (a₁ + b₁) / 2) b1
    (by rw [bb]; exact r1) (by rw [Real.sq_sqrt (mul_nonneg m1.a0.le m1.b0.le), ha₁, bb]) m2.b0 p2.le r2 m2.a0
  have V1 : V ≤ scN ps pc := by
    refine le_of_sq_le_sq ?_ z.U0.le
    rw [z.hV, z.hU]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0.le z.ab 2) (sq_nonneg (pv2 ps)); linarith only [this]
  have V2 : V₁ ≤ U₁ := by
    refine le_of_sq_le_sq ?_ m1.U0.le
    rw [m1.hV, m1.hU]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m1.b0.le m1.ab 2) (sq_nonneg (pv2 ps)); linarith only [this]
  refine ⟨⟨h.hs.pos, p2, m2.a0, m2.U0, N2, N0, N1, m2.hU, ?_, cu⟩, by linarith only [ha₁, hb, b1], a2, ?_⟩
  · exact (mul_le_of_le_one_left p2.le a2).trans m2.cC
  · linarith only [V2, V1, hU₁, (abs_le.1 N1).2, (by norm_num : (1 : ℝ) / 2 ^ 58 ≤ 1 / 8)]

/-- **The shift of the angle.** -/
theorem fast_angle (b : Bool) (h : SCOK ps pc r) (hs2 : Prn 32 124 ps2 (pv2 ps ^ 2)) {a' f U' C' V' b' : ℝ} (hw : EndOK w (pv2 ps) a' f U' C')
    (l : GLast (pv2 ps) (pv2 pc) (scN ps pc) a' U' C') (z : GSt (pv2 ps) a' b' U' V' C') (a7 : 7 / 10 ≤ a') (a1 : a' ≤ 1) (U1 : U' ≤ 9 / 8)
    {d : Pair} (hd : d = atPair b (fastT b ps ps2 pc w.a w.U w.C)) (z0 : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) :
    Fin64 d.1 ∧ Fin64 d.2 ∧ |val d.1| ≤ 66 / 100 * pv2 ps ∧ |val d.2| ≤ 1 / 2 ^ 52 * pv2 ps ∧
      |pv2 d - (gAng (pv2 ps) a' U' - scA ps pc)| ≤ (414 / 1000 * (pv2 ps ^ 2 * pv2 pc) + 69 / 1000) / 2 ^ 53 * pv2 ps := by
  obtain ⟨K, K0, K1, ha⟩ := hw.ha
  obtain ⟨X, hX, eX⟩ := hw.hU
  obtain ⟨Y, hY, eY⟩ := hw.hC
  obtain ⟨S1, C1⟩ := h.size
  have s0 := h.hs.pos
  have c0 := h.hc.pos
  have s9 : pv2 ps ≤ 9 / 8 := S1.trans (by norm_num)
  have c9 : pv2 pc ≤ 1001 / 1000 := C1.trans (by norm_num)
  have C0 : 0 < C' := (mul_pos l.a0 l.c0).trans_le l.Cl
  have s2 : 0 < pv2 ps ^ 2 := by positivity
  have s22 : pv2 ps ^ 2 ≤ 81 / 64 := (pow_le_pow_left₀ s0.le s9 2).trans (by norm_num)
  obtain ⟨D1, tn⟩ := l.t_near (Û := X) (Ĉ := Y) (p := 613 / 1000 / 2 ^ 53) (q := 95 / 1000 / 2 ^ 53) (ε := 1 / 2 ^ 68) a7 a1 U1 s9 c9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (eX.trans (by linarith only [(by norm_num : (1 : ℝ) / 2 ^ 69 ≤ 1 / 2 ^ 68)])) eY
  have ac : a' * pv2 pc ≤ 1001 / 1000 * a' := by have := mul_le_mul_of_nonneg_left c9 l.a0.le; linarith only [this]
  have C2 : C' ≤ 165 / 100 * a' := by linarith only [l.Cu, ac, l.a0]
  have eY' := abs_le.1 (eY.trans (show _ ≤ 1 / 2 ^ 50 * a' by
    have := mul_le_mul (show 95 / 1000 / 2 ^ 53 * pv2 ps ^ 2 + 1 / 2 ^ 68 ≤ 1 / 2 ^ 52 by norm_num; linarith only [s22]) C2 C0.le (by norm_num)
    linarith only [this, l.a0]))
  have h65 : |a' * pv2 pc - Y| ≤ 65 / 100 * a' := by
    have cu : C' - a' * pv2 pc ≤ 641 / 1000 * a' := by linarith only [l.Cu, ac, l.a0]
    rw [abs_le]; constructor <;> linarith only [eY'.1, eY'.2, l.Cl, cu, l.a0]
  have eX' := abs_le.1 eX
  have pa : 613 / 1000 / 2 ^ 53 * a' * pv2 ps ^ 2 ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul a1 s22 s2.le (by norm_num); linarith only [this]
  have X2 : X ≤ 2 := by linarith only [eX'.2, pa, U1, (by norm_num : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 69 ≤ 1 / 8)]
  obtain ⟨g1, g2, g3, g4, g5⟩ := fastT_near b (K := K + 32) (by linarith only [K0]) (by linarith only [K1]) (h.hs.toPr.mono (by linarith only [K0]) le_rfl)
    (hs2.toPr.mono (by linarith only [K0]) le_rfl) (h.hc.toPr.mono (by linarith only [K0]) le_rfl) (ha.toPr.mono (by linarith only []) le_rfl)
    (hX.toPr.mono (by linarith only [K0]) le_rfl) (hY.mono (by linarith only [K0]) le_rfl) a7 a1 c9 s9 X2 h65 D1
  set t := fastT b ps ps2 pc w.a w.U w.C with ht
  set T := pv2 ps * (a' * pv2 pc - Y) / (X + pv2 pc * Y + a' * pv2 ps ^ 2) with hT
  have ssc := l.ssc
  have Z0 : 0 < pv2 ps ^ 2 * pv2 pc := mul_pos s2 c0
  have tn' : |T - gT (pv2 ps) (pv2 pc) (scN ps pc) a' U' C'| ≤ (2066 / 10000 * (pv2 ps ^ 2 * pv2 pc) + 91 / 10000) / 2 ^ 53 * pv2 ps := by
    refine tn.trans ?_
    rw [mul_comm (pv2 ps)]
    exact mul_le_mul_of_nonneg_right (by linarith only [Z0, (by norm_num : (1 : ℝ) / 2 ^ 68 ≤ 1 / 100000 / 2 ^ 53 * 4)]) s0.le
  have T8 := l.t_le.1
  have tl := abs_le.1 T8
  have small : (2066 / 10000 * (pv2 ps ^ 2 * pv2 pc) + 91 / 10000) / 2 ^ 53 * pv2 ps ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul (show 2066 / 10000 * (pv2 ps ^ 2 * pv2 pc) + 91 / 10000 ≤ 1 / 2 by linarith only [ssc]) s9 s0.le (by norm_num)
    linarith only [this]
  have tn2 := abs_le.1 (tn'.trans small)
  have g5' := abs_le.1 g5
  have g4' := abs_le.1 g4
  obtain ⟨q1, q2, q3, q4, q5⟩ := atPair_near b g1 g2 (T := T) (S := pv2 ps) (le_trans (by norm_num) h.hs.lo) (s9.trans (by norm_num)) (by
    rw [abs_le]; constructor <;> linarith only [tl.1, tl.2, tn2.1, tn2.2, g5'.1, g5'.2, g4'.1, g4'.2, s9]) g3 g4 g5
  rw [← hd] at q1 q2 q3 q4 q5
  refine ⟨q1, q2, q3, q4, ?_⟩
  have D0 : 0 < pv2 pc * C' + a' * pv2 ps ^ 2 := add_pos (mul_pos c0 C0) (mul_pos l.a0 s2)
  have sn : Real.sin (scA ps pc) = pv2 ps / scN ps pc := by have := z0.sin; rwa [one_mul] at this
  rw [ang_diff z l.ρ0 sn z0.cos z0.ang_nonneg z0.ang_le D0]
  have lp := arctan_lip T (gT (pv2 ps) (pv2 pc) (scN ps pc) a' U' C')
  have := abs_add_le (pv2 d - 2 * Real.arctan T) (2 * (Real.arctan T - Real.arctan (gT (pv2 ps) (pv2 pc) (scN ps pc) a' U' C')))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  rw [show pv2 d - 2 * Real.arctan T + 2 * (Real.arctan T - Real.arctan (gT (pv2 ps) (pv2 pc) (scN ps pc) a' U' C')) =
    pv2 d - 2 * Real.arctan (gT (pv2 ps) (pv2 pc) (scN ps pc) a' U' C') by ring] at this
  have q5' : |pv2 d - 2 * Real.arctan T| ≤ 5 / 100 / 2 ^ 53 * pv2 ps := q5
  linarith only [this, q5', lp, tn', s0, mul_pos Z0 s0]

end Mathri.Special.F64
