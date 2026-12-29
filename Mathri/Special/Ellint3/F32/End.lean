/-
The end of `ellint_3f`'s core: with `W = x + y + z + 2p` after the halvings,

    `B = 2S + 2^n·5√5/(W√W)·Q(s2/W)`,        `X(N, φ) = N sin³φ·B`

(`endP`, `X_ser`, `endP_spec`), `Q` the series `Mathri.Real.EllSer.serP`.
-/
module

public import Mathri.Special.Ellint3.F32.Halv
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.Ellint3.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.EllSer Mathri.Special.Ellint1.F32 FloatLib.Floats

def endP (Q : Binary64 → Binary64) (C5 : ℕ) (s : St5) (s2 : Binary64) : Binary64 :=
  let W := s.x + s.y + s.z + d64 0x4000000000000000 * s.p
  d64 0x4000000000000000 * s.S + d64 C5 / (W * ExecFloat.Binary.sqrt W) * Q (s2 / W)

variable {N m σ : ℝ}

/-- The integral that the halvings leave, with `T = σ/W`. -/
noncomputable def intP (N m T : ℝ) : ℝ :=
  let β := (1 + m + 2 * N) / 5
  ∫ w in (0 : ℝ)..1, w ^ 2 * (√(1 - (-(eE2 N m β * (5 * T) ^ 2 * (w ^ 2) ^ 2 + eE3 N m β * (5 * T) ^ 3 * (w ^ 2) ^ 3 +
    eE4 N m β * (5 * T) ^ 4 * (w ^ 2) ^ 4 + eE5 N m β * (5 * T) ^ 5 * (w ^ 2) ^ 5))))⁻¹

/-- **`X` over `N sin³φ`** after `n + 1` halvings. -/
theorem X_ser (h : StZ m σ 1) (s0 : 0 < σ) (hN : N < 1) (hNm : N ^ 2 ≤ m) (n : ℕ) {W : ℝ} (hW : W = 5 * zs m σ (n + 1) - (1 + m + 2 * N) * σ)
    (W0 : 0 < W) : incX N m (Real.arcsin √σ) = N * σ * √σ * (2 * sumR N m σ (n + 1) + 2 ^ (n + 1) * (5 * √5) / (W * √W) * intP N m (σ / W)) := by
  have z := zs_st h (n + 1)
  have hz := zs_lt h n
  have c1 := incX_chain h hN (n + 1)
  rw [sumX_eq h hN] at c1
  have T : 5 * (σ / W) = σ / (zs m σ (n + 1) - (1 + m + 2 * N) / 5 * σ) := by
    rw [show W = 5 * (zs m σ (n + 1) - (1 + m + 2 * N) / 5 * σ) by rw [hW]; ring] at W0 ⊢
    have : 0 < zs m σ (n + 1) - (1 + m + 2 * N) / 5 * σ := by linarith only [W0]
    field_simp
  have e := X_end z hz hN hNm rfl T
  rw [c1, e]
  have rW := Real.sqrt_pos.2 W0
  have rs := Real.sq_sqrt s0.le
  have k : 5 * (σ / W) * √(5 * (σ / W)) = σ * √σ * ((5 * √5) / (W * √W)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div s0.le]; field_simp
  rw [k]
  unfold intP
  ring

/-- **The end.** -/
theorem endP_spec {i j ns n C5 : ℕ} {k ks Qv T W K : ℝ} {s : St5} {s2 : Binary64} {Q : Binary64 → Binary64} (h : StOK N m σ i k ks j ns s) (hs : Ap 8192 128 s2 σ)
    (hC : Ap 1 12 (d64 C5) (2 ^ n * (5 * √5))) (hx : σ < zs m σ i) (hN : N < 1) (k0 : 0 ≤ k) (hk : k ≤ 10000) (hj : j ≤ 70)
    (hks : 540000 ≤ ks) (hks' : ks ≤ 2 ^ 19 + 20000) (hns : 240 ≤ ns) (hns' : ns ≤ 400)
    (hW : W = 5 * zs m σ i - (1 + m + 2 * N) * σ) (hT : T = σ / W) (T1 : T ≤ 273 / 10000)
    (hQ : ∀ t : Binary64, Fin64 t → |val t - T| ≤ 1 / 2 ^ 38 → Fin64 (Q t) ∧ |val (Q t) - Qv| ≤ 1 / 2 ^ 36) (Q0 : 3 / 10 ≤ Qv) (Q1 : Qv ≤ 4 / 10)
    (hK : K = 2 ^ n * (5 * √5) / (W * √W)) (K1 : K ≤ 3 / 2) :
    ∃ V, Ap (ks + 4) (ns + 2) (endP Q C5 s s2) (2 * sumR N m σ i + V) ∧ |V - K * Qv| ≤ 1 / 2 ^ 35 := by
  have a2 := two_ap
  have ks0 : 0 ≤ ks := by linarith only [hks]
  have jj : 2 * j ≤ 140 := by omega
  have p2 := a2.mul h.hp le_rfl k0 (by norm_num) (by norm_num; linarith only [hk]) (by norm_num)
  have hk1 : k ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have A := ((h.tri.hx.mono le_rfl jj).add (h.tri.hy.mono le_rfl jj) hk1 (by norm_num)).add ((h.tri.hz.mono le_rfl jj).mono (by linarith only [] : k ≤ k + 1) (by norm_num : 140 ≤ 140 + 1))
    (by norm_num; linarith only [hk]) (by norm_num)
  have A := (A.mono (le_refl _) (by norm_num : 140 + 1 + 1 ≤ 142)).add (p2.mono (by linarith only [] : 0 + k + 2 ≤ k + 1 + 1) (by norm_num)) (by norm_num; linarith only [hk]) (by norm_num)
  rw [show zs m σ i - σ + (zs m σ i - m * σ) + zs m σ i + 2 * (zs m σ i - N * σ) = W by rw [hW]; ring] at A
  have A := A.mono (k' := 10003) (n' := 2 * 72) (by linarith only [hk]) (by norm_num)
  have W0 : 0 < W := by
    have a := h.tri.st.p hN
    have b := h.tri.st.y
    have c := h.tri.st.z0
    rw [hW]; linarith only [a, b, c, hx]
  have t := hs.div A W0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have rt := A.sqrt (by norm_num) (by norm_num)
  have p := A.mul rt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q := hC.div p (mul_pos W0 (Real.sqrt_pos.2 W0)) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hT] at t
  rw [← hK] at q
  have T0 : 0 ≤ T := t.nn
  obtain ⟨fP, eP⟩ := hQ _ t.fin ((t.err.trans (mul_le_mul_of_nonneg_left T1 (by positivity))).trans (by norm_num))
  have S2 := a2.mul h.hS le_rfl ks0 (by norm_num) (by norm_num; linarith only [hks']) (by omega)
  unfold endP
  simp only
  set y := Q (s2 / (s.x + s.y + s.z + d64 0x4000000000000000 * s.p))
  set d := d64 C5 / ((s.x + s.y + s.z + d64 0x4000000000000000 * s.p) * ExecFloat.Binary.sqrt (s.x + s.y + s.z + d64 0x4000000000000000 * s.p))
  have K0 : 0 < K := by have := Real.sqrt_pos.2 W0; rw [hK]; positivity
  have yo : Ap 0 4 y (val y) := by
    have := abs_le.1 eP
    have c : (1 : ℝ) / 2 ^ 36 ≤ 1 / 100 := by norm_num
    exact Ap.exact fP rfl (by linarith only [this.1, Q0, c]) (.inr (by linarith only [this.1, Q0, c])) (by linarith only [this.2, Q1, c])
  have v := q.mul yo (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K * val y, ?_, ?_⟩
  · exact ((S2.mono (by linarith only [] : 0 + ks + 2 ≤ ks + 3) (by omega : 1 + ns ≤ ns + 1)).add
      (v.mono (k' := ks + 3) (n' := ns + 1) (by linarith only [hks]) (by omega)) (by norm_num; linarith only [hks']) (by omega)).mono
      (by linarith only []) (by omega)
  · rw [← mul_sub, abs_mul, abs_of_pos K0]
    exact (mul_le_mul K1 eP (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Mathri.Special.Ellint3.F32
