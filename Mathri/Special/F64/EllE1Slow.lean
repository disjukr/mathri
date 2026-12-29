/-
The slow path of the binary64 `ellint_2(k, φ)`: six steps of Gauss's transformation with the sums `W` and `T` in pairs and
the last angle in pairs (`slowE`, `slowE_ok`), for every `k < 1`.
-/
module

public import Mathri.Special.F64.EllE1
public import Mathri.Special.F64.EllAccS
public import Mathri.Special.F64.EllF1Slow
import Mathri.Special.Real.EllGaussB
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `E(k, x)` for `0 ≤ k < 1`, `2^-26 ≤ x`. -/
def slowE (b : Bool) (k x : Binary64) : Binary64 :=
  let R := argF b x
  let G := gStart b k R.1 R.2.1
  let o := slowW b k R.1 G.1 G.2
  let z := scP x
  let τ := R.2.2 * z.1
  eEnd b R.1 o.1 o.2.1 o.2.2 (sTh (x * z.1) z.1 τ (redZ b x) (thP b R.1 o.1.a o.1.U o.1.C)) (d64 0x4050000000000000) τ z.2

/-- The budget. -/
theorem slowE_bud {γ θ Θ E E1 T S s q σ eT : ℝ} (hσ : σ = 1 ∨ σ = -1) (γ0 : 3 / 5 ≤ γ) (θ0 : 0 ≤ θ) (θΘ : θ ≤ Θ) (q0 : 0 ≤ q) (qE : q ≤ E1) (EE : E1 ≤ E)
    (S1 : S ≤ (1 + 1 / 2 ^ 38) * q) (s1 : s ≤ (1 + 1 / 2 ^ 38) * q) (T0 : 0 ≤ T) (he : eT ≤ 1 / 2 ^ 65 * s)
    (h1 : γ * θ ≤ E1 - T + 1155 / 1000000 * S + 1 / 2 ^ 58 * θ + 1001 / 1000 * (401 / 10000 / 2 ^ 53 * q))
    (h2 : γ * Θ ≤ E - σ * T + 1155 / 1000000 * S + 1 / 2 ^ 58 * Θ + 1001 / 1000 * (401 / 10000 / 2 ^ 53 * q)) :
    (γ + 1 / 2 ^ 40) * (2301 / 10000 / 2 ^ 53 * θ + 1 / 2 ^ 60 * Θ) + 76 / 1000 / 2 ^ 53 * Θ + 80 / 1000 / 2 ^ 53 * S + eT + 402 / 10000 / 2 ^ 53 * q ≤ 4999 / 10000 / 2 ^ 53 * E := by
  have a1 := mul_le_mul_of_nonneg_right γ0 θ0
  have a2 := mul_le_mul_of_nonneg_right γ0 (θ0.trans θΘ)
  have E0 : q ≤ E := qE.trans EE
  rcases hσ with e | e <;> rw [e] at h2 <;> linarith only [a1, a2, h1, h2, S1, s1, he, qE, EE, T0, q0, θΘ, θ0, E0]

/-- **`E` on the slow path.** -/
theorem slowE_ok (b : Bool) {k x : Binary64} (fk : Fin64 k) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1 - 1 / 2 ^ 53) (x0 : 1 / 2 ^ 26 ≤ val x) :
    Close64 (slowE b k x) (incE (val k ^ 2) (val x)) 0 := by
  obtain ⟨r, σ, n, h, fσ, vσ, hσ, hX, hn⟩ := argF_ok b fx x0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨ς, hz, gx⟩ := scP_ok fx xp
  have k2 : val k ^ 2 < 1 := by
    have := mul_le_mul k1 k1 k0 (by norm_num)
    rw [← sq] at this; exact lt_of_le_of_lt this (by norm_num)
  obtain ⟨a', b', f, U', V', C', W, T, o⟩ := slowW_ok b h fk k0 k1
  have w := o.toSlowOK
  obtain ⟨z1, z2, z3, z4⟩ := redZ_ok b fx x0 hX hσ h.r0 h.r1
  obtain ⟨x1, sX, fxs, fτ⟩ := sc_vals hz gx xp fx hσ fσ vσ
  unfold slowE
  generalize argF b x = R at *
  obtain ⟨ps, pc, t0⟩ := R
  dsimp only at h fσ vσ w fτ o ⊢
  generalize slowW b k ps (gStart b k ps pc).1 (gStart b k ps pc).2 = e at *
  generalize redZ b x = z at *
  have g := w.run.toGSt
  have s0 := h.hs.pos
  have c0 := h.hc.pos
  obtain ⟨S1, -⟩ := h.size
  have q0 := h.sin0
  have p32 := Real.pi_lt_d2
  obtain ⟨t1, t2, t3, t4, t5⟩ := thP_near b g h.hs w.ha w.hU w.hC w.a0 w.U1
  generalize thP b ps e.1.a e.1.U e.1.C = t at *
  obtain ⟨y1, -, y3, y4⟩ := ellT_ge hσ hn g.ang_nonneg g.ang_le
  have hΘ : ellT n σ (gAng (pv2 ps) a' U') = val x - σ * r + σ * gAng (pv2 ps) a' U' := by rw [hX]; unfold ellT; ring
  have es := abs_le.1 h.es
  have sθ : pv2 ps ≤ 18 * gAng (pv2 ps) a' U' := by
    have v := Real.sin_le g.ang_nonneg
    rw [g.sin, div_le_iff₀ g.U0] at v
    have e1 := mul_le_mul_of_nonneg_left w.U1 g.ang_nonneg
    have e2 := mul_le_mul_of_nonneg_right w.a0 s0.le
    linarith only [v, e1, e2]
  -- `r ≤ 29θ`
  have rθ : r ≤ 29 * gAng (pv2 ps) a' U' := by
    have m := Real.mul_le_sin h.r0.le h.r1
    have : 634 / 1000 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [p32]
    have := mul_le_mul_of_nonneg_right this h.r0.le
    linarith only [sθ, es.1, m, this, h.r0, q0, t5]
  have rΘ : r ≤ 30 * ellT n σ (gAng (pv2 ps) a' U') := by linarith only [rθ, y1, y3]
  have XΘ : val x ≤ 30 * ellT n σ (gAng (pv2 ps) a' U') := by
    by_cases q : n = 0
    · have : val x = r := by rw [hX, hn q, q, Nat.cast_zero]; ring
      rw [this]; exact rΘ
    · have := y4 q
      have r1 := h.r1
      have p31 := Real.pi_gt_d2
      rcases hσ with q | q <;> rw [q] at hΘ <;> rw [q] at this y1 y3 ⊢ <;> linarith only [hΘ, this, r1, y1, y3, h.r0, g.ang_nonneg]
  have Θ0 : 1 / 2 ^ 40 ≤ ellT n σ (gAng (pv2 ps) a' U') := by linarith only [XΘ, x0, (by norm_num : (1 : ℝ) / 2 ^ 40 * 30 ≤ 1 / 2 ^ 26)]
  obtain ⟨u1, u2, u3, u4⟩ := sTh_near (hz.h.imp And.left And.left) hσ fxs.1 fxs.2 xp sX hz.fc hz.vc fτ.1 fτ.2 ⟨z1, z2⟩ z3 z4 h.r0 (h.r1.trans (by linarith only [p32])) rΘ
    ⟨t1, t2⟩ t3 t4 t5 (g.ang_le.trans (by linarith only [p32])) y1 hΘ XΘ Θ0
  have n0 : 1 - 1 / 2 ^ 50 ≤ pv2 ps ^ 2 + pv2 pc ^ 2 := by linarith only [(abs_le.1 h.norm.2.2.2).1, (by norm_num : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 50)]
  have Ua := g.U_ge w.a1 w.C1 c0.le n0
  have a0 := w.a0
  have a1 := w.a1
  have ap := g.a0
  have f64 : Fin64 (d64 0x4050000000000000) ∧ val (d64 0x4050000000000000) = 2 ^ 6 := by
    have := of_decodes (w := 0x4050000000000000) (q := 64) (by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hb : √(1 - val k ^ 2) ^ 2 = 1 - val k ^ 2 := Real.sq_sqrt (by linarith only [k2])
  have em : eMu (25 / 10000) ≤ 73 / 100000 / 2 ^ 53 := by unfold eMu; norm_num
  have em0 : 0 ≤ eMu (25 / 10000) := by unfold eMu; norm_num
  refine e_end b (ν := 25 / 10000) (v := 0) (q := 19 * pv2 ps) (i := 6) (Wp := W + 32 * f ^ 2) (eT := 1 / 2 ^ 65 * pv2 ps)
    (ε := 2301 / 10000 / 2 ^ 53 * gAng (pv2 ps) a' U' + 1 / 2 ^ 60 * ellT n σ (gAng (pv2 ps) a' U'))
    h ⟨2 ^ 26, by norm_num, by norm_num, w.ha⟩ w.ff w.hf w.f0 (by norm_num) w.f1 (c0.trans_le w.C1) ⟨w.hC.fh, w.hCh⟩
    w.run hb k2 (by linarith only [a0]) a1 w.f2 hz x0 x1 hσ hn hX fτ.1 fτ.2 ((by linarith only [Ua, a0] : (1 : ℝ) / 2 ^ 40 ≤ U')) (w.U1.trans (by norm_num))
    ⟨w.hU.fh, (w.hU.headT (by norm_num)).trans (by linarith only [g.U0])⟩ f64.1 f64.2 (by linarith only [a0]) le_rfl (by linarith only [a1])
    (by have := mul_le_mul_of_nonneg_right a1 em0; linarith only [this, em])
    (by have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ eMu (25 / 10000) + 24 * (25 / 10000) ^ 2 / 2 ^ 53 + 1 / 2 ^ 100 by positivity); linarith only [this, em])
    ⟨o.hW.fh, o.hW.fl⟩ (o.hW.err.trans (by linarith only [a0])) (o.hW.ln.trans (by linarith only [ap])) (by ring) o.fT o.hT (by rw [abs_of_nonneg o.T0]; exact o.T1)
    (o.lT.trans (by linarith only [s0])) ?_ (by linarith only [s0]) (.inl rfl) (by linarith only [sθ, y1, y3]) u1 u2 (by linarith only [y1, y3])
    (by rw [zero_mul, add_zero]; exact u3) (by rw [zero_mul, add_zero]; exact u4) ?_
  · have hT := abs_le.1 o.hT
    have lT := abs_le.1 o.lT
    have T0 := o.T0
    have T1 := o.T1
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hT.1, hT.2, lT.1, lT.2, T0, T1, S1, s0]
  · have v0 : 0 ≤ f / a' := div_nonneg w.f0 ap.le
    have v1 : f / a' ≤ 25 / 10000 := by rw [div_le_iff₀ ap]; exact w.f1
    have μ1 : (f / a') ^ 2 ≤ (25 / 10000) ^ 2 := pow_le_pow_left₀ v0 v1 2
    have fμ : f ^ 2 = (f / a') ^ 2 * a' ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    have hμ : a' ^ 2 - b' ^ 2 = (f / a') ^ 2 * a' ^ 2 := by rw [w.f2, fμ]
    have hW : W = W + 32 * f ^ 2 - 2 ^ 6 * a' * a' * (f / a') ^ 2 / 2 := by
      rw [show 2 ^ 6 * a' * a' * (f / a') ^ 2 / 2 = 32 * ((f / a') ^ 2 * a' ^ 2) by ring, ← fμ]; ring
    have Aμ : 2 ^ 6 * a' * (f / a') ^ 2 ≤ 23 / 10000 := by have := mul_le_mul_of_nonneg_left μ1 ap.le; linarith only [this, a1]
    have μ0 : 0 ≤ (f / a') ^ 2 := sq_nonneg _
    have μ2 : (f / a') ^ 2 ≤ 57 / 100000 := μ1.trans (by norm_num)
    have m0 : 0 ≤ val k ^ 2 := sq_nonneg _
    have A0 : 102 / 100 ≤ 2 ^ 6 * a' := by linarith only [a0]
    have A1 : 2 ^ 6 * a' ≤ 64 := by linarith only [a1]
    obtain ⟨w0, w1, tr⟩ := w.run.E_omega hb m0 k2.le μ0 μ2 hμ rfl hW A0 A1 Aμ
    obtain ⟨γ0, -, -⟩ := w.run.E_gamma hb m0 k2.le μ0 (μ2.trans (by norm_num)) hμ rfl hW tr (by norm_num)
    have ζ := ellZ_term rfl A0 w0 w1 μ0 μ2 Aμ g.sin_nonneg g.sin_le (div_nonneg g.C0 g.U0.le) (by rw [div_le_one g.U0]; exact g.CU)
    have near' : |scA ps pc - r| ≤ 401 / 10000 / 2 ^ 53 * Real.sin r := by
      refine h.near.trans ?_
      have := mul_le_mul_of_nonneg_left (Real.cos_le_one r) q0.le
      linarith only [this, q0]
    obtain ⟨m1, m2⟩ := w.run.E_main hb m0 k2.le hσ hn μ0 μ2 hμ rfl hW A0 A1 Aμ ζ near'
    have Sl := g.S_le Ua
    refine slowE_bud hσ γ0 g.ang_nonneg y1 q0.le (sin_le_incE k2.le h.r0.le) (hX ▸ (incE_turns_ge hσ hn h.r0.le h.r1).1) ?_ ?_ o.T0 le_rfl m1 (hX ▸ m2)
    · linarith only [Sl, es.2, q0]
    · linarith only [es.2, q0]

end Mathri.Special.F64
