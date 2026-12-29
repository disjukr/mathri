/-
The fast path of the binary64 `ellint_2(k, φ)`: two steps of Gauss's transformation, the angle by its shift, `W = α²`
(`fastE`, `fastE_ok`), for `k ≤ 27/32`.
-/
module

public import Mathri.Special.F64.EllE1
public import Mathri.Special.F64.EllTFast
public import Mathri.Special.F64.EllF1Fast
import Mathri.Special.F64.EllF1Slow
import Mathri.Special.Real.EllGaussB
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `E(k, x)` for `0 ≤ k ≤ 27/32`, `2^-26 ≤ x`. -/
def fastE (b : Bool) (k x : Binary64) : Binary64 :=
  let R := argF b x
  let G := gStart b k R.1 R.2.1
  let w := endS b R.1 G.1 G.2.b G.2
  let o := fastTT b k R.1 G.1 R.2.1 G.2 w.U
  let d := atPair b (fastT b R.1 G.1 R.2.1 w.a w.U w.C)
  let z := scP x
  let τ := R.2.2 * z.1
  eEnd b R.1 w o.1 o.2 (fTh (x * z.1) τ d) (d64 0x4010000000000000) τ z.2

/-- The budget. -/
theorem fastE_bud {γ Θ E T S s q σ : ℝ} {n : ℕ} (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (γ0 : 767 / 1000 ≤ γ) (γ1 : γ ≤ 1 + 1 / 2 ^ 50) (Θ0 : 0 ≤ Θ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (qE : q ≤ E)
    (S1 : S ≤ (1 + 1 / 2 ^ 38) * q) (s0 : 0 ≤ s) (s1 : s ≤ (1 + 1 / 2 ^ 38) * q) (T0 : 0 ≤ T) (T1 : T ≤ 45 / 100 * s) (En : n ≠ 0 → 12 / 10 ≤ E)
    (h2 : γ * Θ ≤ E - σ * T + 1155 / 1000000 * S + 1 / 2 ^ 58 * Θ + 1001 / 1000 * (401 / 10000 / 2 ^ 53 * q)) :
    (γ + 1 / 2 ^ 40) * (229 / 1000 / 2 ^ 53 * s + 1 / 2 ^ 79 * Θ) + 76 / 1000 / 2 ^ 53 * Θ + 80 / 1000 / 2 ^ 53 * S + 44 / 1000 / 2 ^ 53 * s + 402 / 10000 / 2 ^ 53 * q ≤ 4999 / 10000 / 2 ^ 53 * E := by
  have a2 := mul_le_mul_of_nonneg_right γ0 Θ0
  have a3 := mul_le_mul_of_nonneg_right γ1 s0
  by_cases e : n = 0
  · rw [hn e] at h2; linarith only [a2, a3, h2, S1, s1, qE, T0, q0, Θ0, s0]
  · have := En e
    rcases hσ with e | e <;> rw [e] at h2 <;> linarith only [a2, a3, h2, S1, s1, qE, T0, T1, q0, q1, Θ0, s0, this]

/-- The fast path from the values after two steps. -/
theorem fastE_end (b : Bool) {ps pc ps2 oW oT : Pair} {r ς σ b₀ V a' b' f U' C' V' Ws Wp T : ℝ} {n : ℕ} {k x sc is t0 : Binary64} {w : EndV} (h : SCOK ps pc r)
    (hb : b₀ ^ 2 = 1 - val k ^ 2) (k2 : val k ^ 2 < 1) (hz : ScOK sc is ς (val x)) (x0 : 1 / 2 ^ 26 ≤ val x) (x1 : val x ≤ 2 ^ 1024) (sX : ς * val x ≤ 2 ^ 500)
    (fxs : Fin64 (x * sc) ∧ val (x * sc) = ς * val x) (fτ : Fin64 (t0 * sc) ∧ val (t0 * sc) = σ * ς)
    (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (hX : val x = n * Real.pi + σ * r) (E : EndOK w (pv2 ps) a' f U' C')
    (l : GLast (pv2 ps) (pv2 pc) (scN ps pc) a' U' C') (z2 : GSt (pv2 ps) a' b' U' V' C') (z : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) (a8 : 7503 / 10000 ≤ a') (a1 : a' ≤ 1)
    (U1 : U' ≤ 9 / 8) (Ua : (1 - 1 / 2 ^ 40) * a' ≤ U') (hf : a' ^ 2 - b' ^ 2 = f ^ 2) (f1 : f ≤ 2382 / 100000 * a') (s2 : Prn 32 124 ps2 (pv2 ps ^ 2)) (run : GRun b₀ (scA ps pc) 2 (pv2 ps) a' b' U' V' C' Ws T)
    (hWs : Ws = Wp - 2 ^ 2 / 2 * f ^ 2) (hW : Prn 1860 56 oW Wp) (wω : 7683 / 10000 * a' ≤ Wp)
    (fT : Fin64 oT.1 ∧ Fin64 oT.2) (lT : |val oT.2| ≤ 5 / 2 ^ 53 * pv2 ps) (hT : |val oT.1 + val oT.2 - T| ≤ 44 / 1000 / 2 ^ 53 * pv2 ps) (T0 : 0 ≤ T) (T1 : T ≤ 45 / 100 * pv2 ps) :
    Close64 (eEnd b ps w oW oT (fTh (x * sc) (t0 * sc) (atPair b (fastT b ps ps2 pc w.a w.U w.C))) (d64 0x4010000000000000) (t0 * sc) is) (incE (val k ^ 2) (val x)) 0 := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨ς0, ς1, -⟩ := hz.bounds
  have hς : ς = 1 ∨ ς = 1 / 2 ^ 530 := hz.h.imp And.left And.left
  obtain ⟨d1, d2, d3, d4, d5⟩ := fast_angle b h s2 E l z2 (by linarith only [a8]) a1 U1 rfl z
  have ssc := l.ssc
  have s0 := h.hs.pos
  have c0 := h.hc.pos
  obtain ⟨S1, -⟩ := h.size
  have q0 := h.sin0
  have es := abs_le.1 h.es
  have near' : |scA ps pc - r| ≤ 401 / 10000 / 2 ^ 53 * Real.sin r := by
    refine h.near.trans ?_
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one r) q0.le
    linarith only [this, q0]
  have hd : |val (atPair b (fastT b ps ps2 pc w.a w.U w.C)).1 + val (atPair b (fastT b ps ps2 pc w.a w.U w.C)).2 - (gAng (pv2 ps) a' U' - scA ps pc)| ≤ 229 / 1000 / 2 ^ 53 * pv2 ps := by
    refine d5.trans (mul_le_mul_of_nonneg_right (by linarith only [ssc]) s0.le)
  generalize atPair b (fastT b ps ps2 pc w.a w.U w.C) = d at *
  obtain ⟨t1, -, t3, -⟩ := ellT_ge hσ hn z2.ang_nonneg z2.ang_le
  have hΘ : ellT n σ (gAng (pv2 ps) a' U') + 1 * (σ * (r - scA ps pc)) = val x + σ * (gAng (pv2 ps) a' U' - scA ps pc) := by rw [hX]; unfold ellT; ring
  have sΘ : pv2 ps ≤ 151 / 100 * ellT n σ (gAng (pv2 ps) a' U') := by
    have v := (Real.sin_le z2.ang_nonneg).trans t1
    rw [z2.sin, div_le_iff₀ z2.U0] at v
    have e1 := mul_le_mul_of_nonneg_left U1 t3
    have e2 := mul_le_mul_of_nonneg_right a8 s0.le
    linarith only [v, e1, e2, t3]
  have nn := abs_le.1 near'
  have Xb : val x ≤ 21 / 10 * ellT n σ (gAng (pv2 ps) a' U') := by
    have a := abs_le.1 hd
    have c := abs_le.1 d3
    have e := abs_le.1 d4
    have : |gAng (pv2 ps) a' U' - scA ps pc| ≤ 67 / 100 * pv2 ps := by
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, e.1, e.2, s0]
    have := abs_le.1 this
    rcases hσ with q | q <;> rw [q] at hΘ <;> rw [q] at sΘ ⊢ <;> linarith only [hΘ, this.1, this.2, sΘ, t3, s0, nn.1, nn.2, es.1, q0]
  have dv : |1 * (σ * (r - scA ps pc))| ≤ 1 / 2 ^ 50 * ellT n σ (gAng (pv2 ps) a' U') := by
    have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
    rw [one_mul, abs_mul, σ1, one_mul, abs_sub_comm]
    linarith only [near', es.1, sΘ, t3, q0]
  have dv := abs_le.1 dv
  obtain ⟨u1, u2, u3, u4⟩ := fTh_near hς hσ fxs.1 fxs.2 xp sX fτ.1 fτ.2 d1 d2 d3 d4 (le_trans (by norm_num) h.hs.lo) (S1.trans (by norm_num)) hd hΘ (by linarith only [Xb, dv.1, t3])
    (by linarith only [sΘ, dv.1, t3])
  have U0 : 3 / 4 ≤ U' := by linarith only [Ua, a8]
  have hU : Fin64 w.U.1 ∧ |val w.U.1 - U'| ≤ 4 / 2 ^ 53 * U' := by
    obtain ⟨Y, hY, eY⟩ := E.hU
    refine ⟨hY.fh, ?_⟩
    have a := abs_le.1 (hY.headT (by norm_num))
    have c := abs_le.1 eY
    have e : 613 / 1000 / 2 ^ 53 * a' * pv2 ps ^ 2 ≤ 613 / 1000 / 2 ^ 53 * 1 * (1 + 1 / 2 ^ 50) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) (pow_le_pow_left₀ s0.le S1 2) (sq_nonneg _) (by norm_num)
    norm_num at a c e ⊢
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, e, U0]
  have C0 : 0 < C' := (mul_pos l.a0 l.c0).trans_le l.Cl
  have ap := z2.a0
  have f4 : Fin64 (d64 0x4010000000000000) ∧ val (d64 0x4010000000000000) = 2 ^ 2 := by
    have := of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel); exact ⟨this.1, by rw [this.2]; norm_num⟩
  -- the real values
  have v0 : 0 ≤ f / a' := div_nonneg E.f0 ap.le
  have v1 : f / a' ≤ 2382 / 100000 := by rw [div_le_iff₀ ap]; exact f1
  have μ1 : (f / a') ^ 2 ≤ (2382 / 100000) ^ 2 := pow_le_pow_left₀ v0 v1 2
  have fμ : f ^ 2 = (f / a') ^ 2 * a' ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have hμ : a' ^ 2 - b' ^ 2 = (f / a') ^ 2 * a' ^ 2 := by rw [hf, fμ]
  have hW' : Ws = Wp - 2 ^ 2 * a' * a' * (f / a') ^ 2 / 2 := by
    rw [show 2 ^ 2 * a' * a' * (f / a') ^ 2 / 2 = 2 ^ 2 / 2 * ((f / a') ^ 2 * a' ^ 2) by ring, ← fμ]; exact hWs
  have Aμ : 2 ^ 2 * a' * (f / a') ^ 2 ≤ 23 / 10000 := by
    have := mul_le_mul a1 μ1 (sq_nonneg _) zero_le_one; linarith only [this]
  have μ0 : 0 ≤ (f / a') ^ 2 := sq_nonneg _
  have μ2 : (f / a') ^ 2 ≤ 57 / 100000 := μ1.trans (by norm_num)
  have m0 : 0 ≤ val k ^ 2 := sq_nonneg _
  have A0 : 102 / 100 ≤ 2 ^ 2 * a' := by linarith only [a8]
  have A1 : 2 ^ 2 * a' ≤ 64 := by linarith only [a1]
  obtain ⟨w0, w1, tr⟩ := run.E_omega hb m0 k2.le μ0 μ2 hμ rfl hW' A0 A1 Aμ
  obtain ⟨-, γ1, γ2⟩ := run.E_gamma hb m0 k2.le μ0 (μ2.trans (by norm_num)) hμ rfl hW' tr (by norm_num)
  have γ0 := ellG_ge μ0 μ2 (by linarith only [ap] : 0 ≤ 2 ^ 2 * a') Aμ w0
  have w2 : 7683 / 10000 ≤ Wp / a' := by rw [le_div_iff₀ ap]; exact wω
  have ζ := ellZ_term rfl A0 w0 w1 μ0 μ2 Aμ z2.sin_nonneg z2.sin_le (div_nonneg z2.C0 z2.U0.le) (by rw [div_le_one z2.U0]; exact z2.CU)
  obtain ⟨-, m2⟩ := run.E_main hb m0 k2.le hσ hn μ0 μ2 hμ rfl hW' A0 A1 Aμ ζ near'
  have Sl := z2.S_le Ua
  obtain ⟨g1, g2⟩ := incE_turns_ge (m := val k ^ 2) hσ hn h.r0.le h.r1
  have bud := fastE_bud hσ hn (by linarith only [γ0, w2]) γ1 t3 q0.le (Real.sin_le_one r) ((sin_le_incE k2.le h.r0.le).trans g1) (S := a' * pv2 ps / U') (s := pv2 ps) (by linarith only [Sl, es.2, q0]) s0.le
    (by linarith only [es.2, q0]) T0 T1 (fun q => by
      have := g2 q
      have p := mul_le_mul_of_nonneg_right (show 157 / 100 ≤ Real.pi / 2 by linarith only [Real.pi_gt_d2]) (show 0 ≤ ellG Wp a' (2 ^ 2 * a') ((f / a') ^ 2) - 1 / 2 ^ 50 by linarith only [γ0, w2])
      linarith only [this, p, γ2, γ0, w2]) m2
  rw [← hX] at bud
  have em : eMu (2382 / 100000) ≤ 1103 / 100000 / 2 ^ 53 := by unfold eMu; norm_num
  have em0 : 0 ≤ eMu (2382 / 100000) := by unfold eMu; norm_num
  have Wa : Wp ≤ 102 / 100 * a' := by rwa [div_le_iff₀ ap] at w1
  refine e_end b (ν := 2382 / 100000) (v := 1) (q := 2 * pv2 ps) (i := 2) (Wp := Wp) (eT := 44 / 1000 / 2 ^ 53 * pv2 ps)
    (ε := 229 / 1000 / 2 ^ 53 * pv2 ps + 1 / 2 ^ 79 * ellT n σ (gAng (pv2 ps) a' U'))
    h E.ha E.ff E.hf E.f0 (by norm_num) f1 C0 ⟨E.hC.choose_spec.1.fh, E.hCh.trans (by linarith only [C0])⟩ run hb k2 (by linarith only [a8]) a1 hf hz x0 x1 hσ hn hX fτ.1 fτ.2
    (le_trans (by norm_num) U0) (U1.trans (by norm_num)) hU f4.1 f4.2 A0 (by norm_num) ?_ ?_ ?_ ⟨hW.fh, hW.fl⟩ (hW.err.trans (by linarith only [Wa, ap])) (hW.nm.trans (by linarith only [Wa, ap]))
    hWs fT hT (by rw [abs_of_nonneg T0]; linarith only [T1, s0]) (lT.trans (by linarith only [s0])) ?_ (by linarith only [s0]) (.inr rfl) (by linarith only [sΘ, t3]) u1 u2 (by linarith only [sΘ, t3])
    (u3.trans (mul_le_mul_of_nonneg_left (by linarith only [dv.2, t3]) ς0.le)) (u4.trans ?_) bud
  · linarith only [a1]
  · have := mul_le_mul_of_nonneg_right a1 em0; linarith only [this, em]
  · have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ eMu (2382 / 100000) + 24 * (2382 / 100000) ^ 2 / 2 ^ 53 + 1 / 2 ^ 100 by positivity); linarith only [this, em]
  · have hT := abs_le.1 hT
    have lT := abs_le.1 lT
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hT.1, hT.2, lT.1, lT.2, T0, T1, S1, s0]
  · have := mul_nonneg ς0.le (show 0 ≤ ellT n σ (gAng (pv2 ps) a' U') + 1 * (σ * (r - scA ps pc)) by linarith only [dv.1, t3])
    linarith only [this]

/-- **`E` on the fast path.** -/
theorem fastE_ok (b : Bool) {k x : Binary64} (fk : Fin64 k) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 27 / 32) (x0 : 1 / 2 ^ 26 ≤ val x) :
    Close64 (fastE b k x) (incE (val k ^ 2) (val x)) 0 := by
  obtain ⟨r, σ, n, h, fσ, vσ, hσ, hX, hn⟩ := argF_ok b fx x0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨ς, hz, gx⟩ := scP_ok fx xp
  have k3 : val k ^ 2 ≤ (27 / 32) ^ 2 := pow_le_pow_left₀ k0 k1 2
  have k2 : val k ^ 2 < 1 := k3.trans_lt (by norm_num)
  obtain ⟨G, s2, bh⟩ := start_ok b h fk k0 (by linarith only [k1])
  have B1 : 53673 / 100000 ≤ √(1 - val k ^ 2) := Real.le_sqrt_of_sq_le (by norm_num at k3 ⊢; linarith only [k3])
  have B0 : 5 / 11 ≤ √(1 - val k ^ 2) := by linarith only [B1]
  obtain ⟨x1, sX, fxs, fτ⟩ := sc_vals hz gx xp fx hσ fσ vσ
  unfold fastE
  generalize argF b x = R at *
  obtain ⟨ps, pc, t0⟩ := R
  dsimp only at h fσ vσ G s2 bh fτ ⊢
  generalize gStart b k ps pc = g at *
  obtain ⟨ps2, g⟩ := g
  dsimp only at G s2 bh ⊢
  have bb : √(1 - val k ^ 2) ^ 2 = 1 - val k ^ 2 := Real.sq_sqrt (by linarith only [k2])
  generalize √(1 - val k ^ 2) = b₀ at *
  generalize √(pv2 pc ^ 2 + (1 - val k ^ 2) * pv2 ps ^ 2) = V at *
  have z : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc) := G.z.toGSt
  have m := start_mid h z B0
  have E := endS_ok b (pab := g.b) G (by norm_num) m (h.hs.mono' (by norm_num)) (s2.mono' (by norm_num)) (by rw [one_mul]; exact G.hb.mono (by norm_num) (by norm_num))
    (by rw [one_mul]; refine bh.trans ?_; have := z.b0; linarith only [this]) h.size.1
  obtain ⟨l, a7, a1, U1⟩ := last_two h z B0 rfl rfl rfl rfl rfl
  have run := (start_run z).next.next
  have z2 := z.next.next
  have b9 := z.ab
  have NN := m.U_ge
  have UN := m.next.U_ge
  have Ua := m.next.next.U_ge
  have p0 : 0 ≤ (1 + b₀) / 2 := by linarith only [B0]
  have q0 : 0 ≤ (1 + b₀) / 2 * √(1 * b₀) := mul_nonneg p0 (Real.sqrt_nonneg _)
  have rr := ratio_next (ρ := 53673 / 100000) (σ := 95347 / 100000) one_pos z.ab (by rw [mul_one]; exact B1) (by norm_num) (by norm_num) (by norm_num)
  have βα : √(1 * b₀) ≤ (1 + b₀) / 2 := z.next.ab
  have a8 : 7503 / 10000 ≤ ((1 + b₀) / 2 + √(1 * b₀)) / 2 := by linarith only [rr, B1]
  obtain ⟨X, hXU, eXU⟩ := E.hU
  have s0 := h.hs.pos
  have c0 := h.hc.pos
  obtain ⟨S1, C1⟩ := h.size
  have eXU' : |X - ((scN ps pc + V) / 2 + gV (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) / 2| ≤ 6131 / 10000 / 2 ^ 53 * (((scN ps pc + V) / 2 + gV (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) / 2) := by
    refine eXU.trans ?_
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0.le S1 2) (show 0 ≤ ((1 + b₀) / 2 + √(1 * b₀)) / 2 by linarith only [a8])
    norm_num at e ⊢
    norm_num at Ua a8
    linarith only [e, Ua, a8]
  have TT := fastTT_near b G (h.hc.toPr.mono le_rfl le_rfl) fk k0 (by linarith only [k1]) bb (by linarith only [(abs_le.1 h.norm.2.2.1).1, (by norm_num : (1 : ℝ) / 2 ^ 58 ≤ 1 / 10)])
    hXU eXU' B1 (by linarith only [Ua, a8]) U1 NN UN
  have hf : (((1 + b₀) / 2 + √(1 * b₀)) / 2) ^ 2 - √((1 + b₀) / 2 * √(1 * b₀)) ^ 2 = (((1 + b₀) / 2 - √(1 * b₀)) / 2) ^ 2 := by
    rw [Real.sq_sqrt q0]; ring
  have f1 : ((1 + b₀) / 2 - √(1 * b₀)) / 2 ≤ 2382 / 100000 * (((1 + b₀) / 2 + √(1 * b₀)) / 2) := by linarith only [rr, p0]
  have W1 : (1 + b₀ ^ 2) / 2 - 2 ^ 0 * ((1 - b₀) / 2) ^ 2 - 2 ^ (0 + 1) * (((1 + b₀) / 2 - √(1 * b₀)) / 2) ^ 2 = ((1 + b₀) / 2) ^ 2 - 2 ^ 2 / 2 * (((1 + b₀) / 2 - √(1 * b₀)) / 2) ^ 2 := by ring
  have wω : 7683 / 10000 * (((1 + b₀) / 2 + √(1 * b₀)) / 2) ≤ ((1 + b₀) / 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 7683 / 10000 ≤ (1 + b₀) / 2 by linarith only [B1]) p0
    linarith only [this, βα]
  exact fastE_end b h bb k2 hz x0 x1 sX fxs fτ hσ hn hX E l z2 z a8 a1 U1 Ua hf f1 s2 run W1 TT.1 wω TT.2.1 TT.2.2.1 TT.2.2.2.1 TT.2.2.2.2.1 TT.2.2.2.2.2

end Mathri.Special.F64
