/-
The end of `E(k, φ)`: from the values after some steps, the angle and the sums `W` and `T` in pairs to the result
(`eEnd`, `e_end`).
-/
module

public import Mathri.Special.F64.EllF1
public import Mathri.Special.F64.EllSumE
public import Mathri.Special.F64.EllSumV
import Mathri.Special.F64.EllThFast
import Mathri.Special.F64.Plain
import Mathri.Special.Real.EllRed
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The size of the term in `μ`. -/
theorem ellZ_term {A ω μ S R Wp a : ℝ} (hω : ω = Wp / a) (A0 : 102 / 100 ≤ A) (ω0 : 1 / 2 ≤ ω) (ω1 : ω ≤ 102 / 100) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 57 / 100000) (Aμ : A * μ ≤ 23 / 10000)
    (S0 : 0 ≤ S) (S1 : S ≤ 1) (R0 : 0 ≤ R) (R1 : R ≤ 1) : |S * R * μ * ellZ Wp a A μ (S ^ 2)| ≤ 1155 / 1000000 * S := by
  have q0 : 0 ≤ S ^ 2 := sq_nonneg S
  have q1 : S ^ 2 ≤ 1 := pow_le_one₀ S0 S1
  have Y1 := ellY_le μ0 μ1 q0 q1
  obtain ⟨X0, X1⟩ := ellX_le' μ0 μ1 q0 q1
  have Ap : 0 < A := by linarith only [A0]
  have ωA : |ω - A| ≤ A := by rw [abs_le]; constructor <;> linarith only [ω0, ω1, A0]
  have Z : |ellZ Wp a A μ (S ^ 2)| ≤ 502 / 1000 * A := by
    unfold ellZ
    rw [← hω]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos Ap, abs_of_nonneg X0]
    have h1 := mul_le_mul_of_nonneg_left Y1 Ap.le
    have h2 := mul_le_mul ωA X1 X0 Ap.le
    linarith only [h1, h2, Ap]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left Z (show 0 ≤ S * R * μ by positivity)
  have h2 := mul_le_mul_of_nonneg_left R1 (mul_nonneg S0 (mul_nonneg Ap.le μ0))
  have h3 := mul_le_mul_of_nonneg_left Aμ S0
  linarith only [h1, h2, h3, S0]

/-- The end of `E`: the last sum, scaled back. `pw` is `2^i`. -/
def eEnd (b : Bool) (s : Pair) (w : EndV) (W T th : Pair) (pw τ is : Binary64) : Binary64 :=
  let ia := pInv b w.a
  let z := sumE b th ia W T (pw * w.a.1) τ (sumV b ia.1 w.f w.a.1 w.U.1 s.1 w.C.1 τ)
  (z.1 + z.2) * is

/-- **The end.** `ε` bounds the error of the angle, `eT` that of `T`. -/
theorem e_end (b : Bool) {ps pc W T : Pair} {r ς σ X ε eT b₀ a' b' f U' C' V' Ws Ts Wp ν v q : ℝ} {n i : ℕ} {k sc is τ pw : Binary64} {w : EndV} {th : Pair} (h : SCOK ps pc r)
    (ha : ∃ K, 0 ≤ K ∧ K + 32 ≤ 2 ^ 30 ∧ Prn K 28 w.a a')
    (ff : Fin64 w.f) (hwf : |val w.f - f| ≤ 13 / 100 / 2 ^ 53 * a') (f0 : 0 ≤ f) (ν1 : ν ≤ 2385 / 100000) (f1 : f ≤ ν * a') (C0 : 0 < C')
    (hCh : Fin64 w.C.1 ∧ |val w.C.1 - C'| ≤ 4 / 2 ^ 53 * C') (g : GRun b₀ (scA ps pc) i (pv2 ps) a' b' U' V' C' Ws Ts) (hb : b₀ ^ 2 = 1 - val k ^ 2) (k1 : val k ^ 2 < 1)
    (a0 : 1 / 32 ≤ a') (a1 : a' ≤ 1) (hf : a' ^ 2 - b' ^ 2 = f ^ 2) (hz : ScOK sc is ς X) (X0 : 1 / 2 ^ 26 ≤ X) (X1 : X ≤ 2 ^ 1024)
    (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (hX : X = n * Real.pi + σ * r) (fτ : Fin64 τ) (vτ : val τ = σ * ς)
    (U0 : 1 / 2 ^ 40 ≤ U') (U1 : U' ≤ 2) (hUh : Fin64 w.U.1 ∧ |val w.U.1 - U'| ≤ 4 / 2 ^ 53 * U')
    (fp : Fin64 pw) (vp : val pw = 2 ^ i) (A0 : 102 / 100 ≤ 2 ^ i * a') (i6 : i ≤ 6) (Aν : 2 ^ i * a' * ν ^ 2 ≤ 23 / 10000) (Ae : 2 ^ i * a' * eMu ν ≤ 47 / 1000 / 2 ^ 53)
    (AG : 2 ^ i * a' * (eMu ν + 24 * ν ^ 2 / 2 ^ 53 + 1 / 2 ^ 100) ≤ 100 / 1000 / 2 ^ 53)
    (fW : Fin64 W.1 ∧ Fin64 W.2) (hW : |val W.1 + val W.2 - Wp| ≤ 1 / 2 ^ 66 * a') (hW2 : |val W.2| ≤ 3 / 2 / 2 ^ 53 * a') (hWs : Ws = Wp - 2 ^ i / 2 * f ^ 2)
    (fT : Fin64 T.1 ∧ Fin64 T.2) (hTe : |val T.1 + val T.2 - Ts| ≤ eT) (Tq : |Ts| ≤ q) (Tl : |val T.2| ≤ 1 / 2 ^ 45 * q) (T4 : |val T.1| ≤ 64 ∧ |val T.2| ≤ 64) (eq : eT ≤ 1 / 2 ^ 45 * q)
    (hv : v = 0 ∨ v = 1) (qΘ : q ≤ 4000 * ellT n σ (gAng (pv2 ps) a' U'))
    (ft : Fin64 th.1) (fl : Fin64 th.2) (ε1 : ε ≤ 1 / 2 ^ 49 * ellT n σ (gAng (pv2 ps) a' U'))
    (hth : |val th.1 + val th.2 - ς * (ellT n σ (gAng (pv2 ps) a' U') + v * (σ * (r - scA ps pc)))| ≤ ς * ε)
    (hl : |val th.2| ≤ 1 / 2 ^ 44 * (ς * (ellT n σ (gAng (pv2 ps) a' U') + v * (σ * (r - scA ps pc)))))
    (hB : (ellG Wp a' (2 ^ i * a') ((f / a') ^ 2) + 1 / 2 ^ 40) * ε + 76 / 1000 / 2 ^ 53 * ellT n σ (gAng (pv2 ps) a' U') + 80 / 1000 / 2 ^ 53 * (a' * pv2 ps / U') + eT + 402 / 10000 / 2 ^ 53 * Real.sin r ≤
      4999 / 10000 / 2 ^ 53 * incE (val k ^ 2) X) :
    Close64 (eEnd b ps w W T th pw τ is) (incE (val k ^ 2) X) 0 := by
  obtain ⟨K, K0, K1, ha⟩ := ha
  obtain ⟨ς0, ς1, -⟩ := hz.bounds
  have hς : ς = 1 ∨ ς = 1 / 2 ^ 530 := hz.h.imp And.left And.left
  obtain ⟨y1, y2, y3, y4, y5⟩ := pInv_near b ha K0 (by linarith only [K1, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 38)]) (by norm_num) a0 a1
  have z := g.toGSt
  have ap := z.a0
  have s0 := h.hs.pos
  obtain ⟨S1, C1⟩ := h.size
  have σ1 : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
  have SU : a' * pv2 ps ≤ U' := by have := z.sin_le; rwa [div_le_one z.U0] at this
  have τa : |val τ| = ς := by rw [vτ, abs_mul, σ1, one_mul, abs_of_pos ς0]
  have t : |val τ| ≤ 1 := τa.le.trans ς1
  have hah := ha.headT (by linarith only [K1, (by norm_num : (2 : ℝ) ^ 30 ≤ 2 ^ 40)])
  have ν0 : 0 ≤ ν := nonneg_of_mul_nonneg_left (f0.trans f1) ap
  have f1' : f ≤ 381 / 10000 * a' := f1.trans (mul_le_mul_of_nonneg_right (ν1.trans (by norm_num)) ap.le)
  have so := sumV_ok b a0 a1 y1 y3 ff hwf f0 f1' ha.fh hah hUh.1 hUh.2 h.hs.fh
    (h.hs.headT (by norm_num)) hCh.1 hCh.2 U0 U1 s0 (S1.trans (by norm_num)) C0 SU z.CU fτ t
  obtain ⟨n1, n2⟩ := sumV_near b a0 a1 y1 y3 ff hwf f0 (ν1.trans (by norm_num)) f1 ha.fh hah hUh.1 hUh.2 h.hs.fh
    (h.hs.headT (by norm_num)) hCh.1 hCh.2 U0 U1 s0 (S1.trans (by norm_num)) C0 SU z.CU fτ t
  unfold eEnd
  dsimp only
  generalize sumV b (pInv b w.a).1 w.f w.a.1 w.U.1 ps.1 w.C.1 τ = vv at *
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (f / a') ^ 2 := ⟨_, rfl⟩
  rw [← hμ] at so n1 n2
  have μ0 : 0 ≤ μ := by rw [hμ]; exact sq_nonneg _
  have v1 : f / a' ≤ ν := by rw [div_le_iff₀ ap]; exact f1
  have μν : μ ≤ ν ^ 2 := by rw [hμ]; exact pow_le_pow_left₀ (div_nonneg f0 ap.le) v1 2
  have νν : ν ^ 2 ≤ 2385 / 100000 * ν := by rw [sq]; exact mul_le_mul_of_nonneg_right ν1 ν0
  have μ1 : μ ≤ 57 / 100000 := by linarith only [μν, νν, ν1]
  have fμ : f ^ 2 = μ * a' ^ 2 := by rw [hμ, div_pow, div_mul_cancel₀ _ (by positivity)]
  have hμ' : a' ^ 2 - b' ^ 2 = μ * a' ^ 2 := by rw [hf, fμ]
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ i * a' := ⟨_, rfl⟩
  rw [← hA] at A0 Aν Ae AG hB
  rw [← hμ] at hB
  have Ap : 0 < A := by linarith only [A0]
  have p64 : (2 : ℝ) ^ i ≤ 64 := (pow_le_pow_right₀ (by norm_num) i6).trans (by norm_num)
  have A1 : A ≤ 64 := by rw [hA]; exact (mul_le_of_le_one_right (by positivity) a1).trans p64
  have Aμ : A * μ ≤ 23 / 10000 := (mul_le_mul_of_nonneg_left μν Ap.le).trans Aν
  have hWs' : Ws = Wp - A * a' * μ / 2 := by rw [hWs, fμ, hA]; ring
  have m0 : 0 ≤ val k ^ 2 := sq_nonneg _
  obtain ⟨ω0, ω1, tr⟩ := g.E_omega hb m0 k1.le μ0 μ1 hμ' hA hWs' A0 A1 Aμ
  have trs : (1 : ℝ) / 1000 / 2 ^ 53 ≤ 1 / 2 ^ 50 := by norm_num
  obtain ⟨γ0, γ1, -⟩ := g.E_gamma hb m0 k1.le μ0 (μ1.trans (by norm_num)) hμ' hA hWs' tr trs
  have En := g.E_near (n := n) (r := r) hb m0 k1.le hσ μ0 (μ1.trans (by norm_num)) hμ' hA hWs' tr trs hv
  rw [← hX] at En
  have W0 : 1 / 2 * a' ≤ Wp := by rwa [le_div_iff₀ ap] at ω0
  have W1 : Wp ≤ 102 / 100 * a' := by rwa [div_le_iff₀ ap] at ω1
  -- `A`
  have big : (1024 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fA, -, eA⟩ := op_mul fp ha.fh (by
    have := abs_le.1 hah
    rw [vp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ i)]
    refine (mul_le_mul p64 (show |val w.a.1| ≤ 2 by rw [abs_le]; constructor <;> linarith only [this.1, this.2, a1, ap]) (abs_nonneg _) (by norm_num)).trans (by linarith only [big]))
  have eA : |val (pw * w.a.1) - A| ≤ 3 / 2 ^ 53 * A := by
    have p := mul_le_mul_of_nonneg_left hah (show (0 : ℝ) ≤ 2 ^ i by positivity)
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ i by positivity), ← abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ i by positivity)] at p
    have p' : |2 ^ i * val w.a.1 - A| ≤ 5 / 4 / 2 ^ 53 * A := by
      rw [hA]; refine le_trans (le_of_eq ?_) (p.trans (le_of_eq (by ring))); congr 1; ring
    rw [vp] at eA
    have p1 := abs_le.1 p'
    have q1 : |2 ^ i * val w.a.1| ≤ 3 / 2 * A := by rw [abs_le]; constructor <;> linarith only [p1.1, p1.2, Ap]
    have := abs_le.1 eA
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, p1.1, p1.2, q1, A0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 / 1000)]
  -- the sizes
  have θ0 := z.ang_nonneg
  have q0 := h.sin0
  have S0 := z.sin_nonneg
  have S9 := z.sin_le
  have Sθ : Real.sin r / 80 ≤ gAng (pv2 ps) a' U' := by
    refine le_trans ?_ (Real.sin_le θ0)
    rw [z.sin, div_le_div_iff₀ (by norm_num) z.U0]
    have e := (abs_le.1 h.es).1
    have a9 := mul_le_mul_of_nonneg_right a0 s0.le
    have a8 := mul_le_mul_of_nonneg_left U1 q0.le
    linarith only [e, a9, a8, q0]
  obtain ⟨T1, T2⟩ := ellT_size hσ hn hX h.r0 h.r1 θ0 z.ang_le Sθ
  obtain ⟨T3, T3', T5, -⟩ := ellT_ge hσ hn θ0 z.ang_le
  have near : |scA ps pc - r| ≤ 401 / 10000 / 2 ^ 53 * Real.sin r := by
    refine h.near.trans ?_
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one r) q0.le
    linarith only [this, q0]
  obtain ⟨E1, E2, E3⟩ := incE_size m0 k1.le hσ hn h.r0.le h.r1
  rw [← hX] at E1 E2 E3
  have xp : 0 < X := lt_of_lt_of_le (by positivity) X0
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = ellT n σ (gAng (pv2 ps) a' U') := ⟨_, rfl⟩
  obtain ⟨Θv, hΘv⟩ : ∃ Θv, Θv = Θ + v * (σ * (r - scA ps pc)) := ⟨_, rfl⟩
  have Sθ' : a' * pv2 ps / U' ≤ gAng (pv2 ps) a' U' := by rw [← z.sin]; exact Real.sin_le θ0
  rw [← hΘ] at qΘ hth hl ε1 hB T1 T2 T3 T3' T5 En
  rw [← hΘv] at hth hl En
  have Θ0 : 0 < Θ := lt_of_lt_of_le (by positivity) T1
  have dv : |Θv - Θ| ≤ 1 / 2 ^ 50 * Θ := by
    rw [hΘv, add_sub_cancel_left]
    have : |v * (σ * (r - scA ps pc))| ≤ |scA ps pc - r| := by
      rw [abs_mul, abs_mul, σ1, one_mul, abs_sub_comm r]
      exact mul_le_of_le_one_left (abs_nonneg _) (by rcases hv with q | q <;> rw [q] <;> norm_num)
    linarith only [this, near, Sθ, T3, Θ0]
  have dv' := abs_le.1 dv
  have Tb : 1 / 2 ^ 470 ≤ ς * Θv ∧ ς * Θv ≤ 2 ^ 498 := by
    rcases hz.h with ⟨a, -, c⟩ | ⟨a, -, c⟩
    · rw [a, one_mul]
      have : (2 : ℝ) ^ 100 * 2 + 4 ≤ 2 ^ 498 := by norm_num
      exact ⟨by linarith only [T1, X0, dv'.1, Θ0, (by norm_num : (1 : ℝ) / 2 ^ 470 ≤ 1 / 2 ^ 26 / 400)], by linarith only [T2, this, c, dv'.2, Θ0]⟩
    · rw [a]
      constructor
      · have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ 90 ≤ Θv by linarith only [T1, c, dv'.1, Θ0, (by norm_num : (2 : ℝ) ^ 90 * 400 ≤ 2 ^ 100)]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact le_trans (by norm_num) this
      · have := mul_le_mul_of_nonneg_left (show Θv ≤ 2 * 2 ^ 1024 + 4 by linarith only [T2, X1, dv'.2, Θ0]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact this.trans (by norm_num)
  have w0 : |val τ * (a' * pv2 ps / U')| = ς * (a' * pv2 ps / U') := by rw [abs_mul, τa, abs_of_nonneg S0]
  have WT : |val τ * (a' * pv2 ps / U')| ≤ 1001 / 1000 * (ς * Θv) := by
    rw [w0]
    have := mul_le_mul_of_nonneg_left (show a' * pv2 ps / U' ≤ 1001 / 1000 * Θv by linarith only [Sθ', T3, dv'.1, Θ0]) ς0.le
    linarith only [this]
  obtain ⟨u1, u1'⟩ := tau_mul hς hσ fτ vτ fT.1 T4.1
  obtain ⟨u2, u2'⟩ := tau_mul hς hσ fτ vτ fT.2 T4.2
  rw [← vτ] at u1' u2'
  obtain ⟨g1, g2, g3⟩ := sumE_near b (th := th) (ia := pInv b w.a) hW fW hW2 a0 a1 W0 W1 y1 y2 y3 y4 y5 fA eA A0 A1 μ0 μ1 (e := eMu ν)
    (by unfold eMu; linarith only [νν, ν1, ν0]) Aμ Ae AG so.fm n1 so.fp so.p0 so.fS so.S2 S0 S9 (div_nonneg C0.le z.U0.le) (by rw [div_le_one z.U0]; exact z.CU) so.fG n2
    Tb.1 Tb.2 ft fl hl (ε := ς * ε)
    (by have := mul_le_mul_of_nonneg_left (show ε ≤ 1 / 2 ^ 48 * Θv by linarith only [ε1, dv'.1, Θ0]) ς0.le; linarith only [this]) hth WT ⟨u1, u2⟩ u1' u2' hTe Tq Tl
    (by rw [τa]; have := mul_le_mul_of_nonneg_left (show q ≤ 4096 * Θv by linarith only [qΘ, dv'.1, Θ0]) ς0.le; linarith only [this]) eq
  refine final_close hz g1 g2 (le_trans (by norm_num) X0) X1 E2 (by linarith only [E3, xp]) ?_
  rw [w0, τa, vτ, abs_of_nonneg (show 0 ≤ ellG Wp a' A μ by linarith only [γ0])] at g3
  generalize sumE b th (pInv b w.a) W T (pw * w.a.1) τ vv = o at *
  have En' := mul_le_mul_of_nonneg_left En ς0.le
  rw [← abs_of_pos ς0, ← abs_mul, abs_of_pos ς0] at En'
  have := abs_add_le _ _ |>.trans (add_le_add g3 En')
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · congr 1; ring
  · have hB' := mul_le_mul_of_nonneg_left hB ς0.le
    refine le_trans ?_ (hB'.trans (le_of_eq (by ring)))
    have c1 : (n * Real.pi + gAng (pv2 ps) a' U') ≤ 3 * Θ := T3'.trans (by split_ifs <;> linarith only [Θ0])
    have c2 := mul_le_mul_of_nonneg_left (show 72 / 1000 / 2 ^ 53 * Θv + (1 / 1000 / 2 ^ 53 * (n * Real.pi + gAng (pv2 ps) a' U') + (1 + 1 / 2 ^ 50) * |scA ps pc - r|) ≤
      76 / 1000 / 2 ^ 53 * Θ + 402 / 10000 / 2 ^ 53 * Real.sin r by linarith only [c1, dv'.2, near, q0, Θ0]) ς0.le
    linarith only [c2]

end Mathri.Special.F64
