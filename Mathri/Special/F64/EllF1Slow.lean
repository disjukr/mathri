/-
The slow path of the binary64 `ellint_1(k, φ)`: six steps of Gauss's transformation in pairs, for every `k < 1`
(`slowF`, `slowF_ok`).
-/
module

public import Mathri.Special.F64.EllF1
public import Mathri.Special.F64.EllThSlow
public import Mathri.Special.F64.EllSlow
public import Mathri.Special.F64.EllHalf
public import Mathri.Special.F64.EllArgZ
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `F(k, x)` for `0 ≤ k < 1`, `2^-26 ≤ x`. -/
def slowF (b : Bool) (k x : Binary64) : Binary64 :=
  let R := argF b x
  let G := gStart b k R.1 R.2.1
  let w := slowS b R.1 G.1 G.2
  let z := scP x
  let τ := R.2.2 * z.1
  fEnd b R.1 w (sTh (x * z.1) z.1 τ (redZ b x) (thP b R.1 w.a w.U w.C)) τ z.2

/-- The scaled argument and sign. -/
theorem sc_vals {x sc is t0 : Binary64} {ς σ : ℝ} (hz : ScOK sc is ς (val x)) (gx : OnGrid (val x * ς)) (xp : 0 < val x) (fx : Fin64 x)
    (hσ : σ = 1 ∨ σ = -1) (fσ : Fin64 t0) (vσ : val t0 = σ) :
    val x ≤ 2 ^ 1024 ∧ ς * val x ≤ 2 ^ 500 ∧ (Fin64 (x * sc) ∧ val (x * sc) = ς * val x) ∧ Fin64 (t0 * sc) ∧ val (t0 * sc) = σ * ς := by
  have x1 : val x ≤ 2 ^ 1024 := by
    have := (Mathri.Sin.abs_val_lt_1024 fx).le; rw [abs_of_pos xp] at this; norm_num at this ⊢; exact this
  obtain ⟨ς0, ς1, -⟩ := hz.bounds
  have sX : ς * val x ≤ 2 ^ 500 := by
    rcases hz.h with ⟨a, -, c⟩ | ⟨a, -, c⟩
    · rw [a, one_mul]; exact c.le.trans (by norm_num)
    · rw [a]; exact (mul_le_mul_of_nonneg_left x1 (by positivity)).trans (by norm_num)
  refine ⟨x1, sX, ?_, ?_⟩
  · obtain ⟨u1, u2, -⟩ := op_mul fx hz.fc (by rw [hz.vc, abs_of_pos (mul_pos xp ς0), mul_comm]; exact sX.trans (by norm_num))
    exact ⟨u1, by rw [u2, hz.vc, roundAt_of_onGrid gx, mul_comm]⟩
  · have g : OnGrid ς := by have := onGrid_val hz.fc; rwa [hz.vc] at this
    have g' : OnGrid (σ * ς) := by
      rcases hσ with q | q <;> rw [q]
      · rwa [one_mul]
      · rw [neg_one_mul]; exact onGrid_neg g
    obtain ⟨u1, u2, -⟩ := op_mul fσ hz.fc (by
      rw [hz.vc, vσ, abs_mul, abs_of_pos ς0]
      have : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
      rw [this, one_mul]; exact ς1.trans (by norm_num))
    exact ⟨u1, by rw [u2, hz.vc, vσ, roundAt_of_onGrid g']⟩

/-- **`F` on the slow path.** -/
theorem slowF_ok (b : Bool) {k x : Binary64} (fk : Fin64 k) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1 - 1 / 2 ^ 53) (x0 : 1 / 2 ^ 26 ≤ val x) :
    Close64 (slowF b k x) (incF (val k ^ 2) (val x)) 0 := by
  obtain ⟨r, σ, n, h, fσ, vσ, hσ, hX, hn⟩ := argF_ok b fx x0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨ς, hz, gx⟩ := scP_ok fx xp
  have k2 : val k ^ 2 < 1 := by
    have := mul_le_mul k1 k1 k0 (by norm_num)
    rw [← sq] at this; exact lt_of_le_of_lt this (by norm_num)
  obtain ⟨a', b', f, U', V', C', W, T, w⟩ := slowS_ok b h fk k0 k1
  obtain ⟨z1, z2, z3, z4⟩ := redZ_ok b fx x0 hX hσ h.r0 h.r1
  obtain ⟨x1, sX, fxs, fτ⟩ := sc_vals hz gx xp fx hσ fσ vσ
  unfold slowF
  generalize argF b x = R at *
  obtain ⟨ps, pc, t0⟩ := R
  dsimp only at h fσ vσ w fτ ⊢
  generalize slowS b ps (gStart b k ps pc).1 (gStart b k ps pc).2 = e at *
  generalize redZ b x = z at *
  have g := w.run.toGSt
  have s0 := h.hs.pos
  have c0 := h.hc.pos
  obtain ⟨S1, -⟩ := h.size
  have q0 := h.sin0
  have p32 := Real.pi_lt_d2
  have p31 := Real.pi_gt_d2
  obtain ⟨t1, t2, t3, t4, t5⟩ := thP_near b g h.hs w.ha w.hU w.hC w.a0 w.U1
  generalize thP b ps e.a e.U e.C = t at *
  obtain ⟨y1, -, y3, y4⟩ := ellT_ge hσ hn g.ang_nonneg g.ang_le
  have hΘ : ellT n σ (gAng (pv2 ps) a' U') = val x - σ * r + σ * gAng (pv2 ps) a' U' := by rw [hX]; unfold ellT; ring
  -- `r ≤ 29θ`
  have rθ : r ≤ 29 * gAng (pv2 ps) a' U' := by
    have v := Real.sin_le g.ang_nonneg
    rw [g.sin, div_le_iff₀ g.U0] at v
    have e1 := mul_le_mul_of_nonneg_left w.U1 g.ang_nonneg
    have e2 := mul_le_mul_of_nonneg_right w.a0 s0.le
    have es := (abs_le.1 h.es).1
    have m := Real.mul_le_sin h.r0.le h.r1
    have : 634 / 1000 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [p32]
    have := mul_le_mul_of_nonneg_right this h.r0.le
    linarith only [v, e1, e2, es, m, this, h.r0, q0, t5]
  have rΘ : r ≤ 30 * ellT n σ (gAng (pv2 ps) a' U') := by linarith only [rθ, y1, y3]
  have XΘ : val x ≤ 30 * ellT n σ (gAng (pv2 ps) a' U') := by
    by_cases q : n = 0
    · have : val x = r := by rw [hX, hn q, q, Nat.cast_zero]; ring
      rw [this]; exact rΘ
    · have := y4 q
      have r1 := h.r1
      rcases hσ with q | q <;> rw [q] at hΘ <;> rw [q] at this y1 y3 ⊢ <;> linarith only [hΘ, this, r1, y1, y3, h.r0, g.ang_nonneg]
  have Θ0 : 1 / 2 ^ 40 ≤ ellT n σ (gAng (pv2 ps) a' U') := by linarith only [XΘ, x0, (by norm_num : (1 : ℝ) / 2 ^ 40 * 30 ≤ 1 / 2 ^ 26)]
  obtain ⟨u1, u2, u3, u4⟩ := sTh_near (hz.h.imp And.left And.left) hσ fxs.1 fxs.2 xp sX hz.fc hz.vc fτ.1 fτ.2 ⟨z1, z2⟩ z3 z4 h.r0 (h.r1.trans (by linarith only [p32])) rΘ
    ⟨t1, t2⟩ t3 t4 t5 (g.ang_le.trans (by linarith only [p32])) y1 hΘ XΘ Θ0
  have U0 : 1 / 2 ^ 40 ≤ U' := by
    refine le_of_sq_le_sq ?_ g.U0.le
    have N := (abs_le.1 h.norm.2.2.2).1
    have e0 : a' * pv2 pc ≤ C' := (mul_le_of_le_one_left c0.le w.a1).trans w.C1
    have e1 := pow_le_pow_left₀ (mul_nonneg g.a0.le c0.le) e0 2
    have e2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) w.a0 2) (add_nonneg (sq_nonneg (pv2 ps)) (sq_nonneg (pv2 pc)))
    rw [g.hU]; norm_num at e2 N ⊢; linarith only [N, e1, e2]
  refine f_end b (D := 0) (η := 24 / 100 / 2 ^ 53) h ⟨2 ^ 26, by norm_num, by norm_num, w.ha⟩ w.ff w.hf w.f0 (w.f1.trans (by linarith only [g.a0])) (c0.trans_le w.C1) ⟨w.hC.fh, w.hCh⟩
    w.run (Real.sq_sqrt (by linarith only [k2])) k2 (by linarith only [w.a0]) w.a1 w.f2 hz x0 x1 hσ hn hX fτ.1 fτ.2 U0 (w.U1.trans (by norm_num))
    ⟨w.hU.fh, (w.hU.headT (by norm_num)).trans (by linarith only [g.U0])⟩ u1 u2 le_rfl (by norm_num) (by norm_num) (by
      rw [zero_mul, zero_add]
      exact u3.trans (mul_le_mul_of_nonneg_left (by linarith only [y1, y3]) hz.bounds.1.le)) u4 ?_
  split_ifs <;> norm_num

end Mathri.Special.F64
