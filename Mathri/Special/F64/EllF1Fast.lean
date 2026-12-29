/-
The fast path of the binary64 `ellint_1(k, φ)`: two steps of Gauss's transformation, the angle by its shift `d`
(`fastF`, `fastF_ok`), for `k ≤ 57/64`.
-/
module

public import Mathri.Special.F64.EllF1
public import Mathri.Special.F64.EllThFast
public import Mathri.Special.F64.EllAngle
public import Mathri.Special.F64.EllArg
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `F(k, x)` for `0 ≤ k ≤ 57/64`, `2^-26 ≤ x`. -/
def fastF (b : Bool) (k x : Binary64) : Binary64 :=
  let R := argF b x
  let G := gStart b k R.1 R.2.1
  let w := endS b R.1 G.1 G.2.b G.2
  let d := atPair b (fastT b R.1 G.1 R.2.1 w.a w.U w.C)
  let z := scP x
  let τ := R.2.2 * z.1
  fEnd b R.1 w (fTh (x * z.1) τ d) τ z.2

/-- `b₀ ≥ 5/11`. -/
theorem b0_ge {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 57 / 64) : 5 / 11 ≤ √(1 - k ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := pow_le_pow_left₀ k0 k1 2
  norm_num at this ⊢; linarith only [this]

/-- The fast path from the values after two steps. -/
theorem fast_end (b : Bool) {ps pc ps2 : Pair} {r ς σ b₀ V a' b' f U' C' V' Ws Ts : ℝ} {n i : ℕ} {k x sc is t0 : Binary64} {w : EndV} (h : SCOK ps pc r)
    (hb : b₀ ^ 2 = 1 - val k ^ 2) (k2 : val k ^ 2 < 1) (hz : ScOK sc is ς (val x)) (gx : OnGrid (val x * ς)) (x0 : 1 / 2 ^ 26 ≤ val x) (x1 : |val x| ≤ 2 ^ 1024) (fx : Fin64 x)
    (hσ : σ = 1 ∨ σ = -1) (hn : n = 0 → σ = 1) (hX : val x = n * Real.pi + σ * r) (fσ : Fin64 t0) (vσ : val t0 = σ) (E : EndOK w (pv2 ps) a' f U' C')
    (l : GLast (pv2 ps) (pv2 pc) (scN ps pc) a' U' C') (z2 : GSt (pv2 ps) a' b' U' V' C') (z : GSt (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) (a7 : 7 / 10 ≤ a') (a1 : a' ≤ 1)
    (U1 : U' ≤ 9 / 8) (hf : a' ^ 2 - b' ^ 2 = f ^ 2) (s2 : Prn 32 124 ps2 (pv2 ps ^ 2)) (run : GRun b₀ (scA ps pc) i (pv2 ps) a' b' U' V' C' Ws Ts) :
    Close64 (fEnd b ps w (fTh (x * sc) (t0 * sc) (atPair b (fastT b ps ps2 pc w.a w.U w.C))) (t0 * sc) is) (incF (val k ^ 2) (val x)) 0 := by
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  rw [abs_of_pos xp] at x1
  obtain ⟨ς0, ς1, -⟩ := hz.bounds
  have hς : ς = 1 ∨ ς = 1 / 2 ^ 530 := hz.h.imp And.left And.left
  have sX : ς * val x ≤ 2 ^ 500 := by
    rcases hz.h with ⟨a, -, c⟩ | ⟨a, -, c⟩
    · rw [a, one_mul]; exact c.le.trans (by norm_num)
    · rw [a]; exact (mul_le_mul_of_nonneg_left x1 (by positivity)).trans (by norm_num)
  have fxs : Fin64 (x * sc) ∧ val (x * sc) = ς * val x := by
    obtain ⟨u1, u2, -⟩ := op_mul fx hz.fc (by rw [hz.vc, abs_of_pos (mul_pos xp ς0), mul_comm]; exact sX.trans (by norm_num))
    exact ⟨u1, by rw [u2, hz.vc, roundAt_of_onGrid gx, mul_comm]⟩
  have fτ : Fin64 (t0 * sc) ∧ val (t0 * sc) = σ * ς := by
    have g : OnGrid ς := by have := onGrid_val hz.fc; rwa [hz.vc] at this
    have g' : OnGrid (σ * ς) := by
      rcases hσ with q | q <;> rw [q]
      · rwa [one_mul]
      · rw [neg_one_mul]; exact onGrid_neg g
    obtain ⟨u1, u2, -⟩ := op_mul fσ hz.fc (by
      rw [hz.vc, vσ, abs_mul, abs_of_pos ς0]
      have : |σ| = 1 := by rcases hσ with q | q <;> rw [q] <;> norm_num
      rw [this, one_mul]; exact ς1.trans (by norm_num))
    exact ⟨u1, by rw [u2, hz.vc, vσ, roundAt_of_onGrid g']⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := fast_angle b h s2 E l z2 a7 a1 U1 rfl z
  have ssc := l.ssc
  have s0 := h.hs.pos
  have c0 := h.hc.pos
  obtain ⟨S1, -⟩ := h.size
  have q0 := h.sin0
  have es := abs_le.1 h.es
  have near := h.near
  have cr := Real.cos_le_one r
  have near' : |scA ps pc - r| ≤ 401 / 10000 / 2 ^ 53 * Real.sin r := by
    refine near.trans ?_
    have := mul_le_mul_of_nonneg_left cr q0.le
    linarith only [this, q0]
  have hd : |val (atPair b (fastT b ps ps2 pc w.a w.U w.C)).1 + val (atPair b (fastT b ps ps2 pc w.a w.U w.C)).2 - (gAng (pv2 ps) a' U' - r)| ≤ 2692 / 10000 / 2 ^ 53 * Real.sin r := by
    have a := abs_le.1 d5
    have c := abs_le.1 near'
    have e : (414 / 1000 * (pv2 ps ^ 2 * pv2 pc) + 69 / 1000) / 2 ^ 53 * pv2 ps ≤ 229 / 1000 / 2 ^ 53 * (10001 / 10000 * Real.sin r) :=
      mul_le_mul (by linarith only [ssc]) (by linarith only [es.2, q0]) s0.le (by positivity)
    unfold pv2 at a e ⊢
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, e, q0]
  generalize atPair b (fastT b ps ps2 pc w.a w.U w.C) = d at *
  obtain ⟨t1, -, t3, -⟩ := ellT_ge hσ hn z2.ang_nonneg z2.ang_le
  have hΘ : ellT n σ (gAng (pv2 ps) a' U') = val x + σ * (gAng (pv2 ps) a' U' - r) := by rw [hX]; unfold ellT; ring
  have sΘ : pv2 ps ≤ 162 / 100 * ellT n σ (gAng (pv2 ps) a' U') := by
    have v := (Real.sin_le z2.ang_nonneg).trans t1
    rw [z2.sin, div_le_iff₀ z2.U0] at v
    have e1 := mul_le_mul_of_nonneg_left U1 t3
    have e2 := mul_le_mul_of_nonneg_right a7 s0.le
    linarith only [v, e1, e2, t3]
  have Xb : val x ≤ 3 * ellT n σ (gAng (pv2 ps) a' U') := by
    have a := abs_le.1 hd
    have c := abs_le.1 d3
    have e := abs_le.1 d4
    have : |gAng (pv2 ps) a' U' - r| ≤ 68 / 100 * pv2 ps := by
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, e.1, e.2, es.1, q0, s0]
    have := abs_le.1 this
    rcases hσ with q | q <;> rw [q] at hΘ <;> rw [q] at sΘ ⊢ <;> linarith only [hΘ, this.1, this.2, sΘ, t3, q, s0]
  obtain ⟨u1, u2, u3, u4⟩ := fTh_near hς hσ fxs.1 fxs.2 xp sX fτ.1 fτ.2 d1 d2 d3 d4 (le_trans (by norm_num) h.hs.lo) (S1.trans (by norm_num)) hd hΘ Xb
    (by linarith only [sΘ, t3])
  have U0 : 1 / 2 ≤ U' := by
    refine le_of_sq_le_sq ?_ z2.U0.le
    have N := (abs_le.1 h.norm.2.2.2).1
    have e1 := pow_le_pow_left₀ (mul_nonneg l.a0.le c0.le) l.Cl 2
    have e2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a7 2) (add_nonneg (sq_nonneg (pv2 ps)) (sq_nonneg (pv2 pc)))
    rw [z2.hU]; norm_num at e2 N ⊢; linarith only [N, e1, e2]
  have hU : Fin64 w.U.1 ∧ |val w.U.1 - U'| ≤ 4 / 2 ^ 53 * U' := by
    obtain ⟨Y, hY, eY⟩ := E.hU
    refine ⟨hY.fh, ?_⟩
    have a := abs_le.1 (hY.headT (by norm_num))
    have c := abs_le.1 eY
    have e : 613 / 1000 / 2 ^ 53 * a' * pv2 ps ^ 2 ≤ 613 / 1000 / 2 ^ 53 * 1 * (1 + 1 / 2 ^ 50) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) (pow_le_pow_left₀ s0.le S1 2) (sq_nonneg _) (by norm_num)
    norm_num at a c e ⊢
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c.1, c.2, e, U0]
  have Va : 1 / a' ≤ 10 / 7 := by rw [div_le_div_iff₀ z2.a0 (by norm_num)]; linarith only [a7]
  have T0 : 0 ≤ ς * ellT n σ (gAng (pv2 ps) a' U') := mul_nonneg ς0.le t3
  have C0 : 0 < C' := (mul_pos l.a0 l.c0).trans_le l.Cl
  refine f_end b (D := 2692 / 10000 / 2 ^ 53) (η := 1 / 2 ^ 64) h E.ha E.ff E.hf E.f0 E.f1 C0 ⟨E.hC.choose_spec.1.fh, E.hCh.trans (by linarith only [C0])⟩ run hb k2 (by linarith only [a7]) a1 hf hz x0 x1 hσ hn hX fτ.1 fτ.2 (le_trans (by norm_num) U0) (U1.trans (by norm_num)) hU
    u1 u2 (by positivity) (by positivity) (by norm_num) (u3.trans ?_)
    (u4.trans (by linarith only [T0])) ?_
  · exact mul_le_mul_of_nonneg_left (by linarith only [t3]) ς0.le
  · split_ifs <;> linarith only [Va]

/-- **`F` on the fast path.** -/
theorem fastF_ok (b : Bool) {k x : Binary64} (fk : Fin64 k) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 57 / 64) (x0 : 1 / 2 ^ 26 ≤ val x) :
    Close64 (fastF b k x) (incF (val k ^ 2) (val x)) 0 := by
  obtain ⟨r, σ, n, h, fσ, vσ, hσ, hX, hn⟩ := argF_ok b fx x0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨ς, hz, gx⟩ := scP_ok fx xp
  have k2 : val k ^ 2 < 1 := (pow_le_pow_left₀ k0 k1 2).trans_lt (by norm_num)
  obtain ⟨G, s2, bh⟩ := start_ok b h fk k0 (by linarith only [k1])
  have B0 := b0_ge k0 k1
  unfold fastF
  generalize argF b x = R at *
  obtain ⟨ps, pc, t0⟩ := R
  dsimp only at h fσ vσ G s2 bh ⊢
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
  have p0 : 0 ≤ (1 + b₀) / 2 := by linarith only [B0]
  have q0 : 0 ≤ (1 + b₀) / 2 * √(1 * b₀) := mul_nonneg p0 (Real.sqrt_nonneg _)
  have hf : (((1 + b₀) / 2 + √(1 * b₀)) / 2) ^ 2 - √((1 + b₀) / 2 * √(1 * b₀)) ^ 2 = (((1 + b₀) / 2 - √(1 * b₀)) / 2) ^ 2 := by
    rw [Real.sq_sqrt q0]; ring
  generalize ((1 + b₀) / 2 - √(1 * b₀)) / 2 = f at *
  generalize hα : ((1 + b₀) / 2 + √(1 * b₀)) / 2 = a' at *
  generalize √((1 + b₀) / 2 * √(1 * b₀)) = b' at *
  generalize ((scN ps pc + V) / 2 + gV (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) / 2 = U' at *
  generalize gC (pv2 ps) ((1 + b₀) / 2) √(1 * b₀) ((scN ps pc + V) / 2) (gV (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) (gC (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) = C' at *
  generalize gV (pv2 ps) ((1 + b₀) / 2) √(1 * b₀) ((scN ps pc + V) / 2) (gV (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) (gC (pv2 ps) 1 b₀ (scN ps pc) V (pv2 pc)) = V' at *
  generalize endS b ps ps2 g.b g = w at *
  exact fast_end b h (by rw [bb]) k2 hz gx x0 (by have := (Mathri.Sin.abs_val_lt_1024 fx).le; norm_num at this ⊢; exact this) fx hσ hn hX fσ vσ E l z2 z a7 a1 U1 hf s2 run

end Mathri.Special.F64
