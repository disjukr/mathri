/-
`2^X - 1` as a pair, for the small form of the binary64 `betainc_reg`: `smM`, from a pair `X < 0` in base 2, within a tenth of a unit
of `2^-53` relatively (`smM_spec`). Near 0 it is the series of `expm1` with the first term a pair, elsewhere `xp2` less 1.
-/
module

public import Mathri.Special.BetaincReg.F64.DWAny
public import Mathri.Special.BetaincReg.F64.LogExp
public import Mathri.Special.BetaincReg.F64.Log1m
import Mathri.Special.BesselN.F64.SmallScale
import Mathri.F64.Exact
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

variable {z : Binary64} {p : Pair} {X : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem P {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a * c| ≤ A * C := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-! ## The program -/

/-- `exp z - 1 - z`. -/
def smS (z : Binary64) : Binary64 :=
  z * z * (d64 0x3fe0000000000000 + z * (d64 0x3fc5555555555555 + z * (d64 0x3fa5555555555555 + z * (d64 0x3f81111111111111 +
    z * (d64 0x3f56c16c16c16c17 + z * (d64 0x3f2a01a01a01a01a + z * d64 0x3efa01a01a01a01a))))))

/-- `2^(k - 2048)`. -/
def smP2 (k : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits ((k - 1025#64) <<< 52).toNat

/-- `2^Y - 1`, not near 0. -/
noncomputable def smF (b : Bool) (y : Pair) : Pair :=
  pAd2 (d64 0xbff0000000000000, d64 0) (pMulD b ((xp2 b y).1, (xp2 b y).2.1) (smP2 (xp2 b y).2.2))

/-- `2^X - 1`. Below `2^-200` the power is without effect. -/
noncomputable def smM (b : Bool) (x : Pair) : Pair :=
  if d64 0xbf90000000000000 < x.1 then
    let e := pMul b x ln2P
    pF2 e.1 (e.2 + smS e.1)
  else
    smF b (if x.1 < d64 0xc069000000000000 then (d64 0xc069000000000000, d64 0) else x)

/-! ## The series -/

private theorem big : (1000 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10) (pow_le_pow_right₀ (by norm_num) (by norm_num))
private theorem eta : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num

/-- A step of Horner's scheme with a small coefficient. -/
private theorem st {w c : Binary64} {W C : ℝ} (fz : Fin64 z) (hz : |val z| ≤ 1 / 64) (fw : Fin64 w) (hw : |val w - W| ≤ 1 / 8 / 2 ^ 53) (hW : |W| ≤ 1 / 5)
    (fc : Fin64 c) (hc : |val c - C| ≤ 1 / 2 / 2 ^ 53) (hC : |C| ≤ 1 / 4) :
    Fin64 (w + z * c) ∧ |val (w + z * c) - (W + val z * C)| ≤ 1 / 2 / 2 ^ 53 ∧ |W + val z * C| ≤ 1 / 4 := by
  have h0 := T hc hC
  rw [sub_add_cancel] at h0
  have h1 := P hz h0
  obtain ⟨f1, -, e1⟩ := op_mul fz fc (h1.trans (by linarith only [big]))
  have h2 := T e1 (P hz hc)
  rw [show val (z * c) - val z * val c + val z * (val c - C) = val (z * c) - val z * C by ring] at h2
  have h3 := T hw h2
  rw [show val w - W + (val (z * c) - val z * C) = val w + val (z * c) - (W + val z * C) by ring] at h3
  have h4 : |W + val z * C| ≤ 1 / 5 + 1 / 64 * (1 / 4) := T hW (P hz hC)
  have h5 := T h3 h4
  rw [sub_add_cancel] at h5
  obtain ⟨f2, -, e2⟩ := op_add fw f1 (h5.trans (by linarith only [big, h1, eta]))
  have h6 := T e2 h3
  rw [show val (w + z * c) - (val w + val (z * c)) + (val w + val (z * c) - (W + val z * C)) = val (w + z * c) - (W + val z * C) by ring] at h6
  exact ⟨f2, by linarith only [h6, h5, h1, eta], h4.trans (by norm_num)⟩

theorem smS_ok (fz : Fin64 z) (hz : |val z| ≤ 1 / 64) :
    Fin64 (smS z) ∧ |val (smS z) - (Real.exp (val z) - 1 - val z)| ≤ 2 / 2 ^ 53 * val z ^ 2 + 1 / 2 ^ 990 := by
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x3fc5555555555555) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x3fa5555555555555) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := 0x3f81111111111111) (q := 4803839602528529 / 576460752303423488) (by decide +kernel)
  obtain ⟨f6, v6⟩ := of_decodes (w := 0x3f56c16c16c16c17) (q := 6405119470038039 / 4611686018427387904) (by decide +kernel)
  obtain ⟨f7, v7⟩ := of_decodes (w := 0x3f2a01a01a01a01a) (q := 3660068268593165 / 18446744073709551616) (by decide +kernel)
  obtain ⟨f8, v8⟩ := of_decodes (w := 0x3efa01a01a01a01a) (q := 3660068268593165 / 147573952589676412928) (by decide +kernel)
  push_cast at v2 v3 v4 v5 v6 v7 v8
  obtain ⟨g7, e7, b7⟩ := st (W := 1 / 5040) (C := 1 / 40320) fz hz f7 (by rw [v7]; norm_num [abs_le]) (by norm_num [abs_le])
    f8 (by rw [v8]; norm_num [abs_le]) (by norm_num [abs_le])
  obtain ⟨g6, e6, b6⟩ := st (W := 1 / 720) fz hz f6 (by rw [v6]; norm_num [abs_le]) (by norm_num [abs_le]) g7 e7 b7
  obtain ⟨g5, e5, b5⟩ := st (W := 1 / 120) fz hz f5 (by rw [v5]; norm_num [abs_le]) (by norm_num [abs_le]) g6 e6 b6
  obtain ⟨g4, e4, b4⟩ := st (W := 1 / 24) fz hz f4 (by rw [v4]; norm_num [abs_le]) (by norm_num [abs_le]) g5 e5 b5
  obtain ⟨g3, e3, b3⟩ := st (W := 1 / 6) fz hz f3 (by rw [v3]; norm_num [abs_le]) (by norm_num [abs_le]) g4 e4 b4
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 / 6 + val z * (1 / 24 + val z * (1 / 120 + val z * (1 / 720 + val z * (1 / 5040 + val z * (1 / 40320))))) := ⟨_, rfl⟩
  rw [← hC] at e3 b3
  unfold smS
  generalize d64 0x3fc5555555555555 + _ = c at g3 e3 ⊢
  -- the last coefficient
  have h0 := T e3 b3
  rw [sub_add_cancel] at h0
  have h1 := P hz h0
  obtain ⟨k1, -, r1⟩ := op_mul fz g3 (h1.trans (by linarith only [big]))
  have h2 := T r1 (P hz e3)
  rw [show val (z * c) - val z * val c + val z * (val c - C) = val (z * c) - val z * C by ring] at h2
  have h3 := T h2 (P hz b3)
  rw [sub_add_cancel] at h3
  have h4 := T (show |val (d64 0x3fe0000000000000)| ≤ 1 / 2 by rw [v2]; norm_num) h3
  obtain ⟨k2, -, r2⟩ := op_add f2 k1 (h4.trans (by linarith only [big, h1, eta]))
  have h5 := T r2 h2
  rw [show val (d64 0x3fe0000000000000 + z * c) - (val (d64 0x3fe0000000000000) + val (z * c)) + (val (z * c) - val z * C) =
    val (d64 0x3fe0000000000000 + z * c) - (1 / 2 + val z * C) by rw [v2]; ring] at h5
  have h5' : |val (d64 0x3fe0000000000000 + z * c) - (1 / 2 + val z * C)| ≤ 6 / 10 / 2 ^ 53 := by linarith only [h5, h4, h1, eta]
  generalize d64 0x3fe0000000000000 + _ = d at k2 h5' ⊢
  have h6 : |1 / 2 + val z * C| ≤ 51 / 100 := (T (show |(1 : ℝ) / 2| ≤ 1 / 2 by norm_num) (P hz b3)).trans (by norm_num)
  have h7 := T h5' h6
  rw [sub_add_cancel] at h7
  -- the square
  obtain ⟨s, hs⟩ : ∃ s, s = val z ^ 2 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ 1 / 4096 := by
    have := P hz hz
    rw [← pow_two, abs_of_nonneg (by positivity), ← hs] at this; linarith only [this]
  have hzz : |val z * val z| = s := by rw [← pow_two, ← hs, abs_of_nonneg s0]
  obtain ⟨k3, -, r3⟩ := op_mul fz fz (by rw [hzz]; linarith only [s1, big])
  rw [hzz, ← pow_two, ← hs] at r3
  have h8 := T r3 (abs_of_nonneg s0).le
  rw [sub_add_cancel] at h8
  have h9 := P h8 h7
  have t4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 995 / 8 := by norm_num
  have t5 : (0 : ℝ) < 1 / 2 ^ 1000 := by norm_num
  obtain ⟨k4, -, r4⟩ := op_mul k3 k2 (h9.trans (by linarith only [s1, big, eta]))
  have h10 := T (T r4 (P r3 h7)) (P (abs_of_nonneg s0).le h5')
  rw [show val (z * z * d) - val (z * z) * val d + (val (z * z) - s) * val d + s * (val d - (1 / 2 + val z * C)) = val (z * z * d) - s * (1 / 2 + val z * C)
    by ring] at h10
  -- the series
  have x := Real.exp_bound (hz.trans (by norm_num)) (n := 9) (by norm_num)
  rw [show s * (1 / 2 + val z * C) = (∑ m ∈ Finset.range 9, val z ^ m / m.factorial) - 1 - val z by
    rw [hC, hs]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring] at h10
  have x2 : |val z| ^ 9 * (((9 : ℕ).succ : ℝ) / ((9 : ℕ).factorial * (9 : ℕ))) ≤ 1 / 2 ^ 58 * s := by
    have a : |val z| ^ 9 = s * |val z| ^ 7 := by rw [hs, ← sq_abs]; ring
    have b := pow_le_pow_left₀ (abs_nonneg (val z)) hz 7
    have c := mul_le_mul_of_nonneg_left b s0
    rw [a]
    norm_num [Nat.factorial] at c ⊢
    linarith only [c, s0]
  have h11 := T h10 ((abs_sub_comm _ _).trans_le (x.trans x2))
  refine ⟨k4, ?_⟩
  rw [← hs]
  refine le_trans (le_of_eq ?_) (h11.trans ?_)
  · congr 1; ring
  · linarith only [h9, h7, s0, s1, t4, t5]

/-! ## The value -/

/-- `exp z - 1 - z` hardly depends on the last bits of `z`. -/
private theorem exp_near {z E d : ℝ} (hz : |z| ≤ 1 / 64) (hd : |E - z| ≤ d) (d1 : d ≤ 1 / 64) :
    |(Real.exp z - 1 - z) - (Real.exp E - 1 - E)| ≤ d * (2 * |z|) + 2 * (d * d) := by
  have e : (Real.exp z - 1 - z) - (Real.exp E - 1 - E) = -((E - z) * (Real.exp z - 1)) * 1 + -(Real.exp z * (Real.exp (E - z) - 1 - (E - z))) := by
    rw [show Real.exp E = Real.exp z * Real.exp (E - z) by rw [← Real.exp_add]; congr 1; ring]; ring
  have h1 := Real.abs_exp_sub_one_le (hz.trans (by norm_num))
  have h2 := Real.abs_exp_sub_one_sub_id_le (hd.trans (d1.trans (by norm_num)))
  have h3 : |Real.exp z| ≤ 2 := by
    have := T h1 (show |(1 : ℝ)| ≤ 1 by norm_num)
    rw [sub_add_cancel] at this; linarith only [this, hz]
  have h4 : (E - z) ^ 2 ≤ d * d := by rw [← sq_abs, pow_two]; exact mul_le_mul hd hd (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [e, mul_one]
  refine T ((abs_neg _).trans_le (P hd h1)) ((abs_neg _).trans_le (P h3 (h2.trans h4)))

theorem smP2_ok {k : BitVec 64} {K : ℤ} (h : (k.toNat : ℤ) = K + 2048) (h0 : -1000 ≤ K) (h1 : K ≤ 1000) : Fin64 (smP2 k) ∧ val (smP2 k) = 2 ^ K := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, (E : ℤ) = K + 1023 := ⟨(K + 1023).toNat, by omega⟩
  have a : (k - 1025#64).toNat = E := by
    rw [BitVec.toNat_sub, show (1025#64).toNat = 1025 from rfl]; omega
  have w : ((k - 1025#64) <<< 52).toNat = E * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, a, Nat.shiftLeft_eq]; omega
  unfold smP2
  rw [w, show K = (E : ℤ) - 1023 by omega]
  exact Mathri.Special.BesselN.F64.word_pow2 (by omega) (by omega)

private theorem near_ok (b : Bool) {x : Pair} (hx : Dw 0 x X) (h0 : X ≤ -(1 / 2 ^ 790)) (h1 : -(1 / 63) ≤ X) :
    Da (1 / 10 / 2 ^ 53 * (1 - (2 : ℝ) ^ X)) (pF2 (pMul b x ln2P).1 ((pMul b x ln2P).2 + smS (pMul b x ln2P).1)) ((2 : ℝ) ^ X - 1) := by
  have L0 := Mathri.Real.log2_pos
  have L1 := Real.log_two_lt_d9
  have L2 := Mathri.Real.log2_gt
  have X0 : X < 0 := by linarith only [h0, (by positivity : (0 : ℝ) < 1 / 2 ^ 790)]
  have aX : |X| = -X := abs_of_neg X0
  have B : (1 : ℝ) ≤ 2 ^ 890 := one_le_pow₀ (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E, E = X * Real.log 2 := ⟨_, rfl⟩
  have m1 := mul_le_mul_of_nonneg_left L2.le (by linarith only [X0] : 0 ≤ -X)
  have m2 := mul_le_mul_of_nonneg_left L1.le (by linarith only [X0] : 0 ≤ -X)
  have E0 : E < 0 := by rw [hE]; exact mul_neg_of_neg_of_pos X0 L0
  have aE : |E| = -E := abs_of_neg E0
  have E1 : -E ≤ 1 / 80 := by rw [hE]; linarith only [m2, h1]
  have E2 : 1 / 2 ^ 791 ≤ -E := by rw [hE]; linarith only [m1, h0, (by norm_num : (1 : ℝ) / 2 ^ 791 = 1 / 2 * (1 / 2 ^ 790))]
  obtain ⟨hp, n⟩ := Dw.toE b hx (by norm_num) ⟨by rw [aX]; linarith only [h0, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 ^ 790)], by rw [aX]; linarith only [h1, B]⟩
    (by rw [← hE]; exact ⟨by rw [aE]; exact le_trans (by norm_num) E2, by rw [aE]; linarith only [E1, B]⟩)
  rw [← hE] at hp
  generalize pMul b x ln2P = e at hp n ⊢
  have n' : |val e.2| ≤ |val e.1| / 2 ^ 53 := n
  have H := Dw.head hp (by norm_num)
  have er := hp.err
  rw [aE] at H er
  obtain ⟨w, hw⟩ : ∃ w, w = |val e.1| := ⟨_, rfl⟩
  rw [← hw] at n' H
  have w1 : w ≤ 1 / 64 := by linarith only [H.1, E1]
  have w0 : 1 / 2 ^ 792 ≤ w := by linarith only [H.2.1, E1, E2, (by norm_num : (1 : ℝ) / 2 ^ 791 = 2 * (1 / 2 ^ 792)), (by positivity : (0 : ℝ) < 1 / 2 ^ 792)]
  have ti : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 198 * w := by linarith only [w0, (by norm_num : (1 : ℝ) / 2 ^ 990 = 1 / 2 ^ 198 * (1 / 2 ^ 792))]
  have ti' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 990 := by norm_num
  obtain ⟨fs, es⟩ := smS_ok hp.fh (hw ▸ w1)
  have hq := Real.abs_exp_sub_one_sub_id_le (x := val e.1) (by rw [← hw]; linarith only [w1])
  have sq : val e.1 ^ 2 ≤ 1 / 64 * w := by
    rw [← sq_abs, ← hw, pow_two]; exact mul_le_mul_of_nonneg_right w1 (by rw [hw]; exact abs_nonneg _)
  have as := T es (hq.trans sq)
  rw [sub_add_cancel] at as
  have a2 := T n' as
  obtain ⟨fw, -, ew⟩ := op_add hp.fl fs (a2.trans (by linarith only [sq, w1, big, ti, ti']))
  have a3 := T ew a2
  rw [sub_add_cancel] at a3
  obtain ⟨g1, g2, g3, g4, -⟩ := f2_ord hp.fh fw (by rw [← hw]; linarith only [w1, (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 995)])
    (by rw [← hw]; linarith only [a3, a2, sq, ti, ti', w0, (by positivity : (0 : ℝ) < 1 / 2 ^ 792)])
  refine ⟨g1, g2, Nm.sh (p := pF2 e.1 _) g4, ?_⟩
  rw [g3]
  have hd : |E - val e.1| ≤ 101 / 100 / 2 ^ 53 * w := by
    have := T ((abs_sub_comm _ _).trans_le er) n'
    rw [show E - (val e.1 + val e.2) + val e.2 = E - val e.1 by ring] at this
    linarith only [this, H.2.1, w0, (by positivity : (0 : ℝ) < 1 / 2 ^ 792)]
  have w0' : 0 < w := lt_of_lt_of_le (by positivity) w0
  have x := exp_near (z := val e.1) (E := E) (hw ▸ w1) hd (by linarith only [w1])
  rw [← hw] at x
  have x1 : 101 / 100 / 2 ^ 53 * w * (2 * w) ≤ 101 / 100 / 2 ^ 53 * w * (2 * (1 / 64)) := by gcongr
  have x2 : 101 / 100 / 2 ^ 53 * w * (101 / 100 / 2 ^ 53 * w) ≤ 101 / 100 / 2 ^ 53 * w * (101 / 100 / 2 ^ 53 * (1 / 64)) := by gcongr
  have t := T (T (T ew es) er) x
  have ex : (2 : ℝ) ^ X = Real.exp E := by rw [Real.rpow_def_of_pos two_pos, hE, mul_comm]
  have low : -E * (79 / 80) ≤ 1 - Real.exp E := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := E) (by rw [aE]; linarith only [E1]))).2
    have s : E ^ 2 ≤ -E * (1 / 80) := by rw [show E ^ 2 = -E * -E by ring]; exact mul_le_mul_of_nonneg_left E1 (by linarith only [E0])
    linarith only [this, s]
  rw [ex]
  refine le_trans (le_of_eq ?_) (t.trans ?_)
  · congr 1; ring
  · linarith only [x1, x2, a2, sq, ti, ti', low, H.1, w0']

private theorem far_ok (b : Bool) {a : Pair} {Y : ℝ} (ha : Dw 0 a Y) (h0 : Y ≤ 0) (h1 : -201 ≤ Y) :
    Da (1 / 2 ^ 91) (smF b a) ((2 : ℝ) ^ Y - 1) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v1 v0
  obtain ⟨K, k1, k2, k3, r1, r2, hD⟩ := xp2_spec b ha (by linarith only [h1]) (by linarith only [h0]) (by norm_num)
  have K0 : -203 ≤ K := by have : (-203 : ℝ) ≤ K := by linarith only [k2, h1]
                           exact_mod_cast this
  have K1 : K ≤ 1 := by have : (K : ℝ) ≤ 1 := by linarith only [k3, h0]
                        exact_mod_cast this
  obtain ⟨fs, vs⟩ := smP2_ok k1 (by omega) (by omega)
  have PK : (0 : ℝ) < 2 ^ K := by positivity
  have PY := Mathri.Real.two_rpow_pos Y
  have B : (16 : ℝ) ≤ 2 ^ 890 := le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have PY1 : (2 : ℝ) ^ Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) h0
  have eK : ∀ n : ℤ, (2 : ℝ) ^ (n : ℝ) = 2 ^ n := fun n => Real.rpow_intCast 2 n
  have PY0 : (1 : ℝ) / 2 ^ 201 ≤ 2 ^ Y := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; exact h1 : ((-201 : ℤ) : ℝ) ≤ Y)
    rw [eK] at this; exact le_trans (by norm_num) this
  have K2 : (2 : ℝ) ^ K ≤ 2 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) K1; rwa [zpow_one] at this
  have K3 : (1 : ℝ) / 2 ^ 203 ≤ 2 ^ K := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) K0; exact le_trans (by norm_num) this
  have q0 : 0 < (2 : ℝ) ^ Y / 2 ^ K := by positivity
  have q1 : 1 / 2 ≤ (2 : ℝ) ^ Y / 2 ^ K := by
    rw [le_div_iff₀ PK]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; linarith only [k3] : ((K - 1 : ℤ) : ℝ) ≤ Y)
    rw [eK, zpow_sub_one₀ (by norm_num)] at this; linarith only [this]
  have q2 : (2 : ℝ) ^ Y / 2 ^ K ≤ 4 := by
    rw [div_le_iff₀ PK]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; linarith only [k2] : Y ≤ ((K + 2 : ℤ) : ℝ))
    rw [eK, zpow_add₀ (by norm_num)] at this; norm_num at this; linarith only [this]
  have e : (2 : ℝ) ^ Y / 2 ^ K * val (smP2 (xp2 b a).2.2) = 2 ^ Y := by rw [vs]; field_simp
  have hm := (Dw.mulD b hD fs (by norm_num) (by constructor <;> rw [abs_of_pos q0]; exacts [le_trans (by norm_num) q1, by linarith only [q2, B]])
    (by constructor <;> rw [vs, abs_of_pos PK]; exacts [le_trans (by norm_num) K3, by linarith only [K2, B]])
    (by rw [e]; constructor <;> rw [abs_of_pos PY]; exacts [le_trans (by norm_num) PY0, by linarith only [PY1, B]])).1
  rw [e] at hm
  have hm' := Da.mono hm (F := 129 / 2 ^ 100) (by rw [abs_of_pos PY]; linarith only [PY1])
  have h9 : (2 : ℝ) ^ 890 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s := (Dw.single f1 f0 v0).1
  rw [v1] at s
  have t := (Da.add s hm' (by norm_num) (by rw [abs_of_pos PY]; linarith only [PY1, B, h9])).1
  rw [show (-1 : ℝ) + 2 ^ Y = 2 ^ Y - 1 by ring, abs_of_pos PY] at t
  exact t.mono (by norm_num; linarith only [PY1])

/-- **`2^X - 1`.** -/
theorem smM_spec (b : Bool) {x : Pair} (hx : Dw 0 x X) (h0 : X ≤ -(1 / 2 ^ 790)) :
    Da (1 / 10 / 2 ^ 53 * (1 - (2 : ℝ) ^ X)) (smM b x) ((2 : ℝ) ^ X - 1) ∧ (X ≤ -(1 / 60) → |val (smM b x).1 + val (smM b x).2 - ((2 : ℝ) ^ X - 1)| ≤ 1 / 2 ^ 90) := by
  obtain ⟨f6, v6⟩ := of_decodes (w := 0xbf90000000000000) (q := -(1 / 64)) (by decide +kernel)
  obtain ⟨f8, v8⟩ := of_decodes (w := 0xc069000000000000) (q := -200) (by decide +kernel)
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v6 v8 v0
  have X0 : X < 0 := by linarith only [h0, (by positivity : (0 : ℝ) < 1 / 2 ^ 790)]
  have H := (Dw.head hx (by norm_num)).2.2
  rw [abs_of_neg X0] at H
  have H' := abs_le.1 H
  unfold smM
  by_cases c : d64 0xbf90000000000000 < x.1
  · simp only [c, ite_true]
    have c' := (lt_iff f6 hx.fh).1 c
    rw [v6] at c'
    exact ⟨near_ok b hx h0 (by linarith only [c', H'.2, H'.1]), fun h => absurd h (by linarith only [c', H'.2, H'.1])⟩
  · simp only [c, ite_false]
    have c' : val x.1 ≤ -(1 / 64) := by rw [← v6]; exact not_lt.1 fun k => c ((lt_iff f6 hx.fh).2 k)
    have X1 : X ≤ -(1 / 65) := by linarith only [c', H'.1, H'.2]
    have P0 := Mathri.Real.two_rpow_pos X
    have low : 1 / 200 ≤ 1 - (2 : ℝ) ^ X := by
      have a := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) X1
      have L2 := Mathri.Real.log2_gt
      have L1 := Real.log_two_lt_d9
      have d := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := Real.log 2 * -(1 / 65)) (by
        rw [abs_mul, abs_of_pos (by linarith only [L2])]; norm_num; linarith only [L1]))).2
      rw [← Real.rpow_def_of_pos two_pos] at d
      have s : (Real.log 2 * -(1 / 65)) ^ 2 ≤ 1 / 65 ^ 2 := by
        rw [mul_pow, neg_sq]
        have := pow_le_pow_left₀ (by linarith only [L2]) (by linarith only [L1] : Real.log 2 ≤ 1) 2
        linarith only [this]
      linarith only [a, d, s, L2]
    by_cases d : x.1 < d64 0xc069000000000000
    · simp only [d, ite_true]
      have d' := (lt_iff hx.fh f8).1 d
      rw [v8] at d'
      have s := (Dw.single f8 f0 v0).1
      rw [v8] at s
      have t := far_ok b s (by norm_num) (by norm_num)
      have a := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; linarith only [d', H'.1] : X ≤ ((-199 : ℤ) : ℝ))
      rw [Real.rpow_intCast] at a
      have a' : (2 : ℝ) ^ (-200 : ℝ) = 1 / 2 ^ 200 := by
        rw [show (-200 : ℝ) = ((-200 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
      have key := Da.to t (Y := (2 : ℝ) ^ X - 1) (F := 1 / 2 ^ 198) ?_
      · exact ⟨key.mono (by linarith only [low]), fun _ => key.err.trans (by norm_num)⟩
      rw [a', abs_le]
      norm_num at a ⊢
      constructor <;> linarith only [a, P0]
    · simp only [d, ite_false]
      have d' : -200 ≤ val x.1 := by rw [← v8]; exact not_lt.1 fun k => d ((lt_iff hx.fh f8).2 k)
      have key := far_ok b hx X0.le (by linarith only [d', H'.2, H'.1])
      exact ⟨key.mono (by linarith only [low]), fun _ => key.err.trans (by norm_num)⟩

end Mathri.Special.BetaincReg.F64
