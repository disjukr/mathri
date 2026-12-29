/-
The end of the binary64 `ellint_3`, its arithmetic: `5√5/3·2ⁿ/(W√W)·(1 + φ)` from the pair `B` of `W` and a double `f` of `φ`
(`endE_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.EndI
import Mathri.F64.Exact
import Mathri.F64.Sqrt
import Mathri.Special.F64.RootScale
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.RootFaithful FloatLib.Floats

set_option exponentiation.threshold 2000

open EndI

/-- `ff = w·C/(B√B)` and `ff·(f - 3/2·i·lo)`, with `i` the inverse of the high part. -/
def endE (b : Bool) (B : Pair) (w i f : Binary64) : Pair :=
  let q := w * (d64 0x400dd072035297c2 / (B.1 * ExecFloat.Binary.sqrt B.1))
  (q, q * pFm b (d64 0xbff8000000000000 * i) B.2 f)

variable {k l : ℝ} {n m : ℕ} {W φ δ : ℝ} {B : Pair}

/-- **The end of the integral.** -/
theorem endE_ok (b : Bool) (h : Wp k l m B W) (W0 : 1 ≤ W) (W1 : W ≤ 2 ^ 24) (hk : k ≤ 2 ^ 46) (hl : l ≤ 2 ^ 8)
    {w i f : Binary64} (fw : Fin64 w) (hw : val w = 2 ^ n) (hn : n ≤ 10) (fi : Fin64 i) (hi : |val i - 1 / W| ≤ 1 / 2 ^ 42 * (1 / W))
    (ff : Fin64 f) (hf : |val f - φ| ≤ δ) (hδ : δ ≤ 1 / 2 ^ 51) (hφ : |φ| ≤ 1 / 2 ^ 12) :
    ∃ E, E = 2 ^ n * (5 * √5 / 3) / (W * √W) * (1 + φ) ∧ 1 / 2 ^ 36 ≤ E ∧ E ≤ 2 ^ 13 ∧ Fin64 (endE b B w i f).1 ∧ Fin64 (endE b B w i f).2 ∧
      |val (endE b B w i f).2| ≤ 1 / 2 ^ 10 * E ∧ |val (endE b B w i f).1 + val (endE b B w i f).2 - E| ≤ (3 / 2 * k + δ * 2 ^ 100 + 37 / 10 * 2 ^ 47) / 2 ^ 100 * E := by
  have W0' : 0 < W := by linarith only [W0]
  have R0 := Real.sqrt_pos.2 W0'
  have RR := Real.mul_self_sqrt W0'.le
  have R1 : 1 ≤ √W := Real.one_le_sqrt.2 W0
  have R2 : √W ≤ 2 ^ 12 := by rw [Real.sqrt_le_iff]; exact ⟨by positivity, W1.trans (by norm_num)⟩
  obtain ⟨x, x2, h2, h1, e1, e2⟩ := h.parts W0'.ne'
  have h2' : |x2| ≤ 1 / 2 ^ 45 := h2.trans ((div_le_div_of_nonneg_right hl (by positivity)).trans (by norm_num))
  have κ1 : k / 2 ^ 100 ≤ 1 / 2 ^ 54 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at hk ⊢; linarith only [hk]
  have x1 : |x| ≤ 1 / 2 ^ 44 := by
    have := abs_sub (x + x2) x2
    rw [add_sub_cancel_right] at this
    linarith only [this, h1, h2', κ1]
  have x1' := abs_le.1 x1
  have q : 0 < 1 + x := by linarith only [x1'.1]
  obtain ⟨ρ, hρ, eρ⟩ := p32 (x1.trans (by norm_num))
  have B0 : 0 < val B.1 := by rw [e1]; exact mul_pos W0' q
  -- the root
  have es : √(val B.1) = √W * √(1 + x) := by rw [e1, Real.sqrt_mul W0'.le]
  have s0 := Real.sqrt_pos.2 q
  have s1 : 9 / 10 ≤ √(1 + x) ∧ √(1 + x) ≤ 11 / 10 := by
    constructor
    · exact Real.le_sqrt_of_sq_le (by linarith only [x1'.1])
    · exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [x1'.2]⟩
  set s := √(1 + x) with hs
  obtain ⟨g1, g2⟩ : Fin64 (ExecFloat.Binary.sqrt B.1) ∧ |val (ExecFloat.Binary.sqrt B.1) - √(val B.1)| ≤ 1 / 2 ^ 53 * |√(val B.1)| + 1 / 2 ^ 1000 := by
    refine ⟨sqrt_fin h.fh B0.le, ?_⟩
    have := sqrt_err h.fh B0.le
    rw [show u = 1 / 2 ^ 53 by norm_num] at this
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [this, η_le']
  have rs1 : 9 / 10 ≤ √W * s := (by norm_num : (9 : ℝ) / 10 = 1 * (9 / 10)).trans_le (mul_le_mul R1 s1.1 (by norm_num) R0.le)
  have rs2 : √W * s ≤ 2 ^ 13 := (mul_le_mul R2 s1.2 s0.le (by positivity)).trans (by norm_num)
  obtain ⟨d1, hd1, v1⟩ := rl g2 (by rw [es, abs_of_pos (mul_pos R0 s0)]; linarith only [rs1, (by norm_num : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2)])
  rw [es] at v1
  have hd1' := abs_le.1 hd1
  -- the product
  have t1 : (1 : ℝ) / 2 ≤ val B.1 * val (ExecFloat.Binary.sqrt B.1) := by
    rw [e1, v1]
    have a : 9 / 10 ≤ W * (1 + x) := (by norm_num : (9 : ℝ) / 10 = 1 * (9 / 10)).trans_le (mul_le_mul W0 (by linarith only [x1'.1]) (by norm_num) W0'.le)
    have c : 8 / 10 ≤ √W * s * (1 + d1) := (by norm_num : (8 : ℝ) / 10 ≤ 9 / 10 * (9 / 10)).trans (mul_le_mul rs1 (by linarith only [hd1'.1]) (by norm_num) (by linarith only [rs1]))
    exact (by norm_num : (1 : ℝ) / 2 ≤ 9 / 10 * (8 / 10)).trans (mul_le_mul a c (by norm_num) (by linarith only [a]))
  have t2 : val B.1 * val (ExecFloat.Binary.sqrt B.1) ≤ 2 ^ 40 := by
    rw [e1, v1]
    have a : W * (1 + x) ≤ 2 ^ 25 := (mul_le_mul W1 (by linarith only [x1'.2] : 1 + x ≤ 2) q.le (by positivity)).trans (by norm_num)
    have c : √W * s * (1 + d1) ≤ 2 ^ 14 := (mul_le_mul rs2 (by linarith only [hd1'.2] : 1 + d1 ≤ 2) (by linarith only [hd1'.1]) (by positivity)).trans (by norm_num)
    exact (mul_le_mul a c (mul_nonneg (mul_pos R0 s0).le (by linarith only [hd1'.1])) (by positivity)).trans (by norm_num)
  have ta := abs_of_pos (lt_of_lt_of_le (by norm_num) t1)
  obtain ⟨g3, -, g4⟩ := op_mul h.fh g1 (by rw [ta]; exact t2.trans (by norm_num))
  obtain ⟨d2, hd2, v2⟩ := rl g4 (by rw [ta]; linarith only [t1, (by norm_num : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2)])
  have hd2' := abs_le.1 hd2
  set P := B.1 * ExecFloat.Binary.sqrt B.1 with hP
  have P0 : 1 / 4 ≤ val P := by rw [v2]; exact (by norm_num : (1 : ℝ) / 4 = 1 / 2 * (1 / 2)).trans_le (mul_le_mul t1 (by linarith only [hd2'.1]) (by norm_num) (by linarith only [t1]))
  have P1 : val P ≤ 2 ^ 41 := by rw [v2]; exact (mul_le_mul t2 (by linarith only [hd2'.2] : 1 + d2 ≤ 2) (by linarith only [hd2'.1]) (by positivity)).trans (by norm_num)
  have P0' : 0 < val P := by linarith only [P0]
  -- the quotient
  obtain ⟨dC, hdC, vC, fC⟩ := c5
  have C1 : 3 ≤ val (d64 0x400dd072035297c2) ∧ val (d64 0x400dd072035297c2) ≤ 4 := by
    have := (of_decodes (w := 0x400dd072035297c2) (q := 4195981212601313 / 1125899906842624) (by decide +kernel)).2
    rw [this]; constructor <;> norm_num
  set C := d64 0x400dd072035297c2
  have q1 : 1 / 2 ^ 41 ≤ val C / val P := by
    rw [div_le_div_iff₀ (by positivity) P0']; linarith only [C1.1, P1, (by positivity : (0 : ℝ) < 2 ^ 41)]
  have q2 : val C / val P ≤ 16 := by rw [div_le_iff₀ P0']; linarith only [C1.2, P0]
  have qa := abs_of_pos (lt_of_lt_of_le (by positivity) q1)
  obtain ⟨g5, g6⟩ := op_quo fC g3 P0'.ne' (by rw [qa]; exact q2.trans (by norm_num))
  obtain ⟨d3, hd3, v3⟩ := rl g6 (by rw [qa]; exact le_trans (by norm_num) q1)
  have hd3' := abs_le.1 hd3
  -- the weight
  have w1 : |val w * val (C / P)| ≤ 2 ^ 20 := by
    rw [hw, v3, abs_mul, abs_mul, qa, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), abs_of_pos (by linarith only [hd3'.1] : 0 < 1 + d3)]
    have a := mul_le_mul q2 (by linarith only [hd3'.2] : 1 + d3 ≤ 2) (by linarith only [hd3'.1]) (by norm_num)
    have c := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    exact (mul_le_mul c a (mul_nonneg (by linarith only [q1, (by positivity : (0 : ℝ) < 1 / 2 ^ 41)]) (by linarith only [hd3'.1])) (by positivity)).trans (by norm_num)
  obtain ⟨g7, v4, -⟩ := op_mul fw g5 (w1.trans (by norm_num))
  have v4 : val (w * (C / P)) = 2 ^ n * val (C / P) := by
    have := onGrid_scale_up (m := n) (onGrid_val g5) (by positivity)
    rw [zpow_natCast] at this
    rw [v4, hw, mul_comm]; exact roundAt_of_onGrid this
  -- the leading factor
  set E0 := 2 ^ n * (5 * √5 / 3) / (W * √W) with hE0
  have rt5 : 2 ≤ √5 ∧ √5 ≤ 3 := ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  have WR : 0 < W * √W := mul_pos W0' R0
  have WR1 : 1 ≤ W * √W := (by norm_num : (1 : ℝ) = 1 * 1).trans_le (mul_le_mul W0 R1 (by norm_num) W0'.le)
  have WR2 : W * √W ≤ 2 ^ 36 := (mul_le_mul W1 R2 R0.le (by positivity)).trans (by norm_num)
  have E01 : 3 / 2 ^ 36 ≤ E0 := by
    rw [hE0, div_le_div_iff₀ (by positivity) WR]
    have : 3 ≤ 2 ^ n * (5 * √5 / 3) := (by norm_num : (3 : ℝ) ≤ 1 * (10 / 3)).trans (mul_le_mul (one_le_pow₀ (by norm_num)) (by linarith only [rt5.1]) (by norm_num) (by positivity))
    exact mul_le_mul this WR2 WR.le (by linarith only [this])
  have E02 : E0 ≤ 5 * 2 ^ 10 := by
    rw [hE0, div_le_iff₀ WR]
    have := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) (by linarith only [rt5.2] : 5 * √5 / 3 ≤ 5) (by positivity) (by positivity)
    linarith only [this, WR1]
  have E00 : 0 < E0 := lt_of_lt_of_le (by positivity) E01
  obtain ⟨a, ha⟩ : ∃ a, 1 + a = (1 + dC) * (1 + d3) / ((1 + d1) * (1 + d2)) := ⟨(1 + dC) * (1 + d3) / ((1 + d1) * (1 + d2)) - 1, by ring⟩
  have p1 : 0 < 1 + d1 := by linarith only [hd1'.1]
  have p2 : 0 < 1 + d2 := by linarith only [hd2'.1]
  have ha' := four hd1 hd2 hd3 hdC (a := a) (by rw [ha]; field_simp)
  have v5 : val (w * (C / P)) = E0 * ((1 - 3 / 2 * x + ρ) * (1 + a)) := by
    have eρ' : 1 - 3 / 2 * x + ρ = 1 / ((1 + x) * s) := by rw [eq_div_iff (mul_pos q s0).ne']; exact eρ
    rw [v4, v3, v2, e1, v1, vC, eρ', ha, hE0]
    field_simp
  -- the correction
  have iW : 0 < 1 / W := by positivity
  have iW1 : 1 / W ≤ 1 := by rw [div_le_one W0']; exact W0
  obtain ⟨ei, hei, vi⟩ := wp_rel_one iW.ne' (by rw [abs_of_pos iW]; exact hi)
  have hei' := abs_le.1 hei
  have iW2 : (1 : ℝ) / 2 ^ 24 ≤ 1 / W := one_div_le_one_div_of_le W0' W1
  obtain ⟨f15, v15⟩ : Fin64 (d64 0xbff8000000000000) ∧ val (d64 0xbff8000000000000) = -3 / 2 := by
    have := of_decodes (w := 0xbff8000000000000) (q := -3 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have m1 : |val (d64 0xbff8000000000000) * val i| = 3 / 2 * (1 / W * (1 + ei)) := by
    rw [v15, vi, abs_mul, abs_of_pos (mul_pos iW (by linarith only [hei'.1]) : 0 < 1 / W * (1 + ei)), abs_of_neg (by norm_num : (-3 / 2 : ℝ) < 0)]; norm_num
  have m2 := mul_le_mul iW1 (by linarith only [hei'.2] : 1 + ei ≤ 2) (by linarith only [hei'.1]) zero_le_one
  have m3 := mul_le_mul iW2 (by linarith only [hei'.1] : 1 / 2 ≤ 1 + ei) (by norm_num) iW.le
  obtain ⟨g8, -, e8⟩ := op_mul f15 fi (by rw [m1]; exact (by linarith only [m2] : _ ≤ (4 : ℝ)).trans (by norm_num))
  obtain ⟨d4, hd4, v6⟩ := rl e8 (by rw [m1]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left m3 (by norm_num : (0 : ℝ) ≤ 3 / 2)))
  have hd4' := abs_le.1 hd4
  set M := d64 0xbff8000000000000 * i
  have m4 : val M * val B.2 = -(3 / 2) * x2 + -(3 / 2) * (x2 * (ei + d4 + ei * d4)) := by rw [v6, v15, vi, e2]; field_simp; ring
  have m5 : |x2 * (ei + d4 + ei * d4)| ≤ 1 / 2 ^ 45 * (1 / 2 ^ 40) := wp_bmul h2' (by
    have := abs_le.1 (wp_bmul hei hd4)
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hei'.1, hei'.2, hd4'.1, hd4'.2])
  have m5' := abs_le.1 m5
  have x2' := abs_le.1 h2'
  have hf' := abs_le.1 hf
  have hφ' := abs_le.1 hφ
  have m6 : |val M * val B.2| ≤ 1 / 2 ^ 11 := by
    rw [m4, abs_le]; constructor <;> linarith only [m5'.1, m5'.2, x2'.1, x2'.2]
  have m7 : |val f| ≤ 1 / 2 ^ 11 := by rw [abs_le]; constructor <;> linarith only [hf'.1, hf'.2, hφ'.1, hφ'.2, hδ]
  obtain ⟨g9, e9⟩ := pFm_spec b g8 h.fl ff m6 m7 (by norm_num)
  set G := pFm b M B.2 f with hG
  have e9' := abs_le.1 e9
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have hg : |val G + 3 / 2 * x2 - φ| ≤ δ + 1 / 2 ^ 60 := by
    rw [m4] at e9'
    rw [abs_le]
    constructor <;> linarith only [e9'.1, e9'.2, m5'.1, m5'.2, hf'.1, hf'.2, t0]
  have hg' := abs_le.1 hg
  have g1 : |val G| ≤ 1 / 2 ^ 11 := by
    rw [abs_le]; constructor <;> linarith only [hg'.1, hg'.2, x2'.1, x2'.2, hφ'.1, hφ'.2, hδ]
  -- the leading double
  have ha2 := abs_le.1 ha'
  have ρ' := abs_le.1 hρ
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - 3 / 2 * x + ρ) * (1 + a) := ⟨_, rfl⟩
  have y1 : |y - 1| ≤ 1 / 2 ^ 40 := by
    have a1 : |-(3 / 2) * x + ρ| ≤ 1 / 2 ^ 43 := by rw [abs_le]; constructor <;> linarith only [x1'.1, x1'.2, ρ'.1, ρ'.2]
    have a2 := abs_le.1 (wp_bmul a1 ha')
    have a1 := abs_le.1 a1
    rw [hy, show (1 - 3 / 2 * x + ρ) * (1 + a) - 1 = (-(3 / 2) * x + ρ) + a + (-(3 / 2) * x + ρ) * a by ring, abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, ha2.1, ha2.2]
  have y1' := abs_le.1 y1
  rw [← hy] at v5
  have y0 : 0 < y := by linarith only [y1'.1]
  have Q0 := mul_pos E00 y0
  have Q1 : E0 * y ≤ 2 ^ 13 := (mul_le_mul E02 (by linarith only [y1'.2] : y ≤ 11 / 10) y0.le (by positivity)).trans (by norm_num)
  have Q2 : 1 / 2 ^ 35 ≤ E0 * y := le_trans (by norm_num) (mul_le_mul E01 (by linarith only [y1'.1] : 9 / 10 ≤ y) (by norm_num) E00.le)
  have m8 : |val (w * (C / P)) * val G| ≤ E0 * y * (1 / 2 ^ 11) := by
    rw [v5, abs_mul, abs_of_pos Q0]; exact mul_le_mul_of_nonneg_left g1 Q0.le
  obtain ⟨g10, -, e10⟩ := op_mul g7 g9 (m8.trans (by linarith only [Q1, (by norm_num : (4 : ℝ) ≤ 2 ^ 1000)]))
  obtain ⟨t, ht⟩ : ∃ t, val (w * (C / P) * G) = E0 * y * (val G + t) := ⟨val (w * (C / P) * G) / (E0 * y) - val G, by field_simp; ring⟩
  have ht1 : |t| ≤ 1 / 2 ^ 63 := by
    rw [ht, v5, show E0 * y * (val G + t) - E0 * y * val G = E0 * y * t by ring, abs_mul, abs_of_pos Q0] at e10
    rw [v5] at m8
    refine le_of_mul_le_mul_left ?_ Q0
    linarith only [e10, m8, Q2, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 65 * (1 / 2 ^ 35))]
  have fin := sum_err h1 h2' x1 hρ ha' hg (by linarith only [hδ]) ht1 hφ
  rw [← hy] at fin
  have ht' := abs_le.1 ht1
  have k0 : 0 ≤ k / 2 ^ 100 := (abs_nonneg _).trans h1
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hf
  have φ0 : 1 - 1 / 2 ^ 12 ≤ 1 + φ := by linarith only [hφ'.1]
  refine ⟨E0 * (1 + φ), rfl, ?_, ?_, g7, g10, ?_, ?_⟩
  · exact le_trans (by norm_num) (mul_le_mul E01 φ0 (by norm_num) E00.le)
  · exact (mul_le_mul E02 (by linarith only [hφ'.2] : 1 + φ ≤ 5 / 4) (by linarith only [φ0]) (by positivity)).trans (by norm_num) |>.trans (by norm_num : (6400 : ℝ) ≤ 2 ^ 13)
  · change |val (w * (C / P) * G)| ≤ _
    rw [ht, abs_mul, abs_of_pos Q0]
    have g1' := abs_le.1 g1
    have a1 : |val G + t| ≤ 1 / 2 ^ 11 + 1 / 2 ^ 63 := by rw [abs_le]; constructor <;> linarith only [g1'.1, g1'.2, ht'.1, ht'.2]
    have a2 := mul_le_mul (by linarith only [y1'.2] : y ≤ 11 / 10) a1 (abs_nonneg _) (by norm_num)
    have a3 : y * |val G + t| ≤ 1 / 2 ^ 10 * (1 + φ) := a2.trans (by linarith only [φ0])
    have := mul_le_mul_of_nonneg_left a3 E00.le
    linarith only [this]
  · change |val (w * (C / P)) + val (w * (C / P) * G) - _| ≤ _
    rw [v5, ht, show E0 * y + E0 * y * (val G + t) - E0 * (1 + φ) = E0 * (y * (1 + (val G + t)) - (1 + φ)) by ring, abs_mul, abs_of_pos E00]
    have a1 : 3 / 2 * (k / 2 ^ 100) + (δ + 1 / 2 ^ 60) + (36 / 10) / 2 ^ 53 ≤ (3 / 2 * k + δ * 2 ^ 100 + 37 / 10 * 2 ^ 47) / 2 ^ 100 * (1 + φ) := by
      have q0 : 0 ≤ (3 / 2 * k + δ * 2 ^ 100 + 37 / 10 * 2 ^ 47) / 2 ^ 100 := by
        have : 0 ≤ k := by have := mul_nonneg k0 (by positivity : (0 : ℝ) ≤ 2 ^ 100); rwa [div_mul_cancel₀ _ (by positivity)] at this
        positivity
      have := mul_le_mul_of_nonneg_left φ0 q0
      have e : (3 / 2 * k + δ * 2 ^ 100 + 37 / 10 * 2 ^ 47) / 2 ^ 100 = 3 / 2 * (k / 2 ^ 100) + δ + (37 / 10) / 2 ^ 53 := by
        rw [add_div, add_div, mul_div_cancel_right₀ _ (by positivity), mul_div_assoc]; congr 1; norm_num
      rw [e] at this ⊢
      linarith only [this, κ1, hδ]
    have := mul_le_mul_of_nonneg_left (fin.trans a1) E00.le
    linarith only [this]

end Mathri.Special.Ellint3.F64
