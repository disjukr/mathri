/-
The parts of `cjK` (`Mathri.Special.CompEllint3.F64.EndK`): `π/2` as a pair, the series in reals and in doubles.
-/
module

public import Mathri.Special.CompEllint3.F64.EndD
import Mathri.Special.Real.EllGaussEnd
import Mathri.Real.PiBounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.CompEllint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Real FloatLib.Floats

set_option exponentiation.threshold 2000

variable {κ δ a b x ε M : ℝ} {pa pb pX : Pair}

/-- `π/2` as a pair. -/
theorem pPio2_wp : Wp 1 (9 / 8) 1 pPio2 (Real.pi / 2) := by
  have h := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  have l := of_decodes (w := 0x3c91a62633145c07) (q := 4967757600021511 / 81129638414606681695789005144064) (by decide +kernel)
  have p1 := piLo270_lt
  have p2 := lt_piHi270
  have p0 := Real.pi_pos
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  unfold piLo270 at p1
  unfold piHi270 at p2
  push_cast at p1 p2
  have a := abs_of_pos (by positivity : 0 < Real.pi / 2)
  refine ⟨h.1, l.1, .inr ?_, ?_, ?_, ?_⟩
  · rw [a]; linarith only [p3]
  · rw [a]; linarith only [p4]
  · show |val (d64 _)| ≤ _
    rw [l.2, a, abs_of_pos (by push_cast; positivity)]; push_cast; norm_num; linarith only [p3]
  · show |val (d64 _) + val (d64 _) - _| ≤ _
    rw [l.2, h.2, a, abs_le]; push_cast; norm_num at p1 p2 ⊢
    constructor <;> linarith only [p1, p2]

/-- The integral of the next state by the series. -/
theorem gaussI_series (b0 : 0 < b) (ab : b ≤ a) (h : a ≤ 11 / 10 * b) :
    |(a + b) / 2 * gaussI a b - Real.pi / 2 * ellP (((a - b) / (a + b)) ^ 2)| ≤ 61 / 1000 * (((a - b) / (a + b)) ^ 2) ^ 6 * (Real.pi / 2) := by
  have a0 := b0.trans_le ab
  have m := mul_pos a0 b0
  have s0 : 0 < a + b := by positivity
  have e : gauG ((a + b) / 2) (√(a * b)) (Real.pi / 2) = gaussI a b := gaussI_step a0 b0
  have q : (a - b) / (a + b) ≤ 1 / 20 := by rw [div_le_iff₀ s0]; linarith only [h, b0]
  have q0 : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith only [ab]) s0.le
  have := gauG_end' (a := (a + b) / 2) (b := √(a * b)) (μ := ((a - b) / (a + b)) ^ 2) (φ := Real.pi / 2) (by positivity) (by positivity)
    ((pow_le_pow_left₀ q0 q 2).trans (by norm_num)) (by rw [Real.sq_sqrt m.le]; field_simp; ring) (by positivity) le_rfl
  rw [e, Real.sin_pi_div_two, Real.cos_pi_div_two] at this
  simpa using this

/-- `ellP` by `p0T`. -/
theorem ellP_p0T (μ : ℝ) : ellP μ = 1 + μ * p0T μ := by unfold ellP p0T; ring

/-- The correction: `m = ((π/2)·√μ)²·4/π²` and `r + r (m p(m)) `, at the scale `1/b`. -/
theorem endK_nd (fma : Bool) {f r₁ r₂ : Binary64} {ε δ : ℝ} (b0 : 0 < b)
    (hf : Nd f b (ε / 2) (16 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64)) (e0 : 0 ≤ ε) (e1 : ε ≤ δ) (d1 : δ ≤ 1 / 20)
    (hr : Nd r₁ (1 / b) (Real.pi / 2 / (1 + ε / 2)) (11 / 2 ^ 53)) (fr : Fin64 r₂) (hr₂ : |b * val r₂| ≤ 1 / 2 ^ 49) :
    let v := f * r₁
    let m := v * (v * d64 0x3fd9f02f6222c720)
    Nd (pFm fma r₁ (m * p0F fma m) r₂) (1 / b) (Real.pi / 2 / (1 + ε / 2) * ((ε / (2 + ε)) ^ 2 * p0T ((ε / (2 + ε)) ^ 2)) + b * val r₂)
      (4 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64) := by
  intro v m
  have δ0 : 0 ≤ δ := e0.trans e1
  have p3 := Real.pi_gt_three
  have p4 : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
  have p0 := Real.pi_pos
  have E0 : 0 < 1 + ε / 2 := by linarith only [e0]
  have R1 : |Real.pi / 2 / (1 + ε / 2)| ≤ 15708 / 10000 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ E0]; linarith only [p4, e0]
  have one : b * (1 / b) = 1 := by field_simp
  have V := hf.mul hr (A := δ / 2) (B := 15708 / 10000) (w := 1) (e := 9 * δ / 2 ^ 53 + 2 / 2 ^ 64) (abs_le.2 ⟨by linarith only [e0, δ0], by linarith only [e1]⟩) R1 one
    (by norm_num) (by norm_num) (by norm_num; linarith only [d1, δ0]) (by norm_num; linarith only [d1, δ0])
  have hc : Nd (d64 0x3fd9f02f6222c720) 1 (4 / Real.pi ^ 2) (1 / 2 ^ 53) := by
    have := of_decodes (w := 0x3fd9f02f6222c720) (q := (228155022448185 / 562949953421312)) (by decide +kernel)
    refine ⟨this.1, by norm_num, by norm_num, ?_⟩
    have a := Real.pi_gt_d20
    have c := Real.pi_lt_d20
    have s1 := pow_le_pow_left₀ (by norm_num) a.le 2
    have s2 := pow_le_pow_left₀ p0.le c.le 2
    have P2 : 0 < Real.pi ^ 2 := by positivity
    have h1 : 4 / Real.pi ^ 2 ≤ (228155022448185 / 562949953421312) + 1 / 2 ^ 53 := by
      rw [div_le_iff₀ P2]; norm_num at s1 ⊢; linarith only [s1]
    have h2 : (228155022448185 / 562949953421312) - 1 / 2 ^ 53 ≤ 4 / Real.pi ^ 2 := by
      rw [le_div_iff₀ P2]; norm_num at s2 ⊢; linarith only [s2]
    rw [this.2, abs_le]; push_cast
    constructor <;> linarith only [h1, h2]
  have P2 : (9 : ℝ) ≤ Real.pi ^ 2 := by have := pow_le_pow_left₀ (by norm_num) p3.le 2; norm_num at this ⊢; exact this
  have P2' : (985 : ℝ) / 100 ≤ Real.pi ^ 2 := by have := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2; norm_num at this ⊢; linarith only [this]
  have C1 : |4 / Real.pi ^ 2| ≤ 407 / 1000 := by rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; linarith only [P2']
  have V1 : |ε / 2 * (Real.pi / 2 / (1 + ε / 2))| ≤ 7855 / 10000 * δ := by
    rw [abs_mul]
    refine (mul_le_mul (abs_le.2 ⟨by linarith only [e0, δ0], by linarith only [e1]⟩ : |ε / 2| ≤ δ / 2) R1 (abs_nonneg _) (by positivity)).trans (by linarith only [δ0])
  have W := V.mul hc (A := 7855 / 10000 * δ) (B := 407 / 1000) (w := 1) (e := 49 / 10 * δ / 2 ^ 53 + 1 / 2 ^ 64) V1 C1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; linarith only [d1, δ0]) (by norm_num; linarith only [d1, δ0])
  have dd : δ * δ ≤ δ / 20 := by have := mul_le_mul_of_nonneg_left d1 δ0; linarith only [this]
  have M := V.mul W (A := 7855 / 10000 * δ) (B := 32 / 100 * δ) (w := 1) (e := 36 / 100 * δ / 2 ^ 53 + 1 / 10 / 2 ^ 64) V1
    (by rw [abs_mul]; exact (mul_le_mul V1 C1 (abs_nonneg _) (by positivity)).trans (by linarith only [δ0])) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith only [d1, δ0, dd]) (by norm_num; linarith only [d1, δ0, dd])
  have μe : ε / 2 * (Real.pi / 2 / (1 + ε / 2)) * (ε / 2 * (Real.pi / 2 / (1 + ε / 2)) * (4 / Real.pi ^ 2)) = (ε / (2 + ε)) ^ 2 := by
    have : 0 < 2 + ε := by linarith only [e0]
    field_simp; ring
  rw [μe] at M
  have q0 : 0 ≤ ε / (2 + ε) := by positivity
  have q1 : ε / (2 + ε) ≤ δ / 2 := by
    rw [div_le_iff₀ (by linarith only [e0])]; have := mul_nonneg δ0 e0; linarith only [this, e1]
  have m0 : 0 ≤ (ε / (2 + ε)) ^ 2 := by positivity
  have m1 : (ε / (2 + ε)) ^ 2 ≤ δ / 80 := by have := pow_le_pow_left₀ q0 q1 2; linarith only [this, dd]
  generalize (ε / (2 + ε)) ^ 2 = μ at *
  have hm := M.err
  rw [one_mul, mul_one] at hm
  obtain ⟨pf, pe⟩ := p0_near fma M.fin m0 (m1.trans (by linarith only [d1])) (hm.trans (by norm_num; linarith only [d1]))
  have PN : Nd (p0F fma m) 1 (p0T μ) (1 / 2 ^ 53) := ⟨pf, by norm_num, by norm_num, by rw [one_mul, mul_one]; exact pe⟩
  have pT : |p0T μ| ≤ 251 / 1000 := by
    have m2 : μ ≤ 1 / 1600 := by linarith only [m1, d1]
    have a2 := pow_le_pow_left₀ m0 m2 2
    have a3 := pow_le_pow_left₀ m0 m2 3
    have a4 := pow_le_pow_left₀ m0 m2 4
    unfold p0T
    rw [abs_of_nonneg (by positivity)]
    norm_num at a2 a3 a4 ⊢; linarith only [m2, a2, a3, a4]
  have Q := M.mul PN (A := δ / 80) (B := 251 / 1000) (w := 1) (e := 11 / 100 * δ / 2 ^ 53 + 1 / 20 / 2 ^ 64) (by rw [abs_of_nonneg m0]; exact m1) pT (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; linarith only [d1, δ0]) (by norm_num; linarith only [d1, δ0])
  have Q1 : |μ * p0T μ| ≤ 32 / 10000 * δ := by
    rw [abs_mul, abs_of_nonneg m0]; exact (mul_le_mul m1 pT (abs_nonneg _) (by positivity)).trans (by linarith only [δ0])
  have rr : Nd r₂ (1 / b) (b * val r₂) 0 := by
    have := nd_self fr hr.lo hr.hi
    rwa [show val r₂ / (1 / b) = b * val r₂ by field_simp] at this
  have RQ : |Real.pi / 2 / (1 + ε / 2) * (μ * p0T μ)| ≤ 6 / 1000 * δ := by
    rw [abs_mul]; exact (mul_le_mul R1 Q1 (abs_nonneg _) (by norm_num)).trans (by linarith only [δ0])
  exact hr.fm fma Q rr (A := 15708 / 10000) (B := 32 / 10000 * δ) (C := 6 / 1000 * δ + 1 / 2 ^ 49) (d := 23 / 100 * δ / 2 ^ 53 + 1 / 2 / 2 ^ 64) R1 Q1
    ((abs_add_le _ _).trans (add_le_add RQ hr₂)) (mul_one _) (by norm_num; linarith only [d1, δ0]) (by norm_num; linarith only [d1, δ0])
    (by norm_num; linarith only [d1, δ0]) (by norm_num; linarith only [d1, δ0])

end Mathri.Special.CompEllint3.F64
