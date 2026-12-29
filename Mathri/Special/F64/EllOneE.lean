/-
`E(1, φ)`: `(2/π)·(nπ + σθ)` for `φ = nπ + σr`, `θ = (π/2)·sin r`, so that one formula holds for every `φ`
(`eOne`, `eOne_ok`).
-/
module

public import Mathri.Special.F64.EllThSlow
public import Mathri.Special.F64.EllSumE
public import Mathri.Special.F64.EllArgZ
public import Mathri.Special.F64.EllScale
import Mathri.Special.F64.EllF1
import Mathri.Special.F64.EllF1Slow
import Mathri.Special.F64.Plain
import Mathri.Special.Real.EllGaussE
import Mathri.Special.Real.EllRed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `π/2`. -/
def pPio2 : Pair := (d64 0x3ff921fb54442d18, d64 0x3c91a62633145c07)

/-- `2/π`. -/
def pTopi : Pair := (d64 0x3fe45f306dc9c883, d64 0xbc86b01ec5417056)

/-- `E(1, x)`. -/
def eOne (b : Bool) (x : Binary64) : Binary64 :=
  let R := argF b x
  let z := scP x
  let τ := R.2.2 * z.1
  let th := sTh (x * z.1) z.1 τ (redZ b x) (pMul b pPio2 R.1)
  let p := th.1 * pTopi.1
  (p + (mulE b th.1 pTopi.1 p + pFm b th.1 pTopi.2 (th.2 * (pTopi.1 + pTopi.2)))) * z.2

theorem pPio2_pr : Prn 0 1 pPio2 (val pPio2.1 + val pPio2.2) ∧ |val pPio2.1 + val pPio2.2 - Real.pi / 2| ≤ 1 / 2 ^ 60 := by
  have h1 := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  have h2 := of_decodes (w := 0x3c91a62633145c07) (q := 4967757600021511 / 81129638414606681695789005144064) (by decide +kernel)
  have a := Real.pi_gt_d20
  have c := Real.pi_lt_d20
  refine ⟨⟨⟨h1.1, h2.1, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [pPio2, h1.2, h2.2]; norm_num
  · simp only [pPio2, h1.2, h2.2]; norm_num
  · simp only [pPio2, h1.2, h2.2]; norm_num [abs_of_pos]
  · rw [sub_self, abs_zero, zero_div, zero_mul]
  · simp only [pPio2, h1.2, h2.2]; norm_num [abs_of_pos]
  · simp only [pPio2, h1.2, h2.2]; push_cast; rw [abs_le]; constructor <;> linarith only [a, c]

theorem pTopi_ok : (Fin64 pTopi.1 ∧ Fin64 pTopi.2) ∧ |val pTopi.1 - val pTopi.1| ≤ 1 / 2 ^ 50 ∧ 1 / 2 ≤ val pTopi.1 ∧ val pTopi.1 ≤ 102 / 100 ∧ |val pTopi.2| ≤ 14 / 10000 ∧
    |val pTopi.1 + val pTopi.2 - 2 / Real.pi| ≤ 57 / 1000 / 2 ^ 53 := by
  have h1 := of_decodes (w := 0x3fe45f306dc9c883) (q := 5734161139222659 / 9007199254740992) (by decide +kernel)
  have h2 := of_decodes (w := 0xbc86b01ec5417056) (q := -(3193047846271019 / 81129638414606681695789005144064)) (by decide +kernel)
  have a := Real.pi_gt_d20
  have c := Real.pi_lt_d20
  refine ⟨⟨h1.1, h2.1⟩, by rw [sub_self, abs_zero]; positivity, ?_, ?_, ?_, ?_⟩
  · simp only [pTopi, h1.2]; norm_num
  · simp only [pTopi, h1.2]; norm_num
  · simp only [pTopi, h2.2]; push_cast; rw [abs_neg]; norm_num [abs_of_pos]
  · simp only [pTopi, h1.2, h2.2]; push_cast
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ Real.pi_pos]; norm_num at a c ⊢; linarith only [a, c]
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ Real.pi_pos]; norm_num at a c ⊢; linarith only [a, c]

/-- **`E` at `k = 1`.** -/
theorem eOne_ok (b : Bool) {x : Binary64} (fx : Fin64 x) (x0 : 1 / 2 ^ 26 ≤ val x) : Close64 (eOne b x) (incE 1 (val x)) 0 := by
  obtain ⟨r, σ, n, h, fσ, vσ, hσ, hX, hn⟩ := argF_ok b fx x0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨ς, hz, gx⟩ := scP_ok fx xp
  obtain ⟨z1, z2, z3, z4⟩ := redZ_ok b fx x0 hX hσ h.r0 h.r1
  obtain ⟨x1, sX, fxs, fτ⟩ := sc_vals hz gx xp fx hσ fσ vσ
  unfold eOne
  generalize argF b x = R at *
  obtain ⟨ps, pc, t0⟩ := R
  dsimp only at h fσ vσ fτ ⊢
  generalize redZ b x = z at *
  have s0 := h.hs.pos
  have q0 := h.sin0
  have q1 := Real.sin_le_one r
  obtain ⟨S1, -⟩ := h.size
  have p32 := Real.pi_lt_d2
  have p31 := Real.pi_gt_d2
  have pp := Real.pi_pos
  obtain ⟨c1, c2⟩ := pPio2_pr
  have c2' := abs_le.1 c2
  have e1 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 100 := by norm_num
  -- `θ`
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi / 2 * Real.sin r := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ ≤ Real.pi / 2 := by rw [hθ]; exact mul_le_of_le_one_right (by positivity) q1
  have rθ : r ≤ θ := by
    have := mul_le_mul_of_nonneg_left (Real.mul_le_sin h.r0.le h.r1) (show 0 ≤ Real.pi / 2 by positivity)
    rw [hθ]; refine le_trans (le_of_eq ?_) this
    field_simp
  have m := c1.toPr.mul b h.hs.toPr le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by
    have := mul_le_mul (show val pPio2.1 + val pPio2.2 ≤ 2 by linarith only [c2'.2, e1, p32]) S1 s0.le (by norm_num); linarith only [this])
  have cθ : |(val pPio2.1 + val pPio2.2) * pv2 ps - θ| ≤ 11 / 100 / 2 ^ 53 * θ := by
    have := prod_err c2 h.es (A := Real.pi / 2) (B := Real.sin r) (le_of_eq (abs_of_pos (by positivity))) (le_of_eq (abs_of_pos q0))
    rw [hθ]
    refine this.trans ?_
    have k := mul_le_mul_of_nonneg_right (show (157 : ℝ) / 100 ≤ Real.pi / 2 by linarith only [p31]) q0.le
    linarith only [k, q0]
  have cθ' := abs_le.1 cθ
  have me := abs_le.1 m.err
  have t3 : |val (pMul b pPio2 ps).1 + val (pMul b pPio2 ps).2 - θ| ≤ 23 / 100 / 2 ^ 53 * θ := by
    rw [abs_le]; constructor <;> linarith only [cθ'.1, cθ'.2, me.1, me.2, θ0]
  have t4 : |val (pMul b pPio2 ps).2| ≤ 1 / 2 ^ 50 * θ := m.nm.trans (by linarith only [cθ'.2, θ0])
  have t1 := m.fh
  have t2 := m.fl
  generalize pMul b pPio2 ps = t at *
  obtain ⟨y1, -, y3, y4⟩ := ellT_ge hσ hn θ0.le θ1
  have hΘ : ellT n σ θ = val x - σ * r + σ * θ := by rw [hX]; unfold ellT; ring
  have rΘ : r ≤ 30 * ellT n σ θ := by linarith only [rθ, y1, y3]
  have XΘ : val x ≤ 30 * ellT n σ θ := by
    by_cases q : n = 0
    · have : val x = r := by rw [hX, hn q, q, Nat.cast_zero]; ring
      rw [this]; exact rΘ
    · have := y4 q
      have r1 := h.r1
      rcases hσ with q | q <;> rw [q] at hΘ <;> rw [q] at this y1 y3 ⊢ <;> linarith only [hΘ, this, r1, y1, y3, h.r0, θ0]
  have Θ0 : 1 / 2 ^ 40 ≤ ellT n σ θ := by linarith only [XΘ, x0, (by norm_num : (1 : ℝ) / 2 ^ 40 * 30 ≤ 1 / 2 ^ 26)]
  obtain ⟨u1, u2, u3, u4⟩ := sTh_near (hz.h.imp And.left And.left) hσ fxs.1 fxs.2 xp sX hz.fc hz.vc fτ.1 fτ.2 ⟨z1, z2⟩ z3 z4 h.r0 (h.r1.trans (by linarith only [p32])) rΘ
    ⟨t1, t2⟩ t3 t4 θ0 (θ1.trans (by linarith only [p32])) y1 hΘ XΘ Θ0
  generalize sTh (x * (scP x).1) (scP x).1 (t0 * (scP x).1) z t = th at *
  -- `E = (2/π)Θ`
  have hE : incE 1 (val x) = ellT n σ θ * (2 / Real.pi) := by
    rw [hX, incE_turns hσ, incE_one h.r0.le h.r1, incE_one (by positivity) le_rfl, Real.sin_pi_div_two, hθ]
    unfold ellT; field_simp
  obtain ⟨ς0, ς1, -⟩ := hz.bounds
  obtain ⟨Θ, dΘ⟩ : ∃ Θ, Θ = ellT n σ θ := ⟨_, rfl⟩
  rw [← dΘ] at u3 u4 hE XΘ Θ0 y1 y3 hΘ
  have ΘX : Θ ≤ val x + 2 := by
    have r0 := h.r0
    rcases hσ with q | q <;> rw [q] at hΘ <;> linarith only [hΘ, r0, rθ, θ1, θ0, p32]
  have Tb : 1 / 2 ^ 470 ≤ ς * Θ ∧ ς * Θ ≤ 2 ^ 498 := by
    rcases hz.h with ⟨a, -, c⟩ | ⟨a, -, c⟩
    · rw [a, one_mul]
      have : (2 : ℝ) ^ 100 * 2 + 4 ≤ 2 ^ 498 := by norm_num
      exact ⟨le_trans (by norm_num) Θ0, by linarith only [ΘX, this, c]⟩
    · rw [a]
      constructor
      · have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ 90 ≤ Θ by linarith only [XΘ, c, (by norm_num : (2 : ℝ) ^ 90 * 30 ≤ 2 ^ 100)]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact le_trans (by norm_num) this
      · have := mul_le_mul_of_nonneg_left (show Θ ≤ 2 * 2 ^ 1024 + 4 by linarith only [ΘX, x1]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 530)
        exact this.trans (by norm_num)
  have T0 : 0 < ς * Θ := mul_pos ς0 (lt_of_lt_of_le (by positivity) Θ0)
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := pTopi_ok
  have ε : ς * (2301 / 10000 / 2 ^ 53 * θ + 1 / 2 ^ 60 * Θ) ≤ 239 / 1000 / 2 ^ 53 * (ς * Θ) := by
    have := mul_le_mul_of_nonneg_left y1 ς0.le; linarith only [this, T0]
  obtain ⟨p1, p2, -, -, p5⟩ := prodE_near b o3 o4 o1 o2 o5 o6 Tb.1 Tb.2 u1 u2 u4 (ε := 239 / 1000 / 2 ^ 53 * (ς * Θ)) (by linarith only [T0]) (u3.trans ε)
  have g0 : 0 < 2 / Real.pi := by positivity
  have g1 : 636 / 1000 ≤ 2 / Real.pi := by rw [le_div_iff₀ pp]; linarith only [p32, Real.pi_lt_d4]
  have g2 : 2 / Real.pi ≤ 637 / 1000 := by rw [div_le_iff₀ pp]; linarith only [Real.pi_gt_d4]
  have Θp : 0 < Θ := lt_of_lt_of_le (by positivity) Θ0
  refine final_close hz p1 p2 (le_trans (by norm_num) x0) x1 ?_ ?_ ?_
  · rw [hE]; have := mul_le_mul_of_nonneg_left g1 Θp.le; linarith only [this, XΘ, Θp]
  · rw [hE]; have := mul_le_mul_of_nonneg_left g2 Θp.le; linarith only [this, ΘX, Θp, xp]
  · rw [hE, ← mul_assoc]
    refine p5.trans ?_
    rw [abs_of_pos g0]
    have := mul_le_mul_of_nonneg_left g1 T0.le
    linarith only [this, T0]

end Mathri.Special.F64
