/-
The errors of the binary64 `Y₀` below 1/2 (`Mathri.Special.BesselJ.F64.NearY0`) added up, in the reals (`real0`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64

set_option exponentiation.threshold 2000

private theorem mb {a b A B : ℝ} (h1 : |a| ≤ A) (h2 : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- `w` and `v`. -/
private theorem real_w {R M Z z P P0 w v η : ℝ} (M0 : 809 / 1000 ≤ M) (M1 : M ≤ 710) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1 / 16) (ZM : Z * M ≤ 507 / 10000)
    (hη : η ≤ 1 / 2 ^ 200) (hR : |R| ≤ M / 2 ^ 10) (hz : |z - Z| ≤ 1 / 2 ^ 58) (hP0 : |P0| ≤ M * (26 / 100) + 40 / 100)
    (hP : |P - P0| ≤ (M + 1) * 2 / 2 ^ 53)
    (hw : |w - (z * P + -R)| ≤ |z * P + -R| / 2 ^ 53 + |z * P| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η)
    (hv : |v - (z * w + R)| ≤ |z * w + R| / 2 ^ 53 + |z * w| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η) :
    |z * (w - (z * P + -R))| ≤ 1 / 2 ^ 60 ∧ |v - (z * w + R)| ≤ (1 / 140 + M / 2 ^ 10) / 2 ^ 53 ∧ |v| ≤ 1 / 280 + M / 2 ^ 10 := by
  have M0' : 0 ≤ M := by linarith only [M0]
  have az : |z| ≤ 1 / 16 + 1 / 2 ^ 58 := (abs_le_of_sub hz).trans (by rw [abs_of_nonneg Z0]; linarith only [Z1])
  have zM : |z| * M ≤ 508 / 10000 + M / 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right (abs_le_of_sub hz) M0'
    rw [abs_of_nonneg Z0] at this; linarith only [this, ZM]
  have zz := abs_nonneg z
  have aP : |P| ≤ M * (27 / 100) + 41 / 100 := (abs_le_of_sub hP).trans (by norm_num; linarith only [hP0, M0])
  have zP : |z * P| ≤ 4 / 100 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left aP zz).trans ?_
    rw [show |z| * (M * (27 / 100) + 41 / 100) = |z| * M * (27 / 100) + |z| * (41 / 100) by ring]
    norm_num at zM az ⊢; linarith only [zM, az, M1]
  have zR : |z * R| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hR zz).trans ?_
    rw [show |z| * (M / 2 ^ 10) = |z| * M / 2 ^ 10 by ring]
    norm_num at zM ⊢; linarith only [zM, M1]
  have wd := hw.trans (show _ ≤ (1 / 12 + M / 2 ^ 10) / 2 ^ 53 by
    have := abs_add_le (z * P) (-R)
    rw [abs_neg] at this
    generalize |z * P + -R| = a₁ at *
    generalize |z * P| = a₂ at *
    norm_num at hη hR ⊢; linarith only [hη, this, zP, hR])
  have zw' : |z * (w - (z * P + -R))| ≤ 1 / 2 ^ 60 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left wd zz).trans ?_
    rw [show |z| * ((1 / 12 + M / 2 ^ 10) / 2 ^ 53) = (|z| / 12 + |z| * M / 2 ^ 10) / 2 ^ 53 by ring]
    norm_num at zM az ⊢; linarith only [zM, M1, az]
  have zzP : |z * (z * P)| ≤ 1 / 300 := by
    refine (mb az zP).trans (by norm_num)
  have zw : |z * w| ≤ 1 / 290 := by
    rw [show z * w = z * (w - (z * P + -R)) + z * (z * P) - z * R by ring]
    have a := abs_sub (z * (w - (z * P + -R)) + z * (z * P)) (z * R)
    have b := abs_add_le (z * (w - (z * P + -R))) (z * (z * P))
    norm_num [-abs_mul] at a b zw' zR ⊢; linarith only [a, b, zw', zR, zzP]
  have vd := hv.trans (show _ ≤ (1 / 140 + M / 2 ^ 10) / 2 ^ 53 by
    have := abs_add_le (z * w) R
    generalize |z * w + R| = a₁ at *
    generalize |z * w| = a₂ at *
    norm_num at hη hR ⊢; linarith only [hη, this, zw, hR])
  have av : |v| ≤ 1 / 280 + M / 2 ^ 10 := by
    have := abs_le_of_sub vd
    have b := abs_add_le (z * w) R
    norm_num [-abs_mul] at this hR ⊢; linarith only [this, b, zw, hR, M1]
  exact ⟨zw', vd, av⟩

/-- `c` and `e`. -/
private theorem real_c {S R M Z z c q e η : ℝ} (M0 : 809 / 1000 ≤ M) (M1 : M ≤ 710) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1 / 16) (ZM : Z * M ≤ 507 / 10000)
    (hη : η ≤ 1 / 2 ^ 200) (hSR : |S + R - M| ≤ (M + 1) / 2 ^ 60) (hR : |R| ≤ M / 2 ^ 10) (hz : |z - Z| ≤ 1 / 2 ^ 58)
    (hc : |c - (S + 1)| ≤ 1 / 2 ^ 53 * |S + 1| + η) (he : |e - (z * c - q)| ≤ η) (hq : |q - z * c| ≤ 1 / 2 ^ 53 * |z * c| + η) :
    |S + 1| ≤ (M + 1) * (1 + 1 / 2 ^ 9) ∧ |z * (c - (S + 1))| ≤ 114 / 1000 / 2 ^ 53 + 1 / 2 ^ 200 ∧ |z * c| ≤ 115 / 1000 ∧ |e| ≤ 1 / 2 ^ 55 := by
  have M0' : 0 ≤ M := by linarith only [M0]
  have az : |z| ≤ 1 / 16 + 1 / 2 ^ 58 := (abs_le_of_sub hz).trans (by rw [abs_of_nonneg Z0]; linarith only [Z1])
  have zM : |z| * M ≤ 508 / 10000 + M / 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right (abs_le_of_sub hz) M0'
    rw [abs_of_nonneg Z0] at this; linarith only [this, ZM]
  have zz := abs_nonneg z
  have hS1 : |S + 1| ≤ (M + 1) * (1 + 1 / 2 ^ 9) := by
    have a := abs_le.1 hSR; have b := abs_le.1 hR
    rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, M0]
  have zS : |z * (S + 1)| ≤ 114 / 1000 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hS1 zz).trans ?_
    rw [show |z| * ((M + 1) * (1 + 1 / 2 ^ 9)) = (|z| * M + |z|) * (1 + 1 / 2 ^ 9) by ring]
    norm_num at zM az ⊢; linarith only [zM, az, M1]
  have zδ' : |z * (c - (S + 1))| ≤ 114 / 1000 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hc zz).trans ?_
    rw [show |z| * (1 / 2 ^ 53 * |S + 1| + η) = |z| * |S + 1| / 2 ^ 53 + |z| * η by ring, ← abs_mul]
    have := mul_le_mul_of_nonneg_left hη zz
    norm_num [-abs_mul] at this az zS ⊢; linarith only [this, az, zS]
  have zc : |z * c| ≤ 115 / 1000 := by
    rw [show z * c = z * (S + 1) + z * (c - (S + 1)) by ring]
    have := abs_add_le (z * (S + 1)) (z * (c - (S + 1)))
    norm_num [-abs_mul] at this zδ' zS ⊢; linarith only [this, zδ', zS]
  have ae : |e| ≤ 1 / 2 ^ 55 := by
    have a := abs_le_of_sub he
    rw [abs_sub_comm] at hq
    norm_num [-abs_mul] at a hq zc hη ⊢; linarith only [a, hq, zc, hη]
  exact ⟨hS1, zδ', zc, ae⟩

/-- `V` is near `M`. -/
private theorem real_V {M Z P0 V : ℝ} (M0 : 809 / 1000 ≤ M) (M1 : M ≤ 710) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1 / 16) (ZM : Z * M ≤ 507 / 10000)
    (hP0 : |P0| ≤ M * (26 / 100) + 40 / 100) (hV : |V - (M - Z * (M + 1) + Z ^ 2 * P0)| ≤ M / 2 ^ 61 + 1 / 2 ^ 58) :
    M - 117 / 1000 ≤ V ∧ V ≤ M + 1 := by
  have M0' : 0 ≤ M := by linarith only [M0]
  have sP : |Z ^ 2 * P0| ≤ 1 / 390 := by
    have a : |Z * P0| ≤ Z * M * (26 / 100) + Z * (40 / 100) := by
      rw [abs_mul, abs_of_nonneg Z0]; exact (mul_le_mul_of_nonneg_left hP0 Z0).trans (le_of_eq (by ring))
    rw [show Z ^ 2 * P0 = Z * (Z * P0) by ring, abs_mul, abs_of_nonneg Z0]
    refine (mul_le_mul Z1 (a.trans (show _ ≤ (40 : ℝ) / 1000 by linarith only [ZM, Z1])) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have V1 : M - 117 / 1000 ≤ V := by
    have a := (abs_le.1 hV).1; have b := (abs_le.1 sP).1
    norm_num at a b ⊢; linarith only [a, b, ZM, Z1, M1]
  have V2 : V ≤ M + 1 := by
    have a := (abs_le.1 hV).2; have b := (abs_le.1 sP).2
    have := mul_nonneg Z0 M0'
    norm_num at a b ⊢; linarith only [a, b, this, Z0, M1]
  exact ⟨V1, V2⟩

/-- The parts, each with its rounding error, against `V`. -/
theorem real0 {S R M Z z c q e P P0 w v u t l T V η : ℝ} (M0 : 809 / 1000 ≤ M) (M1 : M ≤ 710) (Z0 : 0 ≤ Z) (Z1 : Z ≤ 1 / 16) (ZM : Z * M ≤ 507 / 10000)
    (hη : η ≤ 1 / 2 ^ 200)
    (hSR : |S + R - M| ≤ (M + 1) / 2 ^ 60) (hR : |R| ≤ M / 2 ^ 10) (hz : |z - Z| ≤ 1 / 2 ^ 58) (hP0 : |P0| ≤ M * (26 / 100) + 40 / 100)
    (hP : |P - P0| ≤ (M + 1) * 2 / 2 ^ 53) (hc : |c - (S + 1)| ≤ 1 / 2 ^ 53 * |S + 1| + η) (he : |e - (z * c - q)| ≤ η) (hq : |q - z * c| ≤ 1 / 2 ^ 53 * |z * c| + η)
    (hw : |w - (z * P + -R)| ≤ |z * P + -R| / 2 ^ 53 + |z * P| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η)
    (hv : |v - (z * w + R)| ≤ |z * w + R| / 2 ^ 53 + |z * w| * (1 / 2 ^ 53 + 1 / 2 ^ 100) + η)
    (hu : |u - (v - e)| ≤ 1 / 2 ^ 53 * |v - e| + η) (hT : T + t = S - q) (ht : |t| ≤ 1 / 2 ^ 53 * |S - q| + η)
    (hl : |l - (t + u)| ≤ 1 / 2 ^ 53 * |t + u| + η) (hV : |V - (M - Z * (M + 1) + Z ^ 2 * P0)| ≤ M / 2 ^ 61 + 1 / 2 ^ 58) :
    |T + l - V| ≤ 58 / 2 ^ 60 * V ∧ |l| ≤ 1 / 128 * V ∧ 1 / 2 ≤ V ∧ V ≤ M + 1 := by
  have M0' : 0 ≤ M := by linarith only [M0]
  have az : |z| ≤ 1 / 16 + 1 / 2 ^ 58 := (abs_le_of_sub hz).trans (by rw [abs_of_nonneg Z0]; linarith only [Z1])
  have zM : |z| * M ≤ 508 / 10000 + M / 2 ^ 58 := by
    have := mul_le_mul_of_nonneg_right (abs_le_of_sub hz) M0'
    rw [abs_of_nonneg Z0] at this; linarith only [this, ZM]
  have zz := abs_nonneg z
  obtain ⟨zw', vd, av⟩ := real_w M0 M1 Z0 Z1 ZM hη hR hz hP0 hP hw hv
  obtain ⟨hS1, zδ', zc, ae⟩ := real_c M0 M1 Z0 Z1 ZM hη hSR hR hz hc he hq
  obtain ⟨V1, V2⟩ := real_V M0 M1 Z0 Z1 ZM hP0 hV
  have zδ := mb az hc
  have zSR := mb az hSR
  have zPP := mb (mb az az) hP
  have zPP' : |z * z * (P - P0)| ≤ 1 / 60 / 2 ^ 53 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hP (abs_nonneg _)).trans ?_
    rw [abs_mul, show |z| * |z| * ((M + 1) * 2 / 2 ^ 53) = |z| * (|z| * M + |z|) * 2 / 2 ^ 53 by ring]
    have : |z| * (|z| * M + |z|) ≤ 63 / 1000 * (114 / 1000) := mul_le_mul (az.trans (by norm_num)) (by norm_num at zM az ⊢; linarith only [zM, az, M1]) (add_nonneg (mul_nonneg zz M0') zz) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have dz : |(z - Z) * (z + Z) * P0| ≤ (M + 1) / 64 / 2 ^ 55 := by
    have a : |z + Z| ≤ 1 / 8 + 1 / 2 ^ 58 := (abs_add_le _ _).trans (by rw [abs_of_nonneg Z0]; linarith only [az, Z1])
    refine (mb (mb hz a) hP0).trans ?_
    norm_num; linarith only [M0]
  have dz' : |(z - Z) * (M + 1)| ≤ (M + 1) / 2 ^ 58 := (mb hz (le_of_eq (abs_of_nonneg (by linarith only [M0] : 0 ≤ M + 1)))).trans (le_of_eq (by ring))
  have aq := abs_le_of_sub hq
  have ud := hu.trans (show _ ≤ (1 / 270 + M / 2 ^ 10) / 2 ^ 53 by
    have := abs_sub v e
    norm_num at av ae hη this ⊢; linarith only [av, ae, hη, this])
  have au : |u| ≤ 1 / 270 + M / 2 ^ 10 := by
    have := abs_le_of_sub ud
    have b := abs_sub v e
    norm_num at av ae this ⊢; linarith only [av, ae, b, this, M1]
  have at' := ht.trans (show _ ≤ (M + 1) * 2 / 2 ^ 53 by
    have a := abs_sub S q
    have b := abs_add_le (S + 1) (-1)
    rw [abs_neg, abs_one, show S + 1 + -1 = S by ring] at b
    norm_num [-abs_mul] at a b aq zc hS1 hη ⊢; linarith only [a, b, aq, zc, hS1, hη, M0])
  have ld := hl.trans (show _ ≤ (1 / 260 + M / 2 ^ 10) / 2 ^ 53 by
    have a := abs_add_le t u
    norm_num at a at' au hη ⊢; linarith only [a, at', au, hη, M1, M0])
  refine ⟨?_, ?_, by linarith only [V1, M0], V2⟩
  · rw [show T + l - V = (l - (t + u)) + (u - (v - e)) + (v - (z * w + R)) + z * (w - (z * P + -R)) - (e - (z * c - q)) + z * z * (P - P0) +
      (z - Z) * (z + Z) * P0 - (z - Z) * (M + 1) - z * (c - (S + 1)) - z * (S + R - M) + (S + R - M) - (V - (M - Z * (M + 1) + Z ^ 2 * P0)) by
        linear_combination hT]
    clear hl hu hv hw hq hc ht hP hP0 zPP zδ
    clear zz M0' hR hz Z1 ZM zM az hS1 av zc aq ae au at' V2 hT
    generalize M - Z * (M + 1) + Z ^ 2 * P0 = V' at *
    generalize z * z * (P - P0) = a₁ at *
    generalize (z - Z) * (z + Z) * P0 = a₂ at *
    generalize (z - Z) * (M + 1) = a₃ at *
    generalize z * (c - (S + 1)) = a₄ at *
    generalize z * (w - (z * P + -R)) = a₅ at *
    simp only [abs_le] at *
    norm_num at *
    constructor <;> linarith only [ld, ud, vd, zw', he, hη, zPP', dz, dz', zδ', zSR, hSR, hV, V1, M0]
  · have a := abs_le_of_sub ld
    have b := abs_add_le t u
    norm_num at a at' au ⊢; linarith only [a, b, at', au, V1, M0, M1]

end Mathri.Special.BesselJ.F64
