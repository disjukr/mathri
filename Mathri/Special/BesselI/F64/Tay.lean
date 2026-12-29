/-
What the rows of the binary64 programs know of the functions (`Mathri.Special.F64.TayRow.Tay`), from the Taylor
coefficients that the kernel computes: `tayI` for `2^σ·e^(-x)·I_n(x)/x^n`, `tayK` for `2^σ·e^x·K_n(x)`, about `c = a/d`,
with the rest of Taylor's formula at `ρ = b/2^s`, `η = en/2^s`.
-/
module

public import Mathri.Special.BesselI.Dev
public import Mathri.Special.F64.TayRow

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Finset Mathri.Poly Mathri.Special.Ball Mathri.Special.BesselI Mathri.Special.F64.TayRow

variable {P : ℕ}

/-- The check of the coefficients `L` against `C`, for a transform at most `M` at `c - ρ - η`. -/
def coefOK (P σ N en M : ℕ) (L : List B) (C : RowC) : Bool :=
  match L with
  | [] => false
  | b :: L =>
    decide ((b.m * ((2 ^ (σ + 120) : ℕ) : ℤ) - C.y * ((2 ^ P : ℕ) : ℤ)).natAbs + b.r * 2 ^ (σ + 120) ≤ 2 ^ (P + 13)) &&
    decide (L.length = N) && decide (C.S.length = N) && decide (dev P σ false L C.S ≤ 2 ^ (P + 36)) &&
    decide (0 < en) && decide (C.b ≤ 2 ^ C.s) && decide (C.u + C.v ≤ C.b) && decide (C.v - C.u ≤ C.b) &&
    decide (2 ^ σ * (C.b ^ N * 2 ^ C.s * M) * 2 ^ 64 ≤ 3 * en ^ (N + 1))

/-- **`Tay` from the coefficients.** -/
theorem coef_tay {F : ℝ → ℝ} {c : ℝ} {σ N en M : ℕ} {L : List B} {C : RowC} {α : ℕ → ℝ} (hL : Holds P α L)
    (h : coefOK P σ N en M L C = true) (h0 : α 0 = F c)
    (hT : ∀ z : ℝ, |z| ≤ (C.b : ℝ) / 2 ^ C.s → |F (c + z) - sm (fun k => (-1) ^ k * α k) (N + 1) z| ≤
      |z| * (((C.b : ℝ) / 2 ^ C.s) ^ N / ((en : ℝ) / 2 ^ C.s) ^ (N + 1) * M)) :
    Tay (fun x => 2 ^ σ * F x) c C := by
  unfold coefOK at h
  match L, hL, h with
  | b :: L, hL, h =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c0, l1⟩, l2⟩, hd⟩, he⟩, hb⟩, b1⟩, b2⟩, ht⟩ := h
  have hb0 : |2 ^ P * α 0 - b.m| ≤ b.r := hL.1
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  constructor
  · have e1 : ((((b.m * ((2 ^ (σ + 120) : ℕ) : ℤ) - C.y * ((2 ^ P : ℕ) : ℤ)).natAbs : ℕ)) : ℝ) =
        |(b.m : ℝ) * 2 ^ (σ + 120) - C.y * 2 ^ P| := by rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
    have c1 : |(b.m : ℝ) * 2 ^ (σ + 120) - C.y * 2 ^ P| + b.r * 2 ^ (σ + 120) ≤ 2 ^ (P + 13) := by
      rw [← e1]; exact_mod_cast c0
    have h2 := mul_le_mul_of_nonneg_left hb0 (by positivity : (0 : ℝ) ≤ 2 ^ (σ + 120))
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (σ + 120)), ← abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (σ + 120))] at h2
    have h3 : |2 ^ (P + 120) * (2 ^ σ * α 0 - C.y / 2 ^ 120)| ≤ 2 ^ (P + 13) := by
      rw [show 2 ^ (P + 120) * (2 ^ σ * α 0 - (C.y : ℝ) / 2 ^ 120) = 2 ^ (σ + 120) * (2 ^ P * α 0 - b.m) +
        ((b.m : ℝ) * 2 ^ (σ + 120) - C.y * 2 ^ P) by rw [pow_add 2 P, pow_add 2 σ]; field_simp; ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [h2, c1]
    rw [abs_mul, abs_of_pos (by positivity)] at h3
    rw [← h0]
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ (P + 120))
    rw [pow_add 2 P, pow_add 2 P]; ring
  · intro z hz1 hz2
    have hz : |z| ≤ (C.b : ℝ) / 2 ^ C.s := by
      have b1' : (C.u : ℝ) + C.v ≤ C.b := by exact_mod_cast b1
      have b2' : (C.v : ℝ) - C.u ≤ C.b := by exact_mod_cast b2
      rw [abs_le, ← neg_div]
      exact ⟨(div_le_div_of_nonneg_right (by linarith only [b2']) hs.le).trans hz1,
        hz2.trans (div_le_div_of_nonneg_right b1' hs.le)⟩
    have hzo : |z| ≤ 1 := hz.trans (by rw [div_le_one hs]; exact_mod_cast hb)
    have k1 := dev_ok (P := P) (σ := σ) hzo L C.S false (fun k => α (k + 1)) hL.2 (by rw [l1, l2])
    rw [l1] at k1
    have k2 := k1.trans (by exact_mod_cast hd : ((dev P σ false L C.S : ℕ) : ℝ) ≤ 2 ^ (P + 36))
    have k3 := hT z hz
    have ht' : (2 : ℝ) ^ σ * (C.b ^ N * 2 ^ C.s * M) * 2 ^ 64 ≤ 3 * en ^ (N + 1) := by exact_mod_cast ht
    have heR : (0 : ℝ) < en := by exact_mod_cast he
    have k4 : (2 : ℝ) ^ σ * (((C.b : ℝ) / 2 ^ C.s) ^ N / ((en : ℝ) / 2 ^ C.s) ^ (N + 1) * M) ≤ 3 / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) ht') (by positivity : (0 : ℝ) < en ^ (N + 1))
      rw [div_pow, div_pow, pow_succ (2 ^ C.s : ℝ) N]; field_simp
    have e1 : sm (fun k => (-1) ^ k * α k) (N + 1) z = α 0 - z * sm (fun k => (-1) ^ k * α (k + 1)) N z := by
      have : sm (fun k => (-1) ^ (k + 1) * α (k + 1)) N z = -sm (fun k => (-1) ^ k * α (k + 1)) N z := by
        rw [sm, sm, ← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
      rw [sm_succ, this]; ring
    rw [e1] at k3
    set w := sm (fun k => (-1) ^ k * α (k + 1)) N z
    have k5 : |2 ^ σ * -w - ev C.S z / 2 ^ 100| ≤ 1 / 2 ^ 64 := by
      have e2 : 2 ^ (P + 100) * (2 ^ σ * (sgn false * w)) - 2 ^ P * ev C.S z =
          2 ^ (P + 100) * (2 ^ σ * -w - ev C.S z / 2 ^ 100) := by
        rw [pow_add 2 P, show sgn false = -1 from rfl]; field_simp
      rw [e2, abs_mul, abs_of_pos (by positivity)] at k2
      refine le_of_mul_le_mul_left (k2.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ (P + 100))
      rw [pow_add 2 P, pow_add 2 P]; norm_num; ring
    rw [← h0, show 2 ^ σ * F (c + z) - 2 ^ σ * α 0 - z * (ev C.S z / 2 ^ 100) = 2 ^ σ * (F (c + z) - (α 0 - z * w)) +
      z * (2 ^ σ * -w - ev C.S z / 2 ^ 100) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul z, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ σ)]
    have m1 := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 2 ^ σ)
    have m2 := mul_le_mul_of_nonneg_left k4 (abs_nonneg z)
    have m3 := mul_le_mul_of_nonneg_left k5 (abs_nonneg z)
    linarith only [m1, m2, m3]

/-- The check of a row of `2^σ·e^(-x)·I_n(x)/x^n` about `a/2^j`. -/
def tayIOK (P σ N Ne Ns g n j a en : ℕ) (C : RowC) : Bool :=
  momOK Ns g a (2 ^ j) && decide (C.s = j + (C.s - j)) && decide (C.b + en ≤ a * 2 ^ (C.s - j) + 2 ^ C.s) &&
    coefOK P σ N en 8 (momI P (N + 1) Ne Ns g n a (2 ^ j)) C

theorem tayI {σ N Ne Ns g n j a en : ℕ} {C : RowC} (h : tayIOK P σ N Ne Ns g n j a en C = true) :
    Tay (fun x => 2 ^ σ * lapI n 0 x) ((a : ℝ) / 2 ^ j) C := by
  simp only [tayIOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have hm := momI_ok (P := P) (N := N + 1) (Ne := Ne) (n := n) h1
  push_cast at hm
  have he : 0 < en := by
    unfold coefOK at h4; split at h4
    · exact absurd h4 Bool.false_ne_true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact h4.1.1.1.1.2
  refine coef_tay (F := lapI n 0) hm h4 (by simp) fun z hz => ?_
  have h3' : (C.b : ℝ) + en ≤ a * 2 ^ (C.s - j) + 2 ^ C.s := by exact_mod_cast h3
  refine lapI_taylor n (div_pos (by exact_mod_cast he) hs) hz ?_ N
  have e : (a : ℝ) / 2 ^ j = a * 2 ^ (C.s - j) / 2 ^ C.s := by
    conv_rhs => rw [h2, pow_add, Nat.add_sub_cancel_left]
    field_simp
  rw [e, ← sub_div, ← sub_div, le_div_iff₀ hs]
  linarith only [h3']

/-- The check of a row of `2^σ·e^x·K_n(x)` about `a/2^j`. -/
def tayKOK (P σ N Ne Ns Nl g e n j a en : ℕ) (G₀ : B) (C : RowC) : Bool :=
  BesselK.momOK Ns g e j a && decide (n ≤ 2) && decide (C.s = j + (C.s - j)) &&
    decide (8 * (C.b + en) + 2 ^ C.s ≤ 8 * (a * 2 ^ (C.s - j))) &&
    coefOK P σ N en 256 (BesselK.ordK n 0 (BesselK.momK P (N + 3) Ne Ns Nl g e j G₀ a)) C

theorem tayK {σ N Ne Ns Nl g e n j a en : ℕ} {G₀ : B} (hG : In P G₀ BesselK.gK) {C : RowC}
    (h : tayKOK P σ N Ne Ns Nl g e n j a en G₀ C = true) :
    Tay (fun x => 2 ^ σ * BesselK.lapK n 0 x) ((a : ℝ) / 2 ^ j) C := by
  simp only [tayKOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hn⟩, h2⟩, h3⟩, h4⟩ := h
  have ha : 0 < a := by
    simp only [BesselK.momOK, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact (Nat.two_pow_pos e).trans_le h1.1.1.1.1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : (0 : ℝ) < 2 ^ C.s := by positivity
  have hm := BesselK.momK_ok (P := P) (N := N + 3) (Ne := Ne) (Nl := Nl) hG h1
  push_cast at hm
  have hm := BesselK.ordK_ok hn (by positivity : 0 < (a : ℝ) / 2 ^ j) _ 0 (hm.congr fun i => by rw [zero_add])
  have he : 0 < en := by
    unfold coefOK at h4; split at h4
    · exact absurd h4 Bool.false_ne_true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact h4.1.1.1.1.2
  refine coef_tay (F := BesselK.lapK n 0) (hm.congr fun i => by rw [zero_add]) h4 (by simp) fun z hz => ?_
  have h3' : 8 * ((C.b : ℝ) + en) + 2 ^ C.s ≤ 8 * (a * 2 ^ (C.s - j)) := by exact_mod_cast h3
  refine BesselK.lapK_taylor hn (div_pos (by exact_mod_cast he) hs) hz ?_ N
  have e : (a : ℝ) / 2 ^ j = a * 2 ^ (C.s - j) / 2 ^ C.s := by
    conv_rhs => rw [h2, pow_add, Nat.add_sub_cancel_left]
    field_simp
  rw [e, ← sub_div, ← sub_div, le_div_iff₀ hs]
  linarith only [h3']

end Mathri.Special.BesselI.F64
