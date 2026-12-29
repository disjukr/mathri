/-
The polynomials of `Mathri.Special.BesselJV.BaseData`: `cosP`, `sinP` within `2^-50·s`, `2^-53·s` of `cos(πs/2)`, `sin(πs/2)` (`cosP_near`, `sinP_near`), and
the tables `gamP`, `gamM` of `i!/Γ(±s/2+i+1)` within `2^-48·(2i+1)·s` (`gamP_near`, `gamM_near`). The row `i = 0` of `gamP` is compared with the
polynomial of `Mathri.Special.GammaInc.SC.norm`, the one of `gamM` follows by `Γ(1+a)·Γ(1-a) = πa/sin(πa)`.
-/
module

public import Mathri.Special.BesselJV.SmallChk
public import Mathri.Special.BesselJV.BaseData
import Mathri.Special.BesselJV.BaseCertP
import Mathri.Special.BesselJV.BaseCertM
import Mathri.Special.BesselV.Dv
import Mathri.Special.GammaInc.Cheb
import Mathri.Special.GammaInc.SmallC
import Mathri.Special.GammaInc.SmallPQ
import Mathri.Special.GammaInc.F64.Cert.Small
import Mathri.Real.CosTaylor
import Mathri.Real.SinTaylor
import Mathri.Real.PiBounds
import Mathri.Real.GammaBounds
import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Finset Mathri.Special.BesselN Mathri.Special.BesselV Mathri.Real FloatLib.Numerics.Enclosure

private theorem dn {q : ℚ} {n : ℕ} (h : q ≤ 1 / 2 ^ n) : (q : ℝ) ≤ 1 / 2 ^ n := by
  have := (Rat.cast_le (K := ℝ)).2 h
  push_cast at this; exact this

/-! ## Coefficients with powers of `π` -/

private def one (q : ℚ) (i : ℕ) (c : ℤ) : ℚ := max |c / 2 ^ SD - q * piLo270 ^ i| |c / 2 ^ SD - q * piHi270 ^ i|

private def ppE (q : ℕ → ℚ) : ℕ → List ℤ → ℚ
  | _, [] => 0
  | i, c :: p => one (q i) i c + ppE q (i + 1) p

private theorem one_le (q : ℚ) (i : ℕ) (c : ℤ) : |(c : ℝ) / 2 ^ SD - q * Real.pi ^ i| ≤ one q i c := by
  have l0 : (0 : ℝ) ≤ piLo270 := by exact_mod_cast (by unfold piLo270; positivity : (0 : ℚ) ≤ piLo270)
  have a := pow_le_pow_left₀ l0 piLo270_lt.le i
  have b := pow_le_pow_left₀ Real.pi_pos.le lt_piHi270.le i
  rw [one]; push_cast
  rcases le_total (0 : ℝ) q with h | h
  · have a := mul_le_mul_of_nonneg_left a h
    have b := mul_le_mul_of_nonneg_left b h
    rw [abs_le]; constructor
    · linarith only [b, neg_abs_le ((c : ℝ) / 2 ^ SD - q * piHi270 ^ i), le_max_right |(c : ℝ) / 2 ^ SD - q * piLo270 ^ i| |(c : ℝ) / 2 ^ SD - q * piHi270 ^ i|]
    · linarith only [a, le_abs_self ((c : ℝ) / 2 ^ SD - q * piLo270 ^ i), le_max_left |(c : ℝ) / 2 ^ SD - q * piLo270 ^ i| |(c : ℝ) / 2 ^ SD - q * piHi270 ^ i|]
  · have a := mul_le_mul_of_nonpos_left a h
    have b := mul_le_mul_of_nonpos_left b h
    rw [abs_le]; constructor
    · linarith only [a, neg_abs_le ((c : ℝ) / 2 ^ SD - q * piLo270 ^ i), le_max_left |(c : ℝ) / 2 ^ SD - q * piLo270 ^ i| |(c : ℝ) / 2 ^ SD - q * piHi270 ^ i|]
    · linarith only [b, le_abs_self ((c : ℝ) / 2 ^ SD - q * piHi270 ^ i), le_max_right |(c : ℝ) / 2 ^ SD - q * piLo270 ^ i| |(c : ℝ) / 2 ^ SD - q * piHi270 ^ i|]

private theorem pp_le (q : ℕ → ℚ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ (p : List ℤ) (i : ℕ),
    |ev1 s p / 2 ^ SD - ∑ k ∈ range p.length, q (i + k) * Real.pi ^ (i + k) * s ^ k| ≤ ppE q i p
  | [], i => by simp [ev1, ppE]
  | c :: p, i => by
    have ih := pp_le q h0 h1 p (i + 1)
    rw [List.length_cons, sum_range_succ', ev1, ppE]
    have e : (c + s * ev1 s p) / 2 ^ SD - (∑ k ∈ range p.length, q (i + (k + 1)) * Real.pi ^ (i + (k + 1)) * s ^ (k + 1) + q (i + 0) * Real.pi ^ (i + 0) * s ^ 0) =
        (c / 2 ^ SD - q i * Real.pi ^ i) + s * (ev1 s p / 2 ^ SD - ∑ k ∈ range p.length, q (i + 1 + k) * Real.pi ^ (i + 1 + k) * s ^ k) := by
      rw [mul_sub, mul_sum, add_zero, pow_zero, mul_one,
        sum_congr rfl (g := fun k => s * (q (i + 1 + k) * Real.pi ^ (i + 1 + k) * s ^ k)) fun k _ => by rw [show i + (k + 1) = i + 1 + k by ring, pow_succ s]; ring]
      ring
    rw [e]; push_cast
    refine (abs_add_le _ _).trans (add_le_add (one_le _ _ _) ?_)
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ih

/-- With an exact first coefficient the error is a multiple of `s`. -/
private theorem pp0 (q : ℕ → ℚ) {c : ℤ} {p : List ℤ} (h : (c : ℚ) = q 0 * 2 ^ SD) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |ev1 s (c :: p) / 2 ^ SD - ∑ k ∈ range (p.length + 1), q k * (Real.pi * s) ^ k| ≤ ppE q 1 p * s := by
  have ih := pp_le q h0 h1 p 1
  have h' : (c : ℝ) = q 0 * 2 ^ SD := by exact_mod_cast h
  have e : ev1 s (c :: p) / 2 ^ SD - ∑ k ∈ range (p.length + 1), q k * (Real.pi * s) ^ k =
      s * (ev1 s p / 2 ^ SD - ∑ k ∈ range p.length, q (1 + k) * Real.pi ^ (1 + k) * s ^ k) := by
    rw [sum_range_succ', mul_sub, mul_sum, pow_zero, mul_one, ev1, h',
      sum_congr rfl (g := fun k => s * (q (1 + k) * Real.pi ^ (1 + k) * s ^ k)) fun k _ => by rw [mul_pow, add_comm k 1, pow_add s, pow_one]; ring]
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul_of_nonneg_right ih h0

private def qc (i : ℕ) : ℚ := cosCoefficient i / (2 ^ i * i.factorial)
private def qs (i : ℕ) : ℚ := sinCoefficient i / (2 ^ i * i.factorial)
private def qq (i : ℕ) : ℚ := sinCoefficient (i + 1) / (2 ^ i * (i + 1).factorial)

private theorem rem_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |Real.pi * (s / 2)| ^ 26 / (26 : ℕ).factorial ≤ 1 / 2 ^ 70 * s := by
  have p : Real.pi * (s / 2) ≤ 8 / 5 * s := by nlinarith only [Real.pi_lt_d2, h0]
  rw [abs_of_nonneg (by have := Real.pi_pos; positivity), div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (by have := Real.pi_pos; positivity) p 26).trans ?_
  rw [mul_pow, pow_succ s]
  have := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n := 25)) h0
  have t := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (8 / 5) ^ 26)
  refine t.trans ?_
  rw [one_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial]) h0

private theorem join {a b c e r s : ℝ} (h1 : |a - b| ≤ e * s) (h2 : |c - b| ≤ r * s) : |a - c| ≤ (e + r) * s := by
  have h := abs_sub_le a b c
  rw [abs_sub_comm b c] at h
  linarith only [h, h1, h2]

private theorem cosT_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |ev1 s cosT / 2 ^ SD - Real.cos (Real.pi * (s / 2))| ≤ 1 / 2 ^ 68 * s := by
  have a := pp0 qc (c := 4722366482869645213696) (p := cosT.tail) (by decide +kernel) h0 h1
  have b := (abs_cos_sub_taylor_le (Real.pi * (s / 2)) 25).trans (rem_le h0 h1)
  have e : ∑ i ∈ range (25 + 1), iteratedDeriv i Real.cos 0 * (Real.pi * (s / 2)) ^ i / (i.factorial : ℝ) = ∑ k ∈ range (cosT.tail.length + 1), qc k * (Real.pi * s) ^ k := by
    refine sum_congr rfl fun k _ => ?_
    rw [← cast_cosCoefficient, qc, show Real.pi * (s / 2) = Real.pi * s / 2 by ring, div_pow]; push_cast; field_simp
  rw [e] at b
  have c := dn (n := 69) (by decide +kernel : ppE qc 1 cosT.tail ≤ 1 / 2 ^ 69)
  refine (join a b).trans (mul_le_mul_of_nonneg_right ?_ h0)
  norm_num at c ⊢; linarith only [c]

private theorem sinT_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |ev1 s sinT / 2 ^ SD - Real.sin (Real.pi * (s / 2))| ≤ 1 / 2 ^ 68 * s := by
  have a := pp0 qs (c := 0) (p := sinT.tail) (by decide +kernel) h0 h1
  have b := (abs_sin_sub_taylor_le (Real.pi * (s / 2)) 25).trans (rem_le h0 h1)
  have e : ∑ i ∈ range (25 + 1), iteratedDeriv i Real.sin 0 * (Real.pi * (s / 2)) ^ i / (i.factorial : ℝ) = ∑ k ∈ range (sinT.tail.length + 1), qs k * (Real.pi * s) ^ k := by
    refine sum_congr rfl fun k _ => ?_
    rw [← cast_sinCoefficient, qs, show Real.pi * (s / 2) = Real.pi * s / 2 by ring, div_pow]; push_cast; field_simp
  rw [e] at b
  have c := dn (n := 69) (by decide +kernel : ppE qs 1 sinT.tail ≤ 1 / 2 ^ 69)
  refine (join a b).trans (mul_le_mul_of_nonneg_right ?_ h0)
  norm_num at c ⊢; linarith only [c]

private theorem sinQ_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : |ev1 s sinQ / 2 ^ SD - Real.sin (Real.pi * (s / 2)) / (Real.pi * (s / 2))| ≤ 1 / 2 ^ 67 * s := by
  have a := pp0 qq (c := 4722366482869645213696) (p := sinQ.tail) (by decide +kernel) h0.le h1
  set x := Real.pi * (s / 2) with hx
  have x0 : 0 < x := by rw [hx]; have := Real.pi_pos; positivity
  have b := abs_sin_sub_taylor_le x 26
  rw [sum_range_succ', pow_zero, iteratedDeriv_zero, Real.sin_zero, zero_mul, zero_div, add_zero] at b
  have b : |Real.sin x / x - ∑ k ∈ range (sinQ.tail.length + 1), qq k * (Real.pi * s) ^ k| ≤ 1 / 2 ^ 69 * s := by
    have e : Real.sin x / x - ∑ k ∈ range (sinQ.tail.length + 1), qq k * (Real.pi * s) ^ k =
        (Real.sin x - ∑ i ∈ range 26, iteratedDeriv (i + 1) Real.sin 0 * x ^ (i + 1) / ((i + 1).factorial : ℝ)) / x := by
      rw [sub_div, sum_div]; congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← cast_sinCoefficient, qq, show Real.pi * s = 2 * x by rw [hx]; ring, mul_pow]; push_cast; field_simp; ring
    rw [e, abs_div, abs_of_pos x0, div_le_iff₀ x0]
    refine b.trans ?_
    have r := rem_le h0.le h1
    rw [← hx, abs_of_pos x0] at r
    rw [abs_of_pos x0, show 26 + 1 = 27 by norm_num, pow_succ, Nat.factorial_succ]; push_cast
    rw [show x ^ 26 * x / (27 * (26 : ℕ).factorial) = x ^ 26 / (26 : ℕ).factorial * x * (1 / 27) by ring]
    have m := mul_le_mul_of_nonneg_right r x0.le
    have p : 0 ≤ 1 / 2 ^ 70 * s * x := by positivity
    norm_num at m p ⊢; linarith only [m, p]
  have c := dn (n := 69) (by decide +kernel : ppE qq 1 sinQ.tail ≤ 1 / 2 ^ 69)
  refine (join a b).trans (mul_le_mul_of_nonneg_right ?_ h0.le)
  norm_num at c ⊢; linarith only [c]

private theorem econ {s g : ℝ} {p t : List ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {n : ℕ} (hn : 4 ≤ n) (h : bz (2 ^ n) (ax 1 p (ax (-1) t [])) = true)
    (b : |ev1 s t / 2 ^ SD - g| ≤ 1 / 2 ^ 68 * s) : |ev1 s p / 2 ^ SD - g| ≤ 2 ^ n / 2 ^ 71 * s := by
  have a := bz_spec h h0 h1
  rw [ax_ev, ax_ev, ev1] at a
  have a' : |ev1 s p / 2 ^ SD - ev1 s t / 2 ^ SD| ≤ 2 ^ n / 2 ^ 72 * s := by
    rw [show ev1 s p / 2 ^ SD - ev1 s t / 2 ^ SD = (((1 : ℤ) : ℝ) * ev1 s p + (((-1 : ℤ) : ℝ) * ev1 s t + 0)) / 2 ^ SD by push_cast; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ SD), div_le_iff₀ (by positivity)]
    refine a.trans (le_of_eq ?_); rw [SD]; push_cast; ring
  have c := abs_sub_le (ev1 s p / 2 ^ SD) (ev1 s t / 2 ^ SD) g
  have q := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) h0
  norm_num at a' b c q ⊢; linarith only [a', b, c, q]

theorem cosP_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |ev1 s cosP / 2 ^ SD - Real.cos (Real.pi * (s / 2))| ≤ 1 / 2 ^ 50 * s :=
  (econ h0 h1 (by norm_num) (n := 21) (by decide +kernel) (cosT_near h0 h1)).trans (le_of_eq (by norm_num))

theorem sinP_near {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |ev1 s sinP / 2 ^ SD - Real.sin (Real.pi * (s / 2))| ≤ 1 / 2 ^ 53 * s :=
  (econ h0 h1 (by norm_num) (n := 18) (by decide +kernel) (sinT_near h0 h1)).trans (le_of_eq (by norm_num))

/-! ## `1/Γ(1 ± s/2)` -/

/-- A row of `Mathri.Special.GammaInc` in `t = 2s - 2`, in powers of `s`. -/
private def toS : List ℤ → List ℤ
  | [] => []
  | a :: p => ax (-2) (toS p) (a :: ax 2 (toS p) [])

private theorem toS_ev (s : ℝ) : ∀ p : List ℤ, ev1 s (toS p) = GammaInc.Cheb.rv p (2 * s - 2)
  | [] => rfl
  | a :: p => by rw [toS, ax_ev, ev1, ax_ev, ev1, toS_ev s p, GammaInc.Cheb.rv]; push_cast; ring

private theorem p0_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : |ev1 s gamP0 / 2 ^ SD - gh 0 (s / 2)| ≤ 1 / 2 ^ 58 * s := by
  have a := bz_spec (r := 1 * 2 ^ 20) (p := ax (2 ^ 16) gamP0 (ax (-1) (toS (GammaInc.cR GammaInc.F64.Small.sc.h)) [])) (by decide +kernel) h0.le h1
  rw [ax_ev, ax_ev, toS_ev, GammaInc.SC.c_eq, ev1] at a
  have n := GammaInc.SC.norm GammaInc.F64.Small.sc_ok (t := 2 * s - 2) (by linarith only [h0]) (by linarith only [h1])
  rw [show (2 + (2 * s - 2)) / 4 = s / 2 by ring] at n
  have g := Mathri.Real.gamma_ge_half (y := s / 2 + 1) (by linarith only [h0])
  set c := GammaInc.F64.Small.sc.c (2 * s - 2)
  set G := Real.Gamma (s / 2 + 1) with hG
  have G0 : 0 < G := by linarith only [g]
  have e : gh 0 (s / 2) = 1 / G := by rw [gh, Nat.factorial_zero, hG]; push_cast; rw [add_zero, one_mul, one_div]
  have b : |c - 1 / G| ≤ 4 / 3 * (1 / 2 ^ 60) * s := by
    rw [show c - 1 / G = (c * G - 1) / G by field_simp, abs_div, abs_of_pos G0, div_le_iff₀ G0]
    refine n.trans ?_
    have := mul_le_mul_of_nonneg_left g h0.le
    norm_num at this ⊢; linarith only [this]
  rw [e]
  have a' : |ev1 s gamP0 / 2 ^ SD - c| ≤ 1 / 2 ^ 68 * s := by
    rw [show ev1 s gamP0 / 2 ^ SD - c = (((2 ^ 16 : ℤ) : ℝ) * ev1 s gamP0 + (((-1 : ℤ) : ℝ) * (2 ^ 88 * c) + 0)) / 2 ^ 88 by rw [SD]; push_cast; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 88), div_le_iff₀ (by positivity)]
    refine a.trans (le_of_eq ?_); push_cast; ring
  have t := abs_sub_le (ev1 s gamP0 / 2 ^ SD) c (1 / G)
  norm_num at t a' b ⊢; linarith only [t, a', b, h0]

private theorem m0_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : |ev1 s gamM0 / 2 ^ SD - gh 0 (-(s / 2))| ≤ 1 / 2 ^ 50 * s := by
  have hp := Real.pi_pos
  have a := bz_spec (r := 2 ^ 80) (p := ax 1 (mul1 gamM0 gamP0) (ax (-2 ^ 72) sinQ [])) (by decide +kernel) h0.le h1
  rw [ax_ev, ax_ev, mul1_ev, ev1] at a
  have b := bz_spec (r := 2 ^ 72) (p := ax 1 gamM0 [-2 ^ 72]) (by decide +kernel) h0.le h1
  rw [ax_ev, ev1, ev1] at b
  have q := sinQ_near h0 h1
  have p := p0_near h0 h1
  have r := Real.Gamma_mul_Gamma_one_sub (s / 2)
  have G1 := Mathri.Real.gamma_le_one (y := s / 2 + 1) (by linarith only [h0]) (by linarith only [h1])
  have G0 : 0 < Real.Gamma (s / 2 + 1) := Real.Gamma_pos_of_pos (by linarith only [h0])
  have F0 : 0 < Real.Gamma (1 - s / 2) := Real.Gamma_pos_of_pos (by linarith only [h1])
  have S0 : 0 < Real.sin (Real.pi * (s / 2)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith only [hp, h1])
  have rec1 : Real.Gamma (s / 2 + 1) = s / 2 * Real.Gamma (s / 2) := Real.Gamma_add_one (by positivity)
  set G := Real.Gamma (s / 2 + 1)
  set F := Real.Gamma (1 - s / 2) with hF
  set S := Real.sin (Real.pi * (s / 2))
  have e : gh 0 (s / 2) = 1 / G := by rw [gh, Nat.factorial_zero]; push_cast; rw [add_zero, one_mul, one_div]
  have e' : gh 0 (-(s / 2)) = 1 / F := by
    rw [gh, Nat.factorial_zero, hF, show (1 : ℝ) - s / 2 = -(s / 2) + (0 : ℕ) + 1 by push_cast; ring]; push_cast; rw [one_mul, one_div]
  have k : G * F * S = Real.pi * (s / 2) := by
    rw [rec1, mul_assoc (s / 2), r]; field_simp
  have k' : S / (Real.pi * (s / 2)) = 1 / G * (1 / F) := by rw [← k]; field_simp
  rw [e] at p; rw [e']; rw [k'] at q
  set M := ev1 s gamM0 / 2 ^ SD with hM
  set P := ev1 s gamP0 / 2 ^ SD with hP
  set Q := ev1 s sinQ / 2 ^ SD with hQ
  have a' : |M * P - Q| ≤ 1 / 2 ^ 64 * s := by
    rw [show M * P - Q = (((1 : ℤ) : ℝ) * (ev1 s gamM0 * ev1 s gamP0) + (((-2 ^ 72 : ℤ) : ℝ) * ev1 s sinQ + 0)) / 2 ^ 144 by
        rw [hM, hP, hQ, SD]; push_cast; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 144), div_le_iff₀ (by positivity)]
    refine a.trans (le_of_eq ?_); push_cast; ring
  have b' : |M| ≤ 2 := by
    rw [hM, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ SD), div_le_iff₀ (by positivity), SD]
    push_cast at b
    have := abs_le.1 b
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h1]
  have m := mul_le_mul b' p (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at m
  have t : |M * (1 / G) - 1 / G * (1 / F)| ≤ 1 / 2 ^ 50 * s := by
    have t1 := abs_le.1 m; have t2 := abs_le.1 a'; have t3 := abs_le.1 q
    rw [abs_le]; constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, h0]
  rw [show M * (1 / G) - 1 / G * (1 / F) = (M - 1 / F) / G by field_simp, abs_div, abs_of_pos G0, div_le_iff₀ G0] at t
  exact t.trans (mul_le_of_le_one_right (by positivity) G1)

private theorem small {s : ℝ} (h0 : 0 < s) : 1 / 2 ^ 58 * s ≤ ((2 ^ 24 : ℕ) : ℝ) / 2 ^ SD * (2 * (0 : ℕ) + 1) * s ∧
    1 / 2 ^ 50 * s ≤ ((2 ^ 24 : ℕ) : ℝ) / 2 ^ SD * (2 * (0 : ℕ) + 1) * s := by
  rw [SD]; constructor <;> exact mul_le_mul_of_nonneg_right (by norm_num) h0.le

theorem gamP_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {i : ℕ} {p : List ℤ} (h : gamP[i]? = some p) :
    |ev1 s p / 2 ^ SD - gh i (s / 2)| ≤ 1 / 2 ^ 48 * (2 * i + 1) * s ∧ |ev1 s p / 2 ^ SD| ≤ 8 := by
  have := gamOK_spec (by norm_num) h0.le h1 gamP 0 gamP_ok (fun p hp => by
    obtain rfl : gamP0 = p := by simpa [gamP] using hp
    rw [Int.cast_one, one_mul]; exact (p0_near h0 h1).trans (small h0).1) i p h
  rw [zero_add, Int.cast_one, one_mul, SD] at this
  rw [SD]; norm_num at this ⊢; exact this

theorem gamM_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {i : ℕ} {p : List ℤ} (h : gamM[i]? = some p) :
    |ev1 s p / 2 ^ SD - gh i (-(s / 2))| ≤ 1 / 2 ^ 48 * (2 * i + 1) * s ∧ |ev1 s p / 2 ^ SD| ≤ 8 := by
  have e : ((-1 : ℤ) : ℝ) * s / 2 = -(s / 2) := by push_cast; ring
  have := gamOK_spec (σ := -1) (by norm_num) h0.le h1 gamM 0 gamM_ok (fun p hp => by
    obtain rfl : gamM0 = p := by simpa [gamM] using hp
    rw [e]; exact (m0_near h0 h1).trans (small h0).2) i p h
  rw [zero_add, e, SD] at this
  rw [SD]; norm_num at this ⊢; exact this

private theorem one_of {s g : ℝ} {p : List ℤ} (h0 : 0 < s) (h1 : s ≤ 1) (h : bz (3 * 2 ^ 70) (ax 1 p [-2 ^ SD]) = true)
    (b : |ev1 s p / 2 ^ SD - g| ≤ 1 / 2 ^ 48 * (2 * (0 : ℕ) + 1) * s) : |1 - g| ≤ s := by
  have a := bz_spec h h0.le h1
  rw [ax_ev, ev1, ev1] at a
  have a' : |ev1 s p / 2 ^ SD - 1| ≤ 3 / 4 * s := by
    rw [show ev1 s p / 2 ^ SD - 1 = (((1 : ℤ) : ℝ) * ev1 s p + (((-2 ^ SD : ℤ) : ℝ) + s * 0)) / 2 ^ SD by push_cast; field_simp; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ SD), div_le_iff₀ (by positivity)]
    refine a.trans (le_of_eq ?_); rw [SD]; push_cast; ring
  have a' := abs_le.1 a'; have b := abs_le.1 b
  rw [Nat.cast_zero] at b
  norm_num at b
  rw [abs_le]; constructor <;> linarith only [a'.1, a'.2, b.1, b.2, h0]

theorem gh0_pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : |1 - gh 0 (s / 2)| ≤ s :=
  one_of h0 h1 (p := gamP0) (by decide +kernel) (gamP_near h0 h1 (i := 0) rfl).1

theorem gh0_neg {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : |1 - gh 0 (-(s / 2))| ≤ s :=
  one_of h0 h1 (p := gamM0) (by decide +kernel) (gamM_near h0 h1 (i := 0) rfl).1

end Mathri.Special.BesselJV
