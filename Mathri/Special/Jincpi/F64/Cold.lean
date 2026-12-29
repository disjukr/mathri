/-
The cold path of the binary64 `jincpi`, next to a zero: `πx` is still exact in turns, and the phase is a pair. From `2^51` on, and
below 16, no number is that near to a zero (`redJ_range`).
-/
module

public import Mathri.Special.Jincpi.F64.FarJ
public import Mathri.Special.Jincpi.F64.Near
public import Mathri.Special.BesselJ.F64.ColdX
public import Mathri.Special.BesselJ.F64.ColdData
import Mathri.Special.Jincpi.F64.Cert.Near
import Mathri.Special.BesselJ.F64.ColdZ
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Mathri.Special.RiemannZeta Mathri.Poly

set_option exponentiation.threshold 3000

/-- The pair of `8/x`. -/
def yJ (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  (d64 0x3ff0000000000000 / bF (wd x) * pF 3 (kW (wd x)), d64 0x3ff0000000000000 / bF (wd x) * pF 3 (kW (wd x)) *
    rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000))

/-- `jincpi x` next to a zero. -/
def coldJ (b : Bool) (x : Binary64) : Binary64 := ampJ b x (coldC b ColdData.cJ (redJ x) (yJ b x))

theorem yJ_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 255 / 16 ≤ val x) :
    Fin64 (yJ b x).1 ∧ Fin64 (yJ b x).2 ∧ |val (yJ b x).2| ≤ 8 / val x * (38 / 2 ^ 58) + 1 / 2 ^ 300 ∧
      |val (yJ b x).1 + val (yJ b x).2 - 8 / val x| ≤ 8 / val x * (1 / 2 ^ 104) + 1 / 2 ^ 300 := by
  have x0 : 0 < val x := by linarith only [hx]
  have t0 : 0 < 8 / val x := by positivity
  have t1 : 8 / val x ≤ 8 / 11 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  obtain ⟨k, hk5, eK, fB, vB, B1, B4, fy, ey', -, -, fY, vY', r9⟩ := baseJ b fx hx
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [show d64 0x3ff0000000000000 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl, v]; norm_num⟩
  have B0 : 0 < val (bF (wd x)) := by linarith only [B1]
  have hr : |1 - val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x))| ≤ 9 / 16 / 2 ^ 52 := by rw [abs_sub_comm]; exact r9
  obtain ⟨fe, ee⟩ := rsE_near b fB fy f1 v1 (by rw [abs_of_pos B0]; exact B4.le) (by
    have r0 : 1 / val (bF (wd x)) ≤ 1 := by rw [div_le_one B0]; exact B1
    have := abs_le_of_sub ey'
    rw [abs_of_pos (by positivity : 0 < 1 / val (bF (wd x)))] at this
    linarith only [this, r0]) hr
  exact ⟨fY, yP_spec fY fe t0 t1 (r := 1 - val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x))) (by rw [vY']; ring) hr ee⟩

/-! ## The phase -/

/-- The phase. -/
noncomputable def phaseC (x : ℝ) : ℝ := 8 / x * hornR ColdData.cJ (8 / x * (8 / x))

theorem phaseC_eq (x : ℝ) : phaseC x = 8 / x * (ev Cert.Asy.qC (8 / x * (8 / x)) / 2 ^ 174) := by
  have p := (wordsOK_spec ColdData.hJ_ok).2.1 (8 / x * (8 / x))
  have q := (wordsOK_spec ColdData.lJ_ok).2.1 (8 / x * (8 / x))
  unfold phaseC
  rw [hornR_eq]
  generalize 8 / x = t at *
  congr 1
  simp only [ColdData.hJZ, ColdData.lJZ, Cert.Asy.qC, ev] at p q ⊢
  push_cast at p q ⊢
  linear_combination (1 / 2 ^ 119) * p + (1 / 2 ^ 174) * q

private theorem u256 : ((294862133968907607607344393543036698429191861310990746820913055783097732109702 : ℤ) : ℝ) ≤ 8 / Real.pi * 2 ^ 256 ∧ 8 / Real.pi * 2 ^ 256 ≤ ((294862133968907607607344393543036698429191861310990746820913055783097732109703 : ℤ) : ℝ) := by
  have a := Mathri.Real.piLo1300_lt
  have b := Mathri.Real.lt_piHi1300
  have h1 : ((294862133968907607607344393543036698429191861310990746820913055783097732109702 : ℤ) : ℚ) * Mathri.Real.piHi1300 ≤ 8 * 2 ^ 256 := by decide +kernel
  have h2 : 8 * 2 ^ 256 ≤ ((294862133968907607607344393543036698429191861310990746820913055783097732109703 : ℤ) : ℚ) * Mathri.Real.piLo1300 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos, div_le_iff₀ Real.pi_pos]
  push_cast at h1 h2 ⊢
  constructor
  · exact (mul_le_mul_of_nonneg_left b.le (by norm_num)).trans h1
  · exact h2.trans (mul_le_mul_of_nonneg_left a.le (by norm_num))

/-- The phase in turns. -/
theorem phase_turn {x : ℝ} (hx : 16 ≤ x) : |phaseC x / Real.pi - ph 174 Cert.Asy.pT x| ≤ 1 / 2 ^ 100 := by
  obtain ⟨c0, c1⟩ := u256
  have x0 : 0 < x := by linarith only [hx]
  have u1 : 1 / x ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hx
  have u0 : 0 < 1 / x := by positivity
  have t1 : (1 / x) ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ u0.le u1 2).trans (by norm_num)
  have s := cmpP_spec (by norm_num) (w := 64) (by norm_num) (by norm_num) (sq_nonneg (1 / x)) t1 Cert.Asy.cT (by norm_num) c0 c1
  rw [phaseC_eq, show 8 / x * (8 / x) = 64 * (1 / x) ^ 2 by ring, show 8 / x = 8 * (1 / x) by ring]
  unfold ph odd
  generalize 1 / x = u at *
  generalize ev Cert.Asy.qC _ = A at *
  generalize ev Cert.Asy.pT _ = B at *
  have s' : |8 / Real.pi * A - B| ≤ 129 / 128 := by
    refine le_of_mul_le_mul_right (s.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 256)
    push_cast; norm_num
  rw [show 8 * u * (A / 2 ^ 174) / Real.pi - u * B / 2 ^ 174 = u * (8 / Real.pi * A - B) / 2 ^ 174 by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 174), abs_mul, abs_of_pos u0]
  exact (div_le_div_of_nonneg_right (mul_le_mul u1 s' (abs_nonneg _) (by norm_num)) (by positivity)).trans (by norm_num)

/-- The sum of the coefficients. -/
private theorem horn_le {cs : List (ℕ × ℕ)} {Kh Kl a D : ℕ} {Ph Pl : List ℤ} (h : wordsOK Kh (cs.map Prod.fst) Ph = true)
    (l : wordsOK Kl (cs.map Prod.snd) Pl = true) (hh : l1 Ph * 2 ^ Kl * 2 ^ D + l1 Pl * 2 ^ Kh * 2 ^ D ≤ a * 2 ^ Kh * 2 ^ Kl) {t : ℝ} (ht : |t| ≤ 1) :
    |hornR cs t| ≤ a / 2 ^ D := by
  refine (hornR_abs ht).trans ?_
  have e := (wordsOK_spec h).2.2
  have f := (wordsOK_spec l).2.2
  have g : (l1 Ph : ℝ) * 2 ^ Kl * 2 ^ D + l1 Pl * 2 ^ Kh * 2 ^ D ≤ a * 2 ^ Kh * 2 ^ Kl := by exact_mod_cast hh
  rw [← e, ← f] at g
  have p : (0 : ℝ) < 2 ^ Kh := by positivity
  have q : (0 : ℝ) < 2 ^ Kl := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (mul_pos p q)
  linarith only [g]

theorem phase_le {x : ℝ} (hx : 255 / 16 ≤ x) : |phaseC x| ≤ 8 / x * ((15657 : ℕ) / 2 ^ 20) := by
  have x0 : 0 < x := by linarith only [hx]
  have t0 : 0 ≤ 8 / x := by positivity
  have t1 : 8 / x ≤ 1 := by rw [div_le_one x0]; linarith only [hx]
  unfold phaseC
  rw [abs_mul, abs_of_nonneg t0]
  exact mul_le_mul_of_nonneg_left (horn_le ColdData.hJ_ok ColdData.lJ_ok (by decide +kernel)
    (by rw [abs_of_nonneg (mul_nonneg t0 t0)]; exact (mul_le_mul t1 t1 t0 zero_le_one).trans_eq (one_mul 1))) t0

private theorem horn_tail {t : ℝ} (ht : |t| ≤ 1) : |hornR ColdData.cJ.tail t| ≤ 1 := by
  refine (horn_le (cs := ColdData.cJ.tail) (Ph := ColdData.hJZ.tail) (Pl := ColdData.lJZ.tail) (Kh := 119) (Kl := 174) (a := 1) (D := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ht).trans (by norm_num)

/-- The phase is not small. -/
theorem phase_ge {x : ℝ} (hx : 2 ^ 25 ≤ x) : 119 / 1000 / x ≤ |phaseC x| := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have t0 : 0 ≤ 8 / x := by positivity
  have t1 : 8 / x ≤ 1 / 2 ^ 22 := by rw [div_le_div_iff₀ x0 (by positivity)]; linarith only [hx]
  obtain ⟨-, v0⟩ := of_decodes (w := 0x3f8e8ec8a4aeacc4) (q := (0x1e8ec8a4aeacc4 / 2 ^ 59 : ℚ)) (by decide +kernel)
  obtain ⟨-, v1⟩ := of_decodes (w := 0xbbf041713f11440c) (q := (-0x1041713f11440c / 2 ^ 116 : ℚ)) (by decide +kernel)
  have e : phaseC x = 8 / x * (val (ExecFloat.Binary.ofNatBits 0x3f8e8ec8a4aeacc4 : Binary64) + val (ExecFloat.Binary.ofNatBits 0xbbf041713f11440c : Binary64) +
      8 / x * (8 / x) * hornR ColdData.cJ.tail (8 / x * (8 / x))) := rfl
  have tt : 8 / x * (8 / x) ≤ 1 / 2 ^ 44 := (mul_le_mul t1 t1 t0 (by positivity)).trans (by norm_num)
  have t3 := mul_nonneg t0 t0
  have h := horn_tail (t := 8 / x * (8 / x)) (by rw [abs_of_nonneg t3]; exact tt.trans (by norm_num))
  have m := mul_le_mul tt h (abs_nonneg _) (by positivity)
  rw [← abs_of_nonneg t3, ← abs_mul, abs_of_nonneg t3] at m
  have m := (abs_le.1 m).1
  rw [e, v0, v1, abs_mul, abs_of_nonneg t0, show 119 / 1000 / x = 8 / x * (119 / 8000) by ring]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) t0
  push_cast
  linarith only [m]

/-! ## Where the index is a multiple of 128 -/

theorem redJ_range {x : Binary64} (fx : Fin64 x) (hx : 255 / 16 ≤ val x) (hk : (redJ x).1.toNat % 128 = 0) : 16 ≤ val x ∧ val x ≤ 2 ^ 51 := by
  obtain ⟨k1, k2, k3, K, hK, eq⟩ := redJ_spec fx (by linarith only [hx])
  obtain ⟨v0, v1⟩ := chV_le k1 k2 k3
  obtain ⟨m, rfl⟩ : ∃ m, K = 128 * m := ⟨K / 128, by omega⟩
  push_cast at eq
  generalize chV (redJ x) = V at *
  constructor
  · by_contra h
    have h1 : (17 : ℝ) < m := by linarith only [hx, eq, v0, v1]
    have h2 : (m : ℝ) < 18 := by linarith only [not_le.1 h, eq, v0, v1]
    have h1 : 17 < m := by exact_mod_cast h1
    have h2 : m < 18 := by exact_mod_cast h2
    omega
  · by_contra h
    have h := (not_le.1 h).le
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 51 (by
      rw [abs_of_nonneg (by linarith only [hx]), show (2 : ℝ) ^ (51 : ℤ) = 2 ^ (51 : ℕ) from zpow_natCast 2 51]; exact h)
    rw [hn, show (2 : ℝ) ^ ((51 : ℤ) - 52) = 1 / 2 by norm_num] at eq
    have e : ((64 * n + 224 - 128 * m : ℤ) : ℝ) = V := by push_cast; linarith only [eq]
    rw [← e] at v0 v1
    have h1 : (-1 : ℝ) < ((64 * n + 224 - 128 * m : ℤ) : ℝ) := by linarith only [v0]
    have h2 : ((64 * n + 224 - 128 * m : ℤ) : ℝ) < 1 := by linarith only [v1]
    have h1 : -1 < 64 * n + 224 - 128 * m := by exact_mod_cast h1
    have h2 : 64 * n + 224 - 128 * m < 1 := by exact_mod_cast h2
    omega

theorem nearJ {x : Binary64} (fx : Fin64 x) (hx : 16 ≤ val x) (hx' : val x ≤ 2 ^ 51) : NearJ ColdData.cJ (5 * 2 ^ 198) (val x) (phaseC (val x)) := by
  have g := onGrid_val fx
  have p := phase_le (x := val x) (by linarith only [hx])
  rcases le_or_gt (val x) (2 ^ 25) with h | h
  · exact Cert.Near.low g hx h p (phase_turn hx)
  obtain ⟨e, e1, e2, h1, h2⟩ : ∃ e : ℕ, 25 ≤ e ∧ e ≤ 50 ∧ 2 ^ e ≤ val x ∧ val x ≤ 2 ^ (e + 1) := by
    obtain ⟨n, a, b⟩ := exists_nat_pow_near (one_le_pow₀ one_le_two |>.trans h.le) one_lt_two
    rcases eq_or_lt_of_le hx' with h3 | h3
    · exact ⟨50, by norm_num, le_rfl, by rw [h3]; norm_num, hx'⟩
    refine ⟨n, ?_, ?_, a, b.le⟩
    · have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h.trans b); omega
    · have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (a.trans_lt h3); omega
  have c := List.all_eq_true.1 Cert.Near.big (e - 25) (List.mem_range.2 (by omega))
  rw [show 25 + (e - 25) = e by omega] at c
  exact nearJ_big c e1 e2 g h1 h2 le_rfl p (phase_ge h.le)

private theorem e1C : ((1 / 2 ^ 67 : ℚ) : ℝ) ≤ 1 / 2 ^ 67 := by push_cast; exact le_rfl

/-- **The cold path.** -/
theorem coldJ_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 255 / 16 ≤ val x) (hk : (redJ x).1.toNat % 128 = 0) :
    Fin64 (coldJ b x) ∧ |val (coldJ b x) - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  obtain ⟨n1, n2⟩ := redJ_range fx hx hk
  obtain ⟨mX, mY, mF, H, hc, hT, hY, hF, hd⟩ := nearJ fx n1 n2
  obtain ⟨k1, k2, k3, K, hK, eq⟩ := redJ_spec fx (by linarith only [hx])
  obtain ⟨X0, X1⟩ := pi_ge hx
  have x0 : 0 < val x := by linarith only [hx]
  have hG := (asyD_spec Cert.Asy.okC le_rfl X0 X1).1
  have hv := conv_ph Cert.Asy.cC hx 174
  rw [← phaseC_eq] at hv
  have hG := formJ hx hv e1C (by norm_num) hG rfl
  obtain ⟨fY, fq, q1, q2⟩ := yJ_spec b fx hx
  obtain ⟨f1, v1⟩ := cvt_nat k1
  obtain ⟨f2, v2⟩ := cvt_nat (k2.trans (by norm_num))
  obtain ⟨f3, v3⟩ := cvt_nat (k3.trans (by norm_num))
  obtain ⟨g1, g2, g3, g4, g5⟩ := svP_spec f1 f2 f3 v1 v2 v3 k1 k2 k3 (V := chV (redJ x)) rfl
  obtain ⟨w1, w2, w3, w4, w5⟩ := coldC_spec b rfl g1 g2 hK hk (ε := 0) (θ := Real.pi * val x + 224 * Real.pi / 128) (by simp) g3 g4 g5
    (by linear_combination (-(Real.pi / 128)) * eq) hc (φ := phaseC (val x)) rfl fY fq (by positivity) q1 q2 hY hF (fun K hK => by
      obtain ⟨m, rfl⟩ : ∃ m, K = 128 * m := ⟨K / 128, by omega⟩
      refine (hd (m - 2)).trans_eq ?_
      congr 2; push_cast; ring) rfl (W' := coldC b ColdData.cJ (redJ x) (yJ b x)) rfl
  rw [show Real.pi * val x + 224 * Real.pi / 128 + phaseC (val x) = Real.pi * val x + phaseC (val x) + 224 * Real.pi / 128 by ring] at w3 w4 w5
  have S1 := Real.abs_sin_le_one (Real.pi * val x + phaseC (val x) + 224 * Real.pi / 128)
  generalize Real.sin (Real.pi * val x + phaseC (val x) + 224 * Real.pi / 128) = S at *
  have hT' : (5 * 2 ^ 198 : ℝ) ≤ 2 * |S| * 2 ^ 256 := le_trans (by exact_mod_cast hT) w5
  have sS : 5 / 2 ^ 59 ≤ |S| := by
    have := mul_le_mul_of_nonneg_right hT' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 257)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · norm_num
    · ring
  unfold coldJ
  refine ampJ_spec b fx hx (δ := 39 / 2 ^ 60) (ρ := 5 / 2 ^ 61) w1 w2 (le_trans (by norm_num) sS) S1 w3 (by linarith only [w4, abs_nonneg S])
    (by norm_num) (by norm_num) (by norm_num) (hG.trans ?_)
  have q0 : 0 < CJ / (val x * √(val x)) := div_pos (by linarith only [CJ_mem.1]) (mul_pos x0 (Real.sqrt_pos.2 x0))
  have β := (betaJ_mem (t := 8 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])).1
  rw [show 5 / 2 ^ 61 * (CJ / (val x * √(val x)) * betaJ (8 / val x) * |S|) = CJ / (val x * √(val x)) * (5 / 2 ^ 61 * (betaJ (8 / val x) * |S|)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ q0.le
  have m := mul_le_mul_of_nonneg_right β (abs_nonneg S)
  push_cast
  linarith only [m, sS]

end Mathri.Special.Jincpi.F64
