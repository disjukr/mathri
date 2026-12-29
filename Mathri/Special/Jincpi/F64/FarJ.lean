/-
The far path of the binary64 `jincpi` next to no zero (`farJ_spec`): `πx` reduced exactly in turns, the phase and the modulus in
`8/x`; the asymptotic form of `J_1(πx)` with the constants of the program (`formJ`).
-/
module

public import Mathri.Special.Jincpi.F64.FarB
public import Mathri.Special.Jincpi.F64.PiCmp
public import Mathri.Special.Jincpi.F64.PiRed
public import Mathri.Special.Jincpi.Spec
public import Mathri.Special.BesselJ.F64.PhInt
public import Mathri.Special.BesselJ.F64.FarX
public import Mathri.Special.BesselJ.Asym64
public import Mathri.Sin.F64.NoFma.PHF
public import Mathri.Special.Jincpi.F64.Cert.Asy
import Mathri.Sin.F64.NoFma.PHR
import Mathri.Real.PiBounds
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64
open Mathri.Special.RiemannZeta Mathri.Poly

set_option exponentiation.threshold 3000

/-- The index and the chunks of `πx + 7π/4`. -/
def redJ (x : Binary64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 := piC (BitVec.ofNat 64 (224 * 2 ^ 56)) (wd x)

def c0J : Binary64 := ExecFloat.Binary.ofNatBits FarData.c0J
def clJ : Binary64 := ExecFloat.Binary.ofNatBits FarData.clJ

/-- The phase. -/
def phJ (b : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let B := bF (wd x)
  let y := d64 0x3ff0000000000000 / B
  phF b c0J clJ FarData.phJ (y * pF 3 (kW (wd x))) (rsE b B y (d64 0x3ff0000000000000))

/-- `jincpi x`, next to no zero. -/
def farJ (b : Bool) (x : Binary64) : Binary64 :=
  let c := redJ x
  let r := redF b c.2.1
  let f := phJ b x
  ampJ b x (wavF b c.1.toNat r.1 r.2 f.1 f.2)

/-- The exponent and the value of `x ≥ 1`, from its word. -/
private theorem exp_word {x : Binary64} (fx : Fin64 x) (hx : 1 ≤ val x) : 1015 ≤ (wd x).toNat / 2 ^ 52 ∧ (wd x).toNat / 2 ^ 52 ≤ 2046 ∧
    val x = ((2 ^ 52 + (wd x).toNat % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((((wd x).toNat / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨-, hE2, habs⟩ := nf_word fx (by rw [abs_of_pos x0]; exact le_trans (by norm_num) hx)
  rw [abs_of_pos x0] at habs
  have s63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x fx).2.1 (by omega)
    linarith only [this, x0]
  have ew : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold wd; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [show ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = ExecFloat.Binary.toNatBits x / 2 ^ 52 by omega] at hE2 habs
  rw [← ew] at hE2 habs
  have hE1 : 1015 ≤ (wd x).toNat / 2 ^ 52 := by
    by_contra h
    have a : (((2 ^ 52 + (wd x).toNat % 2 ^ 52 : ℕ) : ℝ)) ≤ 2 ^ (53 : ℤ) := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]; exact Nat.cast_le.2 (by omega)
    have b : (2 : ℝ) ^ (((((wd x).toNat / 2 ^ 52 : ℕ) : ℤ)) - 1075) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have c := mul_le_mul a b (two_zpow_pos _).le (by positivity)
    rw [← habs] at c
    norm_num at c
    linarith only [c, hx]
  exact ⟨hE1, hE2, habs⟩

/-- The low chunks. -/
theorem redJ_low {x : Binary64} (fx : Fin64 x) (hx : 1 ≤ val x) : (redJ x).2.2.1 = 0#64 ∧ (redJ x).2.2.2 = 0#64 := by
  obtain ⟨h1, h2, -⟩ := exp_word fx hx
  exact piC_low (by decide) h1 h2

/-- The reduction. -/
theorem redJ_spec {x : Binary64} (fx : Fin64 x) (hx : 1 ≤ val x) :
    (redJ x).2.1.toNat < 2 ^ 53 ∧ (redJ x).2.2.1.toNat < 2 ^ 52 ∧ (redJ x).2.2.2.toNat < 2 ^ 52 ∧
      ∃ K : ℤ, (((redJ x).1.toNat : ℕ) : ℤ) = K % 256 ∧ val x * 128 + 224 = K + chV (redJ x) := by
  obtain ⟨hE1, hE2, habs⟩ := exp_word fx hx
  have hE1 : 1012 ≤ (wd x).toNat / 2 ^ 52 := by omega
  obtain ⟨-, k1, k2, k3, K, ⟨i, hK⟩, eq⟩ := piC_spec (ax := wd x) (A := BitVec.ofNat 64 (224 * 2 ^ 56)) (a := (224 * 2 ^ 56 : ℕ))
    ⟨0, by rw [BitVec.toNat_ofNat]; norm_num⟩ hE1 hE2 habs
  have b0 := (chunks_spec 0#64 0#64 ((if BitVec.ult ((wd x >>> 52) - 1012#64) 64#64 then ((wd x &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (((wd x >>> 52) - 1012#64).toNat % 64) else 0#64) + BitVec.ofNat 64 (224 * 2 ^ 56))).1
  refine ⟨k1, k2, k3, (redJ x).1.toNat + 256 * i, ?_, ?_⟩
  · have : (redJ x).1.toNat < 256 := b0
    omega
  · change _ = K + chV (redJ x) at eq
    change K = ((redJ x).1.toNat : ℝ) + 256 * i at hK
    rw [hK] at eq
    push_cast at eq ⊢
    linarith only [eq]

/-! ## The asymptotic form -/

/-- `(8π)²`, `8π` and `1` for `cmpP`. -/
private theorem w256 : ((73140615267068651324624573334727419959865966751664929253613760054045936017096132 : ℤ) : ℝ) ≤ (8 * Real.pi) ^ 2 * 2 ^ 256 ∧ (8 * Real.pi) ^ 2 * 2 ^ 256 ≤ ((73140615267068651324624573334727419959865966751664929253613760054045936017096133 : ℤ) : ℝ) ∧
    ((2910172615134130594241879542221838901227147018627139439670177208943511155729482 : ℤ) : ℝ) ≤ 8 * Real.pi * 2 ^ 256 ∧ 8 * Real.pi * 2 ^ 256 ≤ ((2910172615134130594241879542221838901227147018627139439670177208943511155729483 : ℤ) : ℝ) := by
  have a := Mathri.Real.piLo1300_lt
  have b := Mathri.Real.lt_piHi1300
  have l0 : (0 : ℝ) ≤ Mathri.Real.piLo1300 := by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ Mathri.Real.piLo1300)
  have a2 := pow_le_pow_left₀ l0 a.le 2
  have b2 := pow_le_pow_left₀ Real.pi_pos.le b.le 2
  have h1 : ((73140615267068651324624573334727419959865966751664929253613760054045936017096132 : ℤ) : ℚ) ≤ 64 * 2 ^ 256 * Mathri.Real.piLo1300 ^ 2 := by decide +kernel
  have h2 : 64 * 2 ^ 256 * Mathri.Real.piHi1300 ^ 2 ≤ ((73140615267068651324624573334727419959865966751664929253613760054045936017096133 : ℤ) : ℚ) := by decide +kernel
  have h3 : ((2910172615134130594241879542221838901227147018627139439670177208943511155729482 : ℤ) : ℚ) ≤ 8 * 2 ^ 256 * Mathri.Real.piLo1300 := by decide +kernel
  have h4 : 8 * 2 ^ 256 * Mathri.Real.piHi1300 ≤ ((2910172615134130594241879542221838901227147018627139439670177208943511155729483 : ℤ) : ℚ) := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 h1
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  have h3 := (Rat.cast_le (K := ℝ)).2 h3
  have h4 := (Rat.cast_le (K := ℝ)).2 h4
  push_cast at h1 h2 h3 h4 ⊢
  generalize (Mathri.Real.piLo1300 : ℝ) = l at *
  generalize (Mathri.Real.piHi1300 : ℝ) = h at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h1, h2, h3, h4, a, b, a2, b2]

/-- The polynomials in `8/x` against those in `1/(πx)`. -/
theorem conv_ph {Q P : List ℤ} (h : cmpP 256 73140615267068651324624573334727419959865966751664929253613760054045936017096132 73140615267068651324624573334727419959865966751664929253613760054045936017096133 58348357467241364100158816664534141066686828210420440473007923191487475482624 Q 2910172615134130594241879542221838901227147018627139439670177208943511155729482 2910172615134130594241879542221838901227147018627139439670177208943511155729483 P = true) {x : ℝ} (hx : 255 / 16 ≤ x) (D : ℕ) :
    |8 / x * (ev Q (8 / x * (8 / x)) / 2 ^ D) - ph D P (Real.pi * x)| ≤ 1 / 40 / 2 ^ D := by
  obtain ⟨w0, w1, c0, c1⟩ := w256
  have x0 : 0 < x := by linarith only [hx]
  have hπ := Real.pi_gt_three
  have X0 : 0 < Real.pi * x := by positivity
  have u1 : 1 / (Real.pi * x) ≤ 1 / 45 := one_div_le_one_div_of_le (by norm_num) (by
    have := mul_le_mul hπ.le hx (by norm_num) Real.pi_pos.le
    linarith only [this])
  have u0 : 0 < 1 / (Real.pi * x) := by positivity
  have t1 : (1 / (Real.pi * x)) ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ u0.le u1 2).trans (by norm_num)
  have s := cmpP_spec (by norm_num) w0 w1 (sq_nonneg (1 / (Real.pi * x))) t1 h (by norm_num) c0 c1
  have e : 8 / x = 8 * Real.pi * (1 / (Real.pi * x)) := by field_simp
  have e2 : 8 / x * (8 / x) = (8 * Real.pi) ^ 2 * (1 / (Real.pi * x)) ^ 2 := by rw [e]; ring
  rw [e2, e]
  unfold ph odd
  generalize 1 / (Real.pi * x) = u at *
  generalize ev Q ((8 * Real.pi) ^ 2 * u ^ 2) = A at *
  generalize ev P (u ^ 2) = B at *
  have s' : |8 * Real.pi * A - B| ≤ 129 / 128 := by
    refine le_of_mul_le_mul_right (s.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 256)
    push_cast; norm_num
  rw [show 8 * Real.pi * u * (A / 2 ^ D) - u * B / 2 ^ D = u * (8 * Real.pi * A - B) / 2 ^ D by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ D), abs_mul, abs_of_pos u0]
  refine div_le_div_of_nonneg_right ((mul_le_mul u1 s' (abs_nonneg _) (by norm_num)).trans (by norm_num)) (by positivity)

/-- The phase and the modulus of the program. -/
theorem betaJ_eq (x : ℝ) : betaJ (8 / x) = ev Cert.Asy.qB (8 / x * (8 / x)) / 2 ^ 97 := by
  have b := (wordsOK_spec FarData.btJ_ok).2.1 (8 / x * (8 / x))
  unfold betaJ
  simp only [FarData.btJZ, Cert.Asy.qB, ev] at b ⊢
  push_cast at b ⊢
  linear_combination (8 / x * (8 / x) / 2 ^ 97) * b

theorem conv_beta {x : ℝ} (hx : 255 / 16 ≤ x) : |ev Cert.Asy.bF ((1 / (Real.pi * x)) ^ 2) / 2 ^ 97 - betaJ (8 / x)| ≤ 1 / 2 ^ 96 := by
  obtain ⟨w0, w1, -, -⟩ := w256
  have x0 : 0 < x := by linarith only [hx]
  have hπ := Real.pi_gt_three
  have X0 : 0 < Real.pi * x := by positivity
  have u1 : 1 / (Real.pi * x) ≤ 1 / 45 := one_div_le_one_div_of_le (by norm_num) (by
    have := mul_le_mul hπ.le hx (by norm_num) Real.pi_pos.le
    linarith only [this])
  have u0 : 0 < 1 / (Real.pi * x) := by positivity
  have t1 : (1 / (Real.pi * x)) ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ u0.le u1 2).trans (by norm_num)
  have s := cmpP_spec (by norm_num) w0 w1 (sq_nonneg (1 / (Real.pi * x))) t1 Cert.Asy.cB (by norm_num) (c := 1) (by norm_num) (by norm_num)
  have e2 : 8 / x * (8 / x) = (8 * Real.pi) ^ 2 * (1 / (Real.pi * x)) ^ 2 := by field_simp
  rw [betaJ_eq, e2, one_mul] at *
  generalize ev Cert.Asy.qB _ = A at *
  generalize ev Cert.Asy.bF _ = B at *
  have s' : |A - B| ≤ 129 / 128 := by
    refine le_of_mul_le_mul_right (s.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 256)
    push_cast; norm_num
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 97), abs_sub_comm]
  exact (div_le_div_of_nonneg_right s' (by positivity : (0 : ℝ) ≤ 2 ^ 97)).trans (by norm_num)

/-- `2J_1(πx)/(πx)` about the program's form, from the certificate at `πx`. -/
theorem formJ {x φ φ0 E1 E2 d : ℝ} (hx : 255 / 16 ≤ x) (hφ : |φ - φ0| ≤ d) (e1 : E1 ≤ 1 / 2 ^ 67) (_E0 : 0 ≤ E1)
    (h : |jR 1 (Real.pi * x) - √(2 / (Real.pi * (Real.pi * x))) * (ev Cert.Asy.bF ((1 / (Real.pi * x)) ^ 2) / 2 ^ 97 * Real.cos (Real.pi * x + φ0 - (2 * (1 : ℕ) + 1) * Real.pi / 4))| ≤
      √(2 / (Real.pi * (Real.pi * x))) * (E1 * |Real.cos (Real.pi * x + φ0 - (2 * (1 : ℕ) + 1) * Real.pi / 4)| + E2)) {S : ℝ}
    (hS : S = Real.sin (Real.pi * x + φ + 224 * Real.pi / 128)) :
    |jincpiR x - CJ / (x * √x) * betaJ (8 / x) * S| ≤ CJ / (x * √x) * (1 / 2 ^ 66 * |S| + (E2 + 3 * d)) := by
  have x0 : 0 < x := by linarith only [hx]
  have hπ := Real.pi_pos
  have sx := Real.sqrt_pos.2 x0
  have eC : √(2 / (Real.pi * (Real.pi * x))) * (2 / (Real.pi * x)) = CJ / (x * √x) := by
    rw [show 2 / (Real.pi * (Real.pi * x)) = 2 / (Real.pi ^ 2 * x) by ring, Real.sqrt_div (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq hπ.le]
    unfold CJ; field_simp
  have eG : jincpiR x = jR 1 (Real.pi * x) * (2 / (Real.pi * x)) := by unfold jincpiR; rw [ite_eq_right x0.ne']; ring
  have k0 : 0 < 2 / (Real.pi * x) := by positivity
  have h := mul_le_mul_of_nonneg_right h k0.le
  rw [← abs_of_pos k0, ← abs_mul, abs_of_pos k0, sub_mul, ← eG, mul_right_comm, eC, mul_right_comm, eC] at h
  have b := conv_beta hx
  have b1 := betaJ_mem (t := 8 / x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])
  have q0 : 0 < CJ / (x * √x) := div_pos (by linarith only [CJ_mem.1]) (by positivity)
  generalize ev Cert.Asy.bF _ / 2 ^ 97 = A at *
  generalize betaJ (8 / x) = β at *
  generalize CJ / (x * √x) = q at *
  have ds : |Real.cos (Real.pi * x + φ0 - (2 * (1 : ℕ) + 1) * Real.pi / 4) - S| ≤ d := by
    have e : S = Real.cos (Real.pi * x + φ - (2 * (1 : ℕ) + 1) * Real.pi / 4) := by
      rw [hS, ← Real.sin_add_pi_div_two, ← Real.sin_add_two_pi (Real.pi * x + φ - (2 * (1 : ℕ) + 1) * Real.pi / 4 + Real.pi / 2)]; congr 1; push_cast; ring
    rw [e]
    refine (Real.abs_cos_sub_cos_le _ _).trans (le_trans (le_of_eq ?_) hφ)
    rw [abs_sub_comm φ]; congr 1; ring
  generalize Real.cos _ = S0 at *
  have m1 : |(A - β) * S0| ≤ 1 / 2 ^ 96 * |S0| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  have m2 : |β * (S0 - S)| ≤ 2 * d := by
    rw [abs_mul, abs_of_pos (by linarith only [b1.1])]
    exact mul_le_mul (by linarith only [b1.2]) ds (abs_nonneg _) (by norm_num)
  have s0 := abs_le_of_sub ds
  have d0 := (abs_nonneg _).trans ds
  have t1 := abs_add_le (jincpiR x - q * (A * S0)) (q * ((A - β) * S0))
  have t2 := abs_add_le (jincpiR x - q * (A * S0) + q * ((A - β) * S0)) (q * (β * (S0 - S)))
  rw [show jincpiR x - q * (A * S0) + q * ((A - β) * S0) + q * (β * (S0 - S)) = jincpiR x - q * β * S by ring, abs_mul q, abs_of_pos q0] at t2
  rw [abs_mul q, abs_of_pos q0] at t1
  have k := mul_le_mul_of_nonneg_right e1 (abs_nonneg S0)
  have w : E1 * |S0| + E2 + |(A - β) * S0| + |β * (S0 - S)| ≤ 1 / 2 ^ 66 * |S| + (E2 + 3 * d) := by linarith only [k, m1, m2, s0, d0, abs_nonneg S]
  have w := mul_le_mul_of_nonneg_left w q0.le
  linarith only [t1, t2, h, w]

/-! ## The fast path -/

/-- The phase pair and the bounds of the phase. -/
theorem phJ_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 255 / 16 ≤ val x) :
    Fin64 (phJ b x).1 ∧ Fin64 (phJ b x).2 ∧ |val (phJ b x).1| ≤ 853 / 100000 ∧ |val (phJ b x).2| ≤ 1 / 2 ^ 58 ∧
      |phi c0J clJ FarData.phJ (8 / val x)| ≤ 8525 / 1000000 ∧
      |val (phJ b x).1 + val (phJ b x).2 - phi c0J clJ FarData.phJ (8 / val x)| ≤ 21 / 4 / 2 ^ 67 := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨k, -, -, -, -, -, -, -, -, fe, ee, fY, vY', r9⟩ := baseJ b fx hx
  have t1 : 8 / val x ≤ 128 / 255 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  exact far_phase b true FarData.phOKJ (FarData.phOKJ.h1.trans (by simp)) fY fe (by positivity) (by simpa using t1) vY' (r9.trans (by norm_num)) ee

/-- The phase of the program over `2^114`. -/
theorem phi_eq (x : ℝ) : phi c0J clJ FarData.phJ (8 / x) = 8 / x * (ev Cert.Asy.qF (8 / x * (8 / x)) / 2 ^ 114) := by
  obtain ⟨-, v0⟩ := of_decodes (w := FarData.c0J) (q := (2150310427208497 / 144115188075855872 : ℚ)) (by decide +kernel)
  obtain ⟨-, v1⟩ := of_decodes (w := FarData.clJ) (q := (-1143888568144131 / 20769187434139310514121985316880384 : ℚ)) (by decide +kernel)
  have p := (wordsOK_spec FarData.phJ_ok).2.1 (8 / x * (8 / x))
  show 8 / x * (val (ExecFloat.Binary.ofNatBits FarData.c0J : Binary64) + val (ExecFloat.Binary.ofNatBits FarData.clJ : Binary64)) +
      8 / x * (8 / x * (8 / x)) * pvF (fls FarData.phJ) (8 / x * (8 / x)) = _
  rw [v0, v1]
  generalize 8 / x = t at *
  simp only [FarData.phJZ, Cert.Asy.qF, ev] at p ⊢
  push_cast at p ⊢
  linear_combination (t * (t * t) / 2 ^ 101) * p

private theorem e1F : ((1 / 2 ^ 67 : ℚ) : ℝ) ≤ 1 / 2 ^ 67 := by push_cast; exact le_rfl

/-- `πx` from `255/16` on. -/
theorem pi_ge {x : ℝ} (hx : 255 / 16 ≤ x) : 0 < Real.pi * x ∧ 1 / (Real.pi * x) ≤ 2 * (11529215046068470 : ℕ) / 2 ^ 60 := by
  have a := Mathri.Real.pi_mem96.1
  have h : 50 ≤ Real.pi * x := le_trans (by norm_num) (mul_le_mul a hx (by norm_num) Real.pi_pos.le)
  exact ⟨by linarith only [h], (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)⟩

theorem chV_le {c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64} (k1 : c.2.1.toNat < 2 ^ 53) (k2 : c.2.2.1.toNat < 2 ^ 52) (k3 : c.2.2.2.toNat < 2 ^ 52) :
    -(1 / 2) ≤ chV c ∧ chV c < 1 / 2 := by
  have a1 : (c.2.1.toNat : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast k1
  have a2 : (c.2.2.1.toNat : ℝ) + 1 ≤ 2 ^ 52 := by exact_mod_cast k2
  have a3 : (c.2.2.2.toNat : ℝ) + 1 ≤ 2 ^ 52 := by exact_mod_cast k3
  have c1 := Nat.cast_nonneg (α := ℝ) c.2.1.toNat
  have c2 := Nat.cast_nonneg (α := ℝ) c.2.2.1.toNat
  have c3 := Nat.cast_nonneg (α := ℝ) c.2.2.2.toNat
  unfold chV; constructor <;> linarith only [a1, a2, a3, c1, c2, c3]

/-- **The far path**, for an index that is no multiple of `128`. -/
theorem farJ_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 255 / 16 ≤ val x) (hk : (redJ x).1.toNat % 128 ≠ 0) :
    Fin64 (farJ b x) ∧ |val (farJ b x) - jincpiR (val x)| ≤ ulp (jincpiR (val x)) := by
  obtain ⟨f1, f2, b1, b2, bΦ, eΦ⟩ := phJ_spec b fx hx
  obtain ⟨k1, k2, k3, K, hK, eq⟩ := redJ_spec fx (by linarith only [hx])
  obtain ⟨X0, X1⟩ := pi_ge hx
  have hG := (asyD_spec Cert.Asy.okF le_rfl X0 X1).1
  have hc := conv_ph Cert.Asy.cF hx 114
  rw [← phi_eq] at hc
  generalize hΦ : phi c0J clJ FarData.phJ (8 / val x) = Φ at *
  have hG := formJ hx hc e1F (by norm_num) hG rfl
  obtain ⟨r1, r2, r3, r4, r6⟩ := redF_spec b k1
  have cV : ((redJ x).2.1.toNat : ℝ) / 2 ^ 53 - 1 / 2 = chV (redJ x) := by
    obtain ⟨n1, n0⟩ := redJ_low fx (by linarith only [hx])
    rw [chV, n1, n0]; simp
  rw [cV] at r6
  have hV : |chV (redJ x)| ≤ 1 / 2 := by
    obtain ⟨u, v⟩ := chV_le k1 k2 k3
    exact abs_le.2 ⟨u, v.le⟩
  unfold farJ
  dsimp only
  generalize redF b (redJ x).2.1 = r at *
  generalize phJ b x = f at *
  generalize chV (redJ x) = V at *
  have p0 := Real.pi_pos
  have p1 := Real.pi_lt_d6
  have hR : |V * (Real.pi / 128)| ≤ 1227186 / 100000000 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 128)]
    exact (mul_le_mul hV (div_le_div_of_nonneg_right p1.le (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)
  have r4' : |val r.2| ≤ 1 / 2 ^ 57 := r4.trans (by linarith only [r3])
  have rh : |val r.1| ≤ 1229 / 100000 := by
    have a := abs_le.1 r6
    have b := abs_le.1 r4'
    have c := abs_le.1 hR
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, hV]
  have hk' : K % 128 ≠ 0 := by omega
  obtain ⟨w1, w2, wS, wl, we⟩ := wavF_rel b hK hk' r1 r2 f1 f2 rh r4' b1 b2 (r6.trans (show _ ≤ 1 / 2 ^ 75 by linarith only [hV])) eΦ
    ((abs_add_le _ _).trans ((add_le_add hR bΦ).trans (by norm_num))) (by norm_num)
  rw [show (K : ℝ) * Real.pi / 128 + V * (Real.pi / 128) + Φ = Real.pi * val x + Φ + 224 * Real.pi / 128 by linear_combination (-(Real.pi / 128)) * eq] at wS wl we
  generalize hS : Real.sin (Real.pi * val x + Φ + 224 * Real.pi / 128) = S at *
  refine ampJ_spec b fx hx (δ := 22 / 2 ^ 59) (ρ := 1 / 10 / 2 ^ 59) w1 w2 (le_trans (by norm_num) wS) (by rw [← hS]; exact Real.abs_sin_le_one _) we wl (by norm_num) (by norm_num) (by norm_num) (hG.trans ?_)
  have x0 : 0 < val x := by linarith only [hx]
  have q0 : 0 < CJ / (val x * √(val x)) := div_pos (by linarith only [CJ_mem.1]) (mul_pos x0 (Real.sqrt_pos.2 x0))
  have β := (betaJ_mem (t := 8 / val x) (by positivity) (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx])).1
  rw [show 1 / 10 / 2 ^ 59 * (CJ / (val x * √(val x)) * betaJ (8 / val x) * |S|) = CJ / (val x * √(val x)) * (1 / 10 / 2 ^ 59 * (betaJ (8 / val x) * |S|)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ q0.le
  have m := mul_le_mul_of_nonneg_right β (abs_nonneg S)
  push_cast
  linarith only [m, wS]

end Mathri.Special.Jincpi.F64
