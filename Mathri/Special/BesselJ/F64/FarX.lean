/-
The fast far path of the binary64 `j0`, `j1`, `y0`, `y1` for `x ≥ 44` (`farX`): the scaling `x = B·2^(2k)`, `y = 1/B`, the phase, the
reduction of `x` alone, the sine, the amplitude, one rounding, and `2^-k` on the word. `farX_spec`: within one ulp of any value next to
the asymptotic form, unless the reduced multiple of `π/128` is one of `π`.
-/
module

public import Mathri.Special.BesselJ.F64.FarSc
public import Mathri.Special.BesselJ.F64.FarY
public import Mathri.Special.BesselJ.F64.FarPhase
public import Mathri.Special.BesselJ.F64.FarW
public import Mathri.Special.BesselJ.F64.FarV
public import Mathri.Sin.F64.NoFma.PHR
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.Special.F64.UlpRel

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselI.F32
  Mathri.Special.RiemannZeta Mathri.Special.BesselJ.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The constants of an order: `C = √(2/π)` as `c + cl`, the phase `p0`, `pl`, `ph` and the amplitude `bt`. -/
structure FarC where
  c : Binary64
  cl : Binary64
  p0 : Binary64
  pl : Binary64
  ph : List ℕ
  bt : List ℕ

/-- The word of `x` (`x > 0`). -/
def wd (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- `v·2^-k` times the sign `sin` has, and before it the index of the table. -/
def farI (off : ℕ) (x : Binary64) : ℕ := ((nfPHR x).1.toNat + off) % 256

/-- `(v, K)`, the value before the scaling. -/
def farX (b : Bool) (D : FarC) (off : ℕ) (x : Binary64) : Binary64 :=
  let K := kW (wd x)
  let B := bF (wd x)
  let y := d64 0x3ff0000000000000 / B
  let e := rsE b B y (d64 0x3ff0000000000000)
  let Y := y * pF 5 K
  let T := Y * Y
  let f := phF b D.p0 D.pl D.ph Y e
  let W := wavF b (farI off x) (nfPHR x).2.1 (nfPHR x).2.2 f.1 f.2
  let v := farV b (ampF b B y D.c (ampC b D.c D.cl D.bt T)) W
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - K >>> 1).toNat

/-- What `farX_spec` needs of the constants. -/
structure FarCOK (D : FarC) (C A : ℝ) : Prop where
  fc : Fin64 D.c
  fl : Fin64 D.cl
  hc : |val D.c + val D.cl - C| ≤ 1 / 2 ^ 90
  hl : |val D.cl| ≤ 1 / 2 ^ 54
  P : PhOK false D.p0 D.pl D.ph
  p0 : |val D.p0| ≤ 3 / 256
  n : D.bt.length ≤ 8
  fw : ∀ c ∈ fls D.bt, Fin64 c
  hA : absF (fls D.bt) ≤ A
  hA1 : A ≤ 1 / 2 ^ 11
  hA2 : (8 / 11) ^ 2 * A ≤ 1 / 2 ^ 13

/-- The amplitude polynomial. -/
noncomputable def amp (ws : List ℕ) (t : ℝ) : ℝ := 1 + t * t * pvF (fls ws) (t * t)

/-- The target moved into the sine. -/
theorem shift_sin {V S G W1 W2 δ ρ : ℝ} (hV : 0 < V) (h : |G - V * S| ≤ ρ * (V * |S|)) (h1 : |W1 + W2 - S| ≤ δ * |S|)
    (h2 : |W2| ≤ 1 / 2 ^ 6 * (63 / 64 * |S|)) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1 / 2 ^ 20) :
    ∃ S', G = V * S' ∧ |S' - S| ≤ ρ * |S| ∧ |W1 + W2 - S'| ≤ (δ + 2 * ρ) * |S'| ∧ |W2| ≤ 1 / 2 ^ 6 * |S'| := by
  have e : G = V * (G / V) := by field_simp
  have d : |G / V - S| ≤ ρ * |S| := by
    rw [show G / V - S = (G - V * S) / V by field_simp, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    linarith only [h]
  have s0 := abs_nonneg S
  have t := mul_le_mul_of_nonneg_right ρ1 s0
  refine ⟨G / V, e, d, ?_, ?_⟩
  · set S' := G / V
    have a := abs_sub_le (W1 + W2) S S'
    have b := abs_sub_abs_le_abs_sub S S'
    rw [abs_sub_comm S S'] at a b
    have c := mul_le_mul_of_nonneg_left (show |S| ≤ |S'| + ρ * |S| by linarith only [b, d]) (add_nonneg hδ ρ0)
    have q : |S| ≤ 2 * |S'| := by linarith only [b, d, t, s0, abs_nonneg S']
    have c' := mul_le_mul_of_nonneg_left q (mul_nonneg (add_nonneg hδ ρ0) ρ0)
    have c'' := mul_le_mul_of_nonneg_right (show (δ + ρ) * ρ ≤ 1 / 2 * ρ from mul_le_mul_of_nonneg_right (by linarith only [hδ', ρ1]) ρ0) (abs_nonneg S')
    linarith only [a, h1, d, c, c', c'']
  · set S' := G / V
    have b := abs_sub_abs_le_abs_sub S S'
    rw [abs_sub_comm S S'] at b
    linarith only [h2, b, d, t, s0]

/-- `T = Y·Y` about `t²`. -/
theorem sq_near {Y : Binary64} {t ρ : ℝ} (fY : Fin64 Y) (t0 : 0 < t) (t1 : t ≤ 8 / 11) (hY : val Y = t * ρ) (h1 : |ρ - 1| ≤ 9 / 16 / 2 ^ 52) :
    Fin64 (Y * Y) ∧ |val (Y * Y) - t * t| ≤ 1 / 2 ^ 52 := by
  have tt0 := mul_nonneg t0.le t0.le
  have tt : t * t ≤ (8 / 11) ^ 2 := by rw [pow_two]; exact mul_le_mul t1 t1 t0.le (by norm_num)
  have q := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
  have e2 : |(ρ - 1) * (ρ - 1) + 2 * (ρ - 1)| ≤ 37 / 32 / 2 ^ 52 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]; linarith only [q, h1]
  have e3 : |val Y * val Y - t * t| ≤ (8 / 11) ^ 2 * (37 / 32 / 2 ^ 52) := by
    rw [hY, show t * ρ * (t * ρ) - t * t = t * t * ((ρ - 1) * (ρ - 1) + 2 * (ρ - 1)) by ring, abs_mul, abs_of_nonneg tt0]
    exact mul_le_mul tt e2 (abs_nonneg _) (by norm_num)
  have b : |val Y * val Y| ≤ 9 / 16 := by
    have := abs_add_le (val Y * val Y - t * t) (t * t)
    rw [sub_add_cancel, abs_of_nonneg tt0] at this
    linarith only [this, tt, e3]
  obtain ⟨f, -, e⟩ := op_mul fY fY (b.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
  refine ⟨f, ?_⟩
  have := abs_add_le (val (Y * Y) - val Y * val Y) (val Y * val Y - t * t)
  rw [sub_add_sub_cancel] at this
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  generalize (1 : ℝ) / 2 ^ 1000 = η at e z
  linarith only [this, e, e3, b, z]

/-- The scaling of the result. -/
private theorem descend {v : Binary64} (fv : Fin64 v) {G : ℝ} {k : ℕ} (hk : k ≤ 511) (h : |val v - G * 2 ^ k| ≤ ulp (G * 2 ^ k)) (hG : 1 / 2 ^ 90 ≤ |G * 2 ^ k|) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 53) >>> 1).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - BitVec.ofNat 64 (k * 2 ^ 53) >>> 1).toNat : Binary64) - G| ≤ ulp G := by
  have w : BitVec.ofNat 64 (k * 2 ^ 53) >>> 1 = BitVec.ofNat 64 (k * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have q0 : (2 : ℝ) ^ (-92 : ℤ) ≤ |val v| := by
    have l := ulp_le_rel_mul (v := G * 2 ^ k) (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -90)) (le_trans (by norm_num) hG))
    have a := abs_sub_abs_le_abs_sub (G * 2 ^ k) (val v)
    rw [abs_sub_comm] at a
    have b := h.trans l
    generalize |G * 2 ^ k| = g at a b hG
    rw [show (2 : ℝ) ^ (-92 : ℤ) = 1 / 2 ^ 92 by norm_num]
    linarith only [a, b, hG]
  obtain ⟨f, e⟩ := dn_spec fv (k := k) (by omega) ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans q0)
  rw [w]
  refine ⟨f, ?_⟩
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have eG : G = G * 2 ^ k * 2 ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast]; field_simp
  have p := two_zpow_pos (-(k : ℤ))
  have g20 : (2 : ℝ) ^ (-90 : ℤ) ≤ |G * 2 ^ k| := le_trans (by norm_num) hG
  have u := ulp_mul_two_zpow (v := G * 2 ^ k) (-(k : ℤ)) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans g20) (by
    rw [abs_mul, abs_of_pos p]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right g20 p.le)
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [← eG] at u
  rw [e, u]
  have h2 := mul_le_mul_of_nonneg_right h p.le
  rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, ← eG] at h2
  exact h2

/-- `x = B·4^k` and the pair of `32/x`. -/
theorem far_base (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 44 ≤ val x) :
    ∃ k : ℕ, k ≤ 511 ∧ kW (wd x) = BitVec.ofNat 64 (k * 2 ^ 53) ∧ Fin64 (bF (wd x)) ∧ val (bF (wd x)) * 2 ^ (2 * k) = val x ∧
      1 ≤ val (bF (wd x)) ∧ val (bF (wd x)) < 4 ∧ Fin64 (d64 0x3ff0000000000000 / bF (wd x)) ∧
      |val (d64 0x3ff0000000000000 / bF (wd x)) - 1 / val (bF (wd x))| ≤ 1 / 2 ^ 52 * (1 / val (bF (wd x))) ∧
      Fin64 (rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000)) ∧
      |val (rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000)) - (1 - val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x)))| ≤ 1 / 2 ^ 96 ∧
      Fin64 (d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x))) ∧
      val (d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x))) = 32 / val x * (val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x))) ∧
      |val (bF (wd x)) * val (d64 0x3ff0000000000000 / bF (wd x)) - 1| ≤ 9 / 16 / 2 ^ 52 := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨k, hk5, eK, fB, vB, B1, B4⟩ := sc_spec fx (by linarith only [hx])
  change kW (wd x) = _ at eK
  change Fin64 (bF (wd x)) at fB
  change val (bF (wd x)) * _ = _ at vB
  change 1 ≤ val (bF (wd x)) at B1
  change val (bF (wd x)) < 4 at B4
  rw [eK]
  generalize bF (wd x) = B at *
  have B0 : 0 < val B := by linarith only [B1]
  obtain ⟨fy, ey, fe, -, ee⟩ := far_y b fB B1 B4
  have ey' : |val (d64 0x3ff0000000000000 / B) - 1 / val B| ≤ 1 / 2 ^ 52 * (1 / val B) :=
    ey.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨fP, vP⟩ := pF_spec (s := 5) (by norm_num) hk5
  obtain ⟨fY, vY⟩ := far_Y fy fP (by norm_num) (by norm_num) hk5 vP B1 B4 ey'
  have p2 : (0 : ℝ) < 2 ^ (2 * k) := by positivity
  have et : (2 : ℝ) ^ ((5 : ℕ) : ℤ) * 2 ^ (-(2 * k : ℕ) : ℤ) = 32 / val x * val B := by
    rw [← vB, zpow_neg, zpow_natCast, zpow_natCast]; field_simp; norm_num
  have vY' : val (d64 0x3ff0000000000000 / B * pF 5 (BitVec.ofNat 64 (k * 2 ^ 53))) = 32 / val x * (val B * val (d64 0x3ff0000000000000 / B)) := by
    rw [vY, et]; ring
  have r9 : |val B * val (d64 0x3ff0000000000000 / B) - 1| ≤ 9 / 16 / 2 ^ 52 := by
    rw [show val B * val (d64 0x3ff0000000000000 / B) - 1 = val B * (val (d64 0x3ff0000000000000 / B) - 1 / val B) by field_simp, abs_mul, abs_of_pos B0]
    refine (mul_le_mul_of_nonneg_left ey B0.le).trans (le_of_eq ?_); field_simp
  exact ⟨k, hk5, rfl, fB, vB, B1, B4, fy, ey', fe, ee, fY, vY', r9⟩

/-- **The amplitude, the product and the scaling**, for a pair `W` about the sine `S`. -/
theorem far_amp (b : Bool) {D : FarC} {C A : ℝ} (O : FarCOK D C A) (hC0 : 1 / 4 ≤ C) (hC1 : C ≤ 1) {x : Binary64} (fx : Fin64 x)
    (hx : 44 ≤ val x) {W : Binary64 × Binary64} {S G δ ρ : ℝ} (w1 : Fin64 W.1) (w2 : Fin64 W.2) (wS : 1 / 2 ^ 71 ≤ |S|) (S1 : |S| ≤ 1)
    (we : |val W.1 + val W.2 - S| ≤ δ * |S|) (wl : |val W.2| ≤ 1 / 2 ^ 6 * (63 / 64 * |S|)) (δ0 : 0 ≤ δ) (ρ0 : 0 ≤ ρ) (hδ : δ + 2 * ρ ≤ 24 / 2 ^ 59)
    (hG : |G - C / √(val x) * amp D.bt (32 / val x) * S| ≤ ρ * (C / √(val x) * amp D.bt (32 / val x) * |S|)) :
    let B := bF (wd x)
    let y := d64 0x3ff0000000000000 / B
    let Y := y * pF 5 (kW (wd x))
    let v := farV b (ampF b B y D.c (ampC b D.c D.cl D.bt (Y * Y))) W
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - kW (wd x) >>> 1).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) - kW (wd x) >>> 1).toNat : Binary64) - G| ≤ ulp G := by
  have x0 : 0 < val x := by linarith only [hx]
  dsimp only
  obtain ⟨k, hk5, eK, fB, vB, B1, B4, fy, ey', -, -, fY, vY', r9⟩ := far_base b fx hx
  rw [eK] at fY vY' ⊢
  generalize bF (wd x) = B at *
  have B0 : 0 < val B := by linarith only [B1]
  have t0 : 0 < 32 / val x := by positivity
  have t1 : 32 / val x ≤ 8 / 11 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  obtain ⟨fT, eT⟩ := sq_near fY t0 t1 vY' r9
  clear vY' r9
  generalize d64 0x3ff0000000000000 / B = y at *
  generalize y * pF 5 (BitVec.ofNat 64 (k * 2 ^ 53)) = Y at *
  generalize 32 / val x = t at *
  generalize Y * Y = T at *
  obtain ⟨P, hβ⟩ := ampC_spec b (h := t * t) O.fc O.fl fT hC0 hC1 O.hc O.hl (mul_nonneg t0.le t0.le)
    ((mul_le_mul t1 t1 t0.le (by norm_num)).trans (by norm_num)) eT O.n O.fw O.hA O.hA1 (by
      have A0 : 0 ≤ A := ((abs_nonneg _).trans (abs_pvF_le (h := 0) (by norm_num) (fls D.bt))).trans O.hA
      refine le_trans (mul_le_mul_of_nonneg_right ?_ A0) O.hA2
      rw [pow_two]; exact mul_le_mul t1 t1 t0.le (by norm_num))
  change Pr _ _ (C * amp D.bt t) _ _ at P
  have hβ : 1 - 1 / 2 ^ 13 ≤ amp D.bt t ∧ amp D.bt t ≤ 1 + 1 / 2 ^ 13 := by
    have := abs_le.1 hβ; unfold amp; constructor <;> linarith only [this.1, this.2]
  generalize amp D.bt t = β at *
  have V0 : 1 / 5 ≤ C * β := le_trans (by norm_num) (mul_le_mul hC0 hβ.1 (by norm_num) (by linarith only [hC0]))
  have V1 : C * β ≤ 2 := (mul_le_mul hC1 hβ.2 (by linarith only [hβ.1]) zero_le_one).trans (by norm_num)
  have Q := ampF_spec b P fB fy B1 B4.le ey' (by linarith only [V0]) V1 (by norm_num) (by norm_num) le_rfl
  have s1 : 1 ≤ √(val B) := Real.one_le_sqrt.2 B1
  have s2 : √(val B) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [B4]⟩
  have s0 : 0 < √(val B) := by linarith only [s1]
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have sx : √(val x) = √(val B) * 2 ^ k := by
    rw [← vB, Real.sqrt_mul B0.le, show (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm], Real.sqrt_sq pk.le]
  have U0 : 1 / 10 ≤ C * β / √(val B) := by rw [le_div_iff₀ s0]; linarith only [V0, s2]
  have U1 : C * β / √(val B) ≤ 2 := (div_le_self (by linarith only [V0]) s1).trans V1
  have eU : C / √(val x) * β = C * β / √(val B) / 2 ^ k := by rw [sx]; field_simp
  rw [eU] at hG
  set U := C * β / √(val B)
  have hG' : |G * 2 ^ k - U * S| ≤ ρ * (U * |S|) := by
    have := mul_le_mul_of_nonneg_right hG pk.le
    rw [← abs_of_pos pk, ← abs_mul, abs_of_pos pk] at this
    convert this using 1
    · congr 1; field_simp
    · field_simp
  have ρ1 : ρ ≤ 1 / 2 ^ 20 := by linarith only [hδ, δ0]
  obtain ⟨S', eS, dS, h3, h4⟩ := shift_sin (by linarith only [U0]) hG' we wl δ0 (by linarith only [hδ, ρ0]) ρ0 ρ1
  have ρS := mul_le_mul_of_nonneg_right ρ1 (abs_nonneg S)
  have sS : 1 / 2 ^ 72 ≤ |S'| := by
    have a := abs_sub_abs_le_abs_sub S S'
    rw [abs_sub_comm] at a
    linarith only [a, dS, wS, ρS]
  have sS1 : |S'| ≤ 2 := by
    have a := abs_sub_abs_le_abs_sub S' S
    linarith only [a, dS, S1, ρS]
  obtain ⟨fv, ev, -⟩ := farV_spec b Q w1 w2 (by linarith only [U0]) (by linarith only [U1]) (by norm_num) (le_trans (by norm_num) sS) sS1 h3 h4
    (by linarith only [δ0, ρ0]) (by linarith only [hδ])
  rw [← eS] at ev
  exact descend fv hk5 ev (by
    rw [eS, abs_mul, abs_of_pos (by linarith only [U0])]
    exact le_trans (by norm_num) (mul_le_mul U0 sS (by norm_num) (by linarith only [U0])))

/-- **The fast far path.** -/
theorem farX_spec (b : Bool) {D : FarC} {C A : ℝ} (O : FarCOK D C A) (hC0 : 1 / 4 ≤ C) (hC1 : C ≤ 1) {off : ℕ} {x : Binary64} (fx : Fin64 x)
    (hx : 44 ≤ val x) (hk : farI off x % 128 ≠ 0) {G : ℝ}
    (hG : ∀ S : ℝ, S = Real.sin (val x + phi D.p0 D.pl D.ph (32 / val x) + off * Real.pi / 128) → 7 / 2 ^ 11 ≤ |S| →
      |G - C / √(val x) * amp D.bt (32 / val x) * S| ≤ 1 / 2 ^ 63 * (C / √(val x) * amp D.bt (32 / val x) * |S|)) :
    Fin64 (farX b D off x) ∧ |val (farX b D off x) - G| ≤ ulp G := by
  have x0 : 0 < val x := by linarith only [hx]
  obtain ⟨k, hk5, eK, fB, vB, B1, B4, fy, ey', fe, ee, fY, vY', r9⟩ := far_base b fx hx
  have t0 : 0 < 32 / val x := by positivity
  have t1 : 32 / val x ≤ 8 / 11 := by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith only [hx]
  obtain ⟨f1, f2, b1, b2, bΦ, eΦ⟩ := far_phase b false O.P O.p0 fY fe t0 t1 vY' (r9.trans (by norm_num)) ee
  have key := fun W S δ w1 w2 wS S1 we wl δ0 hδ hG => far_amp b O hC0 hC1 fx hx (W := W) (S := S) (G := G) (δ := δ) (ρ := 1 / 2 ^ 63) w1 w2 wS S1 we wl δ0 (by norm_num) hδ hG
  unfold farX farI at *
  dsimp only at key ⊢
  clear eK fB vB B1 B4 fy ey' vY' r9 ee fY fe hk5
  generalize phF b D.p0 D.pl D.ph (d64 0x3ff0000000000000 / bF (wd x) * pF 5 (kW (wd x))) (rsE b (bF (wd x)) (d64 0x3ff0000000000000 / bF (wd x)) (d64 0x3ff0000000000000)) = f at *
  -- the reduction
  obtain ⟨K, hK, r1, r2, hR, h8, hl, -, hE⟩ := nfPH_spec fx (by rw [abs_of_pos x0]; exact le_trans (by norm_num) hx)
  rw [abs_of_pos x0] at hR hE
  have hπ := Real.pi_lt_d6
  have hR' : |val x - K * Real.pi / 128| ≤ 122839 / 10000000 := hR.trans (by linarith only [hπ])
  have hE' : |val (nfPHR x).2.1 + val (nfPHR x).2.2 - (val x - K * Real.pi / 128)| ≤ 1 / 2 ^ 74 := hE.trans (by linarith only [hR'])
  have hl' : |val (nfPHR x).2.2| ≤ 1 / 2 ^ 57 := hl.trans (by linarith only [h8])
  have hh : |val (nfPHR x).2.1| ≤ 1229 / 100000 := by
    have a := abs_add_le (val (nfPHR x).2.1 + val (nfPHR x).2.2 - (val x - K * Real.pi / 128)) (val x - K * Real.pi / 128 - val (nfPHR x).2.2)
    have a' := abs_sub (val x - K * Real.pi / 128) (val (nfPHR x).2.2)
    rw [show val (nfPHR x).2.1 + val (nfPHR x).2.2 - (val x - K * Real.pi / 128) + (val x - K * Real.pi / 128 - val (nfPHR x).2.2) =
      val (nfPHR x).2.1 by ring] at a
    linarith only [a, a', hE', hR', hl']
  have hi : ((((nfPHR x).1.toNat + off) % 256 : ℕ) : ℤ) = (K + off) % 256 := by push_cast; omega
  have hk' : (K + off : ℤ) % 128 ≠ 0 := by omega
  obtain ⟨w1, w2, wS, wl, we⟩ := wavF_rel b hi hk' r1 r2 f1 f2 hh hl' b1 b2 hE' eΦ
    ((abs_add_le _ _).trans ((add_le_add hR' bΦ).trans (by norm_num))) (by norm_num)
  rw [show ((K + off : ℤ) : ℝ) * Real.pi / 128 + (val x - K * Real.pi / 128) + phi D.p0 D.pl D.ph (32 / val x) = val x + phi D.p0 D.pl D.ph (32 / val x) + off * Real.pi / 128 by
    push_cast; ring] at wS wl we
  have hG := hG _ rfl wS
  exact key _ _ _ w1 w2 (le_trans (by norm_num) wS) (Real.abs_sin_le_one _) we wl (by norm_num) (by norm_num) hG

end Mathri.Special.BesselJ.F64
