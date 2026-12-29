/-
The phase of the oscillating form of `J_n` and `Y_n` in binary32, `x ≥ 4` and any `n < 2^32`. In reals (`thN_eq`)

    θ = x - n·π/2 + n·(2·arctan t - t) + δ,    t = n/(x + √(x² - n²)).

The program works in 64-bit fractions of a turn, modulo 1: `phU` is `x/(2π)`, from the tables of `sinf`, less `n` quarter turns,
an eighth of a turn, and for `Y` a quarter turn. `phF` is that signed fraction as a binary64 in half turns, `|F| ≤ 1`, so that
`π·F = x - n·π/2 - π/4` (less `π/2` for `Y`) modulo `2π`, with an error of `2^-45` (`ph_spec`). The rest of `θ` is added in binary64.
-/
module

public import Mathri.Special.BesselN.Osc
public import Mathri.Special.BesselJ.F32.Red
public import Mathri.Real.PiBounds
public import Mathri.F64.Ops
public import Mathri.F64.Cvt
import Mathri.Special.BesselJ.F32.FarErr
import Mathri.Special.BesselJ.F32.FarSpec
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F32.Word
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Special.BesselN

/-- `thN` by the half angle. -/
theorem thN_eq {n : ℕ} {x : ℝ} (δ : ℝ) (hx : 0 < x) (hn : (n : ℝ) ≤ x) :
    let t := n / (x + √(x ^ 2 - (n : ℝ) ^ 2))
    thN n δ x = x - n * (Real.pi / 2) + n * (2 * Real.arctan t - t) + δ := by
  intro t
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h0 : 0 ≤ x ^ 2 - (n : ℝ) ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ n0 hn 2)
  set r := √(x ^ 2 - (n : ℝ) ^ 2) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = x ^ 2 - (n : ℝ) ^ 2 := Real.sq_sqrt h0
  have s0 : 0 < x + r := by linarith only [hx, r0]
  have t0 : 0 ≤ t := div_nonneg n0 s0.le
  have hu0 : 0 ≤ (n : ℝ) / x := div_nonneg n0 hx.le
  have hu1 : (n : ℝ) / x ≤ 1 := (div_le_one hx).2 hn
  -- `arccos(n/x) = π/2 - 2·arctan t`, as `sin(2·arctan t) = 2t/(1 + t²) = n/x`
  have t1 : t ≤ 1 := (div_le_one s0).2 (by linarith only [hn, r0])
  have ht : (n : ℝ) = t * (x + r) := (div_mul_cancel₀ _ s0.ne').symm
  have hs : 2 * t / (1 + t ^ 2) = n / x := by
    rw [div_eq_div_iff (by positivity) hx.ne']
    have e : (x + r) ^ 2 * (2 * t * x) = (x + r) ^ 2 * (n * (1 + t ^ 2)) := by
      have e1 : (x + r) ^ 2 * (n * (1 + t ^ 2)) = n * ((x + r) ^ 2 + (t * (x + r)) ^ 2) := by ring
      rw [e1, ← ht, show (x + r) ^ 2 * (2 * t * x) = 2 * (t * (x + r)) * (x + r) * x by ring, ← ht]
      linear_combination (-(n : ℝ)) * r2
    exact mul_left_cancel₀ (pow_ne_zero 2 s0.ne') e
  have ha : Real.arcsin (n / x) = 2 * Real.arctan t := by
    have a0 := Real.arctan_nonneg.2 t0
    have a1 : Real.arctan t ≤ Real.pi / 4 := by rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone t1
    refine Real.arcsin_eq_of_sin_eq ?_ ⟨by linarith only [a0, Real.pi_pos], by linarith only [a1]⟩
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ← hs]
    have q0 : 0 < 1 + t ^ 2 := by positivity
    have q := Real.sq_sqrt q0.le
    have q1 := (Real.sqrt_pos.2 q0).ne'
    field_simp; rw [q]
  have hac : Real.arccos (n / x) = Real.pi / 2 - 2 * Real.arctan t := by rw [Real.arccos, ha]
  have hnt : n * t = x - r := by
    have : (x + r) * (n * t) = (x + r) * (x - r) := by
      rw [show (x + r) * (n * t) = n * (t * (x + r)) by ring, ← ht]; linear_combination r2
    exact mul_left_cancel₀ s0.ne' this
  rw [thN, ← hr, hac]; linear_combination hnt

namespace F32

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.Special.BesselJ.F32 FloatLib.Floats

/-! ## The program -/

/-- The offset: an eighth of a turn less, and a quarter turn less for `Y`. -/
def phD (y : Bool) : BitVec 64 := if y then 0xa000000000000000#64 else 0xe000000000000000#64

/-- The phase as a fraction of a turn. -/
def phU (HI MID : List (BitVec 64)) (y : Bool) (ux n : BitVec 32) : BitVec 64 := redG HI MID (phD y) ux - (n.setWidth 64 <<< 62)

/-- The phase in half turns, from `-1` to `1`. -/
def phF (U : BitVec 64) : Binary64 := cvt64F U * f64w 0x3c00000000000000

/-! ## The words -/

/-- `x/(2π)` as a 64-bit fraction. -/
private theorem turn {D : BitVec 64} {x : Binary32} (hx : F32.Fin32 x) (h : 4 ≤ |F32.val x|) :
    ∃ K : ℤ, |(|F32.val x|) - 2 * Real.pi * ((((redG (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) D
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat : ℝ) - D.toNat) / 2 ^ 64) - 2 * Real.pi * K| ≤ 1 / 2 ^ 60 := by
  have hb : 129 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by
    have h1 := (F32.word_cmp32 hx (c := 0x40800000) (by norm_num)).1
    have h2 : F32.wordAbs32 0x40800000 = 4 := by unfold F32.wordAbs32; norm_num
    have h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000 := fun h' => by
      have := h1 h'; rw [h2] at this; linarith only [this, h]
    omega
  obtain ⟨k, hk, e⟩ := red_spec Mathri.Real.piLo_lt Mathri.Real.lt_piHi ph_rows D x hx hb (by norm_num)
  set G := redG (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  clear_value G
  rw [redF_toInt] at e
  obtain ⟨j, hj⟩ : ∃ j : ℤ, k = ((G.toNat / 2 ^ 63 : ℕ) : ℤ) + 2 * j := ⟨k / 2, by omega⟩
  have hG : (G.toNat : ℝ) = ((G.toNat / 2 ^ 63 : ℕ) : ℝ) * 2 ^ 63 + ((G.toNat % 2 ^ 63 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' _ _).symm
  refine ⟨j, ?_⟩
  rw [hj] at e
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at e
  rw [hG]
  generalize ((G.toNat / 2 ^ 63 : ℕ) : ℝ) = a at *
  generalize ((G.toNat % 2 ^ 63 : ℕ) : ℝ) = b at *
  generalize |F32.val x| = X at *
  have π1 := Real.pi_lt_d2
  have π0 := Real.pi_pos
  rw [abs_le] at e ⊢
  constructor <;> norm_num at e π1 ⊢ <;> linarith only [e.1, e.2, π1, π0]

private theorem wP : Fin64 (f64w 0x3c00000000000000) ∧ val (f64w 0x3c00000000000000) = 1 / 2 ^ 63 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3c00000000000000) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem phF_spec (U : BitVec 64) :
    Fin64 (phF U) ∧ |val (phF U)| ≤ 1 ∧ |val (phF U) - U.toInt / 2 ^ 63| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f1, v1⟩ := cvt64_spec U
  obtain ⟨fP, vP⟩ := wP
  have b0 : -(2 : ℝ) ^ 63 ≤ U.toInt := by exact_mod_cast BitVec.le_toInt U
  have b1 : (U.toInt : ℝ) ≤ 2 ^ 63 := by exact_mod_cast (BitVec.toInt_lt (x := U)).le
  have hd : |(U.toInt : ℝ)| ≤ 2 ^ 63 := abs_le.2 ⟨b0, b1⟩
  have g : OnGrid ((2 : ℝ) ^ 63) := ⟨1, 63, by norm_num, by norm_num, by norm_num⟩
  have z1 : |val (cvt64F U)| ≤ 2 ^ 63 := by
    rw [v1]
    exact abs_le.2 ⟨rn_ge ⟨-1, 63, by norm_num, by norm_num, by norm_num⟩ b0, rn_le g b1⟩
  have e1 := rn_err (U.toInt : ℝ)
  rw [← v1] at e1
  unfold phF
  generalize (U.toInt : ℝ) = d at *
  generalize cvt64F U = z at *
  have t : |val z * val (f64w 0x3c00000000000000)| ≤ 1 := by
    rw [vP, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 63)]
    exact (mul_le_mul_of_nonneg_right z1 (by positivity)).trans (by norm_num)
  obtain ⟨f2, v2⟩ := mul_ok f1 fP (t.trans (by norm_num))
  obtain ⟨t0, t1⟩ := abs_le.1 t
  refine ⟨f2, ?_, ?_⟩
  · rw [v2]
    exact abs_le.2 ⟨rn_ge (by simpa using onGrid_int (-1) (by norm_num)) t0, rn_le onGrid_one t1⟩
  · have e2 := rn_err (val z * val (f64w 0x3c00000000000000))
    rw [← v2] at e2
    have e3 : |val z * val (f64w 0x3c00000000000000) - d / 2 ^ 63| ≤ 1 / 2 ^ 52 := by
      rw [vP, show val z * (1 / 2 ^ 63) - d / 2 ^ 63 = (val z - d) * (1 / 2 ^ 63) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 63)]
      norm_num at e1 hd ⊢; linarith only [e1, hd]
    have t4 := abs_sub_le (val (z * f64w 0x3c00000000000000)) (val z * val (f64w 0x3c00000000000000)) (d / 2 ^ 63)
    norm_num [-abs_mul] at e2 e3 t t4 ⊢; linarith only [e2, e3, t, t4]

/-- The word as an integer. -/
private theorem sum_word (G : BitVec 64) (n : BitVec 32) :
    ∃ J : ℤ, (G - (n.setWidth 64 <<< 62)).toInt = G.toNat - n.toNat * 2 ^ 62 + J * 2 ^ 64 := by
  have h1 : (n.setWidth 64 <<< 62).toNat = n.toNat % 4 * 2 ^ 62 := by
    have := n.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (G - (n.setWidth 64 <<< 62)).toInt = (G - (n.setWidth 64 <<< 62)).toNat + j * 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs
    · exact ⟨0, by ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  rw [hj, BitVec.toNat_sub, h1]
  generalize G.toNat = g
  generalize n.toNat = m
  refine ⟨j + 1 + (m / 4 : ℕ) - ((2 ^ 64 - m % 4 * 2 ^ 62 + g) / 2 ^ 64 : ℕ), ?_⟩
  omega

/-- **The phase** in half turns, `x ≥ 4` and any `n`. -/
theorem ph_spec {x : Binary32} (hx : F32.Fin32 x) (h4 : 4 ≤ |F32.val x|) (n : BitVec 32) (y : Bool) :
    let F := phF (phU (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) n)
    Fin64 F ∧ |val F| ≤ 1 ∧ ∃ m : ℤ, |Real.pi * val F + 2 * Real.pi * m -
      (|F32.val x| - n.toNat * (Real.pi / 2) - Real.pi / 4 - (if y then Real.pi / 2 else 0))| ≤ 1 / 2 ^ 45 := by
  intro F
  obtain ⟨K, hK⟩ := turn (D := phD y) hx h4
  obtain ⟨J, hJ⟩ := sum_word (redG (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) (phD y)
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) n
  obtain ⟨f, f1, e⟩ := phF_spec (phU (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) n)
  refine ⟨f, f1, K - 1 - J, ?_⟩
  rw [phU, hJ] at e
  change |val F - _| ≤ _ at e
  have hD : ((phD y).toNat : ℝ) = 2 ^ 64 - 2 ^ 61 - (if y then 2 ^ 62 else 0) := by cases y <;> norm_num [phD]
  rw [hD] at hK
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at e ⊢
  generalize val F = v at *
  generalize ((redG _ _ _ _).toNat : ℝ) = g at *
  generalize (n.toNat : ℝ) = N at *
  generalize |F32.val x| = X at *
  have π0 := Real.pi_pos
  have π1 := Real.pi_lt_d2
  have e' : |Real.pi * (v - (g - N * 2 ^ 62 + J * 2 ^ 64) / 2 ^ 63)| ≤ 4 / 2 ^ 51 := by
    rw [abs_mul, abs_of_pos π0]
    refine (mul_le_mul_of_nonneg_left e π0.le).trans ?_
    norm_num at π1 ⊢; linarith only [π1]
  rw [show Real.pi * v + 2 * Real.pi * (K - 1 - J) - (X - N * (Real.pi / 2) - Real.pi / 4 - if y then Real.pi / 2 else 0) =
    Real.pi * (v - (g - N * 2 ^ 62 + J * 2 ^ 64) / 2 ^ 63) -
      (X - 2 * Real.pi * ((g - (2 ^ 64 - 2 ^ 61 - if y then 2 ^ 62 else 0)) / 2 ^ 64) - 2 * Real.pi * K) by split <;> ring]
  refine (abs_sub _ _).trans ((add_le_add e' hK).trans (by norm_num))

end F32

end Mathri.Special.BesselN
