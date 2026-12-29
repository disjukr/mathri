/-
The reduction of a binary32 `x` modulo π in 64-bit integers, for the phase of the Bessel functions (after
`Mathri.Sin.F32.PH`, with its table): the offset `D` puts the zeros, the remainder is taken from the middle of the unit that
the program cuts off, which halves the error.

    G  = m·HI + ((m·MID) >> 32) + D              -- (|x|/π)·2^63 + D, modulo 2^64
    k  = G >> 63
    F  = 2·G - (2^63 - 1), signed                -- (G mod 2^63 + 1/2 - 2^62)·2
-/
module

public import Mathri.Sin.F32.PH

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.Sin Mathri.F32 Mathri.Real FloatLib.Floats

/-- The quotient word. -/
def redG (HI MID : List (BitVec 64)) (D : BitVec 64) (ux : BitVec 32) : BitVec 64 :=
  let m : BitVec 64 := ((ux &&& 0x7fffff#32) + 0x800000#32).setWidth 64
  let b : BitVec 32 := (ux >>> 23) &&& 0xff#32
  m * HI.getD (b.toNat % HI.length) 0 + (m * MID.getD (b.toNat % MID.length) 0) >>> 32 + D

/-- The remainder word. -/
def redF (G : BitVec 64) : BitVec 64 := (G <<< 1) - 0x7fffffffffffffff#64

theorem redF_toInt (G : BitVec 64) : (redF G).toInt = 2 * ((G.toNat % 2 ^ 63 : ℕ) : ℤ) - (2 ^ 63 - 1) := by
  unfold redF
  have h1 : (G <<< 1).toNat = 2 * (G.toNat % 2 ^ 63) := by
    have := G.isLt
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hlt : G.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have c : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, h1, c]
  generalize G.toNat % 2 ^ 63 = n at hlt ⊢
  split_ifs <;> omega

private theorem redG_eq (HI MID : List (BitVec 64)) (D : BitVec 64) (ux : BitVec 32) :
    redG HI MID D ux = phG HI MID ux + (D - 0x4000000000000000#64) := by
  unfold redG phG
  simp only []
  generalize (((ux &&& 0x7fffff#32) + 0x800000#32).setWidth 64) * _ + _ = a
  rw [BitVec.add_assoc]; congr 1
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- **The reduction.** -/
theorem red_spec {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) {bmin : ℕ}
    (hrows : ∀ b, bmin ≤ b → b ≤ 254 → phRowOK lo hi b = true) (D : BitVec 64)
    (x : Binary32) (hx : Fin32 x) (hbx : bmin ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256) (hb1 : 1 ≤ bmin) :
    let G := redG (phHI lo bmin) (phMID lo bmin) D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    ∃ k : ℤ, k % 2 = ((G.toNat / 2 ^ 63 : ℕ) : ℤ) ∧
      |(|val x| + Real.pi * (D.toNat / 2 ^ 63) - Real.pi / 2 - k * Real.pi) - Real.pi * ((redF G).toInt / 2 ^ 64)| ≤
        Real.pi * (129 / 256) / 2 ^ 63 := by
  intro G
  have hG0 : G = redG (phHI lo bmin) (phMID lo bmin) D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := rfl
  rw [redG_eq] at hG0
  clear_value G
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h255 := expField_ne_255 x hx
  have hval := val_of_word x hx (by omega)
  generalize ExecFloat.Binary.toNatBits x = w at hw h255 hval hbx hG0
  generalize hb : w / 2 ^ 23 % 256 = b at h255 hval hbx
  have hb256 : b < 256 := by omega
  have hb254 : b ≤ 254 := by omega
  have hG := phG_toNat (phHI lo bmin) (phMID lo bmin) w hw
  rw [hb, phHI_get lo bmin b hb256 hbx hb254, phMID_get lo bmin b hb256 hbx hb254] at hG
  generalize phG (phHI lo bmin) (phMID lo bmin) (BitVec.ofNat 32 w) = Gw at hG hG0
  rw [redF_toInt]
  set mN := w % 2 ^ 23 + 2 ^ 23 with hmN
  have hm24 : mN < 2 ^ 24 := by omega
  set T := phT lo b with hT
  obtain ⟨J, hJ⟩ := ph_int_gen mN (T / 2 ^ 32) (T % 2 ^ 32) 62 hm24 (Nat.mod_lt _ (by norm_num))
  simp only [show (62 : ℕ) + 1 = 63 from rfl] at hJ
  rw [Nat.div_add_mod' T (2 ^ 32), ← hG] at hJ
  -- `G` from `Gw`
  have hGN : ∃ L : ℤ, (G.toNat : ℤ) = Gw.toNat + D.toNat - 2 ^ 62 + L * 2 ^ 64 := by
    refine ⟨-(((Gw.toNat + (2 ^ 64 - 2 ^ 62 + D.toNat) % 2 ^ 64) / 2 ^ 64 : ℕ) : ℤ) -
      (((2 ^ 64 - 2 ^ 62 + D.toNat) / 2 ^ 64 : ℕ) : ℤ) + 1, ?_⟩
    have h1 : G.toNat = (Gw.toNat + (2 ^ 64 - 2 ^ 62 + D.toNat) % 2 ^ 64) % 2 ^ 64 := by
      rw [hG0, BitVec.toNat_add, BitVec.toNat_sub, show (0x4000000000000000#64).toNat = 2 ^ 62 from rfl]
    rw [h1]; omega
  obtain ⟨L, hL⟩ := hGN
  have hGd : (Gw.toNat : ℤ) = (Gw.toNat / 2 ^ 63 : ℕ) * 2 ^ 63 + (Gw.toNat % 2 ^ 63 : ℕ) := by omega
  have hGe : (G.toNat : ℤ) = (G.toNat / 2 ^ 63 : ℕ) * 2 ^ 63 + (G.toNat % 2 ^ 63 : ℕ) := by omega
  set Q := phQ lo b with hQ
  have hTQ : (T : ℤ) = Q % 2 ^ 96 := by
    rw [hT, phT, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have hQz := Int.mul_ediv_add_emod Q (2 ^ 96)
  set z := Q / 2 ^ 96
  have hpar : G.toNat / 2 ^ 63 < 2 := by have := G.isLt; omega
  refine ⟨((G.toNat / 2 ^ 63 : ℕ) : ℤ) + 2 * (J + mN * z - L), by omega, ?_⟩
  have hnear := phQ_near hlo hhi (hrows b hbx hb254)
  rw [← hQ] at hnear
  set P : ℝ := 2 ^ ((b : ℤ) - 55)
  have hπ := Real.pi_pos
  have hθ : |Real.pi * Q - P| ≤ Real.pi := by
    have e : Real.pi * Q - P = Real.pi * ((Q : ℝ) - P / Real.pi) := by field_simp
    rw [e, abs_mul, abs_of_pos hπ]
    exact mul_le_of_le_one_right hπ.le hnear
  have habs : |val x| = mN * (P / 2 ^ 95) := by
    rw [hval, abs_mul, abs_mul]
    have hs : |(if w / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    have hp : (2 : ℝ) ^ ((b : ℤ) - 150) = P / 2 ^ 95 := by
      rw [show (b : ℤ) - 150 = ((b : ℤ) - 55) + (-95) by ring, zpow_add₀ two_ne_zero]
      norm_num [P]; ring
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity), hp, hmN]
    push_cast; ring
  have key : (mN : ℤ) * Q = ((((G.toNat / 2 ^ 63 : ℕ) : ℤ) * 2 ^ 63 + ((G.toNat % 2 ^ 63 : ℕ) : ℤ)) - D.toNat - L * 2 ^ 64) *
      2 ^ 32 + ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℤ) + (J + mN * z) * 2 ^ 96 := by
    have h1 : (mN : ℤ) * Q = (((mN * T : ℕ) : ℤ)) + mN * z * 2 ^ 96 := by
      push_cast; rw [hTQ]; linear_combination (-(mN : ℤ)) * hQz
    rw [h1, hJ, ← hGe, hL]; linear_combination (-2 ^ 32) * hGd
  have key' := congrArg (Int.cast (R := ℝ)) key
  have hε0 : (0 : ℝ) ≤ ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε1 : ((mN * (T % 2 ^ 32) % 2 ^ 32 : ℕ) : ℝ) ≤ 2 ^ 32 := by
    exact_mod_cast (Nat.mod_lt _ (by norm_num)).le
  have hmR : (0 : ℝ) ≤ mN := Nat.cast_nonneg _
  have hm24R : (mN : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm24.le
  generalize G.toNat / 2 ^ 63 = par at key' ⊢
  generalize G.toNat % 2 ^ 63 = gl at key' ⊢
  generalize mN * (T % 2 ^ 32) % 2 ^ 32 = εn at key' hε0 hε1
  have e : |val x| + Real.pi * (D.toNat / 2 ^ 63) - Real.pi / 2 - ((par : ℤ) + 2 * (J + mN * z - L) : ℤ) * Real.pi -
      Real.pi * ((2 * (gl : ℤ) - (2 ^ 63 - 1) : ℤ) / 2 ^ 64) =
      (Real.pi * (εn - 2 ^ 31) - mN * (Real.pi * Q - P)) / 2 ^ 95 := by
    rw [habs]; push_cast at key' ⊢
    linear_combination (Real.pi / 2 ^ 95) * key'
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 95)]
  have h1 : |(mN : ℝ) * (Real.pi * Q - P)| ≤ 2 ^ 24 * Real.pi := by
    rw [abs_mul, abs_of_nonneg hmR]; exact mul_le_mul hm24R hθ (abs_nonneg _) (by positivity)
  have h2 := abs_sub (Real.pi * ((εn : ℝ) - 2 ^ 31)) ((mN : ℝ) * (Real.pi * Q - P))
  have h3 : |Real.pi * ((εn : ℝ) - 2 ^ 31)| ≤ Real.pi * 2 ^ 31 := by
    rw [abs_mul, abs_of_pos hπ]
    have h4 : (2 : ℝ) ^ 32 = 2 * 2 ^ 31 := by norm_num
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith only [hε0], by linarith only [hε1, h4]⟩) hπ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at h1 h2 h3 ⊢
  linarith only [h1, h2, h3]

end Mathri.Special.BesselJ.F32
