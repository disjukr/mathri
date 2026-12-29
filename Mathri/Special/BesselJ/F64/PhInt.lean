/-
The Payne–Hanek reduction of `x` with a phase: a multiple of `2^-56` of `π/128` is added to the 192-bit number of
`Mathri.Sin.d1PHI` before it is cut into the index and the chunks (`phC`, `phC_spec`). `piC` does it for `πa`, whose number is exact.
-/
module

public import Mathri.Sin.F64.PH
import Mathri.Sin.F64.PHR
import Mathri.Sin.F64.NoFma.PHR

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.Sin

set_option exponentiation.threshold 2000

/-- The index and the chunks of `x·128/π + A/2^56`, from the word `ax` of `x`. -/
def phC (A ax : BitVec 64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let w := d1Win (2046#64 - (ax >>> 52))
  let P := d1Prod ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64)
    w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2
  d1Chunks P.1 P.2.1 (P.2.2 + A)

/-- The number that the chunks hold, in units of `2^-157`. -/
def chN (c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) : ℕ :=
  c.1.toNat * 2 ^ 157 + c.2.1.toNat * 2 ^ 104 + c.2.2.1.toNat * 2 ^ 52 + c.2.2.2.toNat

private theorem chunks_nat (a b c : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let G2 := (c + 2 ^ 55) % 2 ^ 64
    G2 / 2 ^ 56 < 256 ∧ G2 * 2 ^ 8 % 2 ^ 64 / 2 ^ 11 < 2 ^ 53 ∧ G2 % 8 * 2 ^ 49 + b / 2 ^ 15 < 2 ^ 52 ∧
      b % 2 ^ 15 * 2 ^ 37 + a / 2 ^ 27 < 2 ^ 52 ∧
      G2 / 2 ^ 56 * 2 ^ 157 + G2 * 2 ^ 8 % 2 ^ 64 / 2 ^ 11 * 2 ^ 104 + (G2 % 8 * 2 ^ 49 + b / 2 ^ 15) * 2 ^ 52 +
        (b % 2 ^ 15 * 2 ^ 37 + a / 2 ^ 27) = G2 * 2 ^ 101 + b * 2 ^ 37 + a / 2 ^ 27 := by
  intro G2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The chunks, on natural numbers. -/
theorem chunks_spec (P0 P1 P2 : BitVec 64) :
    let c := d1Chunks P0 P1 P2
    c.1.toNat < 256 ∧ c.2.1.toNat < 2 ^ 53 ∧ c.2.2.1.toNat < 2 ^ 52 ∧ c.2.2.2.toNat < 2 ^ 52 ∧
      chN c = (P2.toNat + 2 ^ 55) % 2 ^ 64 * 2 ^ 101 + P1.toNat * 2 ^ 37 + P0.toNat / 2 ^ 27 := by
  have h := chunks_nat P0.toNat P1.toNat P2.toNat P0.isLt P1.isLt
  have hG2 : (P2 + 0x80000000000000#64).toNat = (P2.toNat + 2 ^ 55) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
  simp only [] at h
  rw [← hG2] at h ⊢
  unfold chN d1Chunks
  simp only []
  generalize P2 + 0x80000000000000#64 = G2 at h ⊢
  have hl := G2.isLt
  have e1 : ((G2 >>> 56).setWidth 32).toNat = G2.toNat / 2 ^ 56 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : ((G2 <<< 8) >>> 11).toNat = G2.toNat * 2 ^ 8 % 2 ^ 64 / 2 ^ 11 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e3 : (((G2 &&& 7#64) <<< 49) + (P1 >>> 15)).toNat = G2.toNat % 8 * 2 ^ 49 + P1.toNat / 2 ^ 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := P1.isLt
    omega
  have e4 : (((P1 &&& 0x7fff#64) <<< 37) + (P0 >>> 27)).toNat = P1.toNat % 2 ^ 15 * 2 ^ 37 + P0.toNat / 2 ^ 27 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (0x7fff#64).toNat = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := P0.isLt
    omega
  rw [e1, e2, e3, e4]
  exact h

private theorem top_nat {k n2 n1 n0 G : ℕ} (h1 : k = G / 2 ^ 184) (h2 : n2 = G % 2 ^ 184 / 2 ^ 131)
    (h3 : n1 = G % 2 ^ 184 / 2 ^ 79 % 2 ^ 52) (h4 : n0 = G % 2 ^ 184 / 2 ^ 27 % 2 ^ 52) :
    k * 2 ^ 157 + n2 * 2 ^ 104 + n1 * 2 ^ 52 + n0 = G / 2 ^ 27 := by omega

private theorem shift_nat {p A b a0 N N' : ℕ} (hN : N = (p + 2 ^ 55) % 2 ^ 64 * 2 ^ 101 + b * 2 ^ 37 + a0)
    (hN' : N' = ((p + A) % 2 ^ 64 + 2 ^ 55) % 2 ^ 64 * 2 ^ 101 + b * 2 ^ 37 + a0) :
    ∃ j : ℤ, (N' : ℤ) = N + A * 2 ^ 101 - j * 2 ^ 165 := by
  refine ⟨((p + 2 ^ 55) % 2 ^ 64 + A) / 2 ^ 64, ?_⟩
  omega

/-- The value of the chunks: `V = (N mod 2^157)/2^157 - 1/2`. -/
noncomputable def chV (c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) : ℝ :=
  (c.2.1.toNat : ℝ) / 2 ^ 53 - 1 / 2 + c.2.2.1.toNat / 2 ^ 105 + c.2.2.2.toNat / 2 ^ 157

theorem chN_real (c : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) : (chN c : ℝ) / 2 ^ 157 = c.1.toNat + (chV c + 1 / 2) := by
  unfold chN chV; push_cast; field_simp; ring

set_option maxRecDepth 20000 in
/-- **The reduction with a phase**: `a/2^56` in units of `π/128`, `A ≡ a (mod 2^64)`. -/
theorem phC_spec {ax A : BitVec 64} {a : ℤ} (hA : ∃ i : ℤ, (A.toNat : ℤ) = a + i * 2 ^ 64) (he1 : 997 ≤ ax.toNat / 2 ^ 52)
    (he2 : ax.toNat / 2 ^ 52 ≤ 2046) {X : ℝ}
    (hX : X = ((2 ^ 52 + ax.toNat % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((ax.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075)) :
    let c := phC A ax
    c.1.toNat < 256 ∧ c.2.1.toNat < 2 ^ 53 ∧ c.2.2.1.toNat < 2 ^ 52 ∧ c.2.2.2.toNat < 2 ^ 52 ∧
      ∃ K ε : ℝ, (∃ i : ℤ, K = c.1.toNat + 256 * i) ∧ 0 ≤ ε ∧ ε ≤ 1 / 2 ^ 130 ∧ X * (128 / Real.pi) + a / 2 ^ 56 = K + chV c + ε := by
  intro c
  obtain ⟨k1, k2, k3, k4⟩ := d1PH_int ax he1 he2
  obtain ⟨K, hK, hid⟩ := d1_ident (ax.toNat % 2 ^ 52 + 2 ^ 52) d1Bn (2046 - ax.toNat / 2 ^ 52)
  have hG := Nat.mod_lt ((ax.toNat % 2 ^ 52 + 2 ^ 52) * (d1Bn / 2 ^ (2046 - ax.toNat / 2 ^ 52) % 2 ^ 192) + 2 ^ 183)
    (show 2 ^ 192 > 0 by positivity)
  generalize ((ax.toNat % 2 ^ 52 + 2 ^ 52) * (d1Bn / 2 ^ (2046 - ax.toNat / 2 ^ 52) % 2 ^ 192) + 2 ^ 183) % 2 ^ 192 = G
    at k1 k2 k3 k4 hK hid hG
  have top : chN (d1PHI ax) = G / 2 ^ 27 := top_nat k1 k2 k3 k4
  clear k1 k2 k3 k4
  have hf := Nat.mod_lt ax.toNat (show 2 ^ 52 > 0 by norm_num)
  unfold d1PHI at top
  have hc : c = phC A ax := rfl
  unfold phC at hc
  simp only [] at top hc
  generalize d1Prod ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) (d1Win (2046#64 - (ax >>> 52))).1
    (d1Win (2046#64 - (ax >>> 52))).2.1 (d1Win (2046#64 - (ax >>> 52))).2.2.1 (d1Win (2046#64 - (ax >>> 52))).2.2.2.1
    (d1Win (2046#64 - (ax >>> 52))).2.2.2.2.1 (d1Win (2046#64 - (ax >>> 52))).2.2.2.2.2 = P at top hc
  have s1 := (chunks_spec P.1 P.2.1 P.2.2).2.2.2.2
  obtain ⟨b1, b2, b3, b4, s2⟩ := chunks_spec P.1 P.2.1 (P.2.2 + A)
  rw [← hc] at b1 b2 b3 b4 s2
  refine ⟨b1, b2, b3, b4, ?_⟩
  rw [BitVec.toNat_add] at s2
  obtain ⟨j, hj⟩ := shift_nat s1 s2
  rw [top] at hj
  clear s1 s2 hc top
  obtain ⟨i, hi⟩ := hA
  generalize ax.toNat / 2 ^ 52 = E at *
  generalize ax.toNat % 2 ^ 52 = f at *
  have hL := Nat.mod_lt G (show 2 ^ 184 > 0 by positivity)
  have hkG : ∃ q : ℕ, K = G / 2 ^ 184 + 256 * q := ⟨K / 256, by omega⟩
  obtain ⟨q, hq⟩ := hkG
  have hpow : (2 : ℝ) ^ ((E : ℤ) - 1075) * 128 * 2 ^ (2046 - E) * 2 ^ 184 = 2 ^ 1162 := by
    have h : (2 : ℝ) ^ ((E : ℤ) - 1075) * 2 ^ (7 : ℤ) * 2 ^ (((2046 - E : ℕ) : ℤ)) * 2 ^ (184 : ℤ) = 2 ^ (1162 : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [zpow_natCast, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at h
    rw [show (2 : ℝ) ^ (184 : ℤ) = 2 ^ (184 : ℕ) from zpow_natCast 2 184,
      show (2 : ℝ) ^ (1162 : ℤ) = 2 ^ (1162 : ℕ) from zpow_natCast 2 1162] at h
    exact h
  have hX' : X * 128 * 2 ^ (2046 - E) * 2 ^ 184 = ((f + 2 ^ 52 : ℕ) : ℝ) * 2 ^ 1162 := by
    rw [hX, ← hpow, add_comm (2 ^ 52) f]; ring
  have hid' : ((f + 2 ^ 52 : ℕ) : ℝ) * d1Bn + 2 ^ (2046 - E) * (2 ^ 184 / 2) =
      K * (2 ^ (2046 - E) * 2 ^ 184) + (G % 2 ^ 184 : ℕ) * 2 ^ (2046 - E) +
        ((f + 2 ^ 52 : ℕ) : ℝ) * ((d1Bn % 2 ^ (2046 - E) : ℕ) : ℝ) := by
    generalize G % 2 ^ 184 = L at hid ⊢
    have h := congrArg (fun n : ℕ => (n : ℝ)) hid
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [show (2 : ℝ) ^ 184 / 2 = 2 ^ 183 by norm_num]
    push_cast
    linarith only [h]
  obtain ⟨ε, hε0, hε1, hred⟩ := d1PH_red (T := 2 ^ 1162) (A := 2 ^ 184) (by positivity) hX'
    d1Bn_bounds.1 d1Bn_bounds.2 hid' (Nat.mod_lt _ (by positivity)) (by omega)
  clear hid hid' hX' hpow hX
  -- the parts of `G`
  have g1 : G = G / 2 ^ 184 * 2 ^ 184 + G % 2 ^ 184 := (Nat.div_add_mod' G (2 ^ 184)).symm
  have g2 : G = G / 2 ^ 27 * 2 ^ 27 + G % 2 ^ 27 := (Nat.div_add_mod' G (2 ^ 27)).symm
  have g3 := Nat.mod_lt G (show 2 ^ 27 > 0 by positivity)
  generalize G / 2 ^ 184 = k at g1 hq
  generalize G % 2 ^ 184 = L at g1 hred
  generalize G / 2 ^ 27 = N at g2 hj
  generalize G % 2 ^ 27 = ρ at g2 g3
  have g1' : (G : ℝ) = k * 2 ^ 184 + L := by exact_mod_cast g1
  have g2' : (G : ℝ) = N * 2 ^ 27 + ρ := by exact_mod_cast g2
  have g3' : (ρ : ℝ) ≤ 2 ^ 27 := by exact_mod_cast g3.le
  have hj' : (chN c : ℝ) = N + A.toNat * 2 ^ 101 - j * 2 ^ 165 := by exact_mod_cast hj
  have hi' : (A.toNat : ℝ) = a + i * 2 ^ 64 := by exact_mod_cast hi
  have hq' : (K : ℝ) = k + 256 * q := by exact_mod_cast hq
  have cr := chN_real c
  refine ⟨c.1.toNat + 256 * ((q + j - i : ℤ) : ℝ), ε + ρ / 2 ^ 184, ⟨_, rfl⟩, by positivity, ?_, ?_⟩
  · have : (ρ : ℝ) / 2 ^ 184 ≤ 2 ^ 27 / 2 ^ 184 := div_le_div_of_nonneg_right g3' (by positivity)
    refine (add_le_add hε1 this).trans (by norm_num)
  · have e : (chV c : ℝ) = (chN c : ℝ) / 2 ^ 157 - c.1.toNat - 1 / 2 := by linarith only [cr]
    rw [e, hj', hi']
    have h2 : X * (128 / Real.pi) = K + L / 2 ^ 184 - 1 / 2 + ε := by linarith only [hred]
    have h3 : (L : ℝ) = N * 2 ^ 27 + ρ - k * 2 ^ 184 := by linarith only [g1', g2']
    rw [h2, h3, hq']
    push_cast
    ring

/-! ## `πa` -/

/-- The index and the chunks of `128·x + A/2^56`, from the word `ax` of `x`. -/
def piC (A ax : BitVec 64) : BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let s := (ax >>> 52) - 1012#64
  let m := (ax &&& 0xfffffffffffff#64) + 0x10000000000000#64
  d1Chunks 0#64 0#64 ((if BitVec.ult s 64#64 then m <<< (s.toNat % 64) else 0#64) + A)

private theorem pi_exp {E m : ℕ} (h : 1012 ≤ E) : (m : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ 63 = ((m * 2 ^ (E - 1012) : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (2 : ℝ) ^ (((1012 + d : ℕ) : ℤ) - 1075) * 2 ^ (63 : ℤ) = 2 ^ (d : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [zpow_natCast, show (2 : ℝ) ^ (63 : ℤ) = 2 ^ (63 : ℕ) from zpow_natCast 2 63] at e
  rw [Nat.add_sub_cancel_left, Nat.cast_mul, mul_assoc, e, Nat.cast_pow, Nat.cast_ofNat]

private theorem mod_nat (M A N : ℕ) (h : N = ((M % 2 ^ 64 + A) % 2 ^ 64 + 2 ^ 55) % 2 ^ 64 * 2 ^ 101) :
    ∃ j : ℤ, (N : ℤ) = (M + A + 2 ^ 55 - j * 2 ^ 64) * 2 ^ 101 := by
  refine ⟨(M + A + 2 ^ 55) / 2 ^ 64, ?_⟩
  omega

/-- **The reduction of `πx` with a phase.** -/
theorem piC_spec {ax A : BitVec 64} {a : ℤ} (hA : ∃ i : ℤ, (A.toNat : ℤ) = a + i * 2 ^ 64) (he1 : 1012 ≤ ax.toNat / 2 ^ 52)
    (he2 : ax.toNat / 2 ^ 52 ≤ 2046) {X : ℝ}
    (hX : X = ((2 ^ 52 + ax.toNat % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((ax.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075)) :
    let c := piC A ax
    c.1.toNat < 256 ∧ c.2.1.toNat < 2 ^ 53 ∧ c.2.2.1.toNat < 2 ^ 52 ∧ c.2.2.2.toNat < 2 ^ 52 ∧
      ∃ K : ℝ, (∃ i : ℤ, K = c.1.toNat + 256 * i) ∧ X * 128 + a / 2 ^ 56 = K + chV c := by
  intro c
  have hs : ((ax >>> 52) - 1012#64).toNat = ax.toNat / 2 ^ 52 - 1012 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  have hm : ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat = 2 ^ 52 + ax.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
    omega
  obtain ⟨b1, b2, b3, b4, h⟩ := chunks_spec 0#64 0#64
    ((if BitVec.ult ((ax >>> 52) - 1012#64) 64#64 then
      ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (((ax >>> 52) - 1012#64).toNat % 64) else 0#64) + A)
  have hc : c = d1Chunks 0#64 0#64 ((if BitVec.ult ((ax >>> 52) - 1012#64) 64#64 then
      ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (((ax >>> 52) - 1012#64).toNat % 64) else 0#64) + A) := rfl
  rw [← hc] at b1 b2 b3 b4 h
  refine ⟨b1, b2, b3, b4, ?_⟩
  clear hc
  have hg : (if BitVec.ult ((ax >>> 52) - 1012#64) 64#64 then
      ((ax &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (((ax >>> 52) - 1012#64).toNat % 64) else 0#64).toNat =
      (2 ^ 52 + ax.toNat % 2 ^ 52) * 2 ^ (ax.toNat / 2 ^ 52 - 1012) % 2 ^ 64 := by
    by_cases h64 : ax.toNat / 2 ^ 52 - 1012 < 64
    · have : BitVec.ult ((ax >>> 52) - 1012#64) 64#64 = true := by
        rw [BitVec.ult, hs]; exact decide_eq_true h64
      rw [ite_eq_left this, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hm, hs, Nat.mod_eq_of_lt h64]
    · have : ¬ BitVec.ult ((ax >>> 52) - 1012#64) 64#64 = true := by
        rw [BitVec.ult, hs]; exact fun h => h64 (of_decide_eq_true h)
      rw [ite_eq_right this]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (not_lt.1 h64)
      rw [hd, pow_add, ← mul_assoc, mul_right_comm, Nat.mul_mod_left]; rfl
  rw [BitVec.toNat_add, hg] at h
  obtain ⟨i, hi⟩ := hA
  have hX' : X * 2 ^ 63 = (((2 ^ 52 + ax.toNat % 2 ^ 52) * 2 ^ (ax.toNat / 2 ^ 52 - 1012) : ℕ) : ℝ) := by
    rw [hX]; exact pi_exp he1
  generalize (2 ^ 52 + ax.toNat % 2 ^ 52) * 2 ^ (ax.toNat / 2 ^ 52 - 1012) = M at h hX'
  have cr := chN_real c
  have hz : ((0#64 : BitVec 64)).toNat = 0 := rfl
  rw [hz, Nat.zero_mul, Nat.add_zero, Nat.zero_div, Nat.add_zero] at h
  obtain ⟨j, hj⟩ := mod_nat M A.toNat _ h
  have hj' : (chN c : ℝ) = (M + A.toNat + 2 ^ 55 - j * 2 ^ 64) * 2 ^ 101 := by exact_mod_cast hj
  have hi' : (A.toNat : ℝ) = a + i * 2 ^ 64 := by exact_mod_cast hi
  refine ⟨c.1.toNat + 256 * ((j - i : ℤ) : ℝ), ⟨_, rfl⟩, ?_⟩
  have e : (chV c : ℝ) = (chN c : ℝ) / 2 ^ 157 - c.1.toNat - 1 / 2 := by linarith only [cr]
  rw [e, hj', hi', ← hX']
  push_cast
  ring

end Mathri.Special.BesselJ.F64
