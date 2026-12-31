/-
`(a+b)·x - a` for binary32 `a`, `b` and `x`: the products are exact in binary64, their sum is by 2Sum, and the error of the difference is
relative (`lam_near`).
-/
module

public import Mathri.F64.Cvt
public import Mathri.Special.GammaInc.Rel
import Mathri.F64.TwoSum
import Mathri.F64.FastSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc

def lamF (A B X : Binary64) : Binary64 :=
  let P := X * B
  let Q := X * A
  let H := P + Q
  let U := H - P
  (H - A) + ((P - (H - U)) + (Q - U))

private theorem big : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem prod_grid {u v : Binary32} (hu : F32.Fin32 u) (hv : F32.Fin32 v) : OnGrid (F32.val u * F32.val v) := by
  obtain ⟨m, e, h1, h2, h3⟩ := F32.onGrid_val hu
  obtain ⟨n, d, k1, k2, k3⟩ := F32.onGrid_val hv
  rw [h1, k1, show (m : ℝ) * 2 ^ e * (n * 2 ^ d) = ((m * n : ℤ) : ℝ) * 2 ^ (e + d) by rw [zpow_add₀ (by norm_num)]; push_cast; ring]
  refine onGrid_of_int _ _ ?_ (by omega)
  rw [abs_mul]
  calc |m| * |n| ≤ 2 ^ 24 * 2 ^ 24 := mul_le_mul h2.le k2.le (abs_nonneg _) (by norm_num)
    _ < 2 ^ 53 := by norm_num

theorem mul149 {u : Binary32} (hu : F32.Fin32 u) : ∃ m : ℤ, F32.val u = m * (1 / 2 ^ 149) := by
  obtain ⟨m, e, h1, -, h3⟩ := F32.onGrid_val hu
  refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
  rw [h1]; push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num), show (2 : ℝ) ^ (149 : ℤ) = 2 ^ 149 by norm_cast]
  field_simp

/-- `(a+b)·x - a` is 0 or not tiny. -/
theorem lam_grid {a b x : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b) (hx : F32.Fin32 x) :
    (F32.val a + F32.val b) * F32.val x - F32.val a = 0 ∨ 1 / 2 ^ 300 ≤ |(F32.val a + F32.val b) * F32.val x - F32.val a| := by
  obtain ⟨m, hm⟩ := mul149 ha
  obtain ⟨n, hn⟩ := mul149 hb
  obtain ⟨k, hk⟩ := mul149 hx
  have e : (F32.val a + F32.val b) * F32.val x - F32.val a = (((m + n) * k - m * 2 ^ 149 : ℤ) : ℝ) * (1 / 2 ^ 298) := by
    rw [hm, hn, hk]; push_cast; ring
  rw [e]
  rcases eq_or_ne ((m + n) * k - m * 2 ^ 149) 0 with h | h
  · left; rw [h]; simp
  · right
    have : (1 : ℝ) ≤ |(((m + n) * k - m * 2 ^ 149 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 298)]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right this (by positivity))

/-- **`(a+b)·x - a`**, both products exact. -/
theorem lam_near' {A B X : Binary64} {α β ξ : ℝ} (hA : Fin64 A ∧ val A = α) (hB : Fin64 B ∧ val B = β) (hX : Fin64 X ∧ val X = ξ)
    (gP : OnGrid (ξ * β)) (gQ : OnGrid (ξ * α)) (a0 : 0 < α) (b0 : 0 < β) (x0 : 0 < ξ) (a1 : α ≤ 2 ^ 128) (b1 : β ≤ 2 ^ 128) (x1 : ξ ≤ 1) :
    Fin64 (lamF A B X) ∧ |val (lamF A B X) - ((α + β) * ξ - α)| ≤ 3 / 2 ^ 53 * |(α + β) * ξ - α| + 1 / 2 ^ 1000 ∧
    ((α + β) * ξ - α = 0 → val (lamF A B X) = 0) := by
  obtain ⟨fA, vA⟩ := hA
  obtain ⟨fB, vB⟩ := hB
  obtain ⟨fX, vX⟩ := hX
  have gA := onGrid_val fA
  rw [vA] at gA
  have p0 : 0 < ξ * β := by positivity
  have q0 : 0 < ξ * α := by positivity
  have p1 : ξ * β ≤ 2 ^ 128 := (mul_le_of_le_one_left b0.le x1).trans b1
  have q1 : ξ * α ≤ 2 ^ 128 := (mul_le_of_le_one_left a0.le x1).trans a1
  have B1 : (2 : ℝ) ^ 140 = 4096 * 2 ^ 128 := by norm_num
  have w : (1 : ℝ) ≤ 2 ^ 128 := one_le_pow₀ (by norm_num)
  have fP : Fin64 (X * B) := mul_fin fX fB (by rw [vX, vB, abs_of_pos p0]; linarith only [p1, B1, big, w])
  have vP : val (X * B) = ξ * β := by rw [mul_exact fP (by rw [vX, vB]; exact gP), vX, vB]
  have fQ : Fin64 (X * A) := mul_fin fX fA (by rw [vX, vA, abs_of_pos q0]; linarith only [q1, B1, big, w])
  have vQ : val (X * A) = ξ * α := by rw [mul_exact fQ (by rw [vX, vA]; exact gQ), vX, vA]
  -- roundings
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η1 : η ≤ 1 / 2 ^ 1010 := by norm_num [η]
  have hη : (1 : ℝ) / 2 ^ 1010 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have E := fun z : ℝ => roundAt_err z
  rw [u0] at E
  have T := twoSum_real gP gQ
  simp only at T
  set S := Model.roundAt fmt (ξ * β + ξ * α) with hS
  have e1 := E (ξ * β + ξ * α)
  rw [← hS, abs_of_pos (add_pos p0 q0)] at e1
  obtain ⟨e2, e3⟩ := abs_le.1 e1
  have S0 : 0 ≤ S := by
    have := Model.roundAt_mono fmt (add_pos p0 q0).le
    rwa [roundAt_of_onGrid onGrid_zero] at this
  have S1 : S ≤ 3 * 2 ^ 128 := by linarith only [e3, p1, q1, η1, hη, w]
  have fH : Fin64 (X * B + X * A) := add_fin fP fQ (by
    rw [vP, vQ, abs_of_pos (add_pos p0 q0)]; linarith only [p1, q1, B1, big, w])
  have vH : val (X * B + X * A) = S := by rw [add_val fH, vP, vQ]
  have k : ∀ {z c : ℝ}, |z| ≤ c → |Model.roundAt fmt z| ≤ 2 * c + 1 := fun {z c} h => by
    have := E z
    have t := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
    have := abs_nonneg z
    linarith only [‹|Model.roundAt fmt z - z| ≤ _›, t, h, this, η1, hη]
  have fU : Fin64 (X * B + X * A - X * B) := sub_fin fH fP (by
    rw [vH, vP, abs_le]; constructor <;> linarith only [S0, S1, p0, p1, B1, big, w])
  have vU := sub_val fU
  rw [vH, vP] at vU
  set U := Model.roundAt fmt (S - ξ * β)
  have U1 : |U| ≤ 2 * (4 * 2 ^ 128) + 1 := k (by rw [abs_le]; constructor <;> linarith only [S0, S1, p0, p1, w])
  obtain ⟨U2, U3⟩ := abs_le.1 U1
  have fV : Fin64 (X * B + X * A - (X * B + X * A - X * B)) := sub_fin fH fU (by
    rw [vH, vU, abs_le]; constructor <;> linarith only [S0, S1, U2, U3, B1, big, w])
  have vV := sub_val fV
  rw [vH, vU] at vV
  set V := Model.roundAt fmt (S - U)
  have V1 : |V| ≤ 2 * (13 * 2 ^ 128) + 1 := k (by rw [abs_le]; constructor <;> linarith only [S0, S1, U2, U3, w])
  obtain ⟨V2, V3⟩ := abs_le.1 V1
  have fW := sub_fin fP fV (by rw [vP, vV, abs_le]; constructor <;> linarith only [p0, p1, V2, V3, B1, big, w])
  have vW := sub_val fW
  rw [vP, vV] at vW
  have W1 : |Model.roundAt fmt (ξ * β - V)| ≤ 2 * (29 * 2 ^ 128) + 1 := k (by rw [abs_le]; constructor <;> linarith only [p0, p1, V2, V3, w])
  have fZ := sub_fin fQ fU (by rw [vQ, vU, abs_le]; constructor <;> linarith only [q0, q1, U2, U3, B1, big, w])
  have vZ := sub_val fZ
  rw [vQ, vU] at vZ
  have Z1 : |Model.roundAt fmt (ξ * α - U)| ≤ 2 * (11 * 2 ^ 128) + 1 := k (by rw [abs_le]; constructor <;> linarith only [q0, q1, U2, U3, w])
  have fL := add_fin fW fZ (by
    rw [vW, vZ]; refine (abs_add_le _ _).trans ?_
    linarith only [W1, Z1, B1, big, w])
  have vL := add_val fL
  rw [vW, vZ, T] at vL
  -- `H - a`
  have fG := sub_fin fH fA (by rw [vH, vA, abs_le]; constructor <;> linarith only [S0, S1, a0, a1, B1, big, w])
  have vG := sub_val fG
  rw [vH, vA] at vG
  have G1 : |Model.roundAt fmt (S - α)| ≤ 2 * (4 * 2 ^ 128) + 1 := k (by rw [abs_le]; constructor <;> linarith only [S0, S1, a0, a1, w])
  have fD := add_fin fG fL (by
    rw [vG, vL]; refine (abs_add_le _ _).trans ?_
    have : |ξ * β + ξ * α - S| ≤ 6 * 2 ^ 128 := by rw [abs_le]; constructor <;> linarith only [S0, S1, p0, q0, p1, q1, w]
    linarith only [G1, this, B1, big, w])
  refine ⟨fD, ?_, fun h0 => ?_⟩
  swap
  · change val (_ + _) = 0
    have q : ξ * β + ξ * α = α := by linarith only [h0]
    have S' : S = α := by rw [hS, q]; exact roundAt_of_onGrid gA
    rw [add_val fD, vG, vL, S', q, sub_self, roundAt_of_onGrid onGrid_zero, add_zero, roundAt_of_onGrid onGrid_zero]
  change |val (_ + _) - _| ≤ _
  rw [add_val fD, vG, vL]
  -- the error of `H - a` is relative to the result
  have hd : (α + β) * ξ - α = (S - α) + (ξ * β + ξ * α - S) := by ring
  rw [hd]
  set d := (S - α) + (ξ * β + ξ * α - S) with hd'
  have g : |Model.roundAt fmt (S - α) - (S - α)| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * |d| + 2 * η := by
    have η0 : 0 ≤ η := by unfold η; positivity
    by_cases c : S ≤ 2 * α ∧ α ≤ 2 * S
    · rw [sterbenz (onGrid_roundAt _) gA c.1 c.2, sub_self, abs_zero]; positivity
    · have hs : S ≤ 2 * |S - α| := by
        rcases not_and_or.1 c with h | h
        · rw [abs_of_nonneg (by linarith only [h, a0])]; linarith only [h]
        · rw [abs_of_nonpos (by linarith only [h, S0])]; linarith only [h, S0]
      have h1 := E (S - α)
      have h2 : |ξ * β + ξ * α - S| ≤ 1 / 2 ^ 52 * |S - α| * (1 + 1 / 2 ^ 51) + 2 * η := by
        rw [abs_sub_comm] at e1
        linarith only [e1, e2, hs, η0, abs_nonneg (S - α)]
      have h3 : |S - α| ≤ |d| + |ξ * β + ξ * α - S| := by
        have := abs_sub d (ξ * β + ξ * α - S)
        rwa [hd', add_sub_cancel_right] at this
      linarith only [h1, h2, h3, η0, abs_nonneg d]
  have h1 := E (Model.roundAt fmt (S - α) + (ξ * β + ξ * α - S))
  have h2 := abs_sub_le (Model.roundAt fmt (Model.roundAt fmt (S - α) + (ξ * β + ξ * α - S))) (Model.roundAt fmt (S - α) + (ξ * β + ξ * α - S)) d
  have h3 : Model.roundAt fmt (S - α) + (ξ * β + ξ * α - S) - d = Model.roundAt fmt (S - α) - (S - α) := by rw [hd']; ring
  rw [h3] at h2
  have h4 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (S - α) + (ξ * β + ξ * α - S)) d
  rw [h3] at h4
  have η2 : 5 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have η0 : 0 ≤ η := by unfold η; positivity
  linarith only [g, h1, h2, h4, η2, η0, abs_nonneg d]

theorem lam_near {a b x : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b) (hx : F32.Fin32 x) (a0 : 0 < F32.val a) (b0 : 0 < F32.val b)
    (x0 : 0 < F32.val x) (a1 : F32.val a ≤ 2 ^ 128) (b1 : F32.val b ≤ 2 ^ 128) (x1 : F32.val x ≤ 1) :
    Fin64 (lamF (extF a) (extF b) (extF x)) ∧ |val (lamF (extF a) (extF b) (extF x)) - ((F32.val a + F32.val b) * F32.val x - F32.val a)| ≤
      3 / 2 ^ 53 * |(F32.val a + F32.val b) * F32.val x - F32.val a| + 1 / 2 ^ 1000 ∧
    ((F32.val a + F32.val b) * F32.val x - F32.val a = 0 → val (lamF (extF a) (extF b) (extF x)) = 0) :=
  lam_near' (ext_spec ha) (ext_spec hb) (ext_spec hx) (prod_grid hx hb) (prod_grid hx ha) a0 b0 x0 a1 b1 x1

end Mathri.Special.BetaincReg.F32
