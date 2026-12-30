/-
The sum of the program below the transition (`sum_ok`), and the value where the exponent is not far (`near_ok`).
-/
module

public import Mathri.Special.BesselN.F64.ExpVal
public import Mathri.Special.BesselN.F64.ExpForm
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselN.F64.ExpFit

/-- What the sum is: `A` against its factors, `k` the exponent in units of `log 2/64`. -/
structure Sm (y : Bool) (A eh el r e P : ℝ) (k : ℤ) (a d Ev T : ℝ) : Prop where
  k1 : |k| ≤ 92334
  kd : |(k : ℝ) - eh * 64 / Real.log 2| ≤ 51 / 100
  d1 : |d| ≤ 58 / 10000
  de : |d - (eh + el - k * (Real.log 2 / 64))| ≤ 3 / 100 / 2 ^ 53
  T1 : T = 2 ^ (((k % 64 : ℤ) : ℝ) / 64)
  g0 : 1 / 2 ^ 18 ≤ √(1 / r) * cam y
  g1 : √(1 / r) * cam y ≤ 1
  ae : |a - sgV y * (√(1 / r) * cam y)| ≤ 358 / 100 / 2 ^ 53 * (√(1 / r) * cam y)
  Ee : |1 + Ev - P| ≤ (e + 5 / 16 * r) / 2 ^ 53
  A1 : |A| ≤ 5
  Ae : |A - a * T * (Real.exp d * (1 + Ev))| ≤ 1 / 4 / 2 ^ 53 * (|a| * T)
  A0 : 1 / 2 ^ 19 ≤ sgV y * A
  Tl : 1 ≤ T

theorem sg_abs (y : Bool) : |sgV y| = 1 := by cases y <;> simp [sgV]
theorem sg_sq (y : Bool) : sgV y * sgV y = 1 := by cases y <;> simp [sgV]

theorem sum_ok (b y : Bool) {G : GeoV} {c : Binary64 × Binary64} {r e P : ℝ} (hu : Rl G.u (1 / r) (201 / 100)) (r0 : 1 ≤ r) (r1 : r ≤ 2 ^ 31) (fh : Fin64 c.1) (fl : Fin64 c.2)
    (hh : |val c.1| ≤ 1000) (hl : |val c.2| ≤ 1 / 2 ^ 12) (e4 : e ≤ 4) (hP : |P - 1| ≤ 1 / 32) (fE : Fin64 (serV b y (cellN G.g G.u) G.g G.w))
    (hE : |1 + val (serV b y (cellN G.g G.u) G.g G.w) - P| ≤ (e + 5 / 16 * r) / 2 ^ 53) :
    Fin64 (suV b y G c).1 ∧ Fin64 (suV b y G c).2 ∧ ∃ (k : ℤ) (a d Ev T : ℝ), (ExecFloat.Binary.toNatBits (kwV c.1) : ℤ) % 2 ^ 52 = 2 ^ 51 + k ∧
      Sm y (val (suV b y G c).1 + val (suV b y G c).2) (val c.1) (val c.2) r e P k a d Ev T := by
  obtain ⟨k, k1, kb, fd, kd, d1, de⟩ := dl_ok b fh fl hh hl
  have rp : 0 < r := by linarith only [r0]
  obtain ⟨fa, ae, g0, g1⟩ := am_ok y hu (by rw [div_le_div_iff₀ (by positivity) rp]; linarith only [r1]) (by rw [div_le_one₀ rp]; exact r0)
  have i64 : (kbV c.1).toNat % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have ki := (kb_ok kb k1).2
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := th_ok i64
  have ge : |sgV y * (√(1 / r) * cam y)| = √(1 / r) * cam y := by rw [abs_mul, sg_abs, one_mul, abs_of_pos (by linarith only [g0, show (0 : ℝ) < 1 / 2 ^ 18 by positivity])]
  have ae' : |val (amV y G.u) - sgV y * (√(1 / r) * cam y)| ≤ 358 / 100 / 2 ^ 53 * (√(1 / r) * cam y) := ae
  have q := abs_sub_abs_le_abs_sub (val (amV y G.u)) (sgV y * (√(1 / r) * cam y))
  have q' := abs_sub_abs_le_abs_sub (sgV y * (√(1 / r) * cam y)) (val (amV y G.u))
  rw [abs_sub_comm] at q'
  rw [ge] at q q'
  have E1 : |val (serV b y (cellN G.g G.u) G.g G.w)| ≤ 32 / 1000 := by
    have t := abs_add_le (1 + val (serV b y (cellN G.g G.u) G.g G.w) - P) (P - 1)
    rw [show ∀ u v : ℝ, 1 + u - v + (v - 1) = u from fun u v => by ring] at t
    linarith only [t, hE, hP, r1, e4]
  obtain ⟨g2, g3, A1, Ae⟩ := se_ok b fd d1 fa (by linarith only [q, ae', g1]) (by linarith only [q', ae', g0]) fE E1 f1 f2 h1 h2 h3 h4
  have T1 : (1 : ℝ) ≤ 2 ^ ((((kbV c.1).toNat % 64 : ℕ) : ℝ) / 64) := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨g2, g3, k, _, _, _, _, kb, ⟨k1, kd, d1, de, ?_, g0, g1, ae', hE, A1, Ae, ?_, T1⟩⟩
  · rw [← ki]; push_cast; rfl
  · -- the sign and the size
    change |val (suV b y G c).1 + val (suV b y G c).2 - _| ≤ _ at Ae
    generalize (2 : ℝ) ^ ((((kbV c.1).toNat % 64 : ℕ) : ℝ) / 64) = T at *
    generalize val (suV b y G c).1 + val (suV b y G c).2 = A at *
    generalize val (serV b y (cellN G.g G.u) G.g G.w) = Ev at *
    generalize val (amV y G.u) = a at *
    generalize val (dlV b c.1 c.2) = d at *
    generalize √(1 / r) * cam y = g at *
    have G0 : 0 < g := by linarith only [g0, show (0 : ℝ) < 1 / 2 ^ 18 by positivity]
    have s1 := sg_abs y
    have sa : g * (99 / 100) ≤ sgV y * a := by
      have h := (abs_le.1 (show |sgV y * (a - sgV y * g)| ≤ 358 / 100 / 2 ^ 53 * g by rw [abs_mul, s1, one_mul]; exact ae')).1
      rw [mul_sub, ← mul_assoc, sg_sq, one_mul] at h; linarith only [h, G0]
    have aa : |a| ≤ g * (101 / 100) := by linarith only [q, ae', G0]
    have h := (abs_le.1 (show |sgV y * (A - a * T * (Real.exp d * (1 + Ev)))| ≤ 1 / 4 / 2 ^ 53 * (|a| * T) by rw [abs_mul, s1, one_mul]; exact Ae)).1
    have D : 9 / 10 ≤ Real.exp d * (1 + Ev) := by
      have a1 : 994 / 1000 ≤ Real.exp d := by linarith only [Real.add_one_le_exp d, (abs_le.1 d1).1]
      refine le_trans (by norm_num) (mul_le_mul a1 (by linarith only [(abs_le.1 E1).1] : 968 / 1000 ≤ 1 + Ev) (by norm_num) (Real.exp_pos d).le)
    have gT : g ≤ g * T := le_mul_of_one_le_right G0.le T1
    have T0 : 0 < T := by linarith only [T1]
    have m1 := mul_le_mul (mul_le_mul_of_nonneg_right sa T0.le) D (by norm_num) (mul_nonneg (le_trans (by positivity) sa) T0.le)
    have m2 := mul_le_mul_of_nonneg_right aa T0.le
    linarith only [h, m1, m2, gT, g0, G0]

/-- `2^(k/64)` by the exponent and the entry of the table. -/
theorem two_split (k : ℤ) : Real.exp (k * (Real.log 2 / 64)) = 2 ^ (k / 64) * 2 ^ (((k % 64 : ℤ) : ℝ) / 64) := by
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  have : (k : ℝ) = 64 * ((k / 64 : ℤ) : ℝ) + ((k % 64 : ℤ) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod k 64).symm
  rw [this]; ring

/-- The value in the factors of the sum. -/
theorem amp_split (y : Bool) {n x d er : ℝ} {k : ℤ} (h : er = -sgV y * etaE n x - k * (Real.log 2 / 64) - d) :
    ampE y n x = 2 ^ (k / 64) * (√(1 / rE n x) * cam y * 2 ^ (((k % 64 : ℤ) : ℝ) / 64) * Real.exp d * Real.exp er) := by
  have e : Real.exp (-sgV y * etaE n x) = Real.exp (k * (Real.log 2 / 64)) * Real.exp d * Real.exp er := by rw [← Real.exp_add, ← Real.exp_add, h]; congr 1; ring
  rw [ampE, aE, e, two_split]; ring

/-- Below the limit of the exponent. -/
theorem near_ok {y : Bool} {A eh el r e P a d Ev T n x f D δ κ : ℝ} {k : ℤ} (S : Sm y A eh el r e P k a d Ev T) (er : r = rE n x) (r0 : 1 ≤ r) (r1 : r ≤ 2 ^ 31)
    (e0 : 0 ≤ e) (hP : |P - 1| ≤ 1 / 32) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 3) (η0 : 0 ≤ etaE n x) (η1 : etaE n x ≤ 1000)
    (he : |eh + el - -sgV y * etaE n x| ≤ 403 / 100000 / 2 ^ 53 * (etaE n x + r))
    (hf : |f - sgV y * (ampE y n x * P)| ≤ δ / 2 ^ 53 * (ampE y n x * P)) (hD : κ * r * |f| ≤ D)
    (B : 3841 / 1000 + 10324 / 10000 * e + 3227 / 10000 * r + 10001 / 10000 * zE (etaE n x) r + 10001 / 10000 * δ ≤ 9899 / 10000 * (κ * r)) :
    |2 ^ (k / 64) * A - f| ≤ 99 / 100 * (1 / 2 ^ 53 * D) ∧ 2 ^ (k / 64) * (1 / 2 ^ 20) ≤ |f| ∧ sgV y * f = |f| := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = -sgV y * etaE n x - k * (Real.log 2 / 64) - d := ⟨_, rfl⟩
  have sp := amp_split y hε
  have p2 : (0 : ℝ) < 2 ^ (k / 64) := by positivity
  rw [← er, ← S.T1] at sp
  have hz : |ε| ≤ zE (etaE n x) r / 2 ^ 53 := by
    have t := abs_add_le (-(d - (eh + el - k * (Real.log 2 / 64)))) (-(eh + el - -sgV y * etaE n x))
    rw [abs_neg, abs_neg, show -(d - (eh + el - k * (Real.log 2 / 64))) + -(eh + el - -sgV y * etaE n x) = ε by rw [hε]; ring] at t
    rw [zE]; linarith only [t, he, S.de, η0, r0]
  have z0 : 0 ≤ zE (etaE n x) r := by rw [zE]; linarith only [η0, r0]
  have z1 : zE (etaE n x) r ≤ 2 ^ 25 := by rw [zE]; linarith only [η1, r1]
  obtain ⟨V, hV⟩ : ∃ V, f = 2 ^ (k / 64) * V := ⟨f / 2 ^ (k / 64), by field_simp⟩
  have G0 : 0 < √(1 / r) * cam y := lt_of_lt_of_le (by positivity) S.g0
  have T0 : 0 < T := by linarith only [S.Tl]
  have hV' : |V - sgV y * (√(1 / r) * cam y * T * Real.exp d * Real.exp ε * P)| ≤ δ / 2 ^ 53 * (√(1 / r) * cam y * T * Real.exp d * Real.exp ε * P) := by
    refine le_of_mul_le_mul_left ?_ p2
    rw [← abs_of_pos p2, ← abs_mul, abs_of_pos p2]
    rw [sp, hV] at hf
    refine (le_of_eq (congrArg _ (by ring))).trans (hf.trans (le_of_eq (by ring)))
  have c := comb (sg_abs y) G0 T0 S.d1 (by linarith only [r0]) e0 z0 z1 δ0 δ1 S.ae S.Ae hP S.Ee hz hV' B
  have af : |f| = 2 ^ (k / 64) * |V| := by rw [hV, abs_mul, abs_of_pos p2]
  -- the size of the value
  have M : 1 / 2 ^ 19 ≤ √(1 / r) * cam y * T * Real.exp d * Real.exp ε * P := by
    have a1 : 994 / 1000 ≤ Real.exp d := by linarith only [Real.add_one_le_exp d, (abs_le.1 S.d1).1]
    have a2 : 999 / 1000 ≤ Real.exp ε := by linarith only [Real.add_one_le_exp ε, (abs_le.1 hz).1, z1]
    have a3 : 31 / 32 ≤ P := by linarith only [(abs_le.1 hP).1]
    have b1 := mul_le_mul S.g0 S.Tl (by norm_num) G0.le
    have b2 := mul_le_mul b1 a1 (by norm_num) (mul_pos G0 T0).le
    have b3 := mul_le_mul b2 a2 (by norm_num) (mul_pos (mul_pos G0 T0) (Real.exp_pos d)).le
    exact le_trans (by norm_num) (mul_le_mul b3 a3 (by norm_num) (mul_pos (mul_pos (mul_pos G0 T0) (Real.exp_pos d)) (Real.exp_pos ε)).le)
  obtain ⟨m, hm⟩ : ∃ m, m = √(1 / r) * cam y * T * Real.exp d * Real.exp ε * P := ⟨_, rfl⟩
  rw [← hm] at hV' M
  have sv : 1 / 2 ^ 20 ≤ sgV y * V := by
    have h := (abs_le.1 (show |sgV y * (V - sgV y * m)| ≤ δ / 2 ^ 53 * m by rw [abs_mul, sg_abs, one_mul]; exact hV')).1
    rw [mul_sub, ← mul_assoc, sg_sq, one_mul] at h
    have := mul_le_mul_of_nonneg_right δ1 (by linarith only [M, show (0 : ℝ) < 1 / 2 ^ 19 by positivity] : 0 ≤ m)
    linarith only [h, M, this]
  have aV : |V| = sgV y * V := by
    rw [← one_mul |V|, ← sg_abs y, ← abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) sv)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, ← mul_sub, abs_mul, abs_of_pos p2]
    refine (mul_le_mul_of_nonneg_left c p2.le).trans ?_
    rw [af] at hD
    linarith only [hD]
  · rw [af, aV]; exact mul_le_mul_of_nonneg_left sv p2.le
  · rw [af, aV, hV]; ring

end Mathri.Special.BesselN.F64
