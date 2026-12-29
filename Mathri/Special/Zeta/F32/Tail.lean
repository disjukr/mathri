/-
The tail of the binary32 Hurwitz zeta function from `x = q + 6` on: the program against
`x^(1-σ)·valR` (`tail_raw`), and that against `ζ(σ, x)` (`tail_err`).
-/
module

public import Mathri.Special.Zeta.F32.Inner
public import Mathri.Special.Zeta.Bounds
import Mathri.Special.Zeta.F32.Pow
import Mathri.F64.Exact
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Zeta.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem one_val : Fin64 (c64 (wN 1)) ∧ val (c64 (wN 1)) = 1 := by
  have := of_decodes (w := wN 1) (q := 1) (by decide +kernel)
  push_cast at this; exact this

/-- `σ - 1` is exact. -/
theorem sub_one {S : Binary64} (fS : Fin64 S) {n : ℤ} (hn : val S = n / 2 ^ 23) (h1 : 1 < val S) (h2 : val S ≤ 256) :
    Fin64 (S - c64 (wN 1)) ∧ val (S - c64 (wN 1)) = val S - 1 ∧ 1 / 2 ^ 23 ≤ val S - 1 := by
  obtain ⟨f1, v1⟩ := one_val
  have e : val S - 1 = ((n - 2 ^ 23 : ℤ) : ℝ) * 2 ^ (-23 : ℤ) := by
    rw [hn, zpow_neg, show ((23 : ℤ)) = ((23 : ℕ) : ℤ) by rfl, zpow_natCast]; push_cast; field_simp; norm_num
  have n1 : 2 ^ 23 < n := by
    rw [hn, lt_div_iff₀ (by positivity), one_mul] at h1; exact_mod_cast h1
  have n2 : n ≤ 2 ^ 31 := by
    rw [hn, div_le_iff₀ (by positivity)] at h2
    have : (n : ℝ) ≤ ((2 ^ 31 : ℤ) : ℝ) := h2.trans (by norm_num)
    exact_mod_cast this
  obtain ⟨f, v⟩ := sub_ex fS f1 (by
      rw [v1, e]; exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
    (by rw [v1, abs_of_pos (by linarith only [h1])]; linarith only [h2, (by norm_num : (256 : ℝ) ≤ 2 ^ 64)])
  rw [v1] at v
  refine ⟨f, v, ?_⟩
  rw [hn, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  have : ((2 ^ 23 + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast n1
  refine le_trans ?_ this
  norm_num

/-- The tail at the rounded `X` of `x`. -/
def tailX (b : Bool) (S X : Binary64) : Binary64 :=
  let s1 := S - c64 (wN 1)
  let v := c64 (wN 1) / X
  pnF b (s1 * dLog LW (tlF b) X) * innerF b s1 v (S * v)

/-- **The program's tail.** -/
theorem tail_raw (b : Bool) {S X : Binary64} (fS : Fin64 S) {n : ℤ} (hn : val S = n / 2 ^ 23) (h1 : 1 < val S)
    (h2 : val S ≤ 256) (fX : Fin64 X) {x : ℝ} (x1 : 6 ≤ x) (x2 : x ≤ 2 ^ 129) (hX : |val X - x| ≤ 11 / 10 / 2 ^ 53 * x) :
    let Y := x ^ (1 - val S)
    let V := valR (1 / (val S - 1)) (1 / x) (val S * (1 / x))
    let M := majR (1 / (val S - 1)) (1 / x) (val S * (1 / x))
    Fin64 (tailX b S X) ∧ |val (tailX b S X) - Y * V| ≤ 5 / 2 ^ 35 * (Y * M) + 1 / 2 ^ 199 ∧ |V| ≤ M ∧ 0 < M ∧ M ≤ 2 ^ 90 := by
  intro Y V M
  obtain ⟨f1, v1⟩ := one_val
  obtain ⟨fs, vs, s0⟩ := sub_one fS hn h1 h2
  have x0 : 0 < x := by linarith only [x1]
  have s0' : (0 : ℝ) < 1 / 2 ^ 23 := by positivity
  have aV := App.inv f1 v1 fX (v := x) (le_trans (by norm_num) x1) (x2.trans (by norm_num)) hX
  have aS := App.inv f1 v1 fs (v := val S - 1) (le_trans (by norm_num) s0)
    (le_trans (show val S - 1 ≤ 255 by linarith only [h2]) (by norm_num))
    (by rw [vs, sub_self, abs_zero]; have : 0 < val S - 1 := by linarith only [h1]
        positivity)
  have w1 : 1 / x ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) x1
  have w0 : 1 / 2 ^ 129 ≤ 1 / x := one_div_le_one_div_of_le x0 x2
  have w0' : 0 < 1 / x := by positivity
  have a1 : val S * (1 / x) ≤ 64 := by
    have := mul_le_mul h2 w1 w0'.le (by norm_num); linarith only [this]
  have a0 : 1 / 2 ^ 140 ≤ val S * (1 / x) := by
    have := mul_le_mul h1.le w0 (by positivity) (by linarith only [h1])
    refine le_trans ?_ this; norm_num
  have aA := (App.exact fS (le_trans (by norm_num) h1.le) (h2.trans (by norm_num))).mul aV (by norm_num)
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) a0)
    (a1.trans (by norm_num))
  have r1 : 1 / (val S - 1) ≤ 2 ^ 30 := by
    have := one_div_le_one_div_of_le s0' s0
    refine this.trans ?_; norm_num
  obtain ⟨I, hM⟩ := inner_app b aS aV aA w1 a0 a1 r1
  obtain ⟨fP, eP⟩ := term_err b fX fs (by rw [vs]; linarith only [h1]) (by rw [vs]; linarith only [h2])
    (by linarith only [x1]) x2 hX
  rw [vs, neg_sub] at eP
  have Y0 : 0 < Y := Real.rpow_pos_of_pos x0 _
  have Y1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [x1]) (by linarith only [h1])
  have M0 := I.pos
  have hV := I.abs
  have eI := I.err
  have bI := I.bnd (by norm_num)
  unfold tailX
  dsimp only
  change |_ - Y| ≤ 4 / 2 ^ 35 * Y + 1 / 2 ^ 298 at eP
  change |V| ≤ M at hV
  change |_ - V| ≤ _ * M at eI
  change M ≤ _ at hM
  change 0 < M at M0
  change _ ≤ _ * M at bI
  have fI := I.fin
  clear I
  generalize pnF b ((S - c64 (wN 1)) * dLog LW (tlF b) X) = P at *
  generalize innerF b (S - c64 (wN 1)) (c64 (wN 1) / X) (S * (c64 (wN 1) / X)) = J at *
  clear_value Y V M
  have n1 : (1 : ℝ) / 2 ^ 298 ≤ 1 / 1000 := by norm_num
  have aP : |val P| ≤ 1001 / 1000 * Y + 1 / 2 ^ 298 := by
    obtain ⟨k1, k2⟩ := abs_le.1 eP
    rw [abs_le]; constructor <;> linarith only [k1, k2, Y0]
  have c0 : (0 : ℝ) < 1 / 2 ^ 298 := by positivity
  have YM0 := mul_pos Y0 M0
  have cM : 1 / 2 ^ 298 * M ≤ 1 / 100 * (1 / 2 ^ 199) := by
    refine (mul_le_mul_of_nonneg_left hM c0.le).trans ?_
    norm_num
  have cM0 := mul_pos c0 M0
  have aPJ : |val P * val J| ≤ 1003 / 1000 * (Y * M) + 1 / 50 * (1 / 2 ^ 199) := by
    refine (pm aP bI).trans ?_
    linarith only [cM, YM0, cM0]
  have YM1 : Y * M ≤ 2 ^ 90 := by
    have := mul_le_mul Y1 hM M0.le (by norm_num); linarith only [this]
  have n2 : (1 : ℝ) / 2 ^ 199 ≤ 1 := by norm_num
  have f : Fin64 (P * J) := mul_fin fP fI (aPJ.trans ((show _ ≤ (2 : ℝ) ^ (92 : ℤ) by
    norm_num at YM1 ⊢; linarith only [YM1, n2]).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_, hV, M0, hM⟩
  have e := rn_err (val P * val J)
  rw [← mul_val f] at e
  have d : |val P * val J - Y * V| ≤ (4 / 2 ^ 35 * Y + 1 / 2 ^ 298) * M + (1001 / 1000 * Y + 1 / 2 ^ 298) * (((70 : ℕ) : ℝ) / 2 ^ 52 * M) := by
    rw [show val P * val J - Y * V = (val P - Y) * V + val P * (val J - V) by ring]
    exact (abs_add_le _ _).trans (add_le_add (pm eP hV) (pm aP eI))
  push_cast at d
  have n3 : (1 : ℝ) / 2 ^ 200 = 1 / 2 * (1 / 2 ^ 199) := by norm_num
  rw [n3] at e
  refine (abs_sub_le _ (val P * val J) _).trans ((add_le_add e d).trans ?_)
  linarith only [aPJ, cM, cM0, YM0, (by positivity : (0 : ℝ) < 1 / 2 ^ 199)]

/-! ## The formula -/

private theorem shift {s x : ℝ} (x0 : 0 < x) (j : ℕ) : x ^ (-s - (j : ℝ)) = x ^ (-s) * (1 / x) ^ j := by
  rw [Real.rpow_sub x0, Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv]

private theorem yw {s x : ℝ} (x0 : 0 < x) : x ^ (1 - s) * (1 / x) = x ^ (-s) := by
  rw [show 1 - s = -s + 1 by ring, Real.rpow_add x0, Real.rpow_one]; field_simp

/-- `(s)_j·x^(-s-j)` in the variables of the program. -/
private theorem rise_w {s x : ℝ} (x0 : 0 < x) :
    let w := 1 / x
    let a := s * (1 / x)
    let H := x ^ (-s)
    rise s 1 * x ^ (-s - ((1 : ℕ) : ℝ)) = H * a ∧
    rise s 3 * x ^ (-s - ((3 : ℕ) : ℝ)) = H * (a * gR a w 1) ∧
    rise s 5 * x ^ (-s - ((5 : ℕ) : ℝ)) = H * (a * gR a w 1 * gR a w 2) ∧
    rise s 7 * x ^ (-s - ((7 : ℕ) : ℝ)) = H * (a * gR a w 1 * gR a w 2 * gR a w 3) ∧
    rise s 9 * x ^ (-s - ((9 : ℕ) : ℝ)) = H * (a * gR a w 1 * gR a w 2 * gR a w 3 * gR a w 4) ∧
    rise s 11 * x ^ (-s - ((11 : ℕ) : ℝ)) = H * (a * gR a w 1 * gR a w 2 * gR a w 3 * gR a w 4 * gR a w 5) := by
  intro w a H
  have r1 : rise s 1 = s := by simp [rise]
  have st : ∀ (j k : ℕ), 1 ≤ k → j = 2 * k - 1 → rise s (j + 2) * w ^ (j + 2) = rise s j * w ^ j * gR a w k := by
    intro j k hk hj
    have ej : (j : ℝ) = 2 * k - 1 := by rw [hj, Nat.cast_sub (by omega)]; push_cast; ring
    rw [show j + 2 = j + 1 + 1 by ring, rise_succ, rise_succ]
    unfold gR
    push_cast
    rw [ej]
    change _ = rise s j * w ^ j * (((2 * k - 1 : ℝ) * w + s * w) * ((2 * k : ℝ) * w + s * w))
    ring
  have h1 : rise s 1 * w ^ 1 = a := by rw [r1, pow_one]
  have h3 := st 1 1 le_rfl rfl
  have h5 := st 3 2 (by norm_num) rfl
  have h7 := st 5 3 (by norm_num) rfl
  have h9 := st 7 4 (by norm_num) rfl
  have h11 := st 9 5 (by norm_num) rfl
  simp only [Nat.reduceAdd] at h3 h5 h7 h9 h11
  rw [h1] at h3
  rw [h3] at h5
  rw [h5] at h7
  rw [h7] at h9
  rw [h9] at h11
  have k : ∀ j : ℕ, rise s j * x ^ (-s - (j : ℝ)) = H * (rise s j * w ^ j) := fun j => by rw [shift x0]; ring
  exact ⟨by rw [k, h1], by rw [k, h3], by rw [k, h5], by rw [k, h7], by rw [k, h9], by rw [k, h11]⟩

/-- `ζ(s, q + 6)` by the formula, for the first term `q^-s`. -/
theorem tail_err {s q : ℝ} (hs : 1 < s) (hq : 0 < q) :
    let x := q + 6
    let Y := x ^ (1 - s)
    let V := valR (1 / (s - 1)) (1 / x) (s * (1 / x))
    let M := majR (1 / (s - 1)) (1 / x) (s * (1 / x))
    |hz s x - Y * V| ≤ 24 / 2 ^ 34 * q ^ (-s) ∧ Y * M ≤ 3 / 2 * hz s x + 1 / 50 * q ^ (-s) := by
  intro x Y V M
  have x0 : 0 < x := by change 0 < q + 6; linarith only [hq]
  have s0 : 0 < s := by linarith only [hs]
  obtain ⟨e1, e3, e5, e7, e9, e11⟩ := rise_w (s := s) x0
  have h := hz_em hs x0
  unfold corr at h
  have Q0 : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq _
  have ex : ∀ k : ℝ, 0 ≤ k → Real.exp (-(k + 1)) ≤ 1 := fun k hk => Real.exp_le_one_iff.2 (by linarith only [hk])
  -- the bounds of the terms
  have b1 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 0
  have b3 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 1
  have b5 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 2
  have b7 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 3
  have b9 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 4
  have b11 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 5
  have b13 := rise_le s0 hq (by norm_num : (0 : ℝ) < 6) 6
  simp only [Nat.reduceMul, Nat.reduceAdd] at b1 b3 b5 b7 b9 b11 b13
  have E7 : Real.exp (-(((6 : ℕ) : ℝ) + 1)) ≤ 1 / 1000 := by
    rw [show -(((6 : ℕ) : ℝ) + 1) = -((7 : ℕ) * 1 : ℝ) by norm_num, Real.exp_neg, Real.exp_nat_mul, inv_le_comm₀ (by positivity) (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7
    refine le_trans ?_ this
    norm_num
  have cut : ∀ {A c E T B : ℝ}, T ≤ c * E * q ^ (-s) → 0 ≤ c → E ≤ B → c * B ≤ A → T ≤ A * q ^ (-s) := by
    intro A c E T B h1 h2 h3 h4
    exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h3 h2).trans h4) Q0.le)
  have t13 := cut (A := 24) b13 (by positivity) E7 (by norm_num)
  have t1 := cut (A := 1 / 6) b1 (by positivity) (ex _ (by positivity)) (by norm_num)
  have t3 := cut (A := 1 / 8) b3 (by positivity) (ex _ (by positivity)) (by norm_num)
  have t5 := cut (A := 1 / 2) b5 (by positivity) (ex _ (by positivity)) (by norm_num)
  have t7 := cut (A := 3) b7 (by positivity) (ex _ (by positivity)) (by norm_num)
  have t9 := cut (A := 39) b9 (by positivity) (ex _ (by positivity)) (by norm_num)
  have t11 := cut (A := 800) b11 (by positivity) (ex _ (by positivity)) (by norm_num)
  change rise s 1 * x ^ (-s - ((1 : ℕ) : ℝ)) ≤ _ at t1
  change rise s 3 * x ^ (-s - ((3 : ℕ) : ℝ)) ≤ _ at t3
  change rise s 5 * x ^ (-s - ((5 : ℕ) : ℝ)) ≤ _ at t5
  change rise s 7 * x ^ (-s - ((7 : ℕ) : ℝ)) ≤ _ at t7
  change rise s 9 * x ^ (-s - ((9 : ℕ) : ℝ)) ≤ _ at t9
  change rise s 11 * x ^ (-s - ((11 : ℕ) : ℝ)) ≤ _ at t11
  change rise s 13 * x ^ (-s - ((13 : ℕ) : ℝ)) ≤ _ at t13
  clear b1 b3 b5 b7 b9 b11 b13 E7 cut ex
  rw [e1] at t1 h
  rw [e3] at t3 h
  rw [e5] at t5 h
  rw [e7] at t7 h
  rw [e9] at t9 h
  rw [e11] at t11 h
  have yx := yw (s := s) x0
  have z1 := le_hz hs x0
  have z2 : x ^ (-s) ≤ hz s x := by rw [hz_split hs x0]; linarith only [hz_pos hs (show 0 < x + 1 by linarith only [x0])]
  have inn : ∀ c0 c1 c2 c3 c4 c5 c6 r w a : ℝ, Y * w = x ^ (-s) →
      Y * innerR c0 c1 c2 c3 c4 c5 c6 r w a = Y * r + c0 * x ^ (-s) + (c1 * (x ^ (-s) * a) + c2 * (x ^ (-s) * (a * gR a w 1)) +
        c3 * (x ^ (-s) * (a * gR a w 1 * gR a w 2)) + c4 * (x ^ (-s) * (a * gR a w 1 * gR a w 2 * gR a w 3)) +
        c5 * (x ^ (-s) * (a * gR a w 1 * gR a w 2 * gR a w 3 * gR a w 4)) +
        c6 * (x ^ (-s) * (a * gR a w 1 * gR a w 2 * gR a w 3 * gR a w 4 * gR a w 5))) := by
    intro c0 c1 c2 c3 c4 c5 c6 r w a hw
    unfold innerR
    rw [← hw]; ring
  have iV := inn (1 / 2) (1 / 12) (-1 / 720) (1 / 30240) (-1 / 1209600) (1 / 47900160) (-691 / 1307674368000) (1 / (s - 1)) (1 / x)
    (s * (1 / x)) yx
  have iM := inn (1 / 2) (1 / 12) (1 / 720) (1 / 30240) (1 / 1209600) (1 / 47900160) (691 / 1307674368000) (1 / (s - 1)) (1 / x)
    (s * (1 / x)) yx
  change Y * V = _ at iV
  change Y * M = _ at iM
  rw [mul_one_div] at iV iM
  change _ ≤ hz s x at z1
  rw [iV, iM]
  change |hz s x - (Y / (s - 1) + _ + _)| ≤ _ at h
  change Y / (s - 1) ≤ _ at z1
  clear iV iM inn yx e1 e3 e5 e7 e9 e11
  generalize x ^ (-s) * (s * (1 / x)) = T1 at *
  generalize x ^ (-s) * (s * (1 / x) * gR (s * (1 / x)) (1 / x) 1) = T3 at *
  generalize x ^ (-s) * (s * (1 / x) * gR (s * (1 / x)) (1 / x) 1 * gR (s * (1 / x)) (1 / x) 2) = T5 at *
  generalize x ^ (-s) * (s * (1 / x) * gR (s * (1 / x)) (1 / x) 1 * gR (s * (1 / x)) (1 / x) 2 * gR (s * (1 / x)) (1 / x) 3) = T7 at *
  generalize x ^ (-s) * (s * (1 / x) * gR (s * (1 / x)) (1 / x) 1 * gR (s * (1 / x)) (1 / x) 2 * gR (s * (1 / x)) (1 / x) 3 *
    gR (s * (1 / x)) (1 / x) 4) = T9 at *
  generalize x ^ (-s) * (s * (1 / x) * gR (s * (1 / x)) (1 / x) 1 * gR (s * (1 / x)) (1 / x) 2 * gR (s * (1 / x)) (1 / x) 3 *
    gR (s * (1 / x)) (1 / x) 4 * gR (s * (1 / x)) (1 / x) 5) = T11 at *
  generalize rise s 13 * x ^ (-s - ((13 : ℕ) : ℝ)) = T13 at *
  generalize x ^ (-s) = H at *
  generalize Y / (s - 1) = K at *
  generalize hz s x = Z at *
  generalize q ^ (-s) = Q at *
  constructor
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [abs_le]; constructor <;> linarith only [h1, h2, t13, Q0]
  · linarith only [t1, t3, t5, t7, t9, t11, z1, z2, Q0]

end Mathri.Special.Zeta.F32
