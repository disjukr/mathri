/-
The factor of the binary64 `expint` and `expint_e1` (docs/expint.md) for large `a`: a pair `p + q` for

    κ·φ(a),  φ(a) = σ·Ei(σa)·e^(-σa) = h(1/a)/a,

`κ` a power of two (`farP`, `farP_spec`). `u = RN(1/a)`, `h(u) ≈ s + l` by the row of the nearest center, and
`φ(a) ≈ u·h(u) + σ·e·(h(u) - 1)` for `e = 1 - a·u` (`phi_shift`).
-/
module

public import Mathri.Special.Expint.F64.Shift
public import Mathri.Special.F64.ShiftIdx
public import Mathri.Special.F64.PairSum
public import Mathri.Erf.F64.Row.Fn
import Mathri.Special.F64.RootScale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.RootFaithful FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1`. -/
def wOne : ℕ := 0x3ff0000000000000

/-- `1 - a·u` for `u ≈ 1/a`. -/
def resF (b : Bool) (a u : Binary64) : Binary64 :=
  if b then ExecFloat.Binary.fma (-a) u (d64 wOne) else (d64 wOne - a * u) - mulE b a u (a * u)

/-- The pair: `w` and `j` choose the rows, `kr = κ` and `K = σ·κ`. -/
def farP (b : Bool) (T : List (BitVec 64)) (w : ℕ) (j : BitVec 32) (kr K a : Binary64) : Binary64 × Binary64 :=
  let u := d64 wOne / a
  let P := dirP b T (rowIdx w j u) u
  let U := u * kr
  (U * P.1, mulE b U P.1 (U * P.1) + (U * P.2 + resF b a u * ((P.1 - d64 wOne) + P.2) * K))

/-- What the rows give, with the centers `k/2^n` from the row `j` on. -/
def FarRows (T : List (BitVec 64)) (n j : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ (b : Bool) (k : ℕ), k < 17 → ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 50 ≤ val x → |val x - k / 2 ^ n| ≤ 1 / 2 ^ (n + 1) →
    Fin64 (dirP b T (rowS (j + k)) x).1 ∧ Fin64 (dirP b T (rowS (j + k)) x).2 ∧
      |val (dirP b T (rowS (j + k)) x).1 + val (dirP b T (rowS (j + k)) x).2 - h (val x)| ≤ 5 / 2 ^ 57 * h (val x) ∧
      |val (dirP b T (rowS (j + k)) x).2| ≤ 1 / 2 ^ 9 ∧ 3 / 4 ≤ h (val x) ∧ h (val x) ≤ 5 / 4

private theorem one_ok : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  obtain ⟨o1, o2⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨o1, by rw [Rat.cast_one] at o2; exact o2⟩

/-- `1 - a·u`. -/
theorem resF_spec (b : Bool) {a u : Binary64} (fa : Fin64 a) (fu : Fin64 u) (a0 : 1 ≤ val a) (a1 : val a ≤ 2 ^ 10)
    (u0 : 1 / 2 ^ 11 ≤ val u) (u1 : val u ≤ 2) (he : |1 - val a * val u| ≤ 1 / 2 ^ 52) :
    Fin64 (resF b a u) ∧ |val (resF b a u) - (1 - val a * val u)| ≤ 1 / 2 ^ 100 := by
  obtain ⟨o1, o2⟩ := one_ok
  cases b
  · obtain ⟨e1, e2⟩ := abs_le.1 he
    have hp : |val a * val u| ≤ 2 := by rw [abs_le]; constructor <;> norm_num at e1 e2 ⊢ <;> linarith only [e1, e2]
    obtain ⟨fp, fE, kp, kE⟩ := mulE_spec false fa fu (by rw [abs_of_pos (by linarith only [a0])]; exact le_trans (by norm_num) a0)
      (by rw [abs_of_pos (by linarith only [a0])]; exact a1.trans (by norm_num))
      (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) u0)]; exact le_trans (by norm_num) u0)
      (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) u0)]; exact u1.trans (by norm_num)) (hp.trans (by norm_num))
    have h1 : |1 - val (a * u)| ≤ 1 / 2 ^ 50 := by
      have := abs_add_le (1 - val a * val u) (val a * val u - val (a * u))
      rw [sub_add_sub_cancel, abs_sub_comm (val a * val u)] at this
      norm_num at this kp he hp ⊢; linarith only [this, kp, he, hp]
    obtain ⟨f1, v1⟩ := sub_ok o1 fp (by rw [o2]; exact h1.trans (by norm_num))
    have r1 := rn_err (1 - val (a * u))
    rw [o2] at v1
    rw [← v1] at r1
    have hE : |val (mulE false a u (a * u))| ≤ 1 / 2 ^ 51 := by
      have := abs_le_of_sub kE
      rw [abs_sub_comm] at kp
      norm_num at this kp hp ⊢; linarith only [this, kp, hp]
    have h2 : |val (d64 wOne - a * u) - val (mulE false a u (a * u))| ≤ 1 / 2 ^ 48 := by
      have t1 := abs_sub (val (d64 wOne - a * u)) (val (mulE false a u (a * u)))
      have t2 := abs_le_of_sub r1
      norm_num at t1 t2 h1 hE ⊢; linarith only [t1, t2, h1, hE]
    obtain ⟨f2, v2⟩ := sub_ok f1 fE (h2.trans (by norm_num))
    have r2 := rn_err (val (d64 wOne - a * u) - val (mulE false a u (a * u)))
    rw [← v2] at r2
    simp only [resF, Bool.false_eq_true, ite_false]
    refine ⟨f2, ?_⟩
    set X := val ((d64 wOne - a * u) - mulE false a u (a * u))
    rw [show X - (1 - val a * val u) = (X - (val (d64 wOne - a * u) - val (mulE false a u (a * u)))) +
      (val (d64 wOne - a * u) - (1 - val (a * u))) - (val (mulE false a u (a * u)) - (val a * val u - val (a * u))) by ring]
    have t1 := abs_sub ((X - (val (d64 wOne - a * u) - val (mulE false a u (a * u)))) + (val (d64 wOne - a * u) - (1 - val (a * u))))
      (val (mulE false a u (a * u)) - (val a * val u - val (a * u)))
    have t2 := abs_add_le (X - (val (d64 wOne - a * u) - val (mulE false a u (a * u)))) (val (d64 wOne - a * u) - (1 - val (a * u)))
    norm_num at t1 t2 r1 r2 h1 h2 kE hp ⊢; linarith only [t1, t2, r1, r2, h1, h2, kE, hp]
  · have e : val (-a) * val u + val (d64 wOne) = 1 - val a * val u := by rw [val_neg fa, o2]; ring
    have f := fma_fin (neg_fin fa) fu o1 (by
      rw [e]; exact he.trans ((by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1).trans (one_le_zpow₀ (by norm_num) (by norm_num))))
    have v := fma_val f
    rw [e] at v
    have r := rn_err (1 - val a * val u)
    rw [← v] at r
    simp only [resF, ite_true]
    refine ⟨f, r.trans ?_⟩
    norm_num at he ⊢; linarith only [he]

/-- The errors. -/
private theorem far_real {κ σ u h s l e e' w1 w2 m m' m1 m3 E p q Φ : ℝ} (hκ : 1 / 2 ^ 70 ≤ κ) (hσ : |σ| = 1) (hu : 1 / 2 ^ 10 ≤ u)
    (h0 : 3 / 4 ≤ h) (h1 : h ≤ 5 / 4) (hs : |s + l - h| ≤ 5 / 2 ^ 57 * h) (hl : |l| ≤ 1 / 2 ^ 9)
    (he : |e| ≤ 1 / 2 ^ 52) (he' : |e' - e| ≤ 1 / 2 ^ 100) (k1 : |w1 - (s - 1)| ≤ |s - 1| / 2 ^ 53 + 1 / 2 ^ 200)
    (k2 : |w2 - (w1 + l)| ≤ |w1 + l| / 2 ^ 53 + 1 / 2 ^ 200) (k3 : |m - e' * w2| ≤ |e' * w2| / 2 ^ 53 + 1 / 2 ^ 200)
    (k4 : |m' - m * (σ * κ)| ≤ |m * (σ * κ)| / 2 ^ 53 + 1 / 2 ^ 200)
    (k5 : |m1 - κ * u * l| ≤ |κ * u * l| / 2 ^ 53 + 1 / 2 ^ 200) (k6 : |m3 - (m1 + m')| ≤ |m1 + m'| / 2 ^ 53 + 1 / 2 ^ 200)
    (kp : |p - κ * u * s| ≤ |κ * u * s| / 2 ^ 53 + 1 / 2 ^ 200) (kE : |E - (κ * u * s - p)| ≤ |κ * u * s| / 2 ^ 105 + 1 / 2 ^ 199)
    (kq : |q - (E + m3)| ≤ |E + m3| / 2 ^ 53 + 1 / 2 ^ 200) (hΦ : |Φ - κ * (u * h + σ * e * (h - 1))| ≤ κ * (1 / 2 ^ 82)) :
    |p + q - Φ| ≤ 21 / 2 ^ 59 * Φ ∧ |q| ≤ Φ / 2 ^ 8 * (7 / 8) ∧ κ * u / 2 ≤ Φ ∧ Φ ≤ κ * u * 2 := by
  have κ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  set A := κ * u with hA
  have A0 : 0 < A := mul_pos κ0 u0
  have hκA : κ ≤ A * 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_left hu κ0.le
    rw [← hA] at this; norm_num at this ⊢; linarith only [this]
  have t0 : (1 : ℝ) / 2 ^ 199 ≤ A / 2 ^ 100 := by
    norm_num at hκ hκA ⊢; linarith only [hκ, hκA]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hs1 : |s - 1| ≤ 3 / 10 := by rw [abs_le]; constructor <;> norm_num at s1 s2 l1 l2 ⊢ <;> linarith only [s1, s2, l1, l2, h0, h1]
  have hs2 : |s| ≤ 3 / 2 := by
    obtain ⟨x, y⟩ := abs_le.1 hs1; rw [abs_le]; constructor <;> linarith only [x, y]
  -- `w2 ≈ h - 1`
  have g1 := abs_le_of_sub k1
  have g2 : |w1 + l| ≤ 4 / 10 := by
    have := abs_add_le w1 l; norm_num at this g1 hs1 hl ⊢; linarith only [this, g1, hs1, hl]
  have g3 : |w2 - (h - 1)| ≤ 1 / 2 ^ 52 := by
    rw [show w2 - (h - 1) = (w2 - (w1 + l)) + (w1 - (s - 1)) + (s + l - h) by ring]
    have x1 := abs_add_le ((w2 - (w1 + l)) + (w1 - (s - 1))) (s + l - h)
    have x2 := abs_add_le (w2 - (w1 + l)) (w1 - (s - 1))
    norm_num at x1 x2 k1 k2 g2 hs1 hs h1 ⊢; linarith only [x1, x2, k1, k2, g2, hs1, hs, h1]
  have g4 : |w2| ≤ 1 / 2 := by
    have := abs_le_of_sub k2; norm_num at this g2 ⊢; linarith only [this, g2]
  have g5 : |e'| ≤ 1 / 2 ^ 51 := by have := abs_le_of_sub he'; norm_num at this he ⊢; linarith only [this, he]
  have g6 : |e' * w2| ≤ 1 / 2 ^ 52 := by
    rw [abs_mul]; exact (mul_le_mul g5 g4 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have g7 : |m - e * (h - 1)| ≤ 1 / 2 ^ 99 := by
    rw [show m - e * (h - 1) = (m - e' * w2) + (e' - e) * w2 + e * (w2 - (h - 1)) by ring]
    have x1 := abs_add_le ((m - e' * w2) + (e' - e) * w2) (e * (w2 - (h - 1)))
    have x2 := abs_add_le (m - e' * w2) ((e' - e) * w2)
    have y1 : |(e' - e) * w2| ≤ 1 / 2 ^ 100 * (1 / 2) := by rw [abs_mul]; exact mul_le_mul he' g4 (abs_nonneg _) (by positivity)
    have y2 : |e * (w2 - (h - 1))| ≤ 1 / 2 ^ 52 * (1 / 2 ^ 52) := by rw [abs_mul]; exact mul_le_mul he g3 (abs_nonneg _) (by positivity)
    norm_num at x1 x2 y1 y2 k3 g6 ⊢; linarith only [x1, x2, y1, y2, k3, g6]
  have g8 : |m| ≤ 1 / 2 ^ 51 := by have := abs_le_of_sub k3; norm_num at this g6 ⊢; linarith only [this, g6]
  have S : ∀ x : ℝ, |x * (σ * κ)| = |x| * κ := fun x => by rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos κ0]
  have g9 : |m' - e * (h - 1) * (σ * κ)| ≤ A / 2 ^ 88 := by
    rw [show m' - e * (h - 1) * (σ * κ) = (m' - m * (σ * κ)) + (m - e * (h - 1)) * (σ * κ) by ring]
    have x1 := abs_add_le (m' - m * (σ * κ)) ((m - e * (h - 1)) * (σ * κ))
    rw [S] at x1 k4
    have y1 := mul_le_mul_of_nonneg_right g7 κ0.le
    have y2 := mul_le_mul_of_nonneg_right g8 κ0.le
    norm_num at x1 k4 y1 y2 hκA t0 ⊢; linarith only [x1, k4, y1, y2, hκA, t0, A0]
  have g10 : |e * (h - 1) * (σ * κ)| ≤ A / 2 ^ 43 := by
    rw [S, abs_mul]
    have z : |h - 1| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith only [h0, h1]
    have y := mul_le_mul_of_nonneg_right (mul_le_mul he z (abs_nonneg _) (by positivity)) κ0.le
    norm_num at y hκA ⊢; linarith only [y, hκA, A0]
  have g11 : |m'| ≤ A / 2 ^ 42 := by have := abs_le_of_sub g9; norm_num at this g10 ⊢; linarith only [this, g10, A0]
  have b1 : |A * l| ≤ A / 2 ^ 9 := by
    rw [abs_mul, abs_of_pos A0]; have := mul_le_mul_of_nonneg_left hl A0.le; linarith only [this]
  have b2 : |A * s| ≤ A * (3 / 2) := by rw [abs_mul, abs_of_pos A0]; exact mul_le_mul_of_nonneg_left hs2 A0.le
  have c1 := abs_le_of_sub k5
  have c2 := abs_add_le m1 m'
  have c3 := abs_le_of_sub k6
  have cE : |E| ≤ A / 2 ^ 52 := by
    have := abs_le_of_sub kE
    rw [abs_sub_comm] at this
    norm_num at this kp b2 t0 ⊢; linarith only [this, kp, b2, t0, A0]
  have c4 := abs_add_le E m3
  have c5 := abs_le_of_sub kq
  have hq : |q| ≤ A / 2 ^ 8 * (5 / 8) := by
    norm_num at c1 c2 c3 cE c4 c5 b1 g11 t0 ⊢; linarith only [c1, c2, c3, cE, c4, c5, b1, g11, t0, A0]
  obtain ⟨f1, f2⟩ := abs_le.1 hΦ
  obtain ⟨n1, n2⟩ := abs_le.1 g10
  have hh : A * h ≤ A * (5 / 4) := mul_le_mul_of_nonneg_left h1 A0.le
  have hh0 : A * (3 / 4) ≤ A * h := mul_le_mul_of_nonneg_left h0 A0.le
  have eΦ : κ * (u * h + σ * e * (h - 1)) = A * h + e * (h - 1) * (σ * κ) := by rw [hA]; ring
  rw [eΦ] at f1 f2
  have Φ1 : A * h * (1 - 1 / 2 ^ 40) ≤ Φ := by norm_num at f1 n1 hκA ⊢; linarith only [f1, n1, hκA, hh0, A0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show p + q - Φ = (q - (E + m3)) + (E - (A * s - p)) + (m3 - (m1 + m')) + (m1 - A * l) + (m' - e * (h - 1) * (σ * κ)) +
      A * (s + l - h) - (Φ - (A * h + e * (h - 1) * (σ * κ))) by ring]
    have t1 := abs_sub ((q - (E + m3)) + (E - (A * s - p)) + (m3 - (m1 + m')) + (m1 - A * l) + (m' - e * (h - 1) * (σ * κ)) +
      A * (s + l - h)) (Φ - (A * h + e * (h - 1) * (σ * κ)))
    have t2 := abs_add_le ((q - (E + m3)) + (E - (A * s - p)) + (m3 - (m1 + m')) + (m1 - A * l) + (m' - e * (h - 1) * (σ * κ))) (A * (s + l - h))
    have t3 := abs_add_le ((q - (E + m3)) + (E - (A * s - p)) + (m3 - (m1 + m')) + (m1 - A * l)) (m' - e * (h - 1) * (σ * κ))
    have t4 := abs_add_le ((q - (E + m3)) + (E - (A * s - p)) + (m3 - (m1 + m'))) (m1 - A * l)
    have t5 := abs_add_le ((q - (E + m3)) + (E - (A * s - p))) (m3 - (m1 + m'))
    have t6 := abs_add_le (q - (E + m3)) (E - (A * s - p))
    have y : |A * (s + l - h)| ≤ 5 / 2 ^ 57 * (A * h) := by
      rw [abs_mul, abs_of_pos A0]; refine (mul_le_mul_of_nonneg_left hs A0.le).trans (le_of_eq (by ring))
    rw [eΦ] at hΦ
    norm_num at t1 t2 t3 t4 t5 t6 y hΦ hκA k5 k6 kE kq b1 b2 c1 c2 c3 c4 cE g9 g11 t0 Φ1 ⊢
    linarith only [t1, t2, t3, t4, t5, t6, y, hΦ, hκA, k5, k6, kE, kq, b1, b2, c1, c2, c3, c4, cE, g9, g11, t0, Φ1, hh0, A0]
  · norm_num at hq Φ1 ⊢; linarith only [hq, Φ1, hh0, A0]
  · norm_num at Φ1 ⊢; linarith only [Φ1, hh0, A0]
  · norm_num at f2 n2 hκA ⊢; linarith only [f2, n2, hκA, hh, A0]

/-- **The factor** for `A₀ ≤ a ≤ 750`. -/
theorem farP_spec (b : Bool) {T : List (BitVec 64)} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {n j w : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 20)
    (hw : ∀ k < 17, decodes (w + k) (3 * 2 ^ 51 / 2 ^ n + k / 2 ^ n) = true) (h32 : w % 2 ^ 32 = 0) (h64 : w + 17 < 2 ^ 64)
    (hT : FarRows T n j (hR σ)) {X : ℝ} (hX : 16 / 2 ^ n < X) (hX' : X ≤ 1 / 3) (hb : ∀ w, 0 < w → w ≤ X → |hR σ w| ≤ 2)
    {kr K a : Binary64} {m : ℤ} (hm : -70 ≤ m) (hm' : m ≤ 20) (fk : Fin64 kr) (vk : val kr = 2 ^ m) (fK : Fin64 K) (vK : val K = σ * 2 ^ m)
    (fa : Fin64 a) (h0 : 2 ^ n / 16 ≤ val a) (h1 : val a ≤ 750) :
    Fin64 (farP b T w (BitVec.ofNat 32 j) kr K a).1 ∧ Fin64 (farP b T w (BitVec.ofNat 32 j) kr K a).2 ∧
      |val (farP b T w (BitVec.ofNat 32 j) kr K a).1 + val (farP b T w (BitVec.ofNat 32 j) kr K a).2 - 2 ^ m * phi σ (val a)| ≤
        21 / 2 ^ 59 * (2 ^ m * phi σ (val a)) ∧
      |val (farP b T w (BitVec.ofNat 32 j) kr K a).2| ≤ 2 ^ m * phi σ (val a) / 2 ^ 8 * (7 / 8) ∧
      1 / 2 ^ 81 ≤ 2 ^ m * phi σ (val a) ∧ 2 ^ m * phi σ (val a) ≤ 2 ^ 21 := by
  obtain ⟨o1, o2⟩ := one_ok
  have pn : (0 : ℝ) < 2 ^ n := by positivity
  have pn5 : (2 : ℝ) ^ 5 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have a2 : 2 ≤ val a := le_trans (by norm_num at pn5 ⊢; linarith only [pn5]) h0
  have a0 : 0 < val a := by linarith only [a2]
  have q0 : 0 < 1 / val a := by positivity
  have q1 : 1 / val a ≤ 16 / 2 ^ n := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ n / 16) h0
    rwa [one_div_div] at this
  have q2 : 1 / 750 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  have q3 : 1 / val a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) a2
  obtain ⟨fu, vu⟩ := div_ok o1 fa a0.ne' (by rw [o2, abs_of_pos q0]; linarith only [q3])
  rw [o2] at vu
  have eu := rn_err (1 / val a)
  rw [← vu, abs_of_pos q0] at eu
  -- `u` stays below the last center
  have uM : val (d64 wOne / a) ≤ 16 / 2 ^ n := by
    rw [vu]
    have g : OnGrid (16 / 2 ^ n) := by
      have := onGrid_of_int 16 (-(n : ℤ)) (by norm_num) (by omega)
      rw [zpow_neg, zpow_natCast] at this
      rw [div_eq_mul_inv]; exact_mod_cast this
    have := Model.roundAt_mono fmt q1
    rwa [roundAt_of_onGrid g] at this
  obtain ⟨r1, r2⟩ := abs_le.1 eu
  have u0 : 1 / 2 ^ 10 ≤ val (d64 wOne / a) := by norm_num at r1 q2 ⊢; linarith only [r1, q2, q3]
  have u2 : val (d64 wOne / a) ≤ 1 := by linarith only [r2, q3]
  have hu0 : 0 < val (d64 wOne / a) := lt_of_lt_of_le (by positivity) u0
  have he : |1 - val a * val (d64 wOne / a)| ≤ 1 / 2 ^ 52 := by
    rw [show 1 - val a * val (d64 wOne / a) = -(val a * (val (d64 wOne / a) - 1 / val a)) by field_simp; ring, abs_neg, abs_mul, abs_of_pos a0]
    refine (mul_le_mul_of_nonneg_left eu a0.le).trans ?_
    rw [mul_add, ← mul_div_assoc, mul_one_div_cancel a0.ne']
    norm_num; linarith only [h1]
  obtain ⟨k, k17, hk, hkd⟩ := idx_spec hn' hw h32 h64 j fu hu0.le uM
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hT b k k17 fu (le_trans (by norm_num) u0) hkd
  obtain ⟨fe, ke⟩ := resF_spec b fa fu (by linarith only [a2]) (h1.trans (by norm_num)) (le_trans (by norm_num) u0) (by linarith only [u2]) he
  have sh := phi_shift hσ hX' hb a0 hu0 (q1.trans hX.le) (uM.trans hX.le)
  have hrow : rowIdx w (BitVec.ofNat 32 j) (d64 wOne / a) = rowS (j + k) := hk
  have κ0 : (1 : ℝ) / 2 ^ 70 ≤ 2 ^ m := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm; refine le_trans (le_of_eq ?_) this; norm_num
  have κ1 : (2 : ℝ) ^ m ≤ 2 ^ 20 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm'; exact this.trans (le_of_eq (by norm_num))
  have κp : (0 : ℝ) < 2 ^ m := two_zpow_pos m
  unfold farP
  dsimp only
  rw [hrow]
  set u := d64 wOne / a
  set P := dirP b T (rowS (j + k)) u
  set h := hR σ (val u)
  -- `U = κ·u` exactly
  have hUb : val u * 2 ^ m ≤ 2 ^ 20 := by
    have := mul_le_mul u2 κ1 κp.le (by norm_num : (0 : ℝ) ≤ 1); rwa [one_mul] at this
  have hU0 : 0 < val u * 2 ^ m := mul_pos hu0 κp
  have hUl : 1 / 2 ^ 80 ≤ val u * 2 ^ m := by
    have := mul_le_mul u0 κ0 (by positivity) hu0.le; refine le_trans (le_of_eq ?_) this; norm_num
  obtain ⟨fU, vU⟩ := scale_exact fu fk vk (onGrid_scale_down (onGrid_val fu) (k := -10) (by
      rw [abs_of_pos hu0]; refine le_trans (le_of_eq ?_) u0; norm_num) (by omega)) (by
      rw [abs_of_pos hU0]; refine hUb.trans ?_
      rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) from rfl, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hσ1 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨z1, z2⟩ := abs_le.1 s3
  obtain ⟨l1, l2⟩ := abs_le.1 s4
  have hP1 : 1 / 2 ≤ val P.1 := by norm_num at z1 l2 ⊢; linarith only [z1, l2, s5, s6]
  have hP2 : val P.1 ≤ 2 := by norm_num at z2 l1 ⊢; linarith only [z2, l1, s6]
  have hP0 : 0 < val P.1 := by linarith only [hP1]
  have hUP : |val (u * kr) * val P.1| ≤ 2 ^ 21 := by
    rw [vU, abs_of_pos (mul_pos hU0 hP0)]
    exact (mul_le_mul hUb hP2 hP0.le (by positivity)).trans (by norm_num)
  obtain ⟨fp, fE, kp, kE⟩ := mulE_spec b fU s1 (by rw [vU, abs_of_pos hU0]; exact le_trans (by norm_num) hUl)
    (by rw [vU, abs_of_pos hU0]; exact hUb.trans (by norm_num)) (by rw [abs_of_pos hP0]; exact le_trans (by norm_num) hP1)
    (by rw [abs_of_pos hP0]; exact hP2.trans (by norm_num)) (hUP.trans (by norm_num))
  have d1 : |val P.1 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hP1, hP2]
  obtain ⟨f1, v1⟩ := sub_ok s1 o1 (by rw [o2]; exact d1.trans (by norm_num))
  have e1 := rn_err (val P.1 - val (d64 wOne))
  rw [← v1, o2] at e1
  have d2 : |val (P.1 - d64 wOne) + val P.2| ≤ 3 := by
    have x1 := abs_add_le (val (P.1 - d64 wOne)) (val P.2)
    have x2 := abs_le_of_sub e1
    norm_num at x1 x2 d1 s4 ⊢; linarith only [x1, x2, d1, s4]
  obtain ⟨f2, v2⟩ := add_ok f1 s2 (d2.trans (by norm_num))
  have e2 := rn_err (val (P.1 - d64 wOne) + val P.2)
  rw [← v2] at e2
  have d3 : |val (resF b a u)| ≤ 1 := by
    have := abs_le_of_sub ke; norm_num at this he ⊢; linarith only [this, he]
  have d4 : |val ((P.1 - d64 wOne) + P.2)| ≤ 4 := by
    have := abs_le_of_sub e2; norm_num at this d2 ⊢; linarith only [this, d2]
  have d5 : |val (resF b a u) * val ((P.1 - d64 wOne) + P.2)| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul d3 d4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f3, v3⟩ := mul_ok fe f2 (d5.trans (by norm_num))
  have e3 := rn_err (val (resF b a u) * val ((P.1 - d64 wOne) + P.2))
  rw [← v3] at e3
  have d6 : |val (resF b a u * ((P.1 - d64 wOne) + P.2))| ≤ 5 := by
    have := abs_le_of_sub e3; norm_num at this d5 ⊢; linarith only [this, d5]
  have d7 : |val (resF b a u * ((P.1 - d64 wOne) + P.2)) * val K| ≤ 2 ^ 23 := by
    rw [vK, abs_mul, abs_mul, hσ1, one_mul, abs_of_pos κp]
    exact (mul_le_mul d6 κ1 κp.le (by norm_num)).trans (by norm_num)
  obtain ⟨f4, v4⟩ := mul_ok f3 fK (d7.trans (by norm_num))
  have e4 := rn_err (val (resF b a u * ((P.1 - d64 wOne) + P.2)) * val K)
  rw [← v4, vK] at e4
  have d8 : |val (u * kr) * val P.2| ≤ 2 ^ 20 := by
    rw [vU, abs_mul, abs_of_pos hU0]
    exact (mul_le_mul hUb (s4.trans (by norm_num : (1 : ℝ) / 2 ^ 9 ≤ 1)) (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨f5, v5⟩ := mul_ok fU s2 (d8.trans (by norm_num))
  have e5 := rn_err (val (u * kr) * val P.2)
  rw [← v5] at e5
  have d9 : |val (u * kr * P.2) + val (resF b a u * ((P.1 - d64 wOne) + P.2) * K)| ≤ 2 ^ 25 := by
    have x1 := abs_add_le (val (u * kr * P.2)) (val (resF b a u * ((P.1 - d64 wOne) + P.2) * K))
    have x2 := abs_le_of_sub e5
    have x3 := abs_le_of_sub e4
    rw [vK] at d7
    norm_num at x1 x2 x3 d7 d8 ⊢; linarith only [x1, x2, x3, d7, d8]
  obtain ⟨f6, v6⟩ := add_ok f5 f4 (d9.trans (by norm_num))
  have e6 := rn_err (val (u * kr * P.2) + val (resF b a u * ((P.1 - d64 wOne) + P.2) * K))
  rw [← v6] at e6
  have d10 : |val (mulE b (u * kr) P.1 (u * kr * P.1)) + val (u * kr * P.2 + resF b a u * ((P.1 - d64 wOne) + P.2) * K)| ≤ 2 ^ 27 := by
    have x1 := abs_add_le (val (mulE b (u * kr) P.1 (u * kr * P.1))) (val (u * kr * P.2 + resF b a u * ((P.1 - d64 wOne) + P.2) * K))
    have x2 := abs_le_of_sub e6
    have x3 := abs_le_of_sub kE
    rw [abs_sub_comm] at x3
    norm_num at x1 x2 x3 d9 kp hUP ⊢; linarith only [x1, x2, x3, d9, kp, hUP]
  obtain ⟨f7, v7⟩ := add_ok fE f6 (d10.trans (by norm_num))
  have e7 := rn_err (val (mulE b (u * kr) P.1 (u * kr * P.1)) + val (u * kr * P.2 + resF b a u * ((P.1 - d64 wOne) + P.2) * K))
  rw [← v7] at e7
  rw [vU, mul_comm (val u)] at kp kE e5
  have sh2 : |2 ^ m * phi σ (val a) - 2 ^ m * (val u * h + σ * (1 - val a * val u) * (h - 1))| ≤ 2 ^ m * (1 / 2 ^ 82) := by
    rw [← mul_sub, abs_mul, abs_of_pos κp]
    refine mul_le_mul_of_nonneg_left (sh.trans ?_) κp.le
    have : |(1 - val a * val u) / val u| ≤ 1 / 2 ^ 42 := by
      rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
      norm_num at he u0 ⊢; linarith only [he, u0]
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this
    norm_num at this ⊢; linarith only [this]
  obtain ⟨g1, g2, g3, g4⟩ := far_real κ0 hσ1 u0 s5 s6 s3 s4 he ke e1 e2 e3 e4 e5 e6 kp kE e7 sh2
  refine ⟨fp, f7, g1, g2, ?_, ?_⟩
  · rw [mul_comm] at hUl; norm_num at hUl g3 ⊢; linarith only [hUl, g3]
  · rw [mul_comm] at hUb; norm_num at hUb g4 ⊢; linarith only [hUb, g4]

end Mathri.Special.Expint.F64
