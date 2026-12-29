/-
The fast path of the binary64 `logaddexp`: `log(1 + e^d)` as a pair (`gPair_spec`), and its sum with `M`
(`sumR_spec`).
-/
module

public import Mathri.Special.Logaddexp.F64.Fn
import Mathri.Special.Logaddexp.F64.FastReal
import Mathri.Special.F64.NearU
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Real.Exp
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Logaddexp.F64

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Exp2 Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2500

theorem errH (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 53 + η := by
  refine (round_err z).trans (le_of_eq ?_)
  unfold u; norm_num; ring

private theorem eta0 : 0 < η := by unfold η; positivity

private theorem eta120 : η ≤ 1 / 2 ^ 120 := by
  unfold η
  rw [show (1 : ℝ) / 2 ^ 120 = 2 ^ (-120 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem one_big {z : ℝ} (h : |z| ≤ 8) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans ((by norm_num : (8 : ℝ) = 2 ^ (3 : ℤ)).le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- `e^d` is far above the subnormal range. -/
theorem E_ge {d : ℝ} (h : -691 ≤ d) : η ≤ Real.exp d / 2 ^ 76 ∧ (2 : ℝ) ^ (-997 : ℤ) ≤ Real.exp d := by
  have h1 : (2 : ℝ) ^ (-997 : ℤ) ≤ Real.exp d := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    have := Mathri.Real.log2_gt
    push_cast; linarith only [this, h]
  refine ⟨?_, h1⟩
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  unfold η
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem half_spec' : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem m24_spec : Fin64 (d64 wM24) ∧ val (d64 wM24) = -24 := by
  have := of_decodes (w := wM24) (q := -24) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- `d <= -24`. -/
private theorem far_spec {Eh El : Binary64} {E : ℝ} (fh : Fin64 Eh) (fl : Fin64 El) (h0 : 0 < E)
    (h1 : E ≤ 1 / 2 ^ 34) (hη : η ≤ E / 2 ^ 75) (e1 : |val Eh + val El - E| ≤ E / 2 ^ 61) (e2 : |val El| ≤ E / 2 ^ 40) :
    Fin64 (El - Eh * d64 0x3fe0000000000000 * Eh) ∧
      |val Eh + val (El - Eh * d64 0x3fe0000000000000 * Eh) - Real.log (1 + E)| ≤ Real.log (1 + E) * (5 / 4) / 2 ^ 60 ∧
      |val (El - Eh * d64 0x3fe0000000000000 * Eh)| ≤ Real.log (1 + E) / 2 ^ 10 := by
  obtain ⟨fc, vc⟩ := half_spec'
  have hE1 : E ≤ 1 := h1.trans (by norm_num)
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have aE : |val Eh| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hE1, h0]
  have f1 : Fin64 (Eh * d64 0x3fe0000000000000) := mul_fin fh fc (one_big (by
    rw [vc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [aE]))
  have v1 := errH (val Eh * val (d64 0x3fe0000000000000))
  rw [← mul_val f1, vc, mul_one_div] at v1
  have q1 : |val (Eh * d64 0x3fe0000000000000)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (Eh * d64 0x3fe0000000000000)) (val Eh / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this v1
    linarith only [this, v1, aE, eta120]
  have hp : |val (Eh * d64 0x3fe0000000000000) * val Eh| ≤ 4 := by
    rw [abs_mul]
    have := mul_le_mul q1 aE (abs_nonneg _) (by norm_num); linarith only [this]
  have f2 : Fin64 (Eh * d64 0x3fe0000000000000 * Eh) := mul_fin f1 fh (one_big (hp.trans (by norm_num)))
  have v2 := errH (val (Eh * d64 0x3fe0000000000000) * val Eh)
  rw [← mul_val f2] at v2
  have q2 : |val El - val (Eh * d64 0x3fe0000000000000 * Eh)| ≤ 8 := by
    have a := abs_sub_abs_le_abs_sub (val (Eh * d64 0x3fe0000000000000 * Eh))
      (val (Eh * d64 0x3fe0000000000000) * val Eh)
    have b := abs_sub (val El) (val (Eh * d64 0x3fe0000000000000 * Eh))
    linarith only [a, b, v2, hp, e2, hE1, h0, eta120]
  have f3 : Fin64 (El - Eh * d64 0x3fe0000000000000 * Eh) := sub_fin fl f2 (one_big q2)
  have v3 := errH (val El - val (Eh * d64 0x3fe0000000000000 * Eh))
  rw [← sub_val f3] at v3
  exact ⟨f3, far_real h0 h1 hη e1 e2 v1 v2 v3⟩

variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- `X + T = 1 + Eh` exactly. -/
private theorem xt_spec {Eh : Binary64} (fh : Fin64 Eh) (h1 : 1 / 2 ^ 36 ≤ val Eh) (h2 : val Eh ≤ 1 + 1 / 2 ^ 30) :
    Fin64 (d64 wOne64 + Eh) ∧ 1 + 1 / 2 ^ 37 ≤ val (d64 wOne64 + Eh) ∧ val (d64 wOne64 + Eh) ≤ 5 / 2 ∧
      Fin64 (Eh - (d64 wOne64 + Eh - d64 wOne64)) ∧
      val (d64 wOne64 + Eh) + val (Eh - (d64 wOne64 + Eh - d64 wOne64)) = 1 + val Eh ∧
      |val (Eh - (d64 wOne64 + Eh - d64 wOne64))| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have b9 : (4 : ℝ) ≤ 2 ^ 900 := (by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨g1, g2, g3, g4⟩ := t2s_spec f1 fh (by rw [v1, abs_one]; linarith only [b9])
    (by rw [abs_of_nonneg (by linarith only [h1])]; linarith only [b9, h2])
  change Fin64 (d64 wOne64 + Eh) at g1
  change val (d64 wOne64 + Eh) = _ at g3
  change val (d64 wOne64 + Eh) + _ = _ at g4
  have e := errH (val (d64 wOne64) + val Eh)
  rw [← g3] at e
  rw [v1] at e g4
  rw [abs_of_pos (by linarith only [h1] : 0 < 1 + val Eh)] at e
  set X := d64 wOne64 + Eh
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have X1 : 1 + 1 / 2 ^ 37 ≤ val X := by linarith only [e1, h1, h2, eta120]
  have X2 : val X ≤ 5 / 2 := by linarith only [e2, h2, eta120]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val g1) 0 (by
    rw [zpow_zero, abs_of_pos (by linarith only [X1])]; linarith only [X1])
  have hg : OnGrid (val X - val (d64 wOne64)) := by
    have e : val X - val (d64 wOne64) = ((n - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (0 - 52 : ℤ) := by
      rw [hn, v1]; push_cast; rw [sub_mul]; norm_num
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : val X = n / 2 ^ 52 := by rw [hn]; norm_num; ring
    have k1 : (n : ℝ) ≤ 5 / 2 * 2 ^ 52 := by rw [← div_le_iff₀ (by positivity), ← this]; exact X2
    have k2 : (1 : ℝ) * 2 ^ 52 ≤ n := by rw [← le_div_iff₀ (by positivity), ← this]; linarith only [X1]
    have k1' : n ≤ 5 * 2 ^ 51 := by
      have : (n : ℝ) ≤ ((5 * 2 ^ 51 : ℤ) : ℝ) := by push_cast; linarith only [k1]
      exact_mod_cast this
    have k2' : 2 ^ 52 ≤ n := by
      have : ((2 ^ 52 : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith only [k2]
      exact_mod_cast this
    rw [abs_lt]; constructor <;> omega
  obtain ⟨f2, v2⟩ := sub_ex g1 f1 hg (by
    rw [v1, abs_of_nonneg (by linarith only [X1])]; linarith only [X2, (by norm_num : (4 : ℝ) ≤ 2 ^ 64)])
  have hT : val Eh - val (X - d64 wOne64) = val (t2s (d64 wOne64) Eh).2 := by rw [v2, v1]; linarith only [g4]
  have hT1 : |val (t2s (d64 wOne64) Eh).2| ≤ 1 / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [g4, e1, e2, h2, eta120, h1]
  obtain ⟨f3, v3⟩ := sub_ex fh f2 (by rw [hT]; exact onGrid_val g2) (by
    rw [hT]; exact hT1.trans (by norm_num))
  exact ⟨g1, X1, X2, f3, by rw [v3, hT, g4], by rw [v3, hT]; exact hT1⟩

/-- `d > -24`. -/
private theorem close_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {Eh El : Binary64} {E : ℝ}
    (fh : Fin64 Eh) (fl : Fin64 El) (h0 : 1 / 2 ^ 35 ≤ E) (h1 : E ≤ 1) (e1 : |val Eh + val El - E| ≤ E / 2 ^ 61)
    (e2 : |val El| ≤ E / 2 ^ 40) :
    let X := d64 wOne64 + Eh
    let q := lnPair b W X
    let g := q.2 + ((Eh - (X - d64 wOne64)) + El) / X
    Fin64 q.1 ∧ Fin64 g ∧ |val q.1 + val g - Real.log (1 + E)| ≤ Real.log (1 + E) * (5 / 4) / 2 ^ 60 ∧
      |val g| ≤ Real.log (1 + E) / 2 ^ 10 := by
  intro X q
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  obtain ⟨fX, X1, X2, fT, hX, hT⟩ := xt_spec fh (by linarith only [a1.1, a2.2, h0])
    (by linarith only [a1.2, a2.1, h1])
  change Fin64 X at fX
  change 1 + 1 / 2 ^ 37 ≤ val X at X1
  change val X ≤ 5 / 2 at X2
  change Fin64 (Eh - (X - d64 wOne64)) at fT
  change val X + val (Eh - (X - d64 wOne64)) = 1 + val Eh at hX
  change |val (Eh - (X - d64 wOne64))| ≤ 1 / 2 ^ 51 at hT
  have Xp : 0 < val X := by linarith only [X1]
  have hl : 1 / 2 ^ 50 ≤ |Real.log (val X)| := by
    have h := Real.one_sub_inv_le_log_of_pos Xp
    have h2 : (val X)⁻¹ ≤ 1 - 1 / 2 ^ 39 := by
      rw [inv_le_comm₀ Xp (by norm_num)]
      refine le_trans ?_ X1
      rw [inv_le_iff_one_le_mul₀ (by norm_num)]; norm_num
    refine le_trans ?_ (le_abs_self _)
    linarith only [h, h2]
  obtain ⟨p1, p2, p3, p4⟩ := lnPair_spec b hI fX (le_trans (by
    rw [show (1 : ℝ) = 2 ^ (0 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (show (1 : ℝ) ≤ val X by linarith only [X1])) hl
  change Fin64 q.1 at p1
  change Fin64 q.2 at p2
  change |val q.1 + val q.2 - _| ≤ _ at p3
  change |val q.2| ≤ _ at p4
  have hlX : |Real.log (val X)| ≤ 2 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith only [X1]))]
    have := Real.log_le_sub_one_of_pos Xp; linarith only [this, X2]
  generalize Eh - (X - d64 wOne64) = T at *
  intro g
  have z1 := abs_add_le (val T) (val El)
  have fn : Fin64 (T + El) := add_fin fT fl (one_big (by linarith only [z1, hT, e2, h1]))
  have v3 := errH (val T + val El)
  rw [← add_val fn] at v3
  have n1 := abs_sub_abs_le_abs_sub (val (T + El)) (val T + val El)
  have n2 : |val (T + El)| ≤ 1 := by linarith only [n1, v3, z1, hT, e2, h1, eta120]
  have n3 : |val (T + El) / val X| ≤ 1 := by
    rw [abs_div, abs_of_pos Xp]; exact (div_le_self (abs_nonneg _) (by linarith only [X1])).trans n2
  have fq : Fin64 ((T + El) / X) := div_fin fn fX Xp.ne' (one_big (n3.trans (by norm_num)))
  have v4 := errH (val (T + El) / val X)
  rw [← div_val fX fq] at v4
  have n4 := abs_sub_abs_le_abs_sub (val ((T + El) / X)) (val (T + El) / val X)
  have n5 := abs_add_le (val q.2) (val ((T + El) / X))
  have fg : Fin64 g := add_fin p2 fq (one_big (by linarith only [n5, n4, v4, n3, p4, hlX, eta120]))
  have v5 := errH (val q.2 + val ((T + El) / X))
  rw [← add_val fg] at v5
  exact ⟨p1, fg, near_real h0 h1 eta120 e1 e2 hX hT p3 p4 v3 v4 v5⟩

/-- **`log(1 + e^d)` as a pair.** -/
theorem gPair_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {dh Eh El : Binary64} {d : ℝ}
    (fd : Fin64 dh) (hd : |d - val dh| ≤ 1 / 2 ^ 42) (d0 : d ≤ 0) (d1 : -691 ≤ d) (fh : Fin64 Eh) (fl : Fin64 El)
    (e1 : |val Eh + val El - Real.exp d| ≤ Real.exp d / 2 ^ 61) (e2 : |val El| ≤ Real.exp d / 2 ^ 40) :
    Fin64 (gPair b W dh Eh El).1 ∧ Fin64 (gPair b W dh Eh El).2 ∧
      |val (gPair b W dh Eh El).1 + val (gPair b W dh Eh El).2 - Real.log (1 + Real.exp d)| ≤
        Real.log (1 + Real.exp d) * (5 / 4) / 2 ^ 60 ∧
      |val (gPair b W dh Eh El).2| ≤ Real.log (1 + Real.exp d) / 2 ^ 10 := by
  obtain ⟨f24, v24⟩ := m24_spec
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have hl := Mathri.Real.log2_gt
  have pw : ∀ n : ℕ, Real.exp (-n * Real.log 2) = 1 / 2 ^ n := fun n => by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, one_div]
  unfold gPair
  split
  · rename_i h
    rw [decide_eq_true_eq, lt_iff f24 fd, v24] at h
    refine close_spec b hI fh fl ?_ (Real.exp_le_one_iff.2 d0) e1 e2
    rw [← pw 35]; apply Real.exp_le_exp.2; push_cast; linarith only [h, hl, hd1]
  · rename_i h
    rw [decide_eq_true_eq, lt_iff f24 fd, v24, not_lt] at h
    obtain ⟨f, r⟩ := far_spec fh fl (Real.exp_pos d) (by
      rw [← pw 34]; apply Real.exp_le_exp.2; push_cast; have := Mathri.Real.log2_lt; linarith only [h, this, hd2])
      ((E_ge d1).1.trans (by linarith only [Real.exp_pos d])) e1 e2
    exact ⟨fh, f, r⟩

/-! ## The sum -/

private theorem cut_spec : Fin64 (d64 wCut) ∧ val (d64 wCut) = 1 / 2 ^ 5 ∧ Fin64 (d64 wCutN) ∧
    val (d64 wCutN) = -(1 / 2 ^ 5) := by
  have a := of_decodes (w := wCut) (q := 1 / 2 ^ 5) (by decide +kernel)
  have b := of_decodes (w := wCutN) (q := -(1 / 2 ^ 5)) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by norm_num), b.1, b.2.trans (by norm_num)⟩

/-- **The sum and its test.** -/
theorem sumR_spec {M g1 g2 : Binary64} {G : ℝ} (fM : Fin64 M) (f1 : Fin64 g1) (f2 : Fin64 g2) (hG : 0 < G)
    (hG1 : G ≤ 1) (hη : η ≤ G / 2 ^ 70) (hM : |val M| ≤ 2 ^ 64) (e1 : |val g1 + val g2 - G| ≤ G * (5 / 4) / 2 ^ 60)
    (e2 : |val g2| ≤ G / 2 ^ 10) :
    ∃ v : ℝ, Fin64 (sumR M g1 g2) ∧ val (sumR M g1 g2) = Model.roundAt fmt v ∧
      |v - (val M + G)| ≤ |val g1 + val g2 - G| + |val g2| / 2 ^ 53 + |val M + G| / 2 ^ 100 + G / 2 ^ 68 ∧
      (small (sumR M g1 g2) g1 = false → G ≤ 33 * |val M + G|) ∧
      (small (sumR M g1 g2) g1 = true → |val M + G| ≤ G / 31) := by
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  have g0 : |val g1| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hG, hG1]
  have p9 : (2 : ℝ) ^ 64 * 8 ≤ 2 ^ 900 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p10 : (2 : ℝ) ^ 900 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p64 : (1 : ℝ) ≤ 2 ^ 64 := by norm_num
  obtain ⟨fs, fr, vs, sr⟩ := t2s_spec fM f1 (by linarith only [hM, p9, p64]) (by linarith only [g0, p9, p64])
  have hs2 := errH (val M + val g1)
  rw [← vs, abs_sub_comm, show val M + val g1 - val (t2s M g1).1 = val (t2s M g1).2 by linarith only [sr]] at hs2
  have mg := abs_add_le (val M) (val g1)
  have r1 : |val (t2s M g1).2| ≤ 2 ^ 64 := by linarith only [hs2, mg, hM, g0, eta120, p64]
  have r2 := abs_add_le (val (t2s M g1).2) (val g2)
  have fw : Fin64 ((t2s M g1).2 + g2) := add_fin fr f2 (by linarith only [r1, r2, e2, hG1, p9, p10, p64])
  have hw := errH (val (t2s M g1).2 + val g2)
  rw [← add_val fw] at hw
  have r3 := abs_sub_abs_le_abs_sub (val ((t2s M g1).2 + g2)) (val (t2s M g1).2 + val g2)
  have r4 := abs_add_le (val (t2s M g1).1) (val ((t2s M g1).2 + g2))
  have r5 := abs_sub (val M + val g1) (val (t2s M g1).2)
  rw [show val M + val g1 - val (t2s M g1).2 = val (t2s M g1).1 by linarith only [sr]] at r5
  have fR : Fin64 (sumR M g1 g2) := add_fin fs fw (by
    linarith only [r1, r2, r3, r4, r5, hw, mg, hM, g0, e2, hG1, eta120, p9, p10, p64])
  have vR : val (sumR M g1 g2) = Model.roundAt fmt (val (t2s M g1).1 + val ((t2s M g1).2 + g2)) := add_val fR
  have hR := errH (val (t2s M g1).1 + val ((t2s M g1).2 + g2))
  rw [← vR] at hR
  obtain ⟨c1, c2, c3, c4⟩ := cut_spec
  have k1 : |val g1 / 2 ^ 5| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 5)]; linarith only [g0]
  have m1 : Fin64 (g1 * d64 wCut) := mul_fin f1 c1 (by
    rw [c2, mul_one_div]; exact one_big (k1.trans (by norm_num)))
  have m2 : Fin64 (g1 * d64 wCutN) := mul_fin f1 c3 (by
    rw [c4, mul_neg, mul_one_div, abs_neg]; exact one_big (k1.trans (by norm_num)))
  have w1 : val (g1 * d64 wCut) = Model.roundAt fmt (val g1 / 2 ^ 5) := by rw [mul_val m1, c2, mul_one_div]
  have w2 : val (g1 * d64 wCutN) = -val (g1 * d64 wCut) := by
    rw [mul_val m2, c4, mul_neg, mul_one_div, w1, Model.roundAt_neg]; rfl
  have hc := errH (val g1 / 2 ^ 5)
  rw [← w1] at hc
  have hsm : small (sumR M g1 g2) g1 = decide (|val (sumR M g1 g2)| < val (g1 * d64 wCut)) := by
    unfold small
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, lt_iff fR m1, lt_iff m2 fR, w2, abs_lt]
    split <;> simp_all
  obtain ⟨o1, o2, o3⟩ := sum_real hG hη e1 e2 sr hs2 hw hR hc
  rw [hsm]
  exact ⟨_, fR, vR, o1, fun h => o2 (of_decide_eq_false h), fun h => o3 (of_decide_eq_true h)⟩

end Mathri.Special.Logaddexp.F64
