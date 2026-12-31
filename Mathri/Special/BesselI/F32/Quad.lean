/-
The rounding error of the scheme by four coefficients at a time (`Mathri.Special.BesselI.quadF`, `segGoQ`): as
for Horner's scheme (`Mathri.Special.BesselI.F32.Err`), `n + 1` terms are within `(n + 1)·17/8·u`
(`segGoQ_err`). `t²` and `t⁴` are within `u` and about `3u`, so a step in `t⁴` adds less than the four
steps of Horner's scheme that it replaces (`step4`).
-/
module

public import Mathri.Special.BesselI.F32.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselI

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

private theorem rn (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + η := by
  have := roundAt_err z; rwa [u_eq, show (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 by norm_num] at this

private theorem η_small : η ≤ 1 / 2 ^ 1060 := by
  unfold η
  rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem η0 : 0 ≤ η := by unfold η; positivity

/-- The square of an inexact square. -/
private theorem sq_bd {s a y : ℝ} (s0 : 0 ≤ s) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2 ^ 100)
    (e : |a - s| ≤ 1 / 2 ^ 53 * s + y) : |a * a - s ^ 2| ≤ 17 / 2 ^ 56 * s ^ 2 + 2 * y := by
  have hsq : 2 * s ≤ 1 + s ^ 2 := by
    have := sq_nonneg (s - 1); linarith only [this]
  have q0 : 0 ≤ s ^ 2 := sq_nonneg _
  have ys : y * (2 * s) ≤ y * (1 + s ^ 2) := mul_le_mul_of_nonneg_left hsq y0
  have yq : y * s ^ 2 ≤ 1 / 2 ^ 100 * s ^ 2 := mul_le_mul_of_nonneg_right y1 q0
  have yy : y * y ≤ 1 / 2 ^ 100 * y := mul_le_mul_of_nonneg_right y1 y0
  have d2 : (a - s) * (a - s) ≤ (1 / 2 ^ 53 * s + y) * (1 / 2 ^ 53 * s + y) := by
    rw [← abs_mul_abs_self (a - s)]
    exact mul_le_mul e e (abs_nonneg _) (by positivity)
  have d1 : |s * (a - s)| ≤ s * (1 / 2 ^ 53 * s + y) := by
    rw [abs_mul, abs_of_nonneg s0]; exact mul_le_mul_of_nonneg_left e s0
  have d1' := abs_le.1 d1
  have d0 := mul_self_nonneg (a - s)
  have e' : a * a - s ^ 2 = 2 * (s * (a - s)) + (a - s) * (a - s) := by ring
  rw [e', abs_le]
  constructor <;> linarith only [d1'.1, d1'.2, d2, d0, ys, yq, yy, q0, y0]

/-- What `t²` and `t⁴` are within. -/
structure Powers (t t2 t4 : Binary64) : Prop where
  f : Fin64 t
  t0 : 0 ≤ val t
  f2 : Fin64 t2
  f4 : Fin64 t4
  e2 : |val t2 - val t ^ 2| ≤ 1 / 2 ^ 53 * val t ^ 2 + η
  e4 : |val t4 - val t ^ 4| ≤ 26 / 2 ^ 56 * val t ^ 4 + 4 * η

theorem powers {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t) (ht : val t ≤ 2 ^ 40) :
    Powers t (t * t) (t * t * (t * t)) := by
  have hb : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hη := η_small
  have hη' : η ≤ 1 / 2 ^ 100 := hη.trans (by norm_num)
  have n0 := η0
  set s := val t ^ 2 with hs
  have s0 : 0 ≤ s := sq_nonneg _
  have s1 : s ≤ 2 ^ 80 := by
    rw [hs, show (2 : ℝ) ^ 80 = (2 ^ 40) ^ 2 by norm_num]; exact pow_le_pow_left₀ t0 ht 2
  have f2 : Fin64 (t * t) := by
    refine mul_fin ft ft (le_trans ?_ hb)
    rw [← sq, abs_of_nonneg s0]; exact s1.trans (by norm_num)
  have e2 : |val (t * t) - s| ≤ 1 / 2 ^ 53 * s + η := by
    rw [mul_val f2, ← sq, ← hs]
    have := rn s
    rwa [abs_of_nonneg s0] at this
  set a := val (t * t) with ha
  have e2' := abs_le.1 e2
  have a1 : |a| ≤ 2 ^ 81 := by
    rw [abs_le]; constructor <;> linarith only [e2'.1, e2'.2, s0, s1, hη', n0]
  have f4 : Fin64 (t * t * (t * t)) := by
    refine mul_fin f2 f2 (le_trans ?_ hb)
    rw [← ha, abs_mul]
    exact (mul_le_mul a1 a1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  refine ⟨ft, t0, f2, f4, e2, ?_⟩
  rw [mul_val f4, ← ha, show val t ^ 4 = s ^ 2 by rw [hs]; ring]
  -- the square of the rounded `t²`
  have q0 : 0 ≤ s ^ 2 := sq_nonneg _
  have b1 : |a * a - s ^ 2| ≤ 17 / 2 ^ 56 * s ^ 2 + 2 * η := sq_bd s0 n0 hη' e2
  have b1' := abs_le.1 b1
  have aa : |a * a| ≤ (1 + 1 / 2 ^ 50) * s ^ 2 + 2 * η := by
    rw [abs_of_nonneg (mul_self_nonneg a)]; linarith only [b1'.2, q0]
  have r := rn (a * a)
  have := abs_sub_le (Model.roundAt fmt (a * a)) (a * a) (s ^ 2)
  linarith only [this, r, b1, aa, q0, n0]

/-- The terms above, in the absolute error of a power. -/
private theorem eta_serS (ν : ℕ) {t q : ℝ} (t0 : 0 ≤ t) (hq : 1 ≤ t → 1 ≤ q) (q0 : 0 ≤ q)
    {j a m : ℕ} (hm : m ≤ 1000) {G : ℝ} (hG : bC ν j ≤ G) :
    4 * η * serS ν t (j + a) m ≤ 1 / 2 ^ 60 * (serS ν t (j + a) m * q + G) := by
  have H0 : 0 ≤ serS ν t (j + a) m := (bC_pos ν _).le.trans (bC_le_serS ν t0 m _)
  have c0 := (bC_pos ν j).le
  have hη := η_small
  have n0 := η0
  have G0 : 0 ≤ G := c0.trans hG
  rcases le_total t 1 with h | h
  · have h1 : serS ν t (j + a) m ≤ 1001 * G := by
      rw [serS_eq]
      refine (Finset.sum_le_card_nsmul _ _ G fun i _ => ?_).trans ?_
      · have k1 : bC ν (j + a + i) ≤ bC ν j := by
          rw [show j + a + i = (a + i) + j by omega]; exact bC_add_le ν _ j
        exact (mul_le_of_le_one_right (bC_pos _ _).le (pow_le_one₀ t0 h)).trans (k1.trans hG)
      · rw [Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) G0
    have k2 : 4 * η * serS ν t (j + a) m ≤ 4 * (1 / 2 ^ 1060) * (1001 * G) :=
      mul_le_mul (by linarith only [hη]) h1 H0 (by positivity)
    have := mul_nonneg H0 q0
    linarith only [k2, this, G0]
  · have k1 : serS ν t (j + a) m ≤ serS ν t (j + a) m * q := le_mul_of_one_le_right H0 (hq h)
    have k2 : 4 * η * serS ν t (j + a) m ≤ 1 / 2 ^ 60 * serS ν t (j + a) m :=
      mul_le_mul_of_nonneg_right ((by linarith only [hη] : 4 * η ≤ 4 * (1 / 2 ^ 1060)).trans
        (by norm_num)) H0
    linarith only [k1, k2, G0]

/-- The error of a product with an inexact multiplier. -/
private theorem prod_bd {h m H M α δ e : ℝ} (H0 : 0 ≤ H) (M0 : 0 ≤ M) (α0 : 0 ≤ α)
    (eh : |h - H| ≤ α * H) (em : |m - M| ≤ δ * M + e) :
    |h * m - H * M| ≤ (α + δ + α * δ) * (H * M) + (1 + α) * e * H := by
  have m1 : |m| ≤ (1 + δ) * M + e := by
    have := abs_sub_abs_le_abs_sub m M
    rw [abs_of_nonneg M0] at this; linarith only [this, em]
  have h1 : |(h - H) * m| ≤ α * H * ((1 + δ) * M + e) := by
    rw [abs_mul]; exact mul_le_mul eh m1 (abs_nonneg _) (mul_nonneg α0 H0)
  have h2 : |H * (m - M)| ≤ H * (δ * M + e) := by
    rw [abs_mul, abs_of_nonneg H0]; exact mul_le_mul_of_nonneg_left em H0
  have := abs_add_le ((h - H) * m) (H * (m - M))
  rw [show (h - H) * m + H * (m - M) = h * m - H * M by ring] at this
  linarith only [this, h1, h2]

section

variable (fm : Bool) {ν : ℕ} {t t2 t4 : Binary64} (P : Powers t t2 t4) (hF : serF ν (val t) ≤ 2 ^ 200)
include P hF

/-- A group of four coefficients. -/
theorem grp_err {j a b c d : ℕ} {rest : List ℕ} (h : wordsOK ν j (a :: b :: c :: d :: rest) = true) :
    Fin64 (grpF fm t t2 a b c d) ∧
      |val (grpF fm t t2 a b c d) - serS ν (val t) j 3| ≤ 60 / 2 ^ 56 * serS ν (val t) j 3 := by
  have h2 := (wordsOK_head (wordsOK_head h).2).2
  obtain ⟨-, -, hc⟩ := (wordsOK_head h).1
  have h1 : wordsOK ν j [a, b] = true := wordsOK_take 2 h
  have h3 : wordsOK ν (j + 2) [c, d] = true := by
    have := wordsOK_take 2 h2
    rwa [show j + 1 + 1 = j + 2 by omega] at this
  obtain ⟨f1, e1⟩ := horn_err fm P.f P.t0 hF [b] a j h1 (by simp)
  obtain ⟨f3, e3⟩ := horn_err fm P.f P.t0 hF [d] c (j + 2) h3 (by simp)
  change Fin64 (maF fm (f64w b) t (f64w a)) at f1
  change Fin64 (maF fm (f64w d) t (f64w c)) at f3
  change |val (maF fm (f64w b) t (f64w a)) - serS ν (val t) j 1| ≤
    ((2 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) j 1 at e1
  change |val (maF fm (f64w d) t (f64w c)) - serS ν (val t) (j + 2) 1| ≤
    ((2 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) (j + 2) 1 at e3
  have es : serS ν (val t) j 3 = serS ν (val t) (j + 2) 1 * val t ^ 2 + serS ν (val t) j 1 := by
    simp only [serS, show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega]; ring
  have G0 : bC ν j ≤ serS ν (val t) j 1 := bC_le_serS ν P.t0 1 j
  have H0 : 0 ≤ serS ν (val t) (j + 2) 1 := (bC_pos ν _).le.trans (bC_le_serS ν P.t0 1 _)
  have g0 := (bC_pos ν j).le.trans G0
  have M0 : (0 : ℝ) ≤ val t ^ 2 := sq_nonneg _
  have p0 := mul_nonneg H0 M0
  have eη := eta_serS ν (q := val t ^ 2) P.t0 (fun h => one_le_pow₀ h) M0 (a := 2) (m := 1)
    (by norm_num) G0
  have em := P.e2
  have hb := serS_le ν P.t0 j 3
  rw [es] at hb ⊢
  generalize serS ν (val t) (j + 2) 1 = H at *
  generalize serS ν (val t) j 1 = G at *
  have pb := prod_bd H0 M0 (by positivity) e3 em
  have n0 := η0
  have ηH := mul_nonneg n0 H0
  unfold grpF
  have key := step_core fm f3 P.f2 f1 p0 (c := G) (ε := 43 / 2 ^ 56) (hc.trans G0) (by norm_num) (by
    push_cast at pb e1 ⊢
    linarith only [pb, e1, eη, ηH, p0, g0]) (hb.trans hF)
  exact ⟨key.1, key.2.trans (le_of_eq (by ring))⟩

/-- A step in `t⁴`: four coefficients below `n + 1` terms. -/
theorem step4 {j a b c d n : ℕ} {rest : List ℕ} (h : wordsOK ν j (a :: b :: c :: d :: rest) = true)
    (hn : n ≤ 1000) {r : Binary64} (fr : Fin64 r)
    (er : |val r - serS ν (val t) (j + 4) n| ≤
      ((n + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) (j + 4) n) :
    Fin64 (maF fm r t4 (grpF fm t t2 a b c d)) ∧
      |val (maF fm r t4 (grpF fm t t2 a b c d)) - serS ν (val t) j (n + 4)| ≤
        ((n + 4 + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) j (n + 4) := by
  obtain ⟨fg, eg⟩ := grp_err fm P hF h
  obtain ⟨-, -, hc⟩ := (wordsOK_head h).1
  have es : serS ν (val t) j (n + 4) =
      serS ν (val t) (j + 4) n * val t ^ 4 + serS ν (val t) j 3 := by
    simp only [serS, show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega,
      show j + 3 + 1 = j + 4 by omega]; ring
  have G0 : bC ν j ≤ serS ν (val t) j 3 := bC_le_serS ν P.t0 3 j
  have H0 : 0 ≤ serS ν (val t) (j + 4) n := (bC_pos ν _).le.trans (bC_le_serS ν P.t0 n _)
  have g0 := (bC_pos ν j).le.trans G0
  have M0 : (0 : ℝ) ≤ val t ^ 4 := pow_nonneg P.t0 4
  have p0 := mul_nonneg H0 M0
  have eη := eta_serS ν (q := val t ^ 4) P.t0 (fun h => one_le_pow₀ h) M0 (a := 4) (m := n) hn G0
  have em := P.e4
  have hb := serS_le ν P.t0 j (n + 4)
  rw [es] at hb ⊢
  generalize serS ν (val t) (j + 4) n = H at *
  generalize serS ν (val t) j 3 = G at *
  set α : ℝ := ((n + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) with hα
  have hn' : ((n + 1 : ℕ) : ℝ) ≤ 1001 := by exact_mod_cast Nat.succ_le_succ hn
  have hn0 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have α0 : 17 / 2 ^ 56 ≤ α := le_mul_of_one_le_left (by norm_num) hn0
  have α1 : α ≤ 1001 * (17 / 2 ^ 56) := mul_le_mul_of_nonneg_right hn' (by norm_num)
  have αp : 0 ≤ α := le_trans (by norm_num) α0
  have pb := prod_bd H0 M0 αp er em
  have n0 := η0
  have ηH := mul_nonneg n0 H0
  have k1 : α * (26 / 2 ^ 56) * (H * val t ^ 4) ≤ 1 / 2 ^ 56 * (H * val t ^ 4) :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right α1 (by norm_num)).trans (by norm_num)) p0
  have k2 : (1 + α) * (4 * η) * H ≤ 2 * (4 * η * H) := by
    have : (1 + α) * (4 * η * H) ≤ 2 * (4 * η * H) :=
      mul_le_mul_of_nonneg_right (by linarith only [α1]) (by linarith only [ηH])
    linarith only [this]
  have αg : 17 / 2 ^ 56 * G ≤ α * G := mul_le_mul_of_nonneg_right α0 g0
  have αp' : 17 / 2 ^ 56 * (H * val t ^ 4) ≤ α * (H * val t ^ 4) := mul_le_mul_of_nonneg_right α0 p0
  generalize η = y at pb eη k2
  have key := step_core fm fr P.f4 fg p0 (c := G) (ε := α + 50 / 2 ^ 56) (hc.trans G0)
    (by linarith only [α1]) (by linarith only [pb, eg, eη, k1, k2, αg, αp', p0, g0]) (hb.trans hF)
  refine ⟨key.1, key.2.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg p0 g0))⟩
  have e : ((n + 4 + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) = α + 68 / 2 ^ 56 := by rw [hα]; push_cast; ring
  rw [e]; linarith only

omit P hF in
/-- `(m + 1)·17/2^56` of the series, with the coefficients `cs` added below by Horner's scheme. -/
theorem hornTo_err (ft : Fin64 t) (t0 : 0 ≤ val t) (hF : serF ν (val t) ≤ 2 ^ 200) {a : Binary64}
    {m : ℕ} (fa : Fin64 a) :
    ∀ (cs : List ℕ) (j : ℕ), wordsOK ν j cs = true → m + cs.length ≤ 1000 →
      |val a - serS ν (val t) (j + cs.length) m| ≤
        ((m + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) (j + cs.length) m →
      Fin64 (hornToF fm t a cs) ∧ |val (hornToF fm t a cs) - serS ν (val t) j (m + cs.length)| ≤
        ((m + cs.length + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) j (m + cs.length)
  | [], _, _, _, ea => ⟨fa, ea⟩
  | v :: cs, j, h, hl, ea => by
    obtain ⟨⟨f, e, hc⟩, h'⟩ := wordsOK_head h
    rw [List.length_cons] at hl ea ⊢
    rw [show j + (cs.length + 1) = j + 1 + cs.length by omega] at ea
    obtain ⟨fi, ei⟩ := hornTo_err ft t0 hF fa cs (j + 1) h' (by omega) ea
    have H0 : 0 ≤ serS ν (val t) (j + 1) (m + cs.length) :=
      (bC_pos ν _).le.trans (bC_le_serS ν t0 _ _)
    have hn' : ((m + cs.length + 1 : ℕ) : ℝ) ≤ 1001 := by exact_mod_cast (by omega : _ ≤ 1001)
    have hn0 : (1 : ℝ) ≤ ((m + cs.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hb := serS_le ν t0 j (m + cs.length + 1)
    rw [serS] at hb
    have := step_err fm fi ft f H0 t0 hc (by linarith only [hn0]) (by linarith only [hn']) ei e
      (hb.trans hF)
    rw [show m + (cs.length + 1) = m + cs.length + 1 by omega, serS, hornToF]
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    push_cast; ring

/-- A segment: `quadToF` adds the coefficients `cs` below. -/
theorem quadTo_err {a : Binary64} {m : ℕ} (fa : Fin64 a) (cs : List ℕ) :
    ∀ (j : ℕ), wordsOK ν j cs = true → m + cs.length ≤ 1000 →
      |val a - serS ν (val t) (j + cs.length) m| ≤
        ((m + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) (j + cs.length) m →
      Fin64 (quadToF fm t t2 t4 a cs) ∧
        |val (quadToF fm t t2 t4 a cs) - serS ν (val t) j (m + cs.length)| ≤
          ((m + cs.length + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) j (m + cs.length) := by
  fun_induction quadToF fm t t2 t4 a cs with
  | case1 c0 c1 c2 c3 cs ih =>
    intro j h hl ea
    simp only [List.length_cons] at hl ea ⊢
    have h' := (wordsOK_head (wordsOK_head (wordsOK_head (wordsOK_head h).2).2).2).2
    rw [show j + 1 + 1 + 1 + 1 = j + 4 by omega] at h'
    rw [show j + (cs.length + 1 + 1 + 1 + 1) = j + 4 + cs.length by omega] at ea
    obtain ⟨fr, er⟩ := ih (j + 4) h' (by omega) ea
    have := step4 fm P hF h (by omega : m + cs.length ≤ 1000) fr er
    rwa [show m + (cs.length + 1 + 1 + 1 + 1) = m + cs.length + 4 by omega]
  | case2 cs _ => exact fun j h hl ea => hornTo_err fm P.f P.t0 hF fa cs j h hl ea

/-- All the coefficients `w :: ws`. -/
theorem quad_err (w : ℕ) (ws : List ℕ) : ∀ (j : ℕ), wordsOK ν j (w :: ws) = true → ws.length ≤ 1000 →
    Fin64 (quadF fm t t2 t4 w ws) ∧ |val (quadF fm t t2 t4 w ws) - serS ν (val t) j ws.length| ≤
      ((ws.length + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) j ws.length := by
  fun_induction quadF fm t t2 t4 w ws with
  | case1 w c1 c2 c3 c4 rest ih =>
    intro j h hl
    simp only [List.length_cons] at hl ⊢
    have h' := (wordsOK_head (wordsOK_head (wordsOK_head (wordsOK_head h).2).2).2).2
    rw [show j + 1 + 1 + 1 + 1 = j + 4 by omega] at h'
    obtain ⟨fr, er⟩ := ih (j + 4) h' (by omega)
    have := step4 fm P hF h (by omega : rest.length ≤ 1000) fr er
    rwa [show rest.length + 1 + 1 + 1 + 1 = rest.length + 4 by omega]
  | case2 w ws _ => exact fun j h hl => horn_err fm P.f P.t0 hF ws w j h hl

end

/-- The index of the top coefficient that the rows `S` choose for `ax`, counted from `k`, of `k + L`. -/
def segN (ax : BitVec 32) (k L : ℕ) : List (BitVec 32 × ℕ) → ℕ
  | [] => L
  | r :: rs => if ax.toNat < r.1.toNat then min (r.2 - k) L else segN ax k L rs

private theorem segN_shift (ax : BitVec 32) (k d L : ℕ) (hd : d ≤ L) :
    ∀ S : List (BitVec 32 × ℕ), (∀ r ∈ S, k + d ≤ r.2) → segN ax k L S = d + segN ax (k + d) (L - d) S
  | [], _ => by simp only [segN]; omega
  | r :: rs, h => by
    have hr := h r List.mem_cons_self
    have ih := segN_shift ax k d L hd rs fun r' m => h r' (List.mem_cons_of_mem _ m)
    rw [segN, segN, ih]
    split_ifs
    · omega
    · rfl

/-- **The segments** of `segGoQ`, from the coefficient `k` on. -/
theorem segGoQ_err (fm : Bool) {ν : ℕ} {t t2 t4 : Binary64} (P : Powers t t2 t4)
    (hF : serF ν (val t) ≤ 2 ^ 200) (ax : BitVec 32) :
    ∀ (S : List (BitVec 32 × ℕ)) (w : ℕ) (ws : List ℕ) (k : ℕ), wordsOK ν k (w :: ws) = true →
      ws.length ≤ 1000 →
      Fin64 (segGoQ fm ax t t2 t4 S w ws k) ∧
        |val (segGoQ fm ax t t2 t4 S w ws k) - serS ν (val t) k (segN ax k ws.length S)| ≤
          ((segN ax k ws.length S + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) *
            serS ν (val t) k (segN ax k ws.length S)
  | [], w, ws, k, h, hl => by
    rw [segGoQ, segN]; exact quad_err fm P hF w ws k h hl
  | r :: rs, w, ws, k, h, hl => by
    rw [segGoQ]
    split
    · rename_i hk
      obtain ⟨h1, h2, h3⟩ := hk
      have hg : ws.getD (r.2 - k - 1) 0 = ws[r.2 - k - 1] := by simp [List.getD, h2]
      have hd : ws.drop (r.2 - k - 1) = ws.getD (r.2 - k - 1) 0 :: ws.drop (r.2 - k) := by
        rw [List.drop_eq_getElem_cons h2, hg, show r.2 - k - 1 + 1 = r.2 - k by omega]
      generalize hv : ws.getD (r.2 - k - 1) 0 = v at *
      have la : (w :: ws.take (r.2 - k - 1)).length = r.2 - k := by
        rw [List.length_cons, List.length_take]; omega
      have hs : w :: ws = (w :: ws.take (r.2 - k - 1)) ++ v :: ws.drop (r.2 - k) := by
        rw [← hd, List.cons_append, List.take_append_drop]
      -- the words from the coefficient `r.2` on
      have hdrop : ∀ (n j : ℕ) (l : List ℕ), wordsOK ν j l = true → wordsOK ν (j + n) (l.drop n) = true := by
        intro n
        induction n with
        | zero => intro j l hl; exact hl
        | succ n ih =>
          intro j l hl
          cases l with
          | nil => rfl
          | cons x l =>
            rw [List.drop_succ_cons, show j + (n + 1) = j + 1 + n by omega]
            exact ih (j + 1) l (wordsOK_head hl).2
      have hw : wordsOK ν r.2 (v :: ws.drop (r.2 - k)) = true := by
        have := hdrop (r.2 - k) k _ h
        rw [show k + (r.2 - k) = r.2 by omega] at this
        rwa [show (w :: ws).drop (r.2 - k) = v :: ws.drop (r.2 - k) by
          conv => lhs; rw [hs]
          rw [List.drop_left' la]] at this
      have hw0 : wordsOK ν k (w :: ws.take (r.2 - k - 1)) = true := by
        have := wordsOK_take (r.2 - k) h
        rwa [show r.2 - k = r.2 - k - 1 + 1 by omega, List.take_succ_cons] at this
      have e2 : k + (r.2 - k) = r.2 := by omega
      -- the value of the terms above
      have key : ∃ m, segN ax k ws.length (r :: rs) = m + (r.2 - k) ∧ m + (r.2 - k) ≤ 1000 ∧
          Fin64 (if ax.toNat < r.1.toNat then f64w v
            else segGoQ fm ax t t2 t4 rs v (ws.drop (r.2 - k)) r.2) ∧
          |val (if ax.toNat < r.1.toNat then f64w v
              else segGoQ fm ax t t2 t4 rs v (ws.drop (r.2 - k)) r.2) - serS ν (val t) r.2 m| ≤
            ((m + 1 : ℕ) : ℝ) * (17 / 2 ^ 56) * serS ν (val t) r.2 m := by
        rw [segN]
        split_ifs with hax
        · obtain ⟨⟨f, e, -⟩, -⟩ := wordsOK_head hw
          refine ⟨0, by omega, by omega, f, e.trans ?_⟩
          rw [serS]
          have := (bC_pos ν r.2).le
          push_cast; linarith only [this]
        · have hlt : (ws.drop (r.2 - k)).length = ws.length - (r.2 - k) := List.length_drop
          have ih := segGoQ_err fm P hF ax rs v (ws.drop (r.2 - k)) r.2 hw (by omega)
          rw [hlt] at ih
          have sh := segN_shift ax k (r.2 - k) ws.length (by omega) rs fun r' m => by
            rw [e2]; exact of_decide_eq_true (List.all_eq_true.1 h3 r' m)
          rw [e2] at sh
          have le : ∀ S : List (BitVec 32 × ℕ), segN ax k ws.length S ≤ ws.length := by
            intro S
            induction S with
            | nil => exact le_rfl
            | cons r S ih => rw [segN]; split_ifs <;> omega
          have := le rs
          exact ⟨_, by omega, by omega, ih.1, ih.2⟩
      obtain ⟨m, em, hm, fa, ea⟩ := key
      have := quadTo_err fm P hF fa (w :: ws.take (r.2 - k - 1)) k hw0 (by rw [la]; exact hm)
        (by rw [la, e2]; exact ea)
      rw [la, ← em] at this
      exact this
    · rw [segN]
      split_ifs with hax
      · have hlt : (ws.take (r.2 - k)).length = min (r.2 - k) ws.length := List.length_take
        have hw : wordsOK ν k (w :: ws.take (r.2 - k)) = true := by
          have := wordsOK_take (r.2 - k + 1) h
          rwa [List.take_succ_cons] at this
        have := quad_err fm P hF w (ws.take (r.2 - k)) k hw (by omega)
        rwa [hlt] at this
      · exact segGoQ_err fm P hF ax rs w ws k h hl

end Mathri.Special.BesselI
