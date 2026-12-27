/-
`mathri_comp_ellint_2_p16` outside round-to-nearest (`Mathri.AltMode64`): its own program
(`Mathri.Special.CompEllint2.eFnIR`), in the caller's mode, on every finite input, within `2^16` ulp,
without FMA and without an axiom. The subtrahend `x²/2 + 2v` is within `2900` units of `2^-53`,
absolute, and `K ≤ 20`.
-/
module

public import Mathri.Special.CompEllint2.F64.P16.Gen
public import Mathri.Special.CompEllint2.Spec
public import Mathri.Special.CompEllint2.Promise
public import Mathri.Special.CompEllint1.F64.AnyMode.NoFma
public import Mathri.Promise.Alt64
import Mathri.Special.F64.NearU
import Mathri.F64.Err
import Mathri.F64.Class
import Mathri.Special.F32.Via64
import Mathri.Special.Asech.F64.Spec

@[expose] public section

namespace Mathri.Special.CompEllint2.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Agm Mathri.Special.CompEllint1 Mathri.Special.CompEllint2
  Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.CompEllint1.F64.AnyMode (kM compM kIR_evalM comp_near kM_rel)

set_option exponentiation.threshold 2000

/-- `(a - b)²/8` in the mode. -/
noncomputable def dqM (m : Mode) (a b : Binary64) : Binary64 :=
  mul64M m (mul64M m (sub64M m a b) (sub64M m a b)) (d64 0x3fc0000000000000)

/-- `itW` in the mode. -/
noncomputable def itWM (m : Mode) : ℕ → Binary64 → Binary64 → Binary64
  | 0, a, b => dqM m a b
  | n + 1, a, b => add64M m (dqM m a b)
      (add64M m (itWM m n (amM m a b) (gmM m a b)) (itWM m n (amM m a b) (gmM m a b)))

/-- `x²/2 + 2v` in the mode. -/
noncomputable def defM (m : Mode) (x : Binary64) : Binary64 :=
  add64M m (mul64M m (mul64M m x x) (d64 0x3fe0000000000000))
    (add64M m (itWM m 6 (d64 0x3ff0000000000000) (compM m x))
      (itWM m 6 (d64 0x3ff0000000000000) (compM m x)))

/-- `E(x)` for `|x| < 1` in the mode. -/
noncomputable def eM (m : Mode) (x : Binary64) : Binary64 :=
  mul64M m (kM m x) (sub64M m (d64 0x3ff0000000000000) (defM m x))

private theorem am_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a b : Binary64) (ρ : Env Γ) :
    (amIR (v# 1) (v# 0)).evalM m pool (.cons b (.cons a ρ)) = amM m a b := rfl

private theorem gm_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a b : Binary64) (c : Ty.denote .f64) (ρ : Env Γ) :
    (gmIR false (v# 2) (v# 1)).evalM m pool (.cons c (.cons b (.cons a ρ))) = gmM m a b := rfl

private theorem dq_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a b : Binary64) (ρ : Env Γ) :
    (dqIR (Γ := Γ)).evalM m pool (.cons b (.cons a ρ)) = dqM m a b := rfl

theorem itWIR_evalM (m : Mode) (pool : Nat → Binary32) (n : ℕ) :
    ∀ {Γ : List Ty} (a b : Binary64) (ρ : Env Γ),
      (itWIR n).evalM m pool (.cons b (.cons a ρ)) = itWM m n a b := by
  induction n with
  | zero => intro Γ a b ρ; exact dq_evalM m pool a b ρ
  | succ n ih =>
    intro Γ a b ρ
    simp only [itWIR, Exp.evalM, Env.get, am_evalM, gm_evalM, dq_evalM, ih, itWM]

theorem eIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    eIR.evalM m pool (.cons x ρ) = eM m x := by
  unfold eIR eM defM compIR compM
  simp only [Exp.evalM, Env.get, itWIR_evalM, kIR_evalM]

private theorem chE_ok : Chain (1 / 2 ^ 38) [8193, 46, 7 / 2, 39 / 32, 2059 / 2048, 262145 / 262144]
    (2 ^ 28) := by
  simp only [Chain]
  norm_num

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wh : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w8 : Fin64 (d64 0x3fc0000000000000) ∧ val (d64 0x3fc0000000000000) = 1 / 8 := by
  have := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- An operation error against a bound of the exact result. -/
private theorem opB {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ 2 * B / 2 ^ 53 + 1 / 2 ^ 199 := by
  have := η_le
  rw [u_val] at h; linarith only [h, hz, this]

private theorem le_big {v : ℝ} (h : v ≤ 4) : v ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- `(a - b)²/8` for `a, b` in about `(0, 1]`. -/
private theorem dq_ok (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (pa : 0 < val a)
    (pb : 0 < val b) (ha : val a ≤ 1 + 1 / 2 ^ 20) (hb : val b ≤ 1 + 1 / 2 ^ 20) :
    Fin64 (dqM m a b) ∧ |val (dqM m a b) - ((val a - val b) / 2) ^ 2 / 2| ≤ 15 / 10 / 2 ^ 53 := by
  have hz : |val a - val b| ≤ 1 + 1 / 2 ^ 20 := by
    rw [abs_le]; constructor <;> linarith only [pa, pb, ha, hb]
  obtain ⟨f1, e1⟩ := subM_err m fa fb (le_big (hz.trans (by norm_num)))
  replace e1 := opB e1 hz
  have b1 : |val (sub64M m a b)| ≤ 1 + 1 / 2 ^ 19 := (abs_le_of_sub e1).trans (by linarith only [hz])
  obtain ⟨f2, e2⟩ := mulM_err m f1 f1 (le_big ((pm b1 b1).trans (by norm_num)))
  replace e2 := opB e2 (pm b1 b1)
  have me := err_mul e1 e1 hz b1
  have q : |(val a - val b) * (val a - val b)| ≤ 1 + 1 / 2 ^ 18 :=
    (pm hz hz).trans (by norm_num)
  have t := abs_sub_le (val (mul64M m (sub64M m a b) (sub64M m a b)))
    (val (sub64M m a b) * val (sub64M m a b)) ((val a - val b) * (val a - val b))
  have g : |val (mul64M m (sub64M m a b) (sub64M m a b)) - (val a - val b) * (val a - val b)| ≤
      61 / 10 / 2 ^ 53 := by
    linarith only [t, me, e2]
  have b2 : |val (mul64M m (sub64M m a b) (sub64M m a b))| ≤ 1 + 1 / 2 ^ 17 := by
    refine (abs_le_of_sub g).trans ?_
    linarith only [q]
  obtain ⟨f3, e3⟩ := mulM_err m f2 w8.1 (le_big ((pm b2 (B := 1 / 8) (by rw [w8.2]; norm_num)).trans
    (by norm_num)))
  replace e3 := opB e3 (pm b2 (B := 1 / 8) (by rw [w8.2]; norm_num))
  rw [w8.2] at e3
  refine ⟨f3, ?_⟩
  rw [show ((val a - val b) / 2) ^ 2 / 2 = (val a - val b) * (val a - val b) * (1 / 8) by ring]
  unfold dqM
  obtain ⟨g1, g2⟩ := abs_le.1 g
  obtain ⟨h1, h2⟩ := abs_le.1 e3
  rw [abs_le]; constructor <;> linarith only [g1, g2, h1, h2]

/-- Doubling a small value, with its error. -/
private theorem dbl (m : Mode) {w : Binary64} {v e : ℝ} (fw : Fin64 w) (h : |val w - v| ≤ e)
    (hv : |v| ≤ 27 / 100) (he : e ≤ 1 / 2 ^ 30) :
    Fin64 (add64M m w w) ∧ |val (add64M m w w) - 2 * v| ≤ 2 * e + 12 / 10 / 2 ^ 53 := by
  have b : |val w| ≤ 28 / 100 := (abs_le_of_sub h).trans (by linarith only [hv, he])
  have s : |val w + val w| ≤ 28 / 100 + 28 / 100 := (abs_add_le _ _).trans (add_le_add b b)
  obtain ⟨f, e1⟩ := addM_err m fw fw (le_big (s.trans (by norm_num)))
  replace e1 := opB e1 s
  refine ⟨f, ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.1 h
  obtain ⟨h1, h2⟩ := abs_le.1 e1
  rw [abs_le]; constructor <;> linarith only [g1, g2, h1, h2]

/-- A sum of two small values, with its error. -/
private theorem addE (m : Mode) {p q : Binary64} {P Q e f : ℝ} (fp : Fin64 p) (fq : Fin64 q)
    (hp : |val p - P| ≤ e) (hq : |val q - Q| ≤ f) (hP : |P| ≤ 6 / 10) (hQ : |Q| ≤ 6 / 10)
    (he : e ≤ 1 / 2 ^ 30) (hf : f ≤ 1 / 2 ^ 30) :
    Fin64 (add64M m p q) ∧ |val (add64M m p q) - (P + Q)| ≤ e + f + 25 / 10 / 2 ^ 53 := by
  have b : |val p| ≤ 61 / 100 := (abs_le_of_sub hp).trans (by linarith only [hP, he])
  have c : |val q| ≤ 61 / 100 := (abs_le_of_sub hq).trans (by linarith only [hQ, hf])
  have s : |val p + val q| ≤ 61 / 100 + 61 / 100 := (abs_add_le _ _).trans (add_le_add b c)
  obtain ⟨k, e1⟩ := addM_err m fp fq (le_big (s.trans (by norm_num)))
  replace e1 := opB e1 s
  refine ⟨k, ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.1 hp
  obtain ⟨i1, i2⟩ := abs_le.1 hq
  obtain ⟨h1, h2⟩ := abs_le.1 e1
  rw [abs_le]; constructor <;> linarith only [g1, g2, i1, i2, h1, h2]

/-- The defect of a pair in about `(0, 1]` is small. -/
private theorem def_small {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (ha : a ≤ 1 + 1 / 2 ^ 20)
    (hb : b ≤ 1 + 1 / 2 ^ 20) : |defR a b| ≤ 27 / 100 := by
  obtain ⟨h1, h2⟩ := defR_bounds pa pb
  rw [abs_of_nonneg h1]
  refine h2.trans ?_
  have : (a - b) ^ 2 ≤ (1 + 1 / 2 ^ 20) ^ 2 := sq_le_sq' (by linarith only [pa, hb])
    (by linarith only [pb, ha])
  have e : (1 + 1 / 2 ^ 20 : ℝ) ^ 2 ≤ 108 / 100 := by norm_num
  linarith only [this, e]

/-- **The sum of the squares** against the defect: `2^j` times each error. -/
private theorem itW_ok (m : Mode) : ∀ (l : List ℝ) (R M : ℝ) (e e' : ℤ) (a b : Binary64),
    l.length ≤ 10 → Chain (1 / 2 ^ 38) l R → Lim false (e + l.length) (e' + l.length) → 0 ≤ e →
    0 ≤ e' → Rng e e' a → Rng e e' b → val a ≤ M → val b ≤ M →
    M + l.length / 2 ^ 45 ≤ 1 + 1 / 2 ^ 20 → val a ≤ R * val b → val b ≤ R * val a →
    Fin64 (itWM m l.length a b) ∧ |val (itWM m l.length a b) - defR (val a) (val b)| ≤
      (24 * 2 ^ l.length - 22) / 2 ^ 53 := by
  intro l
  induction l with
  | nil =>
    intro R M e e' a b _ hc _ _ _ ha hb hM hM' hM1 h1 h2
    have pa : 0 < val a := lt_of_lt_of_le (by positivity) ha.2.1
    have pb : 0 < val b := lt_of_lt_of_le (by positivity) hb.2.1
    rw [List.length_nil, Nat.cast_zero, zero_div, add_zero] at hM1
    obtain ⟨f, d⟩ := dq_ok m ha.1 hb.1 pa pb (hM.trans hM1) (hM'.trans hM1)
    refine ⟨f, ?_⟩
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    obtain ⟨r1, -⟩ := ratio_step (δ := 0) (R' := 1 + 1 / 2 ^ 38) (a' := (val a + val b) / 2)
      (b' := Real.sqrt (val a * val b)) pa pb hc.1 h1 h2 le_rfl (by norm_num) (by simp) (by simp)
      (by norm_num) (by linarith only [hc.2]) (by norm_num)
    have gm : Real.sqrt (val a * val b) ≤ (val a + val b) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
      have := sq_nonneg (val a - val b); linarith only [this]
    obtain ⟨d1, d2⟩ := defR_bounds hm hg
    have g2 : Real.sqrt (val a * val b) ≤ 2 := by linarith only [gm, hM, hM', hM1]
    have k : ((val a + val b) / 2 - Real.sqrt (val a * val b)) ^ 2 ≤ (1 / 2 ^ 37) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [gm]) (by linarith only [r1, g2]) 2
    rw [defR_step pa pb, List.length_nil]
    show |val (dqM m a b) - _| ≤ _
    obtain ⟨g1, g2⟩ := abs_le.1 d
    rw [abs_le]; constructor <;> linarith only [g1, g2, d1, d2, k]
  | cons R' l ih =>
    intro R M e e' a b hn hc hl he he' ha hb hM hM' hM1 h1 h2
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hl' : Lim false e e' ∧ e ≤ 890 ∧ e' ≤ 1020 := by
      unfold Lim at hl ⊢; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
      split_ifs at hl ⊢ <;> omega
    obtain ⟨fa, na⟩ := am_okM (m := m) ha hb hl'.2.1 (by omega)
    obtain ⟨fg, ng⟩ := gm_okM (m := m) hl'.1 ha hb
    have pa : 0 < val a := lt_of_lt_of_le (by positivity) ha.2.1
    have pb : 0 < val b := lt_of_lt_of_le (by positivity) hb.2.1
    rw [List.length_cons] at hn hM1 ⊢
    push_cast at hM1
    have hl0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hM2 : M ≤ 1 + 1 / 2 ^ 20 := by linarith only [hM1, hl0]
    have hm : 0 < (val a + val b) / 2 := by linarith only [pa, pb]
    have hg : 0 < Real.sqrt (val a * val b) := Real.sqrt_pos.2 (mul_pos pa pb)
    have gm : Real.sqrt (val a * val b) ≤ (val a + val b) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨hm.le, ?_⟩
      have := sq_nonneg (val a - val b); linarith only [this]
    replace na := na.mono (show (2 : ℝ) ≤ stepM by norm_num [stepM])
    obtain ⟨gl, gu⟩ := gm_bounds ha.2 hb.2
    have ra := step_rng (by norm_num [stepM]) fa na (e := e) (e' := e')
      (by linarith only [ha.2.1, hb.2.1]) (by linarith only [ha.2.2, hb.2.2])
    have rg := step_rng (by norm_num [stepM]) fg ng gl gu
    unfold NearU at na ng
    rw [abs_of_pos hm] at na
    rw [abs_of_pos hg] at ng
    have na4 := na.trans (mul_le_mul_of_nonneg_right
      (show stepM / 2 ^ 53 ≤ 4 / 2 ^ 53 by norm_num [stepM]) hm.le)
    have ng4 := ng.trans (mul_le_mul_of_nonneg_right
      (show stepM / 2 ^ 53 ≤ 4 / 2 ^ 53 by norm_num [stepM]) hg.le)
    obtain ⟨r1, r2⟩ := ratio_step pa pb c1 h1 h2 (by positivity) (by norm_num) na4 ng4
      (le_trans (by norm_num) c3) c2 c3
    have um : (val a + val b) / 2 ≤ M := by linarith only [hM, hM']
    have ug := gm.trans um
    obtain ⟨f, h⟩ := ih R' (M + 1 / 2 ^ 45) (e + 1) (e' + 1) (amM m a b) (gmM m a b) (by omega) c4
      (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
        rw [show e + 1 + (l.length : ℤ) = e + (l.length + 1) by ring,
          show e' + 1 + (l.length : ℤ) = e' + (l.length + 1) by ring]; exact hl)
      (by omega) (by omega) ra rg
      (by linarith only [(abs_le.1 na4).2, um, hM2]) (by linarith only [(abs_le.1 ng4).2, ug, hM2])
      (by linarith only [hM1]) r1 r2
    have p := defR_perturb hm hg (um.trans hM2) (ug.trans hM2) (δ := stepM / 2 ^ 53)
      (by norm_num [stepM]) (by norm_num [stepM]) na ng
    have ds := def_small hm hg (um.trans hM2) (ug.trans hM2)
    obtain ⟨fd, d⟩ := dq_ok m ha.1 hb.1 pa pb (hM.trans hM2) (hM'.trans hM2)
    have hp0 : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
    have hp1 : (2 : ℝ) ^ l.length ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ]
    generalize (2 : ℝ) ^ l.length = T at h hp0 hp1 ⊢
    have h' : |val (itWM m l.length (amM m a b) (gmM m a b)) -
        defR ((val a + val b) / 2) (Real.sqrt (val a * val b))| ≤ (24 * T - 22) / 2 ^ 53 +
          26 / 10 * (stepM / 2 ^ 53) := by
      have := abs_sub_le (val (itWM m l.length (amM m a b) (gmM m a b)))
        (defR (val (amM m a b)) (val (gmM m a b)))
        (defR ((val a + val b) / 2) (Real.sqrt (val a * val b)))
      linarith only [this, h, p]
    have k4 : stepM ≤ 3 + 1 / 100 := by norm_num [stepM]
    have k0 : 0 ≤ stepM := by norm_num [stepM]
    obtain ⟨f2, d2⟩ := dbl m f h' ds (by linarith only [hp1, k4])
    have sq0 : |((val a - val b) / 2) ^ 2 / 2| ≤ 6 / 10 := by
      have := def_small pa pb (hM.trans hM2) (hM'.trans hM2)
      rw [abs_of_nonneg (defR_bounds pa pb).1, defR_step pa pb] at this
      have k := (defR_bounds hm hg).1
      rw [abs_of_nonneg (by positivity)]; linarith only [this, k]
    obtain ⟨f3, d3⟩ := addE m fd f2 d d2 sq0 (by
      rw [abs_mul, abs_two]; linarith only [ds]) (by norm_num) (by linarith only [hp1, k4])
    rw [defR_step pa pb]
    refine ⟨f3, d3.trans ?_⟩
    linarith only [hp0, k4]

/-- **The subtrahend** `x²/2 + 2v`. -/
private theorem defM_ok (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (defM m x) ∧ |val (defM m x) - (val x ^ 2 / 2 + 2 * defR 1 (√(1 - val x ^ 2)))| ≤
      3100 / 2 ^ 53 := by
  obtain ⟨fb, n, c0, c1⟩ := comp_near m hx h
  have pc : 0 < √(1 - val x ^ 2) := lt_of_lt_of_le (by positivity) c0
  unfold NearU at n
  rw [abs_of_pos pc] at n
  have k := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ (5 + 1 / 2 ^ 9) / 2 ^ 53 by positivity)
  have k' := mul_le_mul_of_nonneg_right (show (5 + 1 / 2 ^ 9) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) pc.le
  obtain ⟨a1, a2⟩ := abs_le.1 n
  have b0 : 1 / 2 ^ 28 ≤ val (compM m x) := by linarith only [a1, k', c0]
  have b1 : val (compM m x) ≤ 1 + 1 / 2 ^ 49 := by linarith only [a2, k, c1]
  have e1 : (2 : ℝ) ^ (-(28 : ℤ)) = 1 / 2 ^ 28 := by norm_num
  have hv := w1.2
  obtain ⟨f, i⟩ := itW_ok m _ (2 ^ 28) (1 + 1 / 2 ^ 49) 28 1 (d64 0x3ff0000000000000) (compM m x)
    (by simp) chE_ok (by simp [Lim]) (by norm_num) (by norm_num)
    ⟨w1.1, by rw [hv, e1]; norm_num, by rw [hv]; norm_num⟩
    ⟨fb, by rw [e1]; exact b0, b1.trans (by norm_num)⟩ (by rw [hv]; norm_num) b1
    (by simp only [List.length_cons, List.length_nil]; norm_num)
    (by rw [hv]; linarith only [b0]) (by rw [hv]; linarith only [b1])
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hv] at f i
  have p := defR_perturb (x := 1) one_pos pc (by norm_num) (c1.trans (by norm_num))
    (δ := (5 + 1 / 2 ^ 9) / 2 ^ 53) (by positivity) (by norm_num) (by norm_num) n
  have ds := def_small one_pos pc (by norm_num) (c1.trans (by norm_num))
  have i' : |val (itWM m 6 (d64 0x3ff0000000000000) (compM m x)) - defR 1 (√(1 - val x ^ 2))| ≤
      1530 / 2 ^ 53 := by
    have := abs_sub_le (val (itWM m 6 (d64 0x3ff0000000000000) (compM m x)))
      (defR 1 (val (compM m x))) (defR 1 (√(1 - val x ^ 2)))
    linarith only [this, i, p]
  obtain ⟨f2, d2⟩ := dbl m f i' ds (by norm_num)
  have q1 : |val x * val x| ≤ 1 := (pm h.le h.le).trans (by norm_num)
  obtain ⟨g1, s1⟩ := mulM_err m hx hx (le_big (q1.trans (by norm_num)))
  replace s1 := opB s1 q1
  have b2 : |val (mul64M m x x)| ≤ 1 + 1 / 2 ^ 20 := (abs_le_of_sub s1).trans (by linarith only [q1])
  have q2 := pm b2 (b := val (d64 0x3fe0000000000000)) (B := 1 / 2) (by rw [wh.2]; norm_num)
  obtain ⟨g2, s2⟩ := mulM_err m g1 wh.1 (le_big (q2.trans (by norm_num)))
  replace s2 := opB s2 q2
  rw [wh.2] at s2
  have s3 : |val (mul64M m (mul64M m x x) (d64 0x3fe0000000000000)) - val x ^ 2 / 2| ≤
      25 / 10 / 2 ^ 53 := by
    obtain ⟨u1, u2⟩ := abs_le.1 s1
    obtain ⟨u3, u4⟩ := abs_le.1 s2
    rw [abs_le]; constructor <;> linarith only [u1, u2, u3, u4]
  obtain ⟨f3, d3⟩ := addE m g2 f2 s3 d2 (by
    rw [abs_of_nonneg (by positivity)]
    have := (abs_le.1 q1).2; linarith only [this]) (by
    rw [abs_mul, abs_two]; linarith only [ds]) (by norm_num) (by norm_num)
  exact ⟨f3, d3.trans (by norm_num)⟩

/-- A step of the means from lower bounds. -/
private theorem agm_low {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a' ≤ (a + b) / 2)
    (h2 : b' ^ 2 ≤ a * b) : agmR a' b' ≤ agmR a b :=
  (agmR_mono h1 (Real.le_sqrt_of_sq_le h2)).trans (agmR_step ha hb).le

/-- `K(k) ≤ 20` where `√(1 - k²)` is at least about `2^-26`. -/
private theorem ellK_le20 {k : ℝ} (hk : |k| < 1) (h : 999 / 1000 / 2 ^ 26 ≤ √(1 - k ^ 2)) :
    ellK k ≤ 20 := by
  have s1 : agmR (1 / 2) (999 / 1000 / 2 ^ 13) ≤ agmR 1 (999 / 1000 / 2 ^ 26) :=
    agm_low zero_le_one (by positivity) (by norm_num) (by norm_num)
  have s2 : agmR (25 / 100) (78 / 10000) ≤ agmR (1 / 2) (999 / 1000 / 2 ^ 13) :=
    agm_low (by positivity) (by positivity) (by norm_num) (by norm_num)
  have s3 : agmR (1289 / 10000) (441 / 10000) ≤ agmR (25 / 100) (78 / 10000) :=
    agm_low (by positivity) (by positivity) (by norm_num) (by norm_num)
  have s4 : agmR (865 / 10000) (753 / 10000) ≤ agmR (1289 / 10000) (441 / 10000) :=
    agm_low (by positivity) (by positivity) (by norm_num) (by norm_num)
  have s5 : agmR (809 / 10000) (807 / 10000) ≤ agmR (865 / 10000) (753 / 10000) :=
    agm_low (by positivity) (by positivity) (by norm_num) (by norm_num)
  have s6 := min_le_agmR (x := 809 / 10000) (y := 807 / 10000) (by positivity) (by positivity)
  rw [min_eq_right (by norm_num : (807 : ℝ) / 10000 ≤ 809 / 10000)] at s6
  have s0 := agmR_mono (le_refl (1 : ℝ)) h
  have low : 807 / 10000 ≤ agmR 1 (√(1 - k ^ 2)) :=
    s6.trans (s5.trans (s4.trans (s3.trans (s2.trans (s1.trans s0)))))
  have p : 0 < agmR 1 (√(1 - k ^ 2)) := lt_of_lt_of_le (by norm_num) low
  rw [ellK_eq hk, div_le_iff₀ (by positivity)]
  have := Real.pi_lt_d2
  linarith only [this, low]

/-- The complementary modulus of a binary64 below `1`. -/
private theorem comp_low {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    999 / 1000 / 2 ^ 26 ≤ √(1 - val x ^ 2) := by
  have l : |val x| ≤ 1 - 1 / 2 ^ 53 := by
    obtain ⟨fa, va⟩ := absW_fin hx
    have := Mathri.Special.Asech.lt_one_le (onGrid_val fa) (by rw [va]; exact h)
    rwa [va] at this
  refine Real.le_sqrt_of_sq_le ?_
  have s := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at s
  have e : (1 - 1 / 2 ^ 53 : ℝ) ^ 2 ≤ 1 - (999 / 1000 / 2 ^ 26) ^ 2 := by norm_num
  linarith only [s, e]

private theorem ellE_two (k : ℝ) : ellE k ≤ 2 := by
  have h : ‖∫ θ in (0 : ℝ)..Real.pi / 2, √(1 - k ^ 2 * Real.sin θ ^ 2)‖ ≤
      1 * |Real.pi / 2 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_one.2 ?_
    have := mul_nonneg (sq_nonneg k) (sq_nonneg (Real.sin θ))
    linarith only [this]
  rw [Real.norm_eq_abs, one_mul, sub_zero, abs_of_pos (by positivity : 0 < Real.pi / 2)] at h
  have := Real.pi_lt_d2
  unfold ellE
  linarith only [(le_abs_self (∫ θ in (0 : ℝ)..Real.pi / 2, √(1 - k ^ 2 * Real.sin θ ^ 2))).trans h, this]

/-- **The kernel in any mode**, within `2^16` ulp. -/
theorem eM_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (eM m x) ∧ |val (eM m x) - ellE (val x)| ≤ 2 ^ (16 : ℤ) * ulp (ellE (val x)) := by
  obtain ⟨fk, k, k1⟩ := kM_rel m hx h
  obtain ⟨fd, d⟩ := defM_ok m hx h
  have k20 := ellK_le20 h (comp_low hx h)
  obtain ⟨eE, E1⟩ := ellE_eq h
  have pc : 0 < √(1 - val x ^ 2) := lt_of_lt_of_le (by positivity) (comp_low hx h)
  have pc1 : √(1 - val x ^ 2) ≤ 1 := (comp_near m hx h).2.2.2
  have W0 : 0 ≤ val x ^ 2 / 2 + 2 * defR 1 (√(1 - val x ^ 2)) := by
    have := (defR_bounds one_pos pc).1; positivity
  have E2 := ellE_two (val x)
  rw [eE] at E1 E2 ⊢
  generalize ellK (val x) = K at *
  generalize val x ^ 2 / 2 + 2 * defR 1 (√(1 - val x ^ 2)) = W at *
  have hK : 0 < K := by linarith only [k1]
  have Z0 : 0 < 1 - W := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.1 hc)
    linarith only [this, E1]
  have bW : |val (defM m x)| ≤ 1 + 1 / 2 ^ 40 := by
    refine (abs_le_of_sub d).trans ?_
    rw [abs_of_nonneg W0]; linarith only [Z0]
  have q0 : |val (d64 0x3ff0000000000000) - val (defM m x)| ≤ 1 + 1 / 2 ^ 20 := by
    obtain ⟨d1, d2⟩ := abs_le.1 d
    rw [w1.2, abs_le]; constructor <;> linarith only [d1, d2, W0, Z0]
  obtain ⟨fs, s⟩ := subM_err m w1.1 fd (le_big (q0.trans (by norm_num)))
  replace s := opB s q0
  rw [w1.2] at s
  have s' : |val (sub64M m (d64 0x3ff0000000000000) (defM m x)) - (1 - W)| ≤ 3103 / 2 ^ 53 := by
    obtain ⟨d1, d2⟩ := abs_le.1 d
    obtain ⟨u1, u2⟩ := abs_le.1 s
    rw [abs_le]; constructor <;> linarith only [d1, d2, u1, u2]
  have bZ : |val (sub64M m (d64 0x3ff0000000000000) (defM m x))| ≤ 1 + 1 / 2 ^ 30 := by
    refine (abs_le_of_sub s').trans ?_
    rw [abs_of_pos Z0]; linarith only [W0]
  have bK : |val (kM m x)| ≤ 21 := by
    refine (abs_le_of_sub k).trans ?_
    rw [abs_of_pos hK]; linarith only [k20]
  have bq := pm bK bZ
  obtain ⟨f, r⟩ := mulM_err m fk fs (bq.trans (le_trans (by norm_num : (21 : ℝ) * (1 + 1 / 2 ^ 30) ≤
    2 ^ (5 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_⟩
  -- the error of the product against `K·(1 - W)`
  have m1 : |(val (kM m x) - K) * val (sub64M m (d64 0x3ff0000000000000) (defM m x))| ≤
      32 / 2 ^ 53 * K * (1 - W + 3103 / 2 ^ 53) := by
    rw [abs_mul]
    refine mul_le_mul k ?_ (abs_nonneg _) (by positivity)
    refine (abs_le_of_sub s').trans ?_
    rw [abs_of_pos Z0]
  have m2 : |K * (val (sub64M m (d64 0x3ff0000000000000) (defM m x)) - (1 - W))| ≤
      20 * (3103 / 2 ^ 53) := by
    rw [abs_mul, abs_of_pos hK]; exact mul_le_mul k20 s' (abs_nonneg _) (by norm_num)
  have m3 : |val (kM m x) * val (sub64M m (d64 0x3ff0000000000000) (defM m x)) - K * (1 - W)| ≤
      62200 / 2 ^ 53 := by
    have e : val (kM m x) * val (sub64M m (d64 0x3ff0000000000000) (defM m x)) - K * (1 - W) =
        (val (kM m x) - K) * val (sub64M m (d64 0x3ff0000000000000) (defM m x)) +
          K * (val (sub64M m (d64 0x3ff0000000000000) (defM m x)) - (1 - W)) := by ring
    have a := abs_add_le ((val (kM m x) - K) * val (sub64M m (d64 0x3ff0000000000000) (defM m x)))
      (K * (val (sub64M m (d64 0x3ff0000000000000) (defM m x)) - (1 - W)))
    rw [← e] at a
    have c : 32 / 2 ^ 53 * K * (1 - W + 3103 / 2 ^ 53) ≤ 70 / 2 ^ 53 := by
      have c0 : K * (1 - W + 3103 / 2 ^ 53) ≤ 2 + 20 * (3103 / 2 ^ 53) := by
        rw [mul_add]; exact add_le_add E2 (mul_le_mul_of_nonneg_right k20 (by positivity))
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left c0 (by positivity)).trans (by norm_num)
    linarith only [a, m1, m2, c]
  have bp : |val (kM m x) * val (sub64M m (d64 0x3ff0000000000000) (defM m x))| ≤ 21 / 10 := by
    refine (abs_le_of_sub m3).trans ?_
    rw [abs_of_nonneg (le_trans zero_le_one E1)]; linarith only [E2]
  replace r := opB r bp
  have u := ulp_ge (K * (1 - W))
  rw [abs_of_nonneg (le_trans zero_le_one E1), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  rw [show (2 : ℝ) ^ (16 : ℤ) = 65536 by norm_num]
  have t := abs_sub_le (val (eM m x))
    (val (kM m x) * val (sub64M m (d64 0x3ff0000000000000) (defM m x))) (K * (1 - W))
  unfold eM at t ⊢
  linarith only [t, m3, r, u, E1]

/-- The program in the mode: the kernel below `1`, else what it returns in round-to-nearest. -/
private theorem run_evalM (m : Mode) (name : String) (x : Binary64) :
    (⟨name, eFnIR⟩ : Fn1D).runM m x =
      if d64 (absW x).toNat < d64 0x3ff0000000000000 then eM m x else eF x := by
  unfold Fn1D.runM eFnIR abs64 eF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, eIR_evalM, nan64]
  split_ifs <;> rfl

/-- The program of `mathri_comp_ellint_2_p16` outside round-to-nearest. -/
def anyFn : Fn1D := ⟨"mathri_comp_ellint_2_p16_any", eFnIR⟩

open Mathri.Special.CompEllint1.F64.AnyMode (wFin)

private theorem fin_cond {x : Binary64} : alt64Cond wFin x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wFin.toNat = 2047 * 2 ^ 52 from rfl]
  have hw := toNatBits_lt64 x
  exact ⟨fun h => (fin_iff_word64 x).2 (by omega), fun h => by have := (fin_iff_word64 x).1 h; omega⟩

/-- The entry for `Mathri.Registry.altModes64`. -/
def p16 : AltMode64 where
  F := CompEllint2.e
  onRun g := fun | .cr => False | .p n => CompEllint2.ESpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := CompEllint2.ofE CompEllint2.F64.P16.Gen.certified
  alt := anyFn
  bound := wFin
  anyMode m _ := by
    have hf := CompEllint2.F64.P16.Gen.certified.sound
    have e : CompEllint2.F64.P16.Gen.certified.fn.run = eF := funext (eFn_run _)
    have key : ∀ x : Binary64, Fin64 x → ∀ g : Fn1D, g.run = eF →
        (|val x| < 1 → Fin64 (g.runAlt64 anyFn wFin m x) ∧
          |val (g.runAlt64 anyFn wFin m x) - ellE (val x)| ≤ 2 ^ (16 : ℤ) * ulp (ellE (val x))) ∧
        (¬ |val x| < 1 → g.runAlt64 anyFn wFin m x = eF x) := by
      intro x hx g hg
      unfold Fn1D.runAlt64
      split_ifs with h
      · unfold anyFn
        rw [run_evalM]
        obtain ⟨fa, va⟩ := absW_fin hx
        have c : d64 (absW x).toNat < d64 0x3ff0000000000000 ↔ |val x| < 1 := by
          rw [lt_iff fa w1.1, w1.2, va]
        exact ⟨fun hl => by rw [ite_eq_left (c.2 hl)]; exact eM_spec m hx hl,
          fun hl => ite_eq_right (mt c.1 hl)⟩
      · have hn : m = .nearest := Classical.byContradiction fun c => h ⟨c, fin_cond.2 hx⟩
        rw [hg]
        rw [e] at hf
        exact ⟨fun hl => hf.1 x hx hl, fun _ => rfl⟩
    rw [e] at hf
    refine ⟨fun x hx h => (key x hx _ e).1 h, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_⟩
    · show Fn1D.runAlt64 CompEllint2.F64.P16.Gen.certified.fn anyFn wFin m x = _
      rw [(key x hx _ e).2 (by rw [h]; exact lt_irrefl _)]
      exact hf.2.1 x hx h
    · show ExecFloat.Binary.isNaN
        (Fn1D.runAlt64 CompEllint2.F64.P16.Gen.certified.fn anyFn wFin m x) = true
      rw [(key x hx _ e).2 (not_lt.2 h.le)]
      exact hf.2.2.1 x hx h
    · show ExecFloat.Binary.isNaN
        (Fn1D.runAlt64 CompEllint2.F64.P16.Gen.certified.fn anyFn wFin m x) = true
      unfold Fn1D.runAlt64
      rw [ite_eq_right (fun h => hx (fin_cond.1 h.2)), e]
      exact hf.2.2.2 x hx
  theorem_ := "Mathri.Special.CompEllint2.F64.AnyMode.p16"

end Mathri.Special.CompEllint2.F64.AnyMode
