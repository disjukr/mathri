/-
`t = s·n^(-4/3)·H(Z)` as a pair (`tkT_ok`), `τ` and `ν` (`tkA_ok`, `tkN_ok`), and the row `R` of Airy's functions with the place `w` in it (`tkW_ok`).
-/
module

public import Mathri.Special.BesselN.F64.PairRel
public import Mathri.Special.BesselN.F64.TurnFn
public import Mathri.Special.BesselN.F64.HorErr
import Mathri.Special.BesselN.F64.LomErr
import Mathri.Tgamma.F64.Red
import Mathri.F64.Quick
import Mathri.F64.FastSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (word)
open Mathri.Special.F64 (pmul)

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-- `y²`, `y⁴`. -/
def tkY (b : Bool) (y : Binary64 × Binary64) : Binary64 × Binary64 := nrmD (pmul b y y)

def tkT (b : Bool) (s H y : Binary64 × Binary64) : Binary64 × Binary64 := nrmD (pmul b (nrmD (pmul b s (tkY b (tkY b y)))) H)

def tkN (b : Bool) (y : Binary64) : Binary64 := maD b (word 0x4080000000000000 * y * y) y (word 0xbff0000000000000)

def tkK (t g i : Binary64) : Binary64 := (t - g) * i + word 0x4338000000000000

def tkW (b : Bool) (t : Binary64 × Binary64) (g i δ : Binary64) : Binary64 :=
  t.1 - maD b g (tkK t.1 δ i - word 0x4338000000000000) δ + t.2

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem tK_w (b : Bool) (v : ℕ → Binary64) (sh sl Hh Hl yh yl g i δ : Va) :
    Wp v (tK b [sh, sl, Hh, Hl, yh, yl, g, i, δ]) fun r => r.map (Va.at v) =
      let y := (yh.at v, yl.at v)
      let t := tkT b (sh.at v, sl.at v) (Hh.at v, Hl.at v) y
      [(tkY b (tkY b y)).1, t.1 * (tkY b y).1, tkN b (tkY b y).1, tkW b t (g.at v) (i.at v) (δ.at v), tkK t.1 (δ.at v) (i.at v)] := by
  unfold tK
  refine (mdd_w _ _ _ _).bind fun p hp => (nrm_w _ _).bind fun y2 h2 => (mdd_w _ _ _ _).bind fun p' hp' => (nrm_w _ _).bind fun q2 hq =>
    (mdd_w _ _ _ _).bind fun a1 h1 => (nrm_w _ _).bind fun a2 h2' => (mdd_w _ _ _ _).bind fun a3 h3 => (nrm_w _ _).bind fun t ht =>
    (mul_w _ _ _).bind fun τ hτ => (mul_w _ _ _).bind fun n1 hn1 => (mul_w _ _ _).bind fun n2 hn2 => (ma_w _ _ _ _ _).bind fun ν hν =>
    (sub_w _ _ _).bind fun d hd => (mul_w _ _ _).bind fun e he => (add_w _ _ _).bind fun k hk => (sub_w _ _ _).bind fun j hj =>
    (ma_w _ _ _ _ _).bind fun o ho => (sub_w _ _ _).bind fun f hf => (add_w _ _ _).bind fun w hw => .ret ?_
  have Y2 : y2.at v = tkY b (yh.at v, yl.at v) := by rw [h2, hp]; rfl
  have Q2 : q2.at v = tkY b (tkY b (yh.at v, yl.at v)) := by rw [hq, hp', Y2]; rfl
  have T : t.at v = tkT b (sh.at v, sl.at v) (Hh.at v, Hl.at v) (yh.at v, yl.at v) := by rw [ht, h3, h2', h1, Q2]; rfl
  have t1 := congrArg Prod.fst T; have t2 := congrArg Prod.snd T
  have y1 := congrArg Prod.fst Y2; have q1 := congrArg Prod.fst Q2
  rw [at_fst] at t1 y1 q1
  rw [at_snd] at t2
  have K : k.at v = tkK (tkT b (sh.at v, sl.at v) (Hh.at v, Hl.at v) (yh.at v, yl.at v)).1 (δ.at v) (i.at v) := by rw [hk, he, hd, t1]; rfl
  simp only [List.map_cons, List.map_nil]
  rw [K, q1, hτ, t1, y1, hw, hf, ho, hj, K, t1, t2, hν, hn2, hn1, y1]
  rfl

variable {b : Bool} {s H y : Binary64 × Binary64} {S X Y ε : ℝ}

theorem tkY_ok {ε δ M : ℝ} (hy : Rb y Y ε δ) (hY : |Y| ≤ 1) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 24) (d0 : 1 / 2 ^ 280 ≤ δ) (d1 : δ ≤ 1 / 2 ^ 70)
    (hM : 2 * ε * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 98 ≤ M) : Rb (tkY b y) (Y ^ 2) M (2 ^ 8 * δ) := by
  have h := hy.mul (M := 1) (M' := 1) b hy hY hY le_rfl (by norm_num) le_rfl (by norm_num) e0 e0 e1 e1 d0 d0 d1 d1
  rw [← sq] at h
  exact h.mono (by linarith only [hM]) (by linarith only)

/-- The powers of `y`. -/
theorem tkY2_ok (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) (hY : |Y| ≤ 1) :
    Rb (tkY b y) (Y ^ 2) (1025 / 2 ^ 82) (1 / 2 ^ 272) ∧ Rb (tkY b (tkY b y)) (Y ^ 4) (513 / 2 ^ 80) (1 / 2 ^ 264) := by
  have h1 : Rb (tkY b y) (Y ^ 2) (1025 / 2 ^ 82) (1 / 2 ^ 272) :=
    (tkY_ok (b := b) (M := 1025 / 2 ^ 82) hy hY (by positivity) (by norm_num) le_rfl (by norm_num) (by norm_num)).mono le_rfl (by norm_num)
  have h2 := tkY_ok (b := b) (M := 513 / 2 ^ 80) h1 (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hY) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← pow_mul] at h2
  exact ⟨h1, h2.mono le_rfl (by norm_num)⟩

/-- `t`. -/
theorem tkT_ok (hs : Rb s S (1 / 2 ^ 97) (1 / 2 ^ 210)) (hH : Rb H X ε (1 / 2 ^ 280)) (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) (hY : |Y| ≤ 1)
    (hS : |S| ≤ 2 ^ 46) (hX : |X| ≤ 4) (h4 : |S * Y ^ 4| ≤ 16) (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 24) :
    Rb (tkT b s H y) (S * Y ^ 4 * X) (ε * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80) (1 / 2 ^ 190) := by
  have h2 := (tkY2_ok (b := b) hy hY).2
  have a := hs.mul (M := 2 ^ 46) (M' := 1) b h2 hS (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hY) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a' := a.mono (ε' := 4105 / 2 ^ 83) (δ' := 1 / 2 ^ 202) (by norm_num) (by norm_num)
  have t := a'.mul (M := 16) (M' := 4) b hH h4 hX (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) e0 (by norm_num) e1 (by norm_num) le_rfl (by norm_num) (by norm_num)
  exact t.mono (by linarith only) (by norm_num)

private theorem tr1 {r z M : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) (hz : |z| ≤ M) : |r - z| ≤ M / 2 ^ 53 + 1 / 2 ^ 1000 := by linarith only [h, hz]

/-- A product of two approximate factors, relatively. -/
private theorem prel {u v U V α β τ : ℝ} (hu : |u - U| ≤ |U| * α + τ) (hv : |v - V| ≤ |V| * β + τ) (U1 : |U| ≤ 9) (V1 : |V| ≤ 1) (_a0 : 0 ≤ α) (a1 : α ≤ 1 / 2 ^ 20)
    (_b0 : 0 ≤ β) (b1 : β ≤ 1 / 2 ^ 20) (t0 : 0 ≤ τ) (t1 : τ ≤ 1 / 2 ^ 20) : |u * v - U * V| ≤ |U * V| * (α + β + α * β) + 20 * τ := by
  have h := tri3 (mul_le' hu (le_refl |V|)) (mul_le' (le_refl |U|) hv) (mul_le' hu hv)
  rw [show (u - U) * V + U * (v - V) + (u - U) * (v - V) = u * v - U * V by ring] at h
  refine h.trans ?_
  rw [abs_mul]
  have x0 := abs_nonneg U; have y0 := abs_nonneg V
  have k1 := mul_le_mul_of_nonneg_right U1 t0
  have k2 := mul_le_mul_of_nonneg_right V1 t0
  have k3 := mul_le_mul_of_nonneg_right a1 (mul_nonneg x0 t0)
  have k4 := mul_le_mul_of_nonneg_right b1 (mul_nonneg y0 t0)
  have k5 := mul_le_mul_of_nonneg_right t1 t0
  linarith only [k1, k2, k3, k4, k5, t0]

/-- The product of the heads. -/
theorem tkA_ok {t y2 : Binary64 × Binary64} {T V ε : ℝ} (ht : Rb t T ε (1 / 2 ^ 190)) (hy : Rb y2 V (1025 / 2 ^ 82) (1 / 2 ^ 272)) (_e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 52)
    (hT : |T| ≤ 9) (hV : |V| ≤ 1) (hP : |T * V| ≤ 1) : Fin64 (t.1 * y2.1) ∧ |val (t.1 * y2.1) - T * V| ≤ 1 / 2 ^ 50 := by
  have s1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 180 := by norm_num
  have e := prel (α := 1 / 2 ^ 51) (β := 17 / 2 ^ 56) (τ := 1 / 2 ^ 180) (ht.hd.trans (by have := mul_le_mul_of_nonneg_left e1 (abs_nonneg T); norm_num at this ⊢; linarith only [this]))
    (hy.hd.trans (by have := abs_nonneg V; norm_num; linarith only [this])) hT hV (by positivity) (by norm_num) (by positivity) (by norm_num) (by positivity) (by norm_num)
  have e' : |val t.1 * val y2.1 - T * V| ≤ 50 / 2 ^ 56 := e.trans (by
    have := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51 + 17 / 2 ^ 56 + 1 / 2 ^ 51 * (17 / 2 ^ 56))
    refine (add_le_add this le_rfl).trans (by norm_num))
  have m := tri2 e' hP
  rw [sub_add_cancel] at m
  obtain ⟨f, -, r⟩ := op_mul ht.fh hy.fh (m.trans (le_trans (by norm_num : _ ≤ (2 : ℝ)) (by norm_num)))
  refine ⟨f, ?_⟩
  have := tri2 (tr1 r m) e'
  rw [sub_add_sub_cancel] at this
  refine this.trans ?_
  generalize (1 : ℝ) / 2 ^ 1000 = z at s1
  norm_num at s1 ⊢
  linarith only [s1]

/-- `ν = 512·(n^(-2/3))³ - 1`. -/
theorem tkN_ok (b : Bool) {y2 : Binary64 × Binary64} {V : ℝ} (hy : Rb y2 V (1025 / 2 ^ 82) (1 / 2 ^ 272)) (V0 : 0 ≤ V) (V1 : V ≤ 4 / 25) :
    Fin64 (tkN b y2.1) ∧ |val (tkN b y2.1) - (512 * V ^ 3 - 1)| ≤ 1 / 2 ^ 48 := by
  have s1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 180 := by norm_num
  have big : (4096 : ℝ) ≤ 2 ^ 900 ∧ (4096 : ℝ) ≤ 2 ^ 1000 := by constructor <;> norm_num
  obtain ⟨fc, vc⟩ : Fin64 (word 0x4080000000000000) ∧ val (word 0x4080000000000000) = 512 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4080000000000000) (q := 512) (by decide +kernel)
    exact ⟨f, by rw [show word 0x4080000000000000 = _ from rfl, v]; norm_num⟩
  obtain ⟨fo, vo⟩ : Fin64 (word 0xbff0000000000000) ∧ val (word 0xbff0000000000000) = -1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨f, by rw [show word 0xbff0000000000000 = _ from rfl, v]; norm_num⟩
  have aV := abs_of_nonneg V0
  have e0 : |val y2.1 - V| ≤ 3 / 2 ^ 56 := hy.hd.trans (by rw [aV]; norm_num; linarith only [V1])
  have y1 : |val y2.1| ≤ 17 / 100 := by
    have := tri2 e0 (aV.le.trans V1); rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have p1 : |512 * val y2.1| ≤ 88 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 512)]; linarith only [y1]
  obtain ⟨f1, -, r1'⟩ := op_mul fc hy.fh (by rw [vc]; exact p1.trans (by linarith only [big.2]))
  rw [vc] at r1'
  have a1 := tr1 r1' p1
  have m1 := tri2 a1 p1
  rw [sub_add_cancel] at m1
  have p2 := mul_le' m1 y1
  obtain ⟨f2, -, r2'⟩ := op_mul f1 hy.fh (p2.trans (by linarith only [big.2, s1]))
  have a2 := tr1 r2' p2
  have m2 := tri2 a2 p2
  rw [sub_add_cancel] at m2
  have p3 := mul_le' m2 y1
  have o1 : |val (word 0xbff0000000000000)| ≤ 1 := by rw [vo]; norm_num
  obtain ⟨f3, q, r3, r4⟩ := maD_ok b f2 hy.fh fo p3 o1 (by linarith only [big.1, s1]) (by linarith only [big.1])
  have a3 := tr1 r3 p3
  have m3 := tri2 a3 p3
  rw [sub_add_cancel] at m3
  have a4 := tr1 r4 (tri2 m3 o1)
  refine ⟨f3, ?_⟩
  unfold tkN
  have aV' : |V| ≤ 4 / 25 := aV.le.trans V1
  -- the exact polynomial of the head
  have d : |512 * val y2.1 ^ 3 - 512 * V ^ 3| ≤ 512 * (3 / 2 ^ 56 * (17 / 100 * (17 / 100) + 17 / 100 * (4 / 25) + 4 / 25 * (4 / 25))) := by
    have := mul_le' e0 (tri3 (mul_le' y1 y1) (mul_le' y1 aV') (mul_le' aV' aV'))
    rw [show 512 * val y2.1 ^ 3 - 512 * V ^ 3 = 512 * ((val y2.1 - V) * (val y2.1 * val y2.1 + val y2.1 * V + V * V)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 512)]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have t := tri2 (tri3 a4 a3 (mul_le' a2 y1)) (tri2 (mul_le' (mul_le' a1 y1) y1) d)
  rw [vo] at t
  set w := val (maD b (word 0x4080000000000000 * y2.1 * y2.1) y2.1 (word 0xbff0000000000000))
  rw [show w - (q + -1) + (q - val (word 0x4080000000000000 * y2.1 * y2.1) * val y2.1) + (val (word 0x4080000000000000 * y2.1 * y2.1) -
      val (word 0x4080000000000000 * y2.1) * val y2.1) * val y2.1 + ((val (word 0x4080000000000000 * y2.1) - 512 * val y2.1) * val y2.1 * val y2.1 +
      (512 * val y2.1 ^ 3 - 512 * V ^ 3)) = w - (512 * V ^ 3 - 1) by ring] at t
  refine t.trans ?_
  have s2 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  generalize (1 : ℝ) / 2 ^ 1000 = z at s1 s2
  have : z ≤ 1 / 2 ^ 100 := s1.trans (by norm_num)
  norm_num at this ⊢
  linarith only [this]

/-- **The row and the place in it.** The rows have the centers `(G·k + D)/64`. -/
theorem tkW_ok (b : Bool) {t : Binary64 × Binary64} {T ε : ℝ} (ht : Rb t T ε (1 / 2 ^ 190)) (_e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 52) (hT : |T| ≤ 8) {g i δ : Binary64}
    {G D : ℤ} {I : ℝ} (fg : Fin64 g) (vg : val g = G / 64) (fd : Fin64 δ) (vd : val δ = D / 64) (fi : Fin64 i) (vi : val i = I) (hI : |I * (G / 64) - 1| ≤ 1 / 2 ^ 51)
    (G0 : 25 ≤ G) (G1 : G ≤ 27) (D0 : 0 < D) (D1 : D ≤ 15) {r : ℕ} {K : ℤ} (r0 : K ≤ r) (r1 : r ≤ 2 ^ 10)
    (hK : (-(G * (2 * K + 1)) + 2 * D) / 128 + 1 / 2 ^ 40 < T) :
    ∃ k : ℤ, ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tkK t.1 δ i))).setWidth 32 + BitVec.ofNat 32 r).toNat = r + k ∧ -K ≤ k ∧
      |T - (G * k + D) / 64| ≤ G / 128 + 1 / 2 ^ 41 ∧ Fin64 (tkW b t g i δ) ∧
        |val (tkW b t g i δ) - (T - (G * k + D) / 64)| ≤ |T| * ε + (if |T| ≤ 1 / 4 + 1 / 2 ^ 41 then 1 / 2 ^ 56 else 0) + 1 / 2 ^ 56 + 1 / 2 ^ 120 := by
  have s1' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 180 := by norm_num
  have big : (4096 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have g0 : (25 : ℝ) ≤ G := by exact_mod_cast G0
  have g1 : (G : ℝ) ≤ 27 := by exact_mod_cast G1
  have d0 : (0 : ℝ) < D := by exact_mod_cast D0
  have d1 : (D : ℝ) ≤ 15 := by exact_mod_cast D1
  have I1 : |I| ≤ 3 := by
    obtain ⟨a, c⟩ := abs_le.1 hI
    have q : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
    have g : (0 : ℝ) < G / 64 := by linarith only [g0]
    rw [abs_le]
    constructor
    · by_contra h
      have := mul_le_mul_of_nonneg_right (not_le.1 h).le g.le
      linarith only [this, a, g0, q]
    · by_contra h
      have := mul_le_mul_of_nonneg_right (not_le.1 h).le g.le
      linarith only [this, c, g0, q]
  -- the head of `t`
  have e1' : |T| * (ε + 1 / 2 ^ 52) + 2 * (1 / 2 ^ 190) ≤ 1 / 2 ^ 47 := by
    have := mul_le_mul_of_nonneg_left e1 (abs_nonneg T)
    norm_num at this ⊢; linarith only [this, hT]
  have h1 := ht.hd.trans e1'
  have h2 := tri2 h1 hT
  rw [sub_add_cancel] at h2
  have D2 : |val δ| ≤ 15 / 64 := by rw [vd, abs_of_pos (by linarith only [d0])]; linarith only [d1]
  have h3 := tri2 h2 (ng D2)
  rw [← sub_eq_add_neg] at h3
  obtain ⟨f1, -, k1⟩ := op_sub ht.fh fd (h3.trans (le_trans (by norm_num : _ ≤ (4096 : ℝ)) big))
  have k1' := tr1 k1 h3
  have m1 := tri2 k1' h3
  rw [sub_add_cancel] at m1
  have I2 : |val i| ≤ 3 := by rw [vi]; exact I1
  have h4 := mul_le' m1 I2
  have s2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  obtain ⟨f2, -, k2⟩ := op_mul f1 fi (h4.trans (le_trans (by linarith only [s2] : _ ≤ (4096 : ℝ)) big))
  have k2' := tr1 k2 h4
  -- the number of the row is near `(T - δ)·64/G`
  have W : |val ((t.1 - δ) * i) - (T - D / 64) * I| ≤ 1 / 2 ^ 44 := by
    have := tri2 k2' (mul_le' (tri2 k1' h1) I2)
    rw [vd, vi, show val ((t.1 - δ) * i) - val (t.1 - δ) * I + (val (t.1 - δ) - (val t.1 - D / 64) + (val t.1 - T)) * I = val ((t.1 - δ) * i) - (T - D / 64) * I by ring] at this
    refine this.trans ?_
    generalize (1 : ℝ) / 2 ^ 1000 = z at s1'
    norm_num at s1' ⊢; linarith only [s1']
  have TD : |T - D / 64| ≤ 9 := by
    have := tri2 hT (ng (show |(D : ℝ) / 64| ≤ 1 by rw [abs_of_pos (by linarith only [d0])]; linarith only [d1]))
    rw [← sub_eq_add_neg] at this; exact this.trans (by norm_num)
  have W2 : |val ((t.1 - δ) * i) * (G / 64) - (T - D / 64)| ≤ 1 / 2 ^ 42 := by
    have := tri2 (mul_le' W (show |(G : ℝ) / 64| ≤ 1 / 2 by rw [abs_of_pos (by linarith only [g0])]; linarith only [g1])) (mul_le' TD hI)
    rw [show (val ((t.1 - δ) * i) - (T - D / 64) * I) * (G / 64) + (T - D / 64) * (I * (G / 64) - 1) = val ((t.1 - δ) * i) * (G / 64) - (T - D / 64) by ring] at this
    exact this.trans (by norm_num)
  have W3 : |val ((t.1 - δ) * i)| ≤ 40 := by
    have p : |(T - D / 64) * I| ≤ 27 := (mul_le' TD I1).trans (by norm_num)
    have := tri2 W p
    rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  obtain ⟨M, m, fK, vK, fk, vk⟩ := Mathri.Tgamma.tg_rint f2 (W3.trans (by norm_num))
  change Fin64 (tkK t.1 δ i) at fK
  change val (tkK t.1 δ i) = _ at vK
  change Fin64 (tkK t.1 δ i - word 0x4338000000000000) at fk
  change val (tkK t.1 δ i - word 0x4338000000000000) = _ at vk
  have C : |T - (G * M + D) / 64| ≤ G / 128 + 1 / 2 ^ 42 := by
    have := tri2 (ng W2) (mul_le' m (show |(G : ℝ) / 64| ≤ G / 64 by rw [abs_of_pos (by linarith only [g0])]))
    rw [show -(val ((t.1 - δ) * i) * (G / 64) - (T - D / 64)) + (val ((t.1 - δ) * i) - M) * (G / 64) = T - (G * M + D) / 64 by ring] at this
    exact this.trans (by linarith only)
  -- the bounds of `M`
  obtain ⟨c0, c1⟩ := abs_le.1 C
  obtain ⟨t0, t1⟩ := abs_le.1 hT
  have q42 : (1 : ℝ) / 2 ^ 42 ≤ 1 / 100 := by norm_num
  have M0 : -22 ≤ M := by
    by_contra h
    have h : (M : ℝ) ≤ -23 := by exact_mod_cast (show M ≤ -23 by omega)
    have := mul_le_mul_of_nonneg_left h (by linarith only [g0] : (0 : ℝ) ≤ G)
    linarith only [this, c1, t0, d1, g0, g1, q42]
  have M1 : M ≤ 22 := by
    by_contra h
    have h : (23 : ℝ) ≤ M := by exact_mod_cast (show 23 ≤ M by omega)
    have := mul_le_mul_of_nonneg_left h (by linarith only [g0] : (0 : ℝ) ≤ G)
    linarith only [this, c0, t1, d0, g0, g1, q42]
  have M2 : -K ≤ M := by
    by_contra h
    have h : (M : ℝ) ≤ -K - 1 := by exact_mod_cast (show M ≤ -K - 1 by omega)
    have := mul_le_mul_of_nonneg_left h (by linarith only [g0] : (0 : ℝ) ≤ G)
    linarith only [this, c1, hK, (by norm_num : (1 : ℝ) / 2 ^ 42 ≤ 1 / 2 ^ 40)]
  refine ⟨M, ?_, M2, C.trans (by norm_num), ?_⟩
  · have b := toNatBits_int (tkK t.1 δ i) fK (M + 6755399441055744) (by rw [vK]; push_cast; ring) (by omega) (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  -- the center
  have M2 : |(M : ℝ)| ≤ 22 := by rw [abs_le]; exact ⟨by exact_mod_cast M0, by exact_mod_cast M1⟩
  set k := tkK t.1 δ i - word 0x4338000000000000 with hk
  have gr : ∀ m : ℤ, |m| < 2 ^ 53 → OnGrid ((m : ℝ) / 64) := fun m hm => by
    have := onGrid_of_int m (-6) hm (by norm_num)
    rwa [show (m : ℝ) * 2 ^ (-6 : ℤ) = m / 64 by norm_num [div_eq_mul_inv]] at this
  have GM : |G * M| ≤ 27 * 22 := by
    rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by omega, G1⟩) (abs_le.2 ⟨M0, M1⟩) (abs_nonneg _) (by norm_num)
  obtain ⟨n0, n1⟩ := abs_le.1 GM
  have O : Fin64 (maD b g k δ) ∧ val (maD b g k δ) = (G * M + D) / 64 := by
    have e1 : val g * val k = ((G * M : ℤ) : ℝ) / 64 := by rw [vg, vk]; push_cast; ring
    have e2 : ((G * M : ℤ) : ℝ) / 64 + val δ = ((G * M + D : ℤ) : ℝ) / 64 := by rw [vd]; push_cast; ring
    have b1 : |((G * M : ℤ) : ℝ) / 64| ≤ 10 := by
      have n0 := (Int.cast_le (R := ℝ)).2 n0; have n1 := (Int.cast_le (R := ℝ)).2 n1
      push_cast at n0 n1 ⊢; rw [abs_le]; constructor <;> linarith only [n0, n1]
    have b2 : |((G * M + D : ℤ) : ℝ) / 64| ≤ 10 := by
      have n0 := (Int.cast_le (R := ℝ)).2 n0; have n1 := (Int.cast_le (R := ℝ)).2 n1
      push_cast at n0 n1 ⊢; rw [abs_le]; constructor <;> linarith only [n0, n1, d0, d1]
    have G2 := gr (G * M + D) (by rw [abs_lt]; omega)
    have r : ((G * M + D : ℤ) : ℝ) / 64 = (G * M + D) / 64 := by push_cast; ring
    cases b
    · obtain ⟨f, v, -⟩ := op_mul fg fk (by rw [e1]; exact b1.trans (le_trans (by norm_num) big))
      rw [e1, roundAt_of_onGrid (gr _ (by rw [abs_lt]; omega))] at v
      obtain ⟨f', v', -⟩ := op_add f fd (by rw [v, e2]; exact b2.trans (le_trans (by norm_num) big))
      rw [v, e2, roundAt_of_onGrid G2, r] at v'
      exact ⟨f', v'⟩
    · have f := fma_fin fg fk fd (by rw [e1, e2]; exact (b2.trans ((by norm_num : (10 : ℝ) ≤ 4096).trans big)).trans big900)
      have v := fma_val f
      rw [e1, e2, roundAt_of_onGrid G2, r] at v
      exact ⟨f, v⟩
  obtain ⟨fo, vo⟩ := O
  unfold tkW
  rw [← hk]
  set o := maD b g k δ
  -- the first difference
  have a1 : |val t.1 - val o| ≤ 85 / 400 := by
    have := tri2 h1 C
    rw [vo, show val t.1 - T + (T - (G * M + D) / 64) = val t.1 - (G * M + D) / 64 by ring] at *
    exact this.trans (by norm_num; linarith only [g1])
  have half : ∀ {z : ℝ}, |z| ≤ 9 / 40 → |FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt fmt z - z| ≤ 1 / 2 ^ 56 + 1 / 2 ^ 127 := fun {z} hz => by
    have h := rdI_ok (K := 128) (M := 2 ^ 126 - 1) (by norm_num) (z := z) (by push_cast; linarith only [hz])
    have r : ((rdI (2 ^ 126 - 1) : ℕ) : ℝ) = 2 ^ 72 + 1 := by
      have : rdI (2 ^ 126 - 1) = 2 ^ 72 + 1 := by decide +kernel
      rw [this]; push_cast; ring
    rw [r, ← le_div_iff₀ (by positivity)] at h
    exact h.trans (by norm_num)
  obtain ⟨f3, v3, -⟩ := op_sub ht.fh fo (a1.trans (le_trans (by norm_num) big))
  have E3 : |val (t.1 - o) - (val t.1 - val o)| ≤ (if |T| ≤ 1 / 4 + 1 / 2 ^ 41 then 1 / 2 ^ 56 else 0) + 1 / 2 ^ 127 := by
    rw [v3]
    split_ifs with h
    · exact half (a1.trans (by norm_num))
    · have h := not_le.1 h
      have q : (2 : ℝ) ^ (-2 : ℤ) ≤ |val t.1| := by
        have := abs_sub_abs_le_abs_sub T (val t.1)
        rw [abs_sub_comm] at this
        have p : (1 : ℝ) / 2 ^ 47 ≤ 1 / 2 ^ 40 := by norm_num
        rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; linarith only [this, h, h1, p]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val ht.fh) (-2) q
      have e : val t.1 - val o = ((n - (G * M + D) * 2 ^ 48 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
        rw [hn, vo]; push_cast; norm_num; ring
      have g : OnGrid (val t.1 - val o) := by
        rw [e]
        refine onGrid_of_int _ _ ?_ (by norm_num)
        rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-54 : ℤ)), show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at a1
        have : |((n - (G * M + D) * 2 ^ 48 : ℤ) : ℝ)| < 2 ^ 53 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)] at a1
          exact a1.trans_lt (by norm_num)
        exact_mod_cast this
      rw [roundAt_of_onGrid g, sub_self, abs_zero]; positivity
  have a2 : |val (t.1 - o) - (val t.1 - val o)| ≤ 1 / 2 ^ 50 := E3.trans (by split_ifs <;> norm_num)
  have a3 := tri2 (tri2 a2 a1) ht.l
  rw [sub_add_cancel] at a3
  have a4 : |val (t.1 - o) + val t.2| ≤ 9 / 40 := a3.trans (by norm_num; linarith only [hT])
  obtain ⟨f4, v4, -⟩ := op_add f3 ht.fl (a4.trans (le_trans (by norm_num) big))
  refine ⟨f4, ?_⟩
  have := tri3 (half a4) E3 ht.e
  rw [← v4, vo, show val (t.1 - o + t.2) - (val (t.1 - o) + val t.2) + (val (t.1 - o) - (val t.1 - (G * M + D) / 64)) + (val t.1 + val t.2 - T) =
    val (t.1 - o + t.2) - (T - (G * M + D) / 64) by ring] at this
  refine this.trans ?_
  norm_num; linarith only

end Mathri.Special.BesselN.F64
