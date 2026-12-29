/-
The sums `W` and `T` of the elliptic integral of the second kind along the steps of Gauss's transformation, in pairs, with
`D = a² - b²` (`eStep`, `tAcc`, `tAcc_near`, `EInv.next`).
-/
module

public import Mathri.Special.F64.EllT
public import Mathri.Special.F64.EllSlow
import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A pair times a power of two. -/
def pScl (c : Binary64) (p : Pair) : Pair := (c * p.1, c * p.2)

/-- The step's values: the means, `D = a² - b²`, `T`, `W` and `2^i`. -/
structure EV where
  g : GVars
  D : Pair
  T : Pair
  W : Pair
  pw : Binary64

/-- `T + 2^i·s·C·D/(U(U + V))`. -/
def tAcc (b : Bool) (s : Pair) (e : EV) : Pair :=
  pAd2 e.T (pScl e.pw (tTerm b s (pSqrt b e.g.C2) e.D e.g.U (pAd2 e.g.U e.g.V)))

/-- **The step.** -/
def eStep (b : Bool) (s s2 : Pair) (e : EV) : EV :=
  let g := gStep b s s2 e.g
  let D := dSq (pMul b g.a g.a) (pMul b e.g.a e.g.b)
  { g := g, D := D, T := tAcc b s e, W := pAd2 e.W (pNeg (pScl e.pw D)), pw := e.pw + e.pw }

theorem onGrid_scl {x : ℝ} (h : OnGrid x) (i : ℕ) : OnGrid (2 ^ i * x) := by
  obtain ⟨n, e, h1, h2, h3⟩ := h
  exact ⟨n, e + i, by rw [h1, zpow_add₀ (by norm_num), zpow_natCast]; ring, h2, by omega⟩

/-- The product by `2^i` is exact. -/
theorem scl_ok {c x : Binary64} {i : ℕ} (hc : Fin64 c) (vc : val c = 2 ^ i) (hi : i ≤ 6) (fx : Fin64 x) (h : |val x| ≤ 2 ^ 60) :
    Fin64 (c * x) ∧ val (c * x) = 2 ^ i * val x := by
  have p : (2 : ℝ) ^ i ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hi
  obtain ⟨f, v, -⟩ := op_mul hc fx (by
    rw [vc, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul p h (abs_nonneg _) (by norm_num)).trans (by norm_num))
  exact ⟨f, by rw [v, vc]; exact roundAt_of_onGrid (onGrid_scl (onGrid_val fx) i)⟩

variable {ps ps2 : Pair} {e : EV} {s c b₀ r' K ρ lo β eD eT eW : ℝ} {i : ℕ}

/-- The size of a term. -/
theorem term_real {a b' U V C : ℝ} (z : GSt s a b' U V C) (s0 : 0 < s) (C0 : 0 < C) (a1 : a ≤ 1) (hρ : ρ * a ≤ b') (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (hl : lo ≤ a) (l0 : 1 / 16 ≤ lo)
    (hc : c ≤ C) (c0 : 0 ≤ c) (n0 : 1 - 1 / 2 ^ 50 ≤ s ^ 2 + c ^ 2) :
    0 < s * C / (U * (U + V)) ∧ s * C / (U * (U + V)) * lo ≤ 1001 / 1000 * s ∧ s * C / (U * (U + V)) ≤ 1602 / 100 * s ∧
      0 ≤ s * C / (U * (U + V)) * (a ^ 2 - b' ^ 2) ∧ s * C / (U * (U + V)) * (a ^ 2 - b' ^ 2) ≤ (1 - ρ ^ 2) * (1001 / 1000 * s) := by
  have a0 := z.a0
  have U0 := z.U0
  have V0 := z.V0
  -- `U ≥ a` nearly
  have Ua : (1 - 1 / 2 ^ 40) * a ≤ U := by
    refine le_of_sq_le_sq ?_ U0.le
    rw [z.hU, mul_pow]
    have h1 : a ^ 2 * c ^ 2 ≤ C ^ 2 := by
      have q := pow_le_pow_left₀ c0 hc 2
      have := mul_le_mul_of_nonneg_right (show a ^ 2 ≤ 1 from pow_le_one₀ a0.le a1) (sq_nonneg c)
      linarith only [this, q]
    have h2 := mul_le_mul_of_nonneg_left n0 (sq_nonneg a)
    have h4 := mul_le_mul_of_nonneg_right (show (1 - 1 / 2 ^ 40 : ℝ) ^ 2 ≤ 1 - 1 / 2 ^ 50 by norm_num) (sq_nonneg a)
    linarith only [h1, h2, h4]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = s * C / (U * (U + V)) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have Qa : Q * a ≤ 1001 / 1000 * s := by
    rw [hQ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left z.CU s0.le
    have h2 := mul_le_mul_of_nonneg_left (show a ≤ 1001 / 1000 * U by linarith only [Ua, a0]) (mul_nonneg s0.le U0.le)
    have h3 := mul_le_mul_of_nonneg_right h1 a0.le
    have h4 : 0 ≤ s * (U * V) := by positivity
    linarith only [h2, h3, h4]
  rw [← hQ]
  have D0 : 0 ≤ a ^ 2 - b' ^ 2 := by linarith only [pow_le_pow_left₀ z.b0.le z.ab 2]
  have ρq : 0 ≤ 1 - ρ ^ 2 := by linarith only [pow_le_one₀ ρ0 ρ1 (n := 2)]
  have D1 : a ^ 2 - b' ^ 2 ≤ (1 - ρ ^ 2) * a := by
    have h1 := pow_le_pow_left₀ (mul_nonneg ρ0 a0.le) hρ 2
    have h2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right a0.le a1) ρq
    linarith only [h1, h2]
  refine ⟨Q0, (mul_le_mul_of_nonneg_left hl Q0.le).trans Qa, ?_, mul_nonneg Q0.le D0, ?_⟩
  · have := mul_le_mul_of_nonneg_left (l0.trans hl) Q0.le; linarith only [this, Qa, s0]
  · have h1 := mul_le_mul_of_nonneg_left D1 Q0.le
    have h2 := mul_le_mul_of_nonneg_left Qa ρq
    linarith only [h1, h2]

/-- A term scaled. -/
theorem tScl_near (b : Bool) {a b' U V C : ℝ} (h : GPr K ps ps2 e.g s a b' U V C) (hK : K ≤ 2 ^ 26) (hD : Ps (eD / 2 ^ 100) 1 e.D (a ^ 2 - b' ^ 2)) (hE0 : 0 ≤ eD) (hE : eD ≤ 2 ^ 40)
    (hi : i ≤ 5) (fp : Fin64 e.pw) (vp : val e.pw = 2 ^ i) (Q0 : 0 < s * C / (U * (U + V))) (Q16 : s * C / (U * (U + V)) ≤ 1602 / 100 * s) :
    let t := pScl e.pw (tTerm b ps (pSqrt b e.g.C2) e.D e.g.U (pAd2 e.g.U e.g.V))
    Fin64 t.1 ∧ Fin64 t.2 ∧ |val t.2| ≤ 5 / 2 ^ 48 * (24 * s) ∧
      |val t.1 + val t.2 - 2 ^ i * (s * C / (U * (U + V)) * (a ^ 2 - b' ^ 2))| ≤ 2 ^ i * ((103 / 100 * eD + 7 * K + 500) / 2 ^ 100 * (1000 / 1001) * (s * C / (U * (U + V)))) := by
  intro t
  have z := h.z.toGSt
  have K0 : 0 ≤ K := le_trans (by norm_num) h.K1
  have a0 := z.a0
  have s0 := h.hs.pos
  have U0 := z.U0
  have V0 := z.V0
  have V9 : V ≤ 9 / 8 := z.VU.trans h.z.U1
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) h.z.C1
  have hC := h.hC.sqrt b (n := 62) K0 (hK.trans (by norm_num)) (by norm_num)
  rw [Real.sqrt_sq C0.le] at hC
  have hY := (h.hU.ad2 h.hV (hK.trans (by norm_num)) (by norm_num) (by linarith only [h.z.U1, V9])).toPr
  have s2 := h.z.s2
  have k26 : (2 : ℝ) ^ 26 + 16 ≤ 2 ^ 38 := by norm_num
  obtain ⟨o1, o2, o3, o4⟩ := tTerm_near b (K := K + 16) (h.hs.mono (by linarith only []) le_rfl) (hC.mono (by linarith only [h.K1]) (by norm_num)) hD (h.hU.mono (by linarith only []) (by norm_num))
    (hY.mono (by linarith only []) (by norm_num)) (by linarith only [K0]) (by linarith only [hK, k26]) (by positivity)
    ((div_le_div_of_nonneg_right hE (by positivity)).trans (by norm_num)) ((mul_le_mul s2 (z.CU.trans h.z.U1) C0.le (by norm_num)).trans (by norm_num))
    ((mul_le_mul h.z.U1 (show U + V ≤ 9 / 4 by linarith only [h.z.U1, V9]) (by positivity) (by norm_num)).trans (by norm_num)) (by linarith only [Q16, s2])
  rw [show s * C * (a ^ 2 - b' ^ 2) / (U * (U + V)) = s * C / (U * (U + V)) * (a ^ 2 - b' ^ 2) by ring] at o4
  generalize s * C / (U * (U + V)) = Q at *
  have hB := hD.hB
  generalize a ^ 2 - b' ^ 2 = D at *
  have P0 : (0 : ℝ) < 2 ^ i := by positivity
  have P5 : (2 : ℝ) ^ i ≤ 32 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
  have o5 := o4.trans (mul_le_mul_of_nonneg_right (show 102 / 100 * (eD / 2 ^ 100) + (6 * (K + 16) + 400) / 2 ^ 100 ≤ (103 / 100 * eD + 7 * K + 500) / 2 ^ 100 * (1000 / 1001) by
    linarith only [K0, hE0]) Q0.le)
  have e1 : (103 / 100 * eD + 7 * K + 500) / 2 ^ 100 * (1000 / 1001) ≤ 1 := by
    linarith only [hE, hK, K0, hE0, (by norm_num : ((2 : ℝ) ^ 40 * 2 + 2 ^ 26 * 7 + 500) / 2 ^ 100 ≤ 1)]
  have e2 := mul_le_mul_of_nonneg_right e1 Q0.le
  have o6 := abs_le.1 (o5.trans e2)
  have o3' := abs_le.1 o3
  have qd : |Q * D| ≤ Q := by rw [abs_mul, abs_of_pos Q0]; exact mul_le_of_le_one_right Q0.le hB
  have qd := abs_le.1 qd
  have z1 : |val (tTerm b ps (pSqrt b e.g.C2) e.D e.g.U (pAd2 e.g.U e.g.V)).1| ≤ 2 ^ 60 := by
    rw [abs_le]; constructor <;> linarith only [o6.1, o6.2, o3'.1, o3'.2, qd.1, qd.2, Q16, Q0, s2, (by norm_num : (1024 : ℝ) ≤ 2 ^ 60)]
  obtain ⟨y1, w1⟩ := scl_ok fp vp (by omega) o1 z1
  obtain ⟨y2, w2⟩ := scl_ok fp vp (by omega) o2 (o3.trans (by linarith only [Q16, Q0, s2, (by norm_num : (1024 : ℝ) ≤ 2 ^ 60)]))
  refine ⟨y1, y2, ?_, ?_⟩
  · change |val (e.pw * _)| ≤ _
    rw [w2, abs_mul, abs_of_pos P0]
    have := mul_le_mul P5 (o3.trans (show _ ≤ 97 / 2 ^ 53 * s by linarith only [Q16, s0])) (abs_nonneg _) (by norm_num)
    linarith only [this, s0]
  · change |val (e.pw * _) + val (e.pw * _) - _| ≤ _
    rw [w1, w2, ← mul_add, ← mul_sub, abs_mul, abs_of_pos P0]
    exact mul_le_mul_of_nonneg_left o5 P0.le

/-- **What a term adds.** -/
theorem tAcc_near (b : Bool) {a b' U V C T : ℝ} (h : GPr K ps ps2 e.g s a b' U V C) (hK : K ≤ 2 ^ 26) (hD : Ps (eD / 2 ^ 100) 1 e.D (a ^ 2 - b' ^ 2)) (hE0 : 0 ≤ eD) (hE : eD ≤ 2 ^ 40)
    (hρ : ρ * a ≤ b') (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (hl : lo ≤ a) (l0 : 1 / 16 ≤ lo) (hc : c ≤ C) (c0 : 0 ≤ c) (n0 : 1 - 1 / 2 ^ 50 ≤ s ^ 2 + c ^ 2)
    (hi : i ≤ 5) (fp : Fin64 e.pw) (vp : val e.pw = 2 ^ i)
    (fT : Fin64 e.T.1 ∧ Fin64 e.T.2) (lT : |val e.T.2| ≤ 5 / 2 ^ 48 * (24 * s)) (hT : |val e.T.1 + val e.T.2 - T| ≤ eT / 2 ^ 100 * s) (et : eT ≤ 2 ^ 50) (T0 : 0 ≤ T) (T1 : T ≤ β * s)
    {β' eT' : ℝ} (hβ : β + 2 ^ i * (1 - ρ ^ 2) * (1001 / 1000) ≤ β') (β1 : β' ≤ 24) (h' : eT + 2 ^ i * (103 / 100 * eD + 7 * K + 500) / lo + 6144 ≤ eT') :
    (Fin64 (tAcc b ps e).1 ∧ Fin64 (tAcc b ps e).2) ∧ |val (tAcc b ps e).2| ≤ 5 / 2 ^ 48 * (24 * s) ∧
      |val (tAcc b ps e).1 + val (tAcc b ps e).2 - (T + 2 ^ i * ((a ^ 2 - b' ^ 2) * s * C / (U * (U + V))))| ≤ eT' / 2 ^ 100 * s ∧
      0 ≤ T + 2 ^ i * ((a ^ 2 - b' ^ 2) * s * C / (U * (U + V))) ∧ T + 2 ^ i * ((a ^ 2 - b' ^ 2) * s * C / (U * (U + V))) ≤ β' * s := by
  have s0 := h.hs.pos
  have s2 := h.z.s2
  have K0 : 0 ≤ K := le_trans (by norm_num) h.K1
  obtain ⟨Q0, Ql, Q16, t0, t1⟩ := term_real h.z.toGSt s0 (lt_of_lt_of_le (by positivity) h.z.C1) h.z.a1 hρ ρ0 ρ1 hl l0 hc c0 n0
  obtain ⟨y1, y2, l2, o5⟩ := tScl_near b h hK hD hE0 hE hi fp vp Q0 Q16
  rw [show (a ^ 2 - b' ^ 2) * s * C / (U * (U + V)) = s * C / (U * (U + V)) * (a ^ 2 - b' ^ 2) by ring]
  unfold tAcc
  generalize pScl e.pw (tTerm b ps (pSqrt b e.g.C2) e.D e.g.U (pAd2 e.g.U e.g.V)) = t at *
  have sl : 1 / 2 ^ 62 ≤ s := h.z.s1
  generalize s * C / (U * (U + V)) = Q at *
  generalize a ^ 2 - b' ^ 2 = D at *
  have lp : 0 < lo := by linarith only [l0]
  have ρq : 0 ≤ 1 - ρ ^ 2 := by linarith only [pow_le_one₀ ρ0 ρ1 (n := 2)]
  have P0 : (0 : ℝ) < 2 ^ i := by positivity
  have P5 : (2 : ℝ) ^ i ≤ 32 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
  have u0 : 0 ≤ 2 ^ i * (Q * D) := mul_nonneg P0.le t0
  have u1 : 2 ^ i * (Q * D) ≤ (β' - β) * s := by
    have h1 := mul_le_mul_of_nonneg_left t1 P0.le
    have h2 := mul_le_mul_of_nonneg_right hβ s0.le
    linarith only [h1, h2]
  have β0 : 0 ≤ β := nonneg_of_mul_nonneg_left (T0.trans T1) s0
  have ββ : β ≤ β' := by have : 0 ≤ 2 ^ i * (1 - ρ ^ 2) := mul_nonneg P0.le ρq; linarith only [hβ, this]
  -- the term's error
  obtain ⟨er, her⟩ : ∃ er, er = (103 / 100 * eD + 7 * K + 500) / 2 ^ 100 * (1000 / 1001) := ⟨_, rfl⟩
  rw [← her] at o5
  have er0 : 0 ≤ er := by rw [her]; positivity
  have er1 : er ≤ 1 / 2 ^ 58 := by rw [her]; linarith only [hE, hK, hE0, K0, (by norm_num : ((2 : ℝ) ^ 40 * 2 + 2 ^ 26 * 7 + 500) / 2 ^ 100 ≤ 1 / 2 ^ 58)]
  have e1 : 2 ^ i * (er * Q) ≤ (eT' - eT - 6144) / 2 ^ 100 * s := by
    have h1 : 2 ^ i * (103 / 100 * eD + 7 * K + 500) ≤ (eT' - eT - 6144) * lo := by
      rw [← div_le_iff₀ lp]; linarith only [h']
    have h2 : er * (1001 / 1000) = (103 / 100 * eD + 7 * K + 500) / 2 ^ 100 := by rw [her]; ring
    refine le_of_mul_le_mul_right ?_ lp
    have h3 := mul_le_mul_of_nonneg_left Ql (mul_nonneg P0.le er0)
    have h4 : 2 ^ i * er * (1001 / 1000 * s) = 2 ^ i * ((103 / 100 * eD + 7 * K + 500) / 2 ^ 100) * s := by rw [← h2]; ring
    have h5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 100)) s0.le
    linarith only [h3, h4, h5]
  have erQ : er * Q ≤ 17 / 2 ^ 58 * s := by
    have h1 := mul_le_mul er1 Q16 Q0.le (by positivity); linarith only [h1, s0]
  have βs := mul_le_mul_of_nonneg_right (ββ.trans β1) s0.le
  have βs' := mul_le_mul_of_nonneg_right β1 s0.le
  have βs0 := mul_nonneg β0 s0.le
  have ee : eT / 2 ^ 100 * s ≤ 1 / 2 ^ 50 * s := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right et (by positivity : (0 : ℝ) ≤ 2 ^ 100)).trans (by norm_num)) s0.le
  have ee' := mul_le_mul P5 erQ (by positivity) (by norm_num)
  have r := ad2_raw (B := 24 * s) (B' := 48 * s) fT.1 fT.2 y1 y2 (X := T) (Y := 2 ^ i * (Q * D)) (by rw [abs_of_nonneg T0]; linarith only [T1, βs])
    (by rw [abs_of_nonneg u0]; linarith only [u1, βs', βs0]) lT l2 le_rfl hT o5
    (by linarith only [ee, s0])
    (by linarith only [ee', s0]) (by linarith only [s2]) (by linarith only [sl, (by norm_num : (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 62)])
    (by rw [abs_of_nonneg (add_nonneg T0 u0)]; linarith only [T1, u1, βs', s0]) (by linarith only [s0]) (by linarith only [s0]) (by linarith only []) (by linarith only [ee, ee', s0])
  exact ⟨⟨r.fh, r.fl⟩, r.ln.trans (by linarith only [s0]), r.err.trans (by linarith only [e1]), add_nonneg T0 u0, by linarith only [T1, u1]⟩

/-- The state of a run with its sums. -/
structure EInv (K ρ lo β eD eT eW : ℝ) (ps ps2 : Pair) (e : EV) (s c b₀ r' : ℝ) (i : ℕ) (a b U V C W T : ℝ) : Prop where
  g : GPr K ps ps2 e.g s a b U V C
  run : GRun b₀ r' i s a b U V C W T
  hb : ρ * a ≤ b
  hl : lo ≤ a
  hc : c ≤ C
  hD : Ps (eD / 2 ^ 100) 1 e.D (a ^ 2 - b ^ 2)
  fp : Fin64 e.pw
  vp : val e.pw = 2 ^ i
  fT : Fin64 e.T.1 ∧ Fin64 e.T.2
  lT : |val e.T.2| ≤ 5 / 2 ^ 48 * (24 * s)
  hT : |val e.T.1 + val e.T.2 - T| ≤ eT / 2 ^ 100 * s
  T0 : 0 ≤ T
  T1 : T ≤ β * s
  W1 : W ≤ 1
  hW : 0 ≤ W → Ps (eW / 2 ^ 100) 1 e.W W

/-- **A step.** -/
theorem EInv.next (fma : Bool) {a b U V C W T : ℝ} (h : EInv K ρ lo β eD eT eW ps ps2 e s c b₀ r' i a b U V C W T) (hK : K ≤ 2 ^ 22) (hE0 : 0 ≤ eD) (hE : eD ≤ 2 ^ 40)
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (l0 : 1 / 16 ≤ lo) (c0 : 0 ≤ c) (n0 : 1 - 1 / 2 ^ 50 ≤ s ^ 2 + c ^ 2) (hi : i ≤ 4) (et : eT ≤ 2 ^ 46) (ew : eW ≤ 2 ^ 46)
    {σ lo' β' eT' eW' : ℝ} (hσ : σ ^ 2 * (1 + ρ) ^ 2 ≤ 4 * ρ) (hl : lo' ≤ lo * ((1 + ρ) / 2)) (hβ : β + 2 ^ i * (1 - ρ ^ 2) * (1001 / 1000) ≤ β') (β1 : β' ≤ 24)
    (ht : eT + 2 ^ i * (103 / 100 * eD + 7 * K + 500) / lo + 6144 ≤ eT') (hw : eW + 2 ^ i * (4 * K + 156) + 4096 ≤ eW') :
    EInv (9 * K + 302) σ lo' β' (4 * K + 156) eT' eW' ps ps2 (eStep fma ps ps2 e) s c b₀ r' (i + 1) ((a + b) / 2) √(a * b) ((U + V) / 2) (gV s a b U V C) (gC s a b U V C)
      (W - 2 ^ i * ((a - b) / 2) ^ 2) (T + 2 ^ i * ((a ^ 2 - b ^ 2) * s * C / (U * (U + V)))) := by
  have z := h.g.z.toGSt
  have K0 : 0 ≤ K := le_trans (by norm_num) h.g.K1
  have k22 : (2 : ℝ) ^ 22 * 100 + 1000 ≤ 2 ^ 30 := by norm_num
  have k40 : (2 : ℝ) ^ 30 ≤ 2 ^ 40 := by norm_num
  obtain ⟨t1, t2, t3, t4, t5⟩ := tAcc_near fma h.g (hK.trans (by norm_num)) h.hD hE0 hE h.hb ρ0 ρ1 h.hl l0 h.hc c0 n0 (by omega) h.fp h.vp h.fT h.lT h.hT (et.trans (by norm_num)) h.T0 h.T1 hβ β1 ht
  have a0 := z.a0
  have b0 := z.b0
  have a1 := h.g.z.a1
  have b1 : b ≤ 1 := z.ab.trans a1
  have ab0 := mul_pos a0 b0
  have ab : a * b ≤ 1 := (mul_le_mul a1 b1 b0.le (by norm_num)).trans (by norm_num)
  have sr : √(a * b) ^ 2 = a * b := Real.sq_sqrt ab0.le
  have A1 : (a + b) / 2 ≤ 1 := by linarith only [a1, b1]
  have A2 : ((a + b) / 2) ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [a0, b0]) A1
  -- `D`
  have ma := meanA_pr h.g.ha h.g.hb (by linarith only [hK, k22, K0]) (by linarith only [a1, b1]) (by linarith only [h.g.ha.lo, h.g.hb.lo])
  have mm := ma.toPr.mul fma ma.toPr (by linarith only [K0]) (by linarith only [K0]) (by linarith only [hK, k22, k40, K0]) (by linarith only [hK, k22, k40, K0]) (by norm_num) (by rw [← sq]; linarith only [A2])
  rw [← sq] at mm
  have mp := h.g.ha.mul fma h.g.hb K0 K0 (by linarith only [hK, k22, k40, K0]) (by linarith only [hK, k22, k40, K0]) (by norm_num) (by linarith only [ab])
  have hD := dSq_near (mm.toPr.mono (k' := 2 * K + 38) (by linarith only []) le_rfl) (mp.toPr.mono (k' := 2 * K + 38) (by linarith only []) (by norm_num)) (by linarith only [K0]) (by linarith only [hK, k22, k40, K0]) A2 ab
  rw [show 2 * (2 * K + 38) + 80 = 4 * K + 156 by ring] at hD
  have r5 := ratio_next a0 z.ab h.hb ρ0 hσ ρ1
  have dd : ((a - b) / 2) ^ 2 = ((a + b) / 2) ^ 2 - a * b := by ring
  have dd0 : 0 ≤ ((a - b) / 2) ^ 2 := sq_nonneg _
  have P0 : (0 : ℝ) < 2 ^ i := by positivity
  have P4 : (2 : ℝ) ^ i ≤ 16 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
  have pd : 0 ≤ 2 ^ i * ((a - b) / 2) ^ 2 := mul_nonneg P0.le dd0
  refine ⟨h.g.next fma (hK.trans (by norm_num)), h.run.next, r5, ?_, h.hc.trans (le_of_sq_le_sq z.C_le z.next.C0), by rw [sr]; exact hD, ?_, ?_, t1, t2, t3, t4, t5, by linarith only [h.W1, pd], fun W0 => ?_⟩
  · have := mul_le_mul_of_nonneg_right h.hl (show 0 ≤ (1 + ρ) / 2 by positivity)
    have := h.hb
    refine hl.trans ?_
    linarith only [mul_le_mul_of_nonneg_right h.hl (show 0 ≤ (1 + ρ) / 2 by positivity), this]
  · exact (op_add h.fp h.fp (by rw [h.vp, abs_of_nonneg (by positivity)]; exact (add_le_add P4 P4).trans (by norm_num))).1
  · rw [show (eStep fma ps ps2 e).pw = e.pw + e.pw from rfl, (op_add h.fp h.fp (by rw [h.vp, abs_of_nonneg (by positivity)]; exact (add_le_add P4 P4).trans (by norm_num))).2.1, h.vp,
      show (2 : ℝ) ^ i + 2 ^ i = 2 ^ 1 * val e.pw by rw [h.vp]; ring, roundAt_of_onGrid (onGrid_scl (onGrid_val h.fp) 1), h.vp]
    ring
  · have w0 : 0 ≤ W := by linarith only [W0, pd]
    have hw' := h.hW w0
    rw [← dd] at hD
    have hd := abs_le.1 hD.err
    have hl' := abs_le.1 hD.ln
    have kk : (4 * K + 156) / 2 ^ 100 ≤ 1 / 2 ^ 60 := by linarith only [hK, (by norm_num : ((2 : ℝ) ^ 22 * 4 + 156) / 2 ^ 100 ≤ 1 / 2 ^ 60)]
    have q1 : ((a - b) / 2) ^ 2 ≤ 1 := by rw [dd]; linarith only [A2, ab0]
    obtain ⟨y1, w1⟩ := scl_ok h.fp h.vp (by omega) hD.fh (by rw [abs_le]; constructor <;> linarith only [hd.1, hd.2, hl'.1, hl'.2, kk, dd0, q1, (by norm_num : (1024 : ℝ) ≤ 2 ^ 60)])
    obtain ⟨y2, w2⟩ := scl_ok h.fp h.vp (by omega) hD.fl (by rw [abs_le]; constructor <;> linarith only [hl'.1, hl'.2, (by norm_num : (1024 : ℝ) ≤ 2 ^ 60)])
    have W1 := h.W1
    change Ps _ 1 (pAd2 e.W (pNeg (pScl e.pw (dSq (pMul fma (gMeanA e.g.a e.g.b) (gMeanA e.g.a e.g.b)) (pMul fma e.g.a e.g.b))))) _
    generalize dSq (pMul fma (gMeanA e.g.a e.g.b) (gMeanA e.g.a e.g.b)) (pMul fma e.g.a e.g.b) = D at *
    have e1 : eW / 2 ^ 100 ≤ 1 / 2 ^ 54 := (div_le_div_of_nonneg_right ew (by positivity)).trans (by norm_num)
    have e2 := mul_le_mul P4 kk (by positivity) (by norm_num)
    have r := ad2_raw (B := 1) (B' := 1) (l := 1) (X := W) (Y := -(2 ^ i * ((a - b) / 2) ^ 2)) (E1 := eW / 2 ^ 100) (E2 := 2 ^ i * ((4 * K + 156) / 2 ^ 100)) (q := pNeg (pScl e.pw D)) hw'.fh hw'.fl (neg_fin y1) (neg_fin y2)
      (by rw [abs_of_nonneg w0]; exact W1) (by rw [abs_neg, abs_of_nonneg pd]; linarith only [W0, W1]) (hw'.ln.trans (by norm_num))
      (by
        change |val (-(e.pw * D.2))| ≤ _
        rw [val_neg y2, abs_neg, w2, abs_mul, abs_of_pos P0]
        exact (mul_le_mul P4 hD.ln (abs_nonneg _) (by norm_num)).trans (by norm_num)) (by norm_num) hw'.err
      (by
        change |val (-(e.pw * D.1)) + val (-(e.pw * D.2)) - _| ≤ _
        rw [val_neg y1, val_neg y2, w1, w2, show -(2 ^ i * val D.1) + -(2 ^ i * val D.2) - -(2 ^ i * ((a - b) / 2) ^ 2) = -(2 ^ i * (val D.1 + val D.2 - ((a - b) / 2) ^ 2)) by ring, abs_neg, abs_mul, abs_of_pos P0]
        exact mul_le_mul_of_nonneg_left hD.err P0.le)
      (by linarith only [e1]) (by linarith only [e2]) (by norm_num) (by norm_num)
      (by rw [← sub_eq_add_neg, abs_of_nonneg W0]; linarith only [W1, pd]) (by norm_num) (by norm_num) (by norm_num) (by linarith only [e1, e2])
    rw [← sub_eq_add_neg] at r
    exact ⟨r.fh, r.fl, r.hB, r.ln, r.err.trans (by linarith only [hw])⟩

end Mathri.Special.F64
