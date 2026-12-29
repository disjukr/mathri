/-
The pairs of `tiny`: `ν sin²φ` (`tV`), `(ν - 1)(1 - m/ν)sin²φ` and its root (`tK`, `tY`), `Δ cos φ` (`tD`), all but the last scaled by `2^-s`,
and the quotient by the root (`tO`).
-/
module

public import Mathri.Special.F64.WpMore
public import Mathri.Special.F64.WpMul
public import Mathri.Special.F64.DqS
import Mathri.Special.F64.WpDiv
import Mathri.Special.F64.EllInit
import Mathri.Special.CompEllint3.F64.EndF
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {k l : ℝ} {q : ℕ} {p : Pair}

/-- `1/3`, `-1/6`. -/
def w3 : BitVec 64 := 0x3fd5555555555555#64
def w6 : BitVec 64 := 0xbfc5555555555555#64

/-- `φ²`; `(1 + m)φ²/2`, `(1 + m - m/ν)φ²`. -/
def tH (k x : Binary64) : Binary64 := d64 0x3fe0000000000000 * (d64 0x3ff0000000000000 + k * k) * (x * x)
def tG (k n x : Binary64) : Binary64 := (d64 0x3ff0000000000000 + k * k - k * k / n) * (x * x)

/-- `ν sin²φ`. -/
def tV (b : Bool) (n1 X x2 : Binary64) : Pair :=
  let nx := n1 * X
  let V := pMul b (nx, mulE b n1 X nx) (X, d64 0)
  pF2 V.1 (V.2 - V.1 * x2 * d64 w3.toNat)

/-- `(ν - 1)(1 - m/ν)sin²φ` and the root of its absolute value. -/
def tK (V : Pair) (g : Binary64) : Pair := pF2 V.1 (V.2 - g)
def tY (b s : Bool) (K : Pair) : Pair := pNrm (pSqrt b (if s then K else pNeg K))

/-- `Δ cos φ`. -/
def tD (h : Binary64) : Pair := pF2 (d64 0x3ff0000000000000) (-h)

/-- `t·sin φ/y`. -/
def tO (b : Bool) (t Y : Pair) (X x2 : Binary64) : Pair := pMul b (pDiv b t Y) (X, X * x2 * d64 w6.toNat)

theorem z_ok : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem w3_ok : Fin64 (d64 w3.toNat) ∧ |val (d64 w3.toNat) - 1 / 3| ≤ 1 / 2 ^ 54 := by
  have := of_decodes (w := w3.toNat) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [show val (d64 w3.toNat) = _ from this.2, abs_le]; push_cast; constructor <;> norm_num⟩

private theorem w6_ok : Fin64 (d64 w6.toNat) ∧ |val (d64 w6.toNat) + 1 / 6| ≤ 1 / 2 ^ 55 := by
  have := of_decodes (w := w6.toNat) (q := -6004799503160661 / 2 ^ 55) (by decide +kernel)
  exact ⟨this.1, by rw [show val (d64 w6.toNat) = _ from this.2, abs_le]; push_cast; constructor <;> norm_num⟩

private theorem half_ok : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem one_ok : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A product of two numbers with errors. -/
theorem mul_near {a c : Binary64} {A C ea ec BA BC : ℝ} (fa : Fin64 a) (fc : Fin64 c) (ha : |val a - A| ≤ ea) (hc : |val c - C| ≤ ec) (hA : |A| ≤ BA) (hC : |C| ≤ BC)
    (h : (BA + ea) * (BC + ec) ≤ 2 ^ 1000) :
    Fin64 (a * c) ∧ |val (a * c) - A * C| ≤ ea * (BC + ec) + BA * ec + 1 / 2 ^ 53 * ((BA + ea) * (BC + ec)) + 1 / 2 ^ 1000 := by
  have a1 : |val a| ≤ BA + ea := by have := abs_sub_abs_le_abs_sub (val a) A; linarith only [this, ha, hA]
  have c1 : |val c| ≤ BC + ec := by have := abs_sub_abs_le_abs_sub (val c) C; linarith only [this, hc, hC]
  have p : |val a * val c| ≤ (BA + ea) * (BC + ec) := by rw [abs_mul]; exact mul_le_mul a1 c1 (abs_nonneg _) ((abs_nonneg _).trans a1)
  obtain ⟨f, -, e⟩ := op_mul fa fc (p.trans h)
  refine ⟨f, ?_⟩
  have u : |(val a - A) * val c| ≤ ea * (BC + ec) := by rw [abs_mul]; exact mul_le_mul ha c1 (abs_nonneg _) ((abs_nonneg _).trans ha)
  have v : |A * (val c - C)| ≤ BA * ec := by rw [abs_mul]; exact mul_le_mul hA hc (abs_nonneg _) ((abs_nonneg _).trans hA)
  rw [show val (a * c) - A * C = (val (a * c) - val a * val c) + (val a - A) * val c + A * (val c - C) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [e, p, u, v]

/-- `φ²`, `1 + m` and the two sums. -/
theorem tHG_ok {k n x : Binary64} (fk : Fin64 k) (fn : Fin64 n) (fx : Fin64 x) (k0 : 0 ≤ val k) (k1 : val k ≤ 1) (hn : 1024 ≤ |val n|) (hx : |val x| ≤ 1 / 2 ^ 26) :
    (Fin64 (x * x) ∧ |val (x * x) - val x ^ 2| ≤ 1 / 2 ^ 104) ∧
    (Fin64 (tH k x) ∧ |val (tH k x) - (1 + val k ^ 2) * val x ^ 2 / 2| ≤ 1 / 2 ^ 100) ∧
    Fin64 (tG k n x) ∧ |val (tG k n x) - (1 + val k ^ 2 - val k ^ 2 / val n) * val x ^ 2| ≤ 1 / 2 ^ 48 * val x ^ 2 + 1 / 2 ^ 990 := by
  have n0 : 0 < |val n| := lt_of_lt_of_le (by norm_num) hn
  have ak : |val k| ≤ 1 := by rw [abs_of_nonneg k0]; exact k1
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have p2 : val x ^ 2 ≤ 1 / 2 ^ 52 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (by norm_num)
  have q0 := sq_nonneg (val x)
  have m0 := sq_nonneg (val k)
  have m1 : val k ^ 2 ≤ 1 := pow_le_one₀ k0 k1
  -- `m`
  obtain ⟨fm, em⟩ := mul_near (BA := 1) (BC := 1) fk fk (by rw [sub_self, abs_zero]) (by rw [sub_self, abs_zero]) ak ak (by norm_num)
  rw [← sq] at em
  have em : |val (k * k) - val k ^ 2| ≤ 1 / 2 ^ 52 := em.trans (by norm_num)
  -- `φ²`
  have xx : |val x * val x| = val x ^ 2 := by rw [← sq, abs_of_nonneg q0]
  obtain ⟨f2, -, e2⟩ := op_mul fx fx (by rw [xx]; norm_num at p2 big ⊢; linarith only [p2, big])
  rw [xx, ← sq] at e2
  unfold tH tG
  generalize k * k = mh at *
  generalize x * x = x2 at *
  generalize val k ^ 2 = M at *
  generalize val x ^ 2 = Q at *
  have em' := abs_le.1 em
  have mb : |val mh| ≤ 2 := by rw [abs_le]; norm_num at em'; constructor <;> linarith only [em'.1, em'.2, m0, m1]
  have mb' := abs_le.1 mb
  -- `1 + m`
  obtain ⟨f3, -, e3⟩ := op_add one_ok.1 fm (by rw [one_ok.2, abs_le]; constructor <;> linarith only [mb'.1, mb'.2, big])
  rw [one_ok.2] at e3
  have e3 : |val (d64 0x3ff0000000000000 + mh) - (1 + M)| ≤ 3 / 2 ^ 52 := by
    have a : |1 + val mh| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [mb'.1, mb'.2]
    have b := abs_le.1 (e3.trans (add_le_add_left (mul_le_mul_of_nonneg_left a (by positivity)) _))
    rw [abs_le]; norm_num at b em' ⊢; constructor <;> linarith only [b.1, b.2, em'.1, em'.2]
  generalize d64 0x3ff0000000000000 + mh = m1' at *
  -- `m/ν`
  have hq : ∀ y : ℝ, |y| ≤ 2 → |y / val n| ≤ 1 / 512 := fun y h => by
    rw [abs_div, div_le_iff₀ n0]; linarith only [h, hn]
  have fq := div_fin fm fn (abs_pos.1 n0) ((hq _ mb).trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))))
  have eq : |val (mh / n) - M / val n| ≤ 1 / 2 ^ 60 := by
    have a := rerr (val mh / val n)
    rw [← div_val fn fq] at a
    have b := hq _ mb
    have c : |val mh / val n - M / val n| ≤ 1 / 2 ^ 62 := by
      rw [← sub_div, abs_div, div_le_iff₀ n0]; norm_num at em ⊢; linarith only [em, hn]
    have d := abs_sub_le (val (mh / n)) (val mh / val n) (M / val n)
    norm_num at a b c d ⊢; linarith only [a, b, c, d]
  have hQ := hq M (by rw [abs_of_nonneg m0]; linarith only [m1])
  generalize mh / n = q at *
  generalize M / val n = R at *
  have hQ' := abs_le.1 hQ; have eq' := abs_le.1 eq; have e3' := abs_le.1 e3
  -- `1 + m - m/ν`
  obtain ⟨f4, -, e4⟩ := op_sub f3 fq (by rw [abs_le]; norm_num at e3' eq' hQ' big ⊢; constructor <;> linarith only [e3'.1, e3'.2, eq'.1, eq'.2, hQ'.1, hQ'.2, m0, m1])
  have e4 : |val (m1' - q) - (1 + M - R)| ≤ 1 / 2 ^ 49 := by
    have a : |val m1' - val q| ≤ 3 := by rw [abs_le]; norm_num at e3' eq' hQ' ⊢; constructor <;> linarith only [e3'.1, e3'.2, eq'.1, eq'.2, hQ'.1, hQ'.2, m0, m1]
    have b := abs_le.1 (e4.trans (add_le_add_left (mul_le_mul_of_nonneg_left a (by positivity)) _))
    rw [abs_le]; norm_num at b e3' eq' ⊢; constructor <;> linarith only [b.1, b.2, e3'.1, e3'.2, eq'.1, eq'.2]
  have Rb : |1 + M - R| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [hQ'.1, hQ'.2, m0, m1]
  -- `(1 + m)/2`
  obtain ⟨f5, e5⟩ := mul_near (BA := 1) (BC := 2) half_ok.1 f3 (A := 1 / 2) (ea := 0) (by rw [half_ok.2, sub_self, abs_zero]) e3 (by rw [abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> linarith only [m0, m1]) (by norm_num)
  have e5 := e5.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 49)
  have aQ : |Q| ≤ Q := (abs_of_nonneg q0).le
  have cap : ∀ B : ℝ, 0 ≤ B → B ≤ 4 → (B + 1 / 2 ^ 49) * (Q + (1 / 2 ^ 53 * Q + 1 / 2 ^ 1000)) ≤ 2 ^ 1000 := fun B b0 b1 =>
    (mul_le_mul (show _ ≤ (5 : ℝ) by norm_num; linarith only [b1]) (show _ ≤ (1 : ℝ) by norm_num at p2 ⊢; linarith only [p2]) (by positivity) (by norm_num)).trans (by norm_num)
  refine ⟨⟨f2, e2.trans ?_⟩, ?_, ?_⟩
  · norm_num at p2 ⊢; linarith only [p2]
  · obtain ⟨f, e⟩ := mul_near (BA := 1) (BC := Q) f5 f2 e5 e2 (by rw [abs_le]; constructor <;> linarith only [m0, m1]) aQ (cap 1 (by norm_num) (by norm_num))
    refine ⟨f, ?_⟩
    rw [show (1 + M) * Q / 2 = 1 / 2 * (1 + M) * Q by ring]
    refine e.trans ?_
    norm_num at p2 ⊢; linarith only [p2, q0]
  · obtain ⟨f, e⟩ := mul_near (BA := 3) (BC := Q) f4 f2 e4 e2 Rb aQ ((mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans (cap 4 (by norm_num) le_rfl))
    refine ⟨f, e.trans ?_⟩
    norm_num at p2 ⊢; linarith only [p2, q0]

/-- A Fast2Sum, against a real. -/
theorem f2_wp {a c : Binary64} {Y : ℝ} (fa : Fin64 a) (fc : Fin64 c) (Y0 : 1 / 2 ^ q ≤ |Y|) (Y1 : |Y| ≤ 2 ^ q) (hq : q ≤ 800) (h : |val c| ≤ |val a|) (ha : |val a| ≤ 2 ^ 900)
    (hk : k ≤ 2 ^ 47) (e : |val a + val c - Y| ≤ k / 2 ^ 100 * |Y|) : Wp k (9 / 8) q (pF2 a c) Y := by
  obtain ⟨f1, f2, s, l⟩ := wp_f2s fa fc ha h
  refine ⟨f1, f2, .inr Y0, Y1, l.trans ?_, by rw [s]; exact e⟩
  have A : 0 ≤ |Y| := abs_nonneg _
  have t := abs_sub_abs_le_abs_sub (val a + val c) Y
  have r := e.trans (mul_le_mul_of_nonneg_right (wp_capk hk) A)
  have y : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 200 * |Y| := by
    have := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq)).trans Y0
    linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 200 * (1 / 2 ^ 800))]
  norm_num at t r y ⊢; linarith only [t, r, y, A]

/-- **`tV`**, for `V = ν₁X²(1 - Q/3)`. -/
theorem tV_ok (b : Bool) {n1 X x2 : Binary64} {Q : ℝ} (fn : Fin64 n1) (fX : Fin64 X) (f2 : Fin64 x2) (n0 : 1 ≤ |val n1|) (n4 : |val n1| < 4) (X0 : 1 / 2 ^ 30 ≤ val X)
    (X1 : val X ≤ 2 ^ 64) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1 / 2 ^ 52) (h2 : |val x2 - Q| ≤ 1 / 2 ^ 104) :
    Wp (2 ^ 17) (9 / 8) 131 (tV b n1 X x2) (val n1 * val X ^ 2 * (1 - Q / 3)) := by
  have Xp : 0 < val X := lt_of_lt_of_le (by positivity) X0
  have aX := abs_of_pos Xp
  have zz : ∀ j : ℕ, (2 : ℝ) ^ (j : ℤ) = 2 ^ j := fun j => zpow_natCast 2 j
  have lo : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 2 ^ 30 := by norm_num
  have h500 : (2 : ℝ) ^ 64 ≤ 2 ^ (500 : ℤ) := (zz 64).ge.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h400 : (2 : ℝ) ^ 64 ≤ 2 ^ (400 : ℤ) := (zz 64).ge.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨g1, g2, ge⟩ := mulE_exact b fn fX (lo.trans (le_trans (by norm_num) n0)) (n4.le.trans (le_trans (by norm_num) h500)) (lo.trans (by rw [aX]; exact X0))
    (by rw [aX]; exact X1.trans h400)
  have pz : |val n1 * val X| = |val n1| * val X := by rw [abs_mul, aX]
  have p1 : 1 / 2 ^ 30 ≤ |val n1 * val X| := by rw [pz]; exact X0.trans (le_mul_of_one_le_left Xp.le n0)
  have p2 : |val n1 * val X| ≤ 2 ^ 66 := by rw [pz]; exact (mul_le_mul n4.le X1 Xp.le (by norm_num)).trans (by norm_num)
  have A : Wp 0 2 66 (n1 * X, mulE b n1 X (n1 * X)) (val n1 * val X) := by
    refine ⟨g1, g2, .inr (le_trans (by norm_num) p1), p2, ?_, by simp only [ge]; rw [show val (n1 * X) + (val n1 * val X - val (n1 * X)) - val n1 * val X = 0 by ring]; simp⟩
    simp only [ge]
    obtain ⟨-, -, e⟩ := op_mul fn fX (p2.trans (by norm_num))
    rw [abs_sub_comm]; norm_num at p1 e ⊢; linarith only [e, p1]
  have B : Wp 0 0 64 (X, d64 0) (val X) :=
    ⟨fX, z_ok.1, .inr (by rw [aX]; exact le_trans (by norm_num) X0), by rw [aX]; exact X1, by simp only [z_ok.2]; simp, by simp only [z_ok.2]; simp⟩
  have C := A.mul b B (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => absurd h (not_or.2 ⟨abs_pos.1 (lt_of_lt_of_le (by positivity) p1), Xp.ne'⟩))
  rw [show val n1 * val X * val X = val n1 * val X ^ 2 by ring] at C
  unfold tV
  simp only
  generalize pMul b (n1 * X, mulE b n1 X (n1 * X)) (X, d64 0) = P at *
  have T0 : val n1 * val X ^ 2 ≠ 0 := mul_ne_zero (abs_pos.1 (by linarith only [n0])) (pow_pos Xp 2).ne'
  have lo := C.lo.resolve_left T0
  have hi := C.hi
  obtain ⟨s1, s2⟩ := C.head_size (by norm_num) (by norm_num)
  have ln := C.ln
  have er := C.err
  generalize val n1 * val X ^ 2 = T at *
  have T1 : 0 < |T| := abs_pos.2 T0
  -- the correction
  have big : (2 : ℝ) ^ 130 * 4 ≤ 2 ^ 1000 := by norm_num
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * |T| := by norm_num at lo ⊢; linarith only [lo]
  have hh := C.head (by norm_num)
  obtain ⟨u1, u2⟩ := mul_near (BA := |T|) (BC := 1 / 2 ^ 52) C.fh f2 hh h2 le_rfl (by rwa [abs_of_nonneg Q0]) (by norm_num at hi ⊢; linarith only [hi])
  have u2 := u2.trans (show _ ≤ 1 / 2 ^ 102 * |T| by norm_num at t0 ⊢; linarith only [t0, T1])
  obtain ⟨w1, w2⟩ := w3_ok
  obtain ⟨v1, v2⟩ := mul_near (A := T * Q) (BA := 1 / 2 ^ 52 * |T|) (BC := 1 / 3) u1 w1 u2 w2 (by rw [abs_mul, abs_of_nonneg Q0, mul_comm]; exact mul_le_mul_of_nonneg_right Q1 T1.le)
    (by rw [abs_of_pos (by norm_num)]) (by norm_num at hi ⊢; linarith only [hi])
  have v2 := v2.trans (show _ ≤ 1 / 2 ^ 102 * |T| by norm_num at t0 ⊢; linarith only [t0, T1])
  generalize P.1 * x2 * d64 w3.toNat = c at *
  have TQ : |T * Q * (1 / 3)| ≤ 1 / 2 ^ 53 * |T| := by
    rw [abs_mul, abs_mul, abs_of_nonneg Q0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have := mul_le_mul_of_nonneg_left Q1 T1.le
    norm_num at this ⊢; linarith only [this, T1]
  have cb : |val c| ≤ 2 / 2 ^ 53 * |T| := by
    have := abs_sub_abs_le_abs_sub (val c) (T * Q * (1 / 3)); norm_num at this v2 TQ ⊢; linarith only [this, v2, TQ, T1]
  have sb := (abs_sub (val P.2) (val c)).trans (add_le_add ln cb)
  obtain ⟨y1, -, y2⟩ := op_sub C.fl v1 (sb.trans (by norm_num at hi ⊢; linarith only [hi]))
  have y3 : |val (P.2 - c)| ≤ 1 / 2 ^ 50 * |T| := by
    have := abs_sub_abs_le_abs_sub (val (P.2 - c)) (val P.2 - val c); norm_num at this y2 sb t0 ⊢; linarith only [this, y2, sb, t0, T1]
  have q9 : 9 / 10 ≤ 1 - Q / 3 := by norm_num at Q1; linarith only [Q1]
  have aY : |T * (1 - Q / 3)| = |T| * (1 - Q / 3) := by rw [abs_mul, abs_of_nonneg (by linarith only [q9] : 0 ≤ 1 - Q / 3)]
  have aY1 : 9 / 10 * |T| ≤ |T * (1 - Q / 3)| := by rw [aY]; have := mul_le_mul_of_nonneg_left q9 T1.le; linarith only [this]
  refine f2_wp C.fh y1 (le_trans ?_ aY1) ?_ (by norm_num) ?_ (s1.trans (by norm_num at hi ⊢; linarith only [hi])) (by norm_num) ?_
  · norm_num at lo ⊢; linarith only [lo]
  · rw [aY]; have := mul_le_mul_of_nonneg_left (show 1 - Q / 3 ≤ 1 by linarith only [Q0]) T1.le; norm_num at hi ⊢; linarith only [this, hi]
  · norm_num at y3 s2 ⊢; linarith only [y3, s2, T1]
  · have g : |val P.1 + val (P.2 - c) - T * (1 - Q / 3)| ≤ |val P.1 + val P.2 - T| + |val c - T * Q * (1 / 3)| + |val (P.2 - c) - (val P.2 - val c)| := by
      rw [show val P.1 + val (P.2 - c) - T * (1 - Q / 3) = (val P.1 + val P.2 - T) + -(val c - T * Q * (1 / 3)) + (val (P.2 - c) - (val P.2 - val c)) by ring]
      refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _); rw [abs_neg]
    refine g.trans ((add_le_add (add_le_add er v2) (y2.trans (add_le_add_left (mul_le_mul_of_nonneg_left sb (by positivity)) _))).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left aY1 (by positivity))
    norm_num at t0 ⊢; linarith only [t0, T1]

/-- **`tK`.** `V` and what is taken from it. -/
theorem tK_ok {V : Pair} {g : Binary64} {T G : ℝ} {kv : ℝ} (hV : Wp kv 2 132 V T) (T0 : T ≠ 0) (hk : kv ≤ 2 ^ 22) (fg : Fin64 g) (eg : |val g - G| ≤ 9 / 8 / 2 ^ 58 * |T|)
    (hG : |G| ≤ 1 / 2 ^ 8 * |T|) : Wp (2 ^ 43) (9 / 8) 133 (tK V g) (T - G) := by
  have lo := hV.lo.resolve_left T0
  have hi := hV.hi
  have T1 := abs_pos.2 T0
  obtain ⟨s1, s2⟩ := hV.head_size (hk.trans (by norm_num)) (by norm_num)
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * |T| := by norm_num at lo ⊢; linarith only [lo]
  have big : (2 : ℝ) ^ 132 * 4 ≤ 2 ^ 1000 := by norm_num
  have gb : |val g| ≤ (1 / 2 ^ 8 + 9 / 8 / 2 ^ 58) * |T| := by have := abs_sub_abs_le_abs_sub (val g) G; linarith only [this, eg, hG]
  have sb := (abs_sub (val V.2) (val g)).trans (add_le_add hV.ln gb)
  obtain ⟨f, -, e⟩ := op_sub hV.fl fg (sb.trans (by norm_num at hi big ⊢; linarith only [hi, big]))
  have cb : |val (V.2 - g)| ≤ 1 / 2 ^ 6 * |T| := by
    have := abs_sub_abs_le_abs_sub (val (V.2 - g)) (val V.2 - val g); norm_num at this e sb t0 ⊢; linarith only [this, e, sb, t0, T1]
  have a1 := abs_sub_abs_le_abs_sub T G
  have a2 := abs_sub T G
  refine f2_wp hV.fh f (le_trans ?_ (show 9 / 10 * |T| ≤ _ by linarith only [a1, hG, T1])) (a2.trans ?_) (by norm_num) ?_ (s1.trans (by norm_num at hi ⊢; linarith only [hi])) (by norm_num) ?_
  · norm_num at lo ⊢; linarith only [lo]
  · norm_num at hi ⊢; linarith only [hi, hG, T1]
  · norm_num at cb s2 ⊢; linarith only [cb, s2, T1]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (1 - 1 / 2 ^ 8) * |T| ≤ _ by linarith only [a1, hG]) (by positivity))
    have er := hV.err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (by positivity)) T1.le)
    have g' : |val V.1 + val (V.2 - g) - (T - G)| ≤ |val V.1 + val V.2 - T| + |val g - G| + |val (V.2 - g) - (val V.2 - val g)| := by
      rw [show val V.1 + val (V.2 - g) - (T - G) = (val V.1 + val V.2 - T) + -(val g - G) + (val (V.2 - g) - (val V.2 - val g)) by ring]
      refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _); rw [abs_neg]
    refine g'.trans ((add_le_add (add_le_add er eg) (e.trans (add_le_add_left (mul_le_mul_of_nonneg_left sb (by positivity)) _))).trans ?_)
    norm_num at t0 ⊢; linarith only [t0, T1]

/-- **`tY`.** -/
theorem tY_ok (b s : Bool) {K : Pair} {R : ℝ} (hK : Wp (2 ^ 43) (9 / 8) q K R) (hq : q ≤ 470) (h : if s then 0 < R else R < 0) :
    Wp (2 ^ 42 + 2 ^ 15) (9 / 8) q (tY b s K) √|R| := by
  unfold tY
  have a : Wp (2 ^ 43) (9 / 8) q (if s then K else pNeg K) |R| ∧ 0 < |R| := by
    cases s
    · simp only [Bool.false_eq_true, ite_false] at h ⊢
      rw [abs_of_neg h]; exact ⟨hK.neg, neg_pos.2 h⟩
    · simp only [ite_true] at h ⊢
      rw [abs_of_pos h]; exact ⟨hK, h⟩
  exact ((a.1.sqrt b a.2 (by norm_num) (by norm_num) hq).nrm (by norm_num) (by norm_num) (by omega)).mono (by norm_num) le_rfl le_rfl

/-- **`tD`.** -/
theorem tD_ok {h : Binary64} {H E : ℝ} (fh : Fin64 h) (eh : |val h - H| ≤ 1 / 2 ^ 100) (eE : |E - (1 - H)| ≤ 1 / 2 ^ 101) (H0 : 0 ≤ H) (H1 : H ≤ 1 / 2 ^ 51) :
    Wp 2 (9 / 8) 1 (tD h) E := by
  have a := abs_le.1 eh; have c := abs_le.1 eE
  have E0 : 99 / 100 ≤ E := by norm_num at c H1; linarith only [c.1, H1]
  have aE := abs_of_pos (show 0 < E by linarith only [E0])
  refine f2_wp one_ok.1 (neg_fin fh) (by rw [aE]; norm_num; linarith only [E0]) (by rw [aE]; norm_num at c ⊢; linarith only [c.2, H0]) (by norm_num) ?_ (by rw [one_ok.2]; norm_num) (by norm_num) ?_
  · rw [val_neg fh, abs_neg, one_ok.2, abs_one, abs_le]; norm_num at a H1; constructor <;> linarith only [a.1, a.2, H0, H1]
  · rw [val_neg fh, one_ok.2, aE, abs_le]; norm_num at a c ⊢; constructor <;> linarith only [a.1, a.2, c.1, c.2, E0]

/-- **`tO`.** -/
theorem tO_ok (b : Bool) {t Y : Pair} {X x2 : Binary64} {T R Q kt : ℝ} {nt ny : ℕ} (ht : Wp kt 5 nt t T) (hY : Wp (2 ^ 42 + 2 ^ 15) (9 / 8) ny Y R) (T0 : T ≠ 0) (R0 : R ≠ 0)
    (hkt : kt ≤ 2 ^ 46) (hn : nt + ny ≤ 470) (fX : Fin64 X) (f2 : Fin64 x2) (X0 : 1 / 2 ^ 30 ≤ val X) (X1 : val X ≤ 2 ^ 64) (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1 / 2 ^ 52)
    (h2 : |val x2 - Q| ≤ 1 / 2 ^ 104) : Wp (kt + 2 ^ 42 + 2 ^ 19) (9 / 8) (nt + ny + 65) (tO b t Y X x2) (T / R * (val X * (1 - Q / 6))) := by
  have Xp : 0 < val X := lt_of_lt_of_le (by positivity) X0
  have aX := abs_of_pos Xp
  obtain ⟨u1, u2⟩ := mul_near (BA := val X) (BC := 1 / 2 ^ 52) (ea := 0) fX f2 (by rw [sub_self, abs_zero]) h2 aX.le (by rwa [abs_of_nonneg Q0]) (by norm_num at X1 ⊢; linarith only [X1])
  have u2 := u2.trans (show _ ≤ 1 / 2 ^ 103 * val X by norm_num at X0 ⊢; linarith only [X0])
  obtain ⟨w1, w2⟩ := w6_ok
  obtain ⟨v1, v2⟩ := mul_near (A := val X * Q) (BA := 1 / 2 ^ 52 * val X) (C := -(1 / 6)) (BC := 1 / 6) (ec := 1 / 2 ^ 55) u1 w1 u2 (by rw [sub_neg_eq_add]; exact w2)
    (by rw [abs_of_nonneg (by positivity), mul_comm]; exact mul_le_mul_of_nonneg_right Q1 Xp.le) (by rw [abs_neg, abs_of_pos (by norm_num)]) (by norm_num at X1 ⊢; linarith only [X1])
  have v2 := v2.trans (show _ ≤ 1 / 2 ^ 103 * val X by norm_num at X0 ⊢; linarith only [X0])
  have q9 : 9 / 10 ≤ 1 - Q / 6 := by norm_num at Q1; linarith only [Q1]
  have Z0 : 0 < val X * (1 - Q / 6) := mul_pos Xp (by linarith only [q9])
  have Zl := mul_le_mul_of_nonneg_left q9 Xp.le
  have Zh := mul_le_mul_of_nonneg_left (show 1 - Q / 6 ≤ 1 by linarith only [Q0]) Xp.le
  have XQ := mul_le_mul_of_nonneg_left Q1 Xp.le
  have XQ0 := mul_nonneg Xp.le Q0
  have B : Wp 1 1 65 (X, X * x2 * d64 w6.toNat) (val X * (1 - Q / 6)) := by
    refine ⟨fX, v1, .inr ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos Z0]; norm_num at X0 ⊢; linarith only [X0, Zl]
    · rw [abs_of_pos Z0]; norm_num at X1 ⊢; linarith only [X1, Zh]
    · rw [abs_of_pos Z0]
      have := abs_le.1 v2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left Zl (by positivity))
      rw [abs_le]; norm_num at this XQ ⊢; constructor <;> linarith only [this.1, this.2, XQ, XQ0, Xp]
    · rw [abs_of_pos Z0]
      have := abs_le.1 v2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left Zl (by positivity))
      rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2, Xp]
  have A := ht.div b hY (hkt.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hn T0 R0
  exact ((A.rmul b B (by norm_num at hkt ⊢; linarith only [hkt]) (by norm_num) (by norm_num) (by norm_num) hn (by norm_num) (by omega)
    (fun h => absurd h (not_or.2 ⟨div_ne_zero T0 R0, Z0.ne'⟩))).nrm (by norm_num at hkt ⊢; linarith only [hkt]) (by norm_num) (by omega)).mono
      (by norm_num; linarith only) le_rfl le_rfl

/-- `|1 - V|`, at least about `2^-70`. -/
def tW (V : Pair) : Pair :=
  if V.1 < d64 0x3fe0000000000000 then pAd2 (d64 0x3ff0000000000000, d64 0) (pNeg V)
  else if d64 0x4000000000000000 < V.1 then pAd2 V (pNeg (d64 0x3ff0000000000000, d64 0))
  else
    let z := t2s (V.1 - d64 0x3ff0000000000000) V.2
    let z' := if z.1 < d64 0 then pNeg z else z
    if z'.1 < d64 0x3b90000000000000 then (d64 0x3b90000000000000, d64 0) else z'

/-- **`tW`.** -/
theorem tW_ok {V : Pair} {T : ℝ} (hV : Wp (2 ^ 22) 2 132 V T) (T0 : 0 < T) :
    ∃ w, 1 / 2 ^ 71 ≤ w ∧ Wp (2 ^ 24) (9 / 8) 133 (tW V) w ∧ abs (w - |1 - T|) ≤ 1 / 2 ^ 69 := by
  have aT := abs_of_pos T0
  have hh := abs_le.1 (hV.head' (by norm_num) (by norm_num))
  have ln := hV.ln
  have er := hV.err
  have hi := hV.hi
  rw [aT] at hh ln er hi
  have one : Wp 0 0 0 (d64 0x3ff0000000000000, d64 0) 1 :=
    ⟨one_ok.1, z_ok.1, .inr (by norm_num), by norm_num, by simp only [z_ok.2]; norm_num, by simp only [z_ok.2, one_ok.2]; norm_num⟩
  have h2 : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 := by
    have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hc : Fin64 (d64 0x3b90000000000000) ∧ val (d64 0x3b90000000000000) = 1 / 2 ^ 70 := by
    have := of_decodes (w := 0x3b90000000000000) (q := 1 / 2 ^ 70) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold tW
  by_cases c1 : V.1 < d64 0x3fe0000000000000
  · rw [ite_eq_left c1]
    rw [lt_iff hV.fh half_ok.1, half_ok.2] at c1
    have T1 : T ≤ 51 / 100 := by norm_num at hh; linarith only [hh.1, c1, T0]
    have S0 : 0 < 1 - T := by linarith only [T1]
    have n := hV.neg
    refine ⟨1 - T, by norm_num; linarith only [T1], ?_, by rw [abs_of_pos S0, sub_self, abs_zero]; positivity⟩
    refine (CompEllint3.F64.add_any (X := 1) (Y := -T) (S := 1 - T) (e₁ := 0) (e₂ := 2 ^ 23) (n := 133) one.fh one.fl n.fh n.fl S0 (by norm_num; linarith only [T1]) (by norm_num; linarith only [T0]) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by ring)
      (by norm_num)).mono (by norm_num) le_rfl le_rfl
    · simp only [one_ok.2, abs_one]; linarith only [T1]
    · rw [show (pNeg V).1 = -V.1 from rfl, val_neg hV.fh, abs_neg, abs_le]; norm_num at hh; constructor <;> linarith only [hh.1, hh.2, T1, T0]
    · simp only [z_ok.2, abs_zero]; positivity
    · rw [show (pNeg V).2 = -V.2 from rfl, val_neg hV.fl, abs_neg]; norm_num at ln ⊢; linarith only [ln, T1]
    · simp only [z_ok.2, one_ok.2]; norm_num
    · have := n.err; rw [abs_neg, aT] at this; norm_num at this ⊢; linarith only [this, T1]
  rw [ite_eq_right c1]
  rw [lt_iff hV.fh half_ok.1, half_ok.2] at c1
  have c1 := not_lt.1 c1
  by_cases c2 : d64 0x4000000000000000 < V.1
  · rw [ite_eq_left c2]
    rw [lt_iff h2.1 hV.fh, h2.2] at c2
    have T1 : 199 / 100 ≤ T := by norm_num at hh; linarith only [hh.2, c2, T0]
    have S0 : 0 < T - 1 := by linarith only [T1]
    have n := one.neg
    refine ⟨T - 1, by norm_num; linarith only [T1], ?_, by rw [abs_sub_comm 1 T, abs_of_pos S0, sub_self, abs_zero]; positivity⟩
    refine (CompEllint3.F64.add_any (X := T) (Y := -1) (S := T - 1) (e₁ := 2 ^ 22 * 3) (e₂ := 0) (n := 133) hV.fh hV.fl n.fh n.fl S0 (by norm_num; linarith only [T1]) (by norm_num at hi ⊢; linarith only [hi]) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by ring)
      (by norm_num)).mono (by norm_num) le_rfl le_rfl
    · rw [abs_le]; norm_num at hh; constructor <;> linarith only [hh.1, hh.2, T1, T0]
    · simp only [pNeg, val_neg one_ok.1, one_ok.2]; norm_num; linarith only [T1]
    · norm_num at ln ⊢; linarith only [ln, T1]
    · simp only [pNeg, val_neg z_ok.1, z_ok.2, neg_zero, abs_zero]; positivity
    · norm_num at er ⊢; linarith only [er, T1]
    · simp only [pNeg, val_neg one_ok.1, one_ok.2, val_neg z_ok.1, z_ok.2]; norm_num
  rw [ite_eq_right c2]
  rw [lt_iff h2.1 hV.fh, h2.2] at c2
  have c2 := not_lt.1 c2
  clear hi one
  have T3 : T ≤ 3 := by norm_num at hh; linarith only [hh.1, c2, T0]
  obtain ⟨g1, g2⟩ := sub_sterb hV.fh one_ok.1 (by rw [one_ok.2]; linarith only [c2]) (by rw [one_ok.2]; linarith only [c1]) (c2.trans (by norm_num))
  rw [one_ok.2] at g2
  have a1 : |val (V.1 - d64 0x3ff0000000000000)| ≤ 1 := by rw [g2, abs_le]; constructor <;> linarith only [c1, c2]
  have a2 : |val V.2| ≤ 1 := by norm_num at ln ⊢; linarith only [ln, T3]
  obtain ⟨u1, u2, u3, u4⟩ := t2s_spec g1 hV.fl (a1.trans (by norm_num)) (a2.trans (by norm_num))
  have r := rerr (val (V.1 - d64 0x3ff0000000000000) + val V.2)
  rw [← u3] at r
  simp only
  generalize t2s (V.1 - d64 0x3ff0000000000000) V.2 = z at *
  generalize val (V.1 - d64 0x3ff0000000000000) = y1 at *
  have eZ : y1 + val V.2 = val z.1 + val z.2 := by linarith only [u4]
  rw [eZ] at r
  have ez : |val z.1 + val z.2 - (T - 1)| ≤ 1 / 2 ^ 76 := by
    rw [show val z.1 + val z.2 - (T - 1) = val V.1 + val V.2 - T by linarith only [eZ, g2]]
    norm_num at er ⊢; linarith only [er, T3]
  have s2 : |val z.2| ≤ 1 / 2 ^ 53 * |val z.1 + val z.2| + 1 / 2 ^ 1000 := by
    rw [show val z.1 - (val z.1 + val z.2) = -val z.2 by ring, abs_neg] at r; exact r
  -- the sign
  obtain ⟨y, hy, f1, f2, y0, ye, y2⟩ : ∃ y : Pair, y = (if z.1 < d64 0 then pNeg z else z) ∧ Fin64 y.1 ∧ Fin64 y.2 ∧ 0 ≤ val y.1 ∧
      |val y.1 + val y.2| = |val z.1 + val z.2| ∧ |val y.2| = |val z.2| := by
    refine ⟨_, rfl, ?_⟩
    by_cases c : z.1 < d64 0
    · rw [ite_eq_left c]
      rw [lt_iff u1 z_ok.1, z_ok.2] at c
      simp only [pNeg]
      refine ⟨neg_fin u1, neg_fin u2, by rw [val_neg u1]; linarith only [c], ?_, by rw [val_neg u2, abs_neg]⟩
      rw [val_neg u1, val_neg u2, ← neg_add, abs_neg]
    · rw [ite_eq_right c]
      rw [lt_iff u1 z_ok.1, z_ok.2] at c
      exact ⟨u1, u2, not_lt.1 c, rfl, rfl⟩
  rw [← hy]
  rw [← ye, ← y2] at s2
  have d : |(|val y.1 + val y.2| - |1 - T|)| ≤ 1 / 2 ^ 76 := by
    rw [ye, abs_sub_comm 1 T]; exact (abs_abs_sub_abs_le_abs_sub _ _).trans ez
  clear hy ye y2 ez
  have lo := abs_sub_abs_le_abs_sub (val y.1) (-val y.2)
  have up := abs_add_le (val y.1) (val y.2)
  rw [sub_neg_eq_add, abs_neg, abs_of_nonneg y0] at lo
  rw [abs_of_nonneg y0] at up
  have dd := abs_le.1 d
  by_cases c : y.1 < d64 0x3b90000000000000
  · rw [ite_eq_left c]
    rw [lt_iff f1 hc.1, hc.2] at c
    refine ⟨1 / 2 ^ 70, by norm_num, ⟨hc.1, z_ok.1, .inr ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [abs_of_pos (by positivity)]; norm_num
    · rw [abs_of_pos (by positivity)]; norm_num
    · simp only [z_ok.2, abs_zero]; positivity
    · simp only [z_ok.2, hc.2]; norm_num
    · have := abs_nonneg (1 - T)
      rw [abs_le]; norm_num at dd s2 c ⊢; constructor <;> linarith only [dd.1, dd.2, s2, c, up, this]
  · rw [ite_eq_right c]
    rw [lt_iff f1 hc.1, hc.2] at c
    have c := not_lt.1 c
    have w1 : 1 / 2 ^ 71 ≤ |val y.1 + val y.2| := by norm_num at s2 c ⊢; linarith only [s2, c, lo]
    have ab : |val y.1 + val y.2| = val y.1 + val y.2 := abs_of_nonneg (by
      have h1 : |val y.2| ≤ val y.1 := by norm_num at s2 c ⊢; linarith only [s2, up, c]
      linarith only [(abs_le.1 h1).1])
    refine ⟨|val y.1 + val y.2|, w1, ⟨f1, f2, .inr ?_, ?_, ?_, ?_⟩, d.trans (by norm_num)⟩
    · rw [abs_abs]; exact le_trans (by norm_num) w1
    · rw [abs_abs]
      have : |1 - T| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [T0, T3]
      norm_num at dd ⊢; linarith only [dd.2, this]
    · rw [abs_abs]; norm_num at s2 w1 ⊢; linarith only [s2, w1]
    · rw [ab, sub_self, abs_zero]; positivity

end Mathri.Special.Ellint3.F64
