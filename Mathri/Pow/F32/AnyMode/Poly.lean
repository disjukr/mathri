/-
The polynomial of `log2` in any rounding mode `m` (`Mathri.Pow.F32.AnyMode.Log`):

    g = fma(w², Q(w), fma(w, C1, kt)),  |g - L| ≤ 200·2^-53·|L|   (`gM_spec`)

or, for `nf`, a product and a sum for each `fma`.
-/
module

public import Mathri.Pow.F32.FastRed
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.F64 Mathri.Pow.F32.Fast FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a·b + c` in the mode `m`, without FMA for `nf`. -/
def maM (nf : Bool) (m : Mode) (a b c : Binary64) : Binary64 := match nf with
  | false => fma64M m a b c
  | true => add64M m (mul64M m a b) c

/-- The inner polynomial in the mode `m`. -/
def qM (nf : Bool) (m : Mode) (w w2 : Binary64) : Binary64 := match nf with
  | false => fma64M m w2 (fma64M m w (d64 wC5) (d64 wC4)) (fma64M m w (d64 wC3) (d64 wC2))
  | true => add64M m (mul64M m w2 (add64M m (mul64M m w (d64 wC5)) (d64 wC4)))
      (add64M m (mul64M m w (d64 wC3)) (d64 wC2))

/-- `g ≈ log2 x` in the mode `m`. -/
def gM (nf : Bool) (m : Mode) (w kt : Binary64) : Binary64 :=
  maM nf m (mul64M m w w) (qM nf m w (mul64M m w w)) (maM nf m w (d64 wC1) kt)

theorem qM_nearest (nf : Bool) (w : Binary64) :
    qM nf .nearest w (mul64M .nearest w w) = (FRed.tC nf).Q w (w * w) := by
  cases nf <;> rfl

/-! ## Errors in any mode -/

theorem eta_small : (η : ℝ) ≤ 1 / 2 ^ 900 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem two_ops {r m d s p v e : ℝ} (u0 : 0 ≤ v) (e0 : 0 ≤ e) (hu : v ≤ 1 / 2 ^ 50)
    (p0 : 0 ≤ p) (t : r ≤ m + d)
    (h : m ≤ 2 * v * (s + (2 * v * p + 2 * e)) + 2 * e) (hd : d ≤ 2 * v * p + 2 * e) :
    r ≤ 2 * v * s + 3 * v * p + 6 * e := by
  have up := mul_nonneg u0 p0
  have a : v * (v * p) ≤ 1 / 2 ^ 50 * (v * p) := mul_le_mul_of_nonneg_right hu up
  have b : v * e ≤ 1 / 2 ^ 50 * e := mul_le_mul_of_nonneg_right hu e0
  linarith only [t, h, hd, a, b, up, e0]

/-- One `fma`, or one product and one sum, in the mode `m`. -/
theorem maM_spec (nf : Bool) (m : Mode) {a b c : Binary64} {A B C : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (h : A * B + C ≤
      2 ^ 60) :
    Fin64 (maM nf m a b c) ∧ |val (maM nf m a b c) - (val a * val b + val c)| ≤
      2 * u * |val a * val b + val c| + 3 * u * |val a * val b| + 6 * η := by
  have p0 := abs_nonneg (val a * val b)
  have s0 := abs_nonneg (val a * val b + val c)
  have u0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have e0 : (0 : ℝ) ≤ η := by unfold η; positivity
  have hu : (u : ℝ) ≤ 1 / 2 ^ 50 := by norm_num [u]
  have up := mul_nonneg u0 p0
  have A0 : 0 ≤ A := (abs_nonneg _).trans hA
  have C0 : 0 ≤ C := (abs_nonneg _).trans hC
  have AB : 0 ≤ A * B := mul_nonneg A0 ((abs_nonneg _).trans hB)
  cases nf
  · obtain ⟨f, e, -⟩ := rm_fma m fa fb fc hA hB hC (h.trans (by norm_num))
    exact ⟨f, e.trans (by linarith only [up, e0])⟩
  · obtain ⟨fp, ep, bp⟩ := rm_mul m fa fb hA hB (show A * B ≤ (2 : ℝ) ^ 64 by
      linarith only [h, C0, (by norm_num : (2 : ℝ) ^ 60 ≤ 2 ^ 64)])
    obtain ⟨f, e, -⟩ := rm_add m fp fc bp hC (by linarith only [h, AB, C0] : _ ≤ (2 : ℝ) ^ 64)
    refine ⟨f, ?_⟩
    change |val (add64M m (mul64M m a b) c) - _| ≤ _
    change |val (mul64M m a b) - _| ≤ _ at ep
    change |val (add64M m (mul64M m a b) c) - (val (mul64M m a b) + val c)| ≤
      2 * u * |val (mul64M m a b) + val c| + 2 * η at e
    have t := abs_sub_le (val (add64M m (mul64M m a b) c)) (val (mul64M m a b) + val c)
      (val a * val b + val c)
    rw [add_sub_add_right_eq_sub] at t
    have s := abs_add_le (val a * val b + val c) (val (mul64M m a b) - val a * val b)
    rw [show val a * val b + val c + (val (mul64M m a b) - val a * val b) =
      val (mul64M m a b) + val c by ring] at s
    have s' := mul_le_mul_of_nonneg_left (s.trans (add_le_add le_rfl ep)) (by
      linarith only [u0] : (0 : ℝ) ≤ 2 * u)
    have uu : u * (u * |val a * val b|) ≤ 1 / 2 ^ 50 * (u * |val a * val b|) :=
      mul_le_mul_of_nonneg_right hu up
    have ue : u * η ≤ 1 / 2 ^ 50 * η := mul_le_mul_of_nonneg_right hu e0
    exact two_ops u0 e0 hu p0 t (e.trans (add_le_add s' le_rfl)) ep

/-- The exact inner polynomial. -/
noncomputable def qR (w : ℝ) : ℝ :=
  (-6497320848403259 / 9007199254740992 + w * (8663094464479187 / 18014398509481984)) +
    w ^ 2 * (-3248701200132921 / 9007199254740992 + w * (5197926580339579 / 18014398509481984))

theorem dec {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := of_decodes h

/-- One step `w·c1 + c0` of the polynomial. -/
private theorem step (nf : Bool) (m : Mode) {w c1 c0 : Binary64} (fw : Fin64 w) (f1 : Fin64 c1)
    (f0 : Fin64 c0) (hw : |val w| ≤ 1 / 256) (h1 : |val c1| ≤ 1 / 2) (h0 : |val c0| ≤ 73 / 100) :
    Fin64 (maM nf m w c1 c0) ∧ |val (maM nf m w c1 c0) - (val w * val c1 + val c0)| ≤ 1 / 2 ^ 51 ∧
      |val (maM nf m w c1 c0)| ≤ 74 / 100 := by
  obtain ⟨f, e⟩ := maM_spec nf m fw f1 f0 hw h1 h0 (by norm_num)
  have p : |val w * val c1| ≤ 1 / 512 := by
    rw [abs_mul]; exact (mul_le_mul hw h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have s := (abs_add_le (val w * val c1) (val c0)).trans (add_le_add p h0)
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e' : |val (maM nf m w c1 c0) - (val w * val c1 + val c0)| ≤ 1 / 2 ^ 51 := by
    rw [hu] at e
    linarith only [e, p, s, eta_small]
  refine ⟨f, e', ?_⟩
  have := abs_le_of_sub e'
  linarith only [this, s]

/-- The inner polynomial in any mode. -/
theorem qM_spec (nf : Bool) (m : Mode) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 256) :
    Fin64 (qM nf m w (mul64M m w w)) ∧ |val (qM nf m w (mul64M m w w)) - qR (val w)| ≤ 1 / 2 ^ 49 ∧
      |val (qM nf m w (mul64M m w w))| ≤ 76 / 100 := by
  obtain ⟨f2, v2⟩ := dec (w := wC2) (q := -6497320848403259 / 9007199254740992) (by decide +kernel)
  obtain ⟨f3, v3⟩ := dec (w := wC3) (q := 8663094464479187 / 18014398509481984) (by decide +kernel)
  obtain ⟨f4, v4⟩ := dec (w := wC4) (q := -3248701200132921 / 9007199254740992) (by decide +kernel)
  obtain ⟨f5, v5⟩ := dec (w := wC5) (q := 5197926580339579 / 18014398509481984) (by decide +kernel)
  push_cast at v2 v3 v4 v5
  obtain ⟨fa, ea, ba⟩ := step nf m fw f5 f4 hw (by rw [v5, abs_le]; constructor <;> norm_num)
    (by rw [v4, abs_le]; constructor <;> norm_num)
  obtain ⟨fb, eb, bb⟩ := step nf m fw f3 f2 hw (by rw [v3, abs_le]; constructor <;> norm_num)
    (by rw [v2, abs_le]; constructor <;> norm_num)
  obtain ⟨fs, es, bs⟩ := rm_mul m fw fw hw hw (by norm_num)
  change Fin64 (mul64M m w w) at fs
  change |val (mul64M m w w) - val w * val w| ≤ 2 * u * |val w * val w| + 2 * η at es
  change |val (mul64M m w w)| ≤ 2 * (1 / 256 * (1 / 256)) + 1 at bs
  have w2 : |val w * val w| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul hw hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have es' : |val (mul64M m w w) - val w * val w| ≤ 1 / 2 ^ 67 := by
    rw [hu] at es; linarith only [es, w2, eta_small]
  have bs' : |val (mul64M m w w)| ≤ 1 / 65535 := by
    have := abs_le_of_sub es'; linarith only [this, w2]
  have e : qM nf m w (mul64M m w w) =
      maM nf m (mul64M m w w) (maM nf m w (d64 wC5) (d64 wC4)) (maM nf m w (d64 wC3) (d64 wC2)) :=
        by
    cases nf <;> rfl
  rw [e]
  generalize mul64M m w w = s at *
  generalize maM nf m w (d64 wC5) (d64 wC4) = a at *
  generalize maM nf m w (d64 wC3) (d64 wC2) = b at *
  obtain ⟨f, eq⟩ := maM_spec nf m fs fa fb bs' ba bb (by norm_num)
  have p : |val s * val a| ≤ 1 / 80000 := by
    rw [abs_mul]; exact (mul_le_mul bs' ba (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have sb := (abs_add_le (val s * val a) (val b)).trans (add_le_add p bb)
  have q1 : |val (maM nf m s a b) - (val s * val a + val b)| ≤ 1 / 2 ^ 51 := by
    rw [hu] at eq; linarith only [eq, p, sb, eta_small]
  have aa : |val w * val (d64 wC5) + val (d64 wC4)| ≤ 37 / 100 := by
    rw [v5, v4, abs_le]
    obtain ⟨l, r⟩ := abs_le.1 hw
    constructor <;> linarith only [l, r]
  have q2 : |(val s - val w * val w) * val a| ≤ 1 / 2 ^ 67 := by
    rw [abs_mul]
    exact (mul_le_mul es' ba (abs_nonneg _) (by positivity)).trans (by norm_num)
  have q3 : |val w * val w * (val a - (val w * val (d64 wC5) + val (d64 wC4)))| ≤ 1 / 2 ^ 67 := by
    rw [abs_mul]
    exact (mul_le_mul w2 ea (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ex : qR (val w) = val w * val w * (val w * val (d64 wC5) + val (d64 wC4)) +
      (val w * val (d64 wC3) + val (d64 wC2)) := by
    unfold qR; rw [v2, v3, v4, v5]; ring
  have q4 : |val (maM nf m s a b) - qR (val w)| ≤ 1 / 2 ^ 49 := by
    have t1 := abs_add_le (val (maM nf m s a b) - (val s * val a + val b))
      ((val s - val w * val w) * val a)
    have t2 := abs_add_le (val (maM nf m s a b) - (val s * val a + val b) +
      (val s - val w * val w) * val a)
      (val w * val w * (val a - (val w * val (d64 wC5) + val (d64 wC4))))
    have t3 := abs_add_le (val (maM nf m s a b) - (val s * val a + val b) +
      (val s - val w * val w) * val a +
      val w * val w * (val a - (val w * val (d64 wC5) + val (d64 wC4))))
      (val b - (val w * val (d64 wC3) + val (d64 wC2)))
    rw [ex]
    rw [show val (maM nf m s a b) - (val s * val a + val b) + (val s - val w * val w) * val a +
      val w * val w * (val a - (val w * val (d64 wC5) + val (d64 wC4))) +
      (val b - (val w * val (d64 wC3) + val (d64 wC2))) =
      val (maM nf m s a b) - (val w * val w * (val w * val (d64 wC5) + val (d64 wC4)) +
        (val w * val (d64 wC3) + val (d64 wC2))) by ring] at t3
    linarith only [t1, t2, t3, q1, q2, q3, eb]
  refine ⟨f, q4, ?_⟩
  have := abs_le_of_sub q1
  linarith only [this, sb]
/-! ## The reduction -/

/-- What the reduction gives in any mode. -/
structure InM (L : ℝ) (w kt : Binary64) : Prop where
  fw : Fin64 w
  fk : Fin64 kt
  hw : |val w| ≤ 1 / 256
  wL : |val w| ≤ 11 / 10 * |L|
  L0 : 1 / 2 ^ 24 ≤ |L|
  hL : |L| ≤ 128
  err : |val kt + Real.logb 2 (1 + val w) - L| ≤ 13 / 2 ^ 53 * |L|

/-! ## The logarithm -/

/-- **`g` in any mode** is within `200·2^-53·|L|` of `L`. -/
theorem gM_spec (nf : Bool) (m : Mode) {L : ℝ} {w kt : Binary64} (H : InM L w kt) :
    Fin64 (gM nf m w kt) ∧ |val (gM nf m w kt) - L| ≤ 200 / 2 ^ 53 * |L| := by
  obtain ⟨fw, fk, hw, wL, L0, hL, err⟩ := H
  obtain ⟨fQ, eQ, bQ⟩ := qM_spec nf m fw hw
  obtain ⟨-, eQn, -⟩ := qM_spec nf .nearest fw hw
  rw [qM_nearest] at eQn
  obtain ⟨-, bQn, aQ⟩ := (FRed.tC_ok nf).q w fw hw
  obtain ⟨fC, vC⟩ := dec (w := wC1) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  push_cast at vC
  have l0 := abs_nonneg L
  have w0 := abs_nonneg (val w)
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e0 : η ≤ 1 / 2 ^ 80 * |L| := by
    have := eta_small
    have := mul_le_mul_of_nonneg_left L0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    norm_num at this ⊢
    linarith only [this]
  have el := Mathri.Real.abs_logb2_one_add_le hw
  have bk : |val kt| ≤ 200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    linarith only [a, b, el, hw, hL]
  obtain ⟨fs, es, bs⟩ := rm_mul m fw fw hw hw (by norm_num)
  change Fin64 (mul64M m w w) at fs
  change |val (mul64M m w w) - val w * val w| ≤ 2 * u * |val w * val w| + 2 * η at es
  change |val (mul64M m w w)| ≤ 2 * (1 / 256 * (1 / 256)) + 1 at bs
  have w2 : |val w * val w| ≤ 1 / 200 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul hw wL w0 (by norm_num)).trans (by linarith only [l0])
  have w2s : |val w * val w| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul hw hw w0 (by norm_num)).trans (by norm_num)
  have es' : |val (mul64M m w w) - val w * val w| ≤ 1 / 2 ^ 52 * |val w * val w| + 2 * η := by
    rw [hu] at es; linarith only [es]
  have bs' : |val (mul64M m w w)| ≤ 1 / 65535 := by
    have ab := abs_le_of_sub es'
    have e9 := eta_small
    linarith only [ab, e9, es, w2s, es', hu]
  -- `w·C1 + kt`
  have hC : |val (d64 wC1)| ≤ 1443 / 1000 := by
    rw [vC, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fp, ep⟩ := maM_spec nf m fw fC fk hw hC bk (by norm_num)
  have wc : |val w * val (d64 wC1)| ≤ 16 / 10 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul wL hC (abs_nonneg _) (by positivity)).trans (by linarith only [l0])
  unfold gM
  generalize maM nf m w (d64 wC1) kt = p at *
  generalize qM nf m w (mul64M m w w) = q at *
  generalize val ((FRed.tC nf).Q w (w * w)) = qn at *
  generalize mul64M m w w = s at *
  rw [sq] at aQ
  -- the sizes
  have dq : |val q - qn| ≤ 1 / 2 ^ 48 := by
    have t := abs_sub_le (val q) (qR (val w)) qn
    rw [abs_sub_comm (qR _)] at t
    linarith only [t, eQ, eQn]
  have wq : |val w * val w * (val q - qn)| ≤ 1 / 200 * |L| * (1 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul w2 dq (abs_nonneg _) (by positivity)
  have wQ : |val w * val w * val q| ≤ 1 / 200 * |L| * (76 / 100) := by
    rw [abs_mul]; exact mul_le_mul w2 bQ (abs_nonneg _) (by positivity)
  have aQ' : |val w * (3248660424278399 / 2251799813685248) + val w * val w * qn -
      Real.logb 2 (1 + val w)| ≤ 148 / 2 ^ 53 * (11 / 10 * |L|) :=
    aQ.trans (mul_le_mul (by norm_num) wL w0 (by norm_num))
  rw [← vC] at aQ'
  have main : |val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w)| ≤
      164 / 2 ^ 53 * |L| := by
    have t := abs_add_le (val w * val (d64 wC1) + val w * val w * qn - Real.logb 2 (1 + val w))
      (val w * val w * (val q - qn))
    rw [show val w * val (d64 wC1) + val w * val w * qn - Real.logb 2 (1 + val w) +
      val w * val w * (val q - qn) =
      val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) by ring] at t
    linarith only [t, aQ', wq, l0]
  have pa : |val w * val (d64 wC1) + val kt| ≤ 101 / 100 * |L| := by
    have t1 := abs_add_le (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w))
      (val kt + Real.logb 2 (1 + val w) - L)
    have t2 := abs_add_le (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) +
      (val kt + Real.logb 2 (1 + val w) - L)) L
    have t3 := abs_sub (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) +
      (val kt + Real.logb 2 (1 + val w) - L) + L) (val w * val w * val q)
    rw [show val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w) +
      (val kt + Real.logb 2 (1 + val w) - L) + L - val w * val w * val q =
      val w * val (d64 wC1) + val kt by ring] at t3
    linarith only [t1, t2, t3, main, err, wQ, l0]
  have bp : |val p| ≤ 200 := by
    have a := abs_le_of_sub ep
    have := eta_small
    rw [hu] at a
    linarith only [a, pa, wc, hL, l0, this]
  obtain ⟨fg, eg⟩ := maM_spec nf m fs fQ fp bs' (B := 1) (by linarith only [bQ]) bp (by norm_num)
  refine ⟨fg, ?_⟩
  -- `s·q` against `w²·q`
  have sq : |(val s - val w * val w) * val q| ≤
    (1 / 2 ^ 52 * |val w * val w| + 2 * η) * (76 / 100) := by
    rw [abs_mul]
    refine mul_le_mul es' bQ (abs_nonneg _) ?_
    have : (0 : ℝ) ≤ η := by unfold η; positivity
    positivity
  have sQ : |val s * val q| ≤ 1 / 200 * |L| := by
    have t := abs_add_le ((val s - val w * val w) * val q) (val w * val w * val q)
    rw [show (val s - val w * val w) * val q + val w * val w * val q = val s * val q by ring] at t
    linarith only [t, sq, wQ, w2, e0, l0]
  have pb : |val p| ≤ 102 / 100 * |L| := by
    have a := abs_le_of_sub ep
    rw [hu] at a
    linarith only [a, pa, wc, e0, l0]
  have sp : |val s * val q + val p| ≤ 103 / 100 * |L| :=
    (abs_add_le _ _).trans (by linarith only [sQ, pb, l0])
  rw [hu] at eg ep
  have t1 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p))
    ((val s - val w * val w) * val q)
  have t2 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p) +
    (val s - val w * val w) * val q) (val p - (val w * val (d64 wC1) + val kt))
  have t3 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p) +
    (val s - val w * val w) * val q + (val p - (val w * val (d64 wC1) + val kt)))
    (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w))
  have t4 := abs_add_le (val (maM nf m s q p) - (val s * val q + val p) +
    (val s - val w * val w) * val q + (val p - (val w * val (d64 wC1) + val kt)) +
    (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w)))
    (val kt + Real.logb 2 (1 + val w) - L)
  rw [show val (maM nf m s q p) - (val s * val q + val p) + (val s - val w * val w) * val q +
    (val p - (val w * val (d64 wC1) + val kt)) +
    (val w * val (d64 wC1) + val w * val w * val q - Real.logb 2 (1 + val w)) +
    (val kt + Real.logb 2 (1 + val w) - L) = val (maM nf m s q p) - L by ring] at t4
  linarith only [t1, t2, t3, t4, eg, ep, sp, sQ, sq, pa, wc, main, err, w2, e0, l0]

end Mathri.Pow.F32.Any
