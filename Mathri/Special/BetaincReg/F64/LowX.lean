/-
The exit to `0` of the low side: `lx1`, `L·Ls > 2600·min(a, b + L)·s` with `L = -d`, and `lx2`, `1 + U < 2^-270`. Where one of them holds the exponent
is above `1250` (`lx1_ok`, `far1`, `far2`); where none does everything is of a size for the exponent's program (`loE_ok'`).
-/
module

public import Mathri.Special.BetaincReg.F64.LowIn
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- `L·Ls > 2600·min(as, bs + Ls)`. -/
def lx1 (as cs d ds : Binary64) : Bool :=
  let k := cs - ds
  decide (d64 0x40a4500000000000 * (if as < k then as else k) < -d * -ds)

/-- `1 + U < 2^-270`. -/
def lx2 (rx af : Binary64) : Bool := decide (rx < af * d64 0x2f10000000000000)

section
variable {a c D l q : ℝ}

/-! ## In reals -/

/-- The first test. -/
theorem far1 (a0 : 8 ≤ a) (c0 : 8 ≤ c) (d0 : -a < D) (hl : 0 ≤ l) (h : l ≤ (1 + 1 / 2 ^ 30) * -D + 1 / 2 ^ 30) (ht : 2599 * min a (c + l) ≤ l ^ 2) :
    1250 < lPhi a c D := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have l1 : 144 ≤ l := by
    have m8 : 8 ≤ min a (c + l) := le_min a0 (by linarith only [c0, hl])
    by_contra! hc
    have := mul_le_mul hc.le hc.le hl (by norm_num)
    linarith only [this, ht, sq l, hl, m8]
  obtain ⟨N, hN⟩ : ∃ N, N = -D := ⟨_, rfl⟩
  rw [← hN] at h
  have N1 : 143 ≤ N := by norm_num at h; linarith only [l1, h]
  have u1 : -1 < D / a := by rw [lt_div_iff₀ ap]; linarith only [d0]
  have uD : D / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hN, N1]) ap.le
  have v0 : 0 ≤ -D / c := div_nonneg (by linarith only [hN, N1]) cp.le
  have p1 := mul_nonneg ap.le (psi_lo u1).1
  have p2 := mul_nonneg cp.le (psi_lo (U := -D / c) (by linarith only [v0])).1
  have ll : (1 - 1 / 2 ^ 20) * l ≤ N := by norm_num at h ⊢; linarith only [N1, h]
  have lN : (1 - 1 / 2 ^ 18) * l ^ 2 ≤ N ^ 2 := by
    have := mul_le_mul ll ll (by positivity) (by linarith only [N1])
    have l2 := sq_nonneg l
    rw [show (1 - 1 / 2 ^ 20) * l * ((1 - 1 / 2 ^ 20) * l) = (1 - 1 / 2 ^ 20) ^ 2 * l ^ 2 by ring, ← sq] at this
    exact (mul_le_mul_of_nonneg_right (by norm_num) l2).trans this
  unfold lPhi
  rcases le_total a (c + l) with hc | hc
  · rw [min_eq_left hc] at ht
    have g := mul_le_mul_of_nonneg_left ((psi_lo u1).2.1 uD) ap.le
    have e : a * ((D / a) ^ 2 / 2) = N ^ 2 / (2 * a) := by rw [hN]; field_simp
    have : 1251 ≤ N ^ 2 / (2 * a) := by rw [le_div_iff₀ (by positivity)]; norm_num at lN; linarith only [ht, ap, lN]
    linarith only [p2, g, e, this]
  · rw [min_eq_right hc] at ht
    have g := mul_le_mul_of_nonneg_left ((psi_lo (U := -D / c) (by linarith only [v0])).2.2 v0) cp.le
    have e : c * ((-D / c) ^ 2 / (2 * (1 + -D / c))) = N ^ 2 / (2 * (c + N)) := by rw [hN]; field_simp
    have : 1251 ≤ N ^ 2 / (2 * (c + N)) := by
      rw [le_div_iff₀ (by linarith only [cp, N1])]
      have l3 : 2599 ≤ l := by
        by_contra! hh
        have := mul_le_mul_of_nonneg_right hh.le hl
        linarith only [this, ht, cp, sq l]
      rcases le_total l N with t | t
      · have := mul_nonneg (sub_nonneg.2 t) (by linarith only [t, l3] : 0 ≤ N + l - 5198)
        linarith only [this, ht, cp, N1, t, hl]
      · norm_num at lN; linarith only [lN, ht, t, cp, hl]
    linarith only [p1, g, e, this]

/-- The second. -/
theorem far2 (a0 : 8 ≤ a) (c0 : 8 ≤ c) (d0 : -a < D) (d1 : D < c) (h : 1 + D / a ≤ 1 / 2 ^ 268) : 1250 < lPhi a c D := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have u1 : -1 < D / a := by rw [lt_div_iff₀ ap]; linarith only [d0]
  have v1 : -1 < -D / c := by rw [lt_div_iff₀ cp]; linarith only [d1]
  have p2 := mul_nonneg cp.le (psi_lo v1).1
  have l := Real.log_le_log (by linarith only [u1] : 0 < 1 + D / a) h
  rw [one_div, Real.log_inv, Real.log_pow] at l
  have l2 := Real.log_two_gt_d9
  have q := mul_le_mul_of_nonneg_left (show 184 ≤ D / a - Real.log (1 + D / a) by push_cast at l; linarith only [u1, l, l2]) ap.le
  unfold lPhi; linarith only [a0, p2, q]

/-- The sizes where no test holds. -/
theorem lx_sizes (a0 : 8 ≤ a) (a1 : a ≤ 2 ^ 1024) (c0 : 8 ≤ c) (d1 : D ≤ 1 / 2 ^ 106) (h1 : D ^ 2 ≤ 2602 * min a (c + |D|) + 2) (h2 : 1 / 2 ^ 281 ≤ 1 + D / a) :
    |D| ≤ 2 ^ 519 ∧ (1 / 17 ≤ |D / a| → a ≤ 2 ^ 40) ∧ (1 / 17 ≤ |(-D / c)| → c ≤ 2 ^ 40) ∧ a * (D / a - Real.log (1 + D / a)) ≤ 2 ^ 890 ∧
      c * (-D / c - Real.log (1 + -D / c)) ≤ 2 ^ 890 := by
  have ap : 0 < a := by linarith only [a0]
  have cp : 0 < c := by linarith only [c0]
  have N0 := abs_nonneg D
  have m1 := min_le_left a (c + |D|)
  have m2 := min_le_right a (c + |D|)
  rw [← sq_abs] at h1
  have b1 : |D| ≤ 2 ^ 519 := by
    refine abs_le_of_sq_le_sq' (a := |D|) (b := 2 ^ 519) ?_ (by positivity) |>.2
    refine h1.trans (le_trans (b := 2602 * 2 ^ 1024 + 2) (by linarith only [a1, m1]) (by norm_num))
  have v1 : -(1 / 2) ≤ -D / c := by rw [le_div_iff₀ cp]; norm_num at d1; linarith only [c0, d1]
  refine ⟨b1, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ap, le_div_iff₀ ap] at h
    have q := mul_le_mul h h (by positivity) N0
    refine le_trans ?_ (by norm_num : (1000000 : ℝ) ≤ 2 ^ 40)
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh.le ap.le
    linarith only [q, h1, m1, this, hh, sq |D|]
  · rw [abs_div, abs_neg, abs_of_pos cp, le_div_iff₀ cp] at h
    have : |D| ≤ 50000 := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_right hh.le N0
      linarith only [h, h1, m2, this, hh, sq |D|]
    norm_num; linarith only [h, this]
  · have p : 0 < 1 + D / a := lt_of_lt_of_le (by positivity) h2
    have t := Real.one_sub_inv_le_log_of_pos p
    have : D / a - Real.log (1 + D / a) ≤ |D / a| * (1 + 2 ^ 281) := by
      have i : (1 + D / a)⁻¹ ≤ 2 ^ 281 := by
        rw [inv_le_comm₀ p (by positivity)]; rwa [one_div] at h2
      have e : D / a - (1 - (1 + D / a)⁻¹) = D / a * (1 - (1 + D / a)⁻¹) := by linear_combination mul_inv_cancel₀ p.ne'
      have s : |1 - (1 + D / a)⁻¹| ≤ 1 + 2 ^ 281 := by
        have := inv_pos.2 p
        have z : (0 : ℝ) < 2 ^ 281 := by positivity
        rw [abs_le]; constructor <;> linarith only [i, this, z]
      have := (le_abs_self _).trans (abs_mul (D / a) (1 - (1 + D / a)⁻¹)).le
      have := mul_le_mul_of_nonneg_left s (abs_nonneg (D / a))
      linarith
    refine (mul_le_mul_of_nonneg_left this ap.le).trans ?_
    rw [abs_div, abs_of_pos ap, show a * (|D| / a * (1 + 2 ^ 281)) = |D| * (1 + 2 ^ 281) by field_simp]
    exact (mul_le_mul_of_nonneg_right b1 (by positivity)).trans (by norm_num)
  · have p : 0 < 1 + -D / c := by linarith only [v1]
    have t := Real.one_sub_inv_le_log_of_pos p
    have : -D / c - Real.log (1 + -D / c) ≤ |(-D / c)| * 3 := by
      have i : (1 + -D / c)⁻¹ ≤ 2 := by rw [inv_le_comm₀ p (by positivity)]; linarith only [v1]
      have e : -D / c - (1 - (1 + -D / c)⁻¹) = -D / c * (1 - (1 + -D / c)⁻¹) := by linear_combination mul_inv_cancel₀ p.ne'
      have s : |1 - (1 + -D / c)⁻¹| ≤ 3 := by
        have := inv_pos.2 p
        rw [abs_le]; constructor <;> linarith only [i, this]
      have := (le_abs_self _).trans (abs_mul (-D / c) (1 - (1 + -D / c)⁻¹)).le
      have := mul_le_mul_of_nonneg_left s (abs_nonneg (-D / c))
      linarith
    refine (mul_le_mul_of_nonneg_left this cp.le).trans ?_
    rw [abs_div, abs_neg, abs_of_pos cp, show c * (|D| / c * 3) = |D| * 3 by field_simp]
    exact (mul_le_mul_of_nonneg_right b1 (by positivity)).trans (by norm_num)

end

/-! ## The first test in doubles -/

section
variable {as cs d ds M : Binary64} {a c s l q : ℝ}

private theorem lx1_eq : lx1 as cs d ds = decide (d64 0x40a4500000000000 * (if as < cs - ds then as else cs - ds) < -d * -ds) := rfl

/-- The sum `(c + l)·s`. -/
private theorem x_sum (fcs : Fin64 cs) (fds : Fin64 ds) (vcs : val cs = c * s) (sp : 0 < s) (cs0 : 8 * s ≤ c * s) (c1 : c * s ≤ 2 ^ 624)
    (hm : l * s ≤ 2 ^ 624) (hs : |-val ds - l * s| ≤ 1 / 2 ^ 40 * (l * s) + 1 / 2 ^ 60 * s) (e10 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 60 * s) :
    Fin64 (cs - ds) ∧ (1 - 1 / 2 ^ 38) * ((c + l) * s) ≤ val (cs - ds) ∧ val (cs - ds) ≤ (1 + 1 / 2 ^ 38) * ((c + l) * s) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have k2 : |val cs - val ds| ≤ 2 * ((c + l) * s) := by
    rw [vcs, abs_le]; norm_num at h1 h2 ⊢; constructor <;> linarith only [cs0, h1, h2, sp]
  have K1 : 2 * ((c + l) * s) ≤ 2 ^ 1000 := by
    refine le_trans (b := 4 * 2 ^ 624) ?_ (by norm_num)
    generalize (2 : ℝ) ^ 624 = Z at *
    linarith only [c1, hm]
  obtain ⟨fk, -, ek⟩ := op_sub fcs fds (k2.trans K1)
  obtain ⟨k3, k4⟩ := abs_le.1 (ek.trans (add_le_add (mul_le_mul_of_nonneg_left k2 (by positivity)) e10))
  rw [vcs] at k3 k4
  refine ⟨fk, ?_, ?_⟩ <;> norm_num at h1 h2 k3 k4 ⊢ <;> linarith only [h1, h2, k3, k4, cs0, sp]

/-- The smaller one. -/
private theorem x_min (fas : Fin64 as) (fk : Fin64 (cs - ds)) (vas : val as = a * s) (sp : 0 < s) (a0 : 0 < a) (cl : 0 < c + l)
    (h1 : (1 - 1 / 2 ^ 38) * ((c + l) * s) ≤ val (cs - ds)) (h2 : val (cs - ds) ≤ (1 + 1 / 2 ^ 38) * ((c + l) * s)) :
    (1 - 1 / 2 ^ 38) * (min a (c + l) * s) ≤ val (if as < cs - ds then as else cs - ds) ∧
      val (if as < cs - ds then as else cs - ds) ≤ (1 + 1 / 2 ^ 38) * (min a (c + l) * s) := by
  have lo : ∀ {x : ℝ}, 0 < x → (1 - 1 / 2 ^ 38) * x ≤ x := fun h => by norm_num; linarith only [h]
  have hi : ∀ {x : ℝ}, 0 < x → x ≤ (1 + 1 / 2 ^ 38) * x := fun h => by norm_num; linarith only [h]
  have as0 := mul_pos a0 sp
  have k0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ 38 := by norm_num
  rcases le_total a (c + l) with hc | hc <;> have m := mul_le_mul_of_nonneg_right hc sp.le
  · rw [min_eq_left hc]
    split_ifs with t
    · rw [vas]; exact ⟨lo as0, hi as0⟩
    · rw [lt_iff fas fk, not_lt, vas] at t
      exact ⟨(mul_le_mul_of_nonneg_left m k0).trans h1, t.trans (hi as0)⟩
  · rw [min_eq_right hc]
    split_ifs with t
    · rw [lt_iff fas fk, vas] at t
      rw [vas]
      exact ⟨(lo (mul_pos cl sp)).trans m, t.le.trans h2⟩
    · exact ⟨h1, h2⟩

private theorem cT : Fin64 (d64 0x40a4500000000000) ∧ val (d64 0x40a4500000000000) = 2600 := by
  obtain ⟨fT, vT⟩ := of_decodes (w := 0x40a4500000000000) (q := 2600) (by decide +kernel)
  exact ⟨fT, by have h : val (d64 0x40a4500000000000) = _ := vT; rw [h]; norm_num⟩

/-- The right side. -/
private theorem x_right (fM : Fin64 M) (q8 : 8 * s ≤ q * s) (qa : q * s ≤ 2 ^ 624) (h1 : (1 - 1 / 2 ^ 38) * (q * s) ≤ val M)
    (h2 : val M ≤ (1 + 1 / 2 ^ 38) * (q * s)) (e10 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 60 * s) :
    Fin64 (d64 0x40a4500000000000 * M) ∧ |val (d64 0x40a4500000000000 * M) - 2600 * (q * s)| ≤ 1 / 2 ^ 20 * (q * s) := by
  obtain ⟨fT, vT⟩ := cT
  have a1 : |2600 * val M| ≤ 2601 * (q * s) := by rw [abs_le]; norm_num at h1 h2 ⊢; constructor <;> linarith only [h1, h2, q8]
  have a2 : 2601 * (q * s) ≤ 2 ^ 1000 := (mul_le_mul_of_nonneg_left qa (by norm_num)).trans (by norm_num)
  obtain ⟨f1, -, r1⟩ := op_mul fT fM (by rw [vT]; exact a1.trans a2)
  rw [vT] at r1
  obtain ⟨t1, t2⟩ := abs_le.1 (r1.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) e10))
  refine ⟨f1, ?_⟩
  clear r1 a1
  generalize val (d64 0x40a4500000000000 * M) = P at *
  generalize val M = m at *
  rw [abs_le]; norm_num at t1 t2 h1 h2 ⊢; constructor <;> linarith only [t1, t2, h1, h2, q8]

/-- The left side. -/
private theorem x_left (fd : Fin64 d) (fds : Fin64 ds) (v1 : val (-d) = l) (sp : 0 < s) (s1 : s ≤ 2 ^ 624) (L0 : 0 ≤ l) (hp : l * (l * s) ≤ 2 ^ 930)
    (hs : |-val ds - l * s| ≤ 1 / 2 ^ 40 * (l * s) + 1 / 2 ^ 60 * s) (e10 : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 60 * s) :
    Fin64 (-d * -ds) ∧ |val (-d * -ds) - l ^ 2 * s| ≤ 1 / 2 ^ 38 * ((l ^ 2 + 1) * s) := by
  have v2 : val (-ds) = -val ds := val_neg fds
  have W2 : 0 ≤ l ^ 2 * s := by positivity
  have p1 : |l * -val ds - l ^ 2 * s| ≤ 1 / 2 ^ 39 * ((l ^ 2 + 1) * s) := by
    rw [show l * -val ds - l ^ 2 * s = l * (-val ds - l * s) by ring, abs_mul, abs_of_nonneg L0]
    refine (mul_le_mul_of_nonneg_left hs L0).trans ?_
    have h1 := mul_nonneg (sq_nonneg (l - 1)) sp.le
    norm_num; linarith only [h1, W2, sp]
  obtain ⟨p2, p3⟩ := abs_le.1 p1
  have a1 : |l * -val ds| ≤ 2 * ((l ^ 2 + 1) * s) := by rw [abs_le]; norm_num at p2 p3 ⊢; constructor <;> linarith only [p2, p3, W2, sp]
  have a2 : 2 * ((l ^ 2 + 1) * s) ≤ 2 ^ 1000 := by
    refine le_trans (b := 2 * (2 ^ 930 + 2 ^ 624)) ?_ (by norm_num)
    generalize (2 : ℝ) ^ 624 = Y at *
    generalize (2 : ℝ) ^ 930 = Z at *
    linarith only [hp, s1]
  obtain ⟨f2, -, r2⟩ := op_mul (neg_fin fd) (neg_fin fds) (by rw [v1, v2]; exact a1.trans a2)
  rw [v1, v2] at r2
  obtain ⟨t1, t2⟩ := abs_le.1 (r2.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) e10))
  refine ⟨f2, ?_⟩
  rw [abs_le]; norm_num at t1 t2 p2 p3 ⊢; constructor <;> linarith only [t1, t2, p2, p3, W2, sp]

private theorem lx1_core (fas : Fin64 as) (fcs : Fin64 cs) (fd : Fin64 d) (fds : Fin64 ds) (vas : val as = a * s) (vcs : val cs = c * s)
    (s0 : 1 / 2 ^ 400 ≤ s) (a0 : 8 ≤ a) (c0 : 8 ≤ c) (a1 : a * s ≤ 2 ^ 624) (c1 : c * s ≤ 2 ^ 624) (v1' : val (-d) = l) (L0 : 0 ≤ l)
    (hs : |-val ds - l * s| ≤ 1 / 2 ^ 40 * (l * s) + 1 / 2 ^ 900) (hp : l * (l * s) ≤ 2 ^ 930) (hm : l * s ≤ 2 ^ 624) :
    (lx1 as cs d ds = true → 2599 * min a (c + l) ≤ l ^ 2) ∧ (lx1 as cs d ds = false → l ^ 2 ≤ 2601 * min a (c + l) + 1) := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have e : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 * s := (by norm_num : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 400)).trans (mul_le_mul_of_nonneg_left s0 (by positivity))
  have e10 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * s := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))).trans e
  have hs' := hs.trans (add_le_add_right e _)
  have as0 : 8 * s ≤ a * s := mul_le_mul_of_nonneg_right a0 sp.le
  have cl : 8 ≤ c + l := by linarith only [c0, L0]
  obtain ⟨fk, k1, k2⟩ := x_sum fcs fds vcs sp (mul_le_mul_of_nonneg_right c0 sp.le) c1 hm hs' e10
  obtain ⟨m1, m2⟩ := x_min fas fk vas sp (by linarith only [a0]) (by linarith only [cl]) k1 k2
  have fM : Fin64 (if as < cs - ds then as else cs - ds) := by split_ifs <;> [exact fas; exact fk]
  have q8 := mul_le_mul_of_nonneg_right (le_min a0 cl) sp.le
  obtain ⟨f1, r1⟩ := x_right fM q8 ((mul_le_mul_of_nonneg_right (min_le_left _ _) sp.le).trans a1) m1 m2 e10
  obtain ⟨f2, r2⟩ := x_left fd fds v1' sp (by linarith only [as0, a1, sp]) L0 hp hs' e10
  rw [lx1_eq, decide_eq_true_eq, decide_eq_false_iff_not, lt_iff f1 f2, not_lt]
  generalize min a (c + l) = q at *
  generalize val (d64 0x40a4500000000000 * _) = R at *
  generalize val (-d * -ds) = Q at *
  obtain ⟨t1, t2⟩ := abs_le.1 r1
  obtain ⟨t3, t4⟩ := abs_le.1 r2
  constructor <;> intro t <;> refine le_of_mul_le_mul_right (a := s) ?_ sp
  · norm_num at t1 t4 ⊢; linarith only [t, t1, t4, q8, sp]
  · norm_num at t2 t3 ⊢; linarith only [t, t2, t3, q8, sp]

end

theorem lx1_ok {as cs d ds : Binary64} {a c s : ℝ} (fas : Fin64 as) (fcs : Fin64 cs) (fd : Fin64 d) (fds : Fin64 ds) (vas : val as = a * s) (vcs : val cs = c * s)
    (s0 : 1 / 2 ^ 400 ≤ s) (a0 : 8 ≤ a) (c0 : 8 ≤ c) (a1 : a * s ≤ 2 ^ 624) (c1 : c * s ≤ 2 ^ 624) (n : val d ≤ 0)
    (hs : |-val ds - -val d * s| ≤ 1 / 2 ^ 40 * (-val d * s) + 1 / 2 ^ 900) (hp : -val d * (-val d * s) ≤ 2 ^ 930) (hm : -val d * s ≤ 2 ^ 624) :
    (lx1 as cs d ds = true → 2599 * min a (c + -val d) ≤ (-val d) ^ 2) ∧ (lx1 as cs d ds = false → (-val d) ^ 2 ≤ 2601 * min a (c + -val d) + 1) := by
  exact lx1_core fas fcs fd fds vas vcs s0 a0 c0 a1 c1 (val_neg fd) (by linarith only [n]) hs hp hm

end Mathri.Special.BetaincReg.F64
