/-
The kernel of `J_n` for small `x` against the function: `pj_ok`, `m^n·A(x²)` within `0.98·2^-53·m^n·e n (x²)` of `m^n·g n (x²)`.
-/
module

public import Mathri.Special.BesselN.F64.SmallJY
public import Mathri.Special.BesselN.F64.SmallCell
import Mathri.Special.BesselN.F64.Cert.FitSmJ
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Poly Mathri.Special.BesselN Mathri.Special.RiemannZeta FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

/-- The value of a word that is a multiple of `2^-k`. -/
theorem dec_val' {w k : ℕ} {z : ℤ} (h : decodes w (mkRat z (2 ^ k)) = true) : Fin64 (word w) ∧ val (word w) = (z : ℝ) / 2 ^ k := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [show val (word w) = _ from v, Rat.mkRat_eq_div]; push_cast; ring⟩

theorem dec_val {w : ℕ} (h : decodes w (mkRat (wz 200 w) (2 ^ 200)) = true) : Fin64 (word w) ∧ val (word w) = (wz 200 w : ℝ) / 2 ^ 200 := dec_val' h

theorem natAbs_le {a : ℤ} {k : ℕ} (h : a.natAbs ≤ k) : |(a : ℝ)| ≤ k := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h

theorem hdOK_spec {a c : ℕ} (h : hdOK a c = true) : Pb (word a, word c) (val (word a) + val (word c)) 1 (1 / 2 ^ 53) 0 := by
  simp only [hdOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨f1, v1⟩ := dec_val h1
  obtain ⟨f2, v2⟩ := dec_val h2
  have p : (0 : ℝ) < 2 ^ 200 := by positivity
  refine ⟨f1, f2, ?_, ?_, by rw [sub_self, abs_zero]⟩
  · show |val (word a)| ≤ 1
    rw [v1, abs_div, abs_of_pos p, div_le_one p]; exact (natAbs_le h3).trans (by norm_num)
  · show |val (word c)| ≤ 1 / 2 ^ 53
    rw [v2, abs_div, abs_of_pos p, div_le_div_iff₀ p (by positivity)]
    calc _ ≤ ((2 ^ 147 : ℕ) : ℝ) * 2 ^ 53 := mul_le_mul_of_nonneg_right (natAbs_le h4) (by positivity)
      _ = _ := by norm_num

private theorem horJ_spec {b : Bool} {n Eh : ℕ} (h : horJ b n Eh = true) (ht : ((tailJ n).all fun w => decodes w (mkRat (wz 200 w) (2 ^ 200))) = true)
    {v : Binary64} {Z : ℝ} (fv : Fin64 v) (hv : |val v - Z| ≤ 3 / 2 ^ 54) (hZ : |Z| ≤ 1) :
    let r := horD b ((tailJ n).map word) v
    Fin64 r ∧ |val r| ≤ 1 ∧ |val r - rv 0 (tailJ n) Z| ≤ Eh / 2 ^ 200 := by
  intro r
  have p : (0 : ℝ) < 2 ^ 200 := by positivity
  unfold horJ at h
  split at h
  case h_2 => simp at h
  rename_i s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a : argJ.Good 200 v Z := by
    have z := abs_le.1 hZ
    refine ⟨fv, ?_, ?_, ?_⟩
    · show ((-2 ^ 200 : ℤ) : ℝ) ≤ _; push_cast; linarith only [mul_le_mul_of_nonneg_right z.1 p.le]
    · show _ ≤ ((2 ^ 200 : ℤ) : ℝ); push_cast; linarith only [mul_le_mul_of_nonneg_right z.2 p.le]
    · show _ ≤ ((3 * 2 ^ 146 : ℕ) : ℝ); push_cast
      exact (mul_le_mul_of_nonneg_right hv p.le).trans (by norm_num)
  have g := horI_good (by norm_num) hs (goodL_words ht) a
  rw [← rv_pv] at g
  have e := g.e
  have l := g.lo; have u := g.hi
  have h1' : (s.e : ℝ) ≤ Eh := by exact_mod_cast h1
  have h2' : -(2 : ℝ) ^ 200 ≤ s.lo - s.e := by exact_mod_cast h2
  have h3' : (s.hi : ℝ) + s.e ≤ 2 ^ 200 := by exact_mod_cast h3
  refine ⟨g.fin, ?_, by rw [le_div_iff₀ p]; exact e.trans h1'⟩
  have e' := e
  rw [← abs_of_pos p, ← abs_mul, abs_le] at e'
  have : |val r * 2 ^ 200| ≤ 1 * 2 ^ 200 := by
    show |val (horD b ((tailJ n).map word) v) * 2 ^ 200| ≤ _
    have w : val (horD b ((tailJ n).map word) v) = val (horD b ((tailJ n).map fun w => (ExecFloat.Binary.ofNatBits w : Binary64)) v) := rfl
    rw [w, abs_le]
    constructor <;> linarith only [e'.1, e'.2, l, u, h2', h3']
  rw [abs_mul, abs_of_pos p] at this
  exact le_of_mul_le_mul_right this p

/-- The numbers of the row and the inequality, in reals. -/
private theorem posJ_spec {n : ℕ} (c : CellJ n) (hn : 1 ≤ n) {y : ℝ} (y0 : 0 ≤ y) :
    ∃ q s : ℝ, Fin64 (word (smJ n 21)) ∧ val (word (smJ n 21)) = q ∧ Fin64 (word (smJ n 22)) ∧ val (word (smJ n 22)) = s ∧ 0 ≤ q ∧ q ≤ 8 ∧ 1 / 2 ^ 100 ≤ s ∧ s ≤ 1 ∧
      (y * q ≤ 2 → 0 ≤ gR n y ∧ (1 / 2 ^ 145 ≤ gR n y ∧ eR n y ≤ 2 ^ 10 * gR n y) ∧ s * (efJ / 2 ^ 200) ≤ 98 / 100 * (1 / 2 ^ 53 * eR n y) ∧ ∀ {R : ℝ}, |R - rv 3 (headJ n) (y * q - 1)| ≤ (y * q - 1) ^ 2 * (EhJ / 2 ^ 200) →
        |R * s - gR n y| ≤ 98 / 100 * (1 / 2 ^ 53 * eR n y)) := by
  have h := c.pos
  have hf := c.fit
  simp only [posJ, forceN_eq, forceZ_eq, force_eq, Int.ofNat_eq_natCast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, ⟨h8, h8'⟩, h9⟩ := h
  simp only [fitJ, forceN_eq, forceZ_eq, force_eq, Bool.and_eq_true] at hf
  obtain ⟨-, ⟨t1, t2⟩, h10⟩ := hf
  obtain ⟨f1, v1⟩ := dec_val' h1
  obtain ⟨f2, v2⟩ := dec_val' h2
  rw [Int.cast_natCast] at v1 v2
  set C := cJ n
  set Y := YJ n
  set S := (wz 200 (smJ n 22)).toNat
  set N := NJ n
  have C0 : (0 : ℝ) < C := by exact_mod_cast h3
  have h4' : (2 : ℝ) ^ 41 ≤ C * Y := by exact_mod_cast h4
  have h5' : (2 : ℝ) ^ 100 ≤ S := by exact_mod_cast h5
  have h6' : (S : ℝ) ≤ 2 ^ 200 := by exact_mod_cast h6
  have h7' : (C : ℝ) ≤ 2 ^ 43 := by exact_mod_cast h7
  refine ⟨C / 2 ^ 40, S / 2 ^ 200, f1, v1, f2, v2, by positivity, ?_, ?_, ?_, fun hy => ?_⟩
  · rw [div_le_iff₀ (by positivity)]; exact h7'.trans (by norm_num)
  · rw [le_div_iff₀ (by positivity)]; exact le_trans (by norm_num) h5'
  · rw [div_le_one (by positivity)]; exact h6'
  have p : (0 : ℝ) < 2 ^ 200 := by positivity
  have Y0 : (0 : ℝ) < Y := by
    by_contra hh
    have : (C : ℝ) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos C0.le (not_lt.1 hh)
    linarith only [this, h4', show (0 : ℝ) < 2 ^ 41 by positivity]
  obtain ⟨w, hw⟩ : ∃ w, w = y / Y := ⟨_, rfl⟩
  have wy : w * Y = y := by rw [hw]; field_simp
  have yC : y * C ≤ 2 ^ 41 := by
    have := mul_le_mul_of_nonneg_right hy (by positivity : (0 : ℝ) ≤ 2 ^ 40)
    rw [show y * (C / 2 ^ 40) * 2 ^ 40 = y * C by field_simp] at this
    exact this.trans (by norm_num)
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have aw : (C * Y : ℝ) * w = y * C := by rw [← wy]; ring
  have w1 : w ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ (lt_of_lt_of_le (by positivity) h4' : (0 : ℝ) < C * Y)
    rw [aw, mul_one]; exact yC.trans h4'
  -- the end of the polynomials
  have wh : ((101 : ℤ) : ℝ) * w ≤ ((101 * 2 ^ 41 / ((C * Y : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    have a0 : (0 : ℤ) < ((C * Y : ℕ) : ℤ) := by
      have : (0 : ℝ) < ((C * Y : ℕ) : ℝ) := by push_cast; positivity
      exact_mod_cast this
    have k := (Int.lt_ediv_add_one_mul_self (101 * 2 ^ 41 : ℤ) a0).le
    have k' : (101 : ℝ) * 2 ^ 41 ≤ ((101 * 2 ^ 41 / ((C * Y : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (C * Y) := by exact_mod_cast k
    refine le_of_mul_le_mul_right (le_trans ?_ k') (lt_of_lt_of_le (by positivity) h4' : (0 : ℝ) < C * Y)
    push_cast; linarith only [aw, yC]
  have w0' : 0 ≤ ((101 : ℤ) : ℝ) * w := by push_cast; positivity
  have p1 := posT_spec h8 w0' wh
  have p2 := posT_spec h9 w0' wh
  have p3 := posT_spec h8' w0' wh
  have g1 := g_near hn t1 w0 w1
  have e1 := e_near hn t1 t2 w0 w1
  have ft := fitOK_spec h10 (w := y * (C / 2 ^ 40) - 1) (by push_cast; linarith only [mul_nonneg y0 (by positivity : (0 : ℝ) ≤ C / 2 ^ 40)]) (by push_cast; linarith only [hy])
  rw [show ((((2 ^ 40 : ℤ) : ℝ) + ((2 ^ 40 : ℤ) : ℝ) * (y * (C / 2 ^ 40) - 1)) / (((C : ℤ) * (Y : ℤ) : ℤ) : ℝ)) = w by
    push_cast; rw [hw]; field_simp; ring] at ft
  rw [wy] at g1 e1
  simp only [ev_add, ev_smul, ev] at p1 p2 p3
  push_cast at p1 p2 p3 ft g1 e1
  set A := ev (serA 135 Y n N) w
  set E' := ev (serE 135 Y n N) w
  set F : ℝ := 2 ^ n * (n.factorial : ℝ)
  obtain ⟨dI, hd⟩ : ∃ d, d = |(S : ℝ) * F - 2 ^ 200| := ⟨_, rfl⟩
  have hd' : |(S : ℝ) * F - 1606938044258990275541962092341162602522202993782792835301376| = dI := by rw [hd]; congr 1; norm_num
  rw [hd'] at p2
  have dI0 : 0 ≤ dI := by rw [hd]; exact abs_nonneg _
  have z2 : (C * Y * w - 2 ^ 40) ^ 2 = 2 ^ 80 * (y * (C / 2 ^ 40) - 1) ^ 2 := by rw [aw]; field_simp
  generalize y * (C / 2 ^ 40) - 1 = z at *
  have F0 : 0 < F := by positivity
  have p' : (0 : ℝ) < 2 ^ 135 := by positivity
  have S0 : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) h5'
  have gA := abs_le.1 g1
  have eE := abs_le.1 e1
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have g0 : 0 ≤ 2 ^ 135 * gR n y := by linarith only [p1, gA.1]
  have k : 2 ^ 80 * (S * (z ^ 2 * EhJ + efJ)) + 2 ^ 145 * (S * F * (N + 1) + dI * (A + (N + 1))) ≤ 98 / 100 * 2 ^ 292 * (2 ^ 135 * eR n y) := by
    have q := mul_le_mul_of_nonneg_left z2.ge (by positivity : (0 : ℝ) ≤ S * EhJ)
    have e2 := mul_le_mul_of_nonneg_left eE.1 (by positivity : (0 : ℝ) ≤ 98 / 100 * 2 ^ 292)
    clear_value S F N
    generalize (EhJ : ℝ) = Eh at *
    generalize (efJ : ℝ) = ef at *
    generalize gR n y = g at *
    generalize eR n y = e at *
    clear * - p2 q e2
    ring_nf at p2 q e2 ⊢
    linarith only [p2, q, e2]
  have A1 : 0 ≤ A + (N + 1) := by linarith only [p1, N0]
  have g3 : 2 ^ 135 * eR n y + 1 ≤ 2 ^ 135 * (2 ^ 10 * gR n y) := by linarith only [p3, gA.1, eE.2]
  refine ⟨nonneg_of_mul_nonneg_right g0 p', ?_, ?_, fun {R} hR => ?_⟩
  · have e0 : 0 ≤ 98 / 100 * 2 ^ 292 * (2 ^ 135 * eR n y) := le_trans (by positivity) k
    have e0 : 0 ≤ 2 ^ 135 * eR n y := nonneg_of_mul_nonneg_right e0 (by positivity)
    refine ⟨?_, le_of_mul_le_mul_left (by linarith only [g3]) p'⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [g3, e0]
  · have a1 : 0 ≤ 2 ^ 80 * (S * (z ^ 2 * EhJ)) + 2 ^ 145 * (S * F * (N + 1) + dI * (A + (N + 1))) := by positivity
    rw [show S / 2 ^ 200 * ((efJ : ℝ) / 2 ^ 200) = 2 ^ 80 * (S * efJ) / 2 ^ 480 by field_simp,
      show 98 / 100 * (1 / 2 ^ 53 * eR n y) = 98 / 100 * 2 ^ 292 * (2 ^ 135 * eR n y) / 2 ^ 480 by field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [a1, k]
  generalize gR n y = g at *
  generalize eR n y = e at *
  generalize rv 3 (headJ n) z = V at *
  have ph : |(S : ℝ) / 2 ^ 200 * F - 1| = dI / 2 ^ 200 := by
    rw [hd, ← abs_of_pos p, ← abs_div, abs_of_pos p]; congr 1; field_simp
  have s0 : 0 ≤ (S : ℝ) / 2 ^ 200 := by positivity
  have b1 : |(S : ℝ) / 2 ^ 200 * (R - V)| ≤ (S : ℝ) / 2 ^ 200 * (z ^ 2 * (EhJ / 2 ^ 200)) := by
    rw [abs_mul, abs_of_nonneg s0]; exact mul_le_mul_of_nonneg_left hR s0
  have b2 : |(S : ℝ) / 2 ^ 200 * (V - F * (A / 2 ^ 135))| ≤ (S : ℝ) / 2 ^ 200 * (efJ / 2 ^ 200) := by
    rw [abs_mul, abs_of_nonneg s0]
    refine mul_le_mul_of_nonneg_left ?_ s0
    simpa using ft
  have b3 : |(S : ℝ) / 2 ^ 200 * F * (A / 2 ^ 135 - g)| ≤ (S : ℝ) / 2 ^ 200 * F * ((N + 1) / 2 ^ 135) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg s0 F0.le)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg s0 F0.le)
    rw [show A / 2 ^ 135 - g = -(2 ^ 135 * g - A) / 2 ^ 135 by field_simp; ring, abs_div, abs_neg, abs_of_pos p']
    exact div_le_div_of_nonneg_right g1 p'.le
  have b4 : |((S : ℝ) / 2 ^ 200 * F - 1) * g| ≤ dI / 2 ^ 200 * ((A + (N + 1)) / 2 ^ 135) := by
    rw [abs_mul, ph, abs_of_nonneg (nonneg_of_mul_nonneg_right g0 p')]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ p']; linarith only [gA.2]
  have t := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (tri2 b1 b2) b3)) b4)
  rw [show (S : ℝ) / 2 ^ 200 * (R - V) + (S : ℝ) / 2 ^ 200 * (V - F * (A / 2 ^ 135)) + (S : ℝ) / 2 ^ 200 * F * (A / 2 ^ 135 - g) + ((S : ℝ) / 2 ^ 200 * F - 1) * g =
    R * ((S : ℝ) / 2 ^ 200) - g by ring] at t
  refine t.trans ?_
  rw [show (S : ℝ) / 2 ^ 200 * (z ^ 2 * (EhJ / 2 ^ 200)) + (S : ℝ) / 2 ^ 200 * ((efJ : ℝ) / 2 ^ 200) + (S : ℝ) / 2 ^ 200 * F * ((N + 1) / 2 ^ 135) + dI / 2 ^ 200 * ((A + (N + 1)) / 2 ^ 135) =
      (2 ^ 80 * (S * (z ^ 2 * EhJ + efJ)) + 2 ^ 145 * (S * F * (N + 1) + dI * (A + (N + 1)))) / 2 ^ 480 by field_simp; ring,
    show 98 / 100 * (1 / 2 ^ 53 * e) = 98 / 100 * 2 ^ 292 * (2 ^ 135 * e) / 2 ^ 480 by field_simp]
  exact div_le_div_of_nonneg_right k (by positivity)

/-- **The kernel against the function.** -/
theorem pj_ok (b : Bool) {n : ℕ} (h2 : 2 ≤ n) (h15 : n ≤ 15) {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) (h1 : val x ≤ 32) (hx : val x ^ 2 * val (word (smJ n 21)) ≤ 2)
    {P : Binary64 × Binary64} {X : ℝ} (hP : RelP P X 40) (hX : X ≤ 2 ^ 16) :
    let p := pjV b x P (word (smJ n 0), word (smJ n 1)) (word (smJ n 2), word (smJ n 3)) (word (smJ n 4), word (smJ n 5)) ((tailJ n).map word) (word (smJ n 21)) (word (smJ n 22))
    Pb p (X * gR n (val x ^ 2)) (6 * X) (X / 2 ^ 49) (985 / 1000 * (1 / 2 ^ 53 * (X * eR n (val x ^ 2)))) ∧ 0 ≤ gR n (val x ^ 2) ∧ 0 ≤ eR n (val x ^ 2) ∧
      1 / 2 ^ 145 ≤ gR n (val x ^ 2) ∧ eR n (val x ^ 2) ≤ 2 ^ 10 * gR n (val x ^ 2) := by
  intro p
  have c := Cert.FitSmJ.ok n h2 h15
  obtain ⟨q, s, f1, v1, f2, v2, q0, q1, s0, s1, k⟩ := posJ_spec c (by omega) (y := val x ^ 2) (by positivity)
  rw [v1] at hx
  obtain ⟨g0, gg, e0, k⟩ := k hx
  have hf := c.fit
  simp only [fitJ, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨a0, a2⟩, a4⟩, at'⟩, -⟩ := hf
  have z := zjV_ok b fx h0 h1 f1 (by rw [v1]; exact q0) (by rw [v1]; exact q1) (by rw [v1]; exact hx)
  rw [v1] at z
  set Z := val x ^ 2 * q - 1 with hZ
  have w0 : 0 ≤ val x ^ 2 * q := by positivity
  have Z1 : |Z| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hZ, w0, hx]
  have zh : |val (zjV b x (word (smJ n 21))).1 - Z| ≤ 3 / 2 ^ 54 := by
    have := tri2 z.e (ng z.l)
    rw [show val (zjV b x (word (smJ n 21))).1 + val (zjV b x (word (smJ n 21))).2 - Z + -val (zjV b x (word (smJ n 21))).2 =
      val (zjV b x (word (smJ n 21))).1 - Z by ring] at this
    exact this.trans (by norm_num)
  obtain ⟨t1, t2, t3⟩ := horJ_spec (b := b) (Eh := EhJ) (by cases b; exacts [c.hor0, c.hor1]) at' z.fh zh Z1
  have H0 := hdOK_spec a0; have H2 := hdOK_spec a2; have H4 := hdOK_spec a4
  have m := polJ_ok b z Z1 H0 H2 H4 t1 t2
  have hd : ∀ {p : Binary64 × Binary64}, Pb p (val p.1 + val p.2) 1 (1 / 2 ^ 53) 0 → |val p.1 + val p.2| ≤ 1 + 1 / 2 ^ 53 := fun h => tri2 h.h h.l
  have r4 := tri2 (hd H4) (mul_le' Z1 t2)
  have r2 := tri2 (hd H2) (mul_le' Z1 r4)
  have r0 := tri2 (hd H0) (mul_le' Z1 r2)
  have R5 := r0.trans (show _ ≤ (5 : ℝ) by norm_num)
  have u := scale_ok b hP hX m R5 f2 (by rw [v2]; exact s0) (by rw [v2]; exact s1)
  rw [v2] at u
  have near := k (R := _) (by
    show |_ - rv 3 (headJ n) Z| ≤ _
    rw [show rv 3 (headJ n) Z = val (word (smJ n 0)) + val (word (smJ n 1)) + Z * (val (word (smJ n 2)) + val (word (smJ n 3)) +
      Z * (val (word (smJ n 4)) + val (word (smJ n 5)) + Z * rv 0 (tailJ n) Z)) from rfl]
    set r := val (horD b ((tailJ n).map word) (zjV b x (word (smJ n 21))).1)
    rw [show val (word (smJ n 0)) + val (word (smJ n 1)) + Z * (val (word (smJ n 2)) + val (word (smJ n 3)) + Z * (val (word (smJ n 4)) + val (word (smJ n 5)) + Z * r)) -
      (val (word (smJ n 0)) + val (word (smJ n 1)) + Z * (val (word (smJ n 2)) + val (word (smJ n 3)) + Z * (val (word (smJ n 4)) + val (word (smJ n 5)) + Z * rv 0 (tailJ n) Z))) =
      Z ^ 2 * (Z * (r - rv 0 (tailJ n) Z)) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Z ^ 2)]
    refine mul_le_mul_of_nonneg_left ((mul_le' Z1 t3).trans (by rw [one_mul])) (by positivity))
  have X0 : 0 < X := by linarith only [hP.1]
  have ef : (efJ : ℝ) / 2 ^ 200 = 30 / 2 ^ 70 := by rw [efJ]; push_cast; norm_num
  rw [ef] at e0
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have e1 := mul_le_mul_of_nonneg_left e0 X0.le
  have Xs : 0 < X * s := mul_pos X0 sp
  have Xs1 : X * s ≤ X := mul_le_of_le_one_right X0.le s1
  have e2 : 0 ≤ eR n (val x ^ 2) := by linarith only [e0, sp]
  refine ⟨?_, g0, e2, gg⟩
  have nr := mul_le_mul_of_nonneg_left near X0.le
  rw [← abs_of_pos X0, ← abs_mul, abs_of_pos X0, mul_sub] at nr
  exact (u.near nr).mono (by linarith only [Xs1]) (by linarith only [Xs1]) (by linarith only [e1, Xs])

end Mathri.Special.BesselN.F64
