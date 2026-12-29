/-
The rows of `Mathri.Special.F64.LogRow` at work, for a function `F` on `x > 0`: with `c` the center of the row (its
word 12) and `z = x - c`, the sum of the kernel's pair (`dirF`) is within an ulp of `F(x)`

* on a row away from the zeros of `F` (`cellOK`, `cell_ulp`);
* on the row of a zero, whose center is the double next to it (`zero_ulp`): by the checks of `zeroOK` for each binade
  of `|z|`, and by the values on the 7 numbers next to the zero (`ptOK`).
-/
module

public import Mathri.Special.F64.LogRow
public import Mathri.Erf.F64.Row.Fn
public import Mathri.F64.Word
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.F64.LogRow

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Poly FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel's pair on the row at `r`, `z = x - c`. -/
def dirP (b : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  rowKerF b (rowW T r r) (x - SL.word (rwAt T r 12)) (x - SL.word (rwAt T r 12))

/-- Its sum. -/
def dirF (b : Bool) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 :=
  (dirP b T r x).1 + (dirP b T r x).2

/-! ## The geometry of a row -/

/-- The word `wc` is the center, and `z` is exact and in the interval of the checks for `dq w0 ≤ x ≤ dq w1`. -/
def geomOK (wc w0 w1 : ℕ) (C : RowCert) : Bool :=
  isFinW wc && decide (dq wc = (C.a : ℚ) / 2 ^ C.t) && decide (C.t ≤ 112) &&
    decide (dq wc = 0 ∨ dq w1 ≤ 2 * dq wc ∧ dq wc ≤ 2 * dq w0) && decide (dq w1 ≤ 2 ^ 60) &&
    decide (dq wc + ((C.u : ℚ) - C.v) / 2 ^ C.s ≤ dq w0) && decide (dq w1 ≤ dq wc + ((C.u : ℚ) + C.v) / 2 ^ C.s)

theorem geomOK_spec {wc w0 w1 : ℕ} {C : RowCert} (h : geomOK wc w0 w1 C = true) {x : Binary64} (fx : Fin64 x)
    (hx : 1 / 2 ^ 50 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (x - SL.word wc) ∧ (C.a : ℝ) / 2 ^ C.t + val (x - SL.word wc) = val x ∧
      ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val (x - SL.word wc) ∧ val (x - SL.word wc) ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s ∧
      ∃ k : ℤ, val (x - SL.word wc) * 2 ^ 112 = k := by
  simp only [geomOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hc⟩, ht⟩, hS⟩, h60⟩, u1⟩, u2⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq hf)
  replace fc : Fin64 (SL.word wc) := fc
  replace vc : val (SL.word wc) = dq wc := vc
  have hcR : (dq wc : ℝ) = (C.a : ℝ) / 2 ^ C.t := by rw [hc]; push_cast; rfl
  have u1' := (Rat.cast_le (K := ℝ)).2 u1
  have u2' := (Rat.cast_le (K := ℝ)).2 u2
  have h60' := (Rat.cast_le (K := ℝ)).2 h60
  push_cast at u1' u2' h60'
  have hx0 : 0 < val x := lt_of_lt_of_le (by positivity) hx
  have key : Fin64 (x - SL.word wc) ∧ val (x - SL.word wc) = val x - val (SL.word wc) := by
    rcases hS with h | ⟨s1, s2⟩
    · have hv : val (SL.word wc) = 0 := by rw [vc, h, Rat.cast_zero]
      refine sub_ex fx fc (by rw [hv, sub_zero]; exact onGrid_val fx) ?_
      rw [hv, sub_zero, abs_of_pos hx0]; linarith only [h1, h60']
    · have s1' := (Rat.cast_le (K := ℝ)).2 s1
      have s2' := (Rat.cast_le (K := ℝ)).2 s2
      push_cast at s1' s2'
      exact sub_sterb fx fc (by rw [vc]; linarith only [h1, s1']) (by rw [vc]; linarith only [h0, s2'])
        (by linarith only [h1, h60'])
  obtain ⟨fz, vz⟩ := key
  rw [vc] at vz
  refine ⟨fz, by rw [vz, hcR]; ring, by rw [vz]; linarith only [u1', h0], by rw [vz]; linarith only [u2', h1], ?_⟩
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fx) (-50) (by
    rw [abs_of_pos hx0]; refine le_trans (le_of_eq ?_) hx; norm_num)
  refine ⟨m * 2 ^ 10 - C.a * 2 ^ (112 - C.t), ?_⟩
  have e : (2 : ℝ) ^ 112 = 2 ^ (112 - C.t) * 2 ^ C.t := by rw [← pow_add, Nat.sub_add_cancel ht]
  rw [vz, hcR, sub_mul, hm]
  push_cast
  congr 1
  · norm_num; ring
  · rw [e]; field_simp

/-! ## Away from the zeros -/

/-- `|F| ≤ 2^60` on the row. -/
def bigOK (D : Ser) (ws : List ℕ) (C : RowCert) : Bool :=
  decide (|(C.y : ℚ)| / 2 ^ 120 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + (D.e + 1 / 2 ^ 108) + C.b / 2 ^ C.s * errP C ≤
    2 ^ 60)

theorem bigOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {ws : List ℕ} {C : RowCert} (hp : polyOK D ws C = true)
    (h : bigOK D ws C = true) {z : Binary64} (hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z)
    (h1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s) :
    |F ((C.a : ℝ) / 2 ^ C.t + val z)| ≤ 2 ^ 60 := by
  obtain ⟨-, hz, -, -, k3⟩ := polyOK_spec hF hp hcz h1 h2
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz hP0
  have hPa := abs_pv_le (r := C.b / 2 ^ C.s) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  set V := F ((C.a : ℝ) / 2 ^ C.t + val z)
  set p := pv (rowPoly ws) (val z)
  have e : V = (V - C.y / 2 ^ 120 - p) + (C.y : ℝ) / 2 ^ 120 + p := by ring
  have t1 := abs_add_le ((V - C.y / 2 ^ 120 - p) + (C.y : ℝ) / 2 ^ 120) p
  have t2 := abs_add_le (V - C.y / 2 ^ 120 - p) ((C.y : ℝ) / 2 ^ 120)
  rw [← e] at t1
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t2
  linarith only [t1, t2, k3, m1, h', hPa]

/-- The last addition. -/
theorem sum_ulp {s l : Binary64} {V : ℝ} (fs : Fin64 s) (fl : Fin64 l) (h : |val s + val l - V| ≤ 1 / 2 ^ 54 * |V|)
    (hV : |V| ≤ 2 ^ 60) : Fin64 (s + l) ∧ |val (s + l) - V| ≤ ulp V := by
  have h1 := abs_le_of_sub h
  obtain ⟨f, v⟩ := add_ok fs fl (by linarith only [h1, hV])
  refine ⟨f, ?_⟩
  rw [v]
  have hu := ulp_ge V
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  exact faithful (by linarith only [h, hu])

/-- The check of a row for `dq w0 ≤ x ≤ dq w1`. -/
def cellOK (D : Ser) (ws : List ℕ) (wc w0 w1 : ℕ) (C : RowCert) : Bool :=
  rowOK D ws C && geomOK wc w0 w1 C && bigOK D ws C && decide (2 ^ 54 * C.E ≤ C.lo)

/-- **A row.** -/
theorem cell_ulp (b : Bool) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {T : List (BitVec 64)} {r : BitVec 32} {w0 w1 : ℕ}
    {C : RowCert} (h : cellOK D (rowW T r r) (rwAt T r 12) w0 w1 C = true) {x : Binary64} (fx : Fin64 x)
    (hx : 1 / 2 ^ 50 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (dirF b T r x) ∧ |val (dirF b T r x) - F (val x)| ≤ ulp (F (val x)) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hg⟩, hb⟩, hE⟩ := h
  obtain ⟨fz, vz, z1, z2, hz⟩ := geomOK_spec hg fx hx h0 h1
  have hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val (x - SL.word (rwAt T r 12)) := by
    rw [vz]; exact lt_of_lt_of_le (by positivity) hx
  have hp : polyOK D (rowW T r r) C = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.1.1
  have hB := bigOK_spec hF hp hb hcz z1 z2
  obtain ⟨k1, k2, k3, -, k5⟩ := rowOK_spec hF b hr fz hz hcz z1 z2
  rw [vz] at hB k3 k5
  refine sum_ulp k1 k2 (k3.trans ?_) hB
  have hE' : (2 : ℝ) ^ 54 * C.E ≤ C.lo := by exact_mod_cast hE
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k5 (by norm_num))
  linarith only [hE']

/-! ## A factor near `1` -/

/-- The check of a row for `dq w0 ≤ x ≤ dq w1` where `F` is a factor between `3/4` and `5/4`: an error of
`5/2^57` relatively. -/
def farOK (D : Ser) (ws : List ℕ) (wc w0 w1 : ℕ) (C : RowCert) : Bool :=
  rowOK D ws C && geomOK wc w0 w1 C && decide (2 ^ 57 * C.E ≤ 5 * C.lo) && decide (3 * 2 ^ 98 ≤ C.lo) &&
    decide (C.Lm ≤ 2 ^ 247) && decide (0 ≤ C.y) &&
    decide (|(C.y : ℚ)| / 2 ^ 120 + pabs (rowPoly ws) (C.b / 2 ^ C.s) + (D.e + 1 / 2 ^ 108) + C.b / 2 ^ C.s * errP C ≤ 5 / 4)

/-- **A row of a factor.** -/
theorem far_cell (b : Bool) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {T : List (BitVec 64)} {r : BitVec 32} {w0 w1 : ℕ}
    {C : RowCert} (h : farOK D (rowW T r r) (rwAt T r 12) w0 w1 C = true) {x : Binary64} (fx : Fin64 x)
    (hx : 1 / 2 ^ 50 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (dirP b T r x).1 ∧ Fin64 (dirP b T r x).2 ∧
      |val (dirP b T r x).1 + val (dirP b T r x).2 - F (val x)| ≤ 5 / 2 ^ 57 * F (val x) ∧
      |val (dirP b T r x).2| ≤ 1 / 2 ^ 9 ∧ 3 / 4 ≤ F (val x) ∧ F (val x) ≤ 5 / 4 := by
  simp only [farOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hr, hg⟩, hE⟩, hlo⟩, hL⟩, hy⟩, hb⟩ := h
  obtain ⟨fz, vz, z1, z2, hz⟩ := geomOK_spec hg fx hx h0 h1
  have hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val (x - SL.word (rwAt T r 12)) := by
    rw [vz]; exact lt_of_lt_of_le (by positivity) hx
  have hp : polyOK D (rowW T r r) C = true := by
    simp only [rowOK, Bool.and_eq_true] at hr; exact hr.1.1.1
  obtain ⟨k1, k2, k3, k4, k5⟩ := rowOK_spec hF b hr fz hz hcz z1 z2
  obtain ⟨-, hz', -, -, p3⟩ := polyOK_spec hF hp hcz z1 z2
  rw [vz] at k3 k5 p3
  have hE' : (2 : ℝ) ^ 57 * C.E ≤ 5 * C.lo := by exact_mod_cast hE
  have hlo' : (3 : ℝ) * 2 ^ 98 ≤ C.lo := by exact_mod_cast hlo
  have hL' : (C.Lm : ℝ) ≤ 2 ^ 247 := by exact_mod_cast hL
  have hy' : (0 : ℝ) ≤ C.y := by exact_mod_cast hy
  have h' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at h'
  rw [abs_of_nonneg hy'] at h'
  have hP0 : (0 : ℝ) ≤ errP C := by unfold errP; push_cast; positivity
  have m1 := mul_le_mul_of_nonneg_right hz' hP0
  have hPa := abs_pv_le (r := C.b / 2 ^ C.s) (s := val (x - SL.word (rwAt T r 12))) (by push_cast; exact hz')
    (rowPoly (rowW T r r))
  obtain ⟨a1, a2⟩ := abs_le.1 p3
  obtain ⟨a3, a4⟩ := abs_le.1 hPa
  have hF34 : 3 / 4 ≤ |F (val x)| := by
    refine le_trans ?_ k5
    rw [le_div_iff₀ (by positivity)]; norm_num at hlo' ⊢; linarith only [hlo']
  have hpos : 0 < F (val x) := by
    rcases lt_or_ge 0 (F (val x)) with h | h
    · exact h
    · -- then `y/2^120` is below `|p|` and the errors, and `|F|` too
      rw [abs_of_nonpos h] at hF34 k5
      have hc : (0 : ℝ) ≤ C.y / 2 ^ 120 := by positivity
      exfalso
      have hlo2 := (Rat.cast_le (K := ℝ)).2 (show (C.lo : ℚ) / 2 ^ 100 + (D.e + 1 / 2 ^ 108) +
        pabs (rowPoly (rowW T r r)) (C.b / 2 ^ C.s) + C.b / 2 ^ C.s * errP C ≤ |(C.y : ℚ)| / 2 ^ 120 by
          simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hr.2 with h0 | h0
          · rw [h0] at hlo; exact absurd hlo (by norm_num)
          · exact h0)
      push_cast at hlo2
      rw [abs_of_nonneg hy'] at hlo2
      have : (0 : ℝ) < C.lo / 2 ^ 100 := by
        have : (0 : ℝ) < C.lo := lt_of_lt_of_le (by positivity) hlo'
        positivity
      linarith only [hlo2, a1, a3, m1, this, h]
  rw [abs_of_pos hpos] at k5 hF34
  refine ⟨k1, k2, k3.trans ?_, k4.trans ?_, hF34, by linarith only [a2, a4, m1, h']⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left k5 (by norm_num))
    linarith only [hE']
  · refine (div_le_div_of_nonneg_right hL' (by positivity)).trans (by norm_num)

/-! ## The row of a zero -/

/-- The value at a rational. -/
def evQ : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: p, q => a + q * evQ p q

theorem ev_cast : ∀ (p : List ℤ) (q : ℚ), ev p (q : ℝ) = (evQ p q : ℝ)
  | [], q => by simp [ev, evQ]
  | a :: p, q => by simp only [ev, evQ, ev_cast p q]; push_cast; ring

/-- `F` at the rational `q` is within `δ` of `Y`. -/
def valOK (D : Ser) (q Y δ : ℚ) : Bool :=
  decide (0 < q ∧ q ≤ D.X) &&
    if D.lam = 0 then decide (|evQ D.U q / 2 ^ D.P - Y| + D.e ≤ δ)
    else (fun I : RationalInterval => decide (|D.lam * I.lo + evQ D.U q / 2 ^ D.P - Y| + |(D.lam : ℚ)| * (I.hi - I.lo) + D.e ≤ δ))
      (Enclosure.BinaryGrid.log q 110 240)

theorem valOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {q Y δ : ℚ} (h : valOK D q Y δ = true) :
    |F q - Y| ≤ δ := by
  unfold valOK at h
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨hq, hX⟩ := of_decide_eq_true h0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have k := hF q hq' (by exact_mod_cast hX)
  rw [ev_cast] at k
  split_ifs at h with hl
  · have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at h'
    rw [hl, Int.cast_zero, zero_mul, sub_zero] at k
    have := abs_sub_le (F q) (evQ D.U q / 2 ^ D.P) Y
    linarith only [this, k, h']
  · have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
    push_cast at h'
    obtain ⟨c1, c2⟩ := Enclosure.BinaryGrid.contains_log q 110 240 hq
    set I := Enclosure.BinaryGrid.log q 110 240
    set l := Real.log (q : ℝ)
    have t1 := abs_add_le (F q - D.lam * l - evQ D.U q / 2 ^ D.P)
      ((D.lam * I.lo + evQ D.U q / 2 ^ D.P - Y) + D.lam * (l - I.lo))
    have t2 := abs_add_le (D.lam * I.lo + (evQ D.U q : ℝ) / 2 ^ D.P - Y) (D.lam * (l - I.lo))
    rw [show (F q - D.lam * l - evQ D.U q / 2 ^ D.P) + ((D.lam * I.lo + evQ D.U q / 2 ^ D.P - Y) + D.lam * (l - I.lo)) =
      F q - Y by ring] at t1
    have t3 : |(D.lam : ℝ) * (l - I.lo)| ≤ |(D.lam : ℝ)| * (I.hi - I.lo) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [c1] : 0 ≤ l - I.lo)]
      exact mul_le_mul_of_nonneg_left (by linarith only [c2]) (abs_nonneg _)
    linarith only [t1, t2, t3, k, h']

/-- The result `wr` on the number `wx`: within `2^-53·|F|`, from `Y ≈ 2^130·F`. -/
def ptOK (D : Ser) (wx wr : ℕ) (Y : ℤ) : Bool :=
  isFinW wx && isFinW wr && valOK D (dq wx) (Y / 2 ^ 130) (1 / 2 ^ 120) &&
    decide (|dq wr - Y / 2 ^ 130| + 1 / 2 ^ 120 ≤ 1 / 2 ^ 53 * (|(Y : ℚ) / 2 ^ 130| - 1 / 2 ^ 120))

theorem ptOK_spec {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {wx wr : ℕ} {Y : ℤ} (h : ptOK D wx wr Y = true) {x y : Binary64}
    (hx : x = ExecFloat.Binary.ofNatBits wx) (hy : y = ExecFloat.Binary.ofNatBits wr) :
    Fin64 y ∧ |val y - F (val x)| ≤ ulp (F (val x)) := by
  simp only [ptOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨fx, fr⟩, hv⟩, h5⟩ := h
  obtain ⟨-, vx⟩ := of_decodes (decodes_dq fx)
  obtain ⟨fy, vy⟩ := of_decodes (decodes_dq fr)
  rw [← hx] at vx; rw [← hy] at fy vy
  have hp := valOK_spec hF hv
  rw [← vx] at hp
  have h5' := (Rat.cast_le (K := ℝ)).2 h5
  push_cast at h5' hp
  rw [← vy] at h5'
  refine ⟨fy, ?_⟩
  have hu := ulp_ge (F (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have t1 := abs_sub_le (val y) ((Y : ℝ) / 2 ^ 130) (F (val x))
  rw [abs_sub_comm ((Y : ℝ) / 2 ^ 130)] at t1
  have t2 := abs_sub_abs_le_abs_sub ((Y : ℝ) / 2 ^ 130) (F (val x))
  rw [abs_sub_comm ((Y : ℝ) / 2 ^ 130)] at t2
  linarith only [t1, t2, hp, h5', hu]

/-- What the row of a zero needs besides: the numbers 4 steps away from the center are at least `2^-52` away. -/
def nextOK (wc : ℕ) (C : RowCert) : Bool :=
  decide (2 ^ 52 + 4 ≤ wc ∧ wc + 4 < 2 ^ 63) && isFinW (wc - 4) && isFinW (wc + 4) && isFinW wc &&
    decide (1 / 2 ^ 52 ≤ dq (wc + 4) - dq wc) && decide (1 / 2 ^ 52 ≤ dq wc - dq (wc - 4)) && decide (C.t ≤ 54)

theorem wordAbs_dq {w : ℕ} (hf : isFinW w = true) (h0 : 2 ^ 52 ≤ w) (h1 : w < 2 ^ 63) : wordAbs w = dq w := by
  obtain ⟨f, v⟩ := of_decodes (decodes_dq hf)
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
    toNatBits_ofNatBits_lt _ (by omega)
  have h := val_word f (by rw [hw]; omega)
  rw [hw, v, ite_eq_left h1, one_mul, Nat.mod_eq_of_lt h1] at h
  exact h.symm

/-- A binade of `|z|`. -/
private theorem binade {z : ℝ} {k0 : ℕ} (h0 : 1 / 2 ^ 52 ≤ |z|) (h1 : |z| ≤ 1 / 2 ^ k0) (hk : 1 ≤ k0) (hk2 : k0 ≤ 51) :
    ∃ i < 52 - k0, 1 / 2 ^ (k0 + i + 1) ≤ |z| ∧ |z| ≤ 1 / 2 ^ (k0 + i) := by
  have hz0 : 0 < |z| := lt_of_lt_of_le (by positivity) h0
  have hz1 : |z| ≤ 1 := h1.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  obtain ⟨k, hk1, hk3⟩ := exists_nat_pow_near_of_lt_one hz0 hz1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have a1 : k0 ≤ k := by
    by_contra hc
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (show k + 1 ≤ k0 by omega)
    rw [one_div_pow (2 : ℝ) k0] at this
    linarith only [this, h1, hk1]
  have a2 : k ≤ 52 := by
    by_contra hc
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (show 53 ≤ k by omega)
    rw [one_div_pow (2 : ℝ) 53] at this
    norm_num at this h0
    linarith only [this, h0, hk3]
  rw [one_div_pow] at hk1 hk3
  rcases eq_or_lt_of_le a2 with h | h
  · refine ⟨51 - k0, by omega, ?_, ?_⟩
    · rw [show k0 + (51 - k0) + 1 = 52 by omega]; exact h0
    · rw [show k0 + (51 - k0) = 51 by omega]
      rw [h] at hk3; exact hk3.trans (by norm_num)
  · exact ⟨k - k0, by omega, by rw [show k0 + (k - k0) + 1 = k + 1 by omega]; exact hk1.le,
      by rw [show k0 + (k - k0) = k by omega]; exact hk3⟩

/-- The checks of the row of a zero, all but those of `zeroOK` and `ptOK`. -/
def zrowOK (D : Ser) (ws : List ℕ) (wc w0 w1 : ℕ) (C : RowCert) (m k0 : ℕ) : Bool :=
  polyOK D ws C && geomOK wc w0 w1 C && bigOK D ws C && slopeOK ws C m && nextOK wc C &&
    decide (1 ≤ k0 ∧ k0 ≤ 51 ∧ C.b * 2 ^ k0 ≤ 2 ^ C.s)

/-- **The row of a zero.** -/
theorem zero_ulp (b : Bool) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {T : List (BitVec 64)} {r : BitVec 32} {w0 w1 : ℕ}
    {C : RowCert} {m k0 : ℕ} (h : zrowOK D (rowW T r r) (rwAt T r 12) w0 w1 C m k0 = true) {Z : List (ℕ × ℕ)}
    (hZ : ∀ i < 52 - k0, zeroOK D (rowW T r r) C m (k0 + i) (Z.getD i (0, 0)).1 (Z.getD i (0, 0)).2 = true)
    {R : List ℕ} {Y : List ℤ}
    (hR : ∀ n < 7, ExecFloat.Binary.toNatBits (dirF b T r (ExecFloat.Binary.ofNatBits (rwAt T r 12 - 3 + n))) = R.getD n 0)
    (hY : ∀ n < 7, ptOK D (rwAt T r 12 - 3 + n) (R.getD n 0) (Y.getD n 0) = true)
    {x : Binary64} (fx : Fin64 x) (hx : 1 / 4 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (dirF b T r x) ∧ |val (dirF b T r x) - F (val x)| ≤ ulp (F (val x)) := by
  simp only [zrowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hg⟩, hb⟩, hs⟩, hn⟩, hk1, hk2, hk3⟩ := h
  have hx50 : 1 / 2 ^ 50 ≤ val x := le_trans (by norm_num) hx
  obtain ⟨fz, vz, z1, z2, -⟩ := geomOK_spec hg fx hx50 h0 h1
  simp only [nextOK, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := hn
  have hcq : (dq (rwAt T r 12) : ℝ) = (C.a : ℝ) / 2 ^ C.t := by
    simp only [geomOK, Bool.and_eq_true, decide_eq_true_eq] at hg
    rw [hg.1.1.1.1.1.2]; push_cast; rfl
  set wc := rwAt T r 12
  set z := x - SL.word wc with hzd
  by_cases hsm : |val z| < 1 / 2 ^ 52
  · -- one of the 7 numbers
    obtain ⟨s1, s2⟩ := abs_lt.1 hsm
    have n6' := (Rat.cast_le (K := ℝ)).2 n6
    have n7' := (Rat.cast_le (K := ℝ)).2 n7
    push_cast at n6' n7'
    rw [← wordAbs_dq n4 (by omega) (by omega)] at n6'
    rw [← wordAbs_dq n3 (by omega) (by omega)] at n7'
    have hx0 : 0 < val x := by linarith only [hx]
    have hsg : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hc
      have := (val_word_sign x fx).2.1 (not_lt.1 hc); linarith only [this, hx0]
    obtain ⟨-, c2, c3⟩ := word_cmp fx (c := wc + 4) (by omega)
    obtain ⟨d1, d2, -⟩ := word_cmp fx (c := wc - 4) (by omega)
    rw [Nat.mod_eq_of_lt hsg, abs_of_pos hx0] at c2 c3 d1 d2
    have hub : ExecFloat.Binary.toNatBits x < wc + 4 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (wc + 4) with h | h | h
      · exact h
      · have := c2 h; linarith only [this, n6', hcq, vz, s2]
      · have := c3 h; linarith only [this, n6', hcq, vz, s2]
    have hlb : wc - 4 < ExecFloat.Binary.toNatBits x := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) (wc - 4) with h | h | h
      · have := d1 h; linarith only [this, n7', hcq, vz, s1]
      · have := d2 h; linarith only [this, n7', hcq, vz, s1]
      · exact h
    obtain ⟨n, hn7, hn⟩ : ∃ n < 7, ExecFloat.Binary.toNatBits x = wc - 3 + n :=
      ⟨ExecFloat.Binary.toNatBits x - (wc - 3), by omega, by omega⟩
    have ex : x = ExecFloat.Binary.ofNatBits (wc - 3 + n) := by rw [← hn, ExecFloat.Binary.ofNatBits_toNatBits]
    refine ptOK_spec hF (hY n hn7) ex ?_
    rw [← hR n hn7, ← ex, ExecFloat.Binary.ofNatBits_toNatBits]
  · have hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z := by rw [vz]; linarith only [hx]
    obtain ⟨-, hz, -, -, -⟩ := polyOK_spec hF hp hcz z1 z2
    have hzk : |val z| ≤ 1 / 2 ^ k0 := by
      refine hz.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (C.b : ℝ) * 2 ^ k0 ≤ 2 ^ C.s := by exact_mod_cast hk3
      linarith only [this]
    obtain ⟨i, hi, i1, i2⟩ := binade (not_lt.1 hsm) hzk hk1 hk2
    have hgr : ∃ n : ℤ, val z * 2 ^ 54 = n := by
      obtain ⟨m', hm⟩ := exists_int_of_le (onGrid_val fx) (-2) (by
        rw [abs_of_pos (by linarith only [hx])]; refine le_trans (le_of_eq ?_) hx; norm_num)
      refine ⟨m' - C.a * 2 ^ (54 - C.t), ?_⟩
      have e : (2 : ℝ) ^ 54 = 2 ^ (54 - C.t) * 2 ^ C.t := by rw [← pow_add, Nat.sub_add_cancel n8]
      rw [show val z = val x - (C.a : ℝ) / 2 ^ C.t by rw [← vz]; ring, sub_mul, hm]
      push_cast
      congr 1
      · norm_num; ring
      · rw [e]; field_simp
    obtain ⟨g1, g2, g3⟩ := zeroOK_spec hF b hp hs (hZ i hi) fz hgr i2 i1 hcz z1 z2
    have hB := bigOK_spec hF hp hb hcz z1 z2
    rw [vz] at g3 hB
    exact sum_ulp g1 g2 g3 hB

/-! ## The row by the top bits of the word -/

/-- The start of the row `j`. -/
def rowS (j : ℕ) : BitVec 32 := BitVec.ofNat 32 j <<< 4

/-- `x` between the ends of its interval. -/
theorem top_bounds {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) {n : ℕ} (hn : ExecFloat.Binary.toNatBits x / 2 ^ 48 = n)
    (h1 : 16 ≤ n) (f0 : isFinW (n * 2 ^ 48) = true) (f1 : isFinW ((n + 1) * 2 ^ 48) = true) :
    (dq (n * 2 ^ 48) : ℝ) ≤ val x ∧ val x ≤ dq ((n + 1) * 2 ^ 48) := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x fx).2.1 (not_lt.1 h); linarith only [this, h0]
  obtain ⟨c1, c2, -⟩ := word_cmp fx (c := n * 2 ^ 48) (by omega)
  rw [Nat.mod_eq_of_lt hs, abs_of_pos h0, wordAbs_dq f0 (by omega) (by omega)] at c1 c2
  have hl : (dq (n * 2 ^ 48) : ℝ) ≤ val x := by
    have := word_ge fx (c := n * 2 ^ 48) (by omega) (by rw [Nat.mod_eq_of_lt hs]; omega)
    rwa [wordAbs_dq f0 (by omega) (by omega), abs_of_pos h0] at this
  refine ⟨hl, ?_⟩
  by_cases he : (n + 1) * 2 ^ 48 < 2 ^ 63
  · obtain ⟨d1, -, -⟩ := word_cmp fx (c := (n + 1) * 2 ^ 48) (by omega)
    rw [Nat.mod_eq_of_lt hs, abs_of_pos h0, wordAbs_dq f1 (by omega) he] at d1
    exact (d1 (by omega)).le
  · -- the top interval is not finite
    exfalso
    have : (n + 1) * 2 ^ 48 = 2 ^ 63 := by omega
    have hf := (fin_iff_word64 x).1 fx
    omega

end Mathri.Special.F64.LogRow
