/-
A row whose center is the double next to a zero of `F` (`Mathri.Special.F64.LogRow`), away from the zero: `topOK` checks it for
`d/2^s ≤ |z| ≤ b/2^s` in one go, where the check of a whole binade of `|z|` (`zeroOK`) fails for the largest `|z|` only by the
part of the binade that the row does not reach.
-/
module

public import Mathri.Special.F64.LogCell
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.F64.LogRow

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan Mathri.Erf Mathri.Poly FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The bounds of `d/2^s ≤ |z| ≤ b/2^s`, a multiple of `2^-54`. -/
def tpAV (s b d : ℕ) : SL.AV := ⟨b * 2 ^ (256 - s), d * 2 ^ (256 - s), 0, 0, 54⟩

private theorem tpAV_good {s b d : ℕ} (hs : s ≤ 256) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ (b : ℝ) / 2 ^ s)
    (hz' : (d : ℝ) / 2 ^ s ≤ |val z|) (hg : ∃ n : ℤ, val z * 2 ^ 54 = n) : (tpAV s b d).Good 1 z (val z) := by
  have e : ∀ b : ℕ, ((b * 2 ^ (256 - s) : ℕ) : ℝ) = (b : ℝ) / 2 ^ s * 2 ^ 256 := fun b => by
    have : (2 : ℝ) ^ 256 = 2 ^ (256 - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
    rw [this]; push_cast; field_simp
  refine ⟨fz, ?_, ?_, by simp [tpAV], fun _ => hg⟩
  · rw [SL.S_eq, one_pow, mul_one, show (tpAV s b d).m = b * 2 ^ (256 - s) from rfl, e]
    exact mul_le_mul_of_nonneg_right hz (by positivity)
  · rw [SL.S_eq, one_pow, mul_one, show (tpAV s b d).l = d * 2 ^ (256 - s) from rfl, e]
    exact mul_le_mul_of_nonneg_right hz' (by positivity)

/-- The check. -/
def topOK (D : Ser) (ws : List ℕ) (wc w0 w1 : ℕ) (C : RowCert) (m d Er Lm : ℕ) : Bool :=
  polyOK D ws C && geomOK wc w0 w1 C && bigOK D ws C && slopeOK ws C m &&
    decide (C.s ≤ 256 ∧ C.t ≤ 54 ∧ 0 < d ∧ C.u + C.v ≤ -d ∧ 0 ≤ D.e) &&
    rowKerOKW2 rowCfg (tpAV C.s C.b d) (tpAV C.s C.b d) ws 0 Er Lm &&
    decide (((Er : ℚ) / 2 ^ 256 + errC D ws C) * (2 ^ C.s / d) + errP C ≤
      1 / 2 ^ 54 * (m / 2 ^ 10 - errP C - (|(C.y : ℚ)| / 2 ^ 120 + (D.e + 1 / 2 ^ 108)) * (2 ^ C.s / d)))

/-- **A row beside a zero**, for `x` below it. -/
theorem top_ulp (b : Bool) {F : ℝ → ℝ} {D : Ser} (hF : LogFn F D) {T : List (BitVec 64)} {r : BitVec 32} {w0 w1 : ℕ}
    {C : RowCert} {m d Er Lm : ℕ} (h : topOK D (rowW T r r) (rwAt T r 12) w0 w1 C m d Er Lm = true)
    {x : Binary64} (fx : Fin64 x) (hx : 1 / 4 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x) (h1 : val x ≤ dq w1) :
    Fin64 (dirF b T r x) ∧ |val (dirF b T r x) - F (val x)| ≤ ulp (F (val x)) := by
  simp only [topOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hg⟩, hb⟩, hm⟩, hs, n8, hd, hud, he0⟩, hr⟩, hE⟩ := h
  have hx50 : 1 / 2 ^ 50 ≤ val x := le_trans (by norm_num) hx
  obtain ⟨fz, vz, z1, z2, -⟩ := geomOK_spec hg fx hx50 h0 h1
  set ws := rowW T r r
  set z := x - SL.word (rwAt T r 12)
  have hcz : 0 < (C.a : ℝ) / 2 ^ C.t + val z := by rw [vz]; linarith only [hx]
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
  have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hud' : (C.u : ℝ) + C.v ≤ -d := by exact_mod_cast hud
  have he0 : (0 : ℝ) ≤ D.e := by exact_mod_cast he0
  have hdz : (d : ℝ) / 2 ^ C.s ≤ |val z| := by
    have := z2.trans (div_le_div_of_nonneg_right hud' hs0.le)
    rw [neg_div] at this
    exact le_trans (by linarith only [this]) (neg_le_abs _)
  obtain ⟨hl, hz, hz1, k1, k3⟩ := polyOK_spec hF hp hcz z1 z2
  have g := tpAV_good hs fz hz hdz hgr
  obtain ⟨fs, fl, r1, -⟩ := kerW_close b rowCfg_ok (by norm_num) hl hr g g hz1
  rw [pow_zero, mul_one] at r1
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hsl := slopeOK_spec hm hz
  have hB := bigOK_spec hF hp hb hcz z1 z2
  rw [vz] at hB k1 k3
  refine sum_ulp (V := F (val x)) fs fl ?_ hB
  rw [show ∀ a b p : ℝ, a + b - p = (a + b - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))) +
      (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - p) from fun a b p => by ring]
  refine (abs_add_le _ _).trans ((add_le_add r1 k1).trans ?_)
  set P := pv (rowPoly ws) (val z)
  have low : (m : ℝ) / 2 ^ 10 * |val z| - |val z| * errP C - (|(C.y : ℝ)| / 2 ^ 120 + (D.e + 1 / 2 ^ 108)) ≤ |F (val x)| := by
    have e : P = F (val x) - (F (val x) - C.y / 2 ^ 120 - P) - C.y / 2 ^ 120 := by ring
    have t1 := abs_sub (F (val x) - (F (val x) - C.y / 2 ^ 120 - P)) ((C.y : ℝ) / 2 ^ 120)
    have t2 := abs_sub (F (val x)) (F (val x) - C.y / 2 ^ 120 - P)
    rw [← e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at t1
    linarith only [t1, t2, k3, hsl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num))
  have hw : 1 ≤ 2 ^ C.s / d * |val z| := by
    rw [div_le_iff₀ hs0] at hdz
    rw [div_mul_eq_mul_div, le_div_iff₀ hd0]; linarith only [hdz]
  have hA : 0 ≤ (Er : ℝ) / 2 ^ 256 + errC D ws C := by
    have : (0 : ℝ) ≤ errC D ws C := by unfold errC; push_cast; positivity
    positivity
  have hB : 0 ≤ |(C.y : ℝ)| / 2 ^ 120 + (D.e + 1 / 2 ^ 108) := by positivity
  have p1 := mul_le_mul_of_nonneg_left hw hA
  have p2 := mul_le_mul_of_nonneg_left hw hB
  have p3 := mul_le_mul_of_nonneg_right hE' (abs_nonneg (val z))
  linarith only [p1, p2, p3]

end Mathri.Special.F64.LogRow
