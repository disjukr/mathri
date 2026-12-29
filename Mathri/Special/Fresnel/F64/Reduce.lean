/-
The reduction of the binary64 Fresnel integrals: `a² = N + (G + l)` with `N` the nearest integer, known modulo 4, `G`
within `2^-53` of the program's `g` (`redF_spec` below `2^21`, `redI_spec` from there on).
-/
module

public import Mathri.Special.Fresnel.F64.Kit
import Mathri.Special.Fresnel.F64.Tiny
import Mathri.Pi.F64.Mod1.Red
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Fresnel.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.Fresnel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset

set_option exponentiation.threshold 2000

/-- What a reduction gives. -/
structure RedOK (a : ℝ) (q : Binary64 × Binary64 × BitVec 64) (N : ℤ) (G : ℝ) : Prop where
  fg : Fin64 q.1
  fl : Fin64 q.2.1
  n : (q.2.2.toNat : ℤ) % 4 = N % 4
  sq : a ^ 2 = N + (G + val q.2.1)
  hG : |G| ≤ 1 / 2
  g : |val q.1 - G| ≤ 1 / 2 ^ 53

/-! ## Below `2^21` -/

private def sqAV : SL.AV := ⟨2 ^ 277 - 2 ^ 224, 47 * 2 ^ 253, 0, 0, 50⟩

private theorem run_sq : (avAt oneCfg sqOps [sqAV] 0).isSome = true ∧ erOK oneCfg sqOps [sqAV] 0 0 0 = true ∧ erOK oneCfg sqOps [sqAV] 1 0 0 = true ∧
    erOK oneCfg sqOpsN [sqAV] 0 0 0 = true ∧ erOK oneCfg sqOpsN [sqAV] 1 0 0 = true := by decide +kernel

private theorem idQ (a : Binary64) (A : ℝ) :
    ((SL.irun sqOps [a] [A]).getD 1 0 = val (a * a) ∧ (SL.irun sqOps [a] [A]).getD 0 0 = A * A - val (a * a)) ∧
      (SL.irun sqOpsN [a] [A]).getD 1 0 = val (a * a) ∧ (SL.irun sqOpsN [a] [A]).getD 0 0 = A * A - val (a * a) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [sqOps, sqOpsN, SL.irun, SL.Op.ideal, SL.Arg.ideal, SL.Arg.get, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append]

/-- `a²` as `h + l`. -/
theorem sqF_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 47 / 8 ≤ val a) (h1 : val a ≤ 2 ^ 21 - 1 / 2 ^ 32) :
    Fin64 (sqF b a).1 ∧ Fin64 (sqF b a).2 ∧ val (sqF b a).1 = Model.roundAt fmt (val a ^ 2) ∧ val (sqF b a).1 + val (sqF b a).2 = val a ^ 2 := by
  have a0 : 0 < val a := by linarith only [h0]
  have g : SL.Goods 1 [sqAV] [a] [val a] := by
    refine ⟨good_of fa ?_ ?_ ?_ (fun _ => ?_), trivial⟩
    · rw [abs_of_pos a0, Nat.cast_sub (by norm_num)]; push_cast; norm_num at h1 ⊢; linarith only [h1]
    · rw [abs_of_pos a0]; push_cast; norm_num; linarith only [h0]
    · rw [sub_self, abs_zero, zero_mul]; exact Nat.cast_nonneg _
    · obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) 2 (by rw [abs_of_pos a0]; norm_num; linarith only [h0])
      refine ⟨n, ?_⟩
      rw [hn, mul_assoc, show (2 : ℝ) ^ (2 - 52 : ℤ) * 2 ^ 50 = 1 by norm_num, mul_one]
  have hb : val a * val a = val a ^ 2 := by ring
  have b2 : |val a * val a| ≤ 2 ^ 64 := by
    rw [hb, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ a0.le (h1.trans (by norm_num)) 2 : val a ^ 2 ≤ (2 ^ 21) ^ 2).trans (by norm_num)
  obtain ⟨-, v⟩ := mul_ok fa fa b2
  rw [hb] at v
  cases b
  · obtain ⟨f1, v1⟩ := ex_spec oneCfg_ok run_sq.2.2.2.2 g
    obtain ⟨f2, v2⟩ := ex_spec oneCfg_ok run_sq.2.2.2.1 g
    rw [(idQ a (val a)).2.1] at v1
    rw [(idQ a (val a)).2.2] at v2
    exact ⟨f1, f2, v1.trans v, by show val (out sqOpsN [a] 1) + val (out sqOpsN [a] 0) = _; rw [v1, v2]; ring⟩
  · obtain ⟨f1, v1⟩ := ex_spec oneCfg_ok run_sq.2.2.1 g
    obtain ⟨f2, v2⟩ := ex_spec oneCfg_ok run_sq.2.1 g
    rw [(idQ a (val a)).1.1] at v1
    rw [(idQ a (val a)).1.2] at v2
    exact ⟨f1, f2, v1.trans v, by show val (out sqOps [a] 1) + val (out sqOps [a] 0) = _; rw [v1, v2]; ring⟩

/-- **The reduction below `2^21`**: exact. -/
theorem redF_spec (b : Bool) {a : Binary64} (fa : Fin64 a) (h0 : 47 / 8 ≤ val a) (h1 : val a ≤ 2 ^ 21 - 1 / 2 ^ 32) :
    ∃ N : ℤ, RedOK (val a) (redF b a) N (val (redF b a).1) ∧ |val (redF b a).2.1| ≤ 1 / 2 ^ 12 ∧ ∃ k : ℤ, val (redF b a).1 * 2 ^ 48 = k := by
  obtain ⟨f1, f2, v1, v2⟩ := sqF_spec b fa h0 h1
  have a0 : 0 < val a := by linarith only [h0]
  have lo : 34 ≤ val a ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h0 2)
  have hi : val a ^ 2 < 2 ^ 42 := by
    have : val a < 2 ^ 21 := h1.trans_lt (by norm_num)
    exact (pow_lt_pow_left₀ this a0.le (by norm_num)).trans_le (by norm_num)
  obtain ⟨E, e1, e2⟩ := exists_binade (v := val a ^ 2) (by linarith only [lo])
  rw [abs_of_nonneg (sq_nonneg _)] at e1 e2
  have E1 : E ≤ 41 := by
    by_contra c
    have : (2 : ℝ) ^ (42 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this hi; linarith only [this, hi, e1]
  have E0 : 5 ≤ E := by
    by_contra c
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (5 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, lo, e2]
  obtain ⟨r1, m, hm⟩ := round_near (val a ^ 2) E (by omega) (by rw [abs_of_nonneg (sq_nonneg _)]; exact e1) (by rw [abs_of_nonneg (sq_nonneg _)]; exact e2)
  rw [← v1] at r1 hm
  have r2 : |val (sqF b a).2| ≤ 1 / 2 ^ 12 := by
    rw [show val (sqF b a).2 = -(val (sqF b a).1 - val a ^ 2) by linarith only [v2], abs_neg]
    exact r1.trans ((zpow_le_zpow_right₀ (by norm_num) (by omega : E - 53 ≤ -12)).trans (by norm_num))
  obtain ⟨r3, r4⟩ := abs_le.1 r2
  norm_num at r3 r4 hi
  obtain ⟨K, k1, k2, k3, k4, -⟩ := Mathri.Pi.Mod1D.red_exact false f1
    (.inr (le_trans (by norm_num : (2 : ℝ) ^ (-150 : ℤ) ≤ 1) ((le_abs_self _).trans' (by linarith only [v2, r4, lo]))))
    (by rw [abs_of_nonneg (by linarith only [v2, r4, lo])]; norm_num; linarith only [v2, r3, hi])
  rw [show (2 : ℝ) ^ Mathri.Pi.Mod1D.stepE false = 1 from zpow_zero 2, mul_one] at k3 k4
  have eg : (redF b a).1 = (sqF b a).1 - ((sqF b a).1 + f64w (Mathri.Pi.Mod1D.wShift false) - f64w (Mathri.Pi.Mod1D.wShift false)) := rfl
  rw [← eg] at k2 k3
  refine ⟨K, ⟨k2, f2, ?_, ?_, ?_, ?_⟩, r2, ?_⟩
  · rw [← k1]; exact congrArg (fun n : ℕ => (n : ℤ) % 4) (sp64_bits _)
  · show val a ^ 2 = K + (val (redF b a).1 + val (sqF b a).2)
    rw [k3]; linarith only [v2]
  · rw [k3]; exact k4
  · rw [sub_self, abs_zero]; positivity
  · refine ⟨m * 2 ^ (E - 4).toNat - K * 2 ^ 48, ?_⟩
    rw [k3, hm, sub_mul, mul_assoc]
    have : (2 : ℝ) ^ (E - 52) * 2 ^ 48 = 2 ^ (E - 4).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact congrArg (fun z : ℤ => (2 : ℝ) ^ z) (by omega)
    rw [this]; push_cast; ring

/-! ## From `2^21` on -/

private theorem sqW_nat {ax : BitVec 64} {E f : ℕ} (hf : f < 2 ^ 52) (hA : ax.toNat = E * 2 ^ 52 + f) (E0 : 1044 ≤ E) (E1 : E ≤ 1075) :
    (sqW ax).toNat = (2 ^ 52 + f) ^ 2 * 2 ^ (2 * E - 2088) % 2 ^ 64 := by
  have mw := man_word ax (e := 1) 0x0010000000000000#64 (by decide)
  rw [hA, show (E * 2 ^ 52 + f) % 2 ^ 52 = f by omega, mul_one] at mw
  have s1 : (ax >>> 52).toNat = E := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hA]; omega
  have s2 : ((ax >>> 52) * 2#64 - 2088#64).toNat % 64 = 2 * E - 2088 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, s1]; simp only [BitVec.toNat_ofNat]; omega
  unfold sqW
  rw [s2, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, mw, Nat.mod_mul_mod, sq]

private theorem w64_val : Fin64 (d64 w64) ∧ val (d64 w64) = 2 ^ (-64 : ℤ) := by
  have h := pow_val (n := 959) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The integers of the reduction. -/
private theorem split_Z (Z : ℕ) (w : BitVec 64) (hw : w.toNat = Z % 2 ^ 64) :
    ∃ c : ℤ, ((((w + 0x2000000000000000#64) >>> 62).toNat : ℕ) : ℤ) % 4 = ((Z / 2 ^ 62 : ℕ) + c) % 4 ∧
      (w <<< 2).toInt = 4 * ((Z % 2 ^ 62 : ℕ) : ℤ) - c * 2 ^ 64 ∧ |(w <<< 2).toInt| ≤ 2 ^ 63 := by
  have e1 : ((w + 0x2000000000000000#64) >>> 62).toNat = (Z % 2 ^ 64 + 2 ^ 61) % 2 ^ 64 / 2 ^ 62 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hw]; rfl
  have e2 : (w <<< 2).toNat = Z % 2 ^ 64 * 4 % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hw]
  have e3 : (w <<< 2).toInt = if 2 * (Z % 2 ^ 64 * 4 % 2 ^ 64) < 2 ^ 64 then ((Z % 2 ^ 64 * 4 % 2 ^ 64 : ℕ) : ℤ) else
      ((Z % 2 ^ 64 * 4 % 2 ^ 64 : ℕ) : ℤ) - 2 ^ 64 := by rw [BitVec.toInt_eq_toNat_cond, e2]; rfl
  rw [e1, e3]
  refine ⟨if Z % 2 ^ 62 < 2 ^ 61 then 0 else 1, ?_, ?_, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · rw [abs_le]; split_ifs <;> omega

/-- A rounded integer scales by `2^-64` exactly. -/
private theorem scale64 {r : ℝ} {n : ℤ} (gr : OnGrid r) (hr : r = Model.roundAt fmt (n : ℝ)) :
    Model.roundAt fmt (r * 2 ^ (-64 : ℤ)) = r / 2 ^ 64 := by
  have p := two_zpow_pos (-64)
  rcases eq_or_ne n 0 with h | h
  · have : r = 0 := by rw [hr, h, Int.cast_zero, roundAt_of_onGrid onGrid_zero]
    rw [this, zero_mul, zero_div, roundAt_of_onGrid onGrid_zero]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 : (2 : ℝ) ^ (-1 : ℤ) ≤ |r| := by
      have a := abs_sub_abs_le_abs_sub (n : ℝ) r
      have e := rn_err (n : ℝ)
      rw [← hr, abs_sub_comm] at e
      norm_num at e ⊢; linarith only [a, e, h1]
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |r * 2 ^ (-64 : ℤ)| := by
      rw [abs_mul, abs_of_pos p]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 p.le)
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [roundAt_mul_two_zpow (-64) (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2) h3, roundAt_of_onGrid gr,
      show (2 : ℝ) ^ (-64 : ℤ) = 1 / 2 ^ 64 by norm_num, mul_one_div]

/-- **The reduction from `2^21` on**: `g` rounded once. -/
theorem redI_spec {ax : BitVec 64} (h0 : w21.toNat ≤ ax.toNat) (h1 : ax.toNat < w53.toNat) :
    ∃ (N : ℤ) (G : ℝ), RedOK (wordAbs ax.toNat) (redI ax) N G ∧ val (redI ax).2.1 = 0 := by
  have n0 : w21.toNat = 1044 * 2 ^ 52 := by decide
  have n1 : w53.toNat = 1076 * 2 ^ 52 := by decide
  rw [n0] at h0; rw [n1] at h1
  obtain ⟨E, f, hf, hA⟩ : ∃ E f : ℕ, f < 2 ^ 52 ∧ ax.toNat = E * 2 ^ 52 + f :=
    ⟨ax.toNat / 2 ^ 52, ax.toNat % 2 ^ 52, Nat.mod_lt _ (by norm_num), by omega⟩
  have E0 : 1044 ≤ E := by omega
  have E1 : E ≤ 1075 := by omega
  have hW := sqW_nat hf hA E0 E1
  have va : wordAbs ax.toNat ^ 2 = (((2 ^ 52 + f) ^ 2 * 2 ^ (2 * E - 2088) : ℕ) : ℝ) / 2 ^ 62 := by
    unfold wordAbs
    rw [hA, show (E * 2 ^ 52 + f) % 2 ^ 52 = f by omega, show (E * 2 ^ 52 + f) / 2 ^ 52 = E by omega, mul_pow, ← zpow_natCast (2 ^ _ : ℝ),
      ← zpow_mul, Nat.cast_mul, Nat.cast_pow (2 ^ 52 + f), mul_div_assoc]
    refine congrArg _ ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    exact congrArg (fun z : ℤ => (2 : ℝ) ^ z) (by omega)
  generalize (2 ^ 52 + f) ^ 2 * 2 ^ (2 * E - 2088) = Z at hW va
  obtain ⟨c, c1, c2, c3⟩ := split_Z Z (sqW ax) hW
  obtain ⟨f1, v1⟩ := cvt64_spec (sqW ax <<< 2)
  obtain ⟨f2, v2⟩ := w64_val
  obtain ⟨z1, z2⟩ := SL.word_zero
  set s := (sqW ax <<< 2).toInt with hs
  have sR : |(s : ℝ)| ≤ 2 ^ 63 := by exact_mod_cast c3
  have e1 := rn_err (s : ℝ)
  rw [← v1] at e1
  have p := two_zpow_pos (-64)
  have bd : |val (cvt64F (sqW ax <<< 2))| ≤ 2 ^ 64 := by
    have := abs_add_le (val (cvt64F (sqW ax <<< 2)) - s) s
    rw [sub_add_cancel] at this; norm_num at e1 sR ⊢; linarith only [this, e1, sR]
  obtain ⟨f3, v3⟩ := mul_ok f1 f2 (by
    rw [v2, abs_mul, abs_of_pos p]
    exact (mul_le_mul bd (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) p.le (by norm_num)).trans (by norm_num))
  have v4 : val (cvt64F (sqW ax <<< 2) * d64 w64) = val (cvt64F (sqW ax <<< 2)) / 2 ^ 64 := by
    rw [v3, v2]
    exact scale64 (onGrid_val f1) v1
  refine ⟨((Z / 2 ^ 62 : ℕ) : ℤ) + c, (s : ℝ) / 2 ^ 64, ⟨f3, z1, c1, ?_, ?_, ?_⟩, z2⟩
  · have z : ((2 ^ 62 * (Z / 2 ^ 62) + Z % 2 ^ 62 : ℕ) : ℝ) = (Z : ℝ) := congrArg _ (Nat.div_add_mod Z (2 ^ 62))
    have c2' : (s : ℝ) = 4 * ((Z % 2 ^ 62 : ℕ) : ℝ) - c * 2 ^ 64 := by
      generalize Z % 2 ^ 62 = m at c2
      rw [c2]; push_cast; ring
    show _ = _ + (_ + val (SL.word 0))
    rw [va, z2, c2', ← z]
    generalize Z / 2 ^ 62 = q
    generalize Z % 2 ^ 62 = m
    push_cast; ring
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]; norm_num at sR ⊢; exact sR
  · show |val (cvt64F (sqW ax <<< 2) * d64 w64) - _| ≤ _
    rw [v4, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
    norm_num at e1 sR ⊢; linarith only [e1, sR]

end Mathri.Special.Fresnel.F64
