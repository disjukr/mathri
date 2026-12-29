/-
The cold path of the binary64 `j0`, `j1`, `y0`, `y1` for large `x`, next to a zero: the reduction of `x` with 157 bits below the
unit of `π/128` and the phase, both on pairs (`Mathri.Special.F64.PairIv`): `svP`, `coldW`.
-/
module

public import Mathri.Special.F64.PairIv
public import Mathri.Special.BesselJ.F64.PhInt
public import Mathri.Sin.F64.PHF
import Mathri.Sin.F64.PHR
import Mathri.Sin.F64.NoFma.PHF
import Mathri.F64.Split
import Mathri.F64.Err
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 Mathri.Sin Mathri.Special.F64

/-- The chunks `V = n2/2^53 - 1/2 + n1/2^105 + n0/2^157` as a pair, from `n2`, `n1`, `n0`. -/
def svP (f2 f1 f0 : Binary64) : Binary64 × Binary64 :=
  let v2 := f2 * (ExecFloat.Binary.ofNatBits wT53 : Binary64) + ExecFloat.Binary.ofNatBits wNH
  let v1 := f1 * (ExecFloat.Binary.ofNatBits wT105 : Binary64)
  let v0 := f0 * (ExecFloat.Binary.ofNatBits wT157 : Binary64)
  let sv := v2 + v1
  (sv, ((v2 - sv) + v1) + v0)

private theorem rn_le' {x z B : ℝ} (h : |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200)
    (hz : |z| ≤ B) : |x| ≤ 2 * B + 1 / 2 ^ 199 := by
  have h1 := abs_le_of_sub h; have h2 := abs_nonneg z; linarith only [h1, h2, hz]

private theorem nat_scale {n c B : ℝ} (h0 : 0 ≤ n) (hn : n < B) (hc0 : 0 ≤ c) (hc : B * c ≤ 18446744073709551616) :
    |n * c| ≤ 18446744073709551616 := by
  rw [abs_of_nonneg (mul_nonneg h0 hc0)]
  exact (mul_le_mul_of_nonneg_right hn.le hc0).trans hc

set_option maxRecDepth 10000 in
theorem svP_spec {f2 f1 f0 : Binary64} {n2 n1 n0 : ℕ} (hf2 : Fin64 f2) (hf1 : Fin64 f1)
    (hf0 : Fin64 f0) (hv2 : val f2 = n2) (hv1 : val f1 = n1) (hv0 : val f0 = n0)
    (hn2 : n2 < 2 ^ 53) (hn1 : n1 < 2 ^ 52) (hn0 : n0 < 2 ^ 52) {V : ℝ} (hV : V = (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 + n0 / 2 ^ 157) :
    Fin64 (svP f2 f1 f0).1 ∧ Fin64 (svP f2 f1 f0).2 ∧ |V| ≤ 1 / 2 + 1 / 2 ^ 105 ∧ |val (svP f2 f1 f0).2| ≤ 129 / 2 ^ 60 * |V| + 1 / 2 ^ 103 ∧
      |val (svP f2 f1 f0).1 + val (svP f2 f1 f0).2 - V| ≤ 33 / 2 ^ 111 * |V| + 1 / 2 ^ 156 := by
  obtain ⟨-, ⟨hT53f, hT53v⟩, ⟨hT105f, hT105v⟩, ⟨hT157f, hT157v⟩, ⟨hNHf, hNHv⟩⟩ :=
    d1PHF_consts
  push_cast at hT53v hT105v hT157v hNHv
  have hn2' : (n2 : ℝ) < 2 ^ 53 := by exact_mod_cast hn2
  have hn1' : (n1 : ℝ) < 2 ^ 52 := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < 2 ^ 52 := by exact_mod_cast hn0
  have hn20 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have hn10 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have hn00 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  unfold svP; dsimp only
  generalize (ExecFloat.Binary.ofNatBits wT53 : Binary64) = T53 at hT53f hT53v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT105 : Binary64) = T105 at hT105f hT105v ⊢
  generalize (ExecFloat.Binary.ofNatBits wT157 : Binary64) = T157 at hT157f hT157v ⊢
  generalize (ExecFloat.Binary.ofNatBits wNH : Binary64) = NH at hNHf hNHv ⊢
  -- the exact conversions
  have gv2 : OnGrid ((n2 : ℝ) / 2 ^ 53 - 1 / 2) := by
    have := onGrid_of_int ((n2 : ℤ) - 2 ^ 52) (-53) (by rw [abs_lt]; constructor <;> omega)
      (by norm_num)
    convert this using 1; push_cast
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]; ring
  have hv2af : Fin64 (f2 * T53) := mul_fin hf2 hT53f (by
    rw [hv2, hT53v]; refine fin_le (nat_scale hn20 hn2' ?_ ?_) <;> norm_num)
  have hv2av : val (f2 * T53) = n2 / 2 ^ 53 := by
    rw [mul_exact hv2af, hv2, hT53v]
    · ring
    rw [hv2, hT53v]
    have := onGrid_of_int (n2 : ℤ) (-53) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  have hv2f : Fin64 (f2 * T53 + NH) := add_fin hv2af hNHf (by
    rw [hv2av, hNHv]; refine fin_le ?_
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hn2'.le
    rw [abs_le]; constructor <;> norm_num <;> linarith only [h0, h1])
  have hv2v : val (f2 * T53 + NH) = n2 / 2 ^ 53 - 1 / 2 := by
    rw [add_exact hv2f (by rw [hv2av, hNHv]; convert gv2 using 1; ring), hv2av, hNHv]; ring
  generalize f2 * T53 + NH = v2 at hv2f hv2v ⊢
  have hv1f : Fin64 (f1 * T105) := mul_fin hf1 hT105f (by
    rw [hv1, hT105v]; refine fin_le (nat_scale hn10 hn1' ?_ ?_) <;> norm_num)
  have hv1v : val (f1 * T105) = n1 / 2 ^ 105 := by
    rw [mul_exact hv1f, hv1, hT105v]
    · ring
    rw [hv1, hT105v]
    have := onGrid_of_int (n1 : ℤ) (-105) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num]
  generalize f1 * T105 = v1 at hv1f hv1v ⊢
  have hv0f : Fin64 (f0 * T157) := mul_fin hf0 hT157f (by
    rw [hv0, hT157v]; refine fin_le (nat_scale hn00 hn0' ?_ ?_) <;> norm_num)
  have hv0v : val (f0 * T157) = n0 / 2 ^ 157 := by
    rw [mul_exact hv0f, hv0, hT157v]
    · ring
    rw [hv0, hT157v]
    have := onGrid_of_int (n0 : ℤ) (-157) (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [show (2 : ℝ) ^ (-157 : ℤ) = 1 / 2 ^ 157 by norm_num]
  generalize f0 * T157 = v0 at hv0f hv0v ⊢
  set S := (n2 : ℝ) / 2 ^ 53 - 1 / 2 + n1 / 2 ^ 105 with hS
  have hSb : |S| ≤ 1 / 2 := by
    rw [abs_le]; constructor
    · have a2 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
      have a1 : (0 : ℝ) ≤ n1 / 2 ^ 105 := by positivity
      linarith only [a1, a2, hS]
    · have b0 : (n2 : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast (show n2 + 1 ≤ 2 ^ 53 by omega)
      have b1 : (n1 : ℝ) / 2 ^ 105 ≤ 1 / 2 ^ 53 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hn1']
      have b2 : (n2 : ℝ) / 2 ^ 53 ≤ (2 ^ 53 - 1) / 2 ^ 53 := by gcongr; linarith only [b0]
      have e : ((2 : ℝ) ^ 53 - 1) / 2 ^ 53 = 1 - 1 / 2 ^ 53 := by norm_num
      linarith only [b1, b2, e, hS]
  have hSv : val v2 + val v1 = S := by rw [hv2v, hv1v]
  -- `S` is a multiple of `2^-105`
  have hSi : S = (((n2 : ℤ) - 2 ^ 52) * 2 ^ 52 + n1 : ℤ) * (1 / 2 ^ 105) := by
    rw [hS]; push_cast; ring
  -- sv = RN(S)
  have hsvf : Fin64 (v2 + v1) := add_fin hv2f hv1f (by rw [hSv]; exact fin_le (by linarith only [hSb]))
  have hsvv : val (v2 + v1) = Model.roundAt fmt S := by rw [add_val hsvf, hSv]
  have hsve : |val (v2 + v1) - S| ≤ 1 / 9007199254740992 * |S| + 1 / 2 ^ 200 := by
    rw [hsvv]; exact weaken_η (roundAt_err _)
  have hsvb := rn_le' hsve hSb
  generalize v2 + v1 = sv at hsvf hsvv hsve hsvb ⊢
  -- Fast2Sum
  have hdg : OnGrid (val v2 - val sv) := by
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    have e105 : (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 := by norm_num
    have := d1_f2s hv2f hv1f (a := (n2 : ℤ) - 2 ^ 52) (b := n1)
      (by rw [hv2v, e53]; push_cast; ring) (by rw [hv1v, e105]; ring) hn1 (by rw [hSv]; exact hSb)
    rwa [hSv, ← hsvv] at this
  have hv2b : |val v2| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ n2 / 2 ^ 53 := by positivity
    have h1 : (n2 : ℝ) / 2 ^ 53 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith only [hn2']
    rw [hv2v, abs_le]; constructor <;> linarith only [h0, h1]
  have hdf : Fin64 (v2 - sv) := sub_fin hv2f hsvf (fin_le (by
    have := abs_sub (val v2) (val sv)
    linarith only [this, hv2b, hsvb]))
  have hdv : val (v2 - sv) = val v2 - val sv := sub_exact hdf hdg
  generalize v2 - sv = d at hdf hdv ⊢
  have heg : OnGrid (val d + val v1) := by
    have := add_err_onGrid (onGrid_val hv2f) (onGrid_val hv1f)
    rw [hSv, ← hsvv] at this
    rw [hdv]; convert this using 1; rw [← hSv]; ring
  have hevf : Fin64 (d + v1) := add_fin hdf hv1f (fin_le (by
    rw [hdv, show val v2 - val sv + val v1 = S - val sv by rw [← hSv]; ring, abs_sub_comm]
    have := abs_nonneg S
    linarith only [hsve, hSb, this]))
  have hevv : val (d + v1) = S - val sv := by
    rw [add_exact hevf heg, hdv, ← hSv]; ring
  generalize d + v1 = ev at hevf hevv ⊢
  -- lo = RN(ev + v0)
  obtain ⟨w0, hw0⟩ : ∃ w : ℝ, w = (n0 : ℝ) / 2 ^ 157 := ⟨_, rfl⟩
  rw [← hw0] at hv0v
  have hw0b : |w0| ≤ 1 / 2 ^ 105 := by
    rw [hw0, abs_of_nonneg (by positivity), div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith only [hn0']
  have hS0 := abs_nonneg S
  have hEb : |S - val sv + w0| ≤ 1 := by
    have := abs_add_le (S - val sv) w0
    rw [← abs_sub_comm (val sv) S] at this
    linarith only [this, hsve, hSb, hw0b, hS0]
  have hlof : Fin64 (ev + v0) := add_fin hevf hv0f (by rw [hevv, hv0v]; exact fin_le (by linarith only [hEb]))
  have hlove : |val (ev + v0) - (S - val sv + w0)| ≤
      1 / 9007199254740992 * |S - val sv + w0| + 1 / 2 ^ 200 := by
    rw [add_val hlof, hevv, hv0v]; exact weaken_η (roundAt_err _)
  generalize ev + v0 = lo at hlof hlove ⊢
  have hVS : V = S + w0 := by rw [hV, hw0, hS]
  rw [abs_sub_comm (val sv) S] at hsve
  have a1 := abs_add_le (S - val sv) w0
  have a2 := abs_sub_abs_le_abs_sub S V
  rw [hVS, show S - (S + w0) = -w0 by ring, abs_neg, ← hVS] at a2
  have a3 : |val lo| ≤ |val lo - (S - val sv + w0)| + |S - val sv + w0| := by
    have := abs_add_le (val lo - (S - val sv + w0)) (S - val sv + w0); rwa [sub_add_cancel] at this
  have a4 := abs_add_le S w0
  rw [← hVS] at a4
  have a5 := abs_nonneg V
  refine ⟨hsvf, hlof, by linarith only [a4, hSb, hw0b], by linarith only [a1, a2, a3, a5, hsve, hlove, hw0b], ?_⟩
  rw [hVS, show val sv + val lo - (S + w0) = val lo - (S - val sv + w0) by ring, ← hVS]
  linarith only [a1, a2, a5, hsve, hlove, hw0b]

end Mathri.Special.BesselJ.F64
