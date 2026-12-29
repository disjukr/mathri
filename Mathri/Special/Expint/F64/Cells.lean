/-
The table's rows, from the checks of `Cert.All` and `Cert.Pts`: `E₁` on `[1/4, 4)` and `Ei` on `[1/4, 8)` to an ulp
(`e1_dir`, `ei_dir`), and the factors for large `|x|` (`far_n`, `far_p`).
-/
module

public import Mathri.Special.Expint.F64.Fn
public import Mathri.Special.Expint.F64.Table
import Mathri.Special.Expint.F64.Cert.All
import Mathri.Special.Expint.F64.Cert.Pts
import Mathri.Special.Expint.F64.Cert.Rows8

@[expose] public section

namespace Mathri.Special.Expint.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 Mathri.Special.F64.LogRow FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem idx {k : BitVec 32} {u : BitVec 64} {K j n : ℕ} (hk : k.toNat = K) (hn : u.toNat / 2 ^ 48 = 0x3fd0 + j)
    (hK : K + n = 0x3fd0) (_ : j < 256) : topIdx k u = rowS (n + j) := by
  unfold topIdx rowS
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn, hk, BitVec.toNat_ofNat]
  omega

/-- The upper bits of a double in a range. -/
private theorem top {x : Binary64} {m : ℕ} (hm : m ≤ 80) (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h1 : ExecFloat.Binary.toNatBits x < (0x3fd0 + m) * 2 ^ 48) :
    ∃ j < m, ExecFloat.Binary.toNatBits x / 2 ^ 48 = 0x3fd0 + j :=
  ⟨ExecFloat.Binary.toNatBits x / 2 ^ 48 - 0x3fd0, by omega, by omega⟩

private theorem fins : ∀ j < 81, isFinW ((0x3fd0 + j) * 2 ^ 48) = true := by decide +kernel

/-- **`E₁` on `[1/4, 4)`.** -/
theorem e1_dir (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 1 / 4 ≤ val x) (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h1 : ExecFloat.Binary.toNatBits x < 0x4010000000000000) :
    Fin64 (dirF b Table.T (topIdx 0x3fd0#32 (bw x)) x) ∧
      |val (dirF b Table.T (topIdx 0x3fd0#32 (bw x)) x) - ExpintE1.expintE1R (val x)| ≤ ulp (ExpintE1.expintE1R (val x)) := by
  obtain ⟨j, hj, hn⟩ := top (m := 64) (by norm_num) h0 h1
  rw [idx (K := 0x3fd0) (n := 0) rfl (by rw [bw, sp64_bits]; exact hn) rfl (by omega)]
  obtain ⟨l, r⟩ := top_bounds fx (by linarith only [hx]) hn (by omega) (fins j (by omega)) (fins (j + 1) (by omega))
  rw [dirF_same (Table.same (0 + j) (by omega))]
  obtain ⟨C, hC⟩ := Cert.All.e1_rows j hj
  exact cell_ulp b Cert.Ser.d1_e1 hC fx (le_trans (by norm_num) hx) l r

/-- **`Ei` on `[1/4, 8)`.** -/
theorem ei_dir (b : Bool) {x : Binary64} (fx : Fin64 x) (hx : 1 / 4 ≤ val x) (h0 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h1 : ExecFloat.Binary.toNatBits x < 0x4020000000000000) :
    Fin64 (dirF b Table.T (topIdx 0x3f90#32 (bw x)) x) ∧
      |val (dirF b Table.T (topIdx 0x3f90#32 (bw x)) x) - expintR (val x)| ≤ ulp (expintR (val x)) := by
  obtain ⟨j, hj, hn⟩ := top (m := 80) le_rfl h0 h1
  rw [idx (K := 0x3f90) (n := 64) rfl (by rw [bw, sp64_bits]; exact hn) rfl (by omega)]
  obtain ⟨l, r⟩ := top_bounds fx (by linarith only [hx]) hn (by omega) (fins j (by omega)) (fins (j + 1) (by omega))
  rw [dirF_same (Table.same (64 + j) (by omega))]
  by_cases h7 : j = 7
  · subst h7
    cases b
    · exact zero_ulp false Cert.Ser.di_ei Cert.Rows8.ok71 Cert.Rows8.zok71 Cert.Pts.runF Cert.Pts.okF fx hx l r
    · exact zero_ulp true Cert.Ser.di_ei Cert.Rows8.ok71 Cert.Rows8.zok71 Cert.Pts.runT Cert.Pts.okT fx hx l r
  · obtain ⟨C, hC⟩ := Cert.All.ei_rows j hj h7
    exact cell_ulp b Cert.Ser.di_ei hC fx (le_trans (by norm_num) hx) l r

private theorem rows_of {D : Ser} {h : ℝ → ℝ} (hF : LogFn h D) {n j : ℕ} (hj : j + 17 ≤ 178)
    (H : ∀ k < 17, ∃ w0 w1 C, farOK D (rowW Data.T (rowS (j + k)) (rowS (j + k))) (rwAt Data.T (rowS (j + k)) 12) w0 w1 C = true ∧
      dq w0 ≤ max 0 ((k : ℚ) / 2 ^ n - 1 / 2 ^ (n + 1)) ∧ k / 2 ^ n + 1 / 2 ^ (n + 1) ≤ dq w1) : FarRows Table.T n j h := by
  intro b k hk x fx h0 hx
  rw [dirP_same (Table.same (j + k) (by omega))]
  obtain ⟨w0, w1, C, hC, e0, e1⟩ := H k hk
  obtain ⟨l, r⟩ := abs_le.1 hx
  have e0' := (Rat.cast_le (K := ℝ)).2 e0
  have e1' := (Rat.cast_le (K := ℝ)).2 e1
  push_cast at e0' e1'
  refine far_cell b hF hC fx h0 (e0'.trans (max_le (le_trans (by positivity) h0) ?_)) ?_
  · linarith only [l]
  · linarith only [r, e1']

theorem far_n : FarRows Table.T 6 144 (hR (-1)) := rows_of Cert.Ser.hn_spec (by norm_num) Cert.All.hn_rows

theorem far_p : FarRows Table.T 7 161 (hR 1) := rows_of Cert.Ser.hp_spec (by norm_num) Cert.All.hp_rows

/-- The bounds of the factors that `farP_spec` asks for. -/
theorem hn_le {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 17 / 64) : |hR (-1) w| ≤ 2 := Cert.All.hn_bnd h0 (by push_cast; exact h1)

theorem hp_le {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 33 / 256) : |hR 1 w| ≤ 2 := Cert.All.hp_bnd h0 (by push_cast; exact h1)

end Mathri.Special.Expint.F64
