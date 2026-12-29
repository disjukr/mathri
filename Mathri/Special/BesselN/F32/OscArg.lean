/-
The cell of the tables of `P` and `Q` and the place in it (`cell_ok`), the nearest integer of the phase in half turns (`half_ok`), and the
words of the cell (`row_ok`).
-/
module

public import Mathri.Special.BesselN.F32.OscFn
public import Mathri.Special.BesselN.F32.OscCell
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta
open FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000

private theorem half_tie : ExecFloat.Binary.toNatBits (f64w 0xbfe0000000000000 + f64w wMagic) = wMagic := by decide +kernel

private theorem wh : Fin64 (f64w 0xbfe0000000000000) ∧ val (f64w 0xbfe0000000000000) = -1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- The nearest integer `i` of `a`, `-1/2 ≤ a < 7/2`: it is not negative. -/
theorem rint4 {a : Binary64} (fa : Fin64 a) (h0 : -1 / 2 ≤ val a) (h1 : val a < 7 / 2) :
    ∃ i < 4, |val a - (i : ℕ)| ≤ 1 / 2 ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 = BitVec.ofNat 32 i ∧
      Fin64 (mgF a - f64w wMagic) ∧ val (mgF a - f64w wMagic) = (i : ℤ) := by
  obtain ⟨M, m1, f1, v1, f2, v2⟩ := Mathri.Tgamma.tg_rint fa (abs_le.2 ⟨by linarith only [h0], by linarith only [h1]⟩)
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  have M4 : M < 4 := by
    by_contra hc
    have : (4 : ℝ) ≤ M := by exact_mod_cast not_lt.1 hc
    linarith only [this, m2, h1]
  have M0 : 0 ≤ M := by
    by_contra hc
    have hM : (M : ℝ) ≤ -1 := by exact_mod_cast (show M ≤ -1 by omega)
    have e : val a = val (f64w 0xbfe0000000000000) := by rw [wh.2]; linarith only [hM, m3, h0]
    obtain ⟨fC, vC⟩ := of_decodes (w := wMagic) (q := 6755399441055744) (by decide +kernel)
    have f3 : Fin64 (f64w 0xbfe0000000000000 + f64w wMagic) := add_fin wh.1 fC (by
      rw [wh.2, f64w, vC]; norm_num)
    have v3 : val (f64w 0xbfe0000000000000 + f64w wMagic) = 6755399441055744 := by
      have h := ExecFloat.Binary.ofNatBits_toNatBits (f64w 0xbfe0000000000000 + f64w wMagic)
      rw [half_tie] at h
      rw [← h, vC]; norm_num
    rw [add_val f1, e, ← add_val f3, v3] at v1
    linarith only [v1, hM]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, M = i := ⟨M.toNat, by omega⟩
  refine ⟨i, by omega, by exact_mod_cast m1, ?_, f2, v2⟩
  have b := toNatBits_int (a + f64w wMagic) f1 (i + 6755399441055744) (by rw [v1]; push_cast; ring) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, mgF]
  omega

/-- `a - i`, twice. -/
theorem pl_ok {a : Binary64} (fa : Fin64 a) {i : ℤ} (h : |val a - i| ≤ 1 / 2) (f : Fin64 (mgF a - f64w wMagic))
    (v : val (mgF a - f64w wMagic) = i) : Fin64 (plF a) ∧ val (plF a) = 2 * (val a - i) := by
  obtain ⟨f1, v1⟩ := Mathri.Tgamma.sub_rint_exact fa f v h
  have g : OnGrid (val (a - (mgF a - f64w wMagic)) + val (a - (mgF a - f64w wMagic))) := by
    obtain ⟨m, e, h, hm, he⟩ := onGrid_val f1
    exact ⟨m, e + 1, by rw [h, zpow_add₀ (by norm_num)]; ring, hm, by omega⟩
  obtain ⟨f2, v2⟩ := add_ok f1 f1 (by rw [v1, ← two_mul, abs_mul]; norm_num; linarith only [h])
  exact ⟨f2, by rw [plF, v2, roundAt_of_onGrid g, v1]; ring⟩

/-- **The cell**: `i` and the place in it for `v·c`, `c` the scale. -/
theorem cell_ok (fma : Bool) {v c : Binary64} (fv : Fin64 v) (fc : Fin64 c) (h0 : 0 ≤ val v * val c) (h1 : val v * val c ≤ 4 - 1 / 2 ^ 51) :
    let a := maM .nearest fma v c (f64w 0xbfe0000000000000)
    ∃ i < 4, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 = BitVec.ofNat 32 i ∧ Fin64 (plF a) ∧ |val (plF a)| ≤ 1 ∧
      |((i : ℕ) + (1 + val (plF a)) / 2) / 4 - val v * val c / 4| ≤ 1 / 2 ^ 50 := by
  intro a
  obtain ⟨fh, vh⟩ := wh
  have M : |val v * val c| + |val (f64w 0xbfe0000000000000)| ≤ 5 := by
    rw [vh, abs_of_nonneg h0]; norm_num at h1 ⊢; linarith only [h1]
  obtain ⟨fa, ea⟩ := ma_ok fma fv fc fh M (by norm_num)
  have g1 : OnGrid (-1 / 2) := ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩
  have g2 : OnGrid (4 - 1 / 2 ^ 51) := ⟨2 ^ 53 - 1, -51, by norm_num, by norm_num, by norm_num⟩
  have g3 : OnGrid (4 - 1 / 2 ^ 51 - 1 / 2) := ⟨2 ^ 53 - 1 - 2 ^ 50, -51, by norm_num, by norm_num, by norm_num⟩
  have r : -1 / 2 ≤ val a ∧ val a ≤ 4 - 1 / 2 ^ 51 - 1 / 2 := by
    change Fin64 a at fa
    cases fma
    · have f1 : Fin64 (v * c) := mul_fin fv fc (big64 (by rw [abs_of_nonneg h0]; norm_num at h1 ⊢; linarith only [h1]))
      have b0 : 0 ≤ val (v * c) := by rw [mul_val f1]; exact rn_ge onGrid_zero h0
      have b1 : val (v * c) ≤ 4 - 1 / 2 ^ 51 := by rw [mul_val f1]; exact rn_le g2 h1
      have e : val a = _ := add_val (a := v * c) (b := f64w 0xbfe0000000000000) fa
      rw [e, vh]
      exact ⟨rn_ge g1 (by linarith only [b0]), rn_le g3 (by linarith only [b1])⟩
    · have e : val a = _ := fma_val (a := v) (b := c) (c := f64w 0xbfe0000000000000) fa
      rw [e, vh]
      exact ⟨rn_ge g1 (by linarith only [h0]), rn_le g3 (by linarith only [h1])⟩
  change Fin64 a at fa
  change |val a - _| ≤ _ at ea
  obtain ⟨i, i4, m, w, f, vi⟩ := rint4 fa r.1 (r.2.trans_lt (by norm_num))
  obtain ⟨fp, vp⟩ := pl_ok fa (i := i) (by exact_mod_cast m) f vi
  refine ⟨i, i4, w, fp, ?_, ?_⟩
  · rw [vp, abs_mul]; norm_num; linarith only [m]
  · rw [vh] at ea
    rw [vp, show ((i : ℝ) + (1 + 2 * (val a - (i : ℤ))) / 2) / 4 - val v * val c / 4 = (val a - (val v * val c + -1 / 2)) / 4 by push_cast; ring,
      abs_div]
    norm_num at ea ⊢; linarith only [ea]

/-- The start of the cell in the table. -/
theorem ix_ok {a b : Binary64} {i j : ℕ} (hi : i < 4) (hj : j < 4)
    (h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 = BitVec.ofNat 32 i)
    (h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF b))).setWidth 32 = BitVec.ofNat 32 j) : (ixF a b).toNat = 16 * (4 * i + j) := by
  rw [ixF, h1, h2]
  interval_cases i <;> interval_cases j <;> rfl

/-- The nearest integer `k` of the phase `s` in half turns, `|s| ≤ 2^40`: `s - k` is exact, and the last bit of the word gives `(-1)^k`. -/
theorem half_ok {s : Binary64} (fs : Fin64 s) (h : |val s| ≤ 2 ^ 40) :
    ∃ k : ℤ, |val s - k| ≤ 1 / 2 ∧ Fin64 (s - (mgF s - f64w wMagic)) ∧ val (s - (mgF s - f64w wMagic)) = val s - k ∧
      ExecFloat.Binary.toNatBits (mgF s) % 2 = (k % 2).toNat := by
  obtain ⟨M, m1, f1, v1, f2, v2⟩ := Mathri.Tgamma.tg_rint fs (h.trans (by norm_num))
  obtain ⟨f3, v3⟩ := Mathri.Tgamma.sub_rint_exact fs f2 v2 m1
  refine ⟨M, m1, f3, v3, ?_⟩
  have a1 := abs_le.1 h
  have a2 := abs_le.1 m1
  have b1 : M ≤ 2 ^ 41 := by
    have : (M : ℝ) ≤ 2 ^ 41 := by norm_num at a1 ⊢; linarith only [a1.2, a2.1]
    exact_mod_cast this
  have b2 : -2 ^ 41 ≤ M := by
    have : -(2 : ℝ) ^ 41 ≤ M := by norm_num at a1 ⊢; linarith only [a1.1, a2.2]
    exact_mod_cast this
  have b := toNatBits_int (s + f64w wMagic) f1 (M + 6755399441055744) (by rw [v1]; push_cast; ring) (by omega) (by omega)
  rw [mgF]; omega

end Mathri.Special.BesselN.F32
