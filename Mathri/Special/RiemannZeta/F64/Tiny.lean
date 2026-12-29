/-
The binary64 `riemann_zeta` at `|x| < 2^-60` (`tiny_spec`): `-1/2` is within an ulp of `ζ(x)`, from the
polynomial of the row `c = 0` and `ζ(0) = -1/2`.
-/
module

public import Mathri.Special.RiemannZeta.EulerMac
public import Mathri.F64.Result
import Mathri.Special.RiemannZeta.F64.Row
import Mathri.Special.RiemannZeta.F64.Data
import Mathri.Special.RiemannZeta.F64.Cert
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wv_le {w : ℕ} (hw : w < 2 ^ 64) (h : w % 2 ^ 63 ≤ 0x3ff0000000000000) : |wv w| ≤ 1 := by
  have ht : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w := toNatBits_ofNatBits_lt w hw
  have hf : Fin64 (ExecFloat.Binary.ofNatBits w) := by
    show ExecFloat.Binary.isFinite _ = true
    rw [fin_iff_word64, ht]; omega
  have hc := word_cmp hf (c := 0x3ff0000000000000) (by norm_num)
  rw [ht, show wordAbs 0x3ff0000000000000 = 1 by norm_num [wordAbs]] at hc
  change |val (ExecFloat.Binary.ofNatBits w)| ≤ 1
  rcases h.lt_or_eq with h | h
  · exact (hc.1 h).le
  · exact (hc.2.1 h).le

private theorem step {x a q : ℝ} (hx : |x| ≤ 1 / 2 ^ 60) (ha : |a| ≤ 1) (hq : |q| ≤ 2) : |a + x * q| ≤ 2 := by
  have h1 := abs_add_le a (x * q)
  have h2 := mul_le_mul hx hq (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h2
  linarith only [h1, h2, ha]

/-- **At `|x| ≤ 2^-60`.** -/
theorem tiny_spec {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 60) : |-(1 / 2) - zetaR x| ≤ ulp (zetaR x) := by
  obtain ⟨C, hC⟩ := pos_cells 0 (by norm_num)
  obtain ⟨-, hz⟩ := pCell_spec emData_ok hC
  have x1 := abs_le.1 hx
  have t60 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 1024 := by norm_num
  have e1 := hz x (hx.trans (by norm_num)) (by rw [Nat.cast_zero]; intro h; linarith only [h, x1.2, t60])
  have e0 := hz 0 (by norm_num) (by norm_num)
  have z0 : zetaR 0 = -(1 / 2) := by
    unfold zetaR; rw [Complex.ofReal_zero, riemannZeta_zero]; norm_num
  simp only [Nat.cast_zero, mul_zero, zero_add, zero_le_one, ite_true] at e1 e0
  rw [z0] at e0
  have hw : ∀ i < 17, (posRow 0).getD i 0 < 2 ^ 64 ∧ (posRow 0).getD i 0 % 2 ^ 63 ≤ 0x3ff0000000000000 := by decide +kernel
  have ha : ∀ i < 17, |wv ((posRow 0).getD i 0)| ≤ 1 := fun i hi => wv_le (hw i hi).1 (hw i hi).2
  have hp : |polP (posRow 0) x - polP (posRow 0) 0| ≤ 1 / 2 ^ 60 * 4 := by
    unfold polP
    dsimp only
    generalize posRow 0 = W at ha ⊢
    rw [zero_mul, add_zero, add_sub_cancel_left, abs_mul]
    refine mul_le_mul hx ?_ (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    have k0 := abs_add_le (wv (W.getD 2 0)) (wv (W.getD 3 0))
    have k1 := ha 2 (by norm_num)
    have k2 := ha 3 (by norm_num)
    have key : |x * (wv (W.getD 4 0) + x * (wv (W.getD 5 0) + x * (wv (W.getD 6 0) + x * (wv (W.getD 7 0) +
        x * (wv (W.getD 8 0) + x * (wv (W.getD 9 0) + x * (wv (W.getD 10 0) + x * (wv (W.getD 11 0) +
        x * (wv (W.getD 12 0) + x * (wv (W.getD 13 0) + x * (wv (W.getD 14 0) + x * (wv (W.getD 15 0) +
        x * wv (W.getD 16 0)))))))))))))| ≤ 1 / 2 ^ 60 * 2 := by
      rw [abs_mul]
      refine mul_le_mul hx ?_ (abs_nonneg _) (by positivity)
      refine step hx (ha 4 (by norm_num)) (step hx (ha 5 (by norm_num)) (step hx (ha 6 (by norm_num))
        (step hx (ha 7 (by norm_num)) (step hx (ha 8 (by norm_num)) (step hx (ha 9 (by norm_num))
        (step hx (ha 10 (by norm_num)) (step hx (ha 11 (by norm_num)) (step hx (ha 12 (by norm_num))
        (step hx (ha 13 (by norm_num)) (step hx (ha 14 (by norm_num)) (step hx (ha 15 (by norm_num))
        ((ha 16 (by norm_num)).trans (by norm_num)))))))))))))
    linarith only [k0, k1, k2, key]
  -- `1/(x - 1) + 1`
  have hd : |1 / (x - 1) + 1| ≤ 1 / 2 ^ 59 := by
    have hn : x - 1 ≠ 0 := by intro h; linarith only [h, x1.2, t60]
    rw [show 1 / (x - 1) + 1 = x / (x - 1) by field_simp; ring, abs_div,
      abs_of_neg (by linarith only [x1.2, t60] : x - 1 < 0), div_le_iff₀ (by linarith only [x1.2, t60])]
    linarith only [hx, x1.2, t60]
  have tot : |-(1 / 2) - zetaR x| ≤ 1 / 2 ^ 57 := by
    have e1 := abs_le.1 e1
    have e0 := abs_le.1 e0
    have hp := abs_le.1 hp
    have hd := abs_le.1 hd
    norm_num at e0
    rw [abs_le]
    constructor <;> linarith only [e1.1, e1.2, e0.1, e0.2, hp.1, hp.2, hd.1, hd.2]
  refine tot.trans ?_
  have hu := ulp_ge_pow (v := zetaR x) (E := -2) (by
    have := abs_sub_abs_le_abs_sub (-(1 / 2)) (zetaR x)
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
    linarith only [this, tot])
  exact le_trans (by norm_num) hu

end Mathri.Special.RiemannZeta.F64
