/-
Bounds of `ψ(c)` at a dyadic `c = a/2^t > 0`, cheap for the kernel (`psiNear`, `psiNear_spec`): the
recurrence over `S` terms on integers (`Mathri.Real.sumN`), then the asymptotic series at `C = c + S`
(`psi_ser`, within `1/C^16`) with FloatLib's enclosure of `log C`.
-/
module

public import Mathri.Special.Real.HzEncl
public import Mathri.Special.Digamma.Real
public import FloatLib.Numerics.Enclosure.Elementary.BinaryGridRuntime
import FloatLib.Numerics.Enclosure.Elementary.BinaryGridProof

@[expose] public section

namespace Mathri.Special.Digamma

open Finset Mathri.Real Mathri.Poly FloatLib.Numerics

/-- `serR` on the rationals. -/
def serQ (w : ℚ) : ℚ :=
  1 / 12 + w * (-1 / 120 + w * (1 / 252 + w * (-1 / 240 + w * (1 / 132 + w * (-691 / 32760 +
    w * (1 / 12 + w * (-3617 / 8160)))))))

theorem serQ_cast (w : ℚ) : ((serQ w : ℚ) : ℝ) = serR w := by unfold serQ serR; push_cast; ring

/-- The asymptotic series at `C = 1/q` with `l` for `log C`, negated. -/
def psiQ (l q : ℚ) : ℚ := q / 2 + q * q * serQ (q * q) - l

/-- The check of `psiNear` for `C = A/T`, the enclosure of `log C` at `D` and `P`. -/
def psiNearC (F t a S w T A g : ℕ) (I : RationalInterval) (z : ℤ) (e : ℕ) : Bool :=
  nearZ F 0 (I.hi - I.lo) 0 0 w &&
    nearZ F (sumN F t 1 a S) (psiQ I.lo ((T : ℚ) / (A : ℚ))) (-z) (S + w + g) e

/-- `ψ(a/2^t)` is within `e·2^-F` of `z·2^-F`, from `S` terms and `log` to `D` terms on the grid
`2^-P`, its enclosure at most `w·2^-F` wide. -/
def psiNear (F t a S D P w : ℕ) (z : ℤ) (e : ℕ) : Bool :=
  forceN (Nat.pow 2 t) fun T => forceN (Nat.add a (Nat.mul S T)) fun A =>
    forceN (Nat.succ (Nat.div (Nat.mul (Nat.pow 2 F) (Nat.pow T 16)) (Nat.pow A 16))) fun g =>
      Nat.ble 1 a && psiNearC F t a S w T A g (Enclosure.BinaryGrid.log ((A : ℚ) / (T : ℚ)) D P) z e

theorem psi_shift {c : ℝ} (hc : 0 < c) : ∀ S : ℕ,
    psi (c + S) = psi c + ∑ m ∈ range S, 1 / (c + m) ^ 1
  | 0 => by simp
  | S + 1 => by
    have : 0 < c + S := by positivity
    push_cast
    rw [← add_assoc, psi_step (reg_pos this), psi_shift hc S, sum_range_succ, pow_one, add_assoc]

private theorem psi_lin {F Y L s Z R z lo hi S w g e E16 : ℝ} (s1 : s ≤ F * Z) (s2 : F * Z ≤ s + S)
    (l1 : F * lo ≤ F * L) (l2 : F * L ≤ F * hi) (hw : |F * (hi - lo)| ≤ w)
    (h : |s + F * (R - lo) - -z| + (S + w + g) ≤ e) (hs : |F * (Y - (L - R))| ≤ E16) (hg : E16 ≤ g) :
    |F * (Y - Z) - z| ≤ e := by
  have h1 := (abs_le.1 hw).2
  have h3 := abs_le.1 (le_sub_iff_add_le.2 h)
  obtain ⟨a1, a2⟩ := abs_le.1 (hs.trans hg)
  rw [abs_le]
  constructor <;> linarith only [a1, a2, h3.1, h3.2, s1, s2, l1, l2, h1]

private theorem psiNearC_spec {F t a S w T A g : ℕ} {I : RationalInterval} {z : ℤ} {e : ℕ} (ha : 0 < a)
    (hT : T = 2 ^ t) (hA : A = a + S * T) (hg : (2 : ℝ) ^ F * (T : ℝ) ^ 16 / (A : ℝ) ^ 16 ≤ g)
    (hl : I.Contains (Real.log ((A : ℝ) / T))) (h : psiNearC F t a S w T A g I z e = true) :
    |psi ((a : ℝ) / 2 ^ t) - z / 2 ^ F| ≤ e / 2 ^ F := by
  obtain ⟨hw, h⟩ := Bool.and_eq_true_iff.1 h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc : (0 : ℝ) < (a : ℝ) / 2 ^ t := by positivity
  have hF : (0 : ℝ) < 2 ^ F := by positivity
  have hT0 : (0 : ℝ) < T := by rw [hT]; push_cast; positivity
  have eC : (A : ℝ) / T = (a : ℝ) / 2 ^ t + S := by rw [hA]; push_cast; rw [hT]; push_cast; field_simp
  have hC : 0 < (A : ℝ) / T := by rw [eC]; positivity
  have hs := psi_ser hC
  have hsum := psi_shift hc S
  rw [← eC] at hsum
  have eq : (((T : ℚ) / (A : ℚ) : ℚ) : ℝ) = 1 / ((A : ℝ) / T) := by push_cast; rw [one_div_div]
  have e16 : (2 : ℝ) ^ F * (T : ℝ) ^ 16 / (A : ℝ) ^ 16 = 2 ^ F * (1 / ((A : ℝ) / T) ^ 16) := by
    rw [div_pow, one_div_div, mul_div_assoc]
  rw [e16] at hg
  obtain ⟨l1, l2⟩ := hl
  have hw' := nearZ_spec hw
  have h' := nearZ_spec h
  obtain ⟨s1, s2⟩ := sumN_spec F t 1 ha S
  have eQ : ((psiQ I.lo ((T : ℚ) / (A : ℚ)) : ℚ) : ℝ) = 1 / ((A : ℝ) / T) / 2 +
      1 / ((A : ℝ) / T) * (1 / ((A : ℝ) / T)) * serR (1 / ((A : ℝ) / T) * (1 / ((A : ℝ) / T))) - I.lo := by
    unfold psiQ
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, serQ_cast, Rat.cast_div, Rat.cast_mul, eq]
    push_cast; ring
  rw [eQ] at h'
  push_cast at hw' h'
  rw [zero_add, sub_zero, add_zero] at hw'
  have t2 := mul_le_mul_of_nonneg_left hs hF.le
  rw [show (2 : ℝ) ^ F * |psi ((A : ℝ) / T) - (Real.log ((A : ℝ) / T) - 1 / ((A : ℝ) / T) / 2 -
      1 / ((A : ℝ) / T) * (1 / ((A : ℝ) / T)) * serR (1 / ((A : ℝ) / T) * (1 / ((A : ℝ) / T))))| =
    |2 ^ F * (psi ((A : ℝ) / T) - (Real.log ((A : ℝ) / T) - (1 / ((A : ℝ) / T) / 2 +
      1 / ((A : ℝ) / T) * (1 / ((A : ℝ) / T)) * serR (1 / ((A : ℝ) / T) * (1 / ((A : ℝ) / T))))))| by
    rw [abs_mul, abs_of_pos hF, sub_add_eq_sub_sub]] at t2
  have fin := psi_lin s1 s2 (mul_le_mul_of_nonneg_left l1 hF.le) (mul_le_mul_of_nonneg_left l2 hF.le) hw' h' t2 hg
  rw [hsum, add_sub_cancel_right] at fin
  rw [← mul_le_mul_iff_of_pos_right hF, div_mul_cancel₀ _ hF.ne']
  have : |psi ((a : ℝ) / 2 ^ t) - z / 2 ^ F| * 2 ^ F = |(psi ((a : ℝ) / 2 ^ t) - z / 2 ^ F) * 2 ^ F| := by
    rw [abs_mul, abs_of_pos hF]
  rw [this, show (psi ((a : ℝ) / 2 ^ t) - z / 2 ^ F) * 2 ^ F = 2 ^ F * psi ((a : ℝ) / 2 ^ t) - z by field_simp]
  exact fin

private theorem le_ceil {N D : ℕ} (hD : 0 < D) : (N : ℝ) / D ≤ (Nat.succ (Nat.div N D) : ℕ) := by
  have h5 := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := N) hD).le
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  rw [Nat.succ_eq_add_one, show Nat.div N D = N / D from rfl]
  push_cast at h5 ⊢
  linarith only [h5]

theorem psiNear_spec {F t a S D P w : ℕ} {z : ℤ} {e : ℕ} (h : psiNear F t a S D P w z e = true) :
    |psi ((a : ℝ) / 2 ^ t) - z / 2 ^ F| ≤ e / 2 ^ F := by
  simp only [psiNear, forceN_eq, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨ha, h⟩ := h
  have ht : 0 < 2 ^ t := Nat.pow_pos (by norm_num)
  have hp : 0 < a + S * 2 ^ t := Nat.add_pos_left ha _
  have hg := le_ceil (N := 2 ^ F * (2 ^ t) ^ 16) (Nat.pow_pos (n := 16) hp)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow _ 16, Nat.cast_pow _ 16, Nat.cast_ofNat] at hg
  refine psiNearC_spec ha rfl rfl hg ?_ h
  generalize a + S * 2 ^ t = A at *
  generalize 2 ^ t = T at *
  have := Enclosure.BinaryGrid.contains_log ((A : ℚ) / (T : ℚ)) D P (by positivity)
  rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at this

end Mathri.Special.Digamma
