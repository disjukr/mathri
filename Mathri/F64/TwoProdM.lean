/-
Dekker's product (`Mathri.F64.dkP`) with every operation in the rounding mode `m`: the halves come from the
words and do not depend on the mode, and every step but the last is exact, so exact in every mode.

* `dkPM_resid`: `dkPM m a b c` is `ab - c` rounded once in `m`, for `c` near `ab`;
* `dkPM_spec`: it is the error of the product `ab` rounded in `m`, exactly, as `fma(a, b, -p)` with FMA
  (`Mathri.F64.twoProdM`), zero factors included.
-/
module

public import Mathri.F64.TwoProd
public import Mathri.F64.Mode
import Mathri.F64.DekkerS
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `dkP` in the mode `m`. -/
def dkPM (m : Mode) (a b p : Binary64) : Binary64 :=
  let al := ExecFloat.Binary.sub a (dkH a) m
  let bl := ExecFloat.Binary.sub b (dkH b) m
  ExecFloat.Binary.add
    (ExecFloat.Binary.add (ExecFloat.Binary.sub (ExecFloat.Binary.mul (dkH a) (dkH b) m) p m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul (dkH a) bl m) (ExecFloat.Binary.mul al (dkH b) m) m) m)
    (ExecFloat.Binary.mul al bl m) m

theorem dkPCall_evalM {Γ : List Mathri.IR.Ty} (m : Mode) (a b p : Mathri.IR.Exp Γ .f64)
    (pool : Nat → Binary32) (ρ : Mathri.IR.Env Γ) :
    (dkPCall a b p).evalM m pool ρ =
      dkPM m (a.evalM m pool ρ) (b.evalM m pool ρ) (p.evalM m pool ρ) := by
  simp only [dkPCall, dkPIR, Mathri.IR.Exp.evalM, Mathri.IR.Env.pushT]
  rfl

/-! ## Exact operations on integers in units -/

private theorem intM_ok {v : ℝ} (n k : ℤ) (hv : v = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k)
    (hk2 : k ≤ 970) : |v| ≤ 2 ^ (1023 : ℤ) ∧ OnGrid v := by
  refine ⟨?_, by rw [hv]; exact onGrid_of_int_le n k hn hk1⟩
  rw [hv, abs_mul, abs_of_pos (two_zpow_pos k), ← Int.cast_abs]
  calc ((|n| : ℤ) : ℝ) * 2 ^ k ≤ 2 ^ (53 : ℤ) * 2 ^ (970 : ℤ) := by
        refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) hk2) (two_zpow_pos k).le (by positivity)
        rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) by norm_num]; exact_mod_cast hn
    _ = 2 ^ (1023 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num

theorem sub_intM (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n k : ℤ)
    (hv : val x - val y = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k) (hk2 : k ≤ 970) :
    Fin64 (ExecFloat.Binary.sub x y m) ∧ val (ExecFloat.Binary.sub x y m) = n * 2 ^ k := by
  obtain ⟨b, g⟩ := intM_ok n k hv hn hk1 hk2
  rw [← hv]; exact subM_exact m fx fy b g

theorem add_intM (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n k : ℤ)
    (hv : val x + val y = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k) (hk2 : k ≤ 970) :
    Fin64 (ExecFloat.Binary.add x y m) ∧ val (ExecFloat.Binary.add x y m) = n * 2 ^ k := by
  obtain ⟨b, g⟩ := intM_ok n k hv hn hk1 hk2
  rw [← hv]; exact addM_exact m fx fy b g

theorem mul_intM (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n k : ℤ)
    (hv : val x * val y = n * 2 ^ k) (hn : |n| ≤ 2 ^ 53) (hk1 : -1074 ≤ k) (hk2 : k ≤ 970) :
    Fin64 (ExecFloat.Binary.mul x y m) ∧ val (ExecFloat.Binary.mul x y m) = n * 2 ^ k := by
  obtain ⟨b, g⟩ := intM_ok n k hv hn hk1 hk2
  rw [← hv]; exact mulM_exact m fx fy b g

/-! ## The residual -/

/-- Closes an equation between integers times powers of two. -/
macro "dkzc" : tactic => `(tactic| (simp only [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; push_cast; ring_nf))

/-- `c` near `v = M·2^E`, and the residual, in units. -/
private theorem resid_int {c : Binary64} {v : ℝ} {M E : ℤ} (fc : Fin64 c)
    (hab' : v = ((M : ℤ) : ℝ) * 2 ^ E) (hMM1 : 2 ^ 104 ≤ |M|) (hMM2 : |M| < 2 ^ 106)
    (hc : |v - val c| ≤ 1 / 2 ^ 49 * |v|) :
    ∃ P : ℤ, val c = (P : ℝ) * 2 ^ (E + 51) ∧ v - val c = ((M - P * 2 ^ 51 : ℤ) : ℝ) * 2 ^ E ∧
      |M - P * 2 ^ 51| ≤ 2 ^ 57 := by
  -- `c = P·2^(E+51)`
  have hMM1' : (2 : ℝ) ^ (E + 104) ≤ |v| := by
    rw [hab', abs_mul, abs_of_pos (two_zpow_pos E), zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ E)]
    apply mul_le_mul_of_nonneg_right _ (two_zpow_pos E).le
    rw [← Int.cast_abs, show (2 : ℝ) ^ (104 : ℤ) = ((2 ^ 104 : ℤ) : ℝ) by norm_num]
    exact_mod_cast hMM1
  have hlow : (2 : ℝ) ^ (E + 103) ≤ |val c| := by
    have h1 := abs_sub_abs_le_abs_sub (v) (val c)
    have h2 : (2 : ℝ) ^ (E + 104) = 2 * 2 ^ (E + 103) := by
      rw [show E + 104 = E + 103 + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
    rw [h2] at hMM1'
    linarith only [h1, hc, hMM1', two_zpow_pos (E + 103)]
  obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fc) _ hlow
  rw [show E + 103 - 52 = E + 51 by ring] at hP
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = M - P * 2 ^ 51 := ⟨_, rfl⟩
  have hdv : v - val c = (d : ℝ) * 2 ^ E := by rw [hab', hP, hd]; dkzc
  have hdb : |d| ≤ 2 ^ 57 := by
    have h1 : |(d : ℝ)| * 2 ^ E ≤ 2 ^ 57 * 2 ^ E := by
      rw [hdv, abs_mul, abs_of_pos (two_zpow_pos E), hab', abs_mul, abs_of_pos (two_zpow_pos E)] at hc
      refine hc.trans ?_
      have h3 : |((M : ℤ) : ℝ)| ≤ 2 ^ 106 := by
        rw [← Int.cast_abs]; exact_mod_cast hMM2.le
      have h4 := mul_le_mul_of_nonneg_right h3 (two_zpow_pos E).le
      norm_num at h4 ⊢
      linarith only [h4]
    have h2 := le_of_mul_le_mul_right h1 (two_zpow_pos E)
    rw [← Int.cast_abs] at h2
    exact_mod_cast h2
  exact ⟨P, hP, hd ▸ hdv, hd ▸ hdb⟩

set_option maxRecDepth 8000 in
/-- **The residual of a product near `c`**: `dkPM m a b c` is `ab - c` rounded in the
mode `m`, for `|ab - c| ≤ 2^-49·|ab|`, all steps but the last exact. -/
theorem dkPM_resid (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ))
    (hc : |val a * val b - val c| ≤ 1 / 2 ^ 49 * |val a * val b|) :
    Fin64 (dkPM m a b c) ∧ val (dkPM m a b c) = Model.roundAt fmt (val a * val b - val c) m := by
  obtain ⟨Ma, Ka, Ea, hva, fha, vha, hMa1, hMa2, hLa, hKa, hEa1, hEa2⟩ := dkH_halves fa ha0 ha1
  obtain ⟨Mb, Kb, Eb, hvb, fhb, vhb, hMb1, hMb2, hLb, hKb, hEb1, hEb2⟩ := dkH_halves fb hb0 hb1
  set La : ℤ := Ma - 2 ^ 27 * Ka with hLad
  set Lb : ℤ := Mb - 2 ^ 27 * Kb with hLbd
  obtain ⟨E, hEd⟩ : ∃ E, E = Ea + Eb := ⟨_, rfl⟩
  have hab' : val a * val b = ((Ma * Mb : ℤ) : ℝ) * 2 ^ E := by
    rw [hva, hvb, hEd]; dkzc
  have hKK : |Ka * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hKL : |Ka * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |Ka| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hKa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLK : |La * Kb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Kb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hKb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hLL : |La * Lb| ≤ 2 ^ 52 := by
    rw [abs_mul]; calc |La| * |Lb| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hLa hLb (abs_nonneg _) (by norm_num)
      _ = 2 ^ 52 := by norm_num
  have hMM1 : 2 ^ 104 ≤ |Ma * Mb| := by
    rw [abs_mul]; calc (2 : ℤ) ^ 104 = 2 ^ 52 * 2 ^ 52 := by norm_num
      _ ≤ |Ma| * |Mb| := mul_le_mul hMa1 hMb1 (by norm_num) (abs_nonneg _)
  have hMM2 : |Ma * Mb| < 2 ^ 106 := by
    rw [abs_mul]
    calc |Ma| * |Mb| < 2 ^ 53 * 2 ^ 53 := mul_lt_mul'' hMa2 hMb2 (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 106 := by norm_num
  obtain ⟨P, hP, hdv, hdb⟩ := resid_int fc hab' hMM1 hMM2 hc
  set d : ℤ := Ma * Mb - P * 2 ^ 51 with hd
  have hMa : Ma = 2 ^ 27 * Ka + La := by rw [hLad]; ring
  have hMb : Mb = 2 ^ 27 * Kb + Lb := by rw [hLbd]; ring
  -- `al = La·2^Ea`, `bl = Lb·2^Eb`
  obtain ⟨fla, vla⟩ := sub_intM m fa fha La Ea (by
      rw [hva, vha, hLad]; dkzc)
    (hLa.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨flb, vlb⟩ := sub_intM m fb fhb Lb Eb (by
      rw [hvb, vhb, hLbd]; dkzc)
    (hLb.trans (by norm_num)) (by omega) (by omega)
  -- `ah·bh = Ka·Kb·2^(E+54)`
  obtain ⟨f1, v1⟩ := mul_intM m fha fhb (Ka * Kb) (E + 54) (by
      rw [vha, vhb, hEd]; dkzc)
    (hKK.trans (by norm_num)) (by omega) (by omega)
  -- `q1 = ah·bh - p`
  obtain ⟨f2, v2⟩ := sub_intM m f1 fc (8 * Ka * Kb - P) (E + 51) (by
      rw [v1, hP]; dkzc) (by
      have e : 2 ^ 51 * (8 * Ka * Kb - P) = d - 2 ^ 27 * (Ka * Lb) - 2 ^ 27 * (La * Kb) - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize Ka * Lb = x at e hKL
      generalize La * Kb = x' at e hLK
      generalize La * Lb = y at e hLL
      generalize 8 * Ka * Kb - P = n at e ⊢
      rw [abs_le] at hKL hLK hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- the cross products and their sum
  obtain ⟨f3, v3⟩ := mul_intM m fha flb (Ka * Lb) (E + 27) (by
      rw [vha, vlb, hEd]; dkzc)
    (hKL.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mul_intM m fla fhb (La * Kb) (E + 27) (by
      rw [vla, vhb, hEd]; dkzc)
    (hLK.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f5, v5⟩ := add_intM m f3 f4 (Ka * Lb + La * Kb) (E + 27) (by rw [v3, v4]; dkzc)
    (by rw [abs_le] at hKL hLK ⊢; constructor <;> omega) (by omega) (by omega)
  -- `q2 = q1 + (ah·bl + al·bh)`
  obtain ⟨f6, v6⟩ := add_intM m f2 f5 (2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb)) (E + 27) (by
      rw [v2, v5]; dkzc) (by
      have e : 2 ^ 27 * (2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb)) = d - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize La * Lb = y at e hLL
      generalize 2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb) = n at e ⊢
      rw [abs_le] at hLL hdb ⊢; omega)
    (by omega) (by omega)
  -- `al·bl`, and the sum
  obtain ⟨f7, v7⟩ := mul_intM m fla flb (La * Lb) E (by
      rw [vla, vlb, hEd]; dkzc)
    (hLL.trans (by norm_num)) (by omega) (by omega)
  have e : (2 : ℤ) ^ 27 * (2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb)) + La * Lb = d := by
    rw [hd, hMa, hMb]; ring
  have hs := congrArg₂ (· + ·) v6 v7
  rw [show (((2 ^ 24 * (8 * Ka * Kb - P) + (Ka * Lb + La * Kb) : ℤ) : ℝ) * 2 ^ (E + 27) +
      ((La * Lb : ℤ) : ℝ) * 2 ^ E) = val a * val b - val c by rw [hdv, ← e]; dkzc] at hs
  have hbig : |val a * val b - val c| ≤ 2 ^ (1023 : ℤ) := by
    refine hc.trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul ha1 hb1 (abs_nonneg _) (two_zpow_pos _).le
    rw [← zpow_add₀ two_ne_zero, show (500 : ℤ) + 500 = 1000 by norm_num] at h1
    have h2 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 := mul_nonneg (abs_nonneg (val a)) (abs_nonneg (val b))
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at h2 ⊢
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at h1 h2
    linarith only [h1, h2, h3]
  obtain ⟨f8, v8⟩ := addM_spec m f6 f7 (by rw [hs]; exact hbig)
  exact ⟨f8, by unfold dkPM; rw [v8, hs]⟩

/-! ## The error of a product -/

/-- With a zero factor every value is zero. -/
private theorem dkPM_zero (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (fha : Fin64 (dkH a)) (fhb : Fin64 (dkH b)) (h : (val a = 0 ∧ val (dkH a) = 0) ∨
      (val b = 0 ∧ val (dkH b) = 0))
    (fla : Fin64 (ExecFloat.Binary.sub a (dkH a) m)) (flb : Fin64 (ExecFloat.Binary.sub b (dkH b) m))
    (hla : val a = 0 → val (ExecFloat.Binary.sub a (dkH a) m) = 0)
    (hlb : val b = 0 → val (ExecFloat.Binary.sub b (dkH b) m) = 0) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ Fin64 (dkPM m a b (ExecFloat.Binary.mul a b m)) ∧
      val (dkPM m a b (ExecFloat.Binary.mul a b m)) = 0 ∧ val (ExecFloat.Binary.mul a b m) = 0 := by
  have z0 : ∀ {x y : Binary64}, Fin64 x → Fin64 y → (val x = 0 ∨ val y = 0) →
      Fin64 (ExecFloat.Binary.mul x y m) ∧ val (ExecFloat.Binary.mul x y m) = 0 := fun fx fy h => by
    obtain ⟨f, v⟩ := mul_intM m fx fy 0 0 (by rcases h with h | h <;> simp [h]) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨f, by rw [v]; simp⟩
  have za : ∀ {x y : Binary64}, Fin64 x → Fin64 y → val x = 0 → val y = 0 →
      Fin64 (ExecFloat.Binary.add x y m) ∧ val (ExecFloat.Binary.add x y m) = 0 := fun fx fy hx hy => by
    obtain ⟨f, v⟩ := add_intM m fx fy 0 0 (by simp [hx, hy]) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨f, by rw [v]; simp⟩
  have zs : ∀ {x y : Binary64}, Fin64 x → Fin64 y → val x = 0 → val y = 0 →
      Fin64 (ExecFloat.Binary.sub x y m) ∧ val (ExecFloat.Binary.sub x y m) = 0 := fun fx fy hx hy => by
    obtain ⟨f, v⟩ := sub_intM m fx fy 0 0 (by simp [hx, hy]) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨f, by rw [v]; simp⟩
  have k1 : val a = 0 ∨ val b = 0 := h.imp And.left And.left
  have k2 : val (dkH a) = 0 ∨ val (dkH b) = 0 := h.imp And.right And.right
  have k3 : val (dkH a) = 0 ∨ val (ExecFloat.Binary.sub b (dkH b) m) = 0 := h.imp And.right (hlb ·.1)
  have k4 : val (ExecFloat.Binary.sub a (dkH a) m) = 0 ∨ val (dkH b) = 0 := h.imp (hla ·.1) And.right
  have k5 := h.imp (hla ·.1) (hlb ·.1)
  obtain ⟨fp, vp⟩ := z0 fa fb k1
  obtain ⟨f1, v1⟩ := z0 fha fhb k2
  obtain ⟨f2, v2⟩ := zs f1 fp v1 vp
  obtain ⟨f3, v3⟩ := z0 fha flb k3
  obtain ⟨f4, v4⟩ := z0 fla fhb k4
  obtain ⟨f5, v5⟩ := za f3 f4 v3 v4
  obtain ⟨f6, v6⟩ := za f2 f5 v2 v5
  obtain ⟨f7, v7⟩ := z0 fla flb k5
  obtain ⟨f8, v8⟩ := za f6 f7 v6 v7
  exact ⟨fp, f8, v8, vp⟩

/-- The low half is finite, and zero for a zero. -/
private theorem dkL_fin (m : Mode) {a : Binary64} (fa : Fin64 a)
    (ha0 : val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (dkH a) ∧ Fin64 (ExecFloat.Binary.sub a (dkH a) m) ∧
      (val a = 0 → val (dkH a) = 0 ∧ val (ExecFloat.Binary.sub a (dkH a) m) = 0) := by
  rcases ha0 with h | h
  · obtain ⟨f, v⟩ := dkH_of_zero fa h
    obtain ⟨g, w⟩ := sub_intM m fa f 0 0 (by simp [h, v]) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨f, g, fun _ => ⟨v, by rw [w]; simp⟩⟩
  · obtain ⟨M, K, E, hv, fh, vh, -, -, hL, -, hE1, hE2⟩ := dkH_halves fa h ha1
    obtain ⟨g, -⟩ := sub_intM m fa fh (M - 2 ^ 27 * K) E (by rw [hv, vh]; dkzc)
      (hL.trans (by norm_num)) (by omega) (by omega)
    refine ⟨fh, g, fun h0 => ?_⟩
    rw [h0, abs_zero] at h
    exact absurd h (not_le.2 (two_zpow_pos _))

/-- **Dekker's product in any mode**: the error of `ab` rounded in `m`, exactly, for factors that are zero
or between `2^-484` and `2^500` in magnitude. -/
theorem dkPM_spec (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : val a = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val a|) (ha1 : |val a| ≤ 2 ^ (500 : ℤ))
    (hb0 : val b = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|) (hb1 : |val b| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ Fin64 (dkPM m a b (ExecFloat.Binary.mul a b m)) ∧
      val (dkPM m a b (ExecFloat.Binary.mul a b m)) =
        val a * val b - val (ExecFloat.Binary.mul a b m) := by
  obtain ⟨fha, fla, za⟩ := dkL_fin m fa ha0 ha1
  obtain ⟨fhb, flb, zb⟩ := dkL_fin m fb hb0 hb1
  have zero : (val a = 0 ∨ val b = 0) → _ := fun h => dkPM_zero m fa fb fha fhb
    (h.imp (fun h => ⟨h, (za h).1⟩) (fun h => ⟨h, (zb h).1⟩)) fla flb (fun h => (za h).2) (fun h => (zb h).2)
  have zero' : (val a = 0 ∨ val b = 0) → Fin64 (ExecFloat.Binary.mul a b m) ∧
      Fin64 (dkPM m a b (ExecFloat.Binary.mul a b m)) ∧ val (dkPM m a b (ExecFloat.Binary.mul a b m)) =
        val a * val b - val (ExecFloat.Binary.mul a b m) := fun h => by
    obtain ⟨f, g, v, w⟩ := zero h
    exact ⟨f, g, by rw [v, w, sub_zero, eq_comm, mul_eq_zero]; exact h⟩
  rcases ha0 with h | ha0
  · exact zero' (.inl h)
  rcases hb0 with h | hb0
  · exact zero' (.inr h)
  have hr : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul ha1 hb1 (abs_nonneg _) (two_zpow_pos _).le).trans ?_
    rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, vp⟩ := mulM_spec m fa fb hr
  have g := onGrid_neg (mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) ha0 hb0 (by norm_num))
  rw [neg_sub, ← vp] at g
  have hlow : (2 : ℝ) ^ (-968 : ℤ) ≤ |val a * val b| := by
    rw [abs_mul, show (-968 : ℤ) = -484 + -484 by norm_num, zpow_add₀ two_ne_zero]
    exact mul_le_mul ha0 hb0 (two_zpow_pos _).le (abs_nonneg _)
  have hc : |val a * val b - val (ExecFloat.Binary.mul a b m)| ≤ 1 / 2 ^ 49 * |val a * val b| := by
    have e := roundAtM_err m (val a * val b)
    rw [← vp, abs_sub_comm] at e
    have hη : 2 * η ≤ 1 / 2 ^ 60 * 2 ^ (-968 : ℤ) := by unfold η; norm_num
    have hη' := hη.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    rw [hu] at e
    linarith only [e, hη', abs_nonneg (val a * val b)]
  obtain ⟨f, v⟩ := dkPM_resid m fa fb fp ha0 ha1 hb0 hb1 hc
  exact ⟨fp, f, by rw [v, roundAtM_of_onGrid m g]⟩

end Mathri.F64
