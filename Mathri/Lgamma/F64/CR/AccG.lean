/-
The cells of the accurate path of `lgamma` and `tgamma` (`gEval`): `gIdx` finds a cell whose radius
holds `a - c`, so the certificates (`AccCert.cell_ok`) and Horner's scheme (`fhor_err`) give
`gEval_spec`, and, at `c = 1, 2`, the relative `gEval_spec_rel`.
-/
module

public import Mathri.Lgamma.F64.CR.Acc
public import Mathri.Lgamma.F64.CR.AccHor
import Mathri.Lgamma.F64.CR.AccCert

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.Lgamma.F64.CR

set_option exponentiation.threshold 2000

/-- The default cell of `gEval`. -/
private abbrev dG : GCellA := ⟨0, 0, [], 0, 0, 0, 0, 0, 0⟩

/-- The center and radius of the cell `k`, and the number of its coefficients. -/
private theorem cell_data :
    (List.range 49).all (fun k =>
      let g := AccData.gcells.getD k dG
      decide (g.c = (8 + (k % 8 : ℕ)) * 2 ^ (k / 8) / 16) &&
        decide (g.r = if k = 48 then 1 else 2 ^ (k / 8) / 32) &&
        decide (g.A.length ≤ 60 ∧ g.r * 2 ^ g.s ≤ 1 ∧ g.s ≤ 5)) = true := by
  decide +kernel

private theorem cell_c_r {k : ℕ} (hk : k < 49) :
    (AccData.gcells.getD k dG).c = (8 + (k % 8 : ℕ)) * 2 ^ (k / 8) / 16 ∧
      (AccData.gcells.getD k dG).r = (if k = 48 then 1 else 2 ^ (k / 8) / 32) ∧
      (AccData.gcells.getD k dG).A.length ≤ 60 ∧
      (AccData.gcells.getD k dG).r * 2 ^ (AccData.gcells.getD k dG).s ≤ 1 ∧
      (AccData.gcells.getD k dG).s ≤ 5 := by
  have h := List.all_eq_true.1 cell_data k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The cell of `a`: its index, `z = a - c` in fixed point, and `|z| ≤ r`. -/
private theorem gIdx_spec {a : ℕ} (h1 : 2 ^ 191 ≤ a) (h2 : a < 33 * 2 ^ 192) :
    (gIdx a).1 < 49 ∧
      ((gIdx a).2 : ℝ) / 2 ^ 192 = (a : ℝ) / 2 ^ 192 - (AccData.gcells.getD (gIdx a).1 dG).c ∧
      |((gIdx a).2 : ℝ) / 2 ^ 192| ≤ ((AccData.gcells.getD (gIdx a).1 dG).r : ℝ) := by
  have ha : a ≠ 0 := by omega
  set p := Nat.log2 a with hp
  have hlo : 2 ^ p ≤ a := Nat.log2_self_le ha
  have hhi : a < 2 ^ (p + 1) := Nat.lt_log2_self
  have hp1 : 191 ≤ p := (Nat.le_log2 ha).2 h1
  have hp2 : p < 198 := (Nat.log2_lt ha).2 (lt_of_lt_of_le h2 (by norm_num))
  -- `q` the eidx, `b = 2^(q + 187)` the sixteenth of the binade
  obtain ⟨q, hq⟩ : ∃ q, p = q + 191 := ⟨p - 191, by omega⟩
  have hq6 : q ≤ 6 := by omega
  set b := 2 ^ (q + 187) with hb
  have hb0 : 0 < b := by positivity
  have hpb : 2 ^ (p - 4) = b := by rw [hb, hq]; congr 1
  have h16 : 2 ^ p = 16 * b := by
    rw [hb, hq, show q + 191 = 4 + (q + 187) by omega, pow_add]; norm_num
  have h32 : 2 ^ (p + 1) = 32 * b := by rw [pow_succ, h16]; ring
  set v := a / b - 16 with hv
  have hv16 : 16 ≤ a / b := (Nat.le_div_iff_mul_le hb0).2 (by omega)
  have hv32 : a / b < 32 := (Nat.div_lt_iff_lt_mul hb0).2 (by omega)
  have hdm := Nat.div_add_mod a b
  have hmod := Nat.mod_lt a hb0
  have hab : a = (16 + v) * b + a % b := by
    have : a / b = 16 + v := by omega
    rw [this, mul_comm] at hdm
    omega
  set i := (v + 1) / 2 with hi
  have hi8 : i ≤ 8 := by omega
  have h188 : 2 ^ (q + 188) = 2 * b := by rw [pow_succ]; ring
  have h189 : 2 ^ (q + 189) = 4 * b := by rw [pow_succ, h188]; ring
  have hidx : gIdx a = (8 * (if i = 8 then q + 1 else q) + (if i = 8 then 0 else i),
      (a : ℤ) - ((8 + (if i = 8 then 0 else i)) *
        2 ^ ((if i = 8 then q + 1 else q) + 188) : ℕ)) := by
    have e1 : p + 1 - 191 = q + 1 := by omega
    have e2 : p - 191 = q := by omega
    unfold gIdx
    simp only [← hp, hpb, ← hv, ← hi, e1, e2]
  have hc6 : q = 6 → v = 0 := by
    intro h6
    have h33 : a < 33 * 2 ^ 192 := h2
    have hbv : b = 2 ^ 193 := by rw [hb, h6]
    have : a / b < 17 := (Nat.div_lt_iff_lt_mul hb0).2 (by rw [hbv]; omega)
    omega
  obtain ⟨E, I, hE, hI, hk, hz⟩ : ∃ E I, E = (if i = 8 then q + 1 else q) ∧
      I = (if i = 8 then 0 else i) ∧ (gIdx a).1 = 8 * E + I ∧
      (gIdx a).2 = (a : ℤ) - ((8 + I) * 2 ^ (E + 188) : ℕ) :=
    ⟨_, _, rfl, rfl, by rw [hidx], by rw [hidx]⟩
  have hI8 : I < 8 := by rw [hI]; split <;> omega
  have hE6 : E ≤ 6 := by
    rw [hE]; split
    · rename_i h8
      have : q ≠ 6 := fun h6 => by have := hc6 h6; omega
      omega
    · omega
  have hE6I : E = 6 → I = 0 := by
    intro h6
    rw [hE] at h6; rw [hI]
    split
    · rfl
    · rename_i h8
      rw [ite_eq_right h8] at h6
      have := hc6 h6
      omega
  have hk49 : (gIdx a).1 < 49 := by
    rw [hk]
    rcases Nat.lt_or_ge E 6 with h | h
    · omega
    · have := hE6I (by omega); omega
  have hkdiv : (gIdx a).1 / 8 = E := by rw [hk]; omega
  have hkmod : (gIdx a).1 % 8 = I := by rw [hk]; omega
  obtain ⟨hc, hr, -⟩ := cell_c_r hk49
  rw [hkdiv, hkmod] at hc
  rw [hkdiv] at hr
  -- the center in fixed point
  have hcfix : ((AccData.gcells.getD (gIdx a).1 dG).c : ℝ) =
      (((8 + I) * 2 ^ (E + 188) : ℕ) : ℝ) / 2 ^ 192 := by
    rw [hc]
    push_cast
    rw [pow_add]
    field_simp
    ring
  have hzR : ((gIdx a).2 : ℝ) / 2 ^ 192 =
      (a : ℝ) / 2 ^ 192 - (AccData.gcells.getD (gIdx a).1 dG).c := by
    rw [hcfix, hz]; push_cast; ring
  refine ⟨hk49, hzR, ?_⟩
  -- the bound on `z`, in integers
  have hN : |(gIdx a).2| ≤ (if (gIdx a).1 = 48 then 2 ^ 192 else 2 ^ E * 2 ^ 187 : ℤ) := by
    have h187 : b = 2 ^ q * 2 ^ 187 := by rw [hb, pow_add]
    by_cases h8 : i = 8
    · have hE' : E = q + 1 := by rw [hE, ite_eq_left h8]
      have hI' : I = 0 := by rw [hI, ite_eq_left h8]
      have hv15 : v = 15 := by omega
      have hc' : (8 + I) * 2 ^ (E + 188) = 32 * b := by
        rw [hI', hE', show q + 1 + 188 = q + 189 by omega, h189]; ring
      have ha' : 31 * b ≤ a ∧ a < 32 * b := by
        rw [hv15] at hab; omega
      have hzb : |(gIdx a).2| ≤ (b : ℤ) := by
        rw [hz, hc', abs_le]; omega
      split_ifs with h48
      · have hq5 : q = 5 := by rw [hk, hE', hI'] at h48; omega
        have : (b : ℤ) = 2 ^ 192 := by exact_mod_cast (show b = 2 ^ 192 by rw [hb, hq5])
        omega
      · have : (b : ℤ) ≤ 2 ^ E * 2 ^ 187 := by
          have hle : b ≤ 2 ^ E * 2 ^ 187 := by
            rw [h187, hE']
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))
          exact_mod_cast hle
        omega
    · have hE' : E = q := by rw [hE, ite_eq_right h8]
      have hI' : I = i := by rw [hI, ite_eq_right h8]
      have hc' : (8 + I) * 2 ^ (E + 188) = (16 + 2 * i) * b := by
        rw [hE', h188, hI']; ring
      have hvi : (v : ℤ) + 1 = 2 * i ∨ (v : ℤ) = 2 * i := by omega
      have hzb : |(gIdx a).2| ≤ (b : ℤ) := by
        rw [hz, hc', abs_le]
        have hab' : (a : ℤ) = (16 + v) * b + (a % b : ℕ) := by exact_mod_cast hab
        have hm : ((a % b : ℕ) : ℤ) < b := by exact_mod_cast hmod
        have hm0 : (0 : ℤ) ≤ (a % b : ℕ) := Int.natCast_nonneg _
        push_cast at hab' hm hm0 ⊢
        rcases hvi with h | h
        · have e : (16 + 2 * (i : ℤ)) = 17 + v := by omega
          rw [e, hab']
          constructor <;> nlinarith only [hm, hm0]
        · have e : (16 + 2 * (i : ℤ)) = 16 + v := by omega
          rw [e, hab']
          constructor <;> nlinarith only [hm, hm0]
      split_ifs with h48
      · have hq6' : q = 6 := by
          rw [hk, hE'] at h48
          have : I < 8 := hI8
          omega
        have hv0 := hc6 hq6'
        have hi0 : i = 0 := by omega
        have : (b : ℤ) = 2 ^ 193 := by exact_mod_cast (show b = 2 ^ 193 by rw [hb, hq6'])
        have h33 : (a : ℤ) < 33 * 2 ^ 192 := by exact_mod_cast h2
        have ha0 : (32 : ℤ) * 2 ^ 192 ≤ a := by
          have h0 : 16 * b ≤ a := h16 ▸ hlo
          have h1' : (16 : ℤ) * b ≤ a := by exact_mod_cast h0
          omega
        rw [hz, hc', hi0, abs_le]
        push_cast
        omega
      · have : (b : ℤ) = 2 ^ E * 2 ^ 187 := by
          exact_mod_cast (show b = 2 ^ E * 2 ^ 187 by rw [h187, hE'])
        omega
  have hrR : ((AccData.gcells.getD (gIdx a).1 dG).r : ℝ) =
      ((if (gIdx a).1 = 48 then 2 ^ 192 else 2 ^ E * 2 ^ 187 : ℤ) : ℝ) / 2 ^ 192 := by
    rw [hr]
    split_ifs
    · norm_num
    · have e : (2 : ℝ) ^ 192 = 2 ^ 187 * 32 := by rw [show 192 = 187 + 5 by rfl, pow_add]; norm_num
      simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, e]
      field_simp
  rw [hrR, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hN

private theorem hErr_le_length {R : ℝ} (hR : 0 ≤ R) (h1 : R ≤ 1) : ∀ n, hErr R n ≤ n
  | 0 => by simp [hErr]
  | 1 => by simp [hErr]
  | n + 2 => by
    have ih := hErr_le_length hR h1 (n + 1)
    have h0 := hErr_nonneg hR (n + 1)
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    simp only [hErr]
    push_cast at ih ⊢
    linarith only [ih, h2]

private theorem pv_P (g : GCellA) (z : ℝ) : pv g.P z = pv (fixP g.A) (z * 2 ^ g.s) := by
  have h : ∀ A : List ℤ, fixP A = A.map fun a : ℤ => (a : ℚ) / 2 ^ 192 := fun A => by
    induction A with
    | nil => rfl
    | cons a A ih => rw [List.map_cons, ← ih]; rfl
  unfold GCellA.P
  rw [pv_scaleP, h, mul_comm z]
  push_cast
  field_simp

/-- `z·2^s` of the cell of `a`, in fixed point: at most `1`. -/
private theorem gIdx_u {a : ℕ} (h1 : 2 ^ 191 ≤ a) (h2 : a < 33 * 2 ^ 192) :
    ((((gIdx a).2 * 2 ^ (gCell (gIdx a).1).s : ℤ)) : ℝ) / 2 ^ 192 =
        ((gIdx a).2 : ℝ) / 2 ^ 192 * 2 ^ (gCell (gIdx a).1).s ∧
      |(((gIdx a).2 * 2 ^ (gCell (gIdx a).1).s : ℤ) : ℝ) / 2 ^ 192| ≤ 1 := by
  obtain ⟨hk, -, hzr⟩ := gIdx_spec h1 h2
  obtain ⟨-, -, -, hrs, -⟩ := cell_c_r hk
  have e : ((((gIdx a).2 * 2 ^ (gCell (gIdx a).1).s : ℤ)) : ℝ) / 2 ^ 192 =
      ((gIdx a).2 : ℝ) / 2 ^ 192 * 2 ^ (gCell (gIdx a).1).s := by push_cast; ring
  refine ⟨e, ?_⟩
  have hR : ((gCell (gIdx a).1).r : ℝ) * 2 ^ (gCell (gIdx a).1).s ≤ 1 := by exact_mod_cast hrs
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (gCell (gIdx a).1).s)]
  exact (mul_le_mul_of_nonneg_right hzr (by positivity)).trans hR

/-- The index of the cell of `a`, and `z·2^s` in integers. -/
theorem gIdx_bnd {a : ℕ} (h1 : 2 ^ 191 ≤ a) (h2 : a < 33 * 2 ^ 192) :
    (gIdx a).1 < 49 ∧ ((gIdx a).2 * 2 ^ (gCell (gIdx a).1).s).natAbs ≤ 2 ^ 192 := by
  refine ⟨(gIdx_spec h1 h2).1, ?_⟩
  have h := (gIdx_u h1 h2).2
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192), div_le_one (by positivity)] at h
  have h' : |(gIdx a).2 * 2 ^ (gCell (gIdx a).1).s| ≤ (2 : ℤ) ^ 192 := by exact_mod_cast h
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- Horner's scheme for `|z| ≤ 1`: one unit, and `n·|z|` for the later steps. -/
private theorem fhor_err_rel {z : ℤ} (hz : |(z : ℝ) / 2 ^ 192| ≤ 1) : ∀ as : List ℤ,
    |(fhor z as : ℝ) - 2 ^ 192 * pv (fixP as) ((z : ℝ) / 2 ^ 192)| ≤
      (1 : ℝ) + (as.length : ℝ) * |(z : ℝ) / 2 ^ 192|
  | [] => by simp [fhor, fixP]
  | [a] => by
      have h := fhor_err hz [a]
      have := abs_nonneg ((z : ℝ) / 2 ^ 192)
      simp only [hErr, List.length_cons, List.length_nil] at h ⊢
      push_cast
      linarith only [h, this]
  | a :: a' :: as => by
      have ih := (fhor_err hz (a' :: as)).trans (hErr_le_length zero_le_one le_rfl _)
      set v : ℝ := (z : ℝ) / 2 ^ 192 with hv
      set H := fhor z (a' :: as) with hH
      set S := pv (fixP (a' :: as)) v with hS
      have hP : pv (fixP (a :: a' :: as)) v = (a : ℝ) / 2 ^ 192 + v * S := by simp [fixP, hS]
      have hf : fhor z (a :: a' :: as) = a + fmul z H := rfl
      have e1 := abs_fmul_sub_le z H
      have e2 : |v * ((H : ℝ) - 2 ^ 192 * S)| ≤ |v| * (a' :: as).length := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
      have hsplit : (fhor z (a :: a' :: as) : ℝ) - 2 ^ 192 * pv (fixP (a :: a' :: as)) v =
          ((fmul z H : ℝ) - (z : ℝ) * H / 2 ^ 192) + v * ((H : ℝ) - 2 ^ 192 * S) := by
        rw [hf, hP, hv]; push_cast; field_simp; ring
      rw [hsplit]
      have h0 := abs_nonneg v
      have e3 : ((a :: a' :: as).length : ℝ) = (a' :: as).length + 1 := by
        rw [List.length_cons]; push_cast; ring
      rw [e3]
      have h3 := abs_add_le ((fmul z H : ℝ) - (z : ℝ) * H / 2 ^ 192) (v * ((H : ℝ) - 2 ^ 192 * S))
      generalize ((a' :: as).length : ℝ) = n at e2 ⊢
      refine (h3.trans (add_le_add e1 e2)).trans ?_
      rw [add_mul, one_mul, mul_comm |v| n]
      linarith only [h0]

/-- **The cells**: on `2^191 ≤ a < 33·2^192`, `gEval a` is within `2^43` of `log Γ(a/2^192)·2^192`
(the cells to `2^-150`, Horner's scheme to `2^-186`). -/
theorem gEval_spec {a : ℕ} (h1 : 2 ^ 191 ≤ a) (h2 : a < 33 * 2 ^ 192) :
    |(gEval a : ℝ) - 2 ^ 192 * Real.log (Real.Gamma ((a : ℝ) / 2 ^ 192))| ≤ 2 ^ 43 := by
  obtain ⟨hk, hz, hzr⟩ := gIdx_spec h1 h2
  obtain ⟨-, -, hlen, -⟩ := cell_c_r hk
  have hok := AccCert.cell_ok _ hk dG
  have hP := GCellA.ok_spec hok hzr
  have e : ((AccData.gcells.getD (gIdx a).1 dG).c : ℝ) + ((gIdx a).2 : ℝ) / 2 ^ 192 =
      (a : ℝ) / 2 ^ 192 := by rw [hz]; ring
  rw [e] at hP
  obtain ⟨hue, hu⟩ := gIdx_u h1 h2
  have hH := fhor_err hu (gCell (gIdx a).1).A
  have hEl := hErr_le_length zero_le_one le_rfl (gCell (gIdx a).1).A.length
  have hlenR : ((gCell (gIdx a).1).A.length : ℝ) ≤ 60 := by exact_mod_cast hlen
  rw [hue, ← pv_P] at hH
  unfold gEval
  set H := (fhor ((gIdx a).2 * 2 ^ (gCell (gIdx a).1).s) (gCell (gIdx a).1).A : ℝ) with hHd
  set Q := pv (AccData.gcells.getD (gIdx a).1 dG).P (((gIdx a).2 : ℝ) / 2 ^ 192) with hQd
  set L := Real.log (Real.Gamma ((a : ℝ) / 2 ^ 192)) with hLd
  have hP2 : |2 ^ 192 * Q - 2 ^ 192 * L| ≤ 2 ^ 42 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 2 ^ 192)
    exact this.trans (by norm_num)
  have t := abs_sub_le H (2 ^ 192 * Q) (2 ^ 192 * L)
  have h43 : (60 : ℝ) + 2 ^ 42 ≤ 2 ^ 43 := by norm_num
  linarith only [t, hH, hP2, hEl, hlenR, h43]

/-- **The cells at `1` and `2`** (indices `8` and `16`): relative to `log Γ(a/2^192)`, which is at
least a quarter of `|a - c|`; Horner's scheme adds at most `2` units. -/
theorem gEval_spec_rel {a : ℕ} (h1 : 2 ^ 191 ≤ a) (h2 : a < 33 * 2 ^ 192)
    (hk : (gIdx a).1 = 8 ∨ (gIdx a).1 = 16) :
    |(gEval a : ℝ) - 2 ^ 192 * Real.log (Real.Gamma ((a : ℝ) / 2 ^ 192))| ≤
        1 / 2 ^ 140 * (2 ^ 192 * |Real.log (Real.Gamma ((a : ℝ) / 2 ^ 192))|) + 2 ∧
      |((gIdx a).2 : ℝ) / 2 ^ 192| / 4 ≤ |Real.log (Real.Gamma ((a : ℝ) / 2 ^ 192))| := by
  obtain ⟨hk49, hz, hzr⟩ := gIdx_spec h1 h2
  obtain ⟨-, -, hlen, -, hs5⟩ := cell_c_r hk49
  have hok : (AccData.gcells.getD (gIdx a).1 dG).rel.ok1 = true := by
    rcases hk with h | h <;> rw [h]
    · exact AccCert.cell8_ok1 dG
    · exact AccCert.cell16_ok1 dG
  have hP := GCellA.ok1_spec hok (z := ((gIdx a).2 : ℝ) / 2 ^ 192) hzr
  change |pv (AccData.gcells.getD (gIdx a).1 dG).P (((gIdx a).2 : ℝ) / 2 ^ 192) -
      Real.log (Real.Gamma (((AccData.gcells.getD (gIdx a).1 dG).c : ℝ) +
        ((gIdx a).2 : ℝ) / 2 ^ 192))| ≤
      1 / 2 ^ 141 * |Real.log (Real.Gamma (((AccData.gcells.getD (gIdx a).1 dG).c : ℝ) +
        ((gIdx a).2 : ℝ) / 2 ^ 192))| ∧
      |((gIdx a).2 : ℝ) / 2 ^ 192| / 4 ≤ |Real.log (Real.Gamma
        (((AccData.gcells.getD (gIdx a).1 dG).c : ℝ) + ((gIdx a).2 : ℝ) / 2 ^ 192))| at hP
  have e : ((AccData.gcells.getD (gIdx a).1 dG).c : ℝ) + ((gIdx a).2 : ℝ) / 2 ^ 192 =
      (a : ℝ) / 2 ^ 192 := by rw [hz]; ring
  rw [e] at hP
  refine ⟨?_, hP.2⟩
  obtain ⟨hue, hu⟩ := gIdx_u h1 h2
  have hH := fhor_err_rel hu (gCell (gIdx a).1).A
  have hlenR : ((gCell (gIdx a).1).A.length : ℝ) ≤ 60 := by exact_mod_cast hlen
  have hsR : (2 : ℝ) ^ (gCell (gIdx a).1).s ≤ 32 :=
    (pow_le_pow_right₀ one_le_two hs5).trans (by norm_num)
  rw [hue, ← pv_P, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (gCell (gIdx a).1).s)] at hH
  unfold gEval
  set H := (fhor ((gIdx a).2 * 2 ^ (gCell (gIdx a).1).s) (gCell (gIdx a).1).A : ℝ) with hHd
  set Q := pv (AccData.gcells.getD (gIdx a).1 dG).P (((gIdx a).2 : ℝ) / 2 ^ 192) with hQd
  set L := Real.log (Real.Gamma ((a : ℝ) / 2 ^ 192)) with hLd
  have hz0 := abs_nonneg (((gIdx a).2 : ℝ) / 2 ^ 192)
  have hE : ((gCell (gIdx a).1).A.length : ℝ) *
      (|((gIdx a).2 : ℝ) / 2 ^ 192| * 2 ^ (gCell (gIdx a).1).s) ≤ 7680 * |L| := by
    have h3 := mul_le_mul_of_nonneg_left hsR hz0
    have h4 := mul_le_mul hlenR h3 (by positivity) (by norm_num)
    linarith only [h4, hP.2]
  have hP2 : |2 ^ 192 * Q - 2 ^ 192 * L| ≤ 1 / 2 ^ 141 * (2 ^ 192 * |L|) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    have := mul_le_mul_of_nonneg_left hP.1 (by positivity : (0 : ℝ) ≤ 2 ^ 192)
    exact this.trans_eq (by ring)
  have t := abs_sub_le H (2 ^ 192 * Q) (2 ^ 192 * L)
  have hL0 := abs_nonneg L
  have h51 : 7680 * |L| + 1 / 2 ^ 141 * (2 ^ 192 * |L|) ≤ 1 / 2 ^ 140 * (2 ^ 192 * |L|) := by
    have e : (1 : ℝ) / 2 ^ 140 * (2 ^ 192 * |L|) = 2 ^ 52 * |L| := by ring
    have e' : (1 : ℝ) / 2 ^ 141 * (2 ^ 192 * |L|) = 2 ^ 51 * |L| := by ring
    rw [e, e']
    linarith only [hL0]
  have hH' := hH.trans (add_le_add le_rfl hE)
  refine (t.trans (add_le_add hH' hP2)).trans ?_
  linarith only [h51]

end Mathri.Lgamma
