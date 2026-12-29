/-
The evaluation of the 64 coefficients of a cell of the transition region (`t2_ok`), the number of the cell and the place in it (`rint8`,
`tx_ok`), and the arguments (`tc_ok`).
-/
module

public import Mathri.Special.BesselN.F32.TrnFn
public import Mathri.Special.BesselN.F32.TrnCell
public import Mathri.Special.BesselN.F32.OscRel
import Mathri.Special.BesselN.F32.OscPoly
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta
open FloatLib.Floats
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000

/-! ## The evaluation -/

theorem row64_ok {T : List (BitVec 64)} {q : ℕ} (hT : 64 * q + 64 ≤ T.length) (hT2 : T.length ≤ 2 ^ 20) {r : BitVec 32} (hr : r.toNat = 64 * q)
    {a k : ℕ} (h : a + k ≤ 64) : rowF T r a k = fls (((cw64 T q).drop a).take k) := by
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · simp [rowF, fls, cw64]; omega
  · have hj : j < k := by simpa [rowF] using h1
    simp only [rowF, fls, cw64, List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [rwF, BitVec.toNat_add, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 64 * q + (a + j) < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 64 * q + (a + j) < T.length)]

private theorem absS_nonneg : ∀ R : List (List ℕ), 0 ≤ absS R
  | [] => le_rfl
  | _ :: R => add_nonneg (absF_nonneg _) (absS_nonneg R)

theorem tv_le {t s : ℝ} (ht : |t| ≤ 1) (hs : |s| ≤ 1) : ∀ R : List (List ℕ), |tv t s R| ≤ absS R
  | [] => by simp [tv, absS]
  | r :: R => by
    rw [tv, absS]
    refine (abs_add_le _ _).trans (add_le_add (pvF_le hs) ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (tv_le ht hs R)

/-- The rows. -/
private theorem rows_ok (fma : Bool) {T : List (BitVec 64)} {q : ℕ} (hT : 64 * q + 64 ≤ T.length) (hT2 : T.length ≤ 2 ^ 20) {r : BitVec 32}
    (hr : r.toNat = 64 * q) {u : Binary64} (fu : Fin64 u) (hu : |val u| ≤ 1) {t : ℝ} (ht : |t| ≤ 1) : ∀ l : List (ℕ × ℕ),
    (∀ p ∈ l, p.1 + p.2 ≤ 64 ∧ p.2 ≤ 16) →
    (∀ w ∈ l.map (fun p => ((cw64 T q).drop p.1).take p.2), ∀ c ∈ fls w, Fin64 c) → absS (l.map fun p => ((cw64 T q).drop p.1).take p.2) ≤ 14 →
    let V := l.map fun p => est .nearest fma (pw5 u) 4 (rowF T r p.1 p.2)
    let W := l.map fun p => ((cw64 T q).drop p.1).take p.2
    (∀ v ∈ V, Fin64 v) ∧ absF V ≤ (1 + 1 / 2 ^ 46) * absS W + l.length / 2 ^ 900 ∧
      |pvF V t - tv t (val u) W| ≤ 1 / 2 ^ 46 * absS W + l.length / 2 ^ 900
  | [], _, _, _ => by simp [absF, absS, pvF, tv]
  | p :: l, hp, hf, hA => by
    intro V W
    rw [List.map_cons, absS] at hA
    have A0 := absS_nonneg (l.map fun p => ((cw64 T q).drop p.1).take p.2)
    have B0 := absF_nonneg (fls (((cw64 T q).drop p.1).take p.2))
    obtain ⟨i1, i2, i3⟩ := rows_ok fma hT hT2 hr fu hu ht l (fun p h => hp p (List.mem_cons_of_mem _ h))
      (fun w h => hf w (List.mem_cons_of_mem _ h)) (by linarith only [hA, B0])
    obtain ⟨p1, p2⟩ := hp p List.mem_cons_self
    obtain ⟨f, d⟩ := est5 fma fu hu (k := 4) (by norm_num) (hf _ List.mem_cons_self) (by simp [fls]; omega)
      ((by linarith only [hA, A0] : absF (fls (((cw64 T q).drop p.1).take p.2)) ≤ 14).trans (by norm_num))
    rw [← row64_ok hT hT2 hr p1] at d f
    have b := pvF_le (cs := rowF T r p.1 p.2) hu
    rw [row64_ok hT hT2 hr p1] at d f b
    simp only [V, W, List.map_cons, row64_ok hT hT2 hr p1, List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize (l.map fun p => est .nearest fma (pw5 u) 4 (rowF T r p.1 p.2)) = V' at *
    generalize (l.map fun p => ((cw64 T q).drop p.1).take p.2) = W' at *
    generalize ((cw64 T q).drop p.1).take p.2 = w at *
    generalize est .nearest fma (pw5 u) 4 (fls w) = v at *
    have d' : |val v - pvF (fls w) (val u)| ≤ 1 / 2 ^ 46 * absF (fls w) + 1 / 2 ^ 900 := d.trans (add_le_add_left (le_of_eq (by push_cast; ring)) _)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact f
      · exact i1 x hx
    · change |val v| + absF V' ≤ (1 + 1 / 2 ^ 46) * (absF (fls w) + absS W') + _
      have := abs_sub_abs_le_abs_sub (val v) (pvF (fls w) (val u))
      rw [add_div]; linarith only [this, d', i2, b]
    · change |val v + t * pvF V' t - (pvF (fls w) (val u) + t * tv t (val u) W')| ≤ 1 / 2 ^ 46 * (absF (fls w) + absS W') + _
      rw [show val v + t * pvF V' t - (pvF (fls w) (val u) + t * tv t (val u) W') = val v - pvF (fls w) (val u) + t * (pvF V' t - tv t (val u) W') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, add_div]
      have := mul_le_of_le_one_left (abs_nonneg (pvF V' t - tv t (val u) W')) ht
      linarith only [this, d', i3]

theorem t2_ok (fma : Bool) {T : List (BitVec 64)} {q : ℕ} (hT : 64 * q + 64 ≤ T.length) (hT2 : T.length ≤ 2 ^ 20) {r : BitVec 32}
    (hr : r.toNat = 64 * q) (hc : ∀ w ∈ rows9 (cw64 T q), ∀ c ∈ fls w, Fin64 c) (hA : absS (rows9 (cw64 T q)) ≤ 14) {t u : Binary64}
    (ft : Fin64 t) (ht : |val t| ≤ 1) (fu : Fin64 u) (hu : |val u| ≤ 1) :
    Fin64 (t2F fma T r t u) ∧ |val (t2F fma T r t u) - tv (val t) (val u) (rows9 (cw64 T q))| ≤ 1 / 2 ^ 41 := by
  have e : rows9 (cw64 T q) = spans.map fun p => ((cw64 T q).drop p.1).take p.2 := rfl
  rw [e] at hc hA ⊢
  obtain ⟨a, b, c⟩ := rows_ok fma hT hT2 hr fu hu ht spans (by decide) hc hA
  rw [t2F]
  generalize (spans.map fun p => ((cw64 T q).drop p.1).take p.2) = W at *
  have l9 : (spans.map fun p => est .nearest fma (pw5 u) 4 (rowF T r p.1 p.2)).length = 9 := by simp [spans]
  have s9 : ((spans.length : ℕ) : ℝ) = 9 := by simp [spans]
  rw [s9] at b c
  generalize (spans.map fun p => est .nearest fma (pw5 u) 4 (rowF T r p.1 p.2)) = V at *
  have tiny : (9 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℝ) ^ 900 = 2 ^ 80 * 2 ^ 820 by rw [← pow_add]]
    have : (9 : ℝ) ≤ 2 ^ 820 := le_trans (by norm_num : (9 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have p : (0 : ℝ) < 2 ^ 80 := by positivity
    calc (9 : ℝ) * 2 ^ 80 ≤ 2 ^ 820 * 2 ^ 80 := mul_le_mul_of_nonneg_right this p.le
      _ = _ := by ring
  have tiny1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have b := b.trans (add_le_add_right tiny _)
  have c := c.trans (add_le_add_right tiny _)
  have V15 : absF V ≤ 15 := by norm_num at b; linarith only [b, hA]
  obtain ⟨f, d⟩ := est5 fma ft ht (k := 4) (by norm_num) a (by rw [l9]; norm_num) (V15.trans (by norm_num))
  refine ⟨f, ?_⟩
  have d := d.trans (add_le_add_right tiny1 _)
  refine (abs_sub_le _ (pvF V (val t)) _).trans ?_
  push_cast at d
  norm_num at b c d ⊢; linarith only [b, c, d, hA]

/-! ## The cell -/

private theorem half_tie : ExecFloat.Binary.toNatBits (f64w 0xbfe0000000000000 + f64w wMagic) = wMagic := by decide +kernel

private theorem wh : Fin64 (f64w 0xbfe0000000000000) ∧ val (f64w 0xbfe0000000000000) = -1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- The nearest integer `i` of `a`, `-1/2 ≤ a < K - 1/2`: it is not negative. -/
theorem rintK {a : Binary64} {K : ℕ} (hK : K ≤ 2 ^ 20) (fa : Fin64 a) (h0 : -1 / 2 ≤ val a) (h1 : val a < K - 1 / 2) :
    ∃ i < K, |val a - (i : ℕ)| ≤ 1 / 2 ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mgF a))).setWidth 32 = BitVec.ofNat 32 i ∧
      Fin64 (mgF a - f64w wMagic) ∧ val (mgF a - f64w wMagic) = (i : ℤ) := by
  have hK' : (K : ℝ) ≤ 1048576 := by exact_mod_cast hK
  obtain ⟨M, m1, f1, v1, f2, v2⟩ := Mathri.Tgamma.tg_rint fa (abs_le.2 ⟨by linarith only [h0], by norm_num; linarith only [h1, hK']⟩)
  obtain ⟨m2, m3⟩ := abs_le.1 m1
  have M4 : M < K := by
    by_contra hc
    have : (K : ℝ) ≤ M := by exact_mod_cast not_lt.1 hc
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

/-- The number of cells. -/
def nC (y : Bool) : ℕ := if y then 8 else 4

/-- The cell and the place in it. -/
theorem tx_ok (y : Bool) {a : Binary64} (fa : Fin64 a) (h0 : -1 / 2 ≤ val a) (h1 : val a < nC y - 1 / 2) :
    ∃ i < nC y, (txF y a).toNat = 64 * i ∧ Fin64 (a - (mgF a - f64w wMagic)) ∧ val (a - (mgF a - f64w wMagic)) = val a - i ∧ |val a - i| ≤ 1 / 2 := by
  obtain ⟨i, hi, d, w, f, v⟩ := rintK (by cases y <;> simp [nC]) fa h0 h1
  obtain ⟨f1, v1⟩ := Mathri.Tgamma.sub_rint_exact fa f v (by exact_mod_cast d)
  refine ⟨i, hi, ?_, f1, by exact_mod_cast v1, d⟩
  rw [txF, w]
  cases y
  · replace hi : i < 4 := hi
    interval_cases i <;> rfl
  · replace hi : i < 8 := hi
    interval_cases i <;> rfl

end Mathri.Special.BesselN.F32
