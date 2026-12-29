/-
The value of a cell of a table in binary64, `cwF`, against the exact polynomial of its words (`cwF_ok`), and its program `cwIR`.
-/
module

public import Mathri.Special.BesselV.F32.CellW
public import Mathri.Special.BesselN.F32.OscFn
import Mathri.Special.BesselN.F32.TrnEval
import Mathri.Special.BesselN.F32.RowsErr

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.IR Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32

set_option exponentiation.threshold 2000

/-- `Σ t^i·(row i at u)`, the rows at `r`. -/
def cwF (fma : Bool) (sp : List (ℕ × ℕ)) (kt ku : ℕ) (T : List (BitVec 64)) (r : BitVec 32) (t u : Binary64) : Binary64 :=
  est .nearest fma (pw5 t) kt (sp.map fun p => est .nearest fma (pw5 u) ku (rowF T r p.1 p.2))

/-- `cwF`, from the powers of the arguments. -/
def cwIR (fma : Bool) (sp : List (ℕ × ℕ)) (kt ku : ℕ) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32)
    (t t2 t4 t8 u u2 u4 u8 : Exp Γ .f64) : Exp Γ .f64 :=
  estIR fma (sel5 t t2 t4 t8 t8) kt (sp.map fun p => estIR fma (sel5 u u2 u4 u8 u8) ku (rowIR nm T r p.1 p.2))

private theorem pow_eval (fma : Bool) {Γ : List Ty} (ρ : Env Γ) (rd : ℕ → Binary32) {a a2 a4 a8 : Exp Γ .f64} {k : ℕ} (hk : k ≤ 4)
    (h2 : a2.evalM .nearest rd ρ = a.evalM .nearest rd ρ * a.evalM .nearest rd ρ)
    (h4 : a4.evalM .nearest rd ρ = a2.evalM .nearest rd ρ * a2.evalM .nearest rd ρ)
    (h8 : k ≤ 3 ∨ a8.evalM .nearest rd ρ = a4.evalM .nearest rd ρ * a4.evalM .nearest rd ρ) (cs : List Binary64) :
    est .nearest fma (fun j => (sel5 a a2 a4 a8 a8 j).evalM .nearest rd ρ) k cs = est .nearest fma (pw5 (a.evalM .nearest rd ρ)) k cs :=
  est_congr fma k cs fun j hj => by
    rw [sel5_eval]
    have : j < 4 := by omega
    interval_cases j
    · rfl
    · simp only [sel5, h2, pw5]
    · simp only [sel5, h4, h2, pw5]
    · rcases h8 with h8 | h8
      · omega
      · simp only [sel5, h8, h4, h2, pw5]

theorem cwIR_eval (fma : Bool) (sp : List (ℕ × ℕ)) {kt ku : ℕ} (hkt : kt ≤ 4) (hku : ku ≤ 4) (nm : String) (T : List (BitVec 64)) {Γ : List Ty}
    (r : Exp Γ .u32) (t t2 t4 t8 u u2 u4 u8 : Exp Γ .f64) (ρ : Env Γ) (rd : ℕ → Binary32)
    (h2 : t2.evalM .nearest rd ρ = t.evalM .nearest rd ρ * t.evalM .nearest rd ρ)
    (h4 : t4.evalM .nearest rd ρ = t2.evalM .nearest rd ρ * t2.evalM .nearest rd ρ)
    (h8 : kt ≤ 3 ∨ t8.evalM .nearest rd ρ = t4.evalM .nearest rd ρ * t4.evalM .nearest rd ρ)
    (k2 : u2.evalM .nearest rd ρ = u.evalM .nearest rd ρ * u.evalM .nearest rd ρ)
    (k4 : u4.evalM .nearest rd ρ = u2.evalM .nearest rd ρ * u2.evalM .nearest rd ρ)
    (k8 : ku ≤ 3 ∨ u8.evalM .nearest rd ρ = u4.evalM .nearest rd ρ * u4.evalM .nearest rd ρ) :
    (cwIR fma sp kt ku nm T r t t2 t4 t8 u u2 u4 u8).evalM .nearest rd ρ =
      cwF fma sp kt ku T (r.evalM .nearest rd ρ) (t.evalM .nearest rd ρ) (u.evalM .nearest rd ρ) := by
  unfold cwIR cwF
  rw [estIR_evalM, pow_eval fma ρ rd hkt h2 h4 h8, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply, estIR_evalM, pow_eval fma ρ rd hku k2 k4 k8, BesselN.F32.rowIR_eval]

/-! ## The error -/

/-- The words at `o` are numbers, of sum at most `b`. -/
def cwOK (sp : List (ℕ × ℕ)) (ku : ℕ) (T : List (BitVec 64)) (o b : ℕ) : Bool :=
  decide (T.length ≤ 2 ^ 20) && sp.all (fun p => decide (o + p.1 + p.2 ≤ T.length) && decide (p.2 ≤ 2 ^ ku)) &&
    (List.zipWith (wordsOK 120) (cwT sp T o) (cwN sp T o)).all id && decide (l1M (cwN sp T o) ≤ b * 2 ^ 120)

private theorem row_eq {T : List (BitVec 64)} {o : ℕ} (hT2 : T.length ≤ 2 ^ 20) {r : BitVec 32} (hr : r.toNat = o) {a k : ℕ} (h : o + a + k ≤ T.length) :
    BesselN.F32.rowF T r a k = fls ((List.range k).map fun j => (T.getD (o + (a + j)) 0).toNat) := by
  rw [BesselN.F32.rowF, fls, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [Function.comp_apply, rwF, BitVec.toNat_add, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : o + (a + j) < 2 ^ 32), Nat.mod_eq_of_lt (by omega : o + (a + j) < T.length)]

private theorem absS_nonneg : ∀ R : List (List ℕ), 0 ≤ absS R
  | [] => le_rfl
  | _ :: R => add_nonneg (absF_nonneg _) (absS_nonneg R)

private theorem rows_ok (fma : Bool) {ku : ℕ} (hku : ku ≤ 4) {B : ℝ} (hB : B ≤ 2 ^ 20) {u : Binary64} (fu : Fin64 u) (hu : |val u| ≤ 1) {t : ℝ}
    (ht : |t| ≤ 1) : ∀ W : List (List ℕ), (∀ w ∈ W, w.length ≤ 2 ^ ku) → (∀ w ∈ W, ∀ c ∈ fls w, Fin64 c) → absS W ≤ B →
    let V := W.map fun w => est .nearest fma (pw5 u) ku (fls w)
    (∀ v ∈ V, Fin64 v) ∧ absF V ≤ (1 + 1 / 2 ^ 46) * absS W + W.length / 2 ^ 900 ∧
      |pvF V t - tv t (val u) W| ≤ 1 / 2 ^ 46 * absS W + W.length / 2 ^ 900
  | [], _, _, _ => by simp [absF, absS, pvF, tv]
  | w :: W, hl, hf, hA => by
    intro V
    rw [absS] at hA
    have A0 := absS_nonneg W
    have B0 := absF_nonneg (fls w)
    obtain ⟨i1, i2, i3⟩ := rows_ok fma hku hB fu hu ht W (fun p h => hl p (List.mem_cons_of_mem _ h))
      (fun w h => hf w (List.mem_cons_of_mem _ h)) (by linarith only [hA, B0])
    obtain ⟨f, d⟩ := est5 fma fu hu (k := ku) (by omega) (hf _ List.mem_cons_self) (by simpa [fls] using hl _ List.mem_cons_self)
      ((by linarith only [hA, A0, hB] : absF (fls w) ≤ 2 ^ 20).trans (by norm_num))
    have b := pvF_le (cs := fls w) hu
    simp only [V, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize (W.map fun w => est .nearest fma (pw5 u) ku (fls w)) = V' at *
    generalize est .nearest fma (pw5 u) ku (fls w) = v at *
    have hk : (ku : ℝ) ≤ 4 := by exact_mod_cast hku
    have d' : |val v - pvF (fls w) (val u)| ≤ 1 / 2 ^ 46 * absF (fls w) + 1 / 2 ^ 900 := d.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hk]) B0) _)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact f
      · exact i1 x hx
    · change |val v| + absF V' ≤ (1 + 1 / 2 ^ 46) * (absF (fls w) + absS W) + _
      have := abs_sub_abs_le_abs_sub (val v) (pvF (fls w) (val u))
      rw [add_div]; linarith only [this, d', i2, b]
    · change |val v + t * pvF V' t - (pvF (fls w) (val u) + t * tv t (val u) W)| ≤ 1 / 2 ^ 46 * (absF (fls w) + absS W) + _
      rw [show val v + t * pvF V' t - (pvF (fls w) (val u) + t * tv t (val u) W) = val v - pvF (fls w) (val u) + t * (pvF V' t - tv t (val u) W) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, add_div]
      have := mul_le_of_le_one_left (abs_nonneg (pvF V' t - tv t (val u) W)) ht
      linarith only [this, d', i3]

theorem cwF_ok (fma : Bool) {sp : List (ℕ × ℕ)} {kt ku : ℕ} (hkt : kt ≤ 4) (hku : ku ≤ 4) (hs : sp.length ≤ 2 ^ kt) {T : List (BitVec 64)} {o b : ℕ}
    (h : cwOK sp ku T o b = true) (b1 : 1 ≤ b) (hb : b ≤ 2 ^ 20) {r : BitVec 32} (hr : r.toNat = o) {t u : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1)
    (fu : Fin64 u) (hu : |val u| ≤ 1) :
    Fin64 (cwF fma sp kt ku T r t u) ∧ |val (cwF fma sp kt ku T r t u) - ev2 (val t) (val u) (cwN sp T o) / 2 ^ 120| ≤ (b : ℝ) / 2 ^ 44 := by
  simp only [cwOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : (sp.map fun p => est .nearest fma (pw5 u) ku (rowF T r p.1 p.2)) = (cwT sp T o).map fun w => est .nearest fma (pw5 u) ku (fls w) := by
    rw [cwT, List.map_map]
    exact List.map_congr_left fun p hp => by rw [Function.comp_apply, row_eq h1 hr (h2 p hp).1]
  obtain ⟨n1, n2, n3⟩ := tv_evS (val t) (val u) (cwT sp T o) (cwN sp T o) (List.all_eq_true.2 h3) (by simp [cwN])
  have hB : absS (cwT sp T o) ≤ b := by
    have : (l1M (cwN sp T o) : ℝ) ≤ b * 2 ^ 120 := by exact_mod_cast h4
    rw [← n3] at this
    exact le_of_mul_le_mul_left (this.trans (le_of_eq (mul_comm _ _))) (by positivity)
  have hb' : (b : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast b1
  obtain ⟨a, d, c⟩ := rows_ok fma hku hb' fu hu ht (cwT sp T o) (fun w hw => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    simpa using (h2 p hp).2) n2 hB
  have ls : ((cwT sp T o).length : ℝ) ≤ 16 := by
    have : 2 ^ kt ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hkt
    have : (cwT sp T o).length ≤ 16 := by rw [cwT, List.length_map]; omega
    exact_mod_cast this
  have eq : ev2 (val t) (val u) (cwN sp T o) / 2 ^ 120 = tv (val t) (val u) (cwT sp T o) := by rw [← n1]; field_simp
  rw [cwF, e, eq]
  have lV : ((cwT sp T o).map fun w => est .nearest fma (pw5 u) ku (fls w)).length ≤ 2 ^ kt := by simpa [cwT] using hs
  generalize ((cwT sp T o).map fun w => est .nearest fma (pw5 u) ku (fls w)) = V at *
  generalize tv (val t) (val u) (cwT sp T o) = X at *
  generalize absS (cwT sp T o) = A at *
  have tiny : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tl : ((cwT sp T o).length : ℝ) / 2 ^ 900 ≤ 16 / 2 ^ 80 := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div (16 : ℝ)]; exact mul_le_mul ls tiny (by positivity) (by norm_num)
  have d := d.trans (add_le_add_right tl _)
  have c := c.trans (add_le_add_right tl _)
  have V15 : absF V ≤ 101 / 100 * b := by linarith only [d, hB, hb1]
  obtain ⟨f, g⟩ := est5 fma ft ht (k := kt) (by omega) a lV (V15.trans (by linarith only [hb']))
  refine ⟨f, ?_⟩
  have g := g.trans (add_le_add_right tiny _)
  have hk : (kt : ℝ) / 2 ^ 48 * absF V ≤ 4 / 2 ^ 48 * (101 / 100 * b) := by
    have : (kt : ℝ) ≤ 4 := by exact_mod_cast hkt
    exact mul_le_mul (div_le_div_of_nonneg_right this (by positivity)) V15 (absF_nonneg _) (by positivity)
  refine (abs_sub_le _ (pvF V (val t)) _).trans ?_
  linarith only [c, g, hk, hB, hb1]

end Mathri.Special.BesselV.F32
