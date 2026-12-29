/-
The value of a cell of a table in binary64, `cxF`, against the exact polynomial of its words (`cxF_ok`), and its program `cxIR`: as `cwF` of
`Mathri.Special.BesselV.F32.CellE`, with a second place for the last rows and up to 32 coefficients in a row.
-/
module

public import Mathri.Special.BesselV.F32.CellW
public import Mathri.Special.BesselN.F32.OscFn
import Mathri.Special.BesselN.F32.TrnEval
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.Special.BesselJV.F32.Est

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.Poly Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

/-- The values at `u` of the rows at `r`. -/
def rwsF (fma : Bool) (sp : List (ℕ × ℕ)) (ku : ℕ) (T : List (BitVec 64)) (r : BitVec 32) (u : Binary64) : List Binary64 :=
  sp.map fun p => est .nearest fma (pw5 u) ku (rowF T r p.1 p.2)

/-- `Σ t^i·(row i at u)`, the rows at `r`, then those at `r'`. -/
def cxF (fma : Bool) (sp sq : List (ℕ × ℕ)) (kt ku : ℕ) (T : List (BitVec 64)) (r r' : BitVec 32) (t u : Binary64) : Binary64 :=
  est .nearest fma (pw5 t) kt (rwsF fma sp ku T r u ++ rwsF fma sq ku T r' u)

/-- The powers `a^(2^j)`, `j < 5`, as expressions. -/
structure Pw (Γ : List Ty) where
  a : Exp Γ .f64
  a2 : Exp Γ .f64
  a4 : Exp Γ .f64
  a8 : Exp Γ .f64
  a16 : Exp Γ .f64

namespace Pw
def sel {Γ : List Ty} (p : Pw Γ) : ℕ → Exp Γ .f64 := sel5 p.a p.a2 p.a4 p.a8 p.a16

/-- They are the powers, up to the `2^(k-1)`-th. -/
def Ok {Γ : List Ty} (p : Pw Γ) (k : ℕ) (rd : ℕ → Binary32) (ρ : Env Γ) : Prop :=
  ∀ j < k, (p.sel j).evalM .nearest rd ρ = pw5 (p.a.evalM .nearest rd ρ) j
end Pw

def rwsIR (fma : Bool) (sp : List (ℕ × ℕ)) (ku : ℕ) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (u : Pw Γ) : List (Exp Γ .f64) :=
  sp.map fun p => estIR fma u.sel ku (rowIR nm T r p.1 p.2)

/-- `cxF`, from the powers of the arguments. -/
def cxIR (fma : Bool) (sp sq : List (ℕ × ℕ)) (kt ku : ℕ) (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r r' : Exp Γ .u32) (t u : Pw Γ) : Exp Γ .f64 :=
  estIR fma t.sel kt (rwsIR fma sp ku nm T r u ++ rwsIR fma sq ku nm T r' u)

private theorem rwsIR_eval (fma : Bool) (sp : List (ℕ × ℕ)) {ku : ℕ} (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (u : Pw Γ)
    (ρ : Env Γ) (rd : ℕ → Binary32) (hu : u.Ok ku rd ρ) :
    (rwsIR fma sp ku nm T r u).map (fun e => e.evalM .nearest rd ρ) = rwsF fma sp ku T (r.evalM .nearest rd ρ) (u.a.evalM .nearest rd ρ) := by
  rw [rwsIR, rwsF, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply, estIR_evalM, est_congr fma ku _ hu, BesselN.F32.rowIR_eval]

theorem cxIR_eval (fma : Bool) (sp sq : List (ℕ × ℕ)) {kt ku : ℕ} (nm : String) (T : List (BitVec 64)) {Γ : List Ty} (r r' : Exp Γ .u32) (t u : Pw Γ)
    (ρ : Env Γ) (rd : ℕ → Binary32) (ht : t.Ok kt rd ρ) (hu : u.Ok ku rd ρ) :
    (cxIR fma sp sq kt ku nm T r r' t u).evalM .nearest rd ρ =
      cxF fma sp sq kt ku T (r.evalM .nearest rd ρ) (r'.evalM .nearest rd ρ) (t.a.evalM .nearest rd ρ) (u.a.evalM .nearest rd ρ) := by
  rw [cxIR, estIR_evalM, est_congr fma kt _ ht, List.map_append, rwsIR_eval fma sp nm T r u ρ rd hu, rwsIR_eval fma sq nm T r' u ρ rd hu, cxF]

/-! ## The error -/

/-- The words at `o` and `o'` are numbers, of sum at most `b`. -/
def cxOK (sp sq : List (ℕ × ℕ)) (ku : ℕ) (T : List (BitVec 64)) (o o' b : ℕ) : Bool :=
  decide (T.length ≤ 2 ^ 20) && sp.all (fun p => decide (o + p.1 + p.2 ≤ T.length) && decide (p.2 ≤ 2 ^ ku)) &&
    sq.all (fun p => decide (o' + p.1 + p.2 ≤ T.length) && decide (p.2 ≤ 2 ^ ku)) &&
    (List.zipWith (wordsOK 120) (cwT sp T o ++ cwT sq T o') (cwN sp T o ++ cwN sq T o')).all id && decide (l1M (cwN sp T o ++ cwN sq T o') ≤ b * 2 ^ 120)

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

private theorem rows_ok (fma : Bool) {ku : ℕ} (hku : ku ≤ 5) {B : ℝ} (hB : B ≤ 2 ^ 20) {u : Binary64} (fu : Fin64 u) (hu : |val u| ≤ 1) {t : ℝ}
    (ht : |t| ≤ 1) : ∀ W : List (List ℕ), (∀ w ∈ W, w.length ≤ 2 ^ ku) → (∀ w ∈ W, ∀ c ∈ fls w, Fin64 c) → absS W ≤ B →
    let V := W.map fun w => est .nearest fma (pw5 u) ku (fls w)
    (∀ v ∈ V, Fin64 v) ∧ absF V ≤ (1 + 42 / 2 ^ 53) * absS W + W.length / 2 ^ 170 ∧
      |pvF V t - tv t (val u) W| ≤ 42 / 2 ^ 53 * absS W + W.length / 2 ^ 170
  | [], _, _, _ => by simp [absF, absS, pvF, tv]
  | w :: W, hl, hf, hA => by
    intro V
    rw [absS] at hA
    have A0 := absS_nonneg W
    have B0 := absF_nonneg (fls w)
    obtain ⟨i1, i2, i3⟩ := rows_ok fma hku hB fu hu ht W (fun p h => hl p (List.mem_cons_of_mem _ h))
      (fun w h => hf w (List.mem_cons_of_mem _ h)) (by linarith only [hA, B0])
    obtain ⟨f, d⟩ := est_fine fma fu hu (k := ku) (by omega) (hf _ List.mem_cons_self) (by simpa [fls] using hl _ List.mem_cons_self)
      ((by linarith only [hA, A0, hB] : absF (fls w) ≤ 2 ^ 20).trans (by norm_num))
    have b := pvF_le (cs := fls w) hu
    simp only [V, List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize (W.map fun w => est .nearest fma (pw5 u) ku (fls w)) = V' at *
    generalize est .nearest fma (pw5 u) ku (fls w) = v at *
    have hk : ((2 : ℝ) ^ ku + 2 * ku) ≤ 42 := by
      have h1 : (2 : ℝ) ^ ku ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hku
      have h2 : (ku : ℝ) ≤ 5 := by exact_mod_cast hku
      linarith only [h1, h2]
    have d' : |val v - pvF (fls w) (val u)| ≤ 42 / 2 ^ 53 * absF (fls w) + 1 / 2 ^ 170 := d.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by
      exact div_le_div_of_nonneg_right hk (by positivity)) B0) _)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact f
      · exact i1 x hx
    · change |val v| + absF V' ≤ (1 + 42 / 2 ^ 53) * (absF (fls w) + absS W) + _
      have := abs_sub_abs_le_abs_sub (val v) (pvF (fls w) (val u))
      rw [add_div]; linarith only [this, d', i2, b]
    · change |val v + t * pvF V' t - (pvF (fls w) (val u) + t * tv t (val u) W)| ≤ 42 / 2 ^ 53 * (absF (fls w) + absS W) + _
      rw [show val v + t * pvF V' t - (pvF (fls w) (val u) + t * tv t (val u) W) = val v - pvF (fls w) (val u) + t * (pvF V' t - tv t (val u) W) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, add_div]
      have := mul_le_of_le_one_left (abs_nonneg (pvF V' t - tv t (val u) W)) ht
      linarith only [this, d', i3]

private theorem rws_eq (fma : Bool) {T : List (BitVec 64)} {o ku : ℕ} (h1 : T.length ≤ 2 ^ 20) {r : BitVec 32} (hr : r.toNat = o) (u : Binary64)
    {sp : List (ℕ × ℕ)} (h2 : ∀ p ∈ sp, o + p.1 + p.2 ≤ T.length ∧ p.2 ≤ 2 ^ ku) :
    rwsF fma sp ku T r u = (cwT sp T o).map fun w => est .nearest fma (pw5 u) ku (fls w) := by
  rw [rwsF, cwT, List.map_map]
  exact List.map_congr_left fun p hp => by rw [Function.comp_apply, row_eq h1 hr (h2 p hp).1]

private theorem cwT_len {T : List (BitVec 64)} {o ku : ℕ} {sp : List (ℕ × ℕ)} (h2 : ∀ p ∈ sp, o + p.1 + p.2 ≤ T.length ∧ p.2 ≤ 2 ^ ku) :
    ∀ w ∈ cwT sp T o, w.length ≤ 2 ^ ku := fun w hw => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  simpa using (h2 p hp).2

theorem cxF_ok (fma : Bool) {sp sq : List (ℕ × ℕ)} {kt ku : ℕ} (hkt : kt ≤ 4) (hku : ku ≤ 5) (hs : sp.length + sq.length ≤ 2 ^ kt) {T : List (BitVec 64)}
    {o o' b : ℕ} (h : cxOK sp sq ku T o o' b = true) (b1 : 1 ≤ b) (hb : b ≤ 2 ^ 20) {r r' : BitVec 32} (hr : r.toNat = o) (hr' : r'.toNat = o')
    {t u : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) (fu : Fin64 u) (hu : |val u| ≤ 1) :
    Fin64 (cxF fma sp sq kt ku T r r' t u) ∧
      |val (cxF fma sp sq kt ku T r r' t u) - ev2 (val t) (val u) (cwN sp T o ++ cwN sq T o') / 2 ^ 120| ≤ 67 / 2 ^ 53 * (b : ℝ) := by
  simp only [cxOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h4⟩ := h
  have lw : (cwT sp T o ++ cwT sq T o').length = sp.length + sq.length := by simp [cwT]
  obtain ⟨n1, n2, n3⟩ := tv_evS (val t) (val u) (cwT sp T o ++ cwT sq T o') (cwN sp T o ++ cwN sq T o') (List.all_eq_true.2 h3) (by simp [cwN])
  have hB : absS (cwT sp T o ++ cwT sq T o') ≤ b := by
    have : (l1M (cwN sp T o ++ cwN sq T o') : ℝ) ≤ b * 2 ^ 120 := by exact_mod_cast h4
    rw [← n3] at this
    exact le_of_mul_le_mul_left (this.trans (le_of_eq (mul_comm _ _))) (by positivity)
  have hb' : (b : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast b1
  have hl : ∀ w ∈ cwT sp T o ++ cwT sq T o', w.length ≤ 2 ^ ku := fun w hw =>
    (List.mem_append.1 hw).elim (cwT_len h2 w) (cwT_len h2' w)
  obtain ⟨a, d, c⟩ := rows_ok fma hku hb' fu hu ht _ hl n2 hB
  have eq : ev2 (val t) (val u) (cwN sp T o ++ cwN sq T o') / 2 ^ 120 = tv (val t) (val u) (cwT sp T o ++ cwT sq T o') := by rw [← n1]; field_simp
  rw [cxF, rws_eq fma h1 hr u h2, rws_eq fma h1 hr' u h2', ← List.map_append, eq]
  have ls : ((cwT sp T o ++ cwT sq T o').length : ℝ) ≤ 16 := by
    have : 2 ^ kt ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hkt
    exact_mod_cast (by omega : (cwT sp T o ++ cwT sq T o').length ≤ 16)
  generalize cwT sp T o ++ cwT sq T o' = W at *
  have lV : (W.map fun w => est .nearest fma (pw5 u) ku (fls w)).length ≤ 2 ^ kt := by rw [List.length_map]; omega
  generalize (W.map fun w => est .nearest fma (pw5 u) ku (fls w)) = V at *
  generalize tv (val t) (val u) W = X at *
  generalize absS W = A at *
  have tiny : (1 : ℝ) / 2 ^ 170 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tl : (W.length : ℝ) / 2 ^ 170 ≤ 16 / 2 ^ 80 := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div (16 : ℝ)]; exact mul_le_mul ls tiny (by positivity) (by norm_num)
  have d := d.trans (add_le_add_right tl _)
  have c := c.trans (add_le_add_right tl _)
  have V15 : absF V ≤ 101 / 100 * b := by linarith only [d, hB, hb1]
  obtain ⟨f, g⟩ := est_fine fma ft ht (k := kt) (by omega) a lV (V15.trans (by linarith only [hb']))
  refine ⟨f, ?_⟩
  have g := g.trans (add_le_add_right tiny _)
  have hk : ((2 : ℝ) ^ kt + 2 * kt) / 2 ^ 53 * absF V ≤ 24 / 2 ^ 53 * (101 / 100 * b) := by
    have h1 : (2 : ℝ) ^ kt ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hkt
    have h2 : (kt : ℝ) ≤ 4 := by exact_mod_cast hkt
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [h1, h2]) (by positivity)) V15 (absF_nonneg _) (by positivity)
  refine (abs_sub_le _ (pvF V (val t)) _).trans ?_
  linarith only [c, g, hk, hB, hb1]

end Mathri.Special.BesselJV.F32
