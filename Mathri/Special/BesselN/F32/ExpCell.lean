/-
The polynomial of the program below the transition region (`eP`): the words of its cells (`wJ`, `wY`) and the rounding errors of its
evaluation (`e2_ok`).
-/
module

public import Mathri.Special.BesselN.F32.ExpFn
public import Mathri.Special.BesselN.F32.ExpBox
import Mathri.Special.BesselN.F32.RowsErr

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The words -/

/-- The rows for `J_n`. -/
def wJ : List (List ℕ) := spJ.map fun p => (ExpData.NJ.drop p.1).take p.2

/-- The rows for `Y_n`, cell `i`. -/
def wY (i : ℕ) : List (List ℕ) := spY.map fun p => (List.range p.2).map fun j => (ExpData.NY.getD (24 * i + (p.1 + j)) 0).toNat

theorem rJ_eq : rJ = wJ.map fls := by rw [rJ, wJ, List.map_map]; rfl

private theorem lenY : ExpData.NY.length = 256 := by decide +kernel

theorem rY_eq {i : ℕ} (hi : i < 8) {r : BitVec 32} (hr : r.toNat = 24 * i) : rY r = (wY i).map fls := by
  rw [rY, wY, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  have hp : p.1 + p.2 ≤ 24 := by
    simp only [spY, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [Function.comp_apply, rowF, fls, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have h1 : p.1 + j < 24 := by omega
  rw [Function.comp_apply, rwF, lenY, BitVec.toNat_add, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p.1 + j) (by omega),
    Nat.mod_eq_of_lt (a := 24 * i + (p.1 + j)) (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## The evaluation -/

private theorem sum_ok {A : ℝ} (A0 : 0 ≤ A) : ∀ (R : List (List ℕ)) (L : List Binary64) {u t e : ℝ}, |u| ≤ 1 → |t| ≤ 1 → 0 ≤ e →
    List.Forall₂ (fun r v => Fin64 v ∧ |val v - pvF (fls r) t| ≤ e ∧ absF (fls r) ≤ A) R L →
      (∀ c ∈ L, Fin64 c) ∧ |pvF L u - tv u t R| ≤ R.length * e ∧ absF L ≤ R.length * (A + e)
  | [], [], _, _, _, _, _, _, _ => by simp [pvF, tv, absF]
  | r :: R, v :: L, u, t, e, hu, ht, he, h => by
    obtain ⟨⟨f, d, a⟩, h⟩ := List.forall₂_cons.1 h
    obtain ⟨i1, i2, i3⟩ := sum_ok A0 R L hu ht he h
    refine ⟨fun c hc => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      exacts [f, i1 c hc]
    · change |val v + u * pvF L u - (pvF (fls r) t + u * tv u t R)| ≤ _
      rw [show val v + u * pvF L u - (pvF (fls r) t + u * tv u t R) = val v - pvF (fls r) t + u * (pvF L u - tv u t R) by ring,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      have : |u * (pvF L u - tv u t R)| ≤ R.length * e := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans i2
      linarith only [abs_add_le (val v - pvF (fls r) t) (u * (pvF L u - tv u t R)), this, d]
    · change |val v| + absF L ≤ _
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      have := abs_sub_abs_le_abs_sub (val v) (pvF (fls r) t)
      linarith only [this, i3, d, a, pvF_le (cs := fls r) ht]

/-- **The evaluation** at the computed `u` and `t`. -/
theorem e2_ok (fma : Bool) {k : ℕ} (hk : k ≤ 3) {R : List (List ℕ)} (hl : R.length ≤ 2 ^ k)
    (hc : ∀ r ∈ R, (∀ c ∈ fls r, Fin64 c) ∧ absF (fls r) ≤ 2 ^ 10) (h8 : ∀ r ∈ R, r.length ≤ 8) {u t : Binary64} (fu : Fin64 u)
    (hu : |val u| ≤ 1) (ft : Fin64 t) (ht : |val t| ≤ 1) :
    Fin64 (e2F fma k (R.map fls) u t) ∧ |val (e2F fma k (R.map fls) u t) - tv (val u) (val t) R| ≤ 1 / 2 ^ 31 := by
  have F : List.Forall₂ (fun r v => Fin64 v ∧ |val v - pvF (fls r) (val t)| ≤ 1 / 2 ^ 36 ∧ absF (fls r) ≤ 2 ^ 10) R
      ((R.map fls).map fun l => est .nearest fma (pw5 t) 3 l) := by
    rw [List.map_map, List.forall₂_map_right_iff, List.forall₂_same]
    intro r hr
    obtain ⟨c1, c2⟩ := hc r hr
    obtain ⟨f, d⟩ := est5 fma ft ht (k := 3) (by norm_num) c1 (by simpa [fls] using h8 r hr) (c2.trans (by norm_num))
    refine ⟨f, d.trans ?_, c2⟩
    have := mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ (3 : ℕ) / 2 ^ 48)
    exact (add_le_add_left this _).trans (by norm_num)
  obtain ⟨a, b, c⟩ := sum_ok (by positivity) R _ hu ht (by positivity) F
  have l8 : ((R.length : ℕ) : ℝ) ≤ 8 := by
    exact_mod_cast hl.trans (Nat.pow_le_pow_right (by norm_num) hk)
  have c' : absF ((R.map fls).map fun l => est .nearest fma (pw5 t) 3 l) ≤ 2 ^ 14 :=
    c.trans ((mul_le_mul_of_nonneg_right l8 (by positivity)).trans (by norm_num))
  obtain ⟨f, d⟩ := est5 fma fu hu (k := k) (by omega) a (by simpa using hl) (c'.trans (by norm_num))
  refine ⟨f, ?_⟩
  have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have m := mul_le_mul (div_le_div_of_nonneg_right k3 (by positivity : (0 : ℝ) ≤ 2 ^ 48)) c' (absF_nonneg _) (by positivity)
  have m2 := mul_le_mul_of_nonneg_right l8 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 36)
  have t1 := abs_sub_le (val (e2F fma k (R.map fls) u t)) (pvF ((R.map fls).map fun l => est .nearest fma (pw5 t) 3 l) (val u))
    (tv (val u) (val t) R)
  change |val (e2F fma k (R.map fls) u t) - _| ≤ _ at d
  generalize List.map _ (R.map fls) = L at *
  generalize val (e2F fma k (R.map fls) u t) = v at *
  norm_num at m m2 d ⊢; linarith only [t1, d, b, m, m2]

end Mathri.Special.BesselN.F32
