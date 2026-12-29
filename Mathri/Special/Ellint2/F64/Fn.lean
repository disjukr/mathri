/-
`mathri_ellint_2_p0` as a program (docs/ellint64.md): `E(k, φ)` in binary64 within an ulp (`ell2F_spec`), by the descending Gauss
transformation.

    |k| ≤ 27/32           two steps, the second to first order (`fastE`)
    27/32 < |k| < 1       six steps in pairs (`slowE`)
    |k| = 1               `sin` and the number of half turns (`eOne`)
    |φ| < 2^-26, ±∞       φ
-/
module

public import Mathri.Special.Ellint2.Promise64
public import Mathri.Special.F64.EllIRE
public import Mathri.Special.F64.EllMain
import Mathri.Special.Real.EllTiny
import Mathri.Special.Real.EllRed
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Ellint2.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Real Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW nm)

set_option exponentiation.threshold 2000

/-- The word of `27/32`. -/
def wKE : BitVec 64 := 0x3feb000000000000#64

/-- `E` for `27/32 < k ≤ 1`. -/
def farE (b : Bool) (k x : Binary64) : Binary64 := if bw k = wUnit then eOne b x else slowE b k x

/-- `farE`. -/
def farB (b : Bool) : Exp [.f64, .f64] .f64 :=
  .ite (.eq (.bits64 (v# 1)) (.word wUnit)) (eOneC b (v# 0)) (slowEC b (v# 1) (v# 0))

/-- `E(k, φ)`. -/
def ell2F (b : Bool) : Binary64 → Binary64 → Binary64 := ellMain wKE (fastE b) (farE b)

/-- `ell2F`. -/
def ell2Fn (b : Bool) (name : String) : Fn2D := ⟨name,
  ellMainB wKE (fun k x => fastEC b k x)
    (fun k x => .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ellint_2_far") .cold (farB b) (.tcons k (.tcons x .tnil)))⟩

theorem farB_eval (b : Bool) (k x : Binary64) : (farB b).evalP rwPool (.cons x (.cons k .nil)) = farE b k x := by
  unfold farB farE
  simp only [Exp.evalP, eOneC_eval, slowEC_eval, Env.get, decide_eq_true_eq]
  rfl

theorem ell2Fn_run (b : Bool) (name : String) (k x : Binary64) : (ell2Fn b name).run k x = ell2F b k x := by
  unfold ell2Fn
  exact (run_eval _ _ _ _).trans <| ellMainB_eval (F := fun k x => fastEC b k x)
    (S := fun k x => .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ellint_2_far") .cold (farB b) (.tcons k (.tcons x .tnil)))
    (fun a c ρ => fastEC_eval b a c ρ) (fun _ _ ρ => (call_ev _ _ _ _ _ ρ).trans (farB_eval b _ _)) k x

/-- **`mathri_ellint_2_p0` is within an ulp.** -/
theorem ell2F_spec (b : Bool) : Spec64 (ell2F b) 0 := by
  refine ⟨fun k x fk fx k1 => ?_, fun k x fk k1 h => ?_, fun k x h => ellMain_nan h⟩
  · have m0 := sq_nonneg (val k)
    have m1 : val k ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) k1
    by_cases x0 : 1 / 2 ^ 26 ≤ |val x|
    · obtain ⟨fK, vK, bK⟩ := abs_ok fk
      obtain ⟨fX, vX, -⟩ := abs_ok fx
      refine ellMain_mid (incE_neg _) fk fx k1 x0 (by unfold wKE; norm_num) (fun h => ?_) ?_
      · have := fastE_ok b fK fX (by rw [vK]; exact abs_nonneg _) (by rw [vK]; exact h.trans (le_of_eq (by unfold wordAbs wKE; norm_num))) (by rwa [vX])
        rwa [vK, vX, sq_abs] at this
      · unfold farE
        rw [bK]
        by_cases e : |val k| = 1
        · rw [ite_eq_left ((aw_one fk).2.2 e)]
          have := eOne_ok b fX (by rwa [vX])
          rwa [vX, ← one_pow 2, ← e, sq_abs] at this
        · rw [ite_eq_right (fun h => e ((aw_one fk).2.1 h))]
          have := slowE_ok b fK fX (by rw [vK]; exact abs_nonneg _) (by rw [vK]; exact lt_one_le fk (lt_of_le_of_ne k1 e)) (by rwa [vX])
          rwa [vK, vX, sq_abs] at this
    · rw [show ell2F b k x = x from ellMain_id fk k1 (.inl ⟨fx, not_le.1 x0⟩)]
      refine tiny_close (incE_neg _) fx (not_le.1 x0) (fun _ => by simp [incE]) fun t t0 _ => ?_
      obtain ⟨a, c⟩ := incE_tiny m0 m1 t0
      rw [abs_of_nonpos (by linarith only [c])]; linarith only [a]
  · exact ellMain_id fk k1 (by
      rcases h with h | h | ⟨fx, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl ⟨fx, by rw [h, abs_zero]; positivity⟩)

end Mathri.Special.Ellint2.F64
