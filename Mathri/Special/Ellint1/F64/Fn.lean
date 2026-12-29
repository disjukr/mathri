/-
`mathri_ellint_1_p0` as a program (docs/ellint64.md): `F(k, φ)` in binary64 within an ulp (`ell1F_spec`), by the descending Gauss
transformation.

    |k| ≤ 57/64           two steps, the second to first order (`fastF`)
    57/64 < |k| < 1       six steps in pairs (`slowF`)
    |k| = 1               the logarithm of `1/cos φ + tan φ` (`fOne`)
    |φ| < 2^-26, ±∞       φ
-/
module

public import Mathri.Special.Ellint1.Promise64
public import Mathri.Special.F64.EllIRF
public import Mathri.Special.F64.EllMain
import Mathri.Special.Real.EllTiny
import Mathri.Special.Real.EllRed
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Ellint1.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Real Mathri.Log2 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf nm)

set_option exponentiation.threshold 2000

/-- The word of `57/64`. -/
def wKF : BitVec 64 := 0x3fec800000000000#64
/-- The word of the binary64 value next to `π/2`, which is below it. -/
def wPio2 : BitVec 64 := 0x3ff921fb54442d18#64

/-- `F` for `57/64 < k ≤ 1`. -/
def farF (b : Bool) (W : L64Words) (k x : Binary64) : Binary64 :=
  if bw k = wUnit then if wPio2.toNat < (bw x).toNat then ofW wInf else fOne b W x else slowF b k x

/-- `farF`. -/
def farB (b : Bool) (W : L64Words) : Exp [.f64, .f64] .f64 :=
  .ite (.eq (.bits64 (v# 1)) (.word wUnit))
    (.ite (.ult (.word wPio2) (.bits64 (v# 0))) (.flag .divByZero (v# 0) (.ofBits64 (.word wInf))) (fOneC b W (v# 0)))
    (slowFC b (v# 1) (v# 0))

/-- `F(k, φ)`. -/
def ell1F (b : Bool) (W : L64Words) : Binary64 → Binary64 → Binary64 := ellMain wKF (fastF b) (farF b W)

/-- `ell1F`. -/
def ell1Fn (b : Bool) (W : L64Words) (name : String) : Fn2D := ⟨name,
  ellMainB wKF (fun k x => fastFC b k x)
    (fun k x => .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ellint_1_far") .cold (farB b W) (.tcons k (.tcons x .tnil)))⟩

theorem farB_eval (b : Bool) (W : L64Words) (k x : Binary64) : (farB b W).evalP rwPool (.cons x (.cons k .nil)) = farF b W k x := by
  unfold farB farF
  simp only [Exp.evalP, fOneC_eval, slowFC_eval, Env.get, decide_eq_true_eq]
  rfl

theorem ell1Fn_run (b : Bool) (W : L64Words) (name : String) (k x : Binary64) : (ell1Fn b W name).run k x = ell1F b W k x := by
  unfold ell1Fn
  exact (run_eval _ _ _ _).trans <| ellMainB_eval (F := fun k x => fastFC b k x)
    (S := fun k x => .call (ps := [.f64, .f64]) (params := ["k", "x"]) (nm b "ellint_1_far") .cold (farB b W) (.tcons k (.tcons x .tnil)))
    (fun a c ρ => fastFC_eval b a c ρ) (fun _ _ ρ => (call_ev _ _ _ _ _ ρ).trans (farB_eval b W _ _)) k x

/-- `|φ|` against `π/2`. -/
theorem pio2_lt {x : Binary64} (fx : Fin64 x) : wPio2.toNat < (aw x).toNat ↔ Real.pi / 2 ≤ |val x| := by
  obtain ⟨a, b, -⟩ := word_cmp fx (c := wPio2.toNat) (by unfold wPio2; norm_num)
  have e : wordAbs wPio2.toNat = 884279719003555 / 562949953421312 := by unfold wordAbs wPio2; norm_num
  have e' : wordAbs (wPio2.toNat + 1) = 884279719003555 / 562949953421312 + 1 / 2 ^ 52 := by unfold wordAbs wPio2; norm_num
  have p := Real.pi_gt_d20
  have q := Real.pi_lt_d20
  rw [e] at a b
  rw [aw_toNat]
  constructor
  · intro h
    have := word_ge fx (c := wPio2.toNat + 1) (by unfold wPio2; norm_num) (by omega)
    rw [e'] at this
    norm_num at this q ⊢
    linarith only [this, q]
  · intro h
    by_contra c
    have : |val x| ≤ 884279719003555 / 562949953421312 := by
      rcases lt_or_eq_of_le (not_lt.1 c) with t | t
      · exact (a t).le
      · exact (b t).le
    norm_num at this p
    linarith only [h, this, p]

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- **`mathri_ellint_1_p0` is within an ulp.** -/
theorem ell1F_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Spec64 (ell1F b W) 0 := by
  refine ⟨fun k x fk fx hd => ?_, fun k x fk k1 fx hx => ?_, fun k x fk k1 h => ?_, fun k x h => ellMain_nan h⟩
  · have k1 : |val k| ≤ 1 := hd.elim le_of_lt fun h => h.1.le
    have m0 := sq_nonneg (val k)
    have m1 : val k ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) k1
    by_cases x0 : 1 / 2 ^ 26 ≤ |val x|
    · obtain ⟨fK, vK, bK⟩ := abs_ok fk
      obtain ⟨fX, vX, bX⟩ := abs_ok fx
      refine ellMain_mid (incF_neg _) fk fx k1 x0 (by unfold wKF; norm_num) (fun h => ?_) ?_
      · have := fastF_ok b fK fX (by rw [vK]; exact abs_nonneg _) (by rw [vK]; exact h.trans (le_of_eq (by unfold wordAbs wKF; norm_num))) (by rwa [vX])
        rwa [vK, vX, sq_abs] at this
      · unfold farF
        rw [bK, bX]
        by_cases e : |val k| = 1
        · rw [ite_eq_left ((aw_one fk).2.2 e)]
          have h2 := (hd.resolve_left (fun h => h.ne e)).2
          rw [ite_eq_right (by rw [pio2_lt fx]; exact not_le.2 h2)]
          have := fOne_ok b hI fX (by rwa [vX]) (by rwa [vX])
          rwa [vX, ← one_pow 2, ← e, sq_abs] at this
        · rw [ite_eq_right (fun h => e ((aw_one fk).2.1 h))]
          have := slowF_ok b fK fX (by rw [vK]; exact abs_nonneg _) (by rw [vK]; exact lt_one_le fk (lt_of_le_of_ne k1 e)) (by rwa [vX])
          rwa [vK, vX, sq_abs] at this
    · rw [show ell1F b W k x = x from ellMain_id fk k1 (.inl ⟨fx, not_le.1 x0⟩)]
      refine tiny_close (incF_neg _) fx (not_le.1 x0) (fun _ => by simp [incF]) fun t t0 t1 => ?_
      obtain ⟨a, c⟩ := incF_tiny m0 m1 t0.le t1
      rw [abs_of_nonneg (by linarith only [a])]; linarith only [c]
  · have p := Real.pi_gt_three
    refine ellMain_inf fk fx k1 (by have : (1 : ℝ) / 2 ^ 26 ≤ 1 := by norm_num
                                    linarith only [hx, p, this]) (by unfold wKF wUnit; decide) ?_
    unfold farF
    rw [(abs_ok fk).2.2, (abs_ok fx).2.2, ite_eq_left ((aw_one fk).2.2 k1), ite_eq_left ((pio2_lt fx).2 hx)]
  · exact ellMain_id fk k1 (by
      rcases h with h | h | ⟨fx, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl ⟨fx, by rw [h, abs_zero]; positivity⟩)

end

end Mathri.Special.Ellint1.F64
