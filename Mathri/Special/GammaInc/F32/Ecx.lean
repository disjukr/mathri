/-
`erfcx(z)`, `z ≥ 0`, without a branch: `p(t)/(1 + 2z)`, `t = (z - 3)/(z + 3)`, `p` of degree 17 (`Data.wX`), within `2^-33` of it
(`ecF_near`), by its differential equation (`Mathri.Special.GammaInc.ratio_near`).
-/
module

public import Mathri.Special.GammaInc.Loops
public import Mathri.Special.GammaInc.Estrin
public import Mathri.Special.GammaInc.F32.Coef
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Special.GammaInc.Ecx
import Mathri.Special.GammaInc.LoopsErr
import Mathri.Special.GammaInc.Words
import Mathri.Special.Gelu.Real

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.GammaInc.F32

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics Data
open Mathri.Erf (dq)

/-- `erfcx`. -/
def ecF (Z : Binary64) : Binary64 :=
  estF (sqs ((Z - cN 3) / (Z + cN 3)) 5) (wX.map fun w => ExecFloat.Binary.ofNatBits w) / (cN 1 + (Z + Z))

/-- `ecF` on the variable `z`. -/
def ecBody {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "erfcx(z) = p(t)/(1 + 2z), t = (z-3)/(z+3).") <|
  .let_ "t" (.div64 (.sub64 (v# 0) (.f64 (wN 3))) (.add64 (v# 0) (.f64 (wN 3)))) <|
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t8" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t16" (.mul64 (v# 0) (v# 0)) <|
  .div64 (estIR [.succ (.succ (.succ (.succ .zero))), .succ (.succ (.succ .zero)), .succ (.succ .zero), .succ .zero, .zero] (wX.map .f64))
    (.add64 (.f64 (wN 1)) (.add64 (v# 5) (v# 5)))

theorem ecBody_eval {Γ : List Ty} (Z : Binary64) (ρ : Env Γ) :
    (ecBody (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Z ρ) = ecF Z := by
  simp only [ecBody, Exp.evalP, estIR_eval, List.map_cons, List.map_nil, Env.get, List.map_map]; rfl

private theorem wX_ok : wsOK 1 wX = true ∧ pabs (wX.map dq) 1 ≤ 2 := by decide +kernel
private theorem wX_res : (List.range 32).all (ecOK (wX.map dq) (1 / 2 ^ 34)) = true := by decide +kernel

/-- **`ecF` within `2^-33` of `erfcx`.** -/
theorem ecF_near {Z : Binary64} (fZ : Fin64 Z) (z0 : 0 ≤ val Z) (zM : val Z ≤ 2 ^ 20) : Nr (2 ^ 19) (ecF Z) (erfcx (val Z)) := by
  set z := val Z with hz
  have n3 := cN_nr (n := 3) (by norm_num) 0
  have n1 := cN_nr (n := 1) (by norm_num) 1
  rw [Nat.cast_one] at n1
  push_cast at n3
  have nZ := Nr.exact fZ z0 0
  rw [← hz] at nZ
  have w3 : 0 < z + 3 := by linarith only [z0]
  have mx : ∀ {y : ℝ}, y ≤ 2 ^ 22 → y ≤ 2 ^ 900 := fun h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have D := nZ.add n3 (mid_ge (by linarith only [z0]) (mx (by norm_num at zM ⊢; linarith only [zM]))) (by norm_num)
  have S := nZ.subK (K := 1) (e := z + 3) n3 (mid_ge (by linarith only [z0]) (mx (by norm_num at zM ⊢; linarith only [zM])))
    (by rw [abs_le]; constructor <;> linarith only [z0]) (by push_cast; linarith only []) (by norm_num)
  have T := S.div D w3 (by rw [div_self w3.ne']; exact mid_ge le_rfl (mx (by norm_num))) (by norm_num)
  rw [div_self w3.ne'] at T
  obtain ⟨o1, o2⟩ := wX_ok
  have P := est_words (l := 5) (W := 1) o1 (by decide) (by decide) (by push_cast; exact T) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num)
  have o2' : ((pabs (wX.map dq) 1 : ℚ) : ℝ) ≤ 2 := by exact_mod_cast o2
  have P2 := P.mono le_rfl o2'
  have w1 : 0 < 1 + (z + z) := by linarith only [z0]
  have M1 : Mid (1 + (z + z)) := mid_ge (by linarith only [z0]) (mx (by norm_num at zM ⊢; linarith only [zM]))
  have Z2 := nZ.addK (K := 1) (e := 1 + (z + z)) nZ M1 (by rw [abs_of_nonneg (by linarith only [z0])]; linarith only [])
    (by push_cast; linarith only []) (by norm_num)
  have E := n1.addK (K := 2) (e := 1 + (z + z)) Z2 M1 (abs_of_pos w1).le (by push_cast; linarith only [z0]) (by norm_num)
  have Q := (P2.div E w1 (mid_of (n := 22) (by norm_num)
    (by rw [le_div_iff₀ w1]; norm_num at zM ⊢; linarith only [zM])
    ((div_le_self (by norm_num) (by linarith only [z0])).trans (by norm_num))) (by decide)).mono (m := 1000) (by decide) le_rfl
  have lo : 2 / (1 + (z + z)) ≤ 6 * erfcx z := by
    rw [div_le_iff₀ w1]
    have p := erfcx_pos z
    have g1 : 1 ≤ 2 / √Real.pi := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos), one_mul, Real.sqrt_le_left (by norm_num)]
      linarith only [Real.pi_lt_four]
    rcases le_total z 1 with h | h
    · have a := Gelu.erfcx_anti (Set.mem_Ici.2 z0) (Set.mem_Ici.2 zero_le_one) h
      have b := Gelu.erfcx_lower (zero_le_one (α := ℝ))
      norm_num at b
      have c := mul_nonneg p.le z0
      linarith only [a, b, c, g1]
    · have b := Gelu.erfcx_lower z0
      have c := mul_le_mul_of_nonneg_right g1 z0
      have d := mul_le_mul_of_nonneg_left h (mul_nonneg p.le z0)
      have e := mul_nonneg p.le z0
      refine le_of_mul_le_mul_right ?_ (by linarith only [h] : 0 < z)
      have k : 2 * z ≤ 2 * ((1 + 2 * z ^ 2) * erfcx z) := by linarith only [b, c]
      refine k.trans ?_
      have m := mul_le_mul_of_nonneg_left h p.le
      linarith only [d, e, m, p]
  have R := ratio_near wX_res z0
  have p := erfcx_pos z
  rw [two_mul] at R
  refine ⟨Q.1, (abs_of_pos p).le, ?_⟩
  have s := abs_sub_le (val (ecF Z)) (pv (wX.map dq) (ecT z) / (1 + (z + z))) (erfcx z)
  have q := Q.2.2
  change |val (ecF Z) - pv (wX.map dq) (ecT z) / (1 + (z + z))| ≤ _ at q
  push_cast at R
  norm_num at q R ⊢
  linarith only [s, q, R, lo, p]

end Mathri.Special.GammaInc.F32
