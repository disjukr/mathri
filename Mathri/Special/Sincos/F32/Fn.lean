/-
The faithful binary32 `sincosf` for `2^-12 ≤ |x| < 2^20`: one reduction of `Mathri.Sin.F32.RowShell`, and the
cubic of two rows of `mathri_sinf_cr`'s table, `j` for the sine and `j + 32`, a quarter turn on, for the cosine.
Any other input goes to a `sinf` and a `cosf` on the whole range.
-/
module

public import Mathri.Special.Sincos.Spec
public import Mathri.Sin.F32.RowShell
public import Mathri.Sin.F32.P0.RowFn
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.Sin Mathri.Sin.Row Mathri.F64 FloatLib.Floats

/-! ## The program -/

/-- The first entry of the cosine's row. -/
def rwJ (red : Nat → Binary32 → Binary64 × Binary64) (x : Binary32) : BitVec 32 :=
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (red (rwC false) x).1)).setWidth 32 + 32#32) &&& 127#32) <<< 3

/-- The cosine, over the program `g` elsewhere. -/
def cosF (red : Nat → Binary32 → Binary64 × Binary64) (ker : BitVec 32 → Binary64 → Binary64)
    (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if rwIn false x then rndF (ker (rwJ red x) (red (rwC false) x).2) else g x

/-- The Lean model. -/
def sc32F (red : Nat → Binary32 → Binary64 × Binary64) (ker : BitVec 32 → Binary64 → Binary64)
    (sinS cosS : Binary32 → Binary32) (x : Binary32) : Binary32 × Binary32 :=
  (rwFn red ker false false sinS x, cosF red ker cosS x)

/-- The program; `nf`: without FMA. -/
def sc32IR (nf : Bool) (kerIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (sinS cosS : Fn1)
    (sname cname : String) : Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (rwLo false)))
      (.word (0x49800000#32 - rwLo false))) true)
    (.let_ "xd" (.ext (v# 0))
      ((if nf then r20NIR (rwC false) else r20IR (rwC false))
        (.note (.rem "The kernel on row k0 mod 128, eight words each, and for cos a quarter turn on.") <|
         .let_ "k" (.trunc (.bits64 (v# 1)))
          (.let_ "sinx" (.let_ "i8" (.shl (.and (v# 0) (.word 127#32)) 3)
            (.rnd (.let_ "rs" (v# 2) (.let_ "is" (v# 1) kerIR))))
          (.let_ "cosx" (.let_ "j8" (.shl (.and (.iadd (v# 1) (.word 32#32)) (.word 127#32)) 3)
            (.rnd (.let_ "rc" (v# 3) (.let_ "ic" (v# 1) kerIR))))
          (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))
    (.tcons (.call (ps := [.f32]) sname .dontCare sinS.body (.tcons (v# 0) .tnil) (params := ["x"]))
      (.tcons (.call (ps := [.f32]) cname .dontCare cosS.body (.tcons (v# 0) .tnil) (params := ["x"])) .tnil))

def sc32Fn (nf : Bool) (kerIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (sinS cosS : Fn1)
    (sname cname name : String) : Fn1I := ⟨name, sc32IR nf kerIR sinS cosS sname cname⟩

theorem sc32Fn_run {kerIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64} (hk : RowKerIR kerIR ker) (nf : Bool) (sinS cosS : Fn1)
    (sname cname name : String) (x : Binary32) :
    (sc32Fn nf kerIR sinS cosS sname cname name).run x = sc32F (rwRed nf) ker sinS.run cosS.run x := by
  unfold sc32Fn Fn1I.run Exp.eval sc32IR sc32F rwFn cosF rwIn
  cases nf <;>
    simp only [r20IR, r20NIR, Exp.evalP, Env.get, hk _ _ _ _, decide_eq_true_eq, Bool.false_eq_true,
      ite_false, ite_true, rwLo] <;> split_ifs <;> first | rfl | (exfalso; tauto)

/-! ## The promise -/

/-- **The cosine is within `2^p` ulp** on the reduction of the sine. -/
theorem cosF_spec {red : Nat → Binary32 → Binary64 × Binary64} (hd : RedOK red)
    {ker : BitVec 32 → Binary64 → Binary64} (hk : RowKerOK ker 0) {g : Binary32 → Binary32}
    (hg : Cos.CosSpecFull g 0) : Cos.CosSpecFull (cosF red ker g) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold cosF <;> split_ifs with h
  · obtain ⟨-, -, hhi⟩ := rwW_in h
    obtain ⟨hC, vC⟩ := rwC_dec false
    obtain ⟨K, hw, hR, hρ, hRρ⟩ := hd hC vC (by norm_num) (by norm_num) hx hhi
    have hl := (rw_lower h).2
    unfold rwJ
    generalize hq : red (rwC false) x = q at *
    set X := F32.val x
    set ρ := X / Real.pi - K / 64 with hρd
    set j := (ExecFloat.Binary.toNatBits q.1 + 32) % 128 with hj
    have hp := Real.pi_pos
    have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
    have hi : ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q.1)).setWidth 32 + 32#32) &&& 127#32) <<< 3).toNat =
        8 * j := by
      have hw64 := toNatBits_lt64 q.1
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hw64, show (127#32).toNat = 2 ^ 7 - 1 from rfl, show (32#32).toNat = 32 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      omega
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + 32 - 128 * t :=
      ⟨(K + 32) / 128, by simp only [Bool.false_eq_true, ite_false] at hw; rw [hj]; push_cast; omega⟩
    have hV : Real.sin (Real.pi * (j / 64 + ρ)) = Real.cos X := by
      have hjr : (j : ℝ) = K + 32 - 128 * t := by exact_mod_cast ht
      have e : Real.pi * (j / 64 + ρ) = X + Real.pi / 2 - t * (2 * Real.pi) := by
        rw [hjr, hρd]; field_simp; ring
      rw [e, Real.sin_sub_int_mul_two_pi, Real.sin_add_pi_div_two]
    have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val q.2)) (Real.pi * (j / 64 + ρ))
    rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
    have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := hρ.trans (by norm_num)
    have hRb : |val q.2| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
      have a := abs_sub_abs_le_abs_sub (val q.2) ρ
      linarith only [a, hRρ, hρ, hhi]
    refine hk hj128 hi hR hRb hρ' hV ?_ hl (Real.abs_cos_le_one _)
    have a := rho_le hj128 ((phi_le hρ').trans (by norm_num)) hV
    rw [abs_mul, abs_of_pos hp] at a
    have b := mul_le_mul_of_nonneg_left hRρ hp.le
    have d := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ |X| / 2 ^ 100)
    linarith only [hLip, a, b, d, hl, hhi]
  · exact hg.1 x hx
  · exact absurd (rwW_in h).1 hx
  · exact hg.2 x hx

theorem sc32F_spec {red : Nat → Binary32 → Binary64 × Binary64} (hd : RedOK red)
    {ker : BitVec 32 → Binary64 → Binary64} (hk : RowKerOK ker 0) {sinS cosS : Binary32 → Binary32}
    (hs : SinSpecFull sinS 0) (hc : Cos.CosSpecFull cosS 0) : Spec32 (sc32F red ker sinS cosS) 0 :=
  ⟨rwFn_sin hd (p := 0) (q := 0) hk hs le_rfl, cosF_spec hd hk hc⟩

end Mathri.Special.Sincos
