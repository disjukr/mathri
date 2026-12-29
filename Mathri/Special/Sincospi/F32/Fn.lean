/-
The faithful binary32 `sincospif` with FMA for `|x| < 2^16`: the exact reduction of `mathri_sinpif_p0`
(`Mathri.Pi.F32.RowLow`) and its cubic on two rows, `j` for the sine and `j + 32` for the cosine. Any other input,
and one of zero remainder (a multiple of 1/64), goes to a `sinpif` and a `cospif` on the whole range.
-/
module

public import Mathri.Special.Sincospi.Spec
public import Mathri.Pi.F32.RowLowFn
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F64.Cvt
import Mathri.Pi.F32.Red
import Mathri.Pi.F32.Wide

@[expose] public section

namespace Mathri.Special.Sincospi

open Mathri.IR Mathri.Pi Mathri.F64 FloatLib.Floats

/-! ## The program -/

/-- The first entry of the cosine's row. -/
def cosI (x : Binary32) : BitVec 32 := (rowI .sin x + 256#32) &&& 1023#32

/-- The cosine on the reduction of the sine, over the program `g` elsewhere. -/
def cosF (k : BitVec 32 → Binary64 → Binary64) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if rowIn (rowEnd .sin) x then
    if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (rowR .sin x) then
      rndF (k (cosI x) (extF (rowR .sin x)))
    else g x
  else g x

/-- The slow path. -/
def scpSlow {Γ : List Ty} (sinS cosS : Fn1) (sname cname : String) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (sinS.cold sname x) (.tcons (cosS.cold cname x) .tnil)

/-- The program, over a kernel. -/
def scp32IR (k : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (sinS cosS : Fn1) (sname cname : String) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 (rowEnd .sin)))) true)
    (.note (.rem "Reduction: x = K/64 + r, exactly; K is in the low bits of kf.") <|
    .let_ "kf" (.add (v# 0) (.f32 (rowC .sin)))
    (.let_ "rf" (.sub (v# 1) (.sub (v# 0) (.f32 (rowC .sin))))
      (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
        (.let_ "r" (.ext (v# 0))
        (.note (.rem "Eight words to a row: K mod 128 for sin, and for cos a quarter turn on.") <|
         .let_ "i" (.shl (.and (.bits (v# 2)) (.word 127#32)) 3)
        (.let_ "sinx" (.rnd k)
        (.let_ "cosx" (.rnd (.let_ "rc" (v# 2) (.let_ "j" (.and (.iadd (v# 2) (.word 256#32)) (.word 1023#32)) k)))
          (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
        (scpSlow sinS cosS sname cname (v# 2)))))
    (scpSlow sinS cosS sname cname (v# 0))

def scp32Fn (k : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64) (sinS cosS : Fn1) (sname cname name : String) :
    Fn1I := ⟨name, scp32IR k sinS cosS sname cname⟩

/-- The cubic in any context. -/
private theorem k3IR_eval {Γ : List Ty} (i : BitVec 32) (r : Binary64) (ρ : Env Γ) :
    (k3IR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons r ρ)) = k3 i r := rfl

theorem scp32Fn_run (sinS cosS : Fn1) (sname cname name : String) (x : Binary32) :
    (scp32Fn k3IR sinS cosS sname cname name).run x =
      ((lowFn .sin k3IR sinS sname name).run x, cosF k3 cosS.run x) := by
  rw [lowFn_run (by decide) k3IR_ok]
  unfold scp32Fn Fn1I.run Exp.eval scp32IR cosF rowIn scpSlow rowR rowK
  simp only [Exp.evalP, Env.get, BitVec.ult, decide_eq_true_eq, reduceCtorEq, false_or, k3IR_eval]
  split_ifs <;> rfl

/-- The two whole programs, one after the other. -/
def bothFn (sinS cosS : Fn1) (sname cname name : String) : Fn1I :=
  ⟨name, .tcons (.call (ps := [.f32]) sname .hot sinS.body (.tcons (v# 0) .tnil) (params := ["x"]))
    (.tcons (.call (ps := [.f32]) cname .hot cosS.body (.tcons (v# 0) .tnil) (params := ["x"])) .tnil)⟩

theorem bothFn_run (sinS cosS : Fn1) (sname cname name : String) (x : Binary32) :
    (bothFn sinS cosS sname cname name).run x = (sinS.run x, cosS.run x) := rfl

/-! ## The promise -/

/-- **`cospi`** on the reduction of `sinpi`. -/
theorem cosF_spec {k : BitVec 32 → Binary64 → Binary64} (hk : LowOK k 0) {g : Binary32 → Binary32}
    (hg : CosPiSpec32 g (some 0)) : CosPiSpec32 (cosF k g) (some 0) := by
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩ <;> unfold cosF
  · split_ifs with h1 h2
    · have hb := (row_lt_end hx).1 h1
      obtain ⟨K, j, rf, rv, rb, -, hi, hj, hjK⟩ := rowRed_spec hx hb
      obtain ⟨ef, ev⟩ := ext_spec rf
      simp only [reduceCtorEq, ite_false, add_zero] at hjK
      have hi' : (cosI x).toNat = 8 * ((j + 32) % 128) := by
        rw [cosI, BitVec.toNat_and, BitVec.toNat_add, hi, show (256#32).toNat = 256 from rfl,
          show (1023#32).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      refine hk hi' (Nat.mod_lt _ (by norm_num)) ef (by rw [ev]; exact rb.trans (by norm_num)) ?_
        ((wide_bounds (F32.onGrid_val hx)).2.1 hn)
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (((j + 32) % 128 : ℕ) : ℤ) = K + 32 - 128 * t := ⟨(K + 32) / 128, by omega⟩
      have hjr : (((j + 32) % 128 : ℕ) : ℝ) = K + 32 - 128 * t := by
        rw [← Int.cast_natCast, ht]; push_cast; ring
      rw [ev, rv, hjr, ← Real.sin_add_pi_div_two, ← Real.sin_sub_int_mul_two_pi (Real.pi * F32.val x + _) t]
      congr 1; ring
    · exact hg.1 x hx hn
    · exact hg.1 x hx hn
  · split_ifs with h1 h2
    · exfalso
      rw [row_lt_end hx] at h1
      obtain ⟨K, j, rf, rv, -, hK, -⟩ := rowRed_spec hx h1
      have e : K = n * 64 + 32 := by
        have a : |((n * 64 + 32 - K : ℤ) : ℝ)| ≤ 1 / 2 := by
          push_cast
          rw [show (n : ℝ) * 64 + 32 - K = F32.val x * 64 - K by rw [hn]; ring]; exact hK
        have b : ((|n * 64 + 32 - K| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith only [a]
        have c : |n * 64 + 32 - K| < 1 := by exact_mod_cast b
        have := abs_lt.1 c; omega
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      rw [F32.lt_iff zf (F32.abs_fin rf), zv, F32.val_abs rf, rv, hn, e] at h2
      push_cast at h2
      rw [show (n : ℝ) + 1 / 2 - (n * 64 + 32) / 64 = 0 by ring, abs_zero] at h2
      exact lt_irrefl _ h2
    · exact hg.2.1 x hx n hn
    · exact hg.2.1 x hx n hn
  · rw [ite_eq_right (row_not_lt_end hx)]
    exact hg.2.2 x hx

end Mathri.Special.Sincospi
