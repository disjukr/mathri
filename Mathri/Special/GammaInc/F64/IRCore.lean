/-
The binary64 `gamma_p` and `gamma_q` (docs/gammainc.md) as MathriIR programs, from the parts of `IRParts`: the core (`coreIR`), the other
arguments (`coldIR`) and the function (`pqIR`), each with its value.
-/
module

public import Mathri.Special.GammaInc.F64.IRParts

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats

variable {Γ : List Ty}

/-- The kernel at `-E`. -/
def kIR (KI : Ker64IR) (E : Var Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) := .let_ "mE" (.neg64 (.var E)) KI
def kF (K : Ker64) (E : Binary64) : Binary64 × Binary64 × BitVec 64 × Unit := ((K (-E)).1, (K (-E)).2.1, (K (-E)).2.2, ())

theorem kIR_eval {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) (E : Var Γ .f64) (ρ : Env Γ) : (kIR KI E).evalP rwPool ρ = kF K (ρ.get E) :=
  he rwPool _ _

/-- `2^200` times the kernel's power of two. -/
def scIR (sb : Var Γ .u64) : Exp Γ .f64 := scaleIR (.f64 5507902344274116608) (.var sb)
def scT (sb : BitVec 64) : Binary64 := scaleF (d64 5507902344274116608) sb
theorem scIR_eval (sb : Var Γ .u64) (ρ : Env Γ) : (scIR sb).evalP rwPool ρ = scT (ρ.get sb) := rfl

/-- `kerF` for `E ≤ 745`. -/
def restT (f : Bool) (K : Ker64) (T : Tabs) (a : Binary64) (A : Binary64) (ia : Binary64) (x : Binary64) (E : Binary64) (El : Binary64) (sm : Bool) (gt : Bool) (same : Bool) : Binary64 :=
  bnd (d64 4607182418800017408) fun one =>
  bnd (d64 4616189618054758400) fun four =>
  bnd (ExecFloat.Binary.sqrt A) fun sa =>
  bnd ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) >>> 52).setWidth 32) - (1023#32)) fun e =>
  bnd (if (decide (four < x)) = true then (6#32) else (5#32)) fun rs =>
  bnd (if (decide (e.toNat < (4#32).toNat)) = true then e else (4#32)) fun rb =>
  bnd (if sm = true then rs else rb) fun r =>
  bnd (x * (if (decide (A < (d64 4625196817309499392))) = true then (d64 4611686018427387904) else four)) fun m =>
  bnd (if sm = true then (d64 13830554455654793216) else m) fun mm =>
  bnd (if (decide (mm < A)) = true then (d64 9110782046170513408) else x) fun y =>
  bnd ((if (decide ((four * A) < y)) = true then (if gt = true then (fracT f T a A ia sa x r sm) else (serT f T a A ia sa x r sm)) else (temT f T A ia sa x E El r gt))).1 fun p =>
  bnd ((if (decide ((four * A) < y)) = true then (if gt = true then (fracT f T a A ia sa x r sm) else (serT f T a A ia sa x r sm)) else (temT f T A ia sa x E El r gt))).2.1 fun q =>
  bnd ((if (decide ((four * A) < y)) = true then (if gt = true then (fracT f T a A ia sa x r sm) else (serT f T a A ia sa x r sm)) else (temT f T A ia sa x E El r gt))).2.2.1 fun m1 =>
  bnd ((if (decide ((four * A) < y)) = true then (if gt = true then (fracT f T a A ia sa x r sm) else (serT f T a A ia sa x r sm)) else (temT f T A ia sa x E El r gt))).2.2.2.1 fun m2 =>
  bnd ((kF K E)).1 fun t =>
  bnd ((kF K E)).2.1 fun fl =>
  bnd ((kF K E)).2.2.1 fun sb =>
  bnd (fl + (t * (-El))) fun fe =>
  bnd (mulPair f p q t fe) fun vv =>
  bnd ((vv * (scT sb)) * (d64 3706462493325918208)) fun v =>
  bnd (one - v) fun cv =>
  bnd (((if sm = true then (1#32) else (0#32)) + (if gt = true then (0#32) else (1#32))) + ((if same = true then (0#32) else (1#32)) + (if (decide (E < one)) = true then (1#32) else (0#32)))) fun sw =>
  bnd (decide (sw = (4#32))) fun b =>
  (if b = true then (qhT E El t fl sb m1 m2) else (if same = true then v else cv))

@[inherit_doc restT]
def restIR (f : Bool) (KI : Ker64IR) (T : Tabs) (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_x : Var Γ .f64) (v_E : Var Γ .f64) (v_El : Var Γ .f64) (v_sm : Var Γ .bool) (v_gt : Var Γ .bool) (v_same : Var Γ .bool) : Exp Γ .f64 :=
  .note (.rem "The row: 0 to 4 for a in [1, 2), [2, 4), [4, 8), [8, 16), from 16 on; 5 and 6 for a < 1.") <|
  .let_ "one" ((.f64 4607182418800017408)) <|
  .let_ "four" ((.f64 4616189618054758400)) <|
  .let_ "sa" ((.sqrt64 (.var (.succ (.succ (v_A)))))) <|
  .let_ "e" ((.isub (.trunc (.shr (.bits64 (.var (.succ (.succ (.succ (v_a)))))) 52)) (.word 1023#32))) <|
  .let_ "rs" ((.ite (.lt64 (.var (.succ (.succ (.zero)))) (.var (.succ (.succ (.succ (.succ (v_x))))))) (.word 6#32) (.word 5#32))) <|
  .let_ "rb" ((.ite (.ult (.var (.succ (.zero))) (.word 4#32)) (.var (.succ (.zero))) (.word 4#32))) <|
  .let_ "r" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))) (.var (.succ (.zero))) (.var .zero))) <|
  .note (.rem "x in [a/2, 4a] (from a/4 on for a >= 16) goes to Temme's form.") <|
  .let_ "m" ((.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))) (.ite (.lt64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))) (.f64 4625196817309499392)) (.f64 4611686018427387904) (.var (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) <|
  .let_ "mm" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))) (.f64 13830554455654793216) (.var .zero))) <|
  .let_ "y" ((.ite (.lt64 (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A)))))))))))) (.f64 9110782046170513408) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))))) <|
  unp4 ["p", "q", "m1", "m2"] ((.ite (.lt64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))))) (.var .zero)) (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_gt)))))))))))) (fracIR f T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))) (.succ (.succ (.succ (.zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm)))))))))))) (serIR f T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))) (.succ (.succ (.succ (.zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm))))))))))))) (temIR f T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_A))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_ia))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_El))))))))))) (.succ (.succ (.succ (.zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_gt)))))))))))))) <|
  .note (.rem "exp(-W)*(p + q)") <|
  unpK ["t", "fl", "sb"] ((kIR KI (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))))))))) <|
  .let_ "fe" ((.add64 (.var (.succ (.zero))) (.mul64 (.var (.succ (.succ (.zero)))) (.neg64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_El))))))))))))))))))))))) <|
  .let_ "vv" ((mulPairIR f (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.succ (.succ (.succ (.zero)))) .zero)) <|
  .let_ "v" ((.mul64 (.mul64 (.var .zero) (scIR (.succ (.succ (.zero))))) (.f64 3706462493325918208))) <|
  .let_ "cv" ((.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))))) (.var .zero))) <|
  .note (.rem "Q for a < 1, x <= 1 and W < 1: not from P. The four conditions are counted, for a single branch.") <|
  .let_ "sw" ((.iadd (.iadd (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_sm))))))))))))))))))))))) (.word 1#32) (.word 0#32)) (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_gt))))))))))))))))))))))) (.word 0#32) (.word 1#32))) (.iadd (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_same))))))))))))))))))))))) (.word 0#32) (.word 1#32)) (.ite (.lt64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E))))))))))))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))))))))))))))) (.word 1#32) (.word 0#32))))) <|
  .let_ "b" ((.eq (.var .zero) (.word 4#32))) <|
  (.ite (.expect (.var .zero) false) (qhIR (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_E)))))))))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_El)))))))))))))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_same))))))))))))))))))))))))) (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.zero))))))

theorem restIR_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (v_a : Var Γ .f64) (v_A : Var Γ .f64) (v_ia : Var Γ .f64) (v_x : Var Γ .f64) (v_E : Var Γ .f64) (v_El : Var Γ .f64) (v_sm : Var Γ .bool) (v_gt : Var Γ .bool) (v_same : Var Γ .bool) (ρ : Env Γ) :
    (restIR f KI T v_a v_A v_ia v_x v_E v_El v_sm v_gt v_same).evalP rwPool ρ = restT f K T (ρ.get v_a) (ρ.get v_A) (ρ.get v_ia) (ρ.get v_x) (ρ.get v_E) (ρ.get v_El) (ρ.get v_sm) (ρ.get v_gt) (ρ.get v_same) := by
  unfold restIR restT
  refine noteF ?_
  refine letF (by rfl) fun one => ?_
  refine letF (by rfl) fun four => ?_
  refine letF (by rfl) fun sa => ?_
  refine letF (by rfl) fun e => ?_
  refine letF (by rfl) fun rs => ?_
  refine letF (by rfl) fun rb => ?_
  refine letF (by rfl) fun r => ?_
  refine noteF ?_
  refine letF (by rfl) fun m => ?_
  refine letF (by rfl) fun mm => ?_
  refine letF (by rfl) fun y => ?_
  refine unpF4 (by simp only [Exp.evalP, serIR_eval, fracIR_eval, temIR_eval, Env.get]) fun p q m1 m2 => ?_
  refine noteF ?_
  refine unpKF (by simp only [kIR_eval he, Env.get]) fun t fl sb => ?_
  refine letF (by rfl) fun fe => ?_
  refine letF (by simp only [mulPairIR_eval, Env.get]) fun vv => ?_
  refine letF (by simp only [Exp.evalP, scIR_eval, Env.get]) fun v => ?_
  refine letF (by rfl) fun cv => ?_
  refine noteF ?_
  refine letF (by rfl) fun sw => ?_
  refine letF (by rfl) fun b => ?_
  simp only [Exp.evalP, qhIR_eval, Env.get]

/-- `kerF`: `P` (`wq = 0`) or `Q` (`wq = 1`). -/
def coreT (f : Bool) (K : Ker64) (T : Tabs) (a : Binary64) (x : Binary64) (xN : Binary64) (off : BitVec 64) (wq : BitVec 32) : Binary64 :=
  bnd (d64 4607182418800017408) fun one =>
  bnd (decide (a < one)) fun sm =>
  bnd (if sm = true then one else a) fun A =>
  bnd (one / A) fun ia =>
  bnd ((expoT f T a A ia x xN off sm)).1 fun E =>
  bnd ((expoT f T a A ia x xN off sm)).2.1 fun El =>
  bnd (decide (A < x)) fun gt =>
  bnd (decide ((if gt = true then (1#32) else (0#32)) = wq)) fun same =>
  (if (decide ((d64 4649764305120526336) < E)) = true then (if same = true then (d64 0) else one) else (restT f K T a A ia x E El sm gt same))

@[inherit_doc coreT]
def coreIR (f : Bool) (KI : Ker64IR) (T : Tabs) (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_xN : Var Γ .f64) (v_off : Var Γ .u64) (v_wq : Var Γ .u32) : Exp Γ .f64 :=
  .let_ "one" ((.f64 4607182418800017408)) <|
  .let_ "sm" ((.lt64 (.var (.succ (v_a))) (.var .zero))) <|
  .let_ "A" ((.ite (.var .zero) (.var (.succ (.zero))) (.var (.succ (.succ (v_a)))))) <|
  .let_ "ia" ((.div64 (.var (.succ (.succ (.zero)))) (.var .zero))) <|
  unp2 ["E", "El"] ((expoIR f T (.succ (.succ (.succ (.succ (v_a))))) (.succ (.zero)) .zero (.succ (.succ (.succ (.succ (v_x))))) (.succ (.succ (.succ (.succ (v_xN))))) (.succ (.succ (.succ (.succ (v_off))))) (.succ (.succ (.zero))))) <|
  .let_ "gt" ((.lt64 (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_x)))))))))) <|
  .let_ "same" ((.eq (.ite (.var .zero) (.word 1#32) (.word 0#32)) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_wq))))))))))) <|
  (.ite (.expect (.lt64 (.f64 4649764305120526336) (.var (.succ (.succ (.succ (.zero)))))) false) (.ite (.var .zero) (.f64 0) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (restIR f KI T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))) (.succ (.succ (.succ (.succ (.succ (.zero)))))) (.succ (.succ (.succ (.succ (.zero))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))) (.succ (.succ (.succ (.zero)))) (.succ (.succ (.zero))) (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.succ (.zero)) .zero))

theorem coreIR_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_xN : Var Γ .f64) (v_off : Var Γ .u64) (v_wq : Var Γ .u32) (ρ : Env Γ) :
    (coreIR f KI T v_a v_x v_xN v_off v_wq).evalP rwPool ρ = coreT f K T (ρ.get v_a) (ρ.get v_x) (ρ.get v_xN) (ρ.get v_off) (ρ.get v_wq) := by
  unfold coreIR coreT
  refine letF (by rfl) fun one => ?_
  refine letF (by rfl) fun sm => ?_
  refine letF (by rfl) fun A => ?_
  refine letF (by rfl) fun ia => ?_
  refine unpF (by simp only [expoIR_eval, Env.get]) fun E El => ?_
  refine letF (by rfl) fun gt => ?_
  refine letF (by rfl) fun same => ?_
  simp only [Exp.evalP, restIR_eval he, Env.get]

/-- `core` as a function of its own: both functions and the cold path share it. -/
def coreC (f : Bool) (KI : Ker64IR) (T : Tabs) (a x xN : Var Γ .f64) (off : Var Γ .u64) (wq : Var Γ .u32) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .u64, .u32]) (params := ["a", "x", "xN", "off", "wq"]) (Beta.F64.nmB f "gammainc_core") .dontCare
    (coreIR f KI T (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)
    (.tcons (.var a) (.tcons (.var x) (.tcons (.var xN) (.tcons (.var off) (.tcons (.var wq) .tnil)))))

theorem coreC_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (a x xN : Var Γ .f64) (off : Var Γ .u64) (wq : Var Γ .u32) (ρ : Env Γ) :
    (coreC f KI T a x xN off wq).evalP rwPool ρ = coreT f K T (ρ.get a) (ρ.get x) (ρ.get xN) (ρ.get off) (ρ.get wq) :=
  coreIR_eval he _ _ _ _ _ _

/-- `coldF` for finite positive arguments: a tiny `x` scaled for the logarithm, and `Q` for a tiny `a` from `a·2^310` or `a·2^620`. -/
def cold2T (f : Bool) (K : Ker64) (T : Tabs) (a : Binary64) (x : Binary64) (u : BitVec 64) (v : BitVec 64) (wq : BitVec 32) : Binary64 :=
  bnd (d64 4607182418800017408) fun one =>
  bnd (decide (wq = (1#32))) fun c =>
  bnd (decide (v.toNat < (0x2330000000000000#64).toNat)) fun t =>
  bnd (if t = true then (x * (d64 7309342195222315008)) else x) fun xN =>
  bnd (if t = true then (0x258#64) else (0x0#64)) fun off =>
  bnd (decide (u.toNat < (0x2330000000000000#64).toNat)) fun s =>
  bnd (decide (u.toNat < (0xfd0000000000000#64).toNat)) fun p =>
  bnd (if s = true then (a * (if p = true then (d64 7399414187769724928) else (d64 6003298303284871168))) else a) fun a1 =>
  bnd (coreT f K T a1 x xN off wq) fun r =>
  (if (if t = true then (if (decide (u.toNat < (0x4008000000000000#64).toNat)) = true then false else true) else false) = true then (if c = true then one else (d64 0)) else (if s = true then (if c = true then (r * (if p = true then (d64 1814950649830309888) else (d64 3211066534315163648))) else one) else r))

@[inherit_doc cold2T]
def cold2IR (f : Bool) (KI : Ker64IR) (T : Tabs) (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_u : Var Γ .u64) (v_v : Var Γ .u64) (v_wq : Var Γ .u32) : Exp Γ .f64 :=
  .let_ "one" ((.f64 4607182418800017408)) <|
  .let_ "c" ((.eq (.var (.succ (v_wq))) (.word 1#32))) <|
  .let_ "t" ((.ult (.var (.succ (.succ (v_v)))) (.word 0x2330000000000000#64))) <|
  .let_ "xN" ((.ite (.var .zero) (.mul64 (.var (.succ (.succ (.succ (v_x))))) (.f64 7309342195222315008)) (.var (.succ (.succ (.succ (v_x))))))) <|
  .let_ "off" ((.ite (.var (.succ (.zero))) (.word 0x258#64) (.word 0x0#64))) <|
  .let_ "s" ((.ult (.var (.succ (.succ (.succ (.succ (.succ (v_u))))))) (.word 0x2330000000000000#64))) <|
  .let_ "p" ((.ult (.var (.succ (.succ (.succ (.succ (.succ (.succ (v_u)))))))) (.word 0xfd0000000000000#64))) <|
  .let_ "a1" ((.ite (.var (.succ (.zero))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))) (.ite (.var .zero) (.f64 7399414187769724928) (.f64 6003298303284871168))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))))) <|
  .let_ "r" ((coreC f KI T .zero (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))) (.succ (.succ (.succ (.succ (.zero))))) (.succ (.succ (.succ (.zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_wq))))))))))) <|
  (.ite (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.ite (.ult (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_u))))))))))) (.word 0x4008000000000000#64)) (.bconst false) (.bconst true)) (.bconst false)) (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (.f64 0)) (.ite (.var (.succ (.succ (.succ (.zero))))) (.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.mul64 (.var .zero) (.ite (.var (.succ (.succ (.zero)))) (.f64 1814950649830309888) (.f64 3211066534315163648))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) (.var .zero)))

theorem cold2IR_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_u : Var Γ .u64) (v_v : Var Γ .u64) (v_wq : Var Γ .u32) (ρ : Env Γ) :
    (cold2IR f KI T v_a v_x v_u v_v v_wq).evalP rwPool ρ = cold2T f K T (ρ.get v_a) (ρ.get v_x) (ρ.get v_u) (ρ.get v_v) (ρ.get v_wq) := by
  unfold cold2IR cold2T
  refine letF (by rfl) fun one => ?_
  refine letF (by rfl) fun c => ?_
  refine letF (by rfl) fun t => ?_
  refine letF (by rfl) fun xN => ?_
  refine letF (by rfl) fun off => ?_
  refine letF (by rfl) fun s => ?_
  refine letF (by rfl) fun p => ?_
  refine letF (by rfl) fun a1 => ?_
  refine letF (by simp only [coreC_eval he, Env.get]) fun r => ?_
  rfl

/-- `coldF`. -/
def coldT (f : Bool) (K : Ker64) (T : Tabs) (a : Binary64) (x : Binary64) (wq : BitVec 32) : Binary64 :=
  bnd (d64 4607182418800017408) fun one =>
  bnd (decide (wq = (1#32))) fun c =>
  bnd (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) fun ua =>
  bnd (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) fun ub =>
  bnd (if (decide (ua = (0x8000000000000000#64))) = true then (0x0#64) else ua) fun u =>
  bnd (if (decide (ub = (0x8000000000000000#64))) = true then (0x0#64) else ub) fun v =>
  bnd (0x7ff0000000000000#64) fun inf =>
  bnd (0x5f10000000000000#64) fun big =>
  bnd (if (decide (inf.toNat < u.toNat)) = true then true else (if (decide (inf.toNat < v.toNat)) = true then true else (if (decide (u = v)) = true then (if (decide (u = (0x0#64))) = true then true else (decide (u = inf))) else false))) fun bad =>
  bnd (if c = true then (d64 0) else one) fun q0 =>
  bnd (if c = true then one else (d64 0)) fun q1 =>
  bnd (if (decide (u = v)) = true then (d64 4602678819172646912) else (if (decide ((if (decide (v.toNat < u.toNat)) = true then (1#32) else (0#32)) = wq)) = true then one else (d64 0))) fun bg =>
  (if bad = true then (d64 9221120237041090560) else (if (decide (u = (0x0#64))) = true then q0 else (if (if (decide (big.toNat < u.toNat)) = true then true else (decide (big.toNat < v.toNat))) = true then bg else (if (decide (v = (0x0#64))) = true then q1 else (cold2T f K T a x u v wq)))))

@[inherit_doc coldT]
def coldIR (f : Bool) (KI : Ker64IR) (T : Tabs) (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_wq : Var Γ .u32) : Exp Γ .f64 :=
  .let_ "one" ((.f64 4607182418800017408)) <|
  .let_ "c" ((.eq (.var (.succ (v_wq))) (.word 1#32))) <|
  .let_ "ua" ((.bits64 (.var (.succ (.succ (v_a)))))) <|
  .let_ "ub" ((.bits64 (.var (.succ (.succ (.succ (v_x))))))) <|
  .let_ "u" ((.ite (.eq (.var (.succ (.zero))) (.word 0x8000000000000000#64)) (.word 0x0#64) (.var (.succ (.zero))))) <|
  .let_ "v" ((.ite (.eq (.var (.succ (.zero))) (.word 0x8000000000000000#64)) (.word 0x0#64) (.var (.succ (.zero))))) <|
  .let_ "inf" ((.word 0x7ff0000000000000#64)) <|
  .let_ "big" ((.word 0x5f10000000000000#64)) <|
  .let_ "bad" ((.ite (.ult (.var (.succ (.zero))) (.var (.succ (.succ (.succ (.zero)))))) (.bconst true) (.ite (.ult (.var (.succ (.zero))) (.var (.succ (.succ (.zero))))) (.bconst true) (.ite (.eq (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.succ (.zero))))) (.ite (.eq (.var (.succ (.succ (.succ (.zero))))) (.word 0x0#64)) (.bconst true) (.eq (.var (.succ (.succ (.succ (.zero))))) (.var (.succ (.zero))))) (.bconst false))))) <|
  .let_ "q0" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.f64 0) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) <|
  .let_ "q1" ((.ite (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))))) (.f64 0))) <|
  .let_ "bg" ((.ite (.eq (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.var (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.f64 4602678819172646912) (.ite (.eq (.ite (.ult (.var (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.word 1#32) (.word 0#32)) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_wq)))))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))))) (.f64 0)))) <|
  (.ite (.var (.succ (.succ (.succ (.zero))))) (.f64 9221120237041090560) (.ite (.eq (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))))) (.word 0x0#64)) (.var (.succ (.succ (.zero)))) (.ite (.ite (.ult (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (.bconst true) (.ult (.var (.succ (.succ (.succ (.succ (.zero)))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))))) (.var .zero) (.ite (.eq (.var (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.word 0x0#64)) (.var (.succ (.zero))) (cold2IR f KI T (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_a))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_x))))))))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.zero)))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.zero))))))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (v_wq))))))))))))))))))

theorem coldIR_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_wq : Var Γ .u32) (ρ : Env Γ) :
    (coldIR f KI T v_a v_x v_wq).evalP rwPool ρ = coldT f K T (ρ.get v_a) (ρ.get v_x) (ρ.get v_wq) := by
  unfold coldIR coldT
  refine letF (by rfl) fun one => ?_
  refine letF (by rfl) fun c => ?_
  refine letF (by rfl) fun ua => ?_
  refine letF (by rfl) fun ub => ?_
  refine letF (by rfl) fun u => ?_
  refine letF (by rfl) fun v => ?_
  refine letF (by rfl) fun inf => ?_
  refine letF (by rfl) fun big => ?_
  refine letF (by rfl) fun bad => ?_
  refine letF (by rfl) fun q0 => ?_
  refine letF (by rfl) fun q1 => ?_
  refine letF (by rfl) fun bg => ?_
  simp only [Exp.evalP, cold2IR_eval he, Env.get]

def coldC (f : Bool) (KI : Ker64IR) (T : Tabs) (a x : Var Γ .f64) (wq : Var Γ .u32) : Exp Γ .f64 :=
  .note (.rem "\nA tiny or huge argument, a zero, a negative argument, an infinity, NaN.") <|
  .call (ps := [.f64, .f64, .u32]) (params := ["a", "x", "wq"]) (Beta.F64.nmB f "gammainc_cold") .cold
    (coldIR f KI T (.succ (.succ .zero)) (.succ .zero) .zero) (.tcons (.var a) (.tcons (.var x) (.tcons (.var wq) .tnil)))

theorem coldC_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (a x : Var Γ .f64) (wq : Var Γ .u32) (ρ : Env Γ) :
    (coldC f KI T a x wq).evalP rwPool ρ = coldT f K T (ρ.get a) (ρ.get x) (ρ.get wq) :=
  coldIR_eval he _ _ _ _

/-- `pqF`. -/
def pqT (f : Bool) (K : Ker64) (T : Tabs) (a : Binary64) (x : Binary64) (wq : BitVec 32) : Binary64 :=
  bnd (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) fun ua =>
  bnd (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) fun ub =>
  bnd (0x0#64) fun of0 =>
  bnd (if (decide ((ua - (0x2330000000000000#64)).toNat < (0x3be0000000000001#64).toNat)) = true then (decide ((ub - (0x2330000000000000#64)).toNat < (0x3be0000000000001#64).toNat)) else false) fun ok =>
  (if ok = true then (coreT f K T a x x of0 wq) else (coldT f K T a x wq))

@[inherit_doc pqT]
def pqIR (f : Bool) (KI : Ker64IR) (T : Tabs) (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_wq : Var Γ .u32) : Exp Γ .f64 :=
  .let_ "ua" ((.bits64 (.var v_a))) <|
  .let_ "ub" ((.bits64 (.var (.succ (v_x))))) <|
  .let_ "of0" ((.word 0x0#64)) <|
  .note (.rem "Both arguments in [2^-460, 2^498].") <|
  .let_ "ok" ((.ite (.ult (.isub (.var (.succ (.succ (.zero)))) (.word 0x2330000000000000#64)) (.word 0x3be0000000000001#64)) (.ult (.isub (.var (.succ (.zero))) (.word 0x2330000000000000#64)) (.word 0x3be0000000000001#64)) (.bconst false))) <|
  (.ite (.expect (.var .zero) true) (coreC f KI T (.succ (.succ (.succ (.succ (v_a))))) (.succ (.succ (.succ (.succ (v_x))))) (.succ (.succ (.succ (.succ (v_x))))) (.succ (.zero)) (.succ (.succ (.succ (.succ (v_wq)))))) (coldC f KI T (.succ (.succ (.succ (.succ (v_a))))) (.succ (.succ (.succ (.succ (v_x))))) (.succ (.succ (.succ (.succ (v_wq)))))))

theorem pqIR_eval {f : Bool} {KI : Ker64IR} {K : Ker64} (he : Ker64IR.Eval KI K) {T : Tabs} (v_a : Var Γ .f64) (v_x : Var Γ .f64) (v_wq : Var Γ .u32) (ρ : Env Γ) :
    (pqIR f KI T v_a v_x v_wq).evalP rwPool ρ = pqT f K T (ρ.get v_a) (ρ.get v_x) (ρ.get v_wq) := by
  unfold pqIR pqT
  refine letF (by rfl) fun ua => ?_
  refine letF (by rfl) fun ub => ?_
  refine letF (by rfl) fun of0 => ?_
  refine noteF ?_
  refine letF (by rfl) fun ok => ?_
  simp only [Exp.evalP, coreC_eval he, coldC_eval he, Env.get]

end Mathri.Special.GammaInc.F64
