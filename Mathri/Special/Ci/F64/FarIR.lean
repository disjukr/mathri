/-
`Ci(a)` for `8 ≤ a < 2^59` as a program (`farIR`): the reduction (`Mathri.Special.Ci.F64.redF`), the pairs of `sin a` and `cos a` from
the same table (`nfCRKP`), and `cfarF`; and its error (`ciFar_spec`).
-/
module

public import Mathri.Special.Ci.F64.Far
public import Mathri.Special.Ci.F64.Red
public import Mathri.Special.Shi.F64.Body
public import Mathri.Sin.F64.CR.NoFma.FastKernelIR
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.Core
import Mathri.Cos.F64.Lower
import Mathri.Cos.F64.Fn

@[expose] public section

namespace Mathri.Special.Ci.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.NoFma Mathri.Sin Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Expint.F64 Mathri.Special.Si.F64
  Mathri.Special.SinInt FloatLib.Floats
open Mathri.Special.Shi.F64 (rowCall rowCall_eval rowUnpack_eval)

/-- `sin(i·π/128 + rh + rl)`, a pair. -/
def kp (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 := nfCRKP Mathri.Sin.F64.TableData.T.ws i rh rl

/-- `Ci(a)`. -/
def ciFar (T : List (BitVec 64)) (b : Bool) (a : Binary64) : Binary64 :=
  let r := redF b a
  let S := kp r.1 r.2.1 r.2.2
  let C := kp (r.1 + 64#32) r.2.1 r.2.2
  cfarF T b S.1 S.2 C.1 C.2 a

/-- **`Ci(a)`, `8 ≤ a ≤ 2^59`**, before its last rounding. -/
theorem ciFar_spec (b : Bool) {T : List (BitVec 64)} (HT : FGIn T) {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 2 ^ 59) :
    Fin64 (ciFar T b a) ∧ ∃ w, val (ciFar T b a) = Formats.BinaryInterchange.Model.roundAt fmt w ∧ |w - ciR (val a)| ≤ 127 / 2 ^ 64 * (1 / val a) := by
  have ax : |val a| = val a := abs_of_pos (by linarith only [h0])
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := redF_ok b fa (le_trans (by norm_num) h0)
  have hk : NfKerPOK (nfCRKP Mathri.Sin.F64.TableData.T.ws) := nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok
  have l1 := Mathri.Sin.d1_sin_lower (onGrid_val fa) (by rw [ax]; exact le_trans (by norm_num) h0) (Mathri.Sin.abs_val_lt_1024 fa)
  have l2 := Mathri.Cos.d1_cos_lower (onGrid_val fa) (Mathri.Sin.abs_val_lt_1024 fa)
  have hS := hk (X := val a) (r := val a - K * Real.pi / 128) k1 k2 k3 k5 k6 k7 (by congr 1; ring) k4 k8 l1
  have hC := hk (X := val a + Real.pi / 2) (r := val a - K * Real.pi / 128) (Mathri.Cos.idx_add64 k1) k2 k3 k5 k6 k7
    (by congr 1; push_cast; ring) k4 k8 (by rwa [Real.sin_add_pi_div_two])
  rw [Real.sin_add_pi_div_two] at hC
  exact cfar_spec b HT fa h0 h1 hS hC

/-! ## The program -/

/-- `mad`. -/
def madIR {Γ : List Ty} (b : Bool) (x y z : Exp Γ .f64) : Exp Γ .f64 := if b then .fma64 x y z else .add64 (.mul64 x y) z

/-- `kp`, a call. -/
def kpCall {Γ : List Ty} (i : Exp Γ .u32) (rh rl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_nf_pair" .hot (nfCRKPIR Mathri.Sin.F64.TableData.T.ws (Γ := []))
    (.tcons i (.tcons rh (.tcons rl .tnil)))

theorem kpCall_eval {Γ : List Ty} (i : Exp Γ .u32) (rh rl : Exp Γ .f64) (ρ : Env Γ) :
    (kpCall i rh rl).evalP rwPool ρ = ((kp (i.evalP rwPool ρ) (rh.evalP rwPool ρ) (rl.evalP rwPool ρ)).1,
      (kp (i.evalP rwPool ρ) (rh.evalP rwPool ρ) (rl.evalP rwPool ρ)).2, ()) := nfCRKPIR_eval _ _ _ _ .nil

/-- `redF`, a call. -/
def redCall {Γ : List Ty} (b : Bool) (a : Exp Γ .f64) : Exp Γ (.tup [.u32, .f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) (nm b "ci_red") .hot
    (.let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <| redIR b) (.tcons a .tnil)

theorem redCall_eval {Γ : List Ty} (b : Bool) (a : Exp Γ .f64) (ρ : Env Γ) :
    (redCall b a).evalP rwPool ρ = ((redF b (a.evalP rwPool ρ)).1, (redF b (a.evalP rwPool ρ)).2.1, (redF b (a.evalP rwPool ρ)).2.2, ()) :=
  redIR_eval b _

/-- `cfarF`, on `[c, C, s, S, rl, rh, i, a, …]`. -/
def cfarIR (T : List (BitVec 64)) (b : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: Γ) .f64 :=
  .note (.rem "a*f(a) = F + f and a*g(a) = G + g from the rows nearest to u = 1/a.") <|
  .let_ "u" (.div64 (.f64 wOne) (v# 7)) <|
  .unpack (names := ["F", "f"]) (rowCall "ci" b T (v# 0) (rowIdxIR (.f64 wM7) (.word 80#32) (v# 0))) <|
  .unpack (names := ["G", "g"]) (rowCall "ci" b T (v# 2) (rowIdxIR (.f64 wM7) (.word 97#32) (v# 2))) <|
  -- [g, G, f, F, u, c, C, s, S, rl, rh, i, a]
  .let_ "X" (.add64 (v# 8) (v# 7)) <|
  .let_ "Y" (.add64 (v# 7) (v# 6)) <|
  .let_ "N" (.neg64 (v# 3)) <|
  .note (.rem "The leading products and their exact sum H + E.") <|
  .let_ "P" (.mul64 (v# 6) (v# 11)) <|
  .let_ "Q" (.mul64 (v# 1) (v# 10)) <|
  .let_ "H" (.add64 (v# 1) (v# 0)) <|
  .let_ "B" (.sub64 (v# 0) (v# 2)) <|
  .let_ "E0" (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0))) <|
  .let_ "E" (.add64 (v# 0) (.add64 (mulEIR b (v# 11) (v# 16) (v# 4)) (mulEIR b (v# 5) (v# 14) (v# 3)))) <|
  -- [E, E0, B, H, Q, P, N, Y, X, g, G, f, F, u, c, C, s, S, rl, rh, i, a]
  .note (.rem "u + u*e is 1/a to twice the precision; r is what F*sin - G*cos changes from u to 1/a.") <|
  .let_ "au" (.mul64 (v# 21) (v# 13)) <|
  .let_ "e" (if b then .fma64 (.neg64 (v# 22)) (v# 14) (.f64 wOne) else .sub64 (.sub64 (.f64 wOne) (v# 0)) (mulEIR b (v# 22) (v# 14) (v# 0))) <|
  -- [e, au, E, E0, B, H, Q, P, N, Y, X, g, G, f, F, u, c, C, s, S, …]
  .let_ "r" (.mul64 (.mul64 (v# 15) (v# 0)) (madIR b (.f64 wK2) (.mul64 (v# 15) (v# 10)) (.mul64 (.f64 wK1) (v# 9)))) <|
  .note (.rem "All that is small beside H; then (H + l)*(u + u*e).") <|
  .let_ "l" (.add64 (.sub64 (v# 3) (v# 0))
    (.add64 (madIR b (v# 15) (v# 19) (.mul64 (v# 14) (v# 11))) (madIR b (v# 9) (v# 17) (.mul64 (.neg64 (v# 12)) (v# 10))))) <|
  .let_ "k" (madIR b (v# 7) (v# 2) (v# 0)) <|
  if b then .fma64 (v# 8) (v# 18) (.mul64 (v# 18) (v# 0))
  else .let_ "y" (.mul64 (v# 8) (v# 18)) <| .add64 (v# 0) (.add64 (mulEIR b (v# 9) (v# 19) (v# 0)) (.mul64 (v# 19) (v# 1)))

theorem cfarIR_eval (T : List (BitVec 64)) (b : Bool) {Γ : List Ty} (S s C c rh rl a : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (cfarIR T b).evalP rwPool (.cons c (.cons C (.cons s (.cons S (.cons rl (.cons rh (.cons i (.cons a ρ)))))))) = cfarF T b S s C c a := by
  unfold cfarIR
  rw [note_eval, let_eval]
  refine (rowUnpack_eval "ci" b T _ _ _ _ _).trans ?_
  refine (rowUnpack_eval "ci" b T _ _ _ _ _).trans ?_
  cases b
  all_goals
    simp only [Exp.evalP, mulEIR_eval, madIR, Bool.false_eq_true, ite_false, ite_true, Env.get, List.reverseAux]
    rfl

/-- `ciFar`, on `[a, …]`. -/
def farIR (T : List (BitVec 64)) (b : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "a = i*pi/128 + rh + rl; the sine S + s and the cosine C + c, the sine 64 entries on.") <|
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"]) (redCall b (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["S", "s"]) (kpCall (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["C", "c"]) (kpCall (.iadd (v# 4) (.word 64#32)) (v# 3) (v# 2)) (cfarIR T b)

theorem farIR_eval (T : List (BitVec 64)) (b : Bool) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) : (farIR T b).evalP rwPool (.cons a ρ) = ciFar T b a := by
  unfold farIR
  rw [note_eval]
  simp only [Exp.evalP, redCall_eval, kpCall_eval, Env.pushT, List.reverseAux, Env.get]
  exact cfarIR_eval T b _ _ _ _ _ _ _ _ _

end Mathri.Special.Ci.F64
