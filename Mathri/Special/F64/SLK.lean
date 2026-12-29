/-
A straight-line kernel (`Mathri.IR.SL`) whose constants stand for rationals: `cs` holds pairs of a word and its rational,
bound in front of the arguments. `kRun` is its value, `kIR` the program, `kOK` the check of its error, absolute, on
arguments with known bounds, and `kRun_spec` what it means.
-/
module

public import Mathri.IR.SL
public import Mathri.IR.SL.Bound
import Mathri.IR.SL.Sound
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- The value: the arguments `xs`, the latest first. -/
def kRun (ops : List SL.Op) (cs : List (ℕ × ℚ)) (xs : List Binary64) : Binary64 :=
  (SL.run ops (cs.reverse.map (fun c => SL.word c.1) ++ xs)).getD 0 (SL.word 0)

/-- What it stands for. -/
noncomputable def kIdeal (ops : List SL.Op) (cs : List (ℕ × ℚ)) (xs : List Binary64) (Xs : List ℝ) : ℝ :=
  (SL.irun ops (cs.reverse.map (fun c => SL.word c.1) ++ xs) (cs.reverse.map (fun c => (c.2 : ℝ)) ++ Xs)).getD 0 0

variable {Γ : List Ty}

/-- The constants, called `c<i>`, …, in front of `n` variables, and then `b`. -/
def cstsIR {t : Ty} : List (ℕ × ℚ) → ℕ → (n : ℕ) → ((m : ℕ) → Exp (SL.Ctx Γ m) t) → Exp (SL.Ctx Γ n) t
  | [], _, n, b => b n
  | c :: cs, i, n, b => .let_ s!"c{i}" (.f64 c.1) (cstsIR cs (i + 1) (n + 1) b)

private theorem cstsIR_eval {t : Ty} {pool : ℕ → Binary32} {b : (m : ℕ) → Exp (SL.Ctx Γ m) t} {F : List Binary64 → t.denote}
    (hb : ∀ m (ρ : Env (SL.Ctx Γ m)), (b m).evalP pool ρ = F (SL.vals m ρ)) :
    ∀ (cs : List (ℕ × ℚ)) (i n : ℕ) (ρ : Env (SL.Ctx Γ n)),
      (cstsIR cs i n b).evalP pool ρ = F (cs.reverse.map (fun c => SL.word c.1) ++ SL.vals n ρ)
  | [], _, n, ρ => hb n ρ
  | c :: cs, i, n, ρ => by
    refine (cstsIR_eval hb cs (i + 1) (n + 1) (.cons (SL.word c.1) ρ)).trans (congrArg F ?_)
    rw [List.reverse_cons, List.map_append, List.append_assoc]; rfl

/-- The kernel on the `n` variables in front. -/
def kIR (ops : List SL.Op) (cs : List (ℕ × ℚ)) (n : ℕ) : Exp (SL.Ctx Γ n) .f64 :=
  cstsIR cs 0 n fun m => SL.compile ops m (SL.varIR (SL.after ops m) 0)

theorem kIR_eval (ops : List SL.Op) (cs : List (ℕ × ℚ)) (n : ℕ) (pool : ℕ → Binary32) (ρ : Env (SL.Ctx Γ n)) :
    (kIR ops cs n).evalP pool ρ = kRun ops cs (SL.vals n ρ) :=
  cstsIR_eval (t := .f64) (b := fun m => SL.compile ops m (SL.varIR (SL.after ops m) 0)) (F := fun l => (SL.run ops l).getD 0 (SL.word 0)) (fun m ρ => by rw [SL.compile_eval, SL.varIR_run]) cs 0 n ρ

/-- The bounds of a constant: `e` units of `2^-256`. -/
def cstQ (e : ℕ) (c : ℕ × ℚ) : Option SL.AV :=
  match SL.cstE c.1 e, ExecFloat.Binary.toRat? (SL.word c.1) with
  | some a, some q => if |q - c.2| * 2 ^ 256 ≤ e then some a else none
  | _, _ => none

private theorem goods_cstQ {ρ : ℝ} {e : ℕ} : ∀ {cs : List (ℕ × ℚ)} {as : List SL.AV}, cs.mapM (cstQ e) = some as →
    SL.Goods ρ as (cs.map fun c => SL.word c.1) (cs.map fun c => (c.2 : ℝ))
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | c :: cs, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    refine ⟨?_, goods_cstQ has⟩
    unfold cstQ at ha
    split at ha
    · rename_i a' q h1 h2
      split_ifs at ha with h3
      obtain rfl := Option.some.inj ha
      refine SL.cstE_good h1 ?_
      have v : val (SL.word c.1) = q := (of_decodes (by unfold decodes; exact beq_iff_eq.2 h2)).2
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [v, SL.S_eq]; exact this
    · exact absurd ha (by simp)

/-- The arguments are below `1` in absolute value or so: the bounds are absolute. -/
def oneCfg : SL.Cfg := ⟨2 ^ 256, 0⟩

/-- `|z| ≤ m`, `|z - Z| ≤ e` in units of `2^-256`. -/
def absAV (m e : ℕ) : SL.AV := ⟨m, 0, e, 0, 1074⟩

theorem absAV_good {m e : ℕ} {z : Binary64} {Z : ℝ} (f : Fin64 z) (hm : |Z| ≤ m / 2 ^ 256) (he : |val z - Z| ≤ e / 2 ^ 256) :
    (absAV m e).Good 1 z Z := by
  rw [le_div_iff₀ (by positivity)] at hm he
  refine ⟨f, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩ <;> rw [SL.S_eq] <;> simp only [absAV, pow_zero, mul_one]
  · exact hm
  · push_cast; positivity
  · exact he

/-- The check of the error `E·2^-256`. -/
def kOK (ops : List SL.Op) (cs : List (ℕ × ℚ)) (e : ℕ) (as : List SL.AV) (E : ℕ) : Bool :=
  match cs.reverse.mapM (cstQ e) with
  | none => false
  | some bs => match SL.absRun oneCfg ops (bs ++ as) with
    | some (l :: _) => decide (l.p = 0 ∧ l.e ≤ E)
    | _ => false

/-- **The error of the kernel.** -/
theorem kRun_spec {ops : List SL.Op} {cs : List (ℕ × ℚ)} {e E : ℕ} {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ}
    (h : kOK ops cs e as E = true) (g : SL.Goods 1 as xs Xs) :
    Fin64 (kRun ops cs xs) ∧ |val (kRun ops cs xs) - kIdeal ops cs xs Xs| ≤ E / 2 ^ 256 := by
  unfold kOK at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i bs hbs
  split at h
  swap
  · exact absurd h Bool.false_ne_true
  rename_i l rest hrs
  obtain ⟨hp, hE⟩ := of_decide_eq_true h
  have ok : oneCfg.Ok 1 := ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold oneCfg; push_cast; norm_num, .inr (by simp [oneCfg])⟩
  have g' := SL.absRun_last ok (SL.goods_append (goods_cstQ hbs) g) hrs
  refine ⟨g'.1, ?_⟩
  have k := g'.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at k
  rw [le_div_iff₀ (by positivity)]
  exact k.trans (by exact_mod_cast hE)

end Mathri.F64
