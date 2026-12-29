/-
The programs of the parts of the binary64 `j0`, `j1`, `y0`, `y1` and `jincpi` for large arguments, each with its value: the
kernels of `Mathri.IR.SL` as C functions (`slC`), a polynomial (`polIR`), the root (`rootIR`), the product of two pairs
(`mulWIR`) and the pair programs `PE` of the cold path (`peIR`).
-/
module

public import Mathri.Special.F64.PairIv
public import Mathri.Special.BesselI.F64.Root
public import Mathri.Special.BesselJ.F64.FarV
public import Mathri.Special.BesselJ.F32.FarIR
public import Mathri.Special.Beta.F64.Ops
public import Mathri.Special.BesselK.F64.Near
public import Mathri.Special.Expint.F64.Fn

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 Mathri.Special.RiemannZeta
  Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- The binary32 constants of a program. -/
abbrev rw32 : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-- A pair as the value of a tuple. -/
abbrev tP (p : Binary64 × Binary64) : (Ty.tup [.f64, .f64]).denote := (p.1, p.2, ())

section
variable {Γ : List Ty}

theorem let_ev {nm : String} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalP rw32 ρ = b.evalP rw32 (.cons (e.evalP rw32 ρ) ρ) := rfl

theorem note_ev {n : Note} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) : (Exp.note n e).evalP rw32 ρ = e.evalP rw32 ρ := rfl

/-- `unpack` of a pair. -/
theorem unp_ev {t : Ty} (a : Exp Γ (.tup [.f64, .f64])) (B : Exp (.f64 :: .f64 :: Γ) t) (nm : List String) (ρ : Env Γ)
    {p : Binary64 × Binary64} (h : a.evalP rw32 ρ = tP p) :
    (Exp.unpack (ts := [.f64, .f64]) a B nm).evalP rw32 ρ = B.evalP rw32 (.cons p.2 (.cons p.1 ρ)) := by
  show B.evalP rw32 (Env.pushT (a.evalP rw32 ρ) ρ) = _
  rw [h]; rfl

/-- `unpack` of a pair. -/
def unpP {t : Ty} (nm : List String) (a : Exp Γ (.tup [.f64, .f64])) (B : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) a B nm

theorem unpP_ev {t : Ty} (nm : List String) (a : Exp Γ (.tup [.f64, .f64])) (B : Exp (.f64 :: .f64 :: Γ) t) (ρ : Env Γ)
    {p : Binary64 × Binary64} (h : a.evalP rw32 ρ = tP p) : (unpP nm a B).evalP rw32 ρ = B.evalP rw32 (.cons p.2 (.cons p.1 ρ)) := unp_ev a B nm ρ h

/-- A call. -/
theorem call_ev {ps : List Ty} {t : Ty} (n : String) (h : Inline) (e : Exp (ps.reverseAux []) t) (a : Exp Γ (.tup ps)) (p : List String) (ρ : Env Γ) :
    (Exp.call n h e a p).evalP rw32 ρ = e.evalP rw32 (Env.nil.pushT (a.evalP rw32 ρ)) := rfl

/-! ## Kernels of `SL` -/

/-- The values `i` and `j` of a kernel on `n` arguments. -/
def slB (ops : List SL.Op) (n i j : ℕ) : Exp (SL.Ctx [] n) (.tup [.f64, .f64]) :=
  SL.compile ops n (.tcons (SL.varIR _ i) (.tcons (SL.varIR _ j) .tnil))

theorem slB_eval (ops : List SL.Op) (n i j : ℕ) (ρ : Env (SL.Ctx [] n)) :
    (slB ops n i j).evalP rw32 ρ = tP ((SL.run ops (SL.vals n ρ)).getD i (SL.word 0), (SL.run ops (SL.vals n ρ)).getD j (SL.word 0)) := by
  unfold slB
  rw [SL.compile_eval]
  show ((SL.varIR (SL.after ops n) i).evalP rw32 (SL.runEnv ops n ρ), (SL.varIR (SL.after ops n) j).evalP rw32 (SL.runEnv ops n ρ), ()) = _
  rw [SL.varIR_run, SL.varIR_run]

/-- A kernel on six arguments as a C function. -/
def slC (name : String) (ops : List SL.Op) (i j : ℕ) (ps : List String) (a b c d e f : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ps) name .hot (slB ops 6 i j)
    (.tcons a (.tcons b (.tcons c (.tcons d (.tcons e (.tcons f .tnil))))))

theorem slC_eval (name : String) (ops : List SL.Op) (i j : ℕ) (ps : List String) (a b c d e f : Exp Γ .f64) (ρ : Env Γ) :
    (slC name ops i j ps a b c d e f).evalP rw32 ρ =
      tP ((SL.run ops [f.evalP rw32 ρ, e.evalP rw32 ρ, d.evalP rw32 ρ, c.evalP rw32 ρ, b.evalP rw32 ρ, a.evalP rw32 ρ]).getD i (SL.word 0),
        (SL.run ops [f.evalP rw32 ρ, e.evalP rw32 ρ, d.evalP rw32 ρ, c.evalP rw32 ρ, b.evalP rw32 ρ, a.evalP rw32 ρ]).getD j (SL.word 0)) :=
  (call_ev _ _ _ _ _ ρ).trans (slB_eval ops 6 i j _)

/-! ## Polynomials, roots, products -/

/-- A polynomial of at most 8 coefficients in `t`, on `[t, …]`. -/
def estT (b : Bool) (ws : List ℕ) : Exp (.f64 :: Γ) .f64 :=
  .let_ "t2" (.mul64 (v# 0) (v# 0)) <| .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  estIR b (pwX (v# 2) (v# 1) (v# 0)) 3 (ws.map fun w => .f64 w)

theorem estT_eval (b : Bool) (ws : List ℕ) (t : Binary64) (ρ : Env Γ) :
    (estT b ws).evalP rw32 (.cons t ρ) = est .nearest b (pw3 t) 3 (fls ws) := by
  unfold estT
  rw [let_ev, let_ev, ← Exp.evalM_nearest, estIR_evalM, List.map_map]
  congr 1
  funext j; rcases j with _ | _ | j <;> rfl

theorem rsEIR_ev (b : Bool) (x y c : Exp Γ .f64) (ρ : Env Γ) :
    (rsEIR b x y c).evalP rw32 ρ = rsE b (x.evalP rw32 ρ) (y.evalP rw32 ρ) (c.evalP rw32 ρ) := BesselK.F64.rsEIR_eval' b _ x y c ρ

theorem maIR_ev (b : Bool) (x y z : Exp Γ .f64) (ρ : Env Γ) :
    (maIR b x y z).evalP rw32 ρ = ma b (x.evalP rw32 ρ) (y.evalP rw32 ρ) (z.evalP rw32 ρ) := by
  simp only [maIR_evalP]

/-- `ampF`, on `[l, c, y, B]`. -/
def rootB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(c + l)/sqrt(B) as a pair, y = 1/B rounded.") <|
  .let_ "s" (.sqrt64 (v# 3)) <|
  .let_ "r" (.mul64 (v# 0) (v# 3)) <|
  .let_ "q" (.mul64 (v# 3) (v# 0)) <|
  -- [q, r, s, l, c, y, B]
  .let_ "d" (.mul64 (.mul64 (rsEIR b (v# 2) (v# 2) (v# 6)) (v# 1)) (.f64 0x3fe0000000000000)) <|
  .tcons (v# 1) (.tcons (.mul64 (maIR b (.neg64 (v# 1)) (v# 0) (.add64 (rsEIR b (v# 1) (v# 3) (v# 5)) (v# 4))) (v# 2)) .tnil)

def rootIR (b : Bool) (B y c l : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["B", "y", "c", "l"]) (nm b "bessel_root") .hot (rootB b)
    (.tcons B (.tcons y (.tcons c (.tcons l .tnil))))

theorem rootIR_eval (b : Bool) (B y c l : Exp Γ .f64) (ρ : Env Γ) :
    (rootIR b B y c l).evalP rw32 ρ = tP (ampF b (B.evalP rw32 ρ) (y.evalP rw32 ρ) (c.evalP rw32 ρ) (l.evalP rw32 ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  show (rootB b).evalP rw32 (.cons (l.evalP rw32 ρ) (.cons (c.evalP rw32 ρ) (.cons (y.evalP rw32 ρ) (.cons (B.evalP rw32 ρ) .nil)))) = _
  simp only [rootB, ampF, rootP, Exp.evalP, rsEIR_ev, maIR_ev, Env.get]

/-- `farV`, on `[k, h, l, p]`. -/
def farVB (b : Bool) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "(p + l)*(h + k), rounded once but for a small error.") <|
  .let_ "v" (.mul64 (v# 3) (v# 1)) <|
  .add64 (v# 0) (.add64 (mulEIR b (v# 4) (v# 2) (v# 0)) (maIR b (v# 4) (v# 1) (.mul64 (v# 3) (.add64 (v# 2) (v# 1)))))

def farVC (b : Bool) (p l h k : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["p", "l", "h", "k"]) (nm b "bessel_prod") .hot (farVB b)
    (.tcons p (.tcons l (.tcons h (.tcons k .tnil))))

theorem farVC_eval (b : Bool) (p l h k : Exp Γ .f64) (ρ : Env Γ) :
    (farVC b p l h k).evalP rw32 ρ = farV b (p.evalP rw32 ρ, l.evalP rw32 ρ) (h.evalP rw32 ρ, k.evalP rw32 ρ) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  show (farVB b).evalP rw32 (.cons (k.evalP rw32 ρ) (.cons (h.evalP rw32 ρ) (.cons (l.evalP rw32 ρ) (.cons (p.evalP rw32 ρ) .nil)))) = _
  simp only [farVB, farV, mulW, Exp.evalP, mulEIR_eval, maIR_ev, Env.get]

/-! ## Pair programs -/

/-- `pmul`, on `[d, c, b, a]`. -/
def pmulB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "p" (.mul64 (v# 3) (v# 1)) <|
  .tcons (v# 0) (.tcons (.add64 (mulEIR b (v# 4) (v# 2) (v# 0)) (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2)))) .tnil)

def pmulC (b : Bool) (x x' y y' : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl"]) (nm b "bessel_dd_mul") .hot (pmulB b)
    (.tcons x (.tcons x' (.tcons y (.tcons y' .tnil))))

theorem pmulC_eval (b : Bool) (x x' y y' : Exp Γ .f64) (ρ : Env Γ) :
    (pmulC b x x' y y').evalP rw32 ρ = tP (pmul b (x.evalP rw32 ρ, x'.evalP rw32 ρ) (y.evalP rw32 ρ, y'.evalP rw32 ρ)) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  show (pmulB b).evalP rw32 (.cons (y'.evalP rw32 ρ) (.cons (y.evalP rw32 ρ) (.cons (x'.evalP rw32 ρ) (.cons (x.evalP rw32 ρ) .nil)))) = _
  simp only [pmulB, pmul, Exp.evalP, mulEIR_eval, Env.get]

/-- `padd`, on `[d, c, b, a]`. -/
def paddB : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "s" (.add64 (v# 3) (v# 1)) <| .let_ "v" (.sub64 (v# 0) (v# 4)) <|
  .tcons (v# 1) (.tcons (.add64 (.add64 (.sub64 (v# 5) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 3) (v# 0))) (.add64 (v# 4) (v# 2))) .tnil)

def paddC (x x' y y' : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl"]) "bessel_dd_add" .hot paddB
    (.tcons x (.tcons x' (.tcons y (.tcons y' .tnil))))

theorem paddC_eval (x x' y y' : Exp Γ .f64) (ρ : Env Γ) :
    (paddC x x' y y').evalP rw32 ρ = tP (padd (x.evalP rw32 ρ, x'.evalP rw32 ρ) (y.evalP rw32 ρ, y'.evalP rw32 ρ)) := rfl

/-- The variable bound as the `l`-th, counted from 0. -/
def lvX (m l : ℕ) : Exp (SL.Ctx Γ m) .f64 := SL.varIR m (m - 1 - l)

/-- The values of the variables, the first bound first. -/
def lvs (m : ℕ) (ρ : Env (SL.Ctx Γ m)) : List Binary64 := (SL.vals m ρ).reverse

private theorem vals_len : ∀ (m : ℕ) (ρ : Env (SL.Ctx Γ m)), (SL.vals m ρ).length = m
  | 0, _ => rfl
  | m + 1, .cons x ρ => by rw [SL.vals, List.length_cons, vals_len m ρ]

theorem lvs_len (m : ℕ) (ρ : Env (SL.Ctx Γ m)) : (lvs m ρ).length = m := by rw [lvs, List.length_reverse, vals_len]

theorem lvX_eval {m l : ℕ} (h : l < m) (ρ : Env (SL.Ctx Γ m)) : (lvX m l).evalP rw32 ρ = (lvs m ρ).getD l (SL.word 0) := by
  have e : (lvX m l).evalP rw32 ρ = (SL.vals m ρ).getD (m - 1 - l) (SL.word 0) := SL.varIR_run rw32 [] m (m - 1 - l) ρ
  rw [e, lvs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [vals_len]; exact h), vals_len]

/-- `p` on the pairs `env` (the places of their parts) bound in `m` variables, and then `k` at the place of its value. -/
def peIR {t : Ty} (b : Bool) : PE → (m : ℕ) → List (ℕ × ℕ) → ((m' : ℕ) → ℕ × ℕ → Exp (SL.Ctx Γ m') t) → Exp (SL.Ctx Γ m) t
  | .v i, m, env, k => match env[i]? with
    | some e => k m e
    | none => .let_ "z" (.f64 0) (k (m + 1) (m, m))
  | .c h l, m, _, k => .let_ "ch" (.f64 h) (.let_ "cl" (.f64 l) (k (m + 2) (m, m + 1)))
  | .mul p q, m, env, k => peIR b p m env fun m₁ x => peIR b q m₁ env fun m₂ y =>
      .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pmulC b (lvX m₂ x.1) (lvX m₂ x.2) (lvX m₂ y.1) (lvX m₂ y.2)) (k (m₂ + 2) (m₂, m₂ + 1))
  | .add p q, m, env, k => peIR b p m env fun m₁ x => peIR b q m₁ env fun m₂ y =>
      .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (paddC (lvX m₂ x.1) (lvX m₂ x.2) (lvX m₂ y.1) (lvX m₂ y.2)) (k (m₂ + 2) (m₂, m₂ + 1))
  | .lt p q, m, env, k => peIR b p m env fun m₁ x => peIR b q m₁ (x :: env) k

/-- The pair at the place `e`. -/
def atP (l : List Binary64) (e : ℕ × ℕ) : Binary64 × Binary64 := (l.getD e.1 (SL.word 0), l.getD e.2 (SL.word 0))

theorem atP_ext {l l' : List Binary64} (h : l <+: l') {e : ℕ × ℕ} (h1 : e.1 < l.length) (h2 : e.2 < l.length) : atP l' e = atP l e := by
  obtain ⟨r, rfl⟩ := h
  unfold atP
  rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2]

theorem lvs_cons (m : ℕ) (x : Binary64) (ρ : Env (SL.Ctx Γ m)) : lvs (m + 1) (.cons x ρ) = lvs m ρ ++ [x] := by
  unfold lvs; rw [SL.vals, List.reverse_cons]

/-- Two variables more. -/
private def push2 (m : ℕ) (r : Binary64 × Binary64) (ρ : Env (SL.Ctx Γ m)) : Env (SL.Ctx Γ (m + 2)) := .cons r.2 (.cons r.1 ρ)

private theorem lvs2 (m : ℕ) (r : Binary64 × Binary64) (ρ : Env (SL.Ctx Γ m)) : lvs (m + 2) (push2 m r ρ) = lvs m ρ ++ [r.1, r.2] := by
  show (r.2 :: r.1 :: SL.vals m ρ).reverse = _
  rw [List.reverse_cons, List.reverse_cons, List.append_assoc]; rfl

private theorem at2 (m : ℕ) (r : Binary64 × Binary64) (ρ : Env (SL.Ctx Γ m)) : atP (lvs (m + 2) (push2 m r ρ)) (m, m + 1) = r := by
  rw [lvs2]
  refine Prod.ext ?_ ?_
  · show (lvs m ρ ++ [r.1, r.2]).getD m _ = _
    rw [List.getD_append_right _ _ _ _ (lvs_len m ρ).le, lvs_len, Nat.sub_self]; rfl
  · show (lvs m ρ ++ [r.1, r.2]).getD (m + 1) _ = _
    rw [List.getD_append_right _ _ _ _ (by rw [lvs_len]; omega), lvs_len, Nat.add_sub_cancel_left]; rfl

theorem peIR_eval {t : Ty} (b : Bool) : ∀ (p : PE) (m : ℕ) (env : List (ℕ × ℕ)) (k : (m' : ℕ) → ℕ × ℕ → Exp (SL.Ctx Γ m') t)
    (ρ : Env (SL.Ctx Γ m)) (F : t.denote), (∀ e ∈ env, e.1 < m ∧ e.2 < m) →
    (∀ (m' : ℕ) (ρ' : Env (SL.Ctx Γ m')) (e : ℕ × ℕ), lvs m ρ <+: lvs m' ρ' → e.1 < m' → e.2 < m' →
      atP (lvs m' ρ') e = p.run b (env.map (atP (lvs m ρ))) → (k m' e).evalP rw32 ρ' = F) →
    (peIR b p m env k).evalP rw32 ρ = F := by
  intro p
  induction p with
  | v i =>
    intro m env k ρ F he hk
    unfold peIR
    split
    · rename_i e h
      have := he e (List.mem_of_getElem? h)
      refine hk m ρ e (List.prefix_refl _) this.1 this.2 ?_
      rw [PE.run, List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl
    · rename_i h
      refine hk (m + 1) (.cons (SL.word 0) ρ) (m, m) ⟨_, (lvs_cons m _ ρ).symm⟩ (Nat.lt_succ_self m) (Nat.lt_succ_self m) ?_
      rw [PE.run, List.getD_eq_getElem?_getD, List.getElem?_map, h, lvs_cons]
      have : (lvs m ρ ++ [SL.word 0]).getD m (SL.word 0) = SL.word 0 := by
        rw [List.getD_append_right _ _ _ _ (lvs_len m ρ).le, lvs_len, Nat.sub_self]; rfl
      exact Prod.ext this this
  | c h l =>
    intro m env k ρ F he hk
    rw [peIR]
    exact hk (m + 2) (push2 m (SL.word h, SL.word l) ρ) (m, m + 1) ⟨_, (lvs2 m _ ρ).symm⟩ (by show m < m + 2; omega) (by show m + 1 < m + 2; omega) (at2 m _ ρ)
  | mul p q ip iq =>
    intro m env k ρ F he hk
    rw [peIR]
    refine ip m env _ ρ F he fun m₁ ρ₁ x h1 a1 a2 ex => ?_
    have l1 := h1.length_le
    rw [lvs_len, lvs_len] at l1
    refine iq m₁ env _ ρ₁ F (fun e h => ⟨(he e h).1.trans_le l1, (he e h).2.trans_le l1⟩) fun m₂ ρ₂ y h2 b1 b2 ey => ?_
    have l2 := h2.length_le
    rw [lvs_len, lvs_len] at l2
    have em : env.map (atP (lvs m₁ ρ₁)) = env.map (atP (lvs m ρ)) :=
      List.map_congr_left fun e h => atP_ext h1 (by rw [lvs_len]; exact (he e h).1) (by rw [lvs_len]; exact (he e h).2)
    have ex2 := (atP_ext h2 (e := x) (by rw [lvs_len]; exact a1) (by rw [lvs_len]; exact a2)).trans ex
    refine (unp_ev (t := t) _ (k (m₂ + 2) (m₂, m₂ + 1)) _ ρ₂ (pmulC_eval b _ _ _ _ ρ₂)).trans ?_
    rw [lvX_eval (a1.trans_le l2), lvX_eval (a2.trans_le l2), lvX_eval b1, lvX_eval b2]
    rw [em] at ey
    show (k (m₂ + 2) (m₂, m₂ + 1)).evalP rw32 (.cons (pmul b (atP (lvs m₂ ρ₂) x) (atP (lvs m₂ ρ₂) y)).2 (.cons (pmul b (atP (lvs m₂ ρ₂) x) (atP (lvs m₂ ρ₂) y)).1 ρ₂)) = F
    rw [ex2, ey]
    exact hk (m₂ + 2) (push2 m₂ _ ρ₂) (m₂, m₂ + 1) ((h1.trans h2).trans ⟨_, (lvs2 m₂ _ ρ₂).symm⟩) (by show m₂ < m₂ + 2; omega) (by show m₂ + 1 < m₂ + 2; omega) (at2 m₂ _ ρ₂)
  | add p q ip iq =>
    intro m env k ρ F he hk
    rw [peIR]
    refine ip m env _ ρ F he fun m₁ ρ₁ x h1 a1 a2 ex => ?_
    have l1 := h1.length_le
    rw [lvs_len, lvs_len] at l1
    refine iq m₁ env _ ρ₁ F (fun e h => ⟨(he e h).1.trans_le l1, (he e h).2.trans_le l1⟩) fun m₂ ρ₂ y h2 b1 b2 ey => ?_
    have l2 := h2.length_le
    rw [lvs_len, lvs_len] at l2
    have em : env.map (atP (lvs m₁ ρ₁)) = env.map (atP (lvs m ρ)) :=
      List.map_congr_left fun e h => atP_ext h1 (by rw [lvs_len]; exact (he e h).1) (by rw [lvs_len]; exact (he e h).2)
    have ex2 := (atP_ext h2 (e := x) (by rw [lvs_len]; exact a1) (by rw [lvs_len]; exact a2)).trans ex
    refine (unp_ev (t := t) _ (k (m₂ + 2) (m₂, m₂ + 1)) _ ρ₂ (paddC_eval _ _ _ _ ρ₂)).trans ?_
    rw [lvX_eval (a1.trans_le l2), lvX_eval (a2.trans_le l2), lvX_eval b1, lvX_eval b2]
    rw [em] at ey
    show (k (m₂ + 2) (m₂, m₂ + 1)).evalP rw32 (.cons (padd (atP (lvs m₂ ρ₂) x) (atP (lvs m₂ ρ₂) y)).2 (.cons (padd (atP (lvs m₂ ρ₂) x) (atP (lvs m₂ ρ₂) y)).1 ρ₂)) = F
    rw [ex2, ey]
    exact hk (m₂ + 2) (push2 m₂ _ ρ₂) (m₂, m₂ + 1) ((h1.trans h2).trans ⟨_, (lvs2 m₂ _ ρ₂).symm⟩) (by show m₂ < m₂ + 2; omega) (by show m₂ + 1 < m₂ + 2; omega) (at2 m₂ _ ρ₂)
  | lt p q ip iq =>
    intro m env k ρ F he hk
    rw [peIR]
    refine ip m env _ ρ F he fun m₁ ρ₁ x h1 a1 a2 ex => ?_
    have l1 := h1.length_le
    rw [lvs_len, lvs_len] at l1
    refine iq m₁ (x :: env) k ρ₁ F (fun e h => ?_) fun m₂ ρ₂ y h2 b1 b2 ey => hk m₂ ρ₂ y (h1.trans h2) b1 b2 ?_
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a1, a2⟩
      · exact ⟨(he e h).1.trans_le l1, (he e h).2.trans_le l1⟩
    · have em : env.map (atP (lvs m₁ ρ₁)) = env.map (atP (lvs m ρ)) :=
        List.map_congr_left fun e h => atP_ext h1 (by rw [lvs_len]; exact (he e h).1) (by rw [lvs_len]; exact (he e h).2)
      rw [ey, List.map_cons, em, ex, PE.run]

end

end Mathri.Special.BesselJ.F64
