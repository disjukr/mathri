/-
Calls on numbers in limbs that pass 64-bit words.

A C function that takes and returns numbers as 32-bit limbs has twice the parameters it needs, and
its callers unpack a struct of them. `gCallW` packs the arguments, calls the C function, whose body
unpacks them, runs `g` on the limbs and packs the result, and unpacks that. `g` is proved on limbs
as ever (`gCallW_spec`).
-/
module

public import Mathri.IR.LinWords

@[expose] public section

namespace Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000

/-! ## Several numbers -/

/-- The numbers `xs` are in limbs, their limbs and values `ps`. -/
def LVs (vs : List (BitVec 64)) : List (List ℕ) → List (ℕ × ℕ) → Prop
  | [], [] => True
  | x :: xs, p :: ps => LV vs x p.1 p.2 ∧ LVs vs xs ps
  | _, _ => False

/-- The numbers `xs` are in the words of so many limbs, their limbs and values `ps`. -/
private def WVs (vs : List (BitVec 64)) : List (List ℕ) → List (ℕ × ℕ) → Prop
  | [], [] => True
  | x :: xs, p :: ps => (x.length = (p.1 + 1) / 2 ∧ p.2 < 2 ^ (32 * p.1) ∧ WV vs x p.2) ∧ WVs vs xs ps
  | _, _ => False

theorem LVs.mono {a b : List (BitVec 64)} (e : Ext a b) : ∀ {xs : List (List ℕ)} {ps : List (ℕ × ℕ)},
    LVs a xs ps → LVs b xs ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1.mono e, h.2.mono e⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem WVs.mono {a b : List (BitVec 64)} (e : Ext a b) :
    ∀ {xs : List (List ℕ)} {ps : List (ℕ × ℕ)}, WVs a xs ps → WVs b xs ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.mono e⟩, h.2.mono e⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Numbers in limbs as numbers in words. -/
def packs : List (List ℕ) → Gen (List (List ℕ))
  | [] => pure []
  | x :: xs => do
      let w ← packW x
      let r ← packs xs
      return w :: r

/-- Numbers in words as numbers in limbs, `ns` of them. -/
def unpacks (mask : ℕ) : List ℕ → List (List ℕ) → Gen (List (List ℕ))
  | n :: ns, w :: ws => do
      let x ← unpackW mask n w
      let r ← unpacks mask ns ws
      return x :: r
  | _, _ => pure []

private theorem packW_length : ∀ (a : List ℕ) (n : ℕ), (packW a n).2.length = (a.length + 1) / 2
  | [], _ => by unfold packW; rfl
  | [x], _ => by
      show [x].length = _
      simp
  | x :: y :: a, n => by
      have h : (packW (x :: y :: a) n).2.length = (packW a (n + 2)).2.length + 1 := rfl
      rw [h, packW_length a]; simp only [List.length_cons]; omega

private theorem packW_len (ρ₀ : Env Γ₀) (a : List ℕ) :
    Spec ρ₀ (packW a) (fun vs => Limbs vs a) (fun r vs => r.length = (a.length + 1) / 2 ∧ WV vs r (lval vs a)) := by
  intro vs h
  obtain ⟨ws, h1, h2⟩ := packW_spec ρ₀ a vs h
  exact ⟨ws, h1, packW_length a _, h2⟩

private theorem packs_spec (ρ₀ : Env Γ₀) : ∀ (xs : List (List ℕ)) (ps : List (ℕ × ℕ)),
    Spec ρ₀ (packs xs) (fun vs => LVs vs xs ps) (fun r vs => WVs vs r ps)
  | [], [] => by unfold packs; exact Spec.pure fun _ _ => trivial
  | [], _ :: _ => by unfold packs; exact Spec.pure fun _ h => h.elim
  | _ :: _, [] => fun _ h => h.elim
  | x :: xs, (n, v) :: ps => by
      unfold packs
      refine Spec.start fun vs0 ⟨hx, hxs⟩ => ?_
      refine Spec.gen_step (packW_len ρ₀ x) (fun vs hv => Limbs.mono hx.1 hv) fun w vs1 e1 ⟨hl, hw⟩ => ?_
      refine Spec.gen_step (packs_spec ρ₀ xs ps) (fun vs hv => hxs.mono (e1.trans hv)) fun r vs2 e2 hr => ?_
      refine Spec.ret fun vs hv => ⟨⟨by rw [hl, hx.2.1], hx.lt, ?_⟩, hr.mono hv⟩
      have h := (hx.mono e1).2.2
      rw [h] at hw
      exact hw.mono (e2.trans hv)

private theorem unpacks_spec (ρ₀ : Env Γ₀) {mask : ℕ} : ∀ (ps : List (ℕ × ℕ)) (ws : List (List ℕ)),
    Spec ρ₀ (unpacks mask (ps.map (·.1)) ws) (fun vs => Has vs mask 0xffffffff ∧ WVs vs ws ps)
      (fun r vs => LVs vs r ps)
  | [], [] => by unfold unpacks; exact Spec.pure fun _ _ => trivial
  | [], _ :: _ => by unfold unpacks; exact Spec.pure fun _ h => h.2.elim
  | _ :: _, [] => fun _ h => h.2.elim
  | (n, v) :: ps, w :: ws => by
      simp only [List.map_cons]
      unfold unpacks
      refine Spec.start fun vs0 ⟨hm, ⟨_, hlt, hw⟩, hws⟩ => ?_
      refine Spec.gen_step (unpackW_spec ρ₀ (mask := mask) n w v) (fun vs hv => ⟨hm.mono hv, hw.mono hv⟩)
        fun x vs1 e1 hx => ?_
      refine Spec.gen_step (unpacks_spec ρ₀ ps ws)
        (fun vs hv => ⟨hm.mono (e1.trans hv), hws.mono (e1.trans hv)⟩) fun r vs2 e2 hr => ?_
      exact Spec.ret fun vs hv => ⟨(hx.mono (e2.trans hv)).eq (Nat.mod_eq_of_lt hlt), hr.mono hv⟩

/-! ## The call -/

/-- The words of the parameters: numbers of `ns` limbs one after the other, from the word `s` on. -/
def argsW : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | s, n :: ns => List.range' s ((n + 1) / 2) :: argsW (s + (n + 1) / 2) ns

private theorem WVs.args {vs : List (BitVec 64)} : ∀ {ws : List (List ℕ)} {ps : List (ℕ × ℕ)} (a : List ℕ),
    WVs vs ws ps → WVs ((a ++ ws.flatten).map (vs.getD · 0)) (argsW a.length (ps.map (·.1))) ps
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | w :: ws, (n, v) :: ps, a, ⟨⟨hl, hlt, hw⟩, h⟩ => by
      simp only [List.map_cons, argsW, List.flatten_cons]
      refine ⟨⟨by simp, hlt, ?_⟩, ?_⟩
      · refine wv_args (by simp [← hl]) ?_
        rw [List.drop_left, ← show w.length = (n + 1) / 2 from hl, List.take_left]
        exact hw
      · have := WVs.args (a ++ w) h
        rw [List.length_append, show w.length = (n + 1) / 2 from hl, List.append_assoc] at this
        exact this

private theorem WVs.mem {vs : List (BitVec 64)} : ∀ {ws : List (List ℕ)} {ps : List (ℕ × ℕ)},
    WVs vs ws ps → ∀ i ∈ ws.flatten, i < vs.length
  | [], _, _, i, hi => by simp at hi
  | _ :: _, [], h, _, _ => h.elim
  | w :: ws, _ :: ps, h, i, hi => by
      rcases List.mem_append.1 (List.flatten_cons ▸ hi) with h1 | h1
      · exact h.1.2.2.1 i h1
      · exact h.2.mem i h1

private theorem WVs.length {vs : List (BitVec 64)} : ∀ {ws : List (List ℕ)} {ps : List (ℕ × ℕ)},
    WVs vs ws ps → ws.flatten.length = ((ps.map (·.1)).map fun n => (n + 1) / 2).sum
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | w :: ws, p :: ps, h => by simp [h.1.1, h.2.length]

/-- What the C function of `gCallW` does: unpack, `g`, pack. -/
def bodyW (ns : List ℕ) (g : List (List ℕ) → Gen (List ℕ)) : Gen (List ℕ) := do
  let mask ← Gen.emit (.const 0xffffffff)
  let xs ← unpacks mask ns (argsW 0 ns)
  let r ← g xs
  packW r

private theorem bodyW_spec {ps : List (ℕ × ℕ)} {g : List (List ℕ) → Gen (List ℕ)} {m v : ℕ}
    (hg : ∀ xs, Spec (Γ₀ := []) .nil (g xs) (fun vs => LVs vs xs ps) (fun r vs => LV vs r m v)) :
    Spec (Γ₀ := []) .nil (bodyW (ps.map (·.1)) g) (fun vs => WVs vs (argsW 0 (ps.map (·.1))) ps)
      (fun r vs => WV vs r v ∧ v < 2 ^ (32 * m)) := by
  unfold bodyW
  refine Spec.start fun vs0 h => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hm => ?_
  refine Spec.gen_step (unpacks_spec _ ps _) (fun vs hv => ⟨hm.mono hv, h.mono (e1.trans hv)⟩)
    fun xs vs2 e2 hx => ?_
  refine Spec.gen_step (hg xs) (fun vs hv => hx.mono hv) fun r vs3 e3 hr => ?_
  refine Spec.last (packW_spec _ r) (fun vs hv => Limbs.mono hr.1 hv) fun o vs hv ho => ?_
  rw [(hr.mono hv).2.2] at ho
  exact ⟨ho, hr.lt⟩

/-- The names of the words of a number of `n` limbs called `s`: `s` alone, or `s0`, `s1`, … -/
def wordNames (s : String) (n : ℕ) : List String :=
  if n ≤ 2 then [s] else (List.range ((n + 1) / 2)).map fun i => s!"{s}{i}"

/-- `g` on numbers in limbs by a call of the C function `name`, which takes and returns 64-bit words:
the parameters are numbers of the names and limbs `ps`, the result has `m` limbs. -/
def gCallW (name : String) (hint : Inline) (ps : List (String × ℕ)) (m : ℕ)
    (g : List (List ℕ) → Gen (List ℕ)) (args : List (List ℕ)) : Gen (List ℕ) := do
  let ws ← packs args
  let r ← Gen.call name hint ((ps.map (·.2)).map fun n => (n + 1) / 2).sum (bodyW (ps.map (·.2)) g)
    ws.flatten (ps.flatMap fun p => wordNames p.1 p.2)
  let mask ← Gen.emit (.const 0xffffffff)
  unpackW mask m r

/-- **A call on numbers in limbs**: what `g` computes from them on its own, the call does. -/
theorem gCallW_spec (ρ₀ : Env Γ₀) {name : String} {hint : Inline} {ps : List (String × ℕ)} {m v : ℕ}
    {g : List (List ℕ) → Gen (List ℕ)} (vals : List (ℕ × ℕ)) (hp : ps.map (·.2) = vals.map (·.1))
    (hg : ∀ xs, Spec (Γ₀ := []) .nil (g xs) (fun vs => LVs vs xs vals) (fun r vs => LV vs r m v))
    (args : List (List ℕ)) :
    Spec ρ₀ (gCallW name hint ps m g args) (fun vs => LVs vs args vals) (fun r vs => LV vs r m v) := by
  unfold gCallW
  rw [hp]
  refine Spec.start fun vs0 h => ?_
  refine Spec.gen_step (packs_spec ρ₀ args vals) (fun vs hv => h.mono hv) fun ws vs1 e1 hw => ?_
  refine Spec.gen_step (Spec.call (bodyW_spec hg) hw.length)
    (fun vs hv => ⟨(hw.mono hv).mem, by simpa using (hw.mono hv).args []⟩) fun r vs2 e2 hr => ?_
  obtain ⟨cw, -, ⟨hq, hv⟩, hrl, hrk⟩ := hr
  have hR : WV vs2 r v := by
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      have := (hrk k hk).1
      rwa [List.getD_eq_getElem _ _ hk] at this
    · rw [← hq.2]; exact wval_reidx hrl fun k hk => (hrk k hk).2
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs3 e3 hm => ?_
  exact Spec.last (unpackW_spec ρ₀ (mask := mask) m r v) (fun vs hv' => ⟨hm.mono hv', hR.mono (e3.trans hv')⟩)
    fun o vs _ ho => ho.eq (Nat.mod_eq_of_lt hv)

/-- `gCallW` for a function that returns words that are not limbs. -/
def gCallR (name : String) (hint : Inline) (ps : List (String × ℕ))
    (g : List (List ℕ) → Gen (List ℕ)) (args : List (List ℕ)) : Gen (List ℕ) := do
  let ws ← packs args
  Gen.call name hint ((ps.map (·.2)).map fun n => (n + 1) / 2).sum
    (do
      let mask ← Gen.emit (.const 0xffffffff)
      let xs ← unpacks mask (ps.map (·.2)) (argsW 0 (ps.map (·.2)))
      g xs)
    ws.flatten (ps.flatMap fun p => wordNames p.1 p.2)

/-- **A call on numbers in limbs that returns the words `W`.** -/
theorem gCallR_spec (ρ₀ : Env Γ₀) {name : String} {hint : Inline} {ps : List (String × ℕ)}
    {W : List (BitVec 64)} {g : List (List ℕ) → Gen (List ℕ)} (vals : List (ℕ × ℕ))
    (hp : ps.map (·.2) = vals.map (·.1))
    (hg : ∀ xs, Spec (Γ₀ := []) .nil (g xs) (fun vs => LVs vs xs vals)
      (fun r vs => r.length = W.length ∧ ∀ i < W.length, Has vs (r.getD i 0) (W.getD i 0)))
    (args : List (List ℕ)) :
    Spec ρ₀ (gCallR name hint ps g args) (fun vs => LVs vs args vals)
      (fun r vs => ∀ i < W.length, Has vs (r.getD i 0) (W.getD i 0)) := by
  unfold gCallR
  rw [hp]
  have hb : Spec (Γ₀ := []) .nil (do
      let mask ← Gen.emit (.const 0xffffffff)
      let xs ← unpacks mask (vals.map (·.1)) (argsW 0 (vals.map (·.1)))
      g xs) (fun vs => WVs vs (argsW 0 (vals.map (·.1))) vals)
      (fun r vs => r.length = W.length ∧ ∀ i < W.length, Has vs (r.getD i 0) (W.getD i 0)) := by
    refine Spec.start fun vs0 h => ?_
    refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hm => ?_
    refine Spec.gen_step (unpacks_spec _ vals _) (fun vs hv => ⟨hm.mono hv, h.mono (e1.trans hv)⟩)
      fun xs vs2 e2 hx => ?_
    exact Spec.last (hg xs) (fun vs hv => hx.mono hv) fun _ _ _ h => h
  refine Spec.start fun vs0 h => ?_
  refine Spec.gen_step (packs_spec ρ₀ args vals) (fun vs hv => h.mono hv) fun ws vs1 e1 hw => ?_
  refine Spec.last (Spec.call hb hw.length)
    (fun vs hv => ⟨(hw.mono hv).mem, by simpa using (hw.mono hv).args []⟩) fun r vs hv hr i hi => ?_
  obtain ⟨cw, -, ⟨hq, hw'⟩, hrl, hrk⟩ := hr
  have h0 := hrk i (by omega)
  rw [(hw' i hi).2] at h0
  exact h0

end Mathri.IR.Lin
