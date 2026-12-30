/-
What a kernel computes, read from its code in the builder `B`, without the list of its operations.

The values of a kernel are numbered in the order they are computed, so an operand has the same value after every later operation: `Va.at g`,
where `g l` is the value `l`. `Wp g m Q`: whatever the code `m` is a part of, if all the operations hold for `g` then `Q` holds for the result
of `m`. A proof about a kernel goes through its code line by line with `Wp.bind`, by one lemma for each word of the builder: `mdd_w` says that
the pair that `mdd b s x y` makes has the values `mddD b (x.at g) (y.at g)`, and so on. `kerP_eval`, `kerE_eval` and `kerE1_eval` give the
value of the kernel as a program.
-/
module

public import Mathri.Special.BesselN.F64.KLEval
public import Mathri.Special.F64.PairIv

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (Ctx word)
open Mathri.Special.F64 (mulE pmul padd)
open Mathri.Special.BesselJ.F64 (rw32 lvX let_ev unp_ev tP call_ev)

/-! ## The words of the builder on doubles -/

/-- Fast2Sum. -/
def fastD (x y : Binary64) : Binary64 × Binary64 := (x + y, y - (x + y - x))

/-- `x*y` and its error. -/
def prdD (b : Bool) (x y : Binary64) : Binary64 × Binary64 := (x * y, mulE b x y (x * y))

/-- `x*y + z`. -/
def maD (b : Bool) (x y z : Binary64) : Binary64 := if b then ExecFloat.Binary.fma x y z else x * y + z

/-- A pair by a double. -/
def mdsD (b : Bool) (x : Binary64 × Binary64) (y : Binary64) : Binary64 × Binary64 := (x.1 * y, mulE b x.1 y (x.1 * y) + x.2 * y)

def nrmD (x : Binary64 × Binary64) : Binary64 × Binary64 := fastD x.1 x.2

/-- The quotient of two pairs. -/
def divdD (b : Bool) (x y : Binary64 × Binary64) : Binary64 × Binary64 :=
  let q := x.1 / y.1
  (q, (x.1 - q * y.1 - mulE b q y.1 (q * y.1) + (x.2 - q * y.2)) / y.1)

/-- The square root of a pair. -/
def rootdD (b : Bool) (x : Binary64 × Binary64) : Binary64 × Binary64 :=
  let r := ExecFloat.Binary.sqrt x.1
  fastD r ((x.1 - r * r - mulE b r r (r * r) + x.2) / (word 0x4000000000000000 * r))

def pairsD (b : Bool) (p : Binary64) : List Binary64 → List Binary64
  | x :: y :: l => maD b y p x :: pairsD b p l
  | l => l

/-- `x`, `x²`, `x⁴`, …, `k` of them. -/
def powsD (x : Binary64) : ℕ → List Binary64
  | 0 => []
  | k + 1 => x :: powsD (x * x) k

def estD (b : Bool) : List Binary64 → List Binary64 → Binary64
  | p :: q, cs => estD b q (pairsD b p cs)
  | [], cs => cs.headD (word 0)

/-- `Σ cs[i]·x^i` by Estrin's scheme. -/
def horD (b : Bool) (cs : List Binary64) (x : Binary64) : Binary64 := estD b (powsD x (B.lg cs.length)) cs

/-- The polynomials of the rows of `tri`. -/
def rowsD (b : Bool) (p : List Binary64) : List ℕ → List Binary64 → List Binary64
  | [], _ => []
  | m :: L, cs => estD b (p.take (B.lg m)) (cs.take m) :: rowsD b p L (cs.drop m)

def triD (b : Bool) (L : List ℕ) (cs : List Binary64) (x y : Binary64) : Binary64 :=
  estD b (powsD y (B.lg L.length)) (rowsD b (powsD x (B.lg (L.headD 0))) L cs)

/-! ## Operands by their place -/

/-- The value of an operand, `g l` the value `l`. -/
def Va.at (g : ℕ → Binary64) : Va → Binary64
  | .v l => g l
  | .n l => -(g l)
  | .c w => word w

def PV.at (g : ℕ → Binary64) (p : PV) : Binary64 × Binary64 := (p.h.at g, p.l.at g)

variable {g : ℕ → Binary64}

@[simp] theorem at_v (l : ℕ) : (Va.v l).at g = g l := rfl
@[simp] theorem at_c (w : ℕ) : (Va.c w).at g = word w := rfl
@[simp] theorem at_mk (h l : Va) : (PV.mk h l).at g = (h.at g, l.at g) := rfl
theorem at_fst (p : PV) : (p.at g).1 = p.h.at g := rfl
theorem at_snd (p : PV) : (p.at g).2 = p.l.at g := rfl

/-- The operation `o`, whose first value is `n`, holds. -/
def KOp.holds (g : ℕ → Binary64) (n : ℕ) : KOp → Prop
  | .add _ x y => g n = x.at g + y.at g
  | .sub _ x y => g n = x.at g - y.at g
  | .mul _ x y => g n = x.at g * y.at g
  | .div _ x y => g n = x.at g / y.at g
  | .fma _ x y z => g n = ExecFloat.Binary.fma (x.at g) (y.at g) (z.at g)
  | .sqrt _ x => g n = ExecFloat.Binary.sqrt (x.at g)
  | .sel _ x y p q => g n = if x.at g < y.at g then p.at g else q.at g
  | .two _ _ x y => (g n, g (n + 1)) = t2s (x.at g) (y.at g)
  | .fast _ _ x y => (g n, g (n + 1)) = fastD (x.at g) (y.at g)
  | .prod _ _ x y => (g n, g (n + 1)) = prdD true (x.at g) (y.at g)
  | .dek _ _ x y => (g n, g (n + 1)) = prdD false (x.at g) (y.at g)

/-- All of them hold. -/
def holdsAll (g : ℕ → Binary64) : ℕ → List KOp → Prop
  | _, [] => True
  | n, o :: os => o.holds g n ∧ holdsAll g (SL.bump o.outs n) os

private theorem holdsAll_snoc (o : KOp) : ∀ (os : List KOp) (n : ℕ), holdsAll g n (os ++ [o]) ↔ holdsAll g n os ∧ o.holds g (kafter os n)
  | [], n => by simp [holdsAll, kafter]
  | p :: os, n => by simp only [List.cons_append, holdsAll, kafter, holdsAll_snoc o os, and_assoc]

private theorem kafter_snoc (o : KOp) : ∀ (os : List KOp) (n : ℕ), kafter (os ++ [o]) n = SL.bump o.outs (kafter os n)
  | [], _ => rfl
  | p :: os, n => by simp only [List.cons_append, kafter, kafter_snoc o os]

/-- The state of the builder is that after its operations, from `n₀` values, and they hold. -/
def Sat (g : ℕ → Binary64) (n₀ : ℕ) (s : St) : Prop := s.n = kafter s.ops.reverse n₀ ∧ holdsAll g n₀ s.ops.reverse

/-- The code only appends operations. -/
class Grow {α : Type} (m : B α) : Prop where
  sat : ∀ {g : ℕ → Binary64} {n₀ : ℕ} {s : St}, Sat g n₀ (m s).2 → Sat g n₀ s

/-- If the operations hold after `m`, those of `m` included, then `Q` holds for its result. -/
def Wp {α : Type} (g : ℕ → Binary64) (m : B α) (Q : α → Prop) : Prop := ∀ n₀ s, Sat g n₀ (m s).2 → Q (m s).1

section rules
variable {α β : Type} {m : B α} {f : α → B β} {P Q : α → Prop} {R : β → Prop}

instance (a : α) : Grow (pure a : B α) := ⟨fun h => h⟩

instance [hm : Grow m] [hf : ∀ a, Grow (f a)] : Grow (m >>= f) := ⟨fun h => hm.sat ((hf _).sat h)⟩

instance {c : Prop} [Decidable c] {m' : B α} [Grow m] [Grow m'] : Grow (if c then m else m') := by split <;> infer_instance

theorem Wp.ret {a : α} (h : P a) : Wp g (pure a : B α) P := fun _ _ _ => h

theorem Wp.bind [hf : ∀ a, Grow (f a)] (h : Wp g m P) (k : ∀ a, P a → Wp g (f a) R) : Wp g (m >>= f) R := fun n₀ s hs =>
  k _ (h n₀ s ((hf _).sat hs)) n₀ _ hs

theorem Wp.mono (h : Wp g m P) (k : ∀ a, P a → Q a) : Wp g m Q := fun n₀ s hs => k _ (h n₀ s hs)

/-- What the postcondition says, as an equation: `m` makes the value `v`. -/
theorem Wp.and (h : Wp g m P) (h' : Wp g m Q) : Wp g m fun a => P a ∧ Q a := fun n₀ s hs => ⟨h n₀ s hs, h' n₀ s hs⟩

end rules

/-! ## The words of the builder -/

private theorem sat_op {o : KOp} {n₀ n : ℕ} {s : St} (h : Sat g n₀ ⟨n, o :: s.ops⟩) (hn : ∀ k, n = SL.bump o.outs k → s.n = k) :
    Sat g n₀ s ∧ o.holds g s.n := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.reverse_cons, kafter_snoc, holdsAll_snoc] at h1 h2
  have e := hn _ h1
  exact ⟨⟨e, h2.1⟩, e ▸ h2.2⟩

private theorem op1_sat {o : KOp} (ho : o.outs = 1) {n₀ : ℕ} {s : St} (h : Sat g n₀ (B.op1 o s).2) : Sat g n₀ s ∧ o.holds g s.n :=
  sat_op h fun k e => by rw [ho] at e; simp only [SL.bump] at e; omega

private theorem op2_sat {o : KOp} (ho : o.outs = 2) {n₀ : ℕ} {s : St} (h : Sat g n₀ (B.op2 o s).2) : Sat g n₀ s ∧ o.holds g s.n :=
  sat_op h fun k e => by rw [ho] at e; simp only [SL.bump] at e; omega

section words
variable (s : String) (x y z p q : Va) (P Q : PV) (b : Bool)

instance : Grow (B.add s x y) := ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.sub s x y) := ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.mul s x y) := ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.div s x y) := ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.sqrt s x) := ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.sel s x y p q) := ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.two s x y) := ⟨fun h => (op2_sat rfl h).1⟩
instance : Grow (B.fast s x y) := ⟨fun h => (op2_sat rfl h).1⟩
instance : Grow (B.nrm s P) := ⟨fun h => (op2_sat rfl h).1⟩
instance : Grow (B.prd b s x y) := by cases b <;> exact ⟨fun h => (op2_sat rfl h).1⟩
instance : Grow (B.ma b s x y z) := by
  cases b
  · exact inferInstanceAs (Grow (B.mul "" x y >>= fun p => B.add s p z))
  · exact ⟨fun h => (op1_sat rfl h).1⟩
instance : Grow (B.mdd b s P Q) := by unfold B.mdd; infer_instance
instance : Grow (B.mds b s P y) := by unfold B.mds; infer_instance
instance : Grow (B.addP s P Q) := by unfold B.addP; infer_instance
instance : Grow (B.divd b s P Q) := by unfold B.divd; infer_instance
instance : Grow (B.rootd b s P) := by unfold B.rootd; infer_instance

theorem add_w : Wp g (B.add s x y) fun v => v.at g = x.at g + y.at g := fun _ _ h => (op1_sat rfl h).2
theorem sub_w : Wp g (B.sub s x y) fun v => v.at g = x.at g - y.at g := fun _ _ h => (op1_sat rfl h).2
theorem mul_w : Wp g (B.mul s x y) fun v => v.at g = x.at g * y.at g := fun _ _ h => (op1_sat rfl h).2
theorem div_w : Wp g (B.div s x y) fun v => v.at g = x.at g / y.at g := fun _ _ h => (op1_sat rfl h).2
theorem sqrt_w : Wp g (B.sqrt s x) fun v => v.at g = ExecFloat.Binary.sqrt (x.at g) := fun _ _ h => (op1_sat rfl h).2
theorem sel_w : Wp g (B.sel s x y p q) fun v => v.at g = if x.at g < y.at g then p.at g else q.at g := fun _ _ h => (op1_sat rfl h).2
theorem two_w : Wp g (B.two s x y) fun v => v.at g = t2s (x.at g) (y.at g) := fun _ _ h => (op2_sat rfl h).2
theorem fast_w : Wp g (B.fast s x y) fun v => v.at g = fastD (x.at g) (y.at g) := fun _ _ h => (op2_sat rfl h).2
theorem nrm_w : Wp g (B.nrm s P) fun v => v.at g = nrmD (P.at g) := fun _ _ h => (op2_sat rfl h).2

theorem prd_w : Wp g (B.prd b s x y) fun v => v.at g = prdD b (x.at g) (y.at g) := by
  cases b <;> exact fun _ _ h => (op2_sat rfl h).2

theorem ma_w : Wp g (B.ma b s x y z) fun v => v.at g = maD b (x.at g) (y.at g) (z.at g) := by
  cases b
  · exact Wp.bind (m := B.mul "" x y) (f := fun p => B.add s p z) (mul_w _ _ _) fun a ha => (add_w _ _ _).mono fun v hv => by rw [hv, ha]; rfl
  · exact fun _ _ h => (op1_sat rfl h).2

theorem mds_w : Wp g (B.mds b s P y) fun v => v.at g = mdsD b (P.at g) (y.at g) := by
  unfold B.mds
  refine (prd_w _ _ _ _).bind fun p hp => (mul_w _ _ _).bind fun q hq => (add_w _ _ _).bind fun l hl => .ret ?_
  rw [prdD, PV.at, Prod.mk.injEq] at hp
  rw [at_mk, hl, hq, hp.1, hp.2]; rfl

theorem mdd_w : Wp g (B.mdd b s P Q) fun v => v.at g = pmul b (P.at g) (Q.at g) := by
  unfold B.mdd
  refine (prd_w _ _ _ _).bind fun p hp => (mul_w _ _ _).bind fun q hq => (mul_w _ _ _).bind fun r hr => (add_w _ _ _).bind fun c hc =>
    (add_w _ _ _).bind fun l hl => .ret ?_
  rw [prdD, PV.at, Prod.mk.injEq] at hp
  rw [at_mk, hl, hc, hq, hr, hp.1, hp.2]; rfl

theorem addP_w : Wp g (B.addP s P Q) fun v => v.at g = padd (P.at g) (Q.at g) := by
  unfold B.addP
  refine (two_w _ _ _).bind fun p hp => (add_w _ _ _).bind fun q hq => (add_w _ _ _).bind fun l hl => .ret ?_
  rw [at_mk, hl, hq, ← at_fst, ← at_snd, hp]; rfl

theorem divd_w : Wp g (B.divd b s P Q) fun v => v.at g = divdD b (P.at g) (Q.at g) := by
  unfold B.divd
  refine (div_w _ _ _).bind fun q hq => (prd_w _ _ _ _).bind fun p hp => (sub_w _ _ _).bind fun r hr => (sub_w _ _ _).bind fun r' hr' =>
    (mul_w _ _ _).bind fun t ht => (sub_w _ _ _).bind fun t' ht' => (add_w _ _ _).bind fun r'' hr'' => (div_w _ _ _).bind fun l hl => .ret ?_
  rw [prdD, PV.at, Prod.mk.injEq] at hp
  rw [at_mk, hl, hr'', ht', ht, hr', hr, hp.1, hp.2, hq]; rfl

theorem rootd_w : Wp g (B.rootd b s P) fun v => v.at g = rootdD b (P.at g) := by
  unfold B.rootd
  refine (sqrt_w _ _).bind fun r hr => (prd_w _ _ _ _).bind fun q hq => (sub_w _ _ _).bind fun d hd => (sub_w _ _ _).bind fun d' hd' =>
    (add_w _ _ _).bind fun d'' hd'' => (mul_w _ _ _).bind fun t ht => (div_w _ _ _).bind fun c hc => (fast_w _ _ _).mono fun v hv => ?_
  rw [prdD, PV.at, Prod.mk.injEq] at hq
  rw [hv, hc, ht, hd'', hd', hd, hq.1, hq.2, hr]; rfl

end words

/-! ## Polynomials -/

section pols
variable (b : Bool)

instance pairs_grow (p : Va) : ∀ l : List Va, Grow (B.pairs b p l)
  | [] => inferInstanceAs (Grow (pure []))
  | [_] => inferInstanceAs (Grow (pure [_]))
  | x :: y :: l => by
    have := pairs_grow p l
    unfold B.pairs; infer_instance

theorem pairs_w (p : Va) : ∀ l : List Va, Wp g (B.pairs b p l) fun r => r.map (Va.at g) = pairsD b (p.at g) (l.map (Va.at g))
  | [] => .ret rfl
  | [_] => .ret rfl
  | x :: y :: l => by
    unfold B.pairs
    exact (ma_w _ _ _ _ _).bind fun r hr => (pairs_w p l).bind fun t ht => .ret (by rw [List.map_cons, hr, ht]; rfl)

instance pows_grow (s : String) : ∀ (k : ℕ) (x : Va), Grow (B.pows s x k)
  | 0, _ => inferInstanceAs (Grow (pure []))
  | 1, x => inferInstanceAs (Grow (pure [x]))
  | k + 2, x => by
    have := pows_grow s (k + 1)
    unfold B.pows; infer_instance

theorem pows_w (s : String) : ∀ (k : ℕ) (x : Va), Wp g (B.pows s x k) fun r => r.map (Va.at g) = powsD (x.at g) k
  | 0, _ => .ret rfl
  | 1, _ => .ret rfl
  | k + 2, x => by
    have := pows_grow s (k + 1)
    unfold B.pows
    exact (mul_w _ _ _).bind fun y hy => (pows_w s (k + 1) y).bind fun t ht => .ret (by rw [List.map_cons, ht, hy]; rfl)

instance est_grow : ∀ ps cs : List Va, Grow (B.est b ps cs)
  | [], cs => inferInstanceAs (Grow (pure (cs.headD (.c 0))))
  | p :: q, cs => by
    have := est_grow q
    unfold B.est; infer_instance

theorem est_w : ∀ ps cs : List Va, Wp g (B.est b ps cs) fun r => r.at g = estD b (ps.map (Va.at g)) (cs.map (Va.at g))
  | [], [] => .ret rfl
  | [], _ :: _ => .ret rfl
  | p :: q, cs => by
    have := est_grow b q
    unfold B.est
    exact (pairs_w b p cs).bind fun r hr => (est_w q r).mono fun v hv => by rw [hv, hr]; rfl

instance (cs : List Va) (x : Va) : Grow (B.hor b cs x) := by unfold B.hor; infer_instance

theorem hor_w (cs : List Va) (x : Va) : Wp g (B.hor b cs x) fun r => r.at g = horD b (cs.map (Va.at g)) (x.at g) := by
  unfold B.hor
  exact (pows_w _ _ _).bind fun p hp => (est_w b p cs).mono fun v hv => by rw [hv, hp, horD, List.length_map]

instance go_grow (p : List Va) : ∀ (L : List ℕ) (cs : List Va), Grow (B.tri.go b p L cs)
  | [], _ => inferInstanceAs (Grow (pure []))
  | m :: L, cs => by
    have := go_grow p L
    unfold B.tri.go; infer_instance

theorem go_w (p : List Va) : ∀ (L : List ℕ) (cs : List Va),
    Wp g (B.tri.go b p L cs) fun r => r.map (Va.at g) = rowsD b (p.map (Va.at g)) L (cs.map (Va.at g))
  | [], _ => .ret rfl
  | m :: L, cs => by
    have := go_grow b p L
    unfold B.tri.go
    exact (est_w _ _ _).bind fun r hr => (go_w p L _).bind fun l hl => .ret (by rw [List.map_cons, hr, hl, rowsD, List.map_take, List.map_take, List.map_drop])

instance (L : List ℕ) (cs : List Va) (x y : Va) : Grow (B.tri b L cs x y) := by unfold B.tri; infer_instance

theorem tri_w (L : List ℕ) (cs : List Va) (x y : Va) :
    Wp g (B.tri b L cs x y) fun r => r.at g = triD b L (cs.map (Va.at g)) (x.at g) (y.at g) := by
  unfold B.tri
  exact (pows_w _ _ _).bind fun p hp => (go_w b p L cs).bind fun r hr => (pows_w _ _ _).bind fun q hq => (est_w b q r).mono fun v hv => by
    rw [hv, hq, hr, hp, triD]

end pols

/-! ## Kernels as programs -/

private theorem bump_len (o : KOp) (n : ℕ) {xs : List Binary64} (h : xs.length = n) : (o.ev n xs).length = SL.bump o.outs n := by
  cases o <;> simp [KOp.ev, KOp.outs, SL.bump, h]

/-- The value `l` among `xs`, the latest first. -/
def nth (xs : List Binary64) (l : ℕ) : Binary64 := xs.getD (xs.length - 1 - l) (word 0)

private theorem get_at {xs : List Binary64} {n : ℕ} (hn : xs.length = n) {g : ℕ → Binary64} (hg : ∀ l < n, g l = nth xs l) {x : Va}
    (h : x.ok n = true) : x.get n xs = x.at g := by
  subst hn
  cases x with
  | v l => rw [Va.ok, decide_eq_true_eq] at h; exact (hg l h).symm
  | n l => rw [Va.ok, decide_eq_true_eq] at h; exact congrArg (fun z : Binary64 => -z) (hg l h).symm
  | c w => rfl

private theorem ev_old (o : KOp) (n : ℕ) {xs : List Binary64} (hn : xs.length = n) {l : ℕ} (hl : l < n) : nth (o.ev n xs) l = nth xs l := by
  subst hn
  unfold nth
  cases o <;> simp only [KOp.ev, List.length_cons]
  all_goals first
    | rw [show xs.length + 1 + 1 - 1 - l = xs.length - 1 - l + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
    | rw [show xs.length + 1 - 1 - l = xs.length - 1 - l + 1 by omega, List.getD_cons_succ]

private theorem nth1 (a : Binary64) (xs : List Binary64) : nth (a :: xs) xs.length = a := by
  unfold nth; rw [List.length_cons, show xs.length + 1 - 1 - xs.length = 0 by omega]; rfl

private theorem nth2 (a b : Binary64) (xs : List Binary64) : nth (b :: a :: xs) xs.length = a ∧ nth (b :: a :: xs) (xs.length + 1) = b := by
  unfold nth
  rw [List.length_cons, List.length_cons, show xs.length + 1 + 1 - 1 - xs.length = 1 by omega, show xs.length + 1 + 1 - 1 - (xs.length + 1) = 0 by omega]
  exact ⟨rfl, rfl⟩

private theorem ev_holds {o : KOp} {n : ℕ} {xs : List Binary64} (hn : xs.length = n) (ho : o.ok n = true) {g : ℕ → Binary64}
    (hg : ∀ l < SL.bump o.outs n, g l = nth (o.ev n xs) l) : o.holds g n := by
  have G : ∀ {x : Va}, x.ok n = true → x.get n xs = x.at g := fun h =>
    get_at hn (fun l hl => by
      rw [hg l (by cases o <;> simp only [KOp.outs, SL.bump] <;> omega), ev_old o n hn hl]) h
  have one : ∀ {v : Binary64}, o.outs = 1 → o.ev n xs = v :: xs → g n = v := fun h e => by
    rw [hg n (by rw [h]; exact Nat.lt_succ_self n), e, ← hn, nth1]
  have both : ∀ {v w : Binary64}, o.outs = 2 → o.ev n xs = w :: v :: xs → (g n, g (n + 1)) = (v, w) := fun h e => by
    rw [hg n (by rw [h]; show n < n + 1 + 1; omega), hg (n + 1) (by rw [h]; exact Nat.lt_succ_self _), e, ← hn, (nth2 _ _ _).1, (nth2 _ _ _).2]
  clear hg
  cases o <;> simp only [KOp.ok, Bool.and_eq_true] at ho
  case two => exact (both rfl rfl).trans (congrArg₂ t2s (G ho.1) (G ho.2))
  case fast => exact (both rfl rfl).trans (congrArg₂ fastD (G ho.1) (G ho.2))
  case prod => exact (both rfl rfl).trans (congrArg₂ (prdD true) (G ho.1) (G ho.2))
  case dek => exact (both rfl rfl).trans (congrArg₂ (prdD false) (G ho.1) (G ho.2))
  case sqrt => exact (one rfl rfl).trans (congrArg ExecFloat.Binary.sqrt (G ho))
  case fma => refine (one rfl rfl).trans ?_; rw [G ho.1.1, G ho.1.2, G ho.2]
  case sel => refine (one rfl rfl).trans ?_; rw [G ho.1.1.1, G ho.1.1.2, G ho.1.2, G ho.2]
  case add => exact (one rfl rfl).trans (congrArg₂ (fun a b : Binary64 => a + b) (G ho.1) (G ho.2))
  case sub => exact (one rfl rfl).trans (congrArg₂ (fun a b : Binary64 => a - b) (G ho.1) (G ho.2))
  case mul => exact (one rfl rfl).trans (congrArg₂ (fun a b : Binary64 => a * b) (G ho.1) (G ho.2))
  case div => exact (one rfl rfl).trans (congrArg₂ (fun a b : Binary64 => a / b) (G ho.1) (G ho.2))

private theorem bump_le (o : KOp) (n : ℕ) : n ≤ SL.bump o.outs n := by cases o <;> simp only [KOp.outs, SL.bump] <;> omega

/-- The values of a list of operations satisfy them. -/
theorem krun_holds : ∀ {os : List KOp} {n : ℕ} {xs : List Binary64}, xs.length = n → kok os n = true →
    (krun os n xs).length = kafter os n ∧ n ≤ kafter os n ∧ (∀ l < n, nth (krun os n xs) l = nth xs l) ∧ holdsAll (nth (krun os n xs)) n os
  | [], _, _, h, _ => ⟨h, le_rfl, fun _ _ => rfl, trivial⟩
  | o :: os, n, xs, h, k => by
    rw [kok, Bool.and_eq_true] at k
    obtain ⟨a, b, c, d⟩ := krun_holds (bump_len o n h) k.2
    exact ⟨a, (bump_le o n).trans b, fun l hl => (c l (hl.trans_le (bump_le o n))).trans (ev_old o n h hl), ev_holds h k.1 c, d⟩

/-- `k` results as the value of a tuple. -/
def tupD : (k : ℕ) → List Binary64 → (Ty.tup (f64s k)).denote
  | 0, _ => ()
  | k + 1, l => (l.headD (word 0), tupD k l.tail)

section eval
variable {Γ : List Ty}

private theorem outE_eval (os : List KOp) (n : ℕ) (ρ : Env (Ctx Γ n)) : ∀ (k : ℕ) (l : List Va),
    (outE (kafter os n) k l).evalP rw32 (kenv os n ρ) = tupD k (l.map (Va.get (kafter os n) (krun os n (SL.vals n ρ))))
  | 0, _ => rfl
  | k + 1, [] => by
    refine congrArg₂ Prod.mk ?_ (outE_eval os n ρ k [])
    exact kcomp_get os n (.c 0) ρ
  | k + 1, x :: l => congrArg₂ Prod.mk (kcomp_get os n x ρ) (outE_eval os n ρ k l)

private theorem nth_rev (as : List Binary64) {l : ℕ} (h : l < as.length) : nth as.reverse l = as.getD l (word 0) := by
  unfold nth
  rw [List.length_reverse, List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega), List.getD_eq_getElem _ _ h, List.getElem_reverse]
  congr 1; omega

private theorem range_at {g : ℕ → Binary64} {as : List Binary64} {n k : ℕ} (hk : k = as.length) (h : ∀ i < k, g (n + i) = as.getD i (word 0)) :
    ((List.range k).map fun i => Va.v (n + i)).map (Va.at g) = as := by
  subst hk
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_map, List.getElem_range, at_v, h i h2, List.getD_eq_getElem _ _ h2]

/-- The check that a kernel uses only what it has computed. -/
def kerOk (nin : ℕ) (Ls : List Ld) (code : List Va → List Va → B (List Va)) : Bool :=
  let k := (Ls.map fun L => L.ks.length).sum
  let m := code ((List.range nin).map .v) ((List.range k).map fun i => .v (nin + i))
  kok (kops nin Ls code).2 (nin + k) && (kops nin Ls code).1.all (Va.ok (kafter (kops nin Ls code).2 (nin + k))) &&
    ((m ⟨nin + k, []⟩).2.n == kafter (kops nin Ls code).2 (nin + k))

/-- The results of a kernel on the arguments `as` and the words `ws`. -/
private theorem run_code {nin : ℕ} {Ls : List Ld} {code : List Va → List Va → B (List Va)} (hk : kerOk nin Ls code = true)
    {as ws : List Binary64} (ha : as.length = nin) (hw : ws.length = (Ls.map fun L => L.ks.length).sum) {P : List Binary64 → Prop}
    (h : ∀ (g : ℕ → Binary64) (ts : List Va), ((List.range nin).map Va.v).map (Va.at g) = as → ts.map (Va.at g) = ws →
      Wp g (code ((List.range nin).map .v) ts) fun r => P (r.map (Va.at g))) :
    P ((kops nin Ls code).1.map (Va.get (kafter (kops nin Ls code).2 (nin + ws.length)) (krun (kops nin Ls code).2 (nin + ws.length) (ws.reverse ++ as.reverse)))) := by
  simp only [kerOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, ← hw] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  have hn : (ws.reverse ++ as.reverse).length = nin + ws.length := by simp [ha]; omega
  obtain ⟨a, b, c, d⟩ := krun_holds hn k1
  have e : ∀ l < nin + ws.length, nth (krun (kops nin Ls code).2 (nin + ws.length) (ws.reverse ++ as.reverse)) l = (as ++ ws).getD l (word 0) :=
    fun l hl => by rw [c l hl, ← List.reverse_append, nth_rev _ (by simp [ha]; omega)]
  have w := h _ ((List.range ws.length).map fun i => .v (nin + i))
    (by
      have := range_at (g := nth (krun (kops nin Ls code).2 (nin + ws.length) (ws.reverse ++ as.reverse))) (n := 0) ha.symm fun i hi => by
        rw [zero_add, e i (by omega), List.getD_append _ _ _ _ (by omega)]
      simpa only [zero_add] using this)
    (range_at rfl fun i hi => by
      rw [e _ (by omega), List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega)
    (nin + ws.length) ⟨nin + ws.length, []⟩ ⟨by rw [k3]; simp only [kops, ← hw], by simpa only [kops, ← hw] using d⟩
  rw [List.map_congr_left fun x hx => get_at a (fun _ _ => rfl) (k2 x hx)]
  simpa only [kops, ← hw] using w

/-- **A kernel of doubles alone**: its results have the property that `Wp` proves of the code, for the arguments `as`. -/
theorem kerP_eval {nin k : ℕ} {code : List Va → B (List Va)} (hk : kerOk nin [] (fun a _ => code a) = true) {ρ : Env (Ctx [] nin)}
    {as : List Binary64} (ha : as.length = nin) (hρ : SL.vals nin ρ = as.reverse) {P : List Binary64 → Prop}
    (h : ∀ g : ℕ → Binary64, ((List.range nin).map Va.v).map (Va.at g) = as → Wp g (code ((List.range nin).map .v)) fun r => P (r.map (Va.at g))) :
    ∃ r, P r ∧ (kerP nin k code).evalP rw32 ρ = tupD k r := by
  have w := run_code (ws := []) hk ha rfl fun g ts h1 _ => h g h1
  have k1 : kok (kops nin [] fun a _ => code a).2 nin = true := by
    simp only [kerOk, Bool.and_eq_true] at hk; exact hk.1.1
  refine ⟨_, w, ?_⟩
  rw [kerP, kcomp_eval k1, outE_eval, hρ]; rfl

/-! ## The words of the rows -/

/-- The word `k` of the row `i`. -/
def ldV (L : Ld) (i : BitVec 32) (k : ℕ) : Binary64 :=
  word (L.T.getD ((((if L.o = 0 then i else i + BitVec.ofNat 32 L.o) <<< L.s) + BitVec.ofNat 32 k).toNat % L.T.length) 0).toNat

/-- The words that a kernel loads. -/
def ldW (Ls : List Ld) (i : BitVec 32) : List Binary64 := (Ls.map fun L => L.ks.map (ldV L i)).flatten

/-- The index of a kernel, behind `n` doubles. -/
def ixV : (n : ℕ) → Env (Ctx [.u32] n) → BitVec 32
  | 0, .cons i _ => i
  | n + 1, .cons _ ρ => ixV n ρ

private theorem go_eval : ∀ (n : ℕ) (ρ : Env (Ctx [.u32] n)), ρ.get (ixE.go n) = ixV n ρ
  | 0, .cons _ _ => rfl
  | n + 1, .cons _ ρ => go_eval n ρ

private theorem ixE_eval : ∀ (n : ℕ) (ρ : Env (Ctx [.u32] n)), (ixE n).evalP rw32 ρ = ixV n ρ
  | 0, .cons _ _ => rfl
  | n + 1, ρ => go_eval (n + 1) ρ

private theorem ldE_eval (n : ℕ) (L : Ld) (k : ℕ) (ρ : Env (Ctx [.u32] n)) : (ldE n L k).evalP rw32 ρ = ldV L (ixV n ρ) k := by
  unfold ldE ldV
  split
  · rw [← ixE_eval]; rfl
  · rw [← ixE_eval]; rfl

private theorem ldsE_eval {t : Ty} (L : Ld) : ∀ (ks : List ℕ) (n : ℕ) (e : Exp (Ctx [.u32] (SL.bump ks.length n)) t) (ρ : Env (Ctx [.u32] n)),
    ∃ ρ', (ldsE L ks n e).evalP rw32 ρ = e.evalP rw32 ρ' ∧ ixV _ ρ' = ixV n ρ ∧ SL.vals _ ρ' = (ks.map (ldV L (ixV n ρ))).reverse ++ SL.vals n ρ
  | [], _, _, ρ => ⟨ρ, rfl, rfl, rfl⟩
  | k :: ks, n, e, ρ => by
    obtain ⟨ρ', a, b, c⟩ := ldsE_eval L ks (n + 1) e (Env.cons (ldV L (ixV n ρ) k) ρ : Env (Ctx [.u32] (n + 1)))
    refine ⟨ρ', ?_, b, ?_⟩
    · refine Eq.trans ?_ a
      rw [← ldE_eval]; rfl
    · refine c.trans ?_
      rw [List.map_cons, List.reverse_cons, List.append_assoc]; rfl

private theorem ldssE_eval {t : Ty} : ∀ (Ls : List Ld) (n : ℕ) (e : Exp (Ctx [.u32] (ldsN Ls n)) t) (ρ : Env (Ctx [.u32] n)),
    ∃ ρ', (ldssE Ls n e).evalP rw32 ρ = e.evalP rw32 ρ' ∧ SL.vals _ ρ' = (ldW Ls (ixV n ρ)).reverse ++ SL.vals n ρ
  | [], _, _, ρ => ⟨ρ, rfl, rfl⟩
  | L :: Ls, n, e, ρ => by
    obtain ⟨ρ₁, a, b, c⟩ := ldsE_eval L L.ks n (ldssE Ls _ e) ρ
    obtain ⟨ρ₂, a', c'⟩ := ldssE_eval Ls _ e ρ₁
    refine ⟨ρ₂, a.trans a', c'.trans ?_⟩
    rw [c, b]
    simp only [ldW, List.map_cons, List.flatten_cons, List.reverse_append, List.append_assoc]

private theorem ldW_len (Ls : List Ld) (i : BitVec 32) : (ldW Ls i).length = (Ls.map fun L => L.ks.length).sum := by
  simp [ldW, List.length_flatten, Function.comp_def]

/-- **A kernel of an index and doubles**, for the arguments `as`, the words `ldW Ls i` and the index `i`. -/
theorem kerE_eval {nin k : ℕ} {Ls : List Ld} {code : List Va → List Va → B (List Va)} (hk : kerOk nin Ls code = true)
    (hN : ldsN Ls nin = nin + (Ls.map fun L => L.ks.length).sum) {ρ : Env (Ctx [.u32] nin)}
    {as : List Binary64} (ha : as.length = nin) (hρ : SL.vals nin ρ = as.reverse) {P : List Binary64 → Prop}
    (h : ∀ (g : ℕ → Binary64) (ts : List Va), ((List.range nin).map Va.v).map (Va.at g) = as → ts.map (Va.at g) = ldW Ls (ixV nin ρ) →
      Wp g (code ((List.range nin).map .v) ts) fun r => P (r.map (Va.at g))) :
    ∃ r, P r ∧ (kerE nin k Ls code).evalP rw32 ρ = tupD k r := by
  have w := run_code (ws := ldW Ls (ixV nin ρ)) hk ha (ldW_len _ _) h
  have k1 : kok (kops nin Ls code).2 (nin + (Ls.map fun L => L.ks.length).sum) = true := by
    simp only [kerOk, Bool.and_eq_true] at hk; exact hk.1.1
  refine ⟨_, w, ?_⟩
  unfold kerE
  obtain ⟨ρ', a, c⟩ := ldssE_eval Ls nin (kcomp (kops nin Ls code).2 _ (outE _ k (kops nin Ls code).1)) ρ
  rw [a, kcomp_eval (by rw [hN]; exact k1), outE_eval, c, hρ, ldW_len, hN]

theorem kerE1_eval {nin : ℕ} {Ls : List Ld} {code : List Va → List Va → B (List Va)} (hk : kerOk nin Ls code = true)
    (hN : ldsN Ls nin = nin + (Ls.map fun L => L.ks.length).sum) {ρ : Env (Ctx [.u32] nin)}
    {as : List Binary64} (ha : as.length = nin) (hρ : SL.vals nin ρ = as.reverse) {P : List Binary64 → Prop}
    (h : ∀ (g : ℕ → Binary64) (ts : List Va), ((List.range nin).map Va.v).map (Va.at g) = as → ts.map (Va.at g) = ldW Ls (ixV nin ρ) →
      Wp g (code ((List.range nin).map .v) ts) fun r => P (r.map (Va.at g))) :
    ∃ r, P r ∧ (kerE1 nin Ls code).evalP rw32 ρ = r.headD (word 0) := by
  have w := run_code (ws := ldW Ls (ixV nin ρ)) hk ha (ldW_len _ _) h
  have k1 : kok (kops nin Ls code).2 (nin + (Ls.map fun L => L.ks.length).sum) = true := by
    simp only [kerOk, Bool.and_eq_true] at hk; exact hk.1.1
  refine ⟨_, w, ?_⟩
  unfold kerE1
  obtain ⟨ρ', a, c⟩ := ldssE_eval Ls nin (kcomp (kops nin Ls code).2 _ (((kops nin Ls code).1.headD (.c 0)).ir _)) ρ
  rw [a, kcomp_eval (by rw [hN]; exact k1), kcomp_get, c, hρ, ldW_len, hN]
  cases (kops nin Ls code).1 <;> rfl

end eval

end Mathri.Special.BesselN.F64
