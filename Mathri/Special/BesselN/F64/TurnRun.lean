/-
`airI` with every number a literal before its next use (`airF`), for the kernel, and the check of a row of Airy's functions, box by box (`rowOK`).
-/
module

public import Mathri.Special.BesselN.F64.TurnBox
public import Mathri.Special.BesselN.F64.TurnTab
public import Mathri.Special.BesselN.F64.Trans

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.Poly (forceN forceN_eq forceZ forceZ_eq)
open TurnFit

/-- `rdV` and what follows. -/
def rdF {β : Type} (l h : ℤ) (e : ℕ) (k : IV → Option β) : Option β :=
  forceZ l fun l => forceZ h fun h => forceN e fun e => forceN (mg l h + e) fun m =>
    match Nat.ble m (2 ^ 1028) with
    | true => forceN (e + rdI m) fun e => k ⟨l, h, e⟩
    | false => none

theorem rdF_eq {β : Type} (l h : ℤ) (e : ℕ) (k : IV → Option β) : rdF l h e k = (rdV 128 l h e).bind k := by
  rw [rdF, forceZ_eq, forceZ_eq, forceN_eq, forceN_eq, rdV]
  split
  · rename_i c; rw [ite_eq_left (Nat.le_of_ble_eq_true c), forceN_eq]; rfl
  · rename_i c; rw [ite_eq_right (fun h => by rw [Nat.ble_eq_true_of_le h] at c; cases c)]; rfl

def muF {β : Type} (a c : IV) (k : IV → Option β) : Option β := rdF (loP 128 a c) (hiP 128 a c) (erP 128 a c) k

def maF {β : Type} (b : Bool) (a p c : IV) (k : IV → Option β) : Option β :=
  match b with
  | true => rdF (loP 128 a p + c.lo) (hiP 128 a p + c.hi) (erP 128 a p + c.e) k
  | false => muF a p fun r => rdF (r.lo + c.lo) (r.hi + c.hi) (r.e + c.e) k

theorem muF_eq {β : Type} (a c : IV) (k : IV → Option β) : muF a c k = (mulI 128 a c).bind k := rdF_eq _ _ _ _

theorem maF_eq {β : Type} (b : Bool) (a p c : IV) (k : IV → Option β) : maF b a p c k = (maI b 128 a p c).bind k := by
  cases b
  · rw [maF, muF_eq, maI, ite_eq_right (by decide), Option.bind_assoc]; simp only [rdF_eq]
  · rw [maF, rdF_eq, maI, ite_eq_left rfl]

def paF {β : Type} (b : Bool) (p : IV) : List IV → (List IV → Option β) → Option β
  | x :: y :: l, k => maF b y p x fun r => paF b p l fun l => k (r :: l)
  | l, k => k l

theorem paF_eq {β : Type} (b : Bool) (p : IV) : ∀ (l : List IV) (k : List IV → Option β), paF b p l k = (pairsI b 128 p l).bind k
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, k => by
    rw [paF, maF_eq, pairsI, Option.bind_assoc]
    simp only [paF_eq b p l, Option.bind_assoc, Option.bind_some]

def esF {β : Type} (b : Bool) : ℕ → IV → List IV → (IV → Option β) → Option β
  | 0, _, cs, k => cs.head?.bind k
  | 1, p, cs, k => paF b p cs fun r => r.head?.bind k
  | n + 2, p, cs, k => paF b p cs fun r => rdF (max 0 (loP 128 p p)) (hiP 128 p p) (erP 128 p p) fun q => esF b (n + 1) q r k

theorem esF_eq {β : Type} (b : Bool) : ∀ (n : ℕ) (p : IV) (cs : List IV) (k : IV → Option β), esF b n p cs k = (estI b 128 n p cs).bind k
  | 0, _, _, _ => rfl
  | 1, p, cs, k => by rw [esF, paF_eq, estI, Option.bind_assoc]
  | n + 2, p, cs, k => by
    rw [esF, paF_eq, estI, Option.bind_assoc]
    simp only [rdF_eq, esF_eq b (n + 1), sqI, Option.bind_assoc]

/-- `airI`, its two polynomials of 12 coefficients. -/
def airF (b : Bool) (C : AirC) (x : IV) : Option AirB :=
  match C.T with
  | t0 :: t1 :: t2 :: t3 :: cs =>
    muF x t2 fun q => rdF (t0.lo + q.lo) (t0.hi + q.hi) (t0.e + q.e) fun s =>
    esF b (B.lg cs.length) x cs fun P => esF b (B.lg C.E.length) x C.E fun Q => maF b x Q t2 fun D => maF b x t3 t1 fun m =>
      rdF (-(q.e + 1 : ℕ) + m.lo) ((q.e + 1 : ℕ) + m.hi) (0 + m.e) fun m => rdF (m.lo + -(s.e + q.e : ℕ)) (m.hi + (s.e + q.e : ℕ)) (m.e + 0) fun m =>
        rdF (max 0 (loP 128 x x)) (hiP 128 x x) (erP 128 x x) fun y => maF b y P m fun l =>
          forceZ (s.lo + l.lo - (s.e + 2 * q.e + 2 : ℕ)) fun lo => forceZ (s.hi + l.hi + (s.e + 2 * q.e + 2 : ℕ)) fun hi => forceN (mg s.lo s.hi + s.e) fun H =>
            forceZ (D.lo + t3.lo) fun dl => forceZ (D.hi + t3.hi) fun dh => forceN (D.e + mg t3.lo t3.hi) fun de => some ⟨lo, hi, H, l, dl, dh, de⟩
  | _ => none

private theorem addI_rd (a c : IV) : addI 128 a c = rdV 128 (a.lo + c.lo) (a.hi + c.hi) (a.e + c.e) := rfl

theorem airF_eq (b : Bool) : ∀ (C : AirC) (x : IV), airF b C x = airI b C x
  | ⟨[], _⟩, _ => rfl
  | ⟨[_], _⟩, _ => rfl
  | ⟨[_, _], _⟩, _ => rfl
  | ⟨[_, _, _], _⟩, _ => rfl
  | ⟨_ :: _ :: _ :: _ :: _, _⟩, _ => by
    simp only [airF, airI, muF_eq, maF_eq, rdF_eq, esF_eq, forceZ_eq, forceN_eq, addI_rd, horI, sqI]

/-- The box from `w₀/2^20` on, `s/2^20` wide, for `t = p/64 + w`: all the classes of `gs` whose `t` it may hold. -/
def boxOK (b : Bool) (ρ f fd L : ℕ) (C : AirC) (p w₀ s : ℤ) (gs : List (Cls × Grp)) : Bool :=
  match airF b C ⟨w₀ * 2 ^ 108 - 2 ^ 90, (w₀ + s) * 2 ^ 108 + 2 ^ 90, 0⟩ with
  | some r => forceZ (p * 2 ^ 14 + w₀ - 1) fun a => forceZ (p * 2 ^ 14 + w₀ + s + 1) fun c => forceN (mg a c) fun tm =>
    forceN (if 262145 < a ∨ c < -262145 then 1 else 2) fun w =>
      gs.all fun g => decide ((g.1.top : ℤ) < a) || decide (c < -(g.1.bot : ℤ)) || test ρ f fd L g.1 g.2 r tm w
  | none => false

/-- `m` boxes from `w₀` on. -/
def boxes (b : Bool) (ρ f fd L : ℕ) (C : AirC) (p s : ℤ) (gs : List (Cls × Grp)) : ℕ → ℤ → Bool
  | 0, _ => true
  | m + 1, w₀ => boxOK b ρ f fd L C p w₀ s gs && forceZ (w₀ + s) fun w₀ => boxes b ρ f fd L C p s gs m w₀

/-- A cell of `σ` does not meet `t ∈ [a, c]/2^20`. -/
def Mc.far (r : Mc) (k : Cls) (a c : ℤ) : Bool :=
  decide (max (r.c.s₁ * k.tl) (r.c.s₁ * k.th) < a * 2 ^ 20) || decide (c * 2 ^ 20 < min (r.c.s₀ * k.tl) (r.c.s₀ * k.th))

/-- What `Grp` says holds for a cell of `σ`. -/
def Mc.within (r : Mc) (k : Cls) (G : Grp) : Bool :=
  Nat.ble r.rH G.rH && Nat.ble r.rP G.rP && Nat.ble (2 ^ 65 + (abT₀ r.g r.q).2.2.2.1 / 2 ^ 99 + 1) G.a && Nat.ble (3 * 2 ^ 73 + (abT₀ r.g r.q).2.2.2.2 / 2 ^ 99 + 1) G.b &&
    decide (G.X * r.c.Sh ≤ (k.tl * 2 ^ 20 : ℕ)) &&
    decide (max (G.pl * k.tl) (G.pl * k.th) ≤ min (min (r.c.cl * r.c.Sl) (r.c.cl * r.c.Sh)) (min (r.c.ch * r.c.Sl) (r.c.ch * r.c.Sh)) * 2 ^ 20) &&
    decide (max (max (r.c.cl * r.c.Sl) (r.c.cl * r.c.Sh)) (max (r.c.ch * r.c.Sl) (r.c.ch * r.c.Sh)) * 2 ^ 20 ≤ min (G.ph * k.tl) (G.ph * k.th))

/-- `G` is right for the class `k` and `t ∈ [a, c]/2^20`. -/
def grpOK (tab : List Mc) (a c : ℤ) (g : Cls × Grp) : Bool := tab.all fun r => r.far g.1 a c || r.within g.1 g.2

/-- The cubes of the bounds of `θ`, `θ³ = 2n²`, and of `n^(-4/3)`, and the edge. -/
def Cls.ok (k : Cls) : Bool :=
  Nat.ble 16 k.n₀ && Nat.ble k.n₀ k.n₁ && Nat.ble (k.tl ^ 3) (2 ^ 61 * k.n₀ ^ 2) && Nat.ble (2 ^ 61 * k.n₁ ^ 2) (k.th ^ 3) && Nat.ble (2 ^ 120) (k.q ^ 3 * k.n₀ ^ 4) && Nat.ble k.q (2 ^ 35) &&
    (Nat.ble 5308416 k.bot || Nat.ble (640575 * k.th) (k.bot * 2 ^ 20)) && decide (Trans.top k.n₁ * 2 ^ 20 ≤ k.top) && Nat.ble k.th (2 ^ 50) && Nat.ble k.B (2 ^ 30)

/-- A row of the table with its boxes: `m` of width `s/2^20` in each of four parts from `w₀/2^20` on, the center `p/64`. -/
structure Row where
  i : ℕ
  p : ℤ
  f : ℕ
  fd : ℕ
  L : ℕ
  s : ℤ
  m : ℕ
  C : AirC
  g : List (List Grp)

/-- Half the width of a row, in units of `2^-20`. -/
def Row.w (r : Row) : ℤ := 2 * r.m * r.s

/-- The center of a row, in units of `1/64`. -/
def rowP (i : ℕ) : ℤ := if i < 33 then 25 * i - 320 else 27 * i - 1200

def Row.base (ks : List Cls) (tab : List Mc) (r : Row) : Bool :=
  decide (airC r.i = some r.C) && decide (airL r.i = r.L) && Nat.ble 1 r.m && decide (r.w = if r.i < 33 then 204800 else 221184) &&
    decide (r.p ≤ rowP r.i) && decide (rowP r.i ≤ r.p) && Nat.beq r.g.length 4 && (List.range 4).all fun k =>
    Nat.beq (r.g.getD k []).length ks.length &&
      forceZ (r.p * 2 ^ 14 - r.w + k * r.m * r.s - 2) fun a => forceZ (r.p * 2 ^ 14 - r.w + (k + 1) * r.m * r.s + 2) fun c => (ks.zip (r.g.getD k [])).all (grpOK tab a c)

def Row.box (ks : List Cls) (b : Bool) (ρ : ℕ) (r : Row) (k : ℕ) : Bool :=
  boxes b ρ r.f r.fd r.L r.C r.p r.s (ks.zip (r.g.getD k [])) r.m (-r.w + k * r.m * r.s)

end Mathri.Special.BesselN.F64
