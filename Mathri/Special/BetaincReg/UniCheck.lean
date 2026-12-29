/-
The checks of the uniform form (`Mathri.Special.BetaincReg.UniData`) on boxes, by the kernel, as inequalities between
polynomials in `c`, `m` and `w`:

* `y_ok`: `(y - w·y')·(1-m·w)·(1-w²) = y³`, the differential equation of `|w|·√(2/(c·E))`, within `2^-30·y³`;
* `s_ok`: `2G·(1-m·w) - 2y - c·(1-m·w)·(1-w²)·S' + 4w·S`, which is `0` for the exact `S`, within `9/2^30` of its first term;
* `e_ok`: with `P/Q` the fraction of 8 terms (`edge`), `Φ = G·P/Q` at `w = -1/3` and `J = Φ - S`, the equation
  `18y²c²·J' + (4 + 9c·y²)·J = 6y` in `c`, within `(4 + 9c·y²)·9/2^30·(3+m)/3`, and `Φ ≥ 1.07·(3+m)/3`.
-/
module

public import Mathri.Special.BetaincReg.UniData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Special.BetaincReg

/-- The computations without derivatives. -/
def Alg.hp (b : Bx) : Alg HP :=
  ⟨hc, fun z H => forceH (hsm z H) id, fun G H => forceH (hadd b G H) id, fun G H => forceH (hmul G H) id, forceH⟩

section
variable {b : Bx} {f g : ℝ → ℝ → ℝ → ℝ} {G H : HP}

theorem hp_c (z : ℤ) : IsH b (fun _ _ _ => Alg.re.c z) ((Alg.hp b).c z) := hc_ok z
theorem hp_sm (z : ℤ) (hH : IsH b f H) : IsH b (fun x y t => Alg.re.sm z (f x y t)) ((Alg.hp b).sm z H) := by
  simp only [Alg.hp, forceH_eq, id]; exact hsm_ok z hH
theorem hp_add (hG : IsH b f G) (hH : IsH b g H) : IsH b (fun x y t => Alg.re.add (f x y t) (g x y t)) ((Alg.hp b).add G H) := by
  simp only [Alg.hp, forceH_eq, id]; exact hadd_ok hG hH
theorem hp_mul (hG : IsH b f G) (hH : IsH b g H) : IsH b (fun x y t => Alg.re.mul (f x y t) (g x y t)) ((Alg.hp b).mul G H) := by
  simp only [Alg.hp, forceH_eq, id]; exact hmul_ok hG hH
theorem hp_fo {β : Type} (H : HP) (k : HP → β) : (Alg.hp b).fo H k = k H := forceH_eq H k
end

section
variable {α : Type} (A : Alg α)

def Alg.sub (x y : α) : α := A.add x (A.sm (-1) y)

/-- `1 - x·y`, `(1 - x·y)·(1 - x²)`. -/
def l1P (x y : α) : α := A.sub (A.c 1) (A.mul x y)
def mP (x y : α) : α := A.mul (l1P A x y) (A.sub (A.c 1) (A.mul x x))

/-- `y³ ± 2^30·((y - w·y')·(1-m·w)·(1-w²) - y³)`, `y` in units of `2^-60`. -/
def yChk (σ : ℤ) (w m y y' : α) : α :=
  A.fo (A.mul y (A.mul y y)) fun y3 =>
    A.add y3 (A.sm (σ * (2 ^ 30 : ℕ)) (A.sub (A.sm (2 ^ 120 : ℕ) (A.mul (A.sub y (A.mul w y')) (mP A w m))) y3))

/-- `9·2G(1-mw) ± 2^30·(2G(1-mw) - 2y - c(1-mw)(1-w²)S' + 4wS)`. -/
def sChk (σ : ℤ) (w m c g y s s' : α) : α :=
  A.fo (A.sm (2 ^ 31 : ℕ) (A.mul g (l1P A w m))) fun a =>
    A.add (A.sm 9 a) (A.sm (σ * (2 ^ 30 : ℕ)) (A.add (A.sub a (A.sm (2 ^ 21 : ℕ) y))
      (A.sub (A.sm 4 (A.mul w s)) (A.mul c (A.mul (mP A w m) s')))))

/-! The fraction at `w = -1/3`: with `κ = c·(1+m)`, `t = 3 + m`, `E_n = 2 + (2n-1)·κ`. -/

def eE (c m : α) (n : ℕ) : α := A.add (A.c 2) (A.sm (2 * n - 1) (A.mul c (A.add (A.c 1) m)))
def e1m (c m : α) (n : ℕ) : α := A.sub (A.c 2) (A.sm n (A.mul c (A.sub (A.c 1) m)))
def e2m (c m : α) (n : ℕ) : α := A.add (A.c 2) (A.sm n (A.mul c (A.add (A.c 1) m)))

/-- `c·t·E_n·E_(n+1)·β_n` and `c²·t²·E_n²·α_n`. -/
def eb (c m : α) (n : ℕ) : α :=
  A.add (A.mul (A.mul (e2m A c m n) (eE A c m n))
      (A.add (A.c 2) (A.mul c (A.add (A.c (3 + 5 * n)) (A.sm (1 + 3 * n) m)))))
    (A.sm n (A.mul (A.mul c (eE A c m (n + 1))) (A.add (A.mul (A.add (A.c 3) m) (eE A c m n)) (A.mul (A.add (A.c 1) m) (e1m A c m n)))))
def ea (c m : α) (n : ℕ) : α :=
  A.sm (n + 1) (A.mul (A.mul (A.mul c (e2m A c m n))
    (A.add (A.c 4) (A.sm n (A.mul (A.mul c (A.add (A.c 1) m)) (A.sub (A.c 1) m))))) (e1m A c m (n + 1)))

/-- `p_n`, `p_(n+1)`, `q_n`, `q_(n+1)`, scaled. -/
def edge {β : Type} (c m : α) : ℕ → (α → α → α → α → β) → β
  | 0, k => A.fo (A.mul (A.add (A.c 3) m) (A.mul (eE A c m 0) (eE A c m 1))) fun p1 => A.fo (eb A c m 0) fun q1 => k (A.c 0) p1 (A.c 1) q1
  | n + 1, k => edge c m n fun p0 p1 q0 q1 =>
    A.fo (eb A c m (n + 1)) fun x => A.fo (A.mul (ea A c m n) (A.mul (eE A c m (n + 2)) (eE A c m n))) fun z =>
      A.fo (A.add (A.mul x p1) (A.mul z p0)) fun p2 => A.fo (A.add (A.mul x q1) (A.mul z q0)) fun q2 => k p1 p2 q1 q2

/-- `(4 + 9c·y²)·(9/2^30)·((3+m)/3)·Q² ± (18y²c²·(Φ' - S') + (4 + 9c·y²)·(Φ - S) - 6y)·Q²` times `2^200`, `H = 2^50·G·P`. -/
def eChk (σ : ℤ) (c m y s s' h h' q q' : α) : α :=
  A.fo (A.mul y y) fun y2 => A.fo (A.mul q q) fun q2 => A.fo (A.add (A.c (4 * 2 ^ 120 : ℕ)) (A.sm 9 (A.mul c y2))) fun k =>
    A.add (A.sm (3 * 2 ^ 50 : ℕ) (A.mul (A.mul k (A.add (A.c 3) m)) q2))
      (A.sm σ (A.sub (A.add
        (A.mul (A.sm 18 (A.mul y2 (A.mul c c))) (A.sub (A.sm (2 ^ 30 : ℕ) (A.sub (A.mul h' q) (A.mul h q'))) (A.mul s' q2)))
        (A.mul k (A.sub (A.sm (2 ^ 30 : ℕ) (A.mul h q)) (A.mul s q2))))
        (A.sm (6 * 2 ^ 140 : ℕ) (A.mul y q2))))

/-- `300·H - 107·2^50·(3+m)·Q`. -/
def fChk (m h q : α) : α := A.sub (A.sm 300 h) (A.sm (107 * 2 ^ 50 : ℕ) (A.mul (A.add (A.c 3) m) q))
end

/-! The kernel's side. -/

def yBox (T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun w => forceD (dy b) fun m => forceD (t2 (Alg.du b) w m yT) fun y =>
    hnn b T (yChk (Alg.hp b) 1 w.v m.v y.v y.d) && hnn b T (yChk (Alg.hp b) (-1) w.v m.v y.v y.d) && hnn b T (hadd b y.v (hc (-1)))

def sBox (T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun w => forceD (dy b) fun m => forceD (dz b) fun c =>
    forceD (t2 (Alg.du b) w m yT) fun y => forceD (t2 (Alg.du b) c m gT) fun g => forceD (t3 (Alg.du b) c w m sT) fun s =>
      hnn b T (sChk (Alg.hp b) 1 w.v m.v c.v g.v y.v s.v s.d) && hnn b T (sChk (Alg.hp b) (-1) w.v m.v c.v g.v y.v s.v s.d)

def eBox (T : ℕ) (b : Bx) : Bool :=
  forceD (dx b) fun c => forceD (dy b) fun m => forceD (dz b) fun w =>
    forceD (t2 (Alg.du b) w m yT) fun y => forceD (t2 (Alg.du b) c m gT) fun g => forceD (t3 (Alg.du b) c w m sT) fun s =>
      edge (Alg.du b) c m 7 fun _ p _ q => forceD ((Alg.du b).mul g p) fun h =>
        hnn b T (eChk (Alg.hp b) 1 c.v m.v y.v s.v s.d h.v h.d q.v q.d) &&
          hnn b T (eChk (Alg.hp b) (-1) c.v m.v y.v s.v s.d h.v h.d q.v q.d) &&
            hnn b T (fChk (Alg.hp b) m.v h.v q.v)

end Mathri.Special.BetaincReg
