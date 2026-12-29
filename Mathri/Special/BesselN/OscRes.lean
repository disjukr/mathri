/-
The residual of the oscillating form from integer coefficients: with `a = α·u`, `b = β·g` and `P = Σ M_ij·a^i·b^j/2^50` (`polM`),
`4X·2^50·rs` is a polynomial in `a` and `b` with integer coefficients (`zM`), `X = α·cu = β·cg`, and `Mathri.Special.BesselN.Box` bounds it (`resOK`).
-/
module

public import Mathri.Special.BesselN.Box
public import Mathri.Special.BesselN.OscErr

@[expose] public section

namespace Mathri.Special.BesselN

def polR (α β : ℚ) (i : ℕ) : ℕ → List ℤ → Pol
  | _, [] => []
  | j, m :: r => ((m * α ^ i * β ^ j / 2 ^ 50 : ℚ), i, j) :: polR α β i (j + 1) r

/-- The polynomial of a matrix. -/
def polM (α β : ℚ) : ℕ → List (List ℤ) → Pol
  | _, [] => []
  | i, r :: M => polR α β i 0 r ++ polM α β (i + 1) M

def rowF (f : ℕ → ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | e, m :: r => f e * m :: rowF f (e + 3) r

/-- `f (i + 3j)·M_ij`. -/
def matF (f : ℕ → ℤ) : ℕ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | e, r :: M => rowF f e r :: matF f (e + 1) M

theorem pe_cons (k : ℕ) (t : ℚ × ℕ × ℕ) (p : Pol) (u g : ℝ) :
    pe k (t :: p) u g = (t.1 : ℝ) * ((t.2.1 : ℝ) + 3 * t.2.2) ^ k * u ^ t.2.1 * g ^ t.2.2 + pe k p u g := by simp [pe]

theorem pe_app (k : ℕ) (p q : Pol) (u g : ℝ) : pe k (p ++ q) u g = pe k p u g + pe k q u g := by simp [pe]

theorem polR_pe (α β : ℚ) (k i : ℕ) (u g : ℝ) : ∀ (r : List ℤ) (j : ℕ),
    2 ^ 50 * pe k (polR α β i j r) u g = (α * u) ^ i * (β * g) ^ j * ev1 (β * g) (rowF (fun e => (e : ℤ) ^ k) (i + 3 * j) r)
  | [], j => by simp [polR, pe, rowF, ev1]
  | m :: r, j => by
    have ih := polR_pe α β k i u g r (j + 1)
    rw [polR, pe_cons, mul_add, ih, rowF, ev1, show i + 3 * (j + 1) = i + 3 * j + 3 by ring]
    push_cast; ring

theorem polM_pe (α β : ℚ) (k : ℕ) (u g : ℝ) : ∀ (M : List (List ℤ)) (i : ℕ),
    2 ^ 50 * pe k (polM α β i M) u g = (α * u) ^ i * ev2 (α * u) (β * g) (matF (fun e => (e : ℤ) ^ k) i M)
  | [], i => by simp [polM, pe, matF, ev2]
  | r :: M, i => by
    rw [polM, pe_app, mul_add, polR_pe, polM_pe α β k u g M (i + 1), matF, ev2]; ring_nf

theorem rowF_ev (A B C : ℤ) (b : ℝ) : ∀ (r : List ℤ) (e : ℕ), ev1 b (rowF (fun e => A * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 1 + C * (e : ℤ) ^ 0) e r) =
    A * ev1 b (rowF (fun e => (e : ℤ) ^ 2) e r) + B * ev1 b (rowF (fun e => (e : ℤ) ^ 1) e r) + C * ev1 b (rowF (fun e => (e : ℤ) ^ 0) e r)
  | [], _ => by simp [rowF, ev1]
  | m :: r, e => by simp only [rowF, ev1, rowF_ev A B C b r (e + 3)]; push_cast; ring

theorem matF_ev (A B C : ℤ) (a b : ℝ) : ∀ (M : List (List ℤ)) (e : ℕ),
    ev2 a b (matF (fun e => A * (e : ℤ) ^ 2 + B * (e : ℤ) ^ 1 + C * (e : ℤ) ^ 0) e M) =
      A * ev2 a b (matF (fun e => (e : ℤ) ^ 2) e M) + B * ev2 a b (matF (fun e => (e : ℤ) ^ 1) e M) + C * ev2 a b (matF (fun e => (e : ℤ) ^ 0) e M)
  | [], _ => by simp [matF, ev2]
  | r :: M, e => by simp only [matF, ev2, rowF_ev A B C b r e, matF_ev A B C a b M (e + 1)]; ring

/-- `x + σ·y`. -/
def ad1 (σ : ℤ) : List ℤ → List ℤ → List ℤ
  | [], q => q.map (σ * ·)
  | p, [] => p
  | x :: p, y :: q => (x + σ * y) :: ad1 σ p q

def ad2 (σ : ℤ) : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], N => N.map (ad1 σ [])
  | M, [] => M
  | r :: M, s :: N => ad1 σ r s :: ad2 σ M N

theorem ad1_ev (σ : ℤ) (x : ℝ) : ∀ p q : List ℤ, ev1 x (ad1 σ p q) = ev1 x p + σ * ev1 x q
  | [], q => by
    rw [ad1, ev1, zero_add]
    induction q with
    | nil => simp [ev1]
    | cons c q ih => rw [List.map_cons, ev1, ih, ev1]; push_cast; ring
  | c :: p, [] => by simp [ad1, ev1]
  | c :: p, d :: q => by rw [ad1, ev1, ad1_ev σ x p q, ev1, ev1]; push_cast; ring

theorem ad2_ev (σ : ℤ) (a b : ℝ) : ∀ M N : List (List ℤ), ev2 a b (ad2 σ M N) = ev2 a b M + σ * ev2 a b N
  | [], N => by
    rw [ad2, ev2, zero_add]
    induction N with
    | nil => simp [ev2]
    | cons c q ih => rw [List.map_cons, ev2, ih, ev2, ad1_ev, ev1]; ring
  | c :: p, [] => by simp [ad2, ev2]
  | c :: p, d :: q => by rw [ad2, ev2, ad2_ev σ a b p q, ev2, ev2, ad1_ev]; ring

def pad (m : ℕ) (r : List ℤ) : List ℤ := r ++ List.replicate (m - r.length) 0

theorem pad_ev (m : ℕ) (x : ℝ) (r : List ℤ) : ev1 x (pad m r) = ev1 x r := by
  have z : ∀ k : ℕ, ev1 x (List.replicate k 0) = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, ev1, ih]; simp
  rw [pad]
  induction r with
  | nil => simp [z, ev1]
  | cons c r ih =>
    have : ∀ k, ev1 x (r ++ List.replicate k 0) = ev1 x r := fun k => by
      clear ih
      induction r with
      | nil => simp [z, ev1]
      | cons c r ih => rw [List.cons_append, ev1, ih, ev1]
    rw [List.cons_append, ev1, this, ev1]

theorem pad2_ev (m : ℕ) (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map (pad m)) = ev2 a b M
  | [] => rfl
  | r :: M => by rw [List.map_cons, ev2, pad_ev, pad2_ev m a b M, ev2]

theorem shift_ev (a b : ℝ) : ∀ M : List (List ℤ), ev2 a b (M.map (0 :: ·)) = b * ev2 a b M
  | [] => by simp [ev2]
  | r :: M => by rw [List.map_cons, ev2, shift_ev a b M, ev2, ev1]; push_cast; ring

/-- `4X·2^50·rs s`, `X = α·cu = β·cg`. -/
def zM (cu cg X s : ℤ) (P Q : List (List ℤ)) : List (List ℤ) :=
  ad2 1 ([] :: matF (fun e => 4 * cu * (e : ℤ) ^ 2 + 4 * cu * (e : ℤ) ^ 1 + cu * (e : ℤ) ^ 0) 0 P)
    (ad2 (4 * X * s) ((matF (fun e => 4 * cg * (e : ℤ) ^ 2 + 12 * cg * (e : ℤ) ^ 1 + 5 * cg * (e : ℤ) ^ 0) 0 P).map (0 :: ·))
      (matF (fun e => (e : ℤ) ^ 1) 0 Q))

theorem zM_ev {α β : ℚ} {cu cg X : ℤ} (h1 : α * cu = X) (h2 : β * cg = X) (s : ℤ) (P Q : List (List ℤ)) (u g : ℝ) :
    ev2 (α * u) (β * g) (zM cu cg X s P Q) = 4 * X * (2 ^ 50 * rs s (polM α β 0 P) (polM α β 0 Q) u g) := by
  have p0 := polM_pe α β 0 u g P 0
  have p1 := polM_pe α β 1 u g P 0
  have p2 := polM_pe α β 2 u g P 0
  have q1 := polM_pe α β 1 u g Q 0
  have h1 : (α : ℝ) * cu = X := by exact_mod_cast h1
  have h2 : (β : ℝ) * cg = X := by exact_mod_cast h2
  rw [pow_zero, one_mul] at p0 p1 p2 q1
  rw [zM, ad2_ev, ad2_ev, shift_ev, ev2, ev1, matF_ev, matF_ev, ← p0, ← p1, ← p2, ← q1, rs]
  push_cast
  linear_combination 2 ^ 50 * u * (4 * pe 2 (polM α β 0 P) u g + 4 * pe 1 (polM α β 0 P) u g + pe 0 (polM α β 0 P) u g) * h1 +
    2 ^ 50 * g * (4 * pe 2 (polM α β 0 P) u g + 12 * pe 1 (polM α β 0 P) u g + 5 * pe 0 (polM α β 0 P) u g) * h2

/-- The matrix of `4X·2^50·(e·(u + g) + σ·rs s)`, `e = K/2^50`, with rows of `m`. -/
def resM (m : ℕ) (cu cg X K σ s : ℤ) (P Q : List (List ℤ)) : List (List ℤ) :=
  (ad2 σ [[0, 4 * cg * K], [4 * cu * K]] (zM cu cg X s P Q)).map (pad m)

/-- The certificate of `Res (K/2^50) (1/α) (1/β)`. -/
def resOK (m : ℕ) (D : ℤ) (E : List ℤ) (cu cg X K : ℤ) (P Q : List (List ℤ)) : Bool :=
  (nnOK m D E (resM m cu cg X K 1 2 P Q) && nnOK m D E (resM m cu cg X K (-1) 2 P Q)) &&
    (nnOK m D E (resM m cu cg X K 1 (-2) Q P) && nnOK m D E (resM m cu cg X K (-1) (-2) Q P))

theorem resOK_spec {α β : ℚ} {cu cg X : ℤ} (h1 : α * cu = X) (h2 : β * cg = X) (hα : 0 < α) (hβ : 0 < β) (hX : 0 < X)
    {m : ℕ} {D : ℤ} {E : List ℤ} {K : ℤ} {P Q : List (List ℤ)} (h : resOK m D E cu cg X K P Q = true) :
    Res (K / 2 ^ 50) (1 / α) (1 / β) (polM α β 0 P) (polM α β 0 Q) := by
  intro u g u0 u1 g0 g1
  have a0 : (0 : ℝ) < α := by exact_mod_cast hα
  have b0 : (0 : ℝ) < β := by exact_mod_cast hβ
  have X0 : (0 : ℝ) < X := by exact_mod_cast hX
  have h1' : (α : ℝ) * cu = X := by exact_mod_cast h1
  have h2' : (β : ℝ) * cg = X := by exact_mod_cast h2
  rw [le_div_iff₀ a0] at u1
  rw [le_div_iff₀ b0] at g1
  simp only [resOK, resM, Bool.and_eq_true] at h
  have key : ∀ (σ : ℤ) (Z : List (List ℤ)) (R : ℝ), ev2 (α * u) (β * g) Z = 4 * X * (2 ^ 50 * R) →
      nnOK m D E ((ad2 σ [[0, 4 * cg * K], [4 * cu * K]] Z).map (pad m)) = true → 0 ≤ K / 2 ^ 50 * (u + g) + σ * R := fun σ Z R e hn => by
    have n := nnOK_spec hn (a := α * u) (b := β * g) (by positivity) (by linarith only [u1]) (by positivity) (by linarith only [g1])
    rw [pad2_ev, ad2_ev, e] at n
    simp only [ev2, ev1] at n
    push_cast at n
    refine (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 4 * X * 2 ^ 50)).1 ?_
    refine n.trans (le_of_eq ?_)
    linear_combination 4 * K * g * h2' + 4 * K * u * h1'
  have e1 := zM_ev h1 h2 2 P Q u g
  have e2 := zM_ev h1 h2 (-2) Q P u g
  push_cast at e1 e2
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  have a := key 1 _ _ e1 a
  have b := key (-1) _ _ e1 b
  have c := key 1 _ _ e2 c
  have d := key (-1) _ _ e2 d
  push_cast at a b c d
  constructor <;> rw [abs_le] <;> constructor
  · linarith only [a]
  · linarith only [b]
  · linarith only [c]
  · linarith only [d]

theorem pe_zero (α β : ℚ) (M : List (List ℤ)) (c : ℤ) (r : List ℤ) : 2 ^ 50 * pe 0 (polM α β 0 ((c :: r) :: M)) 0 0 = (c : ℝ) := by
  rw [polM_pe]; simp [matF, rowF, ev2, ev1]

end Mathri.Special.BesselN
