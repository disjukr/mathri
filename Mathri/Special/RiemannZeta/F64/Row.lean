/-
A row of the table of the binary64 `riemann_zeta`, and what the kernel checks of it: `nCell`, 26 words for
`c < 0`, and `pCell`, 17 words for `c ≥ 0`. The polynomials with their factor `e^(λh - 4)`, as integers in units
of `2^-K`, are compared with the zeta function by `Mathri.Special.RiemannZeta.Check`, and for `c` far below 0 by
`Mathri.Special.RiemannZeta.Chain` (`rCell`); the rounding errors are those of `Mathri.Special.RiemannZeta.F64.Ops`.
-/
module

public import Mathri.Special.RiemannZeta.Check
public import Mathri.Special.RiemannZeta.Chain
public import Mathri.Special.RiemannZeta.Words
public import Mathri.Special.RiemannZeta.F64.Edge
public import Mathri.Special.RiemannZeta.F64.Ops

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.Poly Mathri.F64 Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The polynomials as integers -/

/-- `R` from its words: the pairs are added. -/
def combN : List ℤ → List ℤ
  | a :: b :: c :: d :: e :: t => (a + b) :: c :: (d + e) :: t
  | _ => []

/-- `P` from its words. -/
def combP : List ℤ → List ℤ
  | a :: b :: c :: d :: t => (a + b) :: (c + d) :: t
  | _ => []

theorem combN_spec {K : ℕ} {ws : List ℕ} {zs : List ℤ} (h : wordsOK K ws zs = true) (hl : ws.length = 24) (x : ℝ) :
    2 ^ K * polR ws x = ev (combN zs) x := by
  obtain ⟨h1, h2⟩ := wordsOK_get h
  rw [hl] at h1 h2
  have g : ∀ i < 24, 2 ^ K * wv (ws.getD i 0) = (zs.getD i 0 : ℤ) := fun i hi => (h2 i hi).2
  unfold polR
  dsimp only
  generalize hA : (fun i => wv (ws.getD i 0)) = A
  have g : ∀ i < 24, 2 ^ K * A i = (zs.getD i 0 : ℤ) := by rw [← hA]; exact g
  have e : ∀ i, wv (ws.getD i 0) = A i := fun i => by rw [← hA]
  simp only [e]
  clear e hA h h2
  match zs, h1 with
  | [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23], _ =>
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23⟩ : 2 ^ K * A 0 = (z0 : ℤ) ∧ 2 ^ K * A 1 = (z1 : ℤ) ∧ 2 ^ K * A 2 = (z2 : ℤ) ∧ 2 ^ K * A 3 = (z3 : ℤ) ∧ 2 ^ K * A 4 = (z4 : ℤ) ∧ 2 ^ K * A 5 = (z5 : ℤ) ∧ 2 ^ K * A 6 = (z6 : ℤ) ∧ 2 ^ K * A 7 = (z7 : ℤ) ∧ 2 ^ K * A 8 = (z8 : ℤ) ∧ 2 ^ K * A 9 = (z9 : ℤ) ∧ 2 ^ K * A 10 = (z10 : ℤ) ∧ 2 ^ K * A 11 = (z11 : ℤ) ∧ 2 ^ K * A 12 = (z12 : ℤ) ∧ 2 ^ K * A 13 = (z13 : ℤ) ∧ 2 ^ K * A 14 = (z14 : ℤ) ∧ 2 ^ K * A 15 = (z15 : ℤ) ∧ 2 ^ K * A 16 = (z16 : ℤ) ∧ 2 ^ K * A 17 = (z17 : ℤ) ∧ 2 ^ K * A 18 = (z18 : ℤ) ∧ 2 ^ K * A 19 = (z19 : ℤ) ∧ 2 ^ K * A 20 = (z20 : ℤ) ∧ 2 ^ K * A 21 = (z21 : ℤ) ∧ 2 ^ K * A 22 = (z22 : ℤ) ∧ 2 ^ K * A 23 = (z23 : ℤ) :=
      ⟨g 0 (by norm_num), g 1 (by norm_num), g 2 (by norm_num), g 3 (by norm_num), g 4 (by norm_num), g 5 (by norm_num), g 6 (by norm_num), g 7 (by norm_num), g 8 (by norm_num), g 9 (by norm_num), g 10 (by norm_num), g 11 (by norm_num), g 12 (by norm_num), g 13 (by norm_num), g 14 (by norm_num), g 15 (by norm_num), g 16 (by norm_num), g 17 (by norm_num), g 18 (by norm_num), g 19 (by norm_num), g 20 (by norm_num), g 21 (by norm_num), g 22 (by norm_num), g 23 (by norm_num)⟩
    simp only [combN, ev, mul_zero, add_zero]
    push_cast
    linear_combination g0 + g1 + x * g2 + x ^ 2 * g3 + x ^ 2 * g4 + x ^ 3 * g5 + x ^ 4 * g6 + x ^ 5 * g7 + x ^ 6 * g8 + x ^ 7 * g9 + x ^ 8 * g10 + x ^ 9 * g11 + x ^ 10 * g12 + x ^ 11 * g13 + x ^ 12 * g14 + x ^ 13 * g15 + x ^ 14 * g16 + x ^ 15 * g17 + x ^ 16 * g18 + x ^ 17 * g19 + x ^ 18 * g20 + x ^ 19 * g21 + x ^ 20 * g22 + x ^ 21 * g23

theorem combP_spec {K : ℕ} {ws : List ℕ} {zs : List ℤ} (h : wordsOK K ws zs = true) (hl : ws.length = 17) (x : ℝ) :
    2 ^ K * polP ws x = ev (combP zs) x := by
  obtain ⟨h1, h2⟩ := wordsOK_get h
  rw [hl] at h1 h2
  have g : ∀ i < 17, 2 ^ K * wv (ws.getD i 0) = (zs.getD i 0 : ℤ) := fun i hi => (h2 i hi).2
  unfold polP
  dsimp only
  generalize hA : (fun i => wv (ws.getD i 0)) = A
  have g : ∀ i < 17, 2 ^ K * A i = (zs.getD i 0 : ℤ) := by rw [← hA]; exact g
  have e : ∀ i, wv (ws.getD i 0) = A i := fun i => by rw [← hA]
  simp only [e]
  clear e hA h h2
  match zs, h1 with
  | [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16], _ =>
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ : 2 ^ K * A 0 = (z0 : ℤ) ∧ 2 ^ K * A 1 = (z1 : ℤ) ∧ 2 ^ K * A 2 = (z2 : ℤ) ∧ 2 ^ K * A 3 = (z3 : ℤ) ∧ 2 ^ K * A 4 = (z4 : ℤ) ∧ 2 ^ K * A 5 = (z5 : ℤ) ∧ 2 ^ K * A 6 = (z6 : ℤ) ∧ 2 ^ K * A 7 = (z7 : ℤ) ∧ 2 ^ K * A 8 = (z8 : ℤ) ∧ 2 ^ K * A 9 = (z9 : ℤ) ∧ 2 ^ K * A 10 = (z10 : ℤ) ∧ 2 ^ K * A 11 = (z11 : ℤ) ∧ 2 ^ K * A 12 = (z12 : ℤ) ∧ 2 ^ K * A 13 = (z13 : ℤ) ∧ 2 ^ K * A 14 = (z14 : ℤ) ∧ 2 ^ K * A 15 = (z15 : ℤ) ∧ 2 ^ K * A 16 = (z16 : ℤ) :=
      ⟨g 0 (by norm_num), g 1 (by norm_num), g 2 (by norm_num), g 3 (by norm_num), g 4 (by norm_num), g 5 (by norm_num), g 6 (by norm_num), g 7 (by norm_num), g 8 (by norm_num), g 9 (by norm_num), g 10 (by norm_num), g 11 (by norm_num), g 12 (by norm_num), g 13 (by norm_num), g 14 (by norm_num), g 15 (by norm_num), g 16 (by norm_num)⟩
    simp only [combP, ev, mul_zero, add_zero]
    push_cast
    linear_combination g0 + g1 + x * g2 + x * g3 + x ^ 2 * g4 + x ^ 3 * g5 + x ^ 4 * g6 + x ^ 5 * g7 + x ^ 6 * g8 + x ^ 7 * g9 + x ^ 8 * g10 + x ^ 9 * g11 + x ^ 10 * g12 + x ^ 11 * g13 + x ^ 12 * g14 + x ^ 13 * g15 + x ^ 14 * g16

/-- The model of `e^(λx - 4)`, `L` the integer of `λ`: the square of `e^(λx/2)·e^-2`. -/
def expM (K : ℕ) (L : ℤ) (n D : ℕ) : IMod :=
  iforce (iexp K (-(L / 2)) n) fun a => iforce (iexp K (2 * 2 ^ K) n) fun c =>
    iforce (itake D (imulK K a ⟨[c.p.sum], c.e⟩)) fun b => itake D (imulK K b b)

private theorem ev_one : ∀ p : List ℤ, ev p 1 = (p.sum : ℤ)
  | [] => by simp [ev]
  | a :: p => by simp [ev, ev_one p]

theorem expM_ok {K : ℕ} {L : ℤ} {la : ℝ} (hL : 2 ^ K * la = L) (hl : |la| ≤ 63 / 16) {n D : ℕ} (hn : 5 ≤ n) :
    IOk K (fun x => Real.exp (la * x - 4)) (expM K L n D) := by
  have h2 : 2 * (L / 2) ≤ L ∧ L ≤ 2 * (L / 2) + 1 := by omega
  have h3 : (2 : ℝ) * (L / 2 : ℤ) ≤ L ∧ (L : ℝ) ≤ 2 * (L / 2 : ℤ) + 1 := by exact_mod_cast h2
  have hl' := abs_le.1 hl
  have a1 := iexp_ok (K := K) (L := -(L / 2)) (l := -(la / 2)) (by
    push_cast [Int.cast_neg]
    rw [abs_le]
    have e : (2 : ℝ) ^ K * -(la / 2) = -(L / 2) := by rw [← hL]; ring
    rw [e]
    constructor <;> linarith only [h3.1, h3.2]) (by rw [abs_neg, abs_le]; constructor <;> linarith only [hl'.1, hl'.2]) hn
  have c1 := iexp_ok (K := K) (L := 2 * 2 ^ K) (l := 2) (by push_cast; rw [mul_comm, sub_self, abs_zero]; exact zero_le_one)
    (by norm_num) hn 1 (by norm_num)
  dsimp only at c1
  rw [ev_one] at c1
  have c2 : IOk K (fun _ => Real.exp (-(1 * 2))) ⟨[(iexp K (2 * 2 ^ K) n).p.sum], (iexp K (2 * 2 ^ K) n).e⟩ := iconst_ok c1
  have b := itake_ok D (imulK_ok a1 c2)
  simp only [expM, iforce_eq]
  refine (itake_ok D (imulK_ok b b)).congr fun x _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## The rows `c < 0` -/

/-- The certificate of a row: sizes; `S = 2^s`; the terms and the degree of the exponential; the polynomial `V` near
`2^(K+Q)·x/((s-1)·ζ(s))`, and bounds; `κ` and `ε`, the errors of the arithmetic and of `R` in units of `2^-60`. -/
structure NCrt where
  Z : Sz
  s : ℕ
  n : ℕ
  D : ℕ
  V : List ℤ
  Q : ℕ
  r : ℕ
  B1 : ℕ
  B2 : ℕ
  κ : ℕ
  ε : ℕ

/-- The certificate of a row that is compared with the model of `χ`: `K`, `s`, `n`, `D`, `κ`, `ε` as above, `m` the terms of
the exponentials and `J` those of the series of `ζ(1-s)`, `V` near `2^Q` over the model, `d1` and `d2` the
coefficients that `supT` takes to the Chebyshev basis. -/
structure RCrt where
  K : ℕ
  s : ℕ
  n : ℕ
  D : ℕ
  m : ℕ
  J : ℕ
  V : List ℤ
  Q : ℕ
  d1 : ℕ
  d2 : ℕ
  B1 : ℕ
  B2 : ℕ
  κ : ℕ
  ε : ℕ

/-- The integers of `ζ(c + x)/x`. -/
def nMod (K s n D : ℕ) (L : ℤ) (zs : List ℤ) : IMod :=
  itake D (imulK K ⟨smul (2 ^ s) (combN zs), 0⟩ (expM K L n D))

/-- The words of the row `i`, their integers, and the model of `ζ(c + x)/x` that `chk` checks. -/
def nWords (K s n D κ ε i : ℕ) (W : List ℕ) (chk : IMod → Bool) : Bool :=
  forceZ (wz K (W.getD 1 0)) fun L => force ((W.drop 2).map (wz K)) fun zs =>
    decide (W.length = 26 ∧ i < 134 ∧ 5 ≤ n ∧ κ + ε ≤ 44) &&
    decodes (W.getD 0 0) (2 ^ s) && decodes (W.getD 1 0) (mkRat L (2 ^ K)) &&
    decide (2 ^ K ≤ 2 ^ 10 * L.natAbs ∧ 16 * L.natAbs ≤ 63 * 2 ^ K) && wordsOK K (W.drop 2) zs &&
    nOK (W.drop 2) κ && iforce (nMod K s n D L zs) chk

/-- What a row `c < 0` promises. -/
def NegGood (i : ℕ) (W : List ℕ) : Prop := ∃ s κ ε : ℕ,
  nOK (W.drop 2) κ = true ∧ κ + ε ≤ 44 ∧
    (Fin64 (SL.word (W.getD 0 0)) ∧ wv (W.getD 0 0) = 2 ^ s) ∧
    (Fin64 (SL.word (W.getD 1 0)) ∧ 1 / 2 ^ 10 ≤ |wv (W.getD 1 0)| ∧ |wv (W.getD 1 0)| ≤ 63 / 16) ∧
    ∀ x : ℝ, |x| ≤ 1 → |x * (2 ^ s * polR (W.drop 2) x * Real.exp (wv (W.getD 1 0) * x - 4)) -
      zetaR (2 * i - 268 + x)| ≤ ε / 2 ^ 60 * |zetaR (2 * i - 268 + x)|

theorem nWords_good {K s n D κ ε i : ℕ} {W : List ℕ} {chk : IMod → Bool} (h : nWords K s n D κ ε i W chk = true)
    (hz : ∀ T y, i < 134 → chk T = true → IOk K y T → ∀ x : ℝ, |x| ≤ 1 →
      |x * y x - zetaR (2 * i - 268 + x)| ≤ ε / 2 ^ 60 * |zetaR (2 * i - 268 + x)|) : NegGood i W := by
  simp only [nWords, forceZ_eq, force_eq, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hi, h2, h10⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩, h9⟩, h8⟩ := h
  set L := wz K (W.getD 1 0)
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  obtain ⟨f0, v0⟩ := of_decodes h3
  obtain ⟨f1, v1⟩ := of_decodes h4
  have v1' : 2 ^ K * wv (W.getD 1 0) = (L : ℝ) := by
    unfold wv; rw [v1, Rat.mkRat_eq_div]; push_cast; field_simp
  have va : 2 ^ K * |wv (W.getD 1 0)| = (L.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← v1', abs_mul, abs_of_pos hK]
  have l0 : 1 / 2 ^ 10 ≤ |wv (W.getD 1 0)| := by
    have : (2 : ℝ) ^ K ≤ 2 ^ 10 * L.natAbs := by exact_mod_cast h5
    rw [← va] at this
    refine le_of_mul_le_mul_left ?_ hK
    linarith only [this]
  have l1 : |wv (W.getD 1 0)| ≤ 63 / 16 := by
    have : (16 : ℝ) * L.natAbs ≤ 63 * 2 ^ K := by exact_mod_cast h6
    rw [← va] at this
    refine le_of_mul_le_mul_left ?_ hK
    linarith only [this]
  refine ⟨s, κ, ε, h9, h10, ⟨f0, by unfold wv; rw [v0]; push_cast; rfl⟩, ⟨f1, l0, l1⟩, ?_⟩
  have hR : IOk K (fun x => 2 ^ s * polR (W.drop 2) x) ⟨smul (2 ^ s) (combN ((W.drop 2).map (wz K))), 0⟩ := by
    intro x _
    dsimp only
    rw [ev_smul, ← combN_spec h7 (by simp [h1])]
    push_cast
    rw [show (2 : ℝ) ^ K * (2 ^ s * polR (W.drop 2) x) - 2 ^ s * (2 ^ K * polR (W.drop 2) x) = 0 by ring, abs_zero]
  exact hz _ _ hi h8 (itake_ok D (imulK_ok hR (expM_ok (D := D) v1' l1 h2)))

/-- The check of a row against the Euler–Maclaurin formula. -/
def nCell (E : EmData) (i : ℕ) (W : List ℕ) (C : NCrt) : Bool :=
  nWords C.Z.K C.s C.n C.D C.κ C.ε i W fun T => negOK E 16 C.Z (133 - i) T.p C.V C.Q C.r T.e C.B1 C.B2 C.ε 60

theorem nCell_good {E : EmData} (hE : E.Ok 16) {i : ℕ} {W : List ℕ} {C : NCrt} (h : nCell E i W C = true) :
    NegGood i W := nWords_good h fun T y hi h8 hT x hx => by
  have := negOK_spec hE h8 hx (hT x hx)
  have ej : -(2 * (((133 - i : ℕ) : ℝ) + 1)) = 2 * i - 268 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rwa [ej] at this

/-- The check of a row against the model `G` of `χ(-2n + x)/x`, `r` steps before. -/
def rCell (E : EmData) (DG : ℕ) (A : ℤ) (n r : ℕ) (G : IMod) (i : ℕ) (W : List ℕ) (C : RCrt) : Bool :=
  decide (2 ≤ n ∧ n + r + i = 134 ∧ C.K ≤ E.bits ∧ 5 ≤ C.m + 1 ∧ 1 ≤ C.J ∧ C.J ≤ 16) && nWords C.K C.s C.n C.D C.κ C.ε i W fun T =>
    iforce (iterT C.K DG A r n G) fun G => iforce (zW E C.K C.m C.J (n + r)) fun Z =>
      iforce (imulK C.K G Z) fun B => relI T B C.V C.Q C.d1 C.d2 C.B1 C.B2 C.ε 60

theorem rCell_good {E : EmData} (hE : E.Ok 16) {DG : ℕ} {A : ℤ} {n r : ℕ} {G : IMod} {i : ℕ} {W : List ℕ} {C : RCrt}
    (hA : |2 ^ C.K * (1 / (4 * Real.pi ^ 2)) - A| ≤ 1) (hG : GOk C.K n G)
    (h : rCell E DG A n r G i W C = true) : NegGood i W := by
  simp only [rCell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h6, h7⟩, h5⟩ := h
  refine nWords_good h5 fun T y hi h8 hT x hx => ?_
  simp only [iforce_eq] at h8
  obtain ⟨f, f1, f2⟩ := iterT_ok (D := DG) hA r n G (by omega) hG
  have hZ := zW_ok hE h6 h7 h3 h4 (n := n + r) (by omega)
  have k := relI_ok h8 hT (imulK_ok f1 hZ) hx
  have e1 : (2 * i - 268 + x : ℝ) = -(2 * ((n + r : ℕ) : ℝ)) + x := by
    have : ((n + r + i : ℕ) : ℝ) = 134 := by exact_mod_cast h2
    push_cast at this ⊢; linarith only [this]
  have e2 := zetaR_chi (n := n + r) (x := x) (by omega) hx
  rw [← f2 x hx] at e2
  rw [e1, e2]
  rw [mul_assoc, ← mul_sub, abs_mul, abs_mul x]
  have := mul_le_mul_of_nonneg_left k (abs_nonneg x)
  linarith only [this]

/-! ## The rows `c ≥ 0` -/

structure PCrt where
  Z : Sz
  r : ℕ
  B1 : ℕ
  B2 : ℕ

/-- The check of the row about `c = 2i`. -/
def pCell (E : EmData) (i : ℕ) (W : List ℕ) (C : PCrt) : Bool :=
  force (W.map (wz C.Z.K)) fun zs => decide (W.length = 17) && wordsOK C.Z.K W zs && pOK W &&
    force (combP zs) fun P =>
      if i = 0 then halfOK E 16 C.Z 1 P C.r C.B1 C.B2 2 62
      else if i = 1 then halfOK E 16 C.Z (-1) P C.r C.B1 C.B2 2 62
      else regOK E 16 C.Z (2 * i) P C.r C.B1 8 62

/-- What a row `c ≥ 0` promises. -/
theorem pCell_spec {E : EmData} (hE : E.Ok 16) {i : ℕ} {W : List ℕ} {C : PCrt} (h : pCell E i W C = true) :
    pOK W = true ∧ ∀ x : ℝ, |x| ≤ 1 → 2 * (i : ℝ) + x ≠ 1 →
      |polP W x - (zetaR (2 * i + x) - 1 / (2 * i + x - 1))| ≤ if i ≤ 1 then 1 / 2 ^ 61 else 1 / 2 ^ 59 := by
  simp only [pCell, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h3, fun x hx hs => ?_⟩
  have hK : (0 : ℝ) < 2 ^ C.Z.K := by positivity
  have hp : polP W x = ev (combP (W.map (wz C.Z.K))) x / 2 ^ C.Z.K := by
    rw [← combP_spec h2 h1]; field_simp
  have e61 : (1 : ℝ) / 2 ^ 61 = ((2 : ℕ) : ℝ) / 2 ^ 62 := by norm_num
  have e59 : (1 : ℝ) / 2 ^ 59 = ((8 : ℕ) : ℝ) / 2 ^ 62 := by norm_num
  rw [hp]
  by_cases j0 : i = 0
  · rw [ite_eq_left j0] at h4
    have hc : 2 * (i : ℝ) = 1 - ((1 : ℤ) : ℝ) := by rw [j0]; norm_num
    rw [ite_eq_left (by omega), e61]
    rw [hc] at hs ⊢
    exact halfOK_spec hE h4 hx hs
  · rw [ite_eq_right j0] at h4
    by_cases j1 : i = 1
    · rw [ite_eq_left j1] at h4
      have hc : 2 * (i : ℝ) = 1 - ((-1 : ℤ) : ℝ) := by rw [j1]; norm_num
      rw [ite_eq_left (by omega), e61]
      rw [hc] at hs ⊢
      exact halfOK_spec hE h4 hx hs
    · rw [ite_eq_right j1] at h4
      have hc : 2 * (i : ℝ) = ((2 * i : ℕ) : ℝ) := by push_cast; ring
      rw [ite_eq_right (by omega), e59, hc]
      exact regOK_spec hE h4 hx

end Mathri.Special.RiemannZeta.F64
