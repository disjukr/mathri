/-
The match at the edge `θσ = r⁴` (`Mathri.Special.BesselN.TransEdge`) on a cell of `σ`, by truncated polynomials: `evalT` computes all that the two forms
need, and `edgeK` checks their difference for the constants of one function. `r = R/D`.
-/
module

public import Mathri.Special.BesselN.TayBox
public import Mathri.Special.BesselN.TransRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

open Mathri.Poly (deriv)

/-- The polynomials and values at the edge. -/
structure EV where
  σ : Ta
  S : Ta
  L : Ta
  u : Ta
  g : Ta
  p : Ta
  q : Ta
  p₁ : Ta
  q₁ : Ta
  A : Ta
  B : Ta
  A₁ : Ta
  B₁ : Ta

/-- A guess of a quotient and the numbers of `Ta.divOK`. -/
structure Quo where
  G : List ℤ
  e : ℕ
  d : ℕ
  m : ℕ

/-- The matrices of `P`, `Q` and `(u∂u + 3g∂g)` of them, in `X·u/cu` and `X·g/cg`. -/
structure OPol where
  P : List (List ℤ)
  Q : List (List ℤ)
  P₁ : List (List ℤ)
  Q₁ : List (List ℤ)
  cu : ℕ
  cg : ℕ
  X : ℤ

def OPol.fits (O : OPol) (n : ℕ) : Bool :=
  O.P.all (fun r => Nat.ble r.length n) && O.Q.all (fun r => Nat.ble r.length n) && O.P₁.all (fun r => Nat.ble r.length n) &&
    O.Q₁.all (fun r => Nat.ble r.length n)

def oneT (P : ℕ) : Ta := Ta.con P 1 1

/-- `S` and `L` at the point `s`. -/
def geoT (P N : ℕ) (k : List ℤ) (s : Ta) (qS qL : Quo) (K : Ta → Ta → Bool) : Bool :=
  (Ta.ev P N s (0 :: k)).frc fun Z => (Ta.ev P N s (deriv (0 :: k))).frc fun Z₁ => (Ta.ev P N s (deriv (deriv (0 :: k)))).frc fun Z₂ =>
    ((oneT P).sub (Ta.mul P N Z Z)).frc fun o =>
      Ta.divOK P N Z₁ o qS.G qS.e qS.d qS.m && Ta.divOK P N Z₂ Z₁ qL.G qL.e qL.d qL.m &&
        (((⟨qL.G, qL.e⟩ : Ta)).add ((Ta.mul P N Z ⟨qS.G, qS.e⟩).smul 2)).frc fun L => K ⟨qS.G, qS.e⟩ L

/-- All of `EV`; `eρ` is the error of `1/ρ` around 1. -/
def evalT (T : TPol) (O : OPol) (N n₁ n₂ R D eρ : ℕ) (s₀ s₁ : ℤ) (qS qL : Quo) (K : EV → Bool) : Bool :=
  O.fits n₁ && (T.A.all (fun r => Nat.ble r.length n₂) && T.B.all (fun r => Nat.ble r.length n₂) && (dM T.A).all (fun r => Nat.ble r.length n₂) &&
      (dM T.B).all (fun r => Nat.ble r.length n₂)) &&
    geoT T.P N T.k ⟨[s₀, s₁], 0⟩ qS qL fun S L =>
      (Ta.mul T.P N S ⟨[2 ^ T.P], eρ⟩).frc fun Sk =>
      (Ta.mul T.P N (Ta.mul T.P N Sk ⟨[s₀, s₁], 0⟩) (Ta.con T.P (D ^ 6) (R ^ 6))).frc fun u =>
      (Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N Sk Sk) Sk) (Ta.con T.P (D ^ 6) (2 * R ^ 6))).frc fun g =>
      (Ta.mul T.P N (Ta.con T.P O.X O.cu) u).frc fun a =>
      force2T (Ta.pows T.P N (Ta.mul T.P N (Ta.con T.P O.X O.cg) g) n₁ (oneT T.P)) fun W =>
      (Ta.ev2 T.P N a W O.P).frc fun p => (Ta.ev2 T.P N a W O.Q).frc fun q => (Ta.ev2 T.P N a W O.P₁).frc fun p₁ => (Ta.ev2 T.P N a W O.Q₁).frc fun q₁ =>
      (Ta.mul T.P N (Ta.con T.P 1 262) (((⟨[s₀, s₁], 0⟩ : Ta).smul 200).add (Ta.con T.P 129 1))).frc fun a =>
      force2T (Ta.pows T.P N (Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N ⟨[s₀, s₁], 0⟩ ⟨[s₀, s₁], 0⟩) ⟨[s₀, s₁], 0⟩) (Ta.con T.P (512 * D ^ 12) (R ^ 12)))
        n₂ (oneT T.P)) fun W =>
      (Ta.ev2 T.P N a W T.A).frc fun A => (Ta.ev2 T.P N a W T.B).frc fun B =>
      (Ta.mul T.P N (Ta.con T.P 100 131) (Ta.ev2 T.P N a W (dM T.A))).frc fun A₁ =>
      (Ta.mul T.P N (Ta.con T.P 100 131) (Ta.ev2 T.P N a W (dM T.B))).frc fun B₁ => K ⟨⟨[s₀, s₁], 0⟩, S, L, u, g, p, q, p₁, q₁, A, B, A₁, B₁⟩
where
  /-- `k L`, with the entries evaluated. -/
  force2T : List Ta → (List Ta → Bool) → Bool
  | [], k => k []
  | V :: L, k => V.frc fun V => force2T L fun L => k (V :: L)

theorem force2T_eq (k : List Ta → Bool) (L : List Ta) : evalT.force2T L k = k L := by
  induction L generalizing k with
  | nil => rfl
  | cons V L ih => rw [evalT.force2T, Ta.frc_eq, ih]

/-- What `evalT` hands on, at `σ` with `k₃` for `1/ρ`. -/
structure EVIn (T : TPol) (O : OPol) (R D : ℕ) (E : EV) (y σ k₃ : ℝ) : Prop where
  hσ : TIn T.P E.σ y σ
  hS : TIn T.P E.S y (T.S σ)
  hL : TIn T.P E.L y (T.L σ)
  hu : TIn T.P E.u y (T.S σ * σ * k₃ * (D / R) ^ 6)
  hg : TIn T.P E.g y ((T.S σ * k₃) ^ 3 * (D / R) ^ 6 / 2)
  hp : TIn T.P E.p y (ev2 (O.X / O.cu * (T.S σ * σ * k₃ * (D / R) ^ 6)) (O.X / O.cg * ((T.S σ * k₃) ^ 3 * (D / R) ^ 6 / 2)) O.P / 2 ^ T.P)
  hq : TIn T.P E.q y (ev2 (O.X / O.cu * (T.S σ * σ * k₃ * (D / R) ^ 6)) (O.X / O.cg * ((T.S σ * k₃) ^ 3 * (D / R) ^ 6 / 2)) O.Q / 2 ^ T.P)
  hp₁ : TIn T.P E.p₁ y (ev2 (O.X / O.cu * (T.S σ * σ * k₃ * (D / R) ^ 6)) (O.X / O.cg * ((T.S σ * k₃) ^ 3 * (D / R) ^ 6 / 2)) O.P₁ / 2 ^ T.P)
  hq₁ : TIn T.P E.q₁ y (ev2 (O.X / O.cu * (T.S σ * σ * k₃ * (D / R) ^ 6)) (O.X / O.cg * ((T.S σ * k₃) ^ 3 * (D / R) ^ 6 / 2)) O.Q₁ / 2 ^ T.P)
  hA : TIn T.P E.A y (tf T.P T.A (512 * (σ ^ 3 * (D / R) ^ 12)) σ)
  hB : TIn T.P E.B y (tf T.P T.B (512 * (σ ^ 3 * (D / R) ^ 12)) σ)
  hA₁ : TIn T.P E.A₁ y (tf₁ T.P T.A (512 * (σ ^ 3 * (D / R) ^ 12)) σ)
  hB₁ : TIn T.P E.B₁ y (tf₁ T.P T.B (512 * (σ ^ 3 * (D / R) ^ 12)) σ)

variable {T : TPol} {O : OPol} {y : ℝ}

theorem geoT_ok {N : ℕ} {s : Ta} {σ : ℝ} {qS qL : Quo} {K : Ta → Ta → Bool} (h0 : 0 ≤ y) (h1 : y ≤ 1) (hs : TIn T.P s y σ)
    (H : geoT T.P N T.k s qS qL K = true) : ∃ S L : Ta, K S L = true ∧ TIn T.P S y (T.S σ) ∧ TIn T.P L y (T.L σ) := by
  simp only [geoT, Ta.frc_eq, Bool.and_eq_true] at H
  obtain ⟨⟨h2, h3⟩, h4⟩ := H
  have Z := hs.ev N h0 h1 (0 :: T.k)
  have Z₁ := hs.ev N h0 h1 (deriv (0 :: T.k))
  have Z₂ := hs.ev N h0 h1 (deriv (deriv (0 :: T.k)))
  have o := (TIn.con T.P 1 one_pos y).sub (Z.mul N h0 h1 Z)
  have a := Z₁.div h0 h1 o h2
  have b := (Z₂.div h0 h1 Z₁ h3).add ((Z.mul N h0 h1 a).smul 2)
  refine ⟨_, _, h4, ?_, ?_⟩
  · rw [TPol.S, sL]
    convert a using 1
    simp only [zf]; push_cast; ring
  · rw [TPol.L, lL]
    convert b using 1
    simp only [zf]; push_cast; ring

theorem evalT_ok {N n₁ n₂ R D eρ : ℕ} {s₀ s₁ : ℤ} {qS qL : Quo} {K : EV → Bool} (hR : 0 < R) (hcu : 0 < O.cu) (hcg : 0 < O.cg)
    (H : evalT T O N n₁ n₂ R D eρ s₀ s₁ qS qL K = true) (h0 : 0 ≤ y) (h1 : y ≤ 1) {σ k₃ : ℝ} (hσ : σ = (s₀ + s₁ * y) / 2 ^ T.P)
    (hk : |k₃ - 1| ≤ eρ / 2 ^ T.P) : ∃ E : EV, K E = true ∧ EVIn T O R D E y σ k₃ := by
  simp only [evalT, OPol.fits, force2T_eq, Ta.frc_eq, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, ⟨⟨f5, f6⟩, f7⟩, f8⟩, H⟩ := H
  have s := TIn.pt T.P s₀ s₁ y
  rw [← hσ] at s
  obtain ⟨S, L, H, S', L'⟩ := geoT_ok h0 h1 s H
  have k0 : (2 : ℝ) ^ T.P ≠ 0 := by positivity
  have R0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have k := TIn.near (P := T.P) (K := 2 ^ T.P) (e := eρ) (v := k₃) y (by push_cast; rwa [div_self k0])
  have Sk := S'.mul N h0 h1 k
  have u := (Sk.mul N h0 h1 s).mul N h0 h1 (TIn.con T.P (D ^ 6) (b := R ^ 6) (by positivity) y)
  have g := ((Sk.mul N h0 h1 Sk).mul N h0 h1 Sk).mul N h0 h1 (TIn.con T.P (D ^ 6) (b := 2 * R ^ 6) (by positivity) y)
  rw [show T.S σ * k₃ * σ * (((D ^ 6 : ℤ) : ℝ) / ((R ^ 6 : ℕ) : ℝ)) = T.S σ * σ * k₃ * (D / R) ^ 6 by push_cast; field_simp] at u
  rw [show T.S σ * k₃ * (T.S σ * k₃) * (T.S σ * k₃) * (((D ^ 6 : ℤ) : ℝ) / ((2 * R ^ 6 : ℕ) : ℝ)) = (T.S σ * k₃) ^ 3 * (D / R) ^ 6 / 2 by
    push_cast; field_simp] at g
  have a := (TIn.con T.P O.X hcu y).mul N h0 h1 u
  have W := pows_in N h0 h1 ((TIn.con T.P O.X hcg y).mul N h0 h1 g) n₁ (oneT T.P) 1 (by simpa [oneT] using TIn.con T.P 1 one_pos y)
  have a' := (TIn.con T.P 1 (b := 262) (by norm_num) y).mul N h0 h1 ((s.smul 200).add (TIn.con T.P 129 one_pos y))
  rw [show ((1 : ℤ) : ℝ) / (262 : ℕ) * (((200 : ℤ) : ℝ) * σ + ((129 : ℤ) : ℝ) / (1 : ℕ)) = ta σ by rw [ta]; push_cast; ring] at a'
  have b := ((s.mul N h0 h1 s).mul N h0 h1 s).mul N h0 h1 (TIn.con T.P (512 * D ^ 12) (b := R ^ 12) (by positivity) y)
  rw [show σ * σ * σ * (((512 * D ^ 12 : ℤ) : ℝ) / ((R ^ 12 : ℕ) : ℝ)) = 512 * (σ ^ 3 * (D / R) ^ 12) by push_cast; field_simp] at b
  have W' := pows_in N h0 h1 b n₂ (oneT T.P) 1 (by simpa [oneT] using TIn.con T.P 1 one_pos y)
  have c := TIn.con T.P 100 (b := 131) (by norm_num) y
  refine ⟨_, H, s, S', L', u, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ev2_in N h0 h1 a W _ (by rw [pows_len]; exact f1)
  · exact ev2_in N h0 h1 a W _ (by rw [pows_len]; exact f2)
  · exact ev2_in N h0 h1 a W _ (by rw [pows_len]; exact f3)
  · exact ev2_in N h0 h1 a W _ (by rw [pows_len]; exact f4)
  · exact ev2_in N h0 h1 a' W' _ (by rw [pows_len]; exact f5)
  · exact ev2_in N h0 h1 a' W' _ (by rw [pows_len]; exact f6)
  · have := c.mul N h0 h1 (ev2_in N h0 h1 a' W' (dM T.A) (by rw [pows_len]; exact f7))
    push_cast at this; exact this
  · have := c.mul N h0 h1 (ev2_in N h0 h1 a' W' (dM T.B) (by rw [pows_len]; exact f8))
    push_cast at this; exact this

/-- The differences at the edge, for the cosine and the sine `c`, `s` of the phase and `Q`, `Q'` at `r⁴`, are `K₁/2^P` and `K₂/2^P` at most. -/
def edgeK (P N R D eρ : ℕ) (c s Q Q₁ : Ta) (K₁ K₂ : ℕ) (E : EV) : Bool :=
  (Ta.mul P N ((Ta.mul P N E.p c).sub (Ta.mul P N E.q s)) ⟨[2 ^ P], eρ⟩).frc fun X =>
  (Ta.mul P N E.σ E.σ).frc fun σ₂ =>
  ((Ta.mul P N E.A Q).add (Ta.mul P N (Ta.mul P N (Ta.mul P N E.B Q₁) σ₂) (Ta.con P (D ^ 8) (R ^ 8)))).frc fun F =>
  ((Ta.mul P N (Ta.mul P N (Ta.mul P N (E.A₁.sub (Ta.mul P N E.σ E.B)) Q) E.σ) (Ta.con P (D ^ 4) (R ^ 4))).add
    (Ta.mul P N (E.A.add (Ta.mul P N (Ta.mul P N E.B₁ (Ta.mul P N σ₂ E.σ)) (Ta.con P (D ^ 12) (R ^ 12)))) Q₁)).frc fun F₁ =>
  ((Ta.mul P N (Ta.con P 1 2) E.p).add E.p₁).frc fun p => ((Ta.mul P N (Ta.con P 1 2) E.q).add E.q₁).frc fun q =>
  (Ta.mul P N (E.u.add E.g) ((Ta.mul P N p c).sub (Ta.mul P N q s))).frc fun M => ((Ta.mul P N E.p s).add (Ta.mul P N E.q c)).frc fun W =>
    (X.sub (Ta.mul P N (Ta.con P R D) F)).leOK K₁ &&
      (((Ta.mul P N ⟨[2 ^ P], eρ⟩ ((M.smul (-1)).sub W)).sub (Ta.mul P N (Ta.mul P N (Ta.mul P N E.L E.σ) (Ta.con P (D ^ 6) (2 * R ^ 6))) X)).sub
        (Ta.mul P N (Ta.con P D R) F₁)).leOK K₂

theorem edgeK_ok {P N R D eρ : ℕ} {C S Q Q₁ : Ta} {K₁ K₂ : ℕ} {E : EV} (hR : 0 < R) (hD : 0 < D) (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (H : edgeK P N R D eρ C S Q Q₁ K₁ K₂ E = true) {σ L u g p q p₁ q₁ A B A₁ B₁ c s a a₁ k₁ k₂ : ℝ} (hσ : TIn P E.σ y σ) (hL : TIn P E.L y L)
    (hu : TIn P E.u y u) (hg : TIn P E.g y g) (hp : TIn P E.p y p) (hq : TIn P E.q y q) (hp₁ : TIn P E.p₁ y p₁) (hq₁ : TIn P E.q₁ y q₁)
    (hA : TIn P E.A y A) (hB : TIn P E.B y B) (hA₁ : TIn P E.A₁ y A₁) (hB₁ : TIn P E.B₁ y B₁) (hc : TIn P C y c) (hs : TIn P S y s)
    (ha : TIn P Q y a) (ha₁ : TIn P Q₁ y a₁) (e1 : |k₁ - 1| ≤ eρ / 2 ^ P) (e2 : |k₂ - 1| ≤ eρ / 2 ^ P) :
    |(p * c - q * s) * k₁ - (R : ℝ) / D * (A * a + B * a₁ * σ ^ 2 * ((D : ℝ) / R) ^ 8)| ≤ (K₁ : ℝ) / 2 ^ P ∧
      |k₂ * (-((u + g) * ((p / 2 + p₁) * c - (q / 2 + q₁) * s)) - (p * s + q * c)) - L * σ * ((D : ℝ) / R) ^ 6 / 2 * ((p * c - q * s) * k₁) -
        (D : ℝ) / R * ((A₁ - σ * B) * a * σ * ((D : ℝ) / R) ^ 4 + (A + B₁ * σ ^ 3 * ((D : ℝ) / R) ^ 12) * a₁)| ≤ (K₂ : ℝ) / 2 ^ P := by
  simp only [edgeK, Ta.frc_eq, Bool.and_eq_true] at H
  have k0 : (2 : ℝ) ^ P ≠ 0 := by positivity
  have R0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have one : ∀ k : ℝ, |k - 1| ≤ eρ / 2 ^ P → TIn P ⟨[2 ^ P], eρ⟩ y k := fun k h => TIn.near y (by push_cast; rwa [div_self k0])
  have q : ∀ m : ℕ, TIn P (Ta.con P (D ^ m) (R ^ m)) y (((D : ℝ) / R) ^ m) := fun m => by
    have := TIn.con P (D ^ m) (b := R ^ m) (by positivity) y
    push_cast at this; rwa [← div_pow] at this
  have h2 := TIn.con P 1 (b := 2) (by norm_num) y
  have X := ((hp.mul N h0 h1 hc).sub (hq.mul N h0 h1 hs)).mul N h0 h1 (one k₁ e1)
  have σ₂ := hσ.mul N h0 h1 hσ
  have F := (hA.mul N h0 h1 ha).add (((hB.mul N h0 h1 ha₁).mul N h0 h1 σ₂).mul N h0 h1 (q 8))
  have F₁ := ((((hA₁.sub (hσ.mul N h0 h1 hB)).mul N h0 h1 ha).mul N h0 h1 hσ).mul N h0 h1 (q 4)).add
    ((hA.add ((hB₁.mul N h0 h1 (σ₂.mul N h0 h1 hσ)).mul N h0 h1 (q 12))).mul N h0 h1 ha₁)
  have M := (hu.add hg).mul N h0 h1 ((((h2.mul N h0 h1 hp).add hp₁).mul N h0 h1 hc).sub (((h2.mul N h0 h1 hq).add hq₁).mul N h0 h1 hs))
  have W := (hp.mul N h0 h1 hs).add (hq.mul N h0 h1 hc)
  have c1 := (X.sub ((TIn.con P R hD y).mul N h0 h1 F)).le h0 h1 H.1
  have c6 := TIn.con P (D ^ 6) (b := 2 * R ^ 6) (by positivity) y
  have c2 := ((((one k₂ e2).mul N h0 h1 ((M.smul (-1)).sub W)).sub (((hL.mul N h0 h1 hσ).mul N h0 h1 c6).mul N h0 h1 X)).sub
    ((TIn.con P D hR y).mul N h0 h1 F₁)).le h0 h1 H.2
  push_cast at c1 c2
  constructor
  · refine le_trans (le_of_eq (congrArg _ ?_)) c1
    ring
  · refine le_trans (le_of_eq (congrArg _ ?_)) c2
    rw [show ((D : ℝ) ^ 6 / (2 * R ^ 6)) = (D / R) ^ 6 / 2 by field_simp]
    ring

end Mathri.Special.BesselN
