/-
The match at the edge `θσ = -r⁴` (`Mathri.Special.BesselN.TransEdgeE`) on a cell of `σ`, by truncated polynomials: `edgeTE` checks the form below the
transition on one of its cells against the form near `x = n` divided by its size `1/γ`. `r = R/D`.
-/
module

public import Mathri.Special.BesselN.TransTa
public import Mathri.Special.BesselN.ExpRes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN

/-- The negative coefficients. -/
def nS : List ℤ → ℕ
  | [] => 0
  | c :: p => Nat.add (-c).toNat (nS p)

theorem nS_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∀ p : List ℤ, -(nS p : ℝ) ≤ ev1 y p
  | [] => by simp [ev1, nS]
  | c :: p => by
    have ih := nS_le h0 h1 p
    have a : (-c : ℝ) ≤ (-c).toNat := by exact_mod_cast Int.self_le_toNat (-c)
    have b := mul_le_mul_of_nonneg_left ih h0
    have d := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (nS p)) h1
    rw [ev1, nS, Nat.add_eq, Nat.cast_add]; linarith only [a, b, d]

/-- `0 ≤ v`. -/
def Ta.nnOK (T : Ta) : Bool := decide (((nS T.p.tail + T.e : ℕ) : ℤ) ≤ T.p.headD 0)

theorem TIn.nn {P : ℕ} {T : Ta} {y v : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : TIn P T y v) (e : T.nnOK = true) : 0 ≤ v := by
  have k0 : (0 : ℝ) < 2 ^ P := by positivity
  have e := (Int.cast_le (R := ℝ)).2 (of_decide_eq_true e)
  have a := mul_le_mul_of_nonneg_left (nS_le h0 h1 T.p.tail) h0
  have b : ev1 y T.p = T.p.headD 0 + y * ev1 y T.p.tail := by cases T.p <;> simp [ev1]
  have d := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (nS T.p.tail)) h1
  rw [TIn, b] at h
  push_cast at e
  refine nonneg_of_mul_nonneg_right ?_ k0
  linarith only [e, (abs_le.1 h).1, a, d]

/-- The cell of the form below the transition: `a = c·ω - j`, `b = N·g - k`. -/
structure ECell where
  c : ℤ
  j : ℤ
  N : ℤ
  k : ℤ
  M : List (List ℤ)

/-- Bounds `K₁`, `K₂`, `Kv` over `2^P` of `r·f·γ - W`, `f₁·γ/(rρ) - v` and `v`, `v = (1 - ω)g(W/2 + W₁) - s·W + Lσ/(2r⁶ρ)·W`; `lo` and `hi` ask for `0 ≤ a`
and `a ≤ 1`. -/
def edgeTE (T : TPol) (C : ECell) (N n₂ n₃ R D eρ : ℕ) (s₀ s₁ : ℤ) (qS qL qw : Quo) (s : ℤ) (γ Q Q₁ : Ta) (lo hi : Bool) (K₁ K₂ Kv : ℕ) : Bool :=
  force2 (eMQ C.j C.k C.M) fun M₁ => (T.A.all (fun r => Nat.ble r.length n₂) && T.B.all (fun r => Nat.ble r.length n₂) && (dM T.A).all (fun r => Nat.ble r.length n₂) &&
      (dM T.B).all (fun r => Nat.ble r.length n₂)) && (C.M.all (fun r => Nat.ble r.length n₃) && M₁.all (fun r => Nat.ble r.length n₃)) &&
    geoT T.P N T.k ⟨[s₀, s₁], 0⟩ qS qL fun S L =>
      (Ta.mul T.P N S ⟨[2 ^ T.P], eρ⟩).frc fun Sk =>
      (Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N Sk Sk) Sk) (Ta.con T.P (D ^ 6) (2 * R ^ 6))).frc fun g =>
      (Ta.mul T.P N S S).frc fun S₂ =>
      Ta.divOK T.P N ((Ta.mul T.P N ⟨[s₀, s₁], 0⟩ ⟨[2 ^ T.P], eρ⟩).smul (-2)) S₂ qw.G qw.e qw.d qw.m &&
      (((⟨qw.G, qw.e⟩ : Ta).smul C.c).sub (Ta.con T.P C.j 1)).frc fun a => ((g.smul C.N).sub (Ta.con T.P C.k 1)).frc fun b =>
      (!lo || a.nnOK) && (!hi || ((oneT T.P).sub a).nnOK) && b.nnOK && ((oneT T.P).sub b).nnOK &&
      evalT.force2T (Ta.pows T.P N b n₃ (oneT T.P)) fun X => (Ta.ev2 T.P N a X C.M).frc fun W => (Ta.ev2 T.P N a X M₁).frc fun W₁ =>
      (Ta.mul T.P N (Ta.con T.P 1 262) (((⟨[s₀, s₁], 0⟩ : Ta).smul 200).add (Ta.con T.P 129 1))).frc fun a =>
      (Ta.mul T.P N ⟨[s₀, s₁], 0⟩ ⟨[s₀, s₁], 0⟩).frc fun σ₂ =>
      (Ta.mul T.P N σ₂ ⟨[s₀, s₁], 0⟩).frc fun σ₃ =>
      evalT.force2T (Ta.pows T.P N (Ta.mul T.P N σ₃ (Ta.con T.P (-(512 * D ^ 12)) (R ^ 12))) n₂ (oneT T.P)) fun X =>
      (Ta.ev2 T.P N a X T.A).frc fun A => (Ta.ev2 T.P N a X T.B).frc fun B =>
      (Ta.mul T.P N (Ta.con T.P 100 131) (Ta.ev2 T.P N a X (dM T.A))).frc fun A₁ =>
      (Ta.mul T.P N (Ta.con T.P 100 131) (Ta.ev2 T.P N a X (dM T.B))).frc fun B₁ =>
      ((Ta.mul T.P N A Q).add (Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N B Q₁) σ₂) (Ta.con T.P (D ^ 8) (R ^ 8)))).frc fun F =>
      ((Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N (A₁.sub (Ta.mul T.P N ⟨[s₀, s₁], 0⟩ B)) Q) ⟨[s₀, s₁], 0⟩) (Ta.con T.P (-(D ^ 4)) (R ^ 4))).add
        (Ta.mul T.P N (A.add (Ta.mul T.P N (Ta.mul T.P N B₁ σ₃) (Ta.con T.P (-(D ^ 12)) (R ^ 12)))) Q₁)).frc fun F₁ =>
      (((Ta.mul T.P N (Ta.mul T.P N ((oneT T.P).sub ⟨qw.G, qw.e⟩) g) ((Ta.mul T.P N (Ta.con T.P 1 2) W).add W₁)).sub (W.smul s)).add
        (Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N L ⟨[s₀, s₁], 0⟩) ⟨[2 ^ T.P], eρ⟩) (Ta.con T.P (D ^ 6) (2 * R ^ 6))) W)).frc fun v =>
      ((Ta.mul T.P N (Ta.mul T.P N F γ) (Ta.con T.P R D)).sub W).leOK K₁ &&
        ((Ta.mul T.P N (Ta.mul T.P N (Ta.mul T.P N F₁ γ) ⟨[2 ^ T.P], eρ⟩) (Ta.con T.P D R)).sub v).leOK K₂ && v.leOK Kv

/-- `v`. -/
noncomputable def vE (s ω g l w w₁ : ℝ) : ℝ := (1 - ω) * g * (w / 2 + w₁) - s * w + l * w

theorem edgeTE_ok {T : TPol} {C : ECell} {N n₂ n₃ R D eρ : ℕ} {s₀ s₁ s : ℤ} {qS qL qw : Quo} {γ Q Q₁ : Ta} {lo hi : Bool} {K₁ K₂ Kv : ℕ} (hR : 0 < R)
    (hD : 0 < D) (H : edgeTE T C N n₂ n₃ R D eρ s₀ s₁ qS qL qw s γ Q Q₁ lo hi K₁ K₂ Kv = true) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {σ k₃ k₄ c q q₁ : ℝ}
    (hσ : σ = (s₀ + s₁ * y) / 2 ^ T.P) (hk : |k₃ - 1| ≤ eρ / 2 ^ T.P) (hk' : |k₄ - 1| ≤ eρ / 2 ^ T.P) (hγ : TIn T.P γ y c) (hQ : TIn T.P Q y q)
    (hQ₁ : TIn T.P Q₁ y q₁) {ω g a b w w₁ l A B A₁ B₁ : ℝ} (eω : ω = -2 * σ * k₄ / T.S σ ^ 2) (eg : g = (T.S σ * k₃) ^ 3 * ((D : ℝ) / R) ^ 6 / 2)
    (ea : a = C.c * ω - C.j) (eb : b = C.N * g - C.k) (ew : w = ev2 a b C.M / 2 ^ T.P) (ew₁ : w₁ = ev2 a b (eMQ C.j C.k C.M) / 2 ^ T.P)
    (el : l = T.L σ * σ * k₃ * (((D : ℝ) / R) ^ 6 / 2)) (eA : A = tf T.P T.A (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ)
    (eB : B = tf T.P T.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ) (eA₁ : A₁ = tf₁ T.P T.A (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ)
    (eB₁ : B₁ = tf₁ T.P T.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ) :
    ((lo = true → 0 ≤ a) ∧ (hi = true → a ≤ 1) ∧ 0 ≤ b ∧ b ≤ 1) ∧
      |(A * q + B * q₁ * σ ^ 2 * ((D : ℝ) / R) ^ 8) * c * (R / D) - w| ≤ K₁ / 2 ^ T.P ∧
      |((A₁ - σ * B) * q * (-σ * ((D : ℝ) / R) ^ 4) + (A + B₁ * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) * q₁) * c * k₃ * (D / R) - vE s ω g l w w₁| ≤ K₂ / 2 ^ T.P ∧
      |vE s ω g l w w₁| ≤ Kv / 2 ^ T.P := by
  simp only [edgeTE, force2_eq, force2T_eq, Ta.frc_eq, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, ⟨f5, f6⟩⟩, H⟩ := H
  have z := TIn.pt T.P s₀ s₁ y
  rw [← hσ] at z
  obtain ⟨S, L, H, S', L'⟩ := geoT_ok h0 h1 z H
  simp only [Bool.and_eq_true] at H
  obtain ⟨H0, ⟨⟨⟨Hlo, Hhi⟩, Hb0⟩, Hb1⟩, ⟨H1, H2⟩, H3⟩ := H
  have k0 : (2 : ℝ) ^ T.P ≠ 0 := by positivity
  have R0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have k := TIn.near (P := T.P) (K := 2 ^ T.P) (e := eρ) (v := k₃) y (by push_cast; rwa [div_self k0])
  have k' := TIn.near (P := T.P) (K := 2 ^ T.P) (e := eρ) (v := k₄) y (by push_cast; rwa [div_self k0])
  have con := fun (a : ℤ) (b : ℕ) (hb : 0 < b) => TIn.con T.P a hb y
  have o : TIn T.P (oneT T.P) y 1 := by simpa [oneT] using TIn.con T.P 1 one_pos y
  have Sk := S'.mul N h0 h1 k
  have g' := ((Sk.mul N h0 h1 Sk).mul N h0 h1 Sk).mul N h0 h1 (con (D ^ 6) (2 * R ^ 6) (by positivity))
  rw [show T.S σ * k₃ * (T.S σ * k₃) * (T.S σ * k₃) * (((D ^ 6 : ℤ) : ℝ) / ((2 * R ^ 6 : ℕ) : ℝ)) = g by rw [eg]; push_cast; field_simp] at g'
  have w' := ((z.mul N h0 h1 k').smul (-2)).div h0 h1 (S'.mul N h0 h1 S') H0
  rw [show ((-2 : ℤ) : ℝ) * (σ * k₄) / (T.S σ * T.S σ) = ω by rw [eω]; push_cast; ring] at w'
  have a' := (w'.smul C.c).sub (con C.j 1 one_pos)
  rw [show (C.c : ℝ) * ω - (C.j : ℝ) / ((1 : ℕ) : ℝ) = a by rw [ea]; push_cast; ring] at a'
  have b' := (g'.smul C.N).sub (con C.k 1 one_pos)
  rw [show (C.N : ℝ) * g - (C.k : ℝ) / ((1 : ℕ) : ℝ) = b by rw [eb]; push_cast; ring] at b'
  have X := pows_in N h0 h1 b' n₃ (oneT T.P) 1 o
  have W := ev2_in N h0 h1 a' X C.M (by rw [pows_len]; exact f5)
  have W₁ := ev2_in N h0 h1 a' X (eMQ C.j C.k C.M) (by rw [pows_len]; exact f6)
  rw [← ew] at W
  rw [← ew₁] at W₁
  have t' := (con 1 262 (by norm_num)).mul N h0 h1 ((z.smul 200).add (con 129 1 one_pos))
  rw [show ((1 : ℤ) : ℝ) / (262 : ℕ) * (((200 : ℤ) : ℝ) * σ + ((129 : ℤ) : ℝ) / (1 : ℕ)) = ta σ by rw [ta]; push_cast; ring] at t'
  have σ₂ := z.mul N h0 h1 z
  have σ₃ := σ₂.mul N h0 h1 z
  have d := σ₃.mul N h0 h1 (con (-(512 * D ^ 12)) (R ^ 12) (by positivity))
  rw [show σ * σ * σ * (((-(512 * D ^ 12) : ℤ) : ℝ) / ((R ^ 12 : ℕ) : ℝ)) = 512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12) by push_cast; field_simp] at d
  have Y := pows_in N h0 h1 d n₂ (oneT T.P) 1 o
  have A' := ev2_in N h0 h1 t' Y T.A (by rw [pows_len]; exact f1)
  have B' := ev2_in N h0 h1 t' Y T.B (by rw [pows_len]; exact f2)
  have A₁' := (con 100 131 (by norm_num)).mul N h0 h1 (ev2_in N h0 h1 t' Y (dM T.A) (by rw [pows_len]; exact f3))
  have B₁' := (con 100 131 (by norm_num)).mul N h0 h1 (ev2_in N h0 h1 t' Y (dM T.B) (by rw [pows_len]; exact f4))
  push_cast at A₁' B₁'
  rw [show ev2 (ta σ) (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) T.A / 2 ^ T.P = A from eA.symm] at A'
  rw [show ev2 (ta σ) (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) T.B / 2 ^ T.P = B from eB.symm] at B'
  rw [show 100 / 131 * (ev2 (ta σ) (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) (dM T.A) / 2 ^ T.P) = A₁ from eA₁.symm] at A₁'
  rw [show 100 / 131 * (ev2 (ta σ) (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) (dM T.B) / 2 ^ T.P) = B₁ from eB₁.symm] at B₁'
  have F := (A'.mul N h0 h1 hQ).add (((B'.mul N h0 h1 hQ₁).mul N h0 h1 σ₂).mul N h0 h1 (con (D ^ 8) (R ^ 8) (by positivity)))
  have F₁ := ((((A₁'.sub (z.mul N h0 h1 B')).mul N h0 h1 hQ).mul N h0 h1 z).mul N h0 h1 (con (-(D ^ 4)) (R ^ 4) (by positivity))).add
    ((A'.add ((B₁'.mul N h0 h1 σ₃).mul N h0 h1 (con (-(D ^ 12)) (R ^ 12) (by positivity)))).mul N h0 h1 hQ₁)
  have v := ((((o.sub w').mul N h0 h1 g').mul N h0 h1 (((con 1 2 (by norm_num)).mul N h0 h1 W).add W₁)).sub (W.smul s)).add
    ((((L'.mul N h0 h1 z).mul N h0 h1 k).mul N h0 h1 (con (D ^ 6) (2 * R ^ 6) (by positivity))).mul N h0 h1 W)
  have ve : (1 - ω) * g * (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * w + w₁) - (s : ℝ) * w + T.L σ * σ * k₃ * (((D ^ 6 : ℤ) : ℝ) / ((2 * R ^ 6 : ℕ) : ℝ)) * w =
      vE s ω g l w w₁ := by rw [vE, el]; push_cast; field_simp
  rw [ve] at v
  refine ⟨⟨fun h => a'.nn h0 h1 (by simpa [h] using Hlo), fun h => ?_, b'.nn h0 h1 Hb0, ?_⟩, ?_, ?_, v.le h0 h1 H3⟩
  · exact sub_nonneg.1 ((o.sub a').nn h0 h1 (by simpa [h] using Hhi))
  · exact sub_nonneg.1 ((o.sub b').nn h0 h1 Hb1)
  · have := (((F.mul N h0 h1 hγ).mul N h0 h1 (con R D hD)).sub W).le h0 h1 H1
    refine (le_of_eq (congrArg _ ?_)).trans this
    push_cast; field_simp
  · have := (((((F₁.mul N h0 h1 hγ).mul N h0 h1 k).mul N h0 h1 (con D R hR))).sub v).le h0 h1 H2
    refine (le_of_eq (congrArg _ ?_)).trans this
    push_cast; field_simp

end Mathri.Special.BesselN
