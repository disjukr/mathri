/-
The edge `t = -r⁴` between the form below the transition and the one near `x = n`: the errors of one in terms of those of the other (`link`), from the
certificate of a cell of `σ = -r⁴/θ` (`Mathri.Special.BesselN.edgeTE`).
-/
module

public import Mathri.Special.BesselN.F64.TransErr
public import Mathri.Special.BesselN.F64.ExpConst
public import Mathri.Special.BesselN.TransEdgeE
public import Mathri.Special.BesselN.TransTaE
public import Mathri.Special.BesselN.ExpCell
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathri.Special.BesselN.F64.TransStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.ExpEdge

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
  Mathri.Special.BesselN.F64.ExpConst

/-- `a` at `-(R/D)⁴`. -/
def aN (R D : ℕ) (a : List ℤ) : Ta := Ta.ev 100 2 (Ta.con 100 (-(R ^ 4)) (8 * D ^ 4)) a

/-- Its derivative. -/
def aN₁ (R D : ℕ) (a : List ℤ) : Ta := Ta.mul 100 2 (Ta.con 100 1 8) (Ta.ev 100 2 (Ta.con 100 (-(R ^ 4)) (8 * D ^ 4)) (Mathri.Poly.deriv a))

private theorem aN_in {R D : ℕ} (hD : 0 < D) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (a : List ℤ) :
    TIn 100 (aN R D a) y (aQ 100 a (-((R : ℝ) / D) ^ 4)) ∧ TIn 100 (aN₁ R D a) y (aQ₁ 100 a (-((R : ℝ) / D) ^ 4)) := by
  have c := TIn.con 100 (-(R ^ 4)) (b := 8 * D ^ 4) (by positivity) y
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [show ((-(R ^ 4) : ℤ) : ℝ) / ((8 * D ^ 4 : ℕ) : ℝ) = -((R : ℝ) / D) ^ 4 / 8 by push_cast; field_simp] at c
  refine ⟨c.ev 2 h0 h1 a, ?_⟩
  have := (TIn.con 100 1 (b := 8) (by norm_num) y).mul 2 h0 h1 (c.ev 2 h0 h1 (Mathri.Poly.deriv a))
  rw [aQ₁, zf]
  refine cast (congrArg _ ?_) this
  push_cast; ring

/-- The point of the edge. -/
noncomputable def xe (n : ℕ) (r : ℝ) : ℝ := TF.x n (-r ^ 4 / θn n)

/-- The check of a cell; `κ·e^(s·2/3·r⁶)` is the size of the function there, `G/2^100` its inverse, `κ = 1/m`. -/
def chkE (C : ECell) (n₂ n₃ R D : ℕ) (s₀ s₁ : ℤ) (qS qL qw : Quo) (a : List ℤ) (m s : ℤ) (G : ℤ) (lo hi : Bool) (K₁ K₂ Kv : ℕ) : Bool :=
  edgeTE TF C 22 n₂ n₃ R D (2 ^ 30) s₀ s₁ qS qL qw s ⟨[m * G], m.natAbs * 2 ^ 10⟩ (aN R D a) (aN₁ R D a) lo hi K₁ K₂ Kv

/-- What `link` gives. -/
structure Link (f₀ f₁ : ℝ → ℝ) (a : List ℤ) (n : ℕ) (r γ κ : ℝ) (s : ℤ) (C : ECell) (k₁ k₂ kv : ℝ) : Prop where
  x0 : 0 < xe n r
  xn : xe n r < n
  ρ : 0 < TF.ρ (-r ^ 4 / θn n) ∧ |1 / TF.ρ (-r ^ 4 / θn n) - 1| ≤ 1 / 2 ^ 70
  g : (C.k : ℝ) ≤ C.N * gE n (xe n r) ∧ C.N * gE n (xe n r) ≤ C.k + 1
  ex : ∃ δ u v, |δ| ≤ 1 / 2 ^ 65 ∧ |v| ≤ kv ∧
    u = (1 + δ) * (sN f₀ f₁ n (xe n r) / (κ * √(2 / Real.pi)) / (aE s n (xe n r) * wQ 100 C.c C.j C.N C.k C.M n (xe n r))) ∧
    |r * γ * tE f₀ f₁ a n (-r ^ 4) - wQ 100 C.c C.j C.N C.k C.M n (xe n r) * (u - 1)| ≤ k₁ ∧
    |γ * (1 / TF.ρ (-r ^ 4 / θn n)) / r * tV f₀ f₁ a n (-r ^ 4) -
      ((1 + δ) * (zE s n (fun x => sN f₀ f₁ n x / (κ * √(2 / Real.pi))) (fun x => dN f₀ f₁ n x / (κ * √(2 / Real.pi)))
        (wQ 100 C.c C.j C.N C.k C.M n) (wQ 100 C.c C.j C.N C.k (eMQ C.j C.k C.M) n) (xe n r) / (aE s n (xe n r) ^ 2 * rE n (xe n r))) /
          wQ 100 C.c C.j C.N C.k C.M n (xe n r) + (u - 1) * v)| ≤ k₂

/-- The size. -/
private theorem size {r η ρ : ℝ} {s : ℤ} (hs : s ^ 2 = 1) (hr : r ^ 6 ≤ 12) (hρ : |1 / √ρ - 1| ≤ 1 / 2 ^ 70)
    (hη : |η - 2 / 3 * r ^ 6| ≤ 2 / 3 * (1 / 2 ^ 70) * r ^ 6) :
    ∃ δ : ℝ, |δ| ≤ 1 / 2 ^ 65 ∧ Real.exp (s * η) / √ρ = Real.exp (s * (2 / 3 * r ^ 6)) * (1 + δ) := by
  have s1 : |(s : ℝ)| = 1 := by
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · simp [show s = 1 by omega]
    · simp [show s = -1 by omega]
  have a : |(s : ℝ) * (η - 2 / 3 * r ^ 6)| ≤ 8 / 2 ^ 70 := by
    rw [abs_mul, s1, one_mul]; refine hη.trans ?_
    norm_num; linarith only [hr]
  have b := Real.abs_exp_sub_one_le (a.trans (by norm_num))
  refine ⟨Real.exp (s * (η - 2 / 3 * r ^ 6)) * (1 / √ρ) - 1, ?_, ?_⟩
  · set p := Real.exp (s * (η - 2 / 3 * r ^ 6)) - 1 with hp
    rw [show Real.exp (s * (η - 2 / 3 * r ^ 6)) * (1 / √ρ) - 1 = p + (1 / √ρ - 1) + p * (1 / √ρ - 1) by rw [hp]; ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul]
    have b := b.trans (mul_le_mul_of_nonneg_left a (by norm_num))
    have c := mul_le_mul b hρ (abs_nonneg _) (by norm_num)
    norm_num at b c hρ ⊢
    linarith only [b, c, hρ]
  · rw [show (s : ℝ) * η = s * (2 / 3 * r ^ 6) + s * (η - 2 / 3 * r ^ 6) by ring, Real.exp_add]; ring

private theorem fin₁ {r γ G f w q δ : ℝ} (h : r * G = (1 + δ) / γ * (w * q)) (γ0 : γ ≠ 0) : -(r * γ * (G - f) - w * ((1 + δ) * q - 1)) = f * γ * r - w := by
  have : r * γ * G = (1 + δ) * (w * q) := by rw [mul_right_comm, h]; field_simp
  linear_combination -this

private theorem fin₂ {r γ ρ H G f w q v δ z : ℝ} (h : r * G = (1 + δ) / γ * (w * q)) (hz : z = w / ((1 + δ) / γ) * (r * H / (r ^ 2 * ρ) - r * G / w * v))
    (γ0 : γ ≠ 0) (δ0 : 1 + δ ≠ 0) (w0 : w ≠ 0) (r0 : r ≠ 0) (ρ0 : ρ ≠ 0) :
    -(γ * (1 / ρ) / r * (H - f) - ((1 + δ) * z / w + ((1 + δ) * q - 1) * v)) = f * γ * (1 / ρ) * (1 / r) - v := by
  rw [hz, h]; field_simp; ring

theorem link {f₀ f₁ : ℝ → ℝ} {a : List ℤ} {n : ℕ} (hn : 16 ≤ n) {C : ECell} {n₂ n₃ R D : ℕ} {s₀ s₁ m s G : ℤ} {qS qL qw : Quo} {lo hi : Bool} {K₁ K₂ Kv : ℕ}
    (H : chkE C n₂ n₃ R D s₀ s₁ qS qL qw a m s G lo hi K₁ K₂ Kv = true) (hs : s ^ 2 = 1) (hm : m ≠ 0) (hR : 0 < R) (hD : 0 < D)
    (hr : ((R : ℝ) / D) ^ 6 ≤ 12) (hG : |Real.exp (((-s * (2 / 3 * (R / D) ^ 6) : ℚ)) : ℝ) - (G : ℝ) / 2 ^ 100| ≤ ((2 ^ 10 : ℕ) : ℝ) / 2 ^ 100) (s0 : 0 < s₁)
    (hw : 0 < xe n (R / D) → xe n (R / D) < n → (C.k : ℝ) ≤ C.N * gE n (xe n (R / D)) → C.N * gE n (xe n (R / D)) ≤ C.k + 1 →
      (lo = true → (C.j : ℝ) ≤ C.c * wE n (xe n (R / D))) → (hi = true → C.c * wE n (xe n (R / D)) ≤ C.j + 1) →
        0 < wQ 100 C.c C.j C.N C.k C.M n (xe n (R / D)))
    (l : (s₀ : ℝ) / 2 ^ 100 ≤ -((R : ℝ) / D) ^ 4 / θn n) (u : -((R : ℝ) / D) ^ 4 / θn n ≤ ((s₀ + s₁ : ℤ) : ℝ) / 2 ^ 100)
    (z1 : -129 / 200 ≤ -((R : ℝ) / D) ^ 4 / θn n) :
    ((lo = true → (C.j : ℝ) ≤ C.c * wE n (xe n (R / D))) ∧ (hi = true → C.c * wE n (xe n (R / D)) ≤ C.j + 1)) ∧
      Link f₀ f₁ a n (R / D) (m * Real.exp (-s * (2 / 3 * ((R : ℝ) / D) ^ 6))) (1 / m) s C (K₁ / 2 ^ 100) (K₂ / 2 ^ 100) (Kv / 2 ^ 100) := by
  have hθ := θn_ge hn
  have p : 0 < θn n := by linarith only [hθ]
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have r0 : 0 < (R : ℝ) / D := by positivity
  have k0 : (0 : ℝ) < 2 ^ 100 := by positivity
  have s0 : (0 : ℝ) < s₁ := by exact_mod_cast s0
  have hk : ((2 ^ 30 : ℕ) : ℝ) / 2 ^ 100 = 1 / 2 ^ 70 := by norm_num
  have n0 : 0 < n := by omega
  rw [xe] at hw ⊢
  set σ := -((R : ℝ) / D) ^ 4 / θn n with hσ
  have hσ' : θn n * σ = -((R : ℝ) / D) ^ 4 := by rw [hσ]; field_simp
  have Z : ∀ s, σ ≤ s → s ≤ 0 → ZOK TF.P TF.k (1 / 2 ^ 70) (1 / 2 ^ 61) (zf 100 TransData.pZ ((200 * s + 129) / 262)) s :=
    fun s h0 h1 => Cert.TransZ.ok (z1.trans h0) (h1.trans (by norm_num))
  obtain ⟨-, S0, ρ0, ρ1, x0, x1, hRe, hw', hg', hη⟩ := geoE n0 p r0 (θn_cube n) hσ' (by norm_num) Z
  obtain ⟨k3, k1, -⟩ := TransStart.near_one ρ0 ρ1
  obtain ⟨δ, dδ, hδ⟩ := size hs hr k1 hη
  have l' := (div_le_iff₀ k0).1 l
  have u' := (le_div_iff₀ k0).1 u
  push_cast at u'
  have y0 : 0 ≤ (σ * 2 ^ 100 - s₀) / s₁ := div_nonneg (by linarith only [l']) s0.le
  have y1 : (σ * 2 ^ 100 - s₀) / s₁ ≤ 1 := (div_le_one s0).2 (by linarith only [u'])
  have e : σ = (s₀ + s₁ * ((σ * 2 ^ 100 - s₀) / s₁)) / 2 ^ 100 := by field_simp; ring
  obtain ⟨q1, q2⟩ := aN_in (R := R) hD y0 y1 a
  have hγ : TIn 100 ⟨[m * G], m.natAbs * 2 ^ 10⟩ ((σ * 2 ^ 100 - s₀) / s₁) (m * Real.exp (-s * (2 / 3 * ((R : ℝ) / D) ^ 6))) := by
    refine TIn.near _ ?_
    have h := mul_le_mul_of_nonneg_left hG (abs_nonneg (m : ℝ))
    rw [← abs_mul] at h
    push_cast at h ⊢
    refine le_trans (le_of_eq (congrArg _ ?_)) (h.trans (le_of_eq ?_))
    · ring_nf
    · rw [Nat.cast_natAbs]; push_cast; ring
  have E := edgeTE_ok (T := TF) hR hD H y0 y1 (k₃ := 1 / TF.ρ σ) (k₄ := TF.ρ σ ^ 2) e (by change _ ≤ _ / (2 : ℝ) ^ 100; rw [hk]; exact k3)
    (by change _ ≤ _ / (2 : ℝ) ^ 100; rw [hk]; exact ρ1) hγ q1 q2 hw' (hg'.trans (by field_simp)) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨⟨E1, E2, E3, E4⟩, B1, B2, B3⟩ := E
  have E1 := fun h => sub_nonneg.1 (E1 h)
  have E2 := fun h => sub_le_iff_le_add.1 (E2 h)
  have E3 := sub_nonneg.1 E3
  have E4 := sub_le_iff_le_add.1 E4
  rw [add_comm] at E4
  have E2 := fun h => (E2 h).trans (add_comm _ _).le
  have w0 := hw x0 x1 E3 E4 E1 E2
  refine ⟨⟨E1, E2⟩, x0, x1, ⟨ρ0, k3⟩, ⟨E3, E4⟩, ?_⟩
  obtain ⟨V1, V2⟩ := edge_valsE (θ := θn n) (r := (R : ℝ) / D) (σ := σ) (S := TF.S σ) (L := TF.L σ) (ρ := TF.ρ σ) (R := rE n (TF.x n σ)) (ω := wE n (TF.x n σ))
    (g := gE n (TF.x n σ)) (A := aE s n (TF.x n σ)) (a := √(2 / Real.pi)) (κ := 1 / m) (s := s) (X := Real.exp (s * etaE n (TF.x n σ)))
    (w := wQ 100 C.c C.j C.N C.k C.M n (TF.x n σ)) (w₁ := wQ 100 C.c C.j C.N C.k (eMQ C.j C.k C.M) n (TF.x n σ)) (Y := sN f₀ f₁ n (TF.x n σ))
    (D := dN f₀ f₁ n (TF.x n σ)) p r0 hσ' S0 ρ0 (Real.sqrt_pos.2 (by positivity)) (by have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
                                                                                      positivity) (Real.exp_pos _) w0 hRe hg' rfl rfl rfl
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have δ1 : 0 < 1 + δ := by have := (abs_le.1 dδ).1; norm_num at this; linarith only [this]
  have c' : 1 / (m : ℝ) * Real.exp (s * etaE n (TF.x n σ)) / √(TF.ρ σ) = (1 + δ) / (m * Real.exp (-s * (2 / 3 * ((R : ℝ) / D) ^ 6))) := by
    rw [mul_div_assoc, hδ, show -(s : ℝ) * (2 / 3 * ((R : ℝ) / D) ^ 6) = -(s * (2 / 3 * ((R : ℝ) / D) ^ 6)) by ring, Real.exp_neg]
    have := (Real.exp_pos (s * (2 / 3 * ((R : ℝ) / D) ^ 6))).ne'
    field_simp
  rw [c'] at V1 V2
  have γ0 : (m : ℝ) * Real.exp (-s * (2 / 3 * ((R : ℝ) / D) ^ 6)) ≠ 0 := mul_ne_zero m0 (Real.exp_pos _).ne'
  have t3 : 512 / θn n ^ 3 = 512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12) := by rw [hσ]; field_simp
  have f0 : TF.f (θn n) (aQ 100 a) (aQ₁ 100 a) (-((R : ℝ) / D) ^ 4) = tf TF.P TF.A (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ * aQ 100 a (-((R : ℝ) / D) ^ 4) +
      tf TF.P TF.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ * aQ₁ 100 a (-((R : ℝ) / D) ^ 4) * σ ^ 2 * ((D : ℝ) / R) ^ 8 := by
    rw [TPol.f, ← hσ, t3]
    have : 1 / θn n ^ 2 = σ ^ 2 * ((D : ℝ) / R) ^ 8 := by rw [hσ]; field_simp
    linear_combination tf TF.P TF.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ * aQ₁ 100 a (-((R : ℝ) / D) ^ 4) * this
  have f1 : TF.f₁ (θn n) (aQ 100 a) (aQ₁ 100 a) (-((R : ℝ) / D) ^ 4) = (tf₁ TF.P TF.A (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ -
      σ * tf TF.P TF.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ) * aQ 100 a (-((R : ℝ) / D) ^ 4) * (-σ * ((D : ℝ) / R) ^ 4) +
      (tf TF.P TF.A (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ + tf₁ TF.P TF.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) *
        aQ₁ 100 a (-((R : ℝ) / D) ^ 4) := by
    rw [TPol.f₁, ← hσ, t3]
    have e1 : 1 / θn n = -σ * ((D : ℝ) / R) ^ 4 := by rw [hσ]; field_simp
    have e3 : 1 / θn n ^ 3 = -σ ^ 3 * ((D : ℝ) / R) ^ 12 := by rw [hσ]; field_simp
    linear_combination (tf₁ TF.P TF.A (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ - σ * tf TF.P TF.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ) *
      aQ 100 a (-((R : ℝ) / D) ^ 4) * e1 + tf₁ TF.P TF.B (512 * (-σ ^ 3 * ((D : ℝ) / R) ^ 12)) σ * aQ₁ 100 a (-((R : ℝ) / D) ^ 4) * e3
  rw [← f0] at B1
  rw [← f1] at B2
  rw [show TF.P = 100 from rfl] at B1 B2 B3
  refine ⟨δ, _, _, dδ, B3, rfl, le_trans (le_of_eq ?_) B1, le_trans (le_of_eq ?_) B2⟩
  · rw [← abs_neg, tE, TPol.E, ← hσ]
    exact congrArg _ (fin₁ V1 γ0)
  · rw [mul_div_assoc (1 - wE n (TF.x n σ)), ← hg'] at V2
    rw [show xe n ((R : ℝ) / D) = TF.x n σ from rfl, ← abs_neg, tV, TPol.V, ← hσ, show ((D : ℝ) / R) = 1 / ((R : ℝ) / D) by field_simp]
    have a0 := aE_pos s x0 x1
    have R1 := rE_pos x0 x1
    refine congrArg _ (fin₂ V1 ?_ γ0 δ1.ne' w0.ne' r0.ne' ρ0.ne')
    rw [div_eq_iff (by positivity)]
    refine Eq.trans ?_ (V2.trans ?_)
    · rw [zE, fD, show kE n (TF.x n σ) = (1 - wE n (TF.x n σ)) * gE n (TF.x n σ) * rE n (TF.x n σ) by
        rw [kE, div_eq_iff (wE_pos x0 x1).ne']; linear_combination -(1 - wE n (TF.x n σ)) * wgr x0 x1]
    · have l : TF.L σ * σ / (2 * ((R : ℝ) / D) ^ 6 * TF.ρ σ) = TF.L σ * σ * (1 / TF.ρ σ) * (((D : ℝ) / R) ^ 6 / 2) := by field_simp
      rw [l, show ((D : ℝ) / R) = 1 / ((R : ℝ) / D) by field_simp]
      rfl

variable {f₀ f₁ : ℝ → ℝ} {a : List ℤ} {n : ℕ} {r γ κ : ℝ} {s : ℤ} {C : ECell} {k₁ k₂ kv : ℝ}

private theorem w_div {x w B : ℝ} (w0 : 31 / 32 ≤ w) (h : |w * x| ≤ B) : |x| ≤ 32 / 31 * B := by
  rw [abs_mul, abs_of_pos (by linarith only [w0])] at h
  have := mul_le_mul_of_nonneg_right w0 (abs_nonneg x)
  linarith only [h, this]

private theorem q_of {q δ U : ℝ} (hδ : |δ| ≤ 1 / 2 ^ 65) (h : |(1 + δ) * q - 1| ≤ U) : |q - 1| ≤ 101 / 100 * U + 1 / 2 ^ 64 := by
  have δb := abs_le.1 hδ
  norm_num at δb
  have a := abs_sub ((1 + δ) * q - 1) δ
  rw [show (1 + δ) * q - 1 - δ = (1 + δ) * (q - 1) by ring, abs_mul, abs_of_pos (by linarith only [δb.1])] at a
  have b := mul_le_mul_of_nonneg_right (by linarith only [δb.1] : 999 / 1000 ≤ 1 + δ) (abs_nonneg (q - 1))
  have U0 := (abs_nonneg _).trans h
  norm_num at hδ ⊢
  linarith only [a, b, h, hδ, U0]

private theorem of_q {q δ E : ℝ} (hδ : |δ| ≤ 1 / 2 ^ 65) (h : |q - 1| ≤ E) : |(1 + δ) * q - 1| ≤ 101 / 100 * E + 1 / 2 ^ 64 := by
  rw [show (1 + δ) * q - 1 = (1 + δ) * (q - 1) + δ by ring]
  refine (abs_add_le _ _).trans ?_
  have δb := abs_le.1 hδ
  norm_num at δb
  rw [abs_mul, abs_of_pos (by linarith only [δb.1])]
  have b := mul_le_mul (by linarith only [δb.2] : 1 + δ ≤ 101 / 100) h (abs_nonneg _) (by norm_num)
  norm_num at hδ ⊢
  linarith only [b, hδ]

private theorem z_of {Z w δ t v x U kv k₂ T : ℝ} (hδ : |δ| ≤ 1 / 2 ^ 65) (h : |t - ((1 + δ) * Z / w + x * v)| ≤ k₂) (ht : |t| ≤ T) (hx : |x| ≤ U) (hv : |v| ≤ kv)
    (w0 : 0 < w) (w1 : w ≤ 33 / 32) : |Z| ≤ 104 / 100 * (T + U * kv + k₂) := by
  have δb := abs_le.1 hδ
  norm_num at δb
  have a := abs_add_three t (-(x * v)) (-(t - ((1 + δ) * Z / w + x * v)))
  rw [show t + -(x * v) + -(t - ((1 + δ) * Z / w + x * v)) = (1 + δ) * Z / w by ring, abs_neg, abs_neg, abs_mul x, abs_div, abs_mul,
    abs_of_pos w0, abs_of_pos (by linarith only [δb.1] : 0 < 1 + δ), div_le_iff₀ w0] at a
  have B := mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx)
  have B0 : 0 ≤ |t| + |x| * |v| + |t - ((1 + δ) * Z / w + x * v)| := by positivity
  have b := mul_le_mul_of_nonneg_right (by linarith only [δb.1] : 999 / 1000 ≤ 1 + δ) (abs_nonneg Z)
  have c := mul_le_mul_of_nonneg_left w1 B0
  linarith only [a, b, c, B, B0, h, ht]

private theorem t_of {Z w δ t v x U kv k₂ ζ : ℝ} (hδ : |δ| ≤ 1 / 2 ^ 65) (h : |t - ((1 + δ) * Z / w + x * v)| ≤ k₂) (hZ : |Z| ≤ ζ) (hx : |x| ≤ U) (hv : |v| ≤ kv)
    (w0 : 31 / 32 ≤ w) : |t| ≤ 104 / 100 * ζ + U * kv + k₂ := by
  have δb := abs_le.1 hδ
  norm_num at δb
  have wp : 0 < w := by linarith only [w0]
  have a := abs_add_three ((1 + δ) * Z / w) (x * v) (t - ((1 + δ) * Z / w + x * v))
  rw [show (1 + δ) * Z / w + x * v + (t - ((1 + δ) * Z / w + x * v)) = t by ring, abs_mul x] at a
  have B := mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx)
  have c : |(1 + δ) * Z / w| ≤ 104 / 100 * ζ := by
    rw [abs_div, abs_mul, abs_of_pos wp, abs_of_pos (by linarith only [δb.1] : 0 < 1 + δ), div_le_iff₀ wp]
    have ζ0 := (abs_nonneg _).trans hZ
    have b := mul_le_mul (by linarith only [δb.2] : 1 + δ ≤ 1001 / 1000) hZ (abs_nonneg _) (by norm_num)
    have d := mul_le_mul_of_nonneg_left w0 ζ0
    linarith only [b, d, ζ0]
  linarith only [a, B, c, h]

/-- Down, from the form near `x = n`. -/
theorem Link.down (L : Link f₀ f₁ a n r γ κ 1 C k₁ k₂ kv) (r0 : 0 < r)
    (w0 : 31 / 32 ≤ wQ 100 C.c C.j C.N C.k C.M n (xe n r)) (w1 : wQ 100 C.c C.j C.N C.k C.M n (xe n r) ≤ 33 / 32) {ε₀ ε₁ U E ζ : ℝ}
    (h₀ : |tE f₀ f₁ a n (-r ^ 4)| ≤ ε₀) (h₁ : |tV f₀ f₁ a n (-r ^ 4)| ≤ ε₁) (hU : 32 / 31 * (r * |γ| * ε₀ + k₁) ≤ U)
    (hE : 101 / 100 * U + 1 / 2 ^ 64 ≤ E) (hζ : 104 / 100 * (|γ| * (101 / 100) / r * ε₁ + U * kv + k₂) ≤ ζ) :
    Sq f₀ f₁ (κ * √(2 / Real.pi)) 100 C.c C.j C.N C.k C.M E ζ n (xe n r) := by
  obtain ⟨δ, u, v, hδ, hv, rfl, B1, B2⟩ := L.ex
  obtain ⟨ρ0, hρ⟩ := L.ρ
  rw [Int.cast_one] at B1 B2
  have ρb := abs_le.1 hρ
  norm_num at ρb
  have U1 := (w_div (B := r * |γ| * ε₀ + k₁) w0 (by
    have a := abs_sub_abs_le_abs_sub (wQ 100 C.c C.j C.N C.k C.M n (xe n r) * ((1 + δ) * (sN f₀ f₁ n (xe n r) / (κ * √(2 / Real.pi)) /
      (aE 1 n (xe n r) * wQ 100 C.c C.j C.N C.k C.M n (xe n r))) - 1)) (r * γ * tE f₀ f₁ a n (-r ^ 4))
    rw [abs_sub_comm, abs_mul (r * γ), abs_mul r, abs_of_pos r0] at a
    have b := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ r * |γ|)
    linarith only [a, b, B1])).trans hU
  refine ⟨(q_of hδ U1).trans hE, ?_⟩
  have R0 : 0 < aE 1 n (xe n r) ^ 2 * rE n (xe n r) := mul_pos (pow_pos (aE_pos 1 L.x0 L.xn) 2) (rE_pos L.x0 L.xn)
  rw [← div_le_iff₀ R0]
  nth_rewrite 1 [← abs_of_pos R0]
  rw [← abs_div]
  refine (z_of hδ B2 (T := |γ| * (101 / 100) / r * ε₁) ?_ U1 hv (by linarith only [w0]) w1).trans hζ
  rw [abs_mul, abs_div, abs_mul, abs_of_pos r0, abs_of_pos (by positivity : 0 < 1 / TF.ρ (-r ^ 4 / θn n))]
  exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [one_div]; linarith only [ρb.2]) (abs_nonneg _)) r0.le) h₁ (abs_nonneg _)
    (by positivity)

/-- Up, from the form below the transition. -/
theorem Link.up (L : Link f₀ f₁ a n r γ κ (-1) C k₁ k₂ kv) (r0 : 0 < r) (γ0 : γ ≠ 0)
    (w0 : 31 / 32 ≤ wQ 100 C.c C.j C.N C.k C.M n (xe n r)) (w1 : wQ 100 C.c C.j C.N C.k C.M n (xe n r) ≤ 33 / 32) {E ζ : ℝ}
    (h₀ : |sN f₀ f₁ n (xe n r) / (κ * √(2 / Real.pi)) / (aE (-1) n (xe n r) * wQ 100 C.c C.j C.N C.k C.M n (xe n r)) - 1| ≤ E)
    (h₁ : |zE (-1) n (fun x => sN f₀ f₁ n x / (κ * √(2 / Real.pi))) (fun x => dN f₀ f₁ n x / (κ * √(2 / Real.pi))) (wQ 100 C.c C.j C.N C.k C.M n)
      (wQ 100 C.c C.j C.N C.k (eMQ C.j C.k C.M) n) (xe n r)| ≤ ζ * (aE (-1) n (xe n r) ^ 2 * rE n (xe n r))) :
    r * |γ| * |tE f₀ f₁ a n (-r ^ 4)| ≤ 33 / 32 * (101 / 100 * E + 1 / 2 ^ 64) + k₁ ∧
      |γ| * |tV f₀ f₁ a n (-r ^ 4)| ≤ 101 / 100 * r * (104 / 100 * ζ + (101 / 100 * E + 1 / 2 ^ 64) * kv + k₂) := by
  obtain ⟨δ, u, v, hδ, hv, rfl, B1, B2⟩ := L.ex
  obtain ⟨ρ0, hρ⟩ := L.ρ
  rw [show (((-1 : ℤ)) : ℝ) = -1 by norm_num] at B1 B2
  have ρb := abs_le.1 hρ
  norm_num at ρb
  have U1 := of_q hδ h₀
  have wp : 0 < wQ 100 C.c C.j C.N C.k C.M n (xe n r) := by linarith only [w0]
  constructor
  · have a := abs_sub_abs_le_abs_sub (r * γ * tE f₀ f₁ a n (-r ^ 4)) (wQ 100 C.c C.j C.N C.k C.M n (xe n r) * ((1 + δ) * (sN f₀ f₁ n (xe n r) /
      (κ * √(2 / Real.pi)) / (aE (-1) n (xe n r) * wQ 100 C.c C.j C.N C.k C.M n (xe n r))) - 1))
    rw [abs_mul (r * γ), abs_mul r, abs_of_pos r0, abs_mul (wQ _ _ _ _ _ _ _ _), abs_of_pos wp] at a
    have b := mul_le_mul w1 U1 (abs_nonneg _) (by norm_num)
    linarith only [a, b, B1]
  have R0 : 0 < aE (-1) n (xe n r) ^ 2 * rE n (xe n r) := mul_pos (pow_pos (aE_pos (-1) L.x0 L.xn) 2) (rE_pos L.x0 L.xn)
  rw [← div_le_iff₀ R0] at h₁
  nth_rewrite 1 [← abs_of_pos R0] at h₁
  rw [← abs_div] at h₁
  have T := t_of hδ B2 h₁ U1 hv w0
  rw [abs_mul, abs_div, abs_mul, abs_of_pos r0, abs_of_pos (by positivity : 0 < 1 / TF.ρ (-r ^ 4 / θn n)), div_mul_eq_mul_div, div_le_iff₀ r0] at T
  have T0 := (by positivity : 0 ≤ |γ| * (1 / TF.ρ (-r ^ 4 / θn n)) * |tV f₀ f₁ a n (-r ^ 4)|).trans T
  have b := mul_le_mul_of_nonneg_right (by rw [one_div]; linarith only [ρb.1] : 999 / 1000 ≤ 1 / TF.ρ (-r ^ 4 / θn n))
    (by positivity : 0 ≤ |γ| * |tV f₀ f₁ a n (-r ^ 4)|)
  linarith only [T, b, T0]

end Mathri.Special.BesselN.F64.ExpEdge
