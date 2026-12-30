/-
The state of the form near `x = n` at the edge `t = r⁴`, `r = R/D`, from the oscillating form: `|tE|·r` and `|tV|/r` are `2^-62` at most for both
functions (`cell`), from the certificates of a cell of `σ = r⁴/θ`.
-/
module

public import Mathri.Special.BesselN.F64.TransErr
public import Mathri.Special.BesselN.TransEdge
public import Mathri.Special.BesselN.F64.Cert.Osc
import Mathri.Special.BesselN.F64.Cert.TransZ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselN.F64.TransStart

open Mathri.Special.BesselJ Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm Mathri.Special.BesselN.F64.TransErr
open Mathri.Special.BesselN.F64.Cert.Osc (pO qO res p₀ q₀)

private theorem mat0 : matF (fun e => (e : ℤ) ^ 0) 0 OscData.oP = OscData.oP ∧ matF (fun e => (e : ℤ) ^ 0) 0 OscData.oQ = OscData.oQ ∧
    matF (fun e => (e : ℤ) ^ 1) 0 OscData.oP = OscData.oP₁ ∧ matF (fun e => (e : ℤ) ^ 1) 0 OscData.oQ = OscData.oQ₁ := by decide +kernel

private theorem peO (u g : ℝ) : pe 0 pO u g = ev2 (10000 / 463 * u) (10000 / 254 * g) OscData.oP / 2 ^ 100 ∧
    pe 0 qO u g = ev2 (10000 / 463 * u) (10000 / 254 * g) OscData.oQ / 2 ^ 100 ∧
    pe 1 pO u g = ev2 (10000 / 463 * u) (10000 / 254 * g) OscData.oP₁ / 2 ^ 100 ∧
    pe 1 qO u g = ev2 (10000 / 463 * u) (10000 / 254 * g) OscData.oQ₁ / 2 ^ 100 := by
  have h := fun k M => polS_pe 50 (10000 / 463) (10000 / 254) k M u g
  push_cast at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pO, h, mat0.1]
  · rw [qO, h, mat0.2.1]
  · rw [pO, h, mat0.2.2.1]
  · rw [qO, h, mat0.2.2.2]

private theorem aT_in {R D : ℕ} (hD : 0 < D) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (a : List ℤ) :
    TIn 100 (aT R D a) y (aQ 100 a (((R : ℝ) / D) ^ 4)) ∧ TIn 100 (aT₁ R D a) y (aQ₁ 100 a (((R : ℝ) / D) ^ 4)) := by
  have c := TIn.con 100 (R ^ 4) (b := 8 * D ^ 4) (by positivity) y
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [show ((R ^ 4 : ℤ) : ℝ) / ((8 * D ^ 4 : ℕ) : ℝ) = ((R : ℝ) / D) ^ 4 / 8 by push_cast; field_simp] at c
  refine ⟨c.ev 2 h0 h1 a, ?_⟩
  have := (TIn.con 100 1 (b := 8) (by norm_num) y).mul 2 h0 h1 (c.ev 2 h0 h1 (Mathri.Poly.deriv a))
  rw [aQ₁, zf]
  refine cast (congrArg _ ?_) this
  push_cast; ring

theorem near_one {ρ : ℝ} (h0 : 0 < ρ) (h : |ρ ^ 2 - 1| ≤ 1 / 2 ^ 70) : |1 / ρ - 1| ≤ 1 / 2 ^ 70 ∧ |1 / √ρ - 1| ≤ 1 / 2 ^ 70 ∧ |√ρ - 1| ≤ 1 / 2 ^ 70 := by
  have b := abs_le.1 h
  have r1 : 3 / 4 ≤ ρ := by
    by_contra c
    have := mul_self_le_mul_self h0.le (not_le.1 c).le
    norm_num at b this
    linarith only [b.1, this]
  have s0 := Real.sqrt_pos.2 h0
  have sq := Real.sq_sqrt h0.le
  have s1 : 3 / 4 ≤ √ρ := Real.le_sqrt_of_sq_le (by linarith only [r1])
  have key : ∀ {x d : ℝ}, 1 ≤ d → x * d = ρ ^ 2 - 1 ∨ x * d = -(ρ ^ 2 - 1) → |x| ≤ 1 / 2 ^ 70 := fun {x d} hd e => by
    refine le_trans ?_ h
    have : |x * d| = |ρ ^ 2 - 1| := by rcases e with e | e <;> rw [e]; rw [abs_neg]
    rw [← this, abs_mul, abs_of_pos (by linarith only [hd] : 0 < d)]
    exact le_mul_of_one_le_right (abs_nonneg _) hd
  have m1 := mul_le_mul r1 (add_le_add_left r1 1) (by norm_num) h0.le
  have m2 := mul_le_mul (add_le_add_left s1 1) (add_le_add_left r1 1) (by norm_num) (by positivity : 0 ≤ √ρ + 1)
  have m3 := mul_le_mul s1 m2 (by norm_num) s0.le
  refine ⟨key (d := ρ * (ρ + 1)) (by linarith only [m1]) (.inr (by field_simp; ring)),
    key (d := √ρ * ((√ρ + 1) * (ρ + 1))) (by linarith only [m3]) (.inr ?_), key (d := (√ρ + 1) * (ρ + 1)) (by linarith only [m2]) (.inl ?_)⟩
  · rw [show (1 / √ρ - 1) * (√ρ * ((√ρ + 1) * (ρ + 1))) = (1 - √ρ ^ 2) * (ρ + 1) by field_simp; ring, sq]; ring
  · rw [show (√ρ - 1) * ((√ρ + 1) * (ρ + 1)) = (√ρ ^ 2 - 1) * (ρ + 1) by ring, sq]; ring

/-- The function: its solutions, the polynomial, the phase and the errors of the oscillating form. -/
structure Fun (f₀ f₁ : ℝ → ℝ) (a : List ℤ) (δ : ℝ) : Prop where
  y : ∀ {n : ℕ} {x : ℝ}, 2 ≤ n → 0 < x → (n : ℝ) ^ 2 < x ^ 2 → uN (n ^ 2) x ≤ 463 * 24 / 250000 → gN (n ^ 2) x ≤ 254 * 24 / 250000 →
    |√(2 / Real.pi) * yO n δ pO qO x - sN f₀ f₁ n x| ≤ 329 / 100 * (1 / 2 ^ 62) * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi * uN (n ^ 2) x)
  d : ∀ {n : ℕ} {x : ℝ}, 2 ≤ n → 0 < x → (n : ℝ) ^ 2 < x ^ 2 → uN (n ^ 2) x ≤ 463 * 24 / 250000 → gN (n ^ 2) x ≤ 254 * 24 / 250000 →
    |√(2 / Real.pi) * dO n δ pO qO x - dN f₀ f₁ n x| * √(uN (n ^ 2) x) ≤ 37 / 10 * (1 / 2 ^ 62) * (uN (n ^ 2) x + gN (n ^ 2) x / 3) * √(2 / Real.pi)

theorem fun_j : Fun (jR 0) (jR 1) aJ (-(Real.pi / 4)) :=
  ⟨fun hn hx hN hu hg => osc_j hn p₀ q₀ (by norm_num) res (by norm_num) hx hN hu hg,
    fun hn hx hN hu hg => osc_dj hn p₀ q₀ (by norm_num) res (by norm_num) (by norm_num) hx hN hu hg⟩

theorem fun_y : Fun (yR 0) (yR 1) aY (-(Real.pi / 4) - Real.pi / 2) :=
  ⟨fun hn hx hN hu hg => osc_y hn p₀ q₀ (by norm_num) res (by norm_num) hx hN hu hg,
    fun hn hx hN hu hg => osc_dy hn p₀ q₀ (by norm_num) res (by norm_num) (by norm_num) hx hN hu hg⟩

/-- The edge at `σ = r⁴/θ`. -/
theorem geo {n R D : ℕ} (hn : 16 ≤ n) (hR : 0 < R) (hD : 0 < D) {σ : ℝ} (hσ : θn n * σ = ((R : ℝ) / D) ^ 4) (s1 : σ ≤ 133 / 200) :
    0 < σ ∧ 0 < TF.S σ ∧ 0 < TF.ρ σ ∧ |TF.ρ σ ^ 2 - 1| ≤ 1 / 2 ^ 70 ∧ 0 < TF.x n σ ∧ (n : ℝ) ^ 2 < TF.x n σ ^ 2 ∧
      uN ((n : ℝ) ^ 2) (TF.x n σ) = TF.S σ * σ * (1 / TF.ρ σ) * ((D : ℝ) / R) ^ 6 ∧
      gN ((n : ℝ) ^ 2) (TF.x n σ) = (TF.S σ * (1 / TF.ρ σ)) ^ 3 * ((D : ℝ) / R) ^ 6 / 2 ∧
      uN ((n : ℝ) ^ 2) (TF.x n σ) = TF.S σ / (θn n * ((R : ℝ) / D) ^ 2 * TF.ρ σ) ∧
      ∀ φ, |thN n φ (TF.x n σ) - (2 / 3 * ((R : ℝ) / D) ^ 6 + φ)| ≤ 2 / 3 * (1 / 2 ^ 70) * ((R : ℝ) / D) ^ 6 := by
  have hθ := θn_ge hn
  have p : 0 < θn n := by linarith only [hθ]
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have r0 : 0 < (R : ℝ) / D := by positivity
  have n0 : 0 < n := by omega
  have s0 : 0 < σ := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos p.le (not_lt.1 c)
    linarith only [this, hσ, pow_pos r0 4]
  have Z : ∀ s, 0 ≤ s → s ≤ σ → ZOK TF.P TF.k (1 / 2 ^ 70) (1 / 2 ^ 61) (zf 100 TransData.pZ ((200 * s + 129) / 262)) s :=
    fun s h0 h1 => Cert.TransZ.ok (by linarith only [h0]) (h1.trans s1)
  have z := Z σ s0.le le_rfl
  obtain ⟨u1, u2⟩ := u_eq n0 p (θn_cube n) s0 (by norm_num) z
  obtain ⟨r1, r2, -, -⟩ := rho_near s0 (by norm_num) z
  obtain ⟨g1, g2, g3⟩ := g_eq p r0 (θn_cube n) hσ r1 u2
  have q : √(((R : ℝ) / D) ^ 4) = ((R : ℝ) / D) ^ 2 := by rw [show ((R : ℝ) / D) ^ 4 = (((R : ℝ) / D) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨s0, S_pos z, r1, r2, xL_pos (by exact_mod_cast n0) z.z, u1, g1.trans ?_, g2.trans ?_, g3, fun φ => ?_⟩
  · field_simp
  · field_simp
  · have := phase (φ := φ) n0 p (θn_cube n) s0 (by norm_num) Z
    rw [hσ, q, ← pow_add] at this
    exact this

private theorem trig {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) {x y e : ℝ} {c : ℤ} (h : |x - y| ≤ 2 / 3 * (1 / 2 ^ 70) * e) (he : e ≤ 21)
    (hc : |f y - c / 2 ^ 100| ≤ 1 / 2 ^ 71) : |f x - c / 2 ^ 100| ≤ ((2 ^ 35 : ℕ) : ℝ) / 2 ^ 100 := by
  have a := abs_add_le (f x - f y) (f y - c / 2 ^ 100)
  rw [sub_add_sub_cancel] at a
  have b := (hf x y).trans h
  norm_num at a b hc ⊢
  linarith only [a, b, hc, he]

theorem one {f₀ f₁ : ℝ → ℝ} {a : List ℤ} {δ : ℝ} (F : Fun f₀ f₁ a δ) {n R D : ℕ} (hn : 16 ≤ n) (hR : 0 < R) (hD : 0 < D) {c s : ℤ} {E : EV} {y : ℝ}
    (h0 : 0 ≤ y) (h1 : y ≤ 1) (hE : EVIn TF OF R D E y (((R : ℝ) / D) ^ 4 / θn n) (1 / TF.ρ (((R : ℝ) / D) ^ 4 / θn n)))
    (s1 : ((R : ℝ) / D) ^ 4 / θn n ≤ 133 / 200)
    (H : edgeK 100 18 R D (2 ^ 30) ⟨[c], 2 ^ 35⟩ ⟨[s], 2 ^ 35⟩ (aT R D a) (aT₁ R D a) (2 ^ 37) (2 ^ 37) E = true)
    (hr : ((R : ℝ) / D) ^ 6 ≤ 21) (hr' : 1 ≤ (R : ℝ) / D) (hc : |Real.cos (2 / 3 * ((R : ℝ) / D) ^ 6 + δ) - c / 2 ^ 100| ≤ 1 / 2 ^ 71)
    (hs : |Real.sin (2 / 3 * ((R : ℝ) / D) ^ 6 + δ) - s / 2 ^ 100| ≤ 1 / 2 ^ 71)
    (hu : uN ((n : ℝ) ^ 2) (TF.x n (((R : ℝ) / D) ^ 4 / θn n)) ≤ 463 * 24 / 250000)
    (hg : gN ((n : ℝ) ^ 2) (TF.x n (((R : ℝ) / D) ^ 4 / θn n)) ≤ 254 * 24 / 250000) (hL : |TF.L (((R : ℝ) / D) ^ 4 / θn n)| ≤ 4) :
    |(R : ℝ) / D * tE f₀ f₁ a n (((R : ℝ) / D) ^ 4)| ≤ 1 / 2 ^ 62 ∧ |tV f₀ f₁ a n (((R : ℝ) / D) ^ 4) / ((R : ℝ) / D)| ≤ 1 / 2 ^ 62 := by
  have hθ := θn_ge hn
  have p : 0 < θn n := by linarith only [hθ]
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have r0 : 0 < (R : ℝ) / D := by positivity
  set σ := ((R : ℝ) / D) ^ 4 / θn n with hσ
  have hσ' : θn n * σ = ((R : ℝ) / D) ^ 4 := by rw [hσ]; field_simp
  obtain ⟨σ0, S0, ρ0, ρ1, x0, N, u1, g1, u2, ph⟩ := geo hn hR hD hσ' s1
  obtain ⟨k3, k1, k2⟩ := near_one ρ0 ρ1
  have cz := trig Real.abs_cos_sub_cos_le (ph δ) hr hc
  have sz := trig Real.abs_sin_sub_sin_le (ph δ) hr hs
  obtain ⟨q1, q2⟩ := aT_in (R := R) hD h0 h1 a
  obtain ⟨p1, p2, p3, p4⟩ := peO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))
  have hk : ((2 ^ 30 : ℕ) : ℝ) / 2 ^ 100 = 1 / 2 ^ 70 := by norm_num
  have hn' : 2 ≤ n := by omega
  have E1 := F.y hn' x0 N hu hg
  have E2 := F.d hn' x0 N hu hg
  have u0 := uN_pos N
  have g0 : 0 ≤ gN ((n : ℝ) ^ 2) (TF.x n σ) := gN_nonneg N
  have e1 : 1 / θn n = σ * ((D : ℝ) / R) ^ 4 := by rw [hσ]; field_simp
  have e2 : 1 / θn n ^ 2 = σ ^ 2 * ((D : ℝ) / R) ^ 8 := by rw [← one_div_pow, e1]; ring
  have e3 : 1 / θn n ^ 3 = σ ^ 3 * ((D : ℝ) / R) ^ 12 := by rw [← one_div_pow, e1]; ring
  have e4 : 512 / θn n ^ 3 = 512 * (σ ^ 3 * ((D : ℝ) / R) ^ 12) := by rw [← e3]; ring
  have hp : TIn 100 E.p y (pe 0 pO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))) := cast (congrArg (TIn 100 E.p y) (by rw [p1, u1, g1]; simp only [OF, TF]; push_cast; rfl)) hE.hp
  have hq : TIn 100 E.q y (pe 0 qO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))) := cast (congrArg (TIn 100 E.q y) (by rw [p2, u1, g1]; simp only [OF, TF]; push_cast; rfl)) hE.hq
  have hp₁ : TIn 100 E.p₁ y (pe 1 pO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))) := cast (congrArg (TIn 100 E.p₁ y) (by rw [p3, u1, g1]; simp only [OF, TF]; push_cast; rfl)) hE.hp₁
  have hq₁ : TIn 100 E.q₁ y (pe 1 qO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))) := cast (congrArg (TIn 100 E.q₁ y) (by rw [p4, u1, g1]; simp only [OF, TF]; push_cast; rfl)) hE.hq₁
  have hu' := hE.hu
  have hg' := hE.hg
  have hA := hE.hA
  have hB := hE.hB
  have hA₁ := hE.hA₁
  have hB₁ := hE.hB₁
  rw [← u1] at hu'
  rw [← g1] at hg'
  rw [← e4] at hA hB hA₁ hB₁
  obtain ⟨K1, K2⟩ := edgeK_ok hR hD h0 h1 H hE.hσ hE.hL hu' hg' hp hq hp₁ hq₁ hA hB hA₁ hB₁ (TIn.near y cz) (TIn.near y sz) q1 q2
    (by rw [hk]; exact k1) (by rw [hk]; exact k2)
  obtain ⟨V1, V2⟩ := edge_vals (θ := θn n) (r := (R : ℝ) / D) (σ := σ) (S := TF.S σ) (L := TF.L σ) (ρ := TF.ρ σ) (a := √(2 / Real.pi))
    (P := pe 0 pO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ)) * Real.cos (thN n δ (TF.x n σ)))
    (Q := pe 0 qO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ)) * Real.sin (thN n δ (TF.x n σ)))
    (M := (uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ)) *
      ((pe 0 pO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ)) / 2 + pe 1 pO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))) *
        Real.cos (thN n δ (TF.x n σ)) -
      (pe 0 qO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ)) / 2 + pe 1 qO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ))) *
        Real.sin (thN n δ (TF.x n σ))))
    (N := pe 0 pO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ)) * Real.sin (thN n δ (TF.x n σ)) +
      pe 0 qO (uN ((n : ℝ) ^ 2) (TF.x n σ)) (gN ((n : ℝ) ^ 2) (TF.x n σ)) * Real.cos (thN n δ (TF.x n σ)))
    (ν := 329 / 100 * (1 / 2 ^ 62) * (uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3))
    (ν' := 37 / 10 * (1 / 2 ^ 62) * (uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3))
    (F := TF.f (θn n) (aQ 100 a) (aQ₁ 100 a) (((R : ℝ) / D) ^ 4)) (F₁ := TF.f₁ (θn n) (aQ 100 a) (aQ₁ 100 a) (((R : ℝ) / D) ^ 4))
    p r0 hσ' S0 ρ0 σ0 a_pos u0 u2 rfl (by rw [dO, dF]; ring) (by rw [← Real.sqrt_mul (by positivity)]; exact E1) E2
  have f0 : TF.f (θn n) (aQ 100 a) (aQ₁ 100 a) (((R : ℝ) / D) ^ 4) = tf TF.P TF.A (512 / θn n ^ 3) σ * aQ 100 a (((R : ℝ) / D) ^ 4) +
      tf TF.P TF.B (512 / θn n ^ 3) σ * aQ₁ 100 a (((R : ℝ) / D) ^ 4) * σ ^ 2 * ((D : ℝ) / R) ^ 8 := by
    change tf TF.P TF.A (512 / θn n ^ 3) σ * _ + tf TF.P TF.B (512 / θn n ^ 3) σ * _ / θn n ^ 2 = _
    linear_combination tf TF.P TF.B (512 / θn n ^ 3) σ * aQ₁ 100 a (((R : ℝ) / D) ^ 4) * e2
  have f1 : TF.f₁ (θn n) (aQ 100 a) (aQ₁ 100 a) (((R : ℝ) / D) ^ 4) = (tf₁ TF.P TF.A (512 / θn n ^ 3) σ - σ * tf TF.P TF.B (512 / θn n ^ 3) σ) *
      aQ 100 a (((R : ℝ) / D) ^ 4) * σ * ((D : ℝ) / R) ^ 4 +
      (tf TF.P TF.A (512 / θn n ^ 3) σ + tf₁ TF.P TF.B (512 / θn n ^ 3) σ * σ ^ 3 * ((D : ℝ) / R) ^ 12) * aQ₁ 100 a (((R : ℝ) / D) ^ 4) := by
    change (tf₁ TF.P TF.A (512 / θn n ^ 3) σ - σ * tf TF.P TF.B (512 / θn n ^ 3) σ) * _ / θn n +
      (tf TF.P TF.A (512 / θn n ^ 3) σ + tf₁ TF.P TF.B (512 / θn n ^ 3) σ / θn n ^ 3) * _ = _
    linear_combination (tf₁ TF.P TF.A (512 / θn n ^ 3) σ - σ * tf TF.P TF.B (512 / θn n ^ 3) σ) * aQ 100 a (((R : ℝ) / D) ^ 4) * e1 +
      tf₁ TF.P TF.B (512 / θn n ^ 3) σ * aQ₁ 100 a (((R : ℝ) / D) ^ 4) * e3
  rw [← f0] at K1
  rw [← f1] at K2
  have k2' : ((2 ^ 37 : ℕ) : ℝ) / 2 ^ 100 = 1 / 2 / 2 ^ 62 := by norm_num
  rw [k2'] at K1 K2
  have t1 : 1 / √(TF.ρ σ) ≤ 101 / 100 := by have := (abs_le.1 k1).2; norm_num at this ⊢; linarith only [this]
  have t2 : √(TF.ρ σ) ≤ 101 / 100 := by have := (abs_le.1 k2).2; norm_num at this ⊢; linarith only [this]
  have w : uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3 ≤ 53 / 1000 := by linarith only [hu, hg]
  have w0 : 0 ≤ uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3 := by linarith only [u0, g0]
  have b1 : 329 / 100 * (1 / 2 ^ 62) * (uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3) / √(TF.ρ σ) ≤ 18 / 100 / 2 ^ 62 := by
    rw [div_eq_mul_one_div _ √(TF.ρ σ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num)) t1 (by positivity) (by norm_num)).trans (by norm_num)
  have b2 : 37 / 10 * (1 / 2 ^ 62) * (uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3) * √(TF.ρ σ) ≤ 20 / 100 / 2 ^ 62 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num)) t2 (by positivity) (by norm_num)).trans (by norm_num)
  have r6 : (1 : ℝ) ≤ ((R : ℝ) / D) ^ 6 := one_le_pow₀ hr'
  have b3 : |TF.L σ| * σ / (2 * ((R : ℝ) / D) ^ 6) *
      (329 / 100 * (1 / 2 ^ 62) * (uN ((n : ℝ) ^ 2) (TF.x n σ) + gN ((n : ℝ) ^ 2) (TF.x n σ) / 3) / √(TF.ρ σ)) ≤ 25 / 100 / 2 ^ 62 := by
    have c : |TF.L σ| * σ / (2 * ((R : ℝ) / D) ^ 6) ≤ 133 / 100 :=
      (div_le_div₀ (by norm_num) (mul_le_mul hL s1 σ0.le (by norm_num)) (by norm_num) (by linarith only [r6] : (2 : ℝ) ≤ 2 * ((R : ℝ) / D) ^ 6)).trans (by norm_num)
    exact (mul_le_mul c b1 (by positivity) (by norm_num)).trans (by norm_num)
  constructor
  · have t := abs_add_le _ _ |>.trans (add_le_add V1 K1)
    refine le_trans (le_of_eq (congrArg _ ?_)) (t.trans ?_)
    · change _ * (_ - _) = _; ring
    · linarith only [b1]
  · have t := abs_add_le _ _ |>.trans (add_le_add V2 K2)
    refine le_trans (le_of_eq (congrArg _ ?_)) (t.trans ?_)
    · change (_ - _) / _ = _
      rw [show ((D : ℝ) / R) = 1 / ((R : ℝ) / D) by field_simp]; ring
    · linarith only [b2, b3]

end Mathri.Special.BesselN.F64.TransStart
