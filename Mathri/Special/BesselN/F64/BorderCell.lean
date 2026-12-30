/-
Bounds of `K(σ) = Z/σ` on cells of `σ`, and of the forms of the borders from them (`kAll`); see `Border`.
-/
module

public import Mathri.Special.BesselN.F64.Fit
public import Mathri.Special.BesselN.F64.TransForm
public import Mathri.Special.BesselN.TransRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Mathri.Special.BesselN.F64.Border

open Mathri.Poly Mathri.Special.BesselN Mathri.Special.BesselN.F64 Mathri.Special.BesselN.F64.TransForm

/-- `Z/σ`. -/
noncomputable def kk (σ : ℝ) : ℝ := ev TransData.kZ σ / 2 ^ 100

theorem zf_eq (σ : ℝ) : zf TF.P (0 :: TF.k) σ = σ * kk σ := by
  show ev1 σ (0 :: TransData.kZ) / 2 ^ 100 = _
  rw [ev1, ev1_eq, kk]; push_cast; ring

/-! ## Bounds of `K` on cells -/

/-- `k₀ ≤ 10⁴·K ≤ k₁` on `[l, h]/1000`. -/
def kCell (l h k₀ k₁ : ℤ) : Bool :=
  force (add (smul 20000 TransData.kZ) [-((k₀ + k₁) * 2 ^ 100)]) fun f => forceZ ((k₁ - k₀) * 2 ^ 100) fun B => tiles 1000 f B l h [h]

private theorem kCell_ok {l h k₀ k₁ : ℤ} (H : kCell l h k₀ k₁ = true) (hl : l < h) {σ : ℝ} (h0 : (l : ℝ) ≤ 1000 * σ) (h1 : 1000 * σ ≤ h) :
    (k₀ : ℝ) / 10000 ≤ kk σ ∧ kk σ ≤ (k₁ : ℝ) / 10000 := by
  rw [kCell, force_eq, forceZ_eq] at H
  have t := tiles_spec H hl (by exact_mod_cast h0) (by exact_mod_cast h1)
  rw [ev_add, ev_smul] at t
  simp only [ev] at t
  push_cast at t
  have e : ev TransData.kZ σ = 2 ^ 100 * kk σ := by rw [kk]; field_simp
  rw [e] at t
  obtain ⟨a, b⟩ := abs_le.1 t
  have p : (0 : ℝ) < 2 ^ 100 := by positivity
  constructor
  · have : 2 ^ 100 * (k₀ : ℝ) ≤ 2 ^ 100 * (10000 * kk σ) := by linarith only [a]
    have := le_of_mul_le_mul_left this p
    linarith only [this]
  · have : 2 ^ 100 * (10000 * kk σ) ≤ 2 ^ 100 * (k₁ : ℝ) := by linarith only [b]
    have := le_of_mul_le_mul_left this p
    linarith only [this]

/-- Cells from `l` to `h`, each its end and the bounds of `K`, on which `P s₀ s₁ k₀ k₁` holds. -/
def kAll (P : ℚ → ℚ → ℚ → ℚ → Bool) (h : ℤ) : ℤ → List (ℤ × ℤ × ℤ) → Bool
  | l, [] => decide (l = h)
  | l, (e, k₀, k₁) :: L => decide (l < e) && kCell l e k₀ k₁ && P (l / 1000) (e / 1000) (k₀ / 10000) (k₁ / 10000) && kAll P h e L

theorem kAll_ok {P : ℚ → ℚ → ℚ → ℚ → Bool} {h : ℤ} {σ : ℝ} (h1 : 1000 * σ ≤ h) : ∀ (L : List (ℤ × ℤ × ℤ)) (l : ℤ), kAll P h l L = true → l < h →
    (l : ℝ) ≤ 1000 * σ → ∃ s₀ s₁ k₀ k₁ : ℚ, P s₀ s₁ k₀ k₁ = true ∧ (s₀ : ℝ) ≤ σ ∧ σ ≤ s₁ ∧ (k₀ : ℝ) ≤ kk σ ∧ kk σ ≤ k₁
  | [], l, H, hl, _ => by rw [kAll, decide_eq_true_eq] at H; omega
  | (e, k₀, k₁) :: L, l, H, hl, h0 => by
    simp only [kAll, Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := H
    rcases le_or_gt (1000 * σ) e with g | g
    · obtain ⟨u, v⟩ := kCell_ok b a h0 g
      refine ⟨_, _, _, _, c, ?_, ?_, ?_, ?_⟩ <;> push_cast
      · linarith only [h0]
      · linarith only [g]
      · exact u
      · exact v
    · exact kAll_ok h1 L e d (by exact_mod_cast g.trans_le h1) g.le

/-- `4R·(-K)…` is below `C`: the form of `phi_at` for `t³ = -R`. -/
def pUp (R C : ℚ) (s₀ s₁ k₀ k₁ : ℚ) : Bool :=
  decide (s₁ ≤ 0) && decide (0 ≤ k₀) && decide (4 * R * k₁ ^ 3 * (1 + 11 * (-s₀ * k₁)) ≤ C * (1 + -s₁ * k₀) ^ 4)

/-- It is above `C`. -/
def pLo (R C : ℚ) (s₀ s₁ k₀ k₁ : ℚ) : Bool :=
  decide (s₁ ≤ 0) && decide (0 ≤ k₀) && decide (C * (1 + -s₀ * k₁) ^ 4 ≤ 4 * R * k₀ ^ 3 * (1 + 11 * (-s₁ * k₀)))

/-- The form of `rho_at` for `t³ = R` is above `C`. -/
def pO (R C : ℚ) (s₀ s₁ k₀ k₁ : ℚ) : Bool :=
  decide (0 ≤ s₀) && decide (0 ≤ k₀) && decide (s₁ * k₁ ≤ 1) && decide (C * (1 - s₀ * k₀) ^ 3 ≤ 4 * R * k₀ ^ 3)

theorem pUp_ok {R C s₀ s₁ k₀ k₁ : ℚ} (H : pUp R C s₀ s₁ k₀ k₁ = true) (hR : 0 ≤ R) (hC : 0 ≤ C) {σ : ℝ} (a : (s₀ : ℝ) ≤ σ) (b : σ ≤ s₁)
    (c : (k₀ : ℝ) ≤ kk σ) (d : kk σ ≤ k₁) : 4 * (R : ℝ) * kk σ ^ 3 * (1 + 11 * (-σ * kk σ)) ≤ C * (1 + -σ * kk σ) ^ 4 := by
  simp only [pUp, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have h1 : (s₁ : ℝ) ≤ 0 := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ k₀ := by exact_mod_cast h2
  have h3 : 4 * (R : ℝ) * k₁ ^ 3 * (1 + 11 * (-s₀ * k₁)) ≤ C * (1 + -s₁ * k₀) ^ 4 := by exact_mod_cast h3
  have hR : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have k0 := h2.trans c
  have s0 : 0 ≤ -σ := by linarith only [b, h1]
  have z1 : -σ * kk σ ≤ -s₀ * k₁ := mul_le_mul (by linarith only [a]) d k0 (by linarith only [a, s0])
  have z0 : -(s₁ : ℝ) * k₀ ≤ -σ * kk σ := mul_le_mul (by linarith only [b]) c h2 s0
  have z2 : 0 ≤ -(s₁ : ℝ) * k₀ := mul_nonneg (by linarith only [h1]) h2
  calc _ ≤ 4 * (R : ℝ) * k₁ ^ 3 * (1 + 11 * (-s₀ * k₁)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k0 d 3) (by positivity)) (by linarith only [z1]) (by linarith only [z0, z2]) ?_
        have := k0.trans d
        positivity
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [z2]) (by linarith only [z0]) 4) hC

theorem pLo_ok {R C s₀ s₁ k₀ k₁ : ℚ} (H : pLo R C s₀ s₁ k₀ k₁ = true) (hR : 0 ≤ R) (hC : 0 ≤ C) {σ : ℝ} (a : (s₀ : ℝ) ≤ σ) (b : σ ≤ s₁)
    (c : (k₀ : ℝ) ≤ kk σ) (d : kk σ ≤ k₁) : C * (1 + -σ * kk σ) ^ 4 ≤ 4 * (R : ℝ) * kk σ ^ 3 * (1 + 11 * (-σ * kk σ)) := by
  simp only [pLo, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have h1 : (s₁ : ℝ) ≤ 0 := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ k₀ := by exact_mod_cast h2
  have h3 : C * (1 + -s₀ * k₁) ^ 4 ≤ 4 * (R : ℝ) * k₀ ^ 3 * (1 + 11 * (-s₁ * k₀)) := by exact_mod_cast h3
  have hR : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have k0 := h2.trans c
  have s0 : 0 ≤ -σ := by linarith only [b, h1]
  have z1 : -σ * kk σ ≤ -s₀ * k₁ := mul_le_mul (by linarith only [a]) d k0 (by linarith only [a, s0])
  have z0 : -(s₁ : ℝ) * k₀ ≤ -σ * kk σ := mul_le_mul (by linarith only [b]) c h2 s0
  have z2 : 0 ≤ -(s₁ : ℝ) * k₀ := mul_nonneg (by linarith only [h1]) h2
  calc _ ≤ C * (1 + -(s₀ : ℝ) * k₁) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [z0, z2]) (by linarith only [z1]) 4) hC
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 c 3) (by positivity)) (by linarith only [z0]) (by linarith only [z2]) (by positivity)

theorem pO_ok {R C s₀ s₁ k₀ k₁ : ℚ} (H : pO R C s₀ s₁ k₀ k₁ = true) (hR : 0 ≤ R) (hC : 0 ≤ C) {σ : ℝ} (a : (s₀ : ℝ) ≤ σ) (b : σ ≤ s₁)
    (c : (k₀ : ℝ) ≤ kk σ) (d : kk σ ≤ k₁) : C * (1 - σ * kk σ) ^ 3 ≤ 4 * (R : ℝ) * kk σ ^ 3 := by
  simp only [pO, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := H
  have h1 : (0 : ℝ) ≤ s₀ := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ k₀ := by exact_mod_cast h2
  have h4 : (s₁ : ℝ) * k₁ ≤ 1 := by exact_mod_cast h4
  have h3 : C * (1 - s₀ * k₀) ^ 3 ≤ 4 * (R : ℝ) * k₀ ^ 3 := by exact_mod_cast h3
  have hR : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have k0 := h2.trans c
  have s0 := h1.trans a
  have z1 : σ * kk σ ≤ s₁ * k₁ := mul_le_mul b d k0 (s0.trans b)
  have z0 : (s₀ : ℝ) * k₀ ≤ σ * kk σ := mul_le_mul a c h2 s0
  calc _ ≤ C * (1 - (s₀ : ℝ) * k₀) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [z1, h4]) (by linarith only [z0]) 3) hC
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 c 3) (by positivity)

set_option maxRecDepth 100000

theorem e16 : kAll (pUp ((37 / 25) ^ 12) 510) (-599) (-600) [(-599, 9840, 9845)] = true := by decide +kernel
theorem e17 : kAll (pUp ((73 / 50) ^ 12) 510) (-489) (-546) [(-518, 9970, 10033), (-504, 10030, 10060), (-497, 10057, 10073), (-489, 10070, 10088)] = true := by
  decide +kernel
theorem e21 : kAll (pUp ((36 / 25) ^ 12) 510) (-331) (-449) [(-420, 10151, 10193), (-405, 10190, 10211), (-390, 10208, 10227), (-376, 10224, 10240),
    (-369, 10237, 10246), (-361, 10243, 10252), (-354, 10249, 10257), (-346, 10254, 10263), (-343, 10260, 10264), (-339, 10261, 10267), (-335, 10264, 10269),
    (-333, 10266, 10270), (-331, 10267, 10271)] = true := by decide +kernel
theorem e34 : kAll (pUp ((139 / 100) ^ 12) 510) 0 (-283) [(-213, 10270, 10286), (-142, 10216, 10273), (-71, 10125, 10219), (0, 9999, 10128)] = true := by
  decide +kernel
theorem low : kAll (pLo ((81 / 16) ^ 3) 512) 0 (-633) [(-614, 9750, 9806), (-594, 9803, 9858), (-554, 9855, 9955), (-475, 9952, 10112), (-396, 10109, 10221),
    (-317, 10218, 10277), (-238, 10274, 10286), (-159, 10232, 10282), (-80, 10138, 10235), (-40, 10074, 10141), (-20, 10037, 10077), (-10, 10018, 10040),
    (-5, 10008, 10021), (-3, 10004, 10011), (0, 9999, 10007)] = true := by decide +kernel
theorem o16 : kAll (pO ((3 / 2) ^ 12) 1737) 633 545 [(567, 8262, 8343), (589, 8184, 8265), (633, 8029, 8187)] = true := by decide +kernel
theorem o21 : kAll (pO ((25 / 16) ^ 12) 1737) 622 489 [(622, 8068, 8540)] = true := by decide +kernel
theorem o31 : kAll (pO ((83 / 50) ^ 12) 1737) 611 0 [(9, 9980, 10001), (19, 9959, 9983), (38, 9918, 9962), (76, 9830, 9921), (152, 9632, 9833),
    (305, 9166, 9635), (611, 8106, 9169)] = true := by decide +kernel
theorem o16c : kAll (pO ((3 / 2) ^ 12) 2201) 633 632 [(633, 8029, 8035)] = true := by decide +kernel

end Mathri.Special.BesselN.F64.Border
