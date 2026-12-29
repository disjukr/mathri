/-
The check of the cells `c = 0` and `c = 2` of the binary64 `riemann_zeta`, whose edge is the pole at 1
(`halfOK`). `Mathri.Special.RiemannZeta.edgeOK` bounds a polynomial past the edge of its cell, too far for
this accuracy.
-/
module

public import Mathri.Special.RiemannZeta.Check

@[expose] public section

namespace Mathri.Special.RiemannZeta.F64

open Mathri.Poly

/-- `2^n·p((v - t)/2)`, `n` the length of `p`. -/
def halve (t : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => force (halve t p) fun q => add [a * 2 ^ (p.length + 1)] (mulLin (-t) 1 q)

theorem ev_halve (t : ℤ) : ∀ (p : List ℤ) (v : ℝ), ev (halve t p) v = 2 ^ p.length * ev p ((v - t) / 2)
  | [], v => by simp [halve, ev]
  | a :: p, v => by
    rw [halve, force_eq, ev_add, ev_mulLin, ev_halve t p]
    simp only [ev, List.length_cons, pow_succ]; push_cast; ring

/-- The check of the cell `c = 1 - t`, `t = ±1`: near 1 on the half of `[-1, 1]` that the cell has. -/
def halfOK (E : EmData) (M : ℕ) (Z : Sz) (t : ℤ) (P : List ℤ) (r B1 B2 εn εd : ℕ) : Bool :=
  szOK E M Z 1 r && szOK E M Z (1 - t) r && decide (t = 1 ∨ t = -1) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D 1) (fun F =>
    force (add (shift t P) (smul (-1) F.p.tail)) fun D =>
      supLe (halve t D) B1 && decide ((B1 + 2 ^ D.length * (F.e + r)) * 2 ^ εd ≤ εn * (2 ^ Z.K * 2 ^ D.length))) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D (1 - t)) fun F =>
    supLe (add (add (mulLin (-t) 1 P) [2 ^ Z.K]) (smul (-1) F.p)) B2 &&
    decide ((B2 + (2 * F.e + r)) * 2 ^ εd ≤ εn * 2 ^ Z.K)

theorem halfOK_spec {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {t : ℤ} {P : List ℤ} {r B1 B2 εn εd : ℕ}
    (h : halfOK E M Z t P r B1 B2 εn εd = true) {x : ℝ} (hx : |x| ≤ 1) (hs : 1 - (t : ℝ) + x ≠ 1) :
    |ev P x / 2 ^ Z.K - (zetaR (1 - t + x) - 1 / (1 - t + x - 1))| ≤ εn / 2 ^ εd := by
  simp only [halfOK, iforce_eq, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, ht⟩, h3, h4⟩, h5, h6⟩ := h
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  have hd : (0 : ℝ) < 2 ^ εd := by positivity
  have hw0 : x - t ≠ 0 := fun h => hs (by linarith only [h])
  rw [show (1 : ℝ) - t + x - 1 = x - t by ring, le_div_iff₀ hd]
  have key : ∀ (B q : ℝ), B * 2 ^ εd ≤ εn * 2 ^ Z.K → 2 ^ Z.K * |q| ≤ B → |q| * 2 ^ εd ≤ εn := by
    intro B q a1 a2
    have := (mul_le_mul_of_nonneg_right a2 hd.le).trans a1
    exact le_of_mul_le_mul_left (by linarith only [this]) hK
  by_cases hu : |x - t| ≤ 1
  · obtain ⟨⟨g, g1, -, g3⟩, hR⟩ := szOK_spec hE h1
    have r1 := (hR (x - t) hu (by push_cast; intro h; exact hw0 (by linarith only [h])) 1 hu (Or.inl le_rfl)).2
    have hN : (0 : ℝ) < Z.N := by
      simp only [szOK, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact_mod_cast h1.1.1.1.1.1.1.2
    have h0 : emMain Z.N Z.k ((1 : ℤ) : ℝ) 0 = 1 := by
      rw [emMain]; push_cast
      rw [sub_self, add_zero, zero_mul, zero_add, add_zero, Real.rpow_neg_one, mul_inv_cancel₀ hN.ne']
    rw [g1 _ hu, h0] at r1
    have g4 := g3 _ hu
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    have hv : |2 * (x - t) + t| ≤ 1 := by
      obtain ⟨x1, x2⟩ := abs_le.1 hx
      rcases ht with rfl | rfl <;> push_cast at u1 u2 ⊢ <;> rw [abs_le] <;> constructor <;>
        linarith only [u1, u2, x1, x2]
    have s3 := supLe_spec h3 hv
    dsimp only at g4
    generalize emF E Z.K Z.N Z.k Z.m Z.D 1 = F at *
    rw [ev_halve, show (2 * (x - t) + t - t) / 2 = x - t by ring] at s3
    have h4' : (B1 + 2 ^ (add (shift t P) (smul (-1) F.p.tail)).length * (F.e + r) : ℝ) * 2 ^ εd ≤
        εn * (2 ^ Z.K * 2 ^ (add (shift t P) (smul (-1) F.p.tail)).length) := by exact_mod_cast h4
    have hn : (0 : ℝ) < 2 ^ (add (shift t P) (smul (-1) F.p.tail)).length := by positivity
    rw [abs_mul, abs_of_pos hn] at s3
    generalize (2 : ℝ) ^ (add (shift t P) (smul (-1) F.p.tail)).length = n2 at *
    -- the bound per unit
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |ev (add (shift t P) (smul (-1) F.p.tail)) (x - t)| := ⟨_, rfl⟩
    have h4 : (B + (F.e + r)) * 2 ^ εd ≤ εn * 2 ^ Z.K := by
      have k := mul_le_mul_of_nonneg_right (add_le_add_right s3 (n2 * (F.e + r))) hd.le
      rw [← hB] at k
      refine le_of_mul_le_mul_left ?_ hn
      linarith only [k, h4']
    have s3 := hB.ge
    rw [ev_add, ev_shift, ev_smul, sub_add_cancel] at s3
    push_cast at s3 r1
    rw [show (1 : ℝ) + (x - t) = 1 - t + x by ring] at r1
    refine key _ _ h4 ?_
    set z := zetaR (1 - t + x)
    have e : 2 ^ Z.K * ((1 - 1 + (x - t)) * z) - 2 ^ Z.K * (1 + (x - t) * g (x - t)) =
        (1 - 1 + (x - t)) * (2 ^ Z.K * (z - 1 / (x - t)) - 2 ^ Z.K * g (x - t)) := by field_simp; ring
    rw [e, abs_mul] at r1
    have r2 := le_of_mul_le_mul_left r1 (abs_pos.2 (by simpa using hw0))
    have e2 : 2 ^ Z.K * |ev P x / 2 ^ Z.K - (z - 1 / (x - t))| = |ev P x - 2 ^ Z.K * (z - 1 / (x - t))| := by
      rw [← abs_of_pos hK, ← abs_mul, abs_of_pos hK, mul_sub, mul_div_cancel₀ _ hK.ne']
    rw [e2]
    rw [abs_le] at *
    constructor <;> linarith only [s3.1, s3.2, r2.1, r2.2, g4.1, g4.2]
  · obtain ⟨hF, hR⟩ := szOK_spec hE h2
    have r1 := (hR x hx (by push_cast; exact hs) 1 hx (Or.inl le_rfl)).1
    have g4 := hF.iok x hx
    have s3 := supLe_spec h5 hx
    dsimp only at g4
    generalize emF E Z.K Z.N Z.k Z.m Z.D (1 - t) = F at *
    rw [ev_add, ev_add, ev_mulLin, ev_smul] at s3
    simp only [ev, mul_zero, add_zero] at s3
    push_cast at s3 r1 g4
    refine key (B2 + (2 * F.e + r)) _ (by exact_mod_cast h6) ?_
    set z := zetaR (1 - t + x)
    have k1 : |(x - t) * ev P x + 2 ^ Z.K - 2 ^ Z.K * ((x - t) * z)| ≤ B2 + (2 * F.e + r) := by
      rw [show (1 : ℝ) - t - 1 + x = x - t by ring] at r1
      rw [abs_le] at *
      constructor <;> linarith only [s3.1, s3.2, r1.1, r1.2, g4.1, g4.2]
    have e : (x - t) * ev P x + 2 ^ Z.K - 2 ^ Z.K * ((x - t) * z) =
        (x - t) * (2 ^ Z.K * (ev P x / 2 ^ Z.K - (z - 1 / (x - t)))) := by field_simp; ring
    rw [e, abs_mul, abs_mul, abs_of_pos hK] at k1
    exact (le_mul_of_one_le_left (by positivity) (not_le.1 hu).le).trans k1

end Mathri.Special.RiemannZeta.F64
