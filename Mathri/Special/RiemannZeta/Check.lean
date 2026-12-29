/-
What the kernel checks of a cell `s = c + x`, `|x| ≤ 1`, of the zeta function, for an integer polynomial `P`
in units of `2^-K`:

* `negOK`, at a trivial zero `c`: `x·p` is within `ε` relatively of `ζ(c+x)` for a `p` within `d` units of
  `P(x)`, what the program computes (`negOK_spec`). The difference is multiplied by a polynomial `V` near `2^(K+Q)/((s-1)·ζ(s)/x)`, so that one supremum bounds
  the relative error;
* `regOK`, for `c ≥ 3`: `P(x)` is within `ε` of `ζ(s) - 1/(s-1)` (`regOK_spec`);
* `edgeOK`, the same for `c = 0` and `c = 2`, the cells with the pole at an end: within 1 of the pole `P` is
  compared with the divided difference of `(s-1)·ζ(s)` about it (`edgeOK_spec`).
-/
module

public import Mathri.Special.RiemannZeta.Cell

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.Poly Finset

/-- The sizes of a certificate: the bits `K` of the units, the `N` and `k` of the formula, the terms `m` of
the exponentials and the coefficients `D` that are kept. -/
structure Sz where
  K : ℕ
  N : ℕ
  k : ℕ
  m : ℕ
  D : ℕ

/-- The product in `remB`. -/
def remP (c : ℤ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (if c + i = 0 ∧ c < 0 then 1 else (c + i).natAbs + 1) * remP c i

theorem remP_eq (c : ℤ) : ∀ n : ℕ, ((remP c n : ℕ) : ℚ) =
    ∏ i ∈ range n, if c + i = 0 ∧ c < 0 then 1 else |(c + i : ℚ)| + 1
  | 0 => by simp [remP]
  | n + 1 => by
    rw [prod_range_succ, ← remP_eq c n, remP, mul_comm]; push_cast
    congr 1
    split_ifs
    · rfl
    · rw [Nat.cast_natAbs]; simp

/-- The sizes are in range, and the remainder over the cell is at most `r` units. -/
def szOK (E : EmData) (M : ℕ) (Z : Sz) (c : ℤ) (r : ℕ) : Bool :=
  decide (Z.K ≤ E.bits) && decide (0 < Z.N) && decide (Z.N ≤ M) && decide (4 ≤ Z.m) &&
  decide (2 * Z.k - 1 ≤ E.betas.length) && decide (0 < Z.k) && decide (2 < c + 2 * (Z.k : ℤ)) &&
  decide (4 * remP c (2 * Z.k) * 2 ^ Z.K * ((c - 1).natAbs + 1) ≤
    r * 6 ^ (2 * Z.k) * (c - 2 + 2 * Z.k).toNat * Z.N ^ (c - 2 + 2 * Z.k).toNat)

theorem szOK_spec {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {c : ℤ} {r : ℕ} (h : szOK E M Z c r = true) :
    DOk Z.K (emMain Z.N Z.k c) (emF E Z.K Z.N Z.k Z.m Z.D c) ∧ ∀ x : ℝ, |x| ≤ 1 → (c : ℝ) + x ≠ 1 →
      ∀ y : ℝ, |x| ≤ y → (1 ≤ y ∨ (c < 0 ∧ ∃ i ∈ range (2 * Z.k), c + (i : ℤ) = 0)) →
      |2 ^ Z.K * ((c - 1 + x) * zetaR (c + x)) - 2 ^ Z.K * emMain Z.N Z.k c x| ≤ y * r ∧
      |2 ^ Z.K * ((c - 1 + x) * zetaR (c + x)) - 2 ^ Z.K * emMain Z.N Z.k c x| ≤ |c - 1 + x| * (y * r) := by
  simp only [szOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨emF_ok hE h1 h2 h3 (by omega) h5 c, fun x hx hs y hy h0 => ?_⟩
  have hn := emMain_near (N := Z.N) (k := Z.k) h2 (by omega) h7 hx hs y hy h0
  have hy0 : 0 ≤ y := (abs_nonneg x).trans hy
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  obtain ⟨n, hc⟩ : ∃ n : ℕ, c - 2 + 2 * (Z.k : ℤ) = n := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [hc, Int.toNat_natCast] at h8
  have hn0 : 0 < n := by omega
  have hNR : (0 : ℝ) < Z.N := by exact_mod_cast h2
  have hB : 2 ^ Z.K * ((|(c : ℝ) - 1| + 1) * (remB Z.N Z.k c : ℚ)) ≤ r := by
    have e1 : (2 : ℤ) - 2 * (Z.k : ℤ) - c = -(n : ℤ) := by omega
    have e2 : (c : ℚ) - 2 + 2 * Z.k = n := by exact_mod_cast hc
    rw [remB, ← remP_eq, e1, e2, zpow_neg, zpow_natCast]
    have h8' : (4 : ℝ) * remP c (2 * Z.k) * 2 ^ Z.K * (|(c : ℝ) - 1| + 1) ≤
        r * 6 ^ (2 * Z.k) * n * (Z.N : ℝ) ^ n := by
      have : ((4 * remP c (2 * Z.k) * 2 ^ Z.K * ((c - 1).natAbs + 1) : ℕ) : ℝ) ≤
        ((r * 6 ^ (2 * Z.k) * n * Z.N ^ n : ℕ) : ℝ) := by exact_mod_cast h8
      push_cast at this
      rw [Nat.cast_natAbs, Int.cast_abs] at this; push_cast at this; exact this
    push_cast
    have hd : (0 : ℝ) < 6 ^ (2 * Z.k) * n * (Z.N : ℝ) ^ n := by positivity
    have e3 : 2 ^ Z.K * ((|(c : ℝ) - 1| + 1) * (4 / 6 ^ (2 * Z.k) * (remP c (2 * Z.k) : ℝ) *
        ((Z.N : ℝ) ^ n)⁻¹ / n)) =
        4 * remP c (2 * Z.k) * 2 ^ Z.K * (|(c : ℝ) - 1| + 1) / (6 ^ (2 * Z.k) * n * (Z.N : ℝ) ^ n) := by
      field_simp
    rw [e3, div_le_iff₀ hd]; linarith only [h8']
  rw [← mul_sub, abs_mul, abs_of_pos hK]
  have hc1 : |(c : ℝ) - 1 + x| ≤ |(c : ℝ) - 1| + 1 := (abs_add_le _ _).trans (by linarith only [hx])
  have hr0 : (0 : ℝ) ≤ (remB Z.N Z.k c : ℚ) := by
    have e2 : (c : ℚ) - 2 + 2 * Z.k = n := by exact_mod_cast hc
    rw [remB, ← remP_eq, e2]; push_cast; positivity
  have h9 := hn.trans (mul_le_mul_of_nonneg_right hc1 (mul_nonneg hy0 hr0))
  have h10 := mul_le_mul_of_nonneg_left hB hy0
  have h11 := mul_le_mul_of_nonneg_left h9 hK.le
  have h12 := mul_le_mul_of_nonneg_left hn hK.le
  have h13 : 2 ^ Z.K * (remB Z.N Z.k c : ℚ) ≤ (r : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr0
      (by linarith only [abs_nonneg ((c : ℝ) - 1)])) hK.le) hB
  have h14 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h13 hy0) (abs_nonneg ((c : ℝ) - 1 + x))
  exact ⟨by linarith only [h10, h11], by linarith only [h12, h14]⟩

/-- The check of a cell about the trivial zero `-2(j+1)`, with the bound `εn/2^εd`. -/
def negOK (E : EmData) (M : ℕ) (Z : Sz) (j : ℕ) (P V : List ℤ) (Q r d B1 B2 εn εd : ℕ) : Bool :=
  szOK E M Z (-(2 * ((j : ℤ) + 1))) r && decide (j + 1 < Z.k) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D (-(2 * ((j : ℤ) + 1)))) fun F =>
    supLe (mul V (add (mulLin (-(2 * ((j : ℤ) + 1)) - 1) 1 P) (smul (-1) F.p.tail))) B1 &&
    supLe (add (mul V F.p.tail) [-2 ^ (Z.K + Q)]) B2 &&
    decide (B2 + l1 V * (F.e + r) < 2 ^ (Z.K + Q)) &&
    decide ((B1 + l1 V * (F.e + r + (2 * j + 4) * d)) * 2 ^ εd ≤ εn * (2 ^ (Z.K + Q) - (B2 + l1 V * (F.e + r))))

theorem negOK_spec {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {j : ℕ} {P V : List ℤ}
    {Q r d B1 B2 εn εd : ℕ} (h : negOK E M Z j P V Q r d B1 B2 εn εd = true) {x : ℝ} (hx : |x| ≤ 1) {y : ℝ}
    (hy : |2 ^ Z.K * y - ev P x| ≤ d) :
    |x * y - zetaR (-(2 * ((j : ℝ) + 1)) + x)| ≤
      εn / 2 ^ εd * |zetaR (-(2 * ((j : ℝ) + 1)) + x)| := by
  simp only [negOK, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨⟨g, g1, -, g3⟩, hR⟩ := szOK_spec hE h1
  have hc : ((-(2 * ((j : ℤ) + 1)) : ℤ) : ℝ) = -(2 * ((j : ℝ) + 1)) := by push_cast; ring
  have hz : emMain Z.N Z.k ((-(2 * ((j : ℤ) + 1)) : ℤ) : ℝ) 0 = 0 := by
    refine emMain_zero ?_ (by omega)
    simp only [szOK, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.1.1.1.2
  by_cases h0 : x = 0
  · rw [h0, add_zero, zetaR_trivial]; simp
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx' := abs_le.1 hx
  have hs : ((-(2 * ((j : ℤ) + 1)) : ℤ) : ℝ) + x ≠ 1 := by rw [hc]; intro h; linarith only [h, hj, hx'.2]
  have r1 := (hR x hx hs |x| le_rfl
    (Or.inr ⟨by omega, 2 * (j + 1), mem_range.2 (by omega), by push_cast; ring⟩)).1
  rw [g1 x hx, hz, zero_add, hc] at r1
  have g4 := g3 x hx
  have s3 := supLe_spec h3 hx
  have s4 := supLe_spec h4 hx
  have hV := ev_le_l1 V hx
  dsimp only at g4
  generalize emF E Z.K Z.N Z.k Z.m Z.D (-(2 * ((j : ℤ) + 1))) = F at *
  rw [ev_mul, ev_add, ev_mulLin, ev_smul] at s3
  rw [ev_add, ev_mul] at s4
  simp only [ev, mul_zero, add_zero] at s4
  push_cast at s3 s4
  have hs1 : -(2 * ((j : ℝ) + 1)) - 1 + x < 0 := by linarith only [hj, hx'.2]
  set z := zetaR (-(2 * ((j : ℝ) + 1)) + x)
  set v := ev V x
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  set p := 2 ^ Z.K * y with hp
  have hyp : y = p / 2 ^ Z.K := by rw [hp]; field_simp
  rw [hyp]
  clear_value p
  set w := -(2 * ((j : ℝ) + 1)) - 1 + x with hw
  have hwb : |w| ≤ 2 * j + 4 := by rw [abs_of_neg hs1]; linarith only [hw, hx'.1]
  -- `G`: the true quotient
  set G := 2 ^ Z.K * (w * z / x) with hG
  have hGg : |G - ev F.p.tail x| ≤ F.e + r := by
    have e1 : 2 ^ Z.K * (w * z) - 2 ^ Z.K * (x * g x) = x * (G - 2 ^ Z.K * g x) := by
      rw [hG]; field_simp
    rw [e1, abs_mul] at r1
    have r2 := le_of_mul_le_mul_left r1 (abs_pos.2 h0)
    have := abs_sub_le G (2 ^ Z.K * g x) (ev F.p.tail x)
    linarith only [this, r2, g4]
  have hvG : |v * G - v * ev F.p.tail x| ≤ l1 V * (F.e + r) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hV hGg (abs_nonneg _) (Nat.cast_nonneg _)
  have hvd : |v * (w * (p - ev P x))| ≤ l1 V * ((2 * j + 4) * d) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hV (mul_le_mul hwb hy (abs_nonneg _) (by positivity)) (by positivity) (Nat.cast_nonneg _)
  have k1 : |v * (w * p - G)| ≤ B1 + l1 V * (F.e + r + (2 * j + 4) * d) := by
    have e : v * (w * p - G) = v * ((-(2 * ((j : ℝ) + 1)) - 1 + 1 * x) * ev P x + -1 * ev F.p.tail x) -
        (v * G - v * ev F.p.tail x) + v * (w * (p - ev P x)) := by rw [hw]; ring
    rw [e]
    have a1 := abs_add_le (v * ((-(2 * ((j : ℝ) + 1)) - 1 + 1 * x) * ev P x + -1 * ev F.p.tail x) -
        (v * G - v * ev F.p.tail x)) (v * (w * (p - ev P x)))
    have a2 := abs_sub (v * ((-(2 * ((j : ℝ) + 1)) - 1 + 1 * x) * ev P x + -1 * ev F.p.tail x))
        (v * G - v * ev F.p.tail x)
    linarith only [a1, a2, s3, hvG, hvd]
  have k2 : 2 ^ (Z.K + Q) - (B2 + l1 V * (F.e + r)) ≤ |v * G| := by
    have a1 := (abs_le.1 s4).1
    have a2 := (abs_le.1 hvG).1
    have := le_abs_self (v * G)
    linarith only [a1, a2, this]
  have h5' : (B2 + l1 V * (F.e + r) : ℝ) < 2 ^ (Z.K + Q) := by exact_mod_cast h5
  have h6' : (B1 + l1 V * (F.e + r + (2 * j + 4) * d) : ℝ) * 2 ^ εd ≤ εn * (2 ^ (Z.K + Q) - (B2 + l1 V * (F.e + r))) := by
    have e : ((2 ^ (Z.K + Q) - (B2 + l1 V * (F.e + r)) : ℕ) : ℝ) = 2 ^ (Z.K + Q) - (B2 + l1 V * (F.e + r)) := by
      rw [Nat.cast_sub h5.le]; push_cast; rfl
    rw [← e]; exact_mod_cast h6
  have hd : (0 : ℝ) < 2 ^ εd := by positivity
  have k3 : |v * (w * p - G)| * 2 ^ εd ≤ εn * |v * G| :=
    (mul_le_mul_of_nonneg_right k1 hd.le).trans (h6'.trans (mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg _)))
  have hv0 : 0 < |v| := by
    rcases (abs_nonneg v).eq_or_lt with h | h
    · have : v = 0 := abs_eq_zero.1 h.symm
      rw [this, zero_mul, abs_zero] at k2; linarith only [k2, h5']
    · exact h
  have k4 : |w * p - G| * 2 ^ εd ≤ εn * |G| := by
    rw [abs_mul, abs_mul] at k3
    exact le_of_mul_le_mul_left (by linarith only [k3]) hv0
  have e3 : w * p - G = 2 ^ Z.K * w / x * (x * (p / 2 ^ Z.K) - z) := by rw [hG]; field_simp
  have e4 : G = 2 ^ Z.K * w / x * z := by rw [hG]; field_simp
  have hq : 0 < |2 ^ Z.K * w / x| := abs_pos.2 (div_ne_zero (mul_ne_zero hK.ne' hs1.ne) h0)
  rw [e3, e4, abs_mul, abs_mul] at k4
  have k5 : |x * (p / 2 ^ Z.K) - z| * 2 ^ εd ≤ εn * |z| := le_of_mul_le_mul_left (by linarith only [k4]) hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]; exact k5

/-- The check of a cell `c ≥ 3`. -/
def regOK (E : EmData) (M : ℕ) (Z : Sz) (c : ℕ) (P : List ℤ) (r B εn εd : ℕ) : Bool :=
  szOK E M Z c r && decide (3 ≤ c) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D c) fun F =>
    supLe (add (add (mulLin (c - 1) 1 P) [2 ^ Z.K]) (smul (-1) F.p)) B &&
    decide ((B + (2 * F.e + r)) * 2 ^ εd ≤ εn * 2 ^ Z.K)

theorem regOK_spec {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {c : ℕ} {P : List ℤ} {r B εn εd : ℕ}
    (h : regOK E M Z c P r B εn εd = true) {x : ℝ} (hx : |x| ≤ 1) :
    |ev P x / 2 ^ Z.K - (zetaR (c + x) - 1 / (c + x - 1))| ≤ εn / 2 ^ εd := by
  simp only [regOK, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨hF, hR⟩ := szOK_spec hE h1
  have hcR : (3 : ℝ) ≤ c := by exact_mod_cast h2
  have hx' := abs_le.1 hx
  have r1 := (hR x hx (by push_cast; intro h; linarith only [h, hcR, hx'.1]) 1 hx (Or.inl le_rfl)).1
  have g4 := hF.iok x hx
  have s3 := supLe_spec h3 hx
  dsimp only at g4
  generalize emF E Z.K Z.N Z.k Z.m Z.D (c : ℤ) = F at *
  rw [ev_add, ev_add, ev_mulLin, ev_smul] at s3
  simp only [ev, mul_zero, add_zero] at s3
  push_cast at s3 r1 g4
  set z := zetaR (c + x)
  set p := ev P x
  have hw : (1 : ℝ) ≤ c - 1 + x := by linarith only [hcR, hx'.1]
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  have k1 : |(c - 1 + x) * p + 2 ^ Z.K - 2 ^ Z.K * ((c - 1 + x) * z)| ≤ B + (2 * F.e + r) := by
    rw [abs_le] at *
    constructor <;> linarith only [s3.1, s3.2, r1.1, r1.2, g4.1, g4.2]
  have e : (c - 1 + x) * p + 2 ^ Z.K - 2 ^ Z.K * ((c - 1 + x) * z) =
      2 ^ Z.K * ((c - 1 + x) * (p / 2 ^ Z.K - (z - 1 / (c + x - 1)))) := by
    rw [show (c : ℝ) + x - 1 = c - 1 + x by ring]; field_simp; ring
  rw [e, abs_mul, abs_mul, abs_of_pos hK, abs_of_pos (by linarith only [hw] : (0 : ℝ) < c - 1 + x)] at k1
  have h4' : (B + (2 * F.e + r) : ℝ) * 2 ^ εd ≤ εn * 2 ^ Z.K := by exact_mod_cast h4
  set d := |p / 2 ^ Z.K - (z - 1 / (c + x - 1))|
  have k2 : 2 ^ Z.K * d ≤ B + (2 * F.e + r) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hw) hK.le).trans k1
  rw [le_div_iff₀ (by positivity)]
  have k3 := (mul_le_mul_of_nonneg_right k2 (by positivity : (0 : ℝ) ≤ 2 ^ εd)).trans h4'
  exact le_of_mul_le_mul_left (by linarith only [k3]) hK

/-- `p (x + t)`. -/
def shift (t : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => force (shift t p) fun q => add [a] (mulLin t 1 q)

theorem ev_shift (t : ℤ) : ∀ (p : List ℤ) (x : ℝ), ev (shift t p) x = ev p (x + t)
  | [], _ => by simp [shift, ev]
  | a :: p, x => by
    rw [shift, force_eq, ev_add, ev_mulLin, ev_shift t p]; simp only [ev]; push_cast; ring

/-- The check of the cell `c = 1 - t`, `t = ±1`. -/
def edgeOK (E : EmData) (M : ℕ) (Z : Sz) (t : ℤ) (P : List ℤ) (r B1 B2 εn εd : ℕ) : Bool :=
  szOK E M Z 1 r && szOK E M Z (1 - t) r && decide (t = 1 ∨ t = -1) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D 1) (fun F =>
    supLe (add (shift t P) (smul (-1) F.p.tail)) B1 && decide ((B1 + (F.e + r)) * 2 ^ εd ≤ εn * 2 ^ Z.K)) &&
  iforce (emF E Z.K Z.N Z.k Z.m Z.D (1 - t)) fun F =>
    supLe (add (add (mulLin (-t) 1 P) [2 ^ Z.K]) (smul (-1) F.p)) B2 &&
    decide ((B2 + (2 * F.e + r)) * 2 ^ εd ≤ εn * 2 ^ Z.K)

theorem edgeOK_spec {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {t : ℤ} {P : List ℤ} {r B1 B2 εn εd : ℕ}
    (h : edgeOK E M Z t P r B1 B2 εn εd = true) {x : ℝ} (hx : |x| ≤ 1) (hs : 1 - (t : ℝ) + x ≠ 1) :
    |ev P x / 2 ^ Z.K - (zetaR (1 - t + x) - 1 / (1 - t + x - 1))| ≤ εn / 2 ^ εd := by
  simp only [edgeOK, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, ht⟩, h3, h4⟩, h5, h6⟩ := h
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  have hd : (0 : ℝ) < 2 ^ εd := by positivity
  have hw0 : x - t ≠ 0 := fun h => hs (by linarith only [h])
  rw [show (1 : ℝ) - t + x - 1 = x - t by ring, le_div_iff₀ hd]
  have key : ∀ (B : ℕ) (q : ℝ), (B : ℝ) * 2 ^ εd ≤ εn * 2 ^ Z.K → 2 ^ Z.K * |q| ≤ B → |q| * 2 ^ εd ≤ εn := by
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
    have s3 := supLe_spec h3 hu
    dsimp only at g4
    generalize emF E Z.K Z.N Z.k Z.m Z.D 1 = F at *
    rw [ev_add, ev_shift, ev_smul, sub_add_cancel] at s3
    push_cast at s3 r1
    rw [show (1 : ℝ) + (x - t) = 1 - t + x by ring] at r1
    refine key _ _ (by exact_mod_cast h4) ?_
    set z := zetaR (1 - t + x)
    have e : 2 ^ Z.K * ((1 - 1 + (x - t)) * z) - 2 ^ Z.K * (1 + (x - t) * g (x - t)) =
        (1 - 1 + (x - t)) * (2 ^ Z.K * (z - 1 / (x - t)) - 2 ^ Z.K * g (x - t)) := by field_simp; ring
    rw [e, abs_mul] at r1
    have r2 := le_of_mul_le_mul_left r1 (abs_pos.2 (by simpa using hw0))
    have e2 : 2 ^ Z.K * |ev P x / 2 ^ Z.K - (z - 1 / (x - t))| = |ev P x - 2 ^ Z.K * (z - 1 / (x - t))| := by
      rw [← abs_of_pos hK, ← abs_mul, abs_of_pos hK, mul_sub, mul_div_cancel₀ _ hK.ne']
    rw [e2]; push_cast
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
    refine key _ _ (by exact_mod_cast h6) ?_
    set z := zetaR (1 - t + x)
    have k1 : |(x - t) * ev P x + 2 ^ Z.K - 2 ^ Z.K * ((x - t) * z)| ≤ B2 + (2 * F.e + r) := by
      rw [show (1 : ℝ) - t - 1 + x = x - t by ring] at r1
      rw [abs_le] at *
      constructor <;> linarith only [s3.1, s3.2, r1.1, r1.2, g4.1, g4.2]
    have e : (x - t) * ev P x + 2 ^ Z.K - 2 ^ Z.K * ((x - t) * z) =
        (x - t) * (2 ^ Z.K * (ev P x / 2 ^ Z.K - (z - 1 / (x - t)))) := by field_simp; ring
    rw [e, abs_mul, abs_mul, abs_of_pos hK] at k1
    push_cast
    exact (le_mul_of_one_le_left (by positivity) (not_le.1 hu).le).trans k1

/-- A lower bound of `|ζ(s)|` on `[-1, 1)`: `(s-1)·ζ(s) ≥ 1/14` there. -/
def lowOK (E : EmData) (M : ℕ) (Z : Sz) (r B : ℕ) (m : ℤ) : Bool :=
  szOK E M Z 0 r && iforce (emF E Z.K Z.N Z.k Z.m Z.D 0) fun F =>
    supLe (add F.p [-m]) B && decide (2 ^ Z.K + 14 * ((B : ℤ) + (2 * F.e + r)) ≤ 14 * m)

theorem lowOK_spec {E : EmData} {M : ℕ} (hE : E.Ok M) {Z : Sz} {r B : ℕ} {m : ℤ}
    (h : lowOK E M Z r B m = true) {s : ℝ} (h1 : -1 ≤ s) (h2 : s < 1) : zetaR s ≤ -1 / 28 := by
  simp only [lowOK, iforce_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h3, h4, h5⟩ := h
  obtain ⟨hF, hR⟩ := szOK_spec hE h3
  have hx : |s| ≤ 1 := abs_le.2 ⟨h1, h2.le⟩
  have r1 := (hR s hx (by push_cast; intro h; linarith only [h, h2]) 1 hx (Or.inl le_rfl)).1
  have g4 := hF.iok s hx
  have s3 := supLe_spec h4 hx
  dsimp only at g4
  generalize emF E Z.K Z.N Z.k Z.m Z.D 0 = F at *
  rw [ev_add] at s3
  simp only [ev, mul_zero, add_zero] at s3
  push_cast at s3 r1 g4
  rw [zero_add] at r1
  have h5' : (2 : ℝ) ^ Z.K + 14 * (B + (2 * F.e + r)) ≤ 14 * m := by exact_mod_cast h5
  have hK : (0 : ℝ) < 2 ^ Z.K := by positivity
  have k1 : 2 ^ Z.K * (1 / 14 : ℝ) ≤ 2 ^ Z.K * ((s - 1) * zetaR s) := by
    rw [zero_sub, show (-1 : ℝ) + s = s - 1 by ring] at r1
    linarith only [(abs_le.1 s3).1, (abs_le.1 r1).1, (abs_le.1 g4).1, h5']
  have k2 := le_of_mul_le_mul_left k1 hK
  by_contra hc
  rw [not_le] at hc
  have k3 : (1 - s) * (-zetaR s) < 2 * (1 / 28) := by
    have h6 : 0 < 1 - s := by linarith only [h2]
    calc (1 - s) * (-zetaR s) < (1 - s) * (1 / 28) := mul_lt_mul_of_pos_left (by linarith only [hc]) h6
      _ ≤ 2 * (1 / 28) := mul_le_mul_of_nonneg_right (by linarith only [h1]) (by norm_num)
  linarith only [k2, k3]

theorem one_le_zetaR {s : ℝ} (hs : 1 < s) : 1 ≤ zetaR s := by
  have h := FloatLib.Numerics.hasSum_zeta hs one_pos
  have e : FloatLib.Numerics.zeta s 1 = zetaR s := by
    have h1 := FloatLib.Numerics.zeta_one_eq_riemannZeta hs
    exact h1
  rw [← e]
  refine le_trans (le_of_eq ?_) (h.summable.le_tsum 0 fun n _ => by positivity) |>.trans (le_of_eq h.tsum_eq)
  simp

end Mathri.Special.RiemannZeta
