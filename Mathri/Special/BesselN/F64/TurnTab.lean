/-
What a cell of `σ` says about the program near `x = n` (`Mc.Good`): the bounds of `Sg`, the relative errors of the pairs for `H` and `φ`, whatever cells of `Z` the
program takes there (`zIV`), and the piece of the coefficients of `A` and `B`. All are checked by `Mc.ok` (`Mc.ok_spec`).
-/
module

public import Mathri.Special.BesselN.F64.TurnFit
public import Mathri.Special.BesselN.F64.TurnZe
public import Mathri.Special.BesselN.F64.TurnSig
public import Mathri.Special.BesselN.F64.ZmErr
public import Mathri.Special.BesselN.F64.TurnSq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselN
open TransForm (TF)
open Border (kk)
open TurnFit (zmU zmU_ok abT₀ abT₀_ok)
open TurnZe (zeT)

set_option exponentiation.threshold 3000

/-- `2^(1/3)`, rounded down. -/
noncomputable def κ' : ℝ := kap / 2 ^ 100

theorem κ'_ge : 1321122 / 2 ^ 20 ≤ κ' := by rw [κ', kap]; norm_num

/-- The errors `ze` of the cell `i` hold. -/
def zeR (b : Bool) (i : ℕ) : Bool := (List.range 16).all fun j => zmE b i 0 j (zeT i 0 j) && zmE b i 16 j (zeT i 16 j)

/-- The errors `ze` hold. -/
def zeOK (b : Bool) : Bool := (List.range 8).all (zeR b)

/-- A cell of `σ`: the piece `q` for the sign `g`; `H` and `φ` within `rH`, `rP` in units of `2^-80`; `p/2^20 ≤ φ`. -/
structure Mc where
  c : Sg
  g : ℕ
  q : ℕ
  p : ℕ
  rH : ℕ
  rP : ℕ

/-- `Z` is not in the sixteenth `j` of the cell `i`. -/
def Mc.off (r : Mc) (i j : ℕ) : Bool :=
  decide ((r.c.Zh - (286 * i - 1097) * 512) * 8062388144103825 < (j - 8) * 2 ^ 66 - 2 ^ 49) ||
    decide ((j - 7) * 2 ^ 66 + 2 ^ 49 < (r.c.Zl - (286 * i - 1097) * 512) * 8062388144103825)

/-- `1 - Z²`, from below, in units of `2^-40`. -/
def Mc.w (r : Mc) : ℤ := 2 ^ 40 - max (r.c.Zl ^ 2) (r.c.Zh ^ 2)

def Mc.zc (r : Mc) (i j : ℕ) : Bool :=
  decide ((zmU i).1 ≤ r.c.s₀) && decide (r.c.s₁ ≤ (zmU i).2.1) &&
    decide (2 * zeT i 0 j * r.c.Kh + (zmU i).2.2.1 * 2 ^ 20 ≤ r.rH * (1321122 * (2 ^ 20 - r.c.Zh)) * 2 ^ 28) &&
    decide (zeT i 16 j * r.w * r.p + (zmU i).2.2.2 * 2 ^ 32 ≤ r.rP * (r.p ^ 2 * r.w) * 2 ^ 28)

/-- `64ν` is not below the piece's, from the region. -/
def Mc.nuZ (r : Mc) : Bool :=
  if r.g = 0 then
    decide (r.c.Zh ≤ 0) && decide (((abT₀ 0 r.q).2.2.1 + 64) * (2 ^ 20 - r.c.Zh) ^ 4 ≤ 64 * (8 * (-r.c.Zh) ^ 3 * (2 ^ 20 - 11 * r.c.Zh)))
  else decide (0 ≤ r.c.Zl) && decide ((abT₀ 1 r.q).2.2.1 ≤ 64) && decide (((abT₀ 1 r.q).2.2.1 + 64) * (1737 * (2 ^ 20 - r.c.Zl) ^ 3) ≤ 64 * (512 * (8 * r.c.Zl ^ 3)))

/-- `64ν` is not below the piece's: `ν ≥ -1` always. -/
def Mc.nu (r : Mc) : Bool :=
  (if r.g = 0 then decide (r.c.s₁ ≤ 0) else decide (0 ≤ r.c.s₀)) && (decide ((abT₀ (if r.g = 0 then 0 else 1) r.q).2.2.1 ≤ -64) || r.nuZ)

def Mc.ok (r : Mc) : Bool :=
  r.c.ok && decide (r.g < 2) && decide (r.q < 16) && decide ((abT₀ r.g r.q).1 ≤ r.c.s₀) && decide (r.c.s₁ ≤ (abT₀ r.g r.q).2.1) && r.nu &&
    decide (0 < r.p) && decide ((r.p : ℤ) ^ 2 * 2 ^ 20 ≤ 1321122 ^ 2 * r.c.Sl) && decide (0 < r.w) && decide (0 < r.c.Kl) && decide (r.rH ≤ 2 ^ 56) && decide (r.rP ≤ 2 ^ 56) &&
    (List.range 8).all fun i => (List.range 16).all fun j => r.off i j || r.zc i j

/-- What the region says about the order: `n² < …` in `Z`. -/
structure InT (n Z : ℝ) : Prop where
  ge : 16 ≤ n
  up : 0 ≤ Z → n = 16 ∧ 2048 * Z ^ 3 ≤ 2201 * (1 - Z) ^ 3 ∨ n ^ 2 * (8 * Z ^ 3) ≤ 1737 * (1 - Z) ^ 3
  dn : Z ≤ 0 → n ^ 2 * (8 * (-Z) ^ 3 * (1 - 11 * Z)) ≤ 512 * (1 - Z) ^ 4

structure Mc.Good (b : Bool) (r : Mc) (n σ : ℝ) : Prop where
  c : r.c.Good σ
  g : r.g = 0 ∧ σ ≤ 0 ∨ r.g = 1 ∧ 0 ≤ σ
  z : ∀ i < 8, ∀ z : Binary64, Fin64 z → |zR i (σ * kk σ)| ≤ 1 + 1 / 2 ^ 40 → |val z - zR i (σ * kk σ)| ≤ zW i / 2 ^ 53 →
    Rb (zmD b ((zmRow i 0).map dw) z) (κ' * (1 - σ * kk σ) / (2 * kk σ)) (r.rH / 2 ^ 80) (1 / 2 ^ 280) ∧
      Rb (zmD b ((zmRow i 16).map dw) z) (κ' * √(TF.S σ)) (r.rP / 2 ^ 80) (1 / 2 ^ 280)
  A : |abP false r.g (abU r.g σ) (512 / n ^ 2 - 1) - abT false (512 / n ^ 2 - 1) σ| ≤ ((abT₀ r.g r.q).2.2.2.1 : ℝ) / 2 ^ 227
  B : |abP true r.g (abU r.g σ) (512 / n ^ 2 - 1) - abT true (512 / n ^ 2 - 1) σ| ≤ ((abT₀ r.g r.q).2.2.2.2 : ℝ) / 2 ^ 227

/-- The sixteenth of a place in a cell. -/
private theorem sixteenth {v : ℝ} (h : |v| ≤ 1 + 1 / 2 ^ 40) : ∃ j : ℕ, j < 16 ∧ ((j : ℝ) - 8) / 8 - 1 / 2 ^ 40 ≤ v ∧ v ≤ ((j : ℝ) - 7) / 8 + 1 / 2 ^ 40 := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rcases lt_or_ge v (7 / 8) with a | a
  · refine ⟨⌊(v + 1) * 8⌋₊, ?_, ?_, ?_⟩
    · rcases lt_or_ge ((v + 1) * 8) 0 with c | c
      · rw [Nat.floor_of_nonpos c.le]; norm_num
      · rw [Nat.floor_lt c]; norm_num; linarith only [a]
    · rcases lt_or_ge ((v + 1) * 8) 0 with c | c
      · rw [Nat.floor_of_nonpos c.le]; push_cast; linarith only [h0]
      · have := Nat.floor_le c; have p : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
        linarith only [this, p]
    · have := Nat.lt_floor_add_one ((v + 1) * 8); have p : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
      linarith only [this, p]
  · exact ⟨15, by norm_num, by push_cast; have p : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
                               linarith only [a, p], by push_cast; linarith only [h1]⟩

/-- `64ν` from the region. -/
private theorem nu_ok {r : Mc} (H : r.nu = true) {n σ : ℝ} (hn : InT n (σ * kk σ)) (hc : r.c.Good σ) :
    ((abT₀ (if r.g = 0 then 0 else 1) r.q).2.2.1 : ℝ) ≤ 64 * (512 / n ^ 2 - 1) := by
  have n0 : 0 < n := by linarith only [hn.ge]
  have n2 : 0 < n ^ 2 := by positivity
  rw [Mc.nu, Bool.and_eq_true, Bool.or_eq_true] at H
  rcases H.2 with H | H
  · have H : ((abT₀ (if r.g = 0 then 0 else 1) r.q).2.2.1 : ℝ) ≤ -64 := by exact_mod_cast of_decide_eq_true H
    have : 0 < 512 / n ^ 2 := by positivity
    linarith only [H, this]
  rw [Mc.nuZ] at H
  split_ifs at H ⊢ with g
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨h1, h2⟩ := H
    set m := (abT₀ 0 r.q).2.2.1
    have h1 : (r.c.Zh : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2 : ((m : ℝ) + 64) * (2 ^ 20 - r.c.Zh) ^ 4 ≤ 64 * (8 * (-r.c.Zh) ^ 3 * (2 ^ 20 - 11 * r.c.Zh)) := by exact_mod_cast h2
    have z1 := hc.z1
    set Z := σ * kk σ
    obtain ⟨a, ha⟩ : ∃ a, a = -(r.c.Zh : ℝ) / 2 ^ 20 := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; exact div_nonneg (by linarith only [h1]) (by positivity)
    have aZ : a ≤ -Z := by rw [ha]; linarith only [z1]
    have e : (r.c.Zh : ℝ) = -(a * 2 ^ 20) := by rw [ha]; field_simp
    rw [e] at h2
    have h3 : ((m : ℝ) + 64) * (1 + a) ^ 4 ≤ 64 * (8 * a ^ 3 * (1 + 11 * a)) := by
      refine le_of_mul_le_mul_right (a := 2 ^ 80) ?_ (by positivity)
      linarith only [h2]
    have R := hn.dn (by linarith only [a0, aZ])
    obtain ⟨y, hy⟩ : ∃ y, y = -Z := ⟨_, rfl⟩
    rw [show Z = -y by rw [hy, neg_neg]] at R
    rw [← hy] at aZ
    have y0 := a0.trans aZ
    -- `a/(1+a) ≤ y/(1+y)`
    have k1 : a / (1 + a) ≤ y / (1 + y) := by rw [div_le_div_iff₀ (by linarith only [a0]) (by linarith only [y0])]; linarith only [aZ]
    have a1 : (0 : ℝ) < 1 + a := by linarith only [a0]
    have y1 : (0 : ℝ) < 1 + y := by linarith only [y0]
    have q0 : 0 ≤ a / (1 + a) := div_nonneg a0 a1.le
    have k2 : 8 * a ^ 3 * (1 + 11 * a) / (1 + a) ^ 4 ≤ 8 * y ^ 3 * (1 + 11 * y) / (1 + y) ^ 4 := by
      rw [show 8 * a ^ 3 * (1 + 11 * a) / (1 + a) ^ 4 = 8 * (a / (1 + a)) ^ 3 * (1 + 10 * (a / (1 + a))) by field_simp; ring,
        show 8 * y ^ 3 * (1 + 11 * y) / (1 + y) ^ 4 = 8 * (y / (1 + y)) ^ 3 * (1 + 10 * (y / (1 + y))) by field_simp; ring]
      gcongr
    have k3 : 8 * y ^ 3 * (1 + 11 * y) / (1 + y) ^ 4 ≤ 512 / n ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) n2]; linarith only [R]
    have k4 : ((m : ℝ) + 64) / 64 ≤ 8 * a ^ 3 * (1 + 11 * a) / (1 + a) ^ 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [h3]
    linarith only [k2, k3, k4]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨⟨h1, h4⟩, h2⟩ := H
    set m := (abT₀ 1 r.q).2.2.1
    have h1 : (0 : ℝ) ≤ r.c.Zl := by exact_mod_cast h1
    have h4 : (m : ℝ) ≤ 64 := by exact_mod_cast h4
    have h2 : ((m : ℝ) + 64) * (1737 * (2 ^ 20 - r.c.Zl) ^ 3) ≤ 64 * (512 * (8 * r.c.Zl ^ 3)) := by exact_mod_cast h2
    have z0 := hc.z0
    have zl := (abs_lt.1 hc.z).2
    set Z := σ * kk σ
    obtain ⟨a, ha⟩ : ∃ a, a = (r.c.Zl : ℝ) / 2 ^ 20 := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; positivity
    rw [← ha] at z0
    have e : (r.c.Zl : ℝ) = a * 2 ^ 20 := by rw [ha]; field_simp
    rw [e] at h2
    rcases hn.up (a0.trans z0) with ⟨h, -⟩ | R
    · rw [h]; norm_num; exact h4
    have h3 : ((m : ℝ) + 64) * (1737 * (1 - a) ^ 3) ≤ 64 * (512 * (8 * a ^ 3)) := by
      refine le_of_mul_le_mul_right (a := 2 ^ 60) ?_ (by positivity)
      linarith only [h2]
    have a1 : 0 < 1 - a := by linarith only [z0, zl]
    have y1 : 0 < 1 - Z := by linarith only [zl]
    have k1 : a / (1 - a) ≤ Z / (1 - Z) := by rw [div_le_div_iff₀ a1 y1]; linarith only [z0]
    have q0 : 0 ≤ a / (1 - a) := div_nonneg a0 a1.le
    have k2 : 512 * (8 * a ^ 3) / (1737 * (1 - a) ^ 3) ≤ 512 * (8 * Z ^ 3) / (1737 * (1 - Z) ^ 3) := by
      rw [show 512 * (8 * a ^ 3) / (1737 * (1 - a) ^ 3) = 4096 / 1737 * (a / (1 - a)) ^ 3 by field_simp; ring,
        show 512 * (8 * Z ^ 3) / (1737 * (1 - Z) ^ 3) = 4096 / 1737 * (Z / (1 - Z)) ^ 3 by field_simp; ring]
      gcongr
    have k3 : 512 * (8 * Z ^ 3) / (1737 * (1 - Z) ^ 3) ≤ 512 / n ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) n2]; linarith only [R]
    have k4 : ((m : ℝ) + 64) / 64 ≤ 512 * (8 * a ^ 3) / (1737 * (1 - a) ^ 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [h3]
    linarith only [k2, k3, k4]

theorem Mc.ok_spec {b : Bool} (hb : zeOK b = true) {r : Mc} (H : r.ok = true) {n σ : ℝ} (hn : InT n (σ * kk σ)) (h0 : (r.c.s₀ : ℝ) / 2 ^ 20 ≤ σ)
    (h1 : σ ≤ (r.c.s₁ : ℝ) / 2 ^ 20) : r.Good b n σ := by
  simp only [Mc.ok, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hg⟩, hq⟩, l0⟩, l1⟩, hν⟩, p0⟩, hp⟩, w0⟩, K0⟩, e1⟩, e2⟩, H⟩ := H
  have G := Sg.ok_spec hc h0 h1
  have q20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have n1 : 512 / n ^ 2 - 1 ≤ 1 := by
    have : (256 : ℝ) ≤ n ^ 2 := by have := pow_le_pow_left₀ (by norm_num) hn.ge 2; norm_num at this; exact this
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [this])]; linarith only [this]
  have ν := nu_ok hν hn G
  have hg' : (if r.g = 0 then 0 else 1) = r.g := by split_ifs <;> omega
  rw [hg'] at ν
  have AB := abT₀_ok hg hq (σ := σ) (((div_le_div_iff_of_pos_right q20).2 (by exact_mod_cast l0)).trans h0) (h1.trans ((div_le_div_iff_of_pos_right q20).2 (by exact_mod_cast l1))) ν n1
  refine ⟨G, ?_, ?_, AB.1, AB.2⟩
  · rw [Mc.nu, Bool.and_eq_true] at hν
    have hν := hν.1
    split_ifs at hν with g <;> rw [decide_eq_true_eq] at hν
    · exact .inl ⟨g, h1.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hν) q20.le)⟩
    · exact .inr ⟨by omega, le_trans (div_nonneg (by exact_mod_cast hν) q20.le) h0⟩
  intro i hi z fz hz ez
  obtain ⟨j, hj, j0, j1⟩ := sixteenth hz
  have H := List.all_eq_true.1 (List.all_eq_true.1 H i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [Bool.or_eq_true] at H
  have p69 : (0 : ℝ) < 2 ^ 69 := by positivity
  have rz : ∀ y : ℝ, zR i (y / 2 ^ 20) * 2 ^ 69 = (y - (286 * i - 1097) * 512) * 8062388144103825 := fun y => by rw [zR]; ring
  have mono : ∀ {y y' : ℝ}, y ≤ y' → zR i y ≤ zR i y' := fun h => by
    unfold zR; exact mul_le_mul_of_nonneg_right (sub_le_sub_right h _) (by positivity)
  have H : r.zc i j = true := by
    refine H.resolve_left fun h => ?_
    rw [Mc.off, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with h | h
    · have h : ((r.c.Zh : ℝ) - (286 * i - 1097) * 512) * 8062388144103825 < ((j : ℝ) - 8) * 2 ^ 66 - 2 ^ 49 := by exact_mod_cast h
      rw [← rz] at h
      have := mono G.z1
      linarith only [h, this, j0]
    · have h : ((j : ℝ) - 7) * 2 ^ 66 + 2 ^ 49 < ((r.c.Zl : ℝ) - (286 * i - 1097) * 512) * 8062388144103825 := by exact_mod_cast h
      rw [← rz] at h
      have := mono G.z0
      linarith only [h, this, j1]
  simp only [Mc.zc, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨a0, a1⟩, hH⟩, hP⟩ := H
  have hb := List.all_eq_true.1 (List.all_eq_true.1 hb i (List.mem_range.2 hi)) j (List.mem_range.2 hj)
  rw [Bool.and_eq_true] at hb
  have I : (zIV i j).Good 128 z (zR i (σ * kk σ)) := by
    refine ⟨fz, ?_, ?_, ?_⟩
    · rw [zIV]; push_cast; linarith only [j0]
    · rw [zIV]; push_cast; linarith only [j1]
    · rw [zIV]; push_cast; linarith only [ez]
  obtain ⟨E1, E2⟩ := zmU_ok hi (((div_le_div_iff_of_pos_right q20).2 (by exact_mod_cast a0)).trans h0) (h1.trans ((div_le_div_iff_of_pos_right q20).2 (by exact_mod_cast a1)))
  change |rv 1 (zmRow i 0) (zR i (σ * kk σ)) * (2 * kk σ) - κ' * (1 - σ * kk σ)| ≤ _ at E1
  change |rv 1 (zmRow i 16) (zR i (σ * kk σ)) ^ 2 * (1 - (σ * kk σ) ^ 2) - κ' ^ 2 * kk₁ σ| ≤ _ at E2
  have κ0 : 0 < κ' := lt_of_lt_of_le (by norm_num) κ'_ge
  have k0 : 0 < kk σ := lt_of_lt_of_le (div_pos (by exact_mod_cast K0) q20) G.k0
  have zl := (abs_lt.1 G.z).2
  set Z := σ * kk σ
  constructor
  · have he := hb.1
    set e := zeT i 0 j
    have hH : 2 * (e : ℝ) * r.c.Kh + (zmU i).2.2.1 * 2 ^ 20 ≤ r.rH * (1321122 * (2 ^ 20 - r.c.Zh)) * 2 ^ 28 := by exact_mod_cast hH
    have k2 : 0 < 2 * kk σ := by linarith only [k0]
    refine zmE_rb he I (d := ((zmU i).2.2.1 : ℝ) / 2 ^ 128 / (2 * kk σ)) (div_pos (mul_pos κ0 (by linarith only [zl])) k2) ?_ ?_ ?_
    · rw [le_div_iff₀ k2, ← abs_of_pos k2, ← abs_mul, abs_of_pos k2, sub_mul, div_mul_cancel₀ _ k2.ne']; exact E1
    · rw [show (r.rH : ℝ) / 2 ^ 80 * (κ' * (1 - Z) / (2 * kk σ)) = r.rH / 2 ^ 80 * (κ' * (1 - Z)) / (2 * kk σ) by ring, le_div_iff₀ k2, add_mul, div_mul_cancel₀ _ k2.ne']
      have t1 := mul_le_mul_of_nonneg_left G.k1 (Nat.cast_nonneg (α := ℝ) e)
      have t2 : 1321122 / 2 ^ 20 * (1 - (r.c.Zh : ℝ) / 2 ^ 20) ≤ κ' * (1 - Z) := by
        have z1 : 1 - (r.c.Zh : ℝ) / 2 ^ 20 ≤ 1 - Z := by linarith only [G.z1]
        exact (mul_le_mul_of_nonneg_left z1 (by norm_num)).trans (mul_le_mul_of_nonneg_right κ'_ge (by linarith only [zl]))
      have t3 := mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg (α := ℝ) r.rH)
      rw [show (e : ℝ) / 2 ^ 128 * (2 * kk σ) + (zmU i).2.2.1 / 2 ^ 128 = (2 * (e * kk σ) + (zmU i).2.2.1) / 2 ^ 128 by ring, div_le_iff₀ (by positivity)]
      linarith only [t1, t3, hH]
    · have : (r.rH : ℝ) ≤ 2 ^ 56 := by exact_mod_cast e1
      rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)
  · have he := hb.2
    set e := zeT i 16 j
    have hP : (e : ℝ) * r.w * r.p + (zmU i).2.2.2 * 2 ^ 32 ≤ r.rP * (r.p ^ 2 * r.w) * 2 ^ 28 := by exact_mod_cast hP
    have w0 : (0 : ℝ) < r.w := by exact_mod_cast w0
    have p0 : (0 : ℝ) < r.p := by exact_mod_cast p0
    have hp : (r.p : ℝ) ^ 2 * 2 ^ 20 ≤ 1321122 ^ 2 * r.c.Sl := by exact_mod_cast hp
    have W0 : 0 < 1 - Z ^ 2 := by have := (sq_lt_one_iff_abs_lt_one _).2 G.z; linarith only [this]
    have hw : (r.w : ℝ) / 2 ^ 40 ≤ 1 - Z ^ 2 := by
      have m : Z ^ 2 ≤ ((max (r.c.Zl ^ 2) (r.c.Zh ^ 2) : ℤ) : ℝ) / 2 ^ 40 := by
        rw [le_div_iff₀ (by positivity)]; push_cast
        rcases le_total 0 Z with h | h
        · refine le_trans ?_ (le_max_right _ _)
          have := pow_le_pow_left₀ h G.z1 2
          rw [div_pow, le_div_iff₀ (by positivity)] at this
          norm_num at this ⊢; exact this
        · refine le_trans ?_ (le_max_left _ _)
          have := pow_le_pow_left₀ (neg_nonneg.2 h) (neg_le_neg G.z0) 2
          rw [neg_sq, neg_sq, div_pow, le_div_iff₀ (by positivity)] at this
          norm_num at this ⊢; exact this
      rw [Mc.w, Int.cast_sub, sub_div]; push_cast at m ⊢; linarith only [m]
    set W := 1 - Z ^ 2
    have S0 : 0 < TF.S σ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) W0.le
      rw [G.k₁] at this; exact absurd G.k₁0 (not_lt.2 this)
    obtain ⟨X, hX⟩ : ∃ X, X = κ' * √(TF.S σ) := ⟨_, rfl⟩
    have X0 : 0 < X := by rw [hX]; exact mul_pos κ0 (Real.sqrt_pos.2 S0)
    have X2 : X ^ 2 = κ' ^ 2 * TF.S σ := by rw [hX, mul_pow, Real.sq_sqrt S0.le]
    have Xp : (r.p : ℝ) / 2 ^ 20 ≤ X := by
      refine le_of_sq_le_sq ?_ X0.le
      rw [X2]
      have t1 : (1321122 / 2 ^ 20) ^ 2 * ((r.c.Sl : ℝ) / 2 ^ 20) ≤ κ' ^ 2 * TF.S σ :=
        (mul_le_mul_of_nonneg_left G.s0 (by positivity)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) κ'_ge 2) S0.le)
      refine le_trans ?_ t1
      rw [div_pow, div_pow]; linarith only [hp]
    have E2 : |rv 1 (zmRow i 16) (zR i Z) ^ 2 - X ^ 2| * W ≤ ((zmU i).2.2.2 : ℝ) / 2 ^ 156 := by
      rw [← abs_of_pos W0, ← abs_mul, X2, sub_mul, mul_assoc, G.k₁]; exact E2
    rw [← hX]
    have v0 := zmE_nn he I
    set v := rv 1 (zmRow i 16) (zR i Z)
    have E3 : |v - X| * (X * W) ≤ ((zmU i).2.2.2 : ℝ) / 2 ^ 156 := by
      refine le_trans ?_ E2
      rw [show v ^ 2 - X ^ 2 = (v - X) * (v + X) by ring, abs_mul, abs_of_pos (by linarith only [v0, X0] : 0 < v + X)]
      have := mul_nonneg (mul_nonneg (abs_nonneg (v - X)) v0) W0.le
      linarith only [this]
    have XW := mul_pos X0 W0
    refine zmE_rb he I (d := ((zmU i).2.2.2 : ℝ) / 2 ^ 156 / (X * W)) X0 ((le_div_iff₀ XW).2 E3) ?_ ?_
    · -- the terms, each against its least value
      have pw : (0 : ℝ) < r.p / 2 ^ 20 * (r.w / 2 ^ 40) := by positivity
      have d1 : ((zmU i).2.2.2 : ℝ) / 2 ^ 156 / (X * W) ≤ ((zmU i).2.2.2 : ℝ) / 2 ^ 156 / (r.p / 2 ^ 20 * (r.w / 2 ^ 40)) :=
        div_le_div_of_nonneg_left (by positivity) pw (mul_le_mul Xp hw (by positivity) X0.le)
      have d2 := mul_le_mul_of_nonneg_left Xp (by positivity : (0 : ℝ) ≤ r.rP / 2 ^ 80)
      refine (add_le_add le_rfl d1).trans (le_trans ?_ d2)
      rw [← sub_nonneg, show (r.rP : ℝ) / 2 ^ 80 * (r.p / 2 ^ 20) - (e / 2 ^ 128 + (zmU i).2.2.2 / 2 ^ 156 / (r.p / 2 ^ 20 * (r.w / 2 ^ 40))) =
        (r.rP * (r.p ^ 2 * r.w) * 2 ^ 28 - (e * r.w * r.p + (zmU i).2.2.2 * 2 ^ 32)) / (2 ^ 128 * (r.w * r.p)) by field_simp]
      exact div_nonneg (by linarith only [hP]) (by positivity)
    · have : (r.rP : ℝ) ≤ 2 ^ 56 := by exact_mod_cast e2
      rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)

end Mathri.Special.BesselN.F64
