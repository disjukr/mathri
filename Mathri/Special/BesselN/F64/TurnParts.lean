/-
The parts of the program near `x = n` at a point (`Geo`): `s`, the cell of `Z` with `H` and `φ` (`sq_part`), `t`, `A` and `B` (`ab_part`), the row and the place
in it (`row_part`).
-/
module

public import Mathri.Special.BesselN.F64.TurnGeo
public import Mathri.Special.BesselN.F64.TurnRowOK
public import Mathri.Special.BesselN.F64.TurnT
public import Mathri.Special.BesselN.F64.TurnAB
public import Mathri.Special.BesselN.F64.TurnErr
public import Mathri.Special.BesselN.F64.TurnIota
public import Mathri.Special.BesselN.F64.Rcbrt
import Mathri.Special.BesselN.F64.Cert.TurnTab
import Mathri.Special.BesselN.F64.Cert.TurnZeN
import Mathri.Special.BesselN.F64.Cert.TurnZeF
import Mathri.Special.BesselN.F64.LomErr
import Mathri.Special.BesselJ.F64.Tab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselN
open Mathri.IR.SL (word)
open Border (kk)
open TransForm (TF)
open TransErr (θn θn_cube θn_ge)
open TurnErr (al be)
open TurnFit (abT₀)

/-- What the cells of `σ` say of `K`, `S` and `c`. -/
private theorem tab_bd : (TurnTabData.tab.all fun r => decide (2 ^ 19 ≤ r.c.Kl) && decide (r.c.Kh ≤ 5 * 2 ^ 18) && decide (3 * 2 ^ 18 ≤ r.c.Sl) && decide (r.c.Sh ≤ 3 * 2 ^ 19) &&
    decide (-2 ^ 18 ≤ r.c.cl) && decide (r.c.ch ≤ 0) && Nat.ble r.rH (2 ^ 27)) = true := by decide +kernel

private theorem abT₀_le : ((List.range 2).all fun g => (List.range 16).all fun q => Nat.ble (abT₀ g q).2.2.2.1 (2 ^ 170) && Nat.ble (abT₀ g q).2.2.2.2 (2 ^ 173)) = true := by
  decide +kernel

structure Bds (r : Mc) (σ : ℝ) : Prop where
  k0 : 1 / 2 ≤ kk σ
  k1 : kk σ ≤ 5 / 4
  s0 : 3 / 4 ≤ TF.S σ
  s1 : TF.S σ ≤ 3 / 2
  c0 : -(1 / 4) ≤ cφ σ
  c1 : cφ σ ≤ 0
  rH : r.rH ≤ 2 ^ 27

private theorem bds {r : Mc} (h : r ∈ TurnTabData.tab) {σ : ℝ} (G : r.c.Good σ) : Bds r σ := by
  have H := List.all_eq_true.1 tab_bd r h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := H
  have h1 : (2 : ℝ) ^ 19 ≤ r.c.Kl := by exact_mod_cast h1
  have h2 : (r.c.Kh : ℝ) ≤ 5 * 2 ^ 18 := by exact_mod_cast h2
  have h3 : (3 : ℝ) * 2 ^ 18 ≤ r.c.Sl := by exact_mod_cast h3
  have h4 : (r.c.Sh : ℝ) ≤ 3 * 2 ^ 19 := by exact_mod_cast h4
  have h5 : (-2 : ℝ) ^ 18 * -1 * -1 * (-1) ≤ r.c.cl := by
    have : ((-2 ^ 18 : ℤ) : ℝ) ≤ r.c.cl := by exact_mod_cast h5
    push_cast at this; linarith only [this]
  have h6 : (r.c.ch : ℝ) ≤ 0 := by exact_mod_cast h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.le_of_ble_eq_true h7⟩
  · linarith only [G.k0, h1]
  · linarith only [G.k1, h2]
  · linarith only [G.s0, h3]
  · linarith only [G.s1, h4]
  · linarith only [G.c0, h5]
  · linarith only [G.c1, h6]

/-- The input: `m = n`, `x` and what they are near `x = n`. -/
structure Inp (n : ℕ) (m x : Binary64) (Y σ : ℝ) : Prop where
  fm : Fin64 m
  vm : val m = n
  hn : 16 ≤ n
  hn1 : n ≤ 2 ^ 31
  fx : Fin64 x
  x0 : 0 < val x
  Y0 : 0 < Y
  hY : Y ^ 3 * n = 1
  G : Geo n (val x) Y σ

set_option exponentiation.threshold 1100

variable {n : ℕ} {m x : Binary64} {Y σ : ℝ}

/-- `κ'(1 - Z)/(2K)`. -/
noncomputable def Xi (σ : ℝ) : ℝ := κ' * (1 - σ * kk σ) / (2 * kk σ)

private theorem κ'_bd : 1 ≤ κ' ∧ κ' ≤ 13 / 10 := ⟨le_trans (by norm_num) κ'_ge, by rw [κ', kap]; norm_num⟩

private theorem Xi_bd (h : Inp n m x Y σ) {c : Mc} (B : Bds c σ) : 1 / 8 ≤ Xi σ ∧ Xi σ ≤ 5 / 2 := by
  have k0 : 0 < 2 * kk σ := by linarith only [B.k0]
  obtain ⟨a, b⟩ := κ'_bd
  have z0 := h.G.z0; have z1 := h.G.z1
  rw [Xi]
  generalize σ * kk σ = Z at z0 z1
  constructor
  · rw [le_div_iff₀ k0]
    have := mul_le_mul a (by linarith only [z1] : 4938 / 10000 ≤ 1 - Z) (by norm_num) (by linarith only [a])
    linarith only [this, B.k1]
  · rw [div_le_iff₀ k0]
    have := mul_le_mul b (by linarith only [z0] : 1 - Z ≤ 16054 / 10000) (by linarith only [z1]) (by norm_num)
    linarith only [this, B.k0]

private theorem q_le (h : Inp n m x Y σ) : val x ^ 2 + n ^ 2 ≤ 3 * 2 ^ 62 := by
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast h.hn
  have n1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h.hn1
  have a := pow_le_pow_left₀ h.x0.le h.G.x_hi 2
  rcases le_total (n : ℝ) (2 ^ 30) with c | c
  · have b := pow_le_pow_left₀ (by linarith only [n0]) c 2
    norm_num at a b ⊢; linarith only [a, b]
  · have b := pow_le_pow_left₀ (by linarith only [n0]) n1 2
    have s : (val x ^ 2 - (n : ℝ) ^ 2) * Y ^ 4 ≤ 14 := (abs_le.1 h.G.s4).2
    have e : (val x ^ 2 - (n : ℝ) ^ 2) ≤ n ^ 2 := by
      refine (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.1 ?_
      have s := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).le_iff_le.2 s
      have q := mul_le_mul_of_nonneg_right s (by positivity : (0 : ℝ) ≤ n ^ 4)
      have r : ((val x ^ 2 - (n : ℝ) ^ 2) * Y ^ 4) ^ 3 * n ^ 4 = (val x ^ 2 - (n : ℝ) ^ 2) ^ 3 := by
        calc _ = (val x ^ 2 - (n : ℝ) ^ 2) ^ 3 * (Y ^ 3 * n) ^ 4 := by ring
          _ = _ := by rw [h.hY]; ring
      have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c 2) (by positivity : (0 : ℝ) ≤ n ^ 4)
      simp only [r] at q
      show (val x ^ 2 - (n : ℝ) ^ 2) ^ 3 ≤ ((n : ℝ) ^ 2) ^ 3
      have n4 : (0 : ℝ) ≤ n ^ 4 := by positivity
      norm_num at q w; linarith only [q, w, n4]
    norm_num at b ⊢; linarith only [b, e]

/-- `s`, and the cell of `Z` with `H` and `φ`, for the cells of `σ` of a sign. -/
theorem sq_part (b : Bool) (h : Inp n m x Y σ) : ∃ i < 8, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqC b (sqZ b m (sqS b m x))))).setWidth 32 = BitVec.ofNat 32 i ∧
    Rb (sqS b m x) (val x ^ 2 - n ^ 2) (1 / 2 ^ 97) (1 / 2 ^ 210) ∧
      ∀ g, (g = 0 ∧ σ ≤ 0 ∨ g = 1 ∧ 0 ≤ σ) → ∃ c ∈ TurnTabData.tab, c.g = g ∧ c.Good b n σ ∧ Bds c σ ∧ (c.c.s₀ : ℝ) / 2 ^ 20 ≤ σ ∧ σ ≤ (c.c.s₁ : ℝ) / 2 ^ 20 ∧ c.ok = true ∧
        Rb (zmD b ((zmRow i 0).map dw) (sqP b (sqZ b m (sqS b m x)))) (Xi σ) (c.rH / 2 ^ 80) (1 / 2 ^ 280) ∧
          Rb (zmD b ((zmRow i 16).map dw) (sqP b (sqZ b m (sqS b m x)))) (κ' * √(TF.S σ)) (c.rP / 2 ^ 80) (1 / 2 ^ 280) := by
  have G := h.G
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast h.hn
  have n1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h.hn1
  have hs := sq_ok b h.fm h.fx (by rw [h.vm]; exact n0) (by rw [h.vm]; exact n1) h.x0 (by linarith only [G.x_hi, n1])
  rw [h.vm] at hs
  have k0 := G.k0
  -- `Z = S/(x² + n²)`
  have d : 0 < 1 - σ * kk σ := by linarith only [G.z1]
  have Q0 : (0 : ℝ) < val x ^ 2 + n ^ 2 := by positivity
  have eZ : (val x ^ 2 - n ^ 2) / (val x ^ 2 + n ^ 2) = σ * kk σ := by
    have hp := G.prod
    have y0 := h.Y0
    have k := κ'_bd.1
    have Y6 : (n : ℝ) ^ 2 * Y ^ 6 = 1 := by calc _ = (Y ^ 3 * n) ^ 2 := by ring
                                              _ = 1 := by rw [h.hY]; norm_num
    have e : (val x ^ 2 - n ^ 2) * (1 - σ * kk σ) = 2 * n ^ 2 * (σ * kk σ) := by
      have u : (val x ^ 2 - n ^ 2) * Y ^ 4 * (κ' * (1 - σ * kk σ) / (2 * kk σ)) * Y ^ 2 * (2 * kk σ * n ^ 2) = κ' * ((val x ^ 2 - n ^ 2) * (1 - σ * kk σ)) := by
        have : (val x ^ 2 - n ^ 2) * Y ^ 4 * (κ' * (1 - σ * kk σ) / (2 * kk σ)) * Y ^ 2 * (2 * kk σ * n ^ 2) =
            κ' * ((val x ^ 2 - n ^ 2) * (1 - σ * kk σ)) * (n ^ 2 * Y ^ 6) * (kk σ / kk σ) := by ring
        rw [this, Y6, div_self k0.ne']; ring
      rw [hp] at u
      refine mul_left_cancel₀ (show κ' ≠ 0 from (by linarith only [k] : 0 < κ').ne') ?_
      linarith only [u]
    rw [div_eq_iff Q0.ne']; linarith only [e]
  have hZ := sqZ_ok b h.fm (by rw [h.vm]; exact n0) (by rw [h.vm]; exact n1) (S := val x ^ 2 - n ^ 2) (Q := val x ^ 2 + n ^ 2) hs (by rw [h.vm]; ring)
    (q_le h) (by
      have : |val x ^ 2 - (n : ℝ) ^ 2| = |σ * kk σ| * (val x ^ 2 + n ^ 2) := by rw [← eZ, abs_div, abs_of_pos Q0, div_mul_cancel₀ _ Q0.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith only [G.z0, G.z1]) Q0.le) (by rw [h.vm]; linarith only [sq_nonneg (val x)])
  rw [eZ] at hZ
  obtain ⟨i, hi, ei, z1, fz, ez⟩ := cell_ok b hZ G.z0 G.z1
  refine ⟨i, hi, ei, hs, fun g hg => ?_⟩
  obtain ⟨c, hc, cg, l0, l1⟩ := cell_at G.s0 G.s1 hg
  have ok := Cert.TurnTab.ok c hc
  have C := Mc.ok_spec (b := b) (by cases b; exacts [Cert.TurnZeN.ok, Cert.TurnZeF.ok]) ok G.in_t l0 l1
  exact ⟨c, hc, cg, C, bds hc C.c, l0, l1, ok, C.z i hi _ fz z1 ez⟩

private theorem Y1 (h : Inp n m x Y σ) : |Y| ≤ 1 := by rw [abs_of_pos h.Y0]; linarith only [h.G.y1]

/-- `t = s·y⁴·H`. -/
theorem t_part (b : Bool) (h : Inp n m x Y σ) {c : Mc} (B : Bds c σ) {s H y : Binary64 × Binary64} (hs : Rb s (val x ^ 2 - n ^ 2) (1 / 2 ^ 97) (1 / 2 ^ 210))
    (hH : Rb H (Xi σ) (c.rH / 2 ^ 80) (1 / 2 ^ 280)) (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) :
    Rb (tkT b s H y) ((val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ) (c.rH / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80) (1 / 2 ^ 190) ∧
      (0 : ℝ) ≤ c.rH / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80 ∧ (c.rH : ℝ) / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80 ≤ 1 / 2 ^ 52 ∧
        |(val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ| ≤ 77 / 10 := by
  have r0 : (0 : ℝ) ≤ c.rH := Nat.cast_nonneg _
  have r1 : (c.rH : ℝ) ≤ 2 ^ 27 := by exact_mod_cast B.rH
  obtain ⟨X0, X1⟩ := Xi_bd h B
  refine ⟨tkT_ok hs hH hy (Y1 h) ?_ (by rw [abs_of_pos (by linarith only [X0])]; linarith only [X1]) (h.G.s4.trans (by norm_num)) (by positivity)
    (by linarith only [r1]), by positivity, by linarith only [r1], ?_⟩
  · -- `|S| ≤ 14/Y⁴`
    have a := h.G.s4
    have y4 := pow_le_pow_left₀ (by norm_num) h.G.y0 4
    rw [abs_mul, abs_of_pos (pow_pos h.Y0 4)] at a
    have := (mul_le_mul_of_nonneg_left y4 (abs_nonneg (val x ^ 2 - (n : ℝ) ^ 2))).trans a
    norm_num at this ⊢; linarith only [this]
  · have N := h.G.near
    have t : |θn n * σ| ≤ 76 / 10 := by rw [abs_le]; constructor <;> linarith only [h.G.t0, h.G.t1]
    have := tri2 N t
    rw [sub_add_cancel] at this
    refine this.trans ?_
    linarith only [t]

/-- `s` is not tiny. -/
private theorem S_ge (h : Inp n m x Y σ) (hs : σ ≠ 0) : 1 / 2 ^ 46 ≤ |val x ^ 2 - (n : ℝ) ^ 2| := by
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast h.hn
  have x4 : 4 ≤ val x := by linarith only [h.G.x_lo, n0]
  obtain ⟨k, hk⟩ := BesselJ.F64.mult_of h.fx (g := 50) (by linarith only [x4])
  have ne : val x ≠ n := fun e => by
    have := h.G.prod
    rw [e, sub_self, zero_mul, zero_mul, zero_mul] at this
    exact hs ((mul_eq_zero.1 this.symm).resolve_left (by linarith only [κ'_bd.1] : 0 < κ').ne')
  have d : 1 / 2 ^ 50 ≤ |val x - n| := by
    have e : (val x - n) * 2 ^ 50 = ((k - n * 2 ^ 50 : ℤ) : ℝ) := by push_cast; rw [← hk]; ring
    have k0 : k - n * 2 ^ 50 ≠ 0 := fun h0 => by
      rw [h0, Int.cast_zero, mul_eq_zero] at e
      exact ne (sub_eq_zero.1 (e.resolve_right (by positivity)))
    have a : (1 : ℝ) ≤ |((k - n * 2 ^ 50 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs k0
    rw [← e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)] at a
    rw [div_le_iff₀ (by positivity)]; exact a
  rw [show val x ^ 2 - (n : ℝ) ^ 2 = (val x - n) * (val x + n) by ring, abs_mul, abs_of_pos (by linarith only [x4, n0] : 0 < val x + n)]
  have := mul_le_mul d (by linarith only [x4, n0] : 16 ≤ val x + n) (by norm_num) (abs_nonneg _)
  exact le_trans (by norm_num) this

/-- The sign of `σ`, by which the program picks the row of `A` and `B`. -/
theorem sign_part (h : Inp n m x Y σ) {c : Mc} (B : Bds c σ) {t y2 : Binary64 × Binary64} {ε : ℝ} (ht : Rb t ((val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ) ε (1 / 2 ^ 190))
    (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 52) (hT : |(val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ| ≤ 77 / 10) (hy : Rb y2 (Y ^ 2) (1025 / 2 ^ 82) (1 / 2 ^ 272)) :
    Fin64 (t.1 * y2.1) ∧ |val (t.1 * y2.1) - κ' * σ| ≤ 1 / 2 ^ 50 ∧ (0 < val (t.1 * y2.1) → 0 ≤ σ) ∧ (¬0 < val (t.1 * y2.1) → σ ≤ 0) := by
  have y0 := h.Y0
  have k := κ'_bd.1
  have P : (val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ * Y ^ 2 = κ' * σ := h.G.prod
  have Y2 : 0 < Y ^ 2 := by positivity
  have Y3 : Y ^ 2 ≤ 4 / 25 := (pow_le_pow_left₀ y0.le h.G.y1 2).trans (by norm_num)
  have Y4 : 1 / 2 ^ 21 ≤ Y ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.G.y0 2)
  have s1 : |σ| ≤ 65 / 100 := by rw [abs_le]; constructor <;> linarith only [h.G.s0, h.G.s1]
  have pp : |(val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ * Y ^ 2| ≤ 1 := by
    rw [P, abs_mul, abs_of_pos (by linarith only [k])]
    exact (mul_le_mul κ'_bd.2 s1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f, e⟩ := tkA_ok ht hy e0 e1 (hT.trans (by norm_num)) (by rw [abs_of_pos Y2]; linarith only [Y3]) pp
  rw [P] at e
  refine ⟨f, e, ?_⟩
  by_cases hs : σ = 0
  · rw [hs]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  -- the relative error is small, so that the signs agree
  have S := S_ge h hs
  obtain ⟨X0, -⟩ := Xi_bd h B
  have T0 : 1 / 2 ^ 95 ≤ |(val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ| := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos y0 4), abs_of_pos (by linarith only [X0] : 0 < Xi σ)]
    have := mul_le_mul (mul_le_mul S (pow_le_pow_left₀ (by norm_num) h.G.y0 4) (by norm_num) (abs_nonneg _)) X0 (by norm_num) (by positivity)
    exact le_trans (by norm_num) this
  generalize hT' : (val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ = T at *
  have hy' := hy.hd
  rw [abs_of_pos Y2] at hy'
  have q0 : 1 / 2 ^ 22 ≤ val y2.1 := by
    have s : (1 : ℝ) / 2 ^ 272 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [(abs_le.1 hy').1, Y4, s]
  have q1 : val y2.1 ≤ 1 := by
    have s : (1 : ℝ) / 2 ^ 272 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [(abs_le.1 hy').2, Y3, s]
  have ht' : |val t.1 - T| ≤ |T| / 4 := by
    refine ht.hd.trans ?_
    have := mul_le_mul_of_nonneg_left e1 (abs_nonneg T)
    have s : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [this, T0, s]
  have mt : |val t.1| ≤ 10 := by have := tri2 ht' hT; rw [sub_add_cancel] at this; linarith only [this, hT]
  have mz := mul_le' mt (show |val y2.1| ≤ 1 by rw [abs_of_pos (by linarith only [q0])]; exact q1)
  obtain ⟨-, -, r⟩ := op_mul ht.fh hy.fh (mz.trans (by norm_num))
  have t0 : |T| * (3 / 4) ≤ |val t.1| := by
    have := abs_sub_abs_le_abs_sub T (val t.1); rw [abs_sub_comm] at this; linarith only [this, ht']
  have z0 : 1 / 2 ^ 120 ≤ |val t.1 * val y2.1| := by
    rw [abs_mul, abs_of_pos (by linarith only [q0] : 0 < val y2.1)]
    exact le_trans (by norm_num) (mul_le_mul (le_trans (mul_le_mul_of_nonneg_right T0 (by norm_num)) t0) q0 (by norm_num) (abs_nonneg _))
  have r' : |val (t.1 * y2.1) - val t.1 * val y2.1| ≤ |val t.1 * val y2.1| / 4 := by
    refine r.trans ?_
    have s : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 130 := by norm_num
    linarith only [z0, s]
  have p0 : 0 < val y2.1 := by linarith only [q0]
  have T1 : 0 < |T| := lt_of_lt_of_le (by positivity) T0
  constructor <;> intro H <;> by_contra hn
  · have sn : σ < 0 := not_le.1 hn
    have Tn : T < 0 := by
      by_contra c
      have := mul_nonneg (not_lt.1 c) Y2.le
      rw [P] at this
      exact absurd (mul_neg_of_pos_of_neg (by linarith only [k] : 0 < κ') sn) (not_lt.2 this)
    rw [abs_of_neg Tn] at ht' T1
    have tn : val t.1 < 0 := by linarith only [(abs_le.1 ht').2, T1]
    have zn := mul_neg_of_neg_of_pos tn p0
    rw [abs_of_neg zn] at r'
    linarith only [(abs_le.1 r').2, zn, H]
  · have sn : 0 < σ := not_le.1 hn
    have Tn : 0 < T := by
      by_contra c
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 c)) Y2.le
      have q := mul_pos (by linarith only [k] : 0 < κ') sn
      linarith only [this, P, q]
    rw [abs_of_pos Tn] at ht' T1
    have tn : 0 < val t.1 := by linarith only [(abs_le.1 ht').1, T1]
    have zn := mul_pos tn p0
    rw [abs_of_pos zn] at r'
    exact H (by linarith only [(abs_le.1 r').1, zn])

/-- The range of `σ` of a sign, in units of `2^-20`. -/
private def abE (g : ℕ) : ℤ × ℤ := if g = 0 then (-640575, 0) else (0, 663749)

private theorem abU_num : ((List.range 2).all fun g => decide (-(2 ^ 171 + 2 ^ 163) ≤ (kap * (abE g).1 - abC g * 2 ^ 60) * abS g) &&
    decide ((kap * (abE g).2 - abC g * 2 ^ 60) * abS g ≤ 2 ^ 171 + 2 ^ 163) && decide (0 ≤ abS g)) = true := by decide +kernel

private theorem abU_le (h : Geo n (val x) Y σ) {g : ℕ} (hg : g = 0 ∧ σ ≤ 0 ∨ g = 1 ∧ 0 ≤ σ) : |abU g σ| ≤ 1 + 1 / 2 ^ 8 := by
  have H := List.all_eq_true.1 abU_num g (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have h1 : (-(2 ^ 171 + 2 ^ 163) : ℝ) ≤ (kap * (abE g).1 - abC g * 2 ^ 60) * abS g := by exact_mod_cast h1
  have h2 : (kap * (abE g).2 - abC g * 2 ^ 60) * abS g ≤ (2 ^ 171 + 2 ^ 163 : ℝ) := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ abS g := by exact_mod_cast h3
  have k : (0 : ℝ) ≤ kap / 2 ^ 100 := by have := κ'_bd.1; rw [κ'] at this; linarith only [this]
  have mono : ∀ {u v : ℝ}, u ≤ v → abU g u ≤ abU g v := fun {u v} w => by
    unfold abU
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_left w k) _) (by positivity)
  have e : ∀ v : ℝ, abU g (v / 2 ^ 20) = (kap * v - abC g * 2 ^ 60) * abS g / 2 ^ 171 := fun v => by unfold abU; ring
  have e1 : -(1 + 1 / 2 ^ 8) ≤ abU g ((abE g).1 / 2 ^ 20) := by rw [e, le_div_iff₀ (by positivity)]; linarith only [h1]
  have e2 : abU g ((abE g).2 / 2 ^ 20) ≤ 1 + 1 / 2 ^ 8 := by rw [e, div_le_iff₀ (by positivity)]; linarith only [h2]
  have a : ((abE g).1 : ℝ) / 2 ^ 20 ≤ σ := by
    rcases hg with ⟨rfl, _⟩ | ⟨rfl, w⟩
    · rw [show abE 0 = (-640575, 0) from rfl]; push_cast; exact h.s0
    · rw [show abE 1 = (0, 663749) from rfl]; push_cast; linarith only [w]
  have b : σ ≤ ((abE g).2 : ℝ) / 2 ^ 20 := by
    rcases hg with ⟨rfl, w⟩ | ⟨rfl, _⟩
    · rw [show abE 0 = (-640575, 0) from rfl]; push_cast; linarith only [w]
    · rw [show abE 1 = (0, 663749) from rfl]; push_cast; exact h.s1
  exact abs_le.2 ⟨e1.trans (mono a), (mono b).trans e2⟩

/-- `A` and `B`. -/
theorem ab_part (b : Bool) (h : Inp n m x Y σ) {c : Mc} (hC : c.Good b n σ) (hq : c.q < 16) {τ : Binary64} (fτ : Fin64 τ) (hτ : |val τ - κ' * σ| ≤ 1 / 2 ^ 50)
    {y : Binary64 × Binary64} (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) :
    let A := abD' b false c.g τ (tkN b (tkY b y).1)
    let B := abD' b true c.g τ (tkN b (tkY b y).1) * (tkY b (tkY b y)).1
    Fin64 A ∧ Fin64 B ∧ |val A - al n σ| ≤ 1 / 2 ^ 63 + ((abT₀ c.g c.q).2.2.2.1 : ℝ) / 2 ^ 227 ∧
      |val B - be n σ| ≤ Y ^ 4 * (3 / 2 ^ 55 + ((abT₀ c.g c.q).2.2.2.2 : ℝ) / 2 ^ 227) + 1 / 2 ^ 128 ∧ |val A| ≤ 22 / 10 ^ 6 ∧ |al n σ| ≤ 22 / 10 ^ 6 ∧
        |val B| ≤ Y ^ 4 * (27 / 1000) + 1 / 2 ^ 41 ∧ |be n σ| ≤ Y ^ 4 * (27 / 1000) + 1 / 2 ^ 41 := by
  have hg := hC.g
  have g2 : c.g < 2 := by omega
  have G := h.G
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast h.hn
  have y0 := h.Y0
  have y1 := Y1 h
  obtain ⟨h2, h4⟩ := tkY2_ok (b := b) hy y1
  have V1 : Y ^ 2 ≤ 4 / 25 := (pow_le_pow_left₀ y0.le G.y1 2).trans (by norm_num)
  have Q1 : Y ^ 4 ≤ 16 / 625 := (pow_le_pow_left₀ y0.le G.y1 4).trans (by norm_num)
  have Q0 : 0 < Y ^ 4 := by positivity
  obtain ⟨fν, eν⟩ := tkN_ok b h2 (sq_nonneg Y) V1
  have eN : 512 * (Y ^ 2) ^ 3 - 1 = 512 / (n : ℝ) ^ 2 - 1 := by
    have : (n : ℝ) ^ 2 * Y ^ 6 = 1 := by calc _ = (Y ^ 3 * n) ^ 2 := by ring
                                           _ = 1 := by rw [h.hY]; norm_num
    rw [sub_left_inj, eq_div_iff (by positivity)]; linarith only [this]
  rw [eN] at eν
  have hN : |512 / (n : ℝ) ^ 2 - 1| ≤ 1 := by
    have : 512 / (n : ℝ) ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; have := pow_le_pow_left₀ (by norm_num) n0 2; linarith only [this]
    have p : 0 < 512 / (n : ℝ) ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith only [this, p]
  have hu := abU_le G hg
  have H := List.all_eq_true.1 (List.all_eq_true.1 abT₀_le c.g (List.mem_range.2 g2)) c.q (List.mem_range.2 hq)
  rw [Bool.and_eq_true] at H
  have a0 : ((abT₀ c.g c.q).2.2.2.1 : ℝ) ≤ 2 ^ 170 := by exact_mod_cast Nat.le_of_ble_eq_true H.1
  have b0 : ((abT₀ c.g c.q).2.2.2.2 : ℝ) ≤ 2 ^ 173 := by exact_mod_cast Nat.le_of_ble_eq_true H.2
  have a00 : (0 : ℝ) ≤ (abT₀ c.g c.q).2.2.2.1 := Nat.cast_nonneg _
  have b00 : (0 : ℝ) ≤ (abT₀ c.g c.q).2.2.2.2 := Nat.cast_nonneg _
  have hA := hC.A; have hB := hC.B
  -- what the two stand for
  have eν2 : (1 + (512 / (n : ℝ) ^ 2 - 1)) / 2 = 512 / θn n ^ 3 := by rw [θn_cube]; field_simp; norm_num
  have eA : abT false (512 / (n : ℝ) ^ 2 - 1) σ = al n σ := by rw [abT, ite_eq_right (by decide), eν2, al]
  have eB : be n σ - abT true (512 / (n : ℝ) ^ 2 - 1) σ * Y ^ 4 = -(tf 100 TransData.mB (512 / θn n ^ 3) σ * (Y ^ 4 * (θn n * Y ^ 2 - κ') / 2)) := by
    rw [abT, ite_eq_left rfl, eν2, be, div_eq_mul_one_div _ (θn n ^ 2), G.th2, κ']; ring
  rw [eA] at hA
  generalize (abT₀ c.g c.q).2.2.2.1 = SA at *
  generalize (abT₀ c.g c.q).2.2.2.2 = SB at *
  obtain ⟨fA, kA, cA⟩ := abA_ok b g2 fτ hτ hu fν eν hN
  obtain ⟨fB, kB, c0, c1⟩ := abB_ok b g2 fτ hτ hu fν eν hN h4.fh Q0.le (by linarith only [Q1]) (by
    have := h4.hd
    rw [abs_of_pos Q0] at this
    refine this.trans ?_
    have s : (1 : ℝ) / 2 ^ 264 ≤ 1 / 2 ^ 201 := by norm_num
    linarith only [Q0, s])
  dsimp only
  generalize abD' b false c.g τ (tkN b (tkY b y).1) = A at *
  generalize abD' b true c.g τ (tkN b (tkY b y).1) * (tkY b (tkY b y)).1 = B at *
  generalize abP false c.g (abU c.g σ) (512 / (n : ℝ) ^ 2 - 1) = PA at *
  generalize abP true c.g (abU c.g σ) (512 / (n : ℝ) ^ 2 - 1) = PB at *
  generalize hTB : abT true (512 / (n : ℝ) ^ 2 - 1) σ = TB at *
  have tB : |tf 100 TransData.mB (512 / θn n ^ 3) σ| ≤ 1 / 16 := by
    have : |TB| ≤ 28 / 1000 := by
      have := tri2 (by rw [abs_sub_comm]; exact hB : |TB - PB| ≤ SB / 2 ^ 227) (show |PB| ≤ 27 / 1000 by rw [abs_of_nonneg c0]; exact c1)
      rw [sub_add_cancel] at this; refine this.trans ?_; linarith only [b0]
    rw [← hTB, abT, ite_eq_left rfl, eν2, ← κ', abs_mul, abs_div, abs_neg, abs_two, abs_of_pos (show 0 < κ' by linarith only [κ'_bd.1])] at this
    have q := mul_le_mul_of_nonneg_right κ'_bd.1 (abs_nonneg (tf 100 TransData.mB (512 / θn n ^ 3) σ))
    linarith only [this, q]
  have dB : |be n σ - TB * Y ^ 4| ≤ Y ^ 4 / 2 ^ 101 := by
    rw [eB, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos Q0, abs_two]
    have := mul_le_mul tB (mul_le_mul_of_nonneg_left G.thY Q0.le) (by positivity) (by norm_num)
    linarith only [this]
  have eBB : |val B - be n σ| ≤ Y ^ 4 * (3 / 2 ^ 55 + SB / 2 ^ 227) + 1 / 2 ^ 128 := by
    have k := tri2 (tri2 kB (show |(PB - TB) * Y ^ 4| ≤ SB / 2 ^ 227 * Y ^ 4 by rw [abs_mul, abs_of_pos Q0]; exact mul_le_mul_of_nonneg_right hB Q0.le))
      (by rw [abs_sub_comm]; exact dB : |TB * Y ^ 4 - be n σ| ≤ Y ^ 4 / 2 ^ 101)
    rw [show val B - PB * Y ^ 4 + (PB - TB) * Y ^ 4 + (TB * Y ^ 4 - be n σ) = val B - be n σ by ring] at k
    refine k.trans ?_
    have s : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 128 := by norm_num
    linarith only [Q0, s]
  have mA : |al n σ| ≤ 22 / 10 ^ 6 := by
    have := tri2 (by rw [abs_sub_comm]; exact hA : |al n σ - PA| ≤ SA / 2 ^ 227) cA
    rw [sub_add_cancel] at this; refine this.trans ?_; linarith only [a0]
  have mA' : |val A| ≤ 22 / 10 ^ 6 := by
    have := tri2 kA cA
    rw [sub_add_cancel] at this; exact this.trans (by norm_num)
  have mPB : |PB * Y ^ 4| ≤ 27 / 1000 * Y ^ 4 := by rw [abs_of_nonneg (mul_nonneg c0 Q0.le)]; exact mul_le_mul_of_nonneg_right c1 Q0.le
  have mB : |val B| ≤ Y ^ 4 * (27 / 1000) + 1 / 2 ^ 41 := by
    have := tri2 kB mPB
    rw [sub_add_cancel] at this; refine this.trans ?_
    have s : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [Q1, s]
  have mβ : |be n σ| ≤ Y ^ 4 * (27 / 1000) + 1 / 2 ^ 41 := by
    have := tri2 (tri2 dB (show |(TB - PB) * Y ^ 4| ≤ SB / 2 ^ 227 * Y ^ 4 by
      rw [abs_mul, abs_of_pos Q0, abs_sub_comm]; exact mul_le_mul_of_nonneg_right hB Q0.le)) mPB
    rw [show be n σ - TB * Y ^ 4 + (TB - PB) * Y ^ 4 + PB * Y ^ 4 = be n σ by ring] at this
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right b0 Q0.le
    linarith only [Q1, this]
  refine ⟨fA, fB, ?_, eBB, mA', mA, mB, mβ⟩
  have := tri2 kA hA
  rwa [sub_add_sub_cancel] at this

/-! ## The row -/

/-- The first row's number less the shift, the step of the centers, its inverse and the first center: the words. -/
def tR (y : Bool) : ℕ := if y then 13 else 45
def tG (y : Bool) : Binary64 := word (if y then 0x3fd9000000000000 else 0x3fdb000000000000)
def tI (y : Bool) : Binary64 := word (if y then 0x40047ae147ae147b else 0x4002f684bda12f68)
def tD (y : Bool) : Binary64 := word (if y then 0x3fb4000000000000 else 0x3fce000000000000)

private theorem tG_ok (y : Bool) : Fin64 (tG y) ∧ val (tG y) = (if y then 25 else 27 : ℤ) / 64 := by
  cases y
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3fdb000000000000) (q := 27 / 64) (by decide +kernel)
    exact ⟨f, by rw [show tG false = dw 0x3fdb000000000000 from rfl, v]; norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3fd9000000000000) (q := 25 / 64) (by decide +kernel)
    exact ⟨f, by rw [show tG true = dw 0x3fd9000000000000 from rfl, v]; norm_num⟩

private theorem tD_ok (y : Bool) : Fin64 (tD y) ∧ val (tD y) = (if y then 5 else 15 : ℤ) / 64 := by
  cases y
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3fce000000000000) (q := 15 / 64) (by decide +kernel)
    exact ⟨f, by rw [show tD false = dw 0x3fce000000000000 from rfl, v]; norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := 0x3fb4000000000000) (q := 5 / 64) (by decide +kernel)
    exact ⟨f, by rw [show tD true = dw 0x3fb4000000000000 from rfl, v]; norm_num⟩

private theorem tI_ok (y : Bool) : Fin64 (tI y) ∧ |val (tI y) * (((if y then 25 else 27 : ℤ) : ℝ) / 64) - 1| ≤ 1 / 2 ^ 51 := by
  cases y
  · obtain ⟨f, v⟩ := of_decodes (w := 0x4002f684bda12f68) (q := 0x12f684bda12f68 / 2 ^ 51) (by decide +kernel)
    exact ⟨f, by rw [show tI false = dw 0x4002f684bda12f68 from rfl, v, abs_le]; constructor <;> norm_num⟩
  · obtain ⟨f, v⟩ := of_decodes (w := 0x40047ae147ae147b) (q := 0x147ae147ae147b / 2 ^ 51) (by decide +kernel)
    exact ⟨f, by rw [show tI true = dw 0x40047ae147ae147b from rfl, v, abs_le]; constructor <;> norm_num⟩

/-- The row of `R` and the place in it. -/
theorem row_part (b y : Bool) (h : Inp n m x Y σ) {c : Mc} (B : Bds c σ) {t : Binary64 × Binary64}
    (ht : Rb t ((val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ) (c.rH / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80) (1 / 2 ^ 190))
    (hT : |(val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ| ≤ 77 / 10) :
    ∃ i : ℕ, ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tkK t.1 (tD y) (tI y)))).setWidth 32 + BitVec.ofNat 32 (tR y)).toNat = i ∧
      (if y then i < 33 else 33 ≤ i ∧ i < 63) ∧ |θn n * σ - (rowP i : ℝ) / 64| ≤ hwI i / 128 + 1 / 2 ^ 40 ∧ Fin64 (tkW b t (tG y) (tI y) (tD y)) ∧
        |val (tkW b t (tG y) (tI y) (tD y)) - (θn n * σ - rowP i / 64)| ≤ 1 / 2 ^ 40 ∧
          ∀ rH tm u : ℕ, c.rH ≤ rH → |θn n * σ| ≤ tm / 2 ^ 20 → (u = 2 ∨ u = 1 ∧ 1 / 4 + 1 / 2 ^ 40 < |θn n * σ|) →
            |val (tkW b t (tG y) (tI y) (tD y)) - (θn n * σ - rowP i / 64)| * 2 ^ 128 ≤ teI rH tm u := by
  obtain ⟨fg, vg⟩ := tG_ok y
  obtain ⟨fd, vd⟩ := tD_ok y
  obtain ⟨fi, hI⟩ := tI_ok y
  have r0 : (0 : ℝ) ≤ c.rH := Nat.cast_nonneg _
  have r1 : (c.rH : ℝ) ≤ 2 ^ 27 := by exact_mod_cast B.rH
  have N := h.G.near
  rw [show κ' * (1 - σ * kk σ) / (2 * kk σ) = Xi σ from rfl] at N
  have T0 := h.G.t0; have T1 := h.G.t1
  have aT : |θn n * σ| ≤ 76 / 10 := by rw [abs_le]; constructor <;> linarith only [T0, T1]
  generalize (val x ^ 2 - n ^ 2) * Y ^ 4 * Xi σ = T' at *
  generalize θn n * σ = T at *
  have N1 : |T' - T| ≤ 1 / 2 ^ 90 := N.trans (by linarith only [aT])
  obtain ⟨n0, n1⟩ := abs_le.1 N1
  obtain ⟨k, e, k0, cT, fw, ew⟩ := tkW_ok b (K := if y then 13 else 12) (r := tR y) ht (by positivity) (by linarith only [r1]) (hT.trans (by norm_num)) fg vg fd vd fi rfl hI
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) (by cases y <;> decide) (by cases y <;> decide)
    (by cases y <;> norm_num <;> linarith only [T0, n0])
  obtain ⟨c0, c1⟩ := abs_le.1 cT
  -- the number of the row
  have hi : ∃ i : ℕ, (i : ℤ) = tR y + k ∧ (if y then i < 33 else 33 ≤ i ∧ i < 63) := by
    cases y
    · simp only [Bool.false_eq_true, ite_false, tR] at c0 c1 k0 ⊢
      have : k < 18 := by
        by_contra q
        have q : (18 : ℝ) ≤ k := by exact_mod_cast not_lt.1 q
        push_cast at c0; linarith only [q, c0, n1, T1]
      exact ⟨(45 + k).toNat, by push_cast; omega, by omega, by omega⟩
    · simp only [ite_true, tR] at c0 c1 k0 ⊢
      have : k < 20 := by
        by_contra q
        have q : (20 : ℝ) ≤ k := by exact_mod_cast not_lt.1 q
        push_cast at c0; linarith only [q, c0, n1, T1]
      exact ⟨(13 + k).toNat, by push_cast; omega, by omega⟩
  obtain ⟨i, hi, hr⟩ := hi
  have ep : ((if y then 25 else 27 : ℤ) * k + (if y then 5 else 15 : ℤ) : ℝ) = rowP i := by
    have : (if y then 25 else 27 : ℤ) * k + (if y then 5 else 15 : ℤ) = rowP i := by
      cases y
      · simp only [Bool.false_eq_true, ite_false, tR] at hi hr ⊢
        rw [rowP, ite_eq_right (by omega)]; push_cast at hi; omega
      · simp only [ite_true, tR] at hi hr ⊢
        rw [rowP, ite_eq_left hr]; push_cast at hi; omega
    exact_mod_cast this
  have eh : (if y then 25 else 27 : ℤ) = hwI i := by
    cases y
    · simp only [Bool.false_eq_true, ite_false] at hr ⊢
      rw [hwI, ite_eq_right (by omega)]
    · simp only [ite_true] at hr ⊢
      rw [hwI, ite_eq_left hr]
  rw [ep] at cT ew
  rw [eh] at cT
  -- the error of the place
  have E : |val (tkW b t (tG y) (tI y) (tD y)) - (T - rowP i / 64)| ≤ |T'| * (c.rH / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80) +
      (if |T'| ≤ 1 / 4 + 1 / 2 ^ 41 then 1 / 2 ^ 56 else 0) + 1 / 2 ^ 56 + 1 / 2 ^ 120 + |T| / 2 ^ 96 := by
    have := tri2 ew N
    rwa [show ∀ w : ℝ, w - (T' - rowP i / 64) + (T' - T) = w - (T - rowP i / 64) from fun w => by ring] at this
  have aT' : |T'| ≤ |T| * (1 + 1 / 2 ^ 96) := by have := tri2 N (le_refl |T|); rw [sub_add_cancel] at this; linarith only [this]
  have t0 := abs_nonneg T
  refine ⟨i, by exact_mod_cast e.trans hi.symm, hr, ?_, fw, E.trans ?_, fun rH tm u hH ht hu => ?_⟩
  · have := tri2 (by rw [abs_sub_comm]; exact N1 : |T - T'| ≤ 1 / 2 ^ 90) cT
    rw [sub_add_sub_cancel] at this; refine this.trans ?_
    linarith only
  · have a := mul_le_mul (hT) (by linarith only [r1] : (c.rH : ℝ) / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80 ≤ 1 / 2 ^ 52) (by positivity) (by norm_num)
    have : (if |T'| ≤ 1 / 4 + 1 / 2 ^ 41 then (1 : ℝ) / 2 ^ 56 else 0) ≤ 1 / 2 ^ 56 := by split_ifs; exacts [le_rfl, by positivity]
    linarith only [a, this, aT]
  · have hH : (c.rH : ℝ) ≤ rH := by exact_mod_cast hH
    have tm0 : (0 : ℝ) ≤ tm := Nat.cast_nonneg _
    have rh0 : (0 : ℝ) ≤ rH := Nat.cast_nonneg _
    have fl : (rH : ℝ) / 2 ^ 18 ≤ (rH / 2 ^ 18 : ℕ) + 1 := by
      have := Nat.lt_div_mul_add (a := rH) (b := 2 ^ 18) (by norm_num)
      have : (rH : ℝ) ≤ (rH / 2 ^ 18 : ℕ) * 2 ^ 18 + 2 ^ 18 := by exact_mod_cast this.le
      rw [div_le_iff₀ (by positivity)]; linarith only [this]
    have w : (if |T'| ≤ 1 / 4 + 1 / 2 ^ 41 then (1 : ℝ) / 2 ^ 56 else 0) + 1 / 2 ^ 56 ≤ (u : ℝ) / 2 ^ 56 := by
      rcases hu with rfl | ⟨rfl, q⟩
      · push_cast; split_ifs <;> norm_num
      · have : ¬|T'| ≤ 1 / 4 + 1 / 2 ^ 41 := fun q' => by
          have := tri2 (by rw [abs_sub_comm]; exact N1 : |T - T'| ≤ 1 / 2 ^ 90) q'
          rw [sub_add_cancel] at this; linarith only [this, q]
        rw [ite_eq_right this]; norm_num
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c.rH / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 514 / 2 ^ 80 := ⟨_, rfl⟩
    rw [← hε] at E
    have ε0 : 0 ≤ ε := by rw [hε]; positivity
    have ε1 : ε ≤ 1 := by rw [hε]; linarith only [r1]
    have a1 := mul_le_mul_of_nonneg_right aT' ε0
    have a2 := mul_le_mul_of_nonneg_left ε1 t0
    have M : ε * 2 ^ 80 ≤ rH + (rH / 2 ^ 18 : ℕ) + 515 := by rw [hε]; linarith only [hH, fl]
    have a3 := mul_le_mul ht M (mul_nonneg ε0 (by positivity)) (by positivity)
    rw [teI]; push_cast at a3 ⊢
    linarith only [E, a1, a2, a3, w, ht, tm0]

end Mathri.Special.BesselN.F64
