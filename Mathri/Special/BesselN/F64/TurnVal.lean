/-
The value of the program near `x = n` (`tnV`), and its error: `turn_val`.
-/
module

public import Mathri.Special.BesselN.F64.TurnParts
public import Mathri.Special.BesselN.F64.TurnOk
import Mathri.Special.BesselN.F64.Rel
import Mathri.Special.BesselN.F64.Rnd
import Mathri.Special.BesselN.F64.Cert.TurnRowsJ
import Mathri.Special.BesselN.F64.Cert.TurnRowsY
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats Mathri.Special.BesselN Mathri.Special.BesselJ
open Mathri.IR.SL (word)
open Border (kk)
open TransForm (TF aJ aY)
open TransErr (θn θn_ge tE tV)
open TurnErr (al be a1 b1)

set_option exponentiation.threshold 1100

/-! ## The program's parts -/

section
variable (b : Bool) (m x : Binary64)

def tnZ : Binary64 × Binary64 := sqZ b m (sqS b m x)
/-- The cell of `Z`. -/
def tnC : ℕ := ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sqC b (tnZ b m x)))).setWidth 32).toNat
/-- `H`, and `φ` for `o = 16`. -/
def tnH (o : ℕ) : Binary64 × Binary64 := zmD b ((zmRow (tnC b m x) o).map dw) (sqP b (tnZ b m x))
def tnY : Binary64 × Binary64 := cbS b m (cbY b m (word (cbW (ExecFloat.Binary.toNatBits m / 2 ^ 50) 0)) (word (cbW (ExecFloat.Binary.toNatBits m / 2 ^ 50) 1)))
def tnT : Binary64 × Binary64 := tkT b (sqS b m x) (tnH b m x 0) (tnY b m)
def tnτ : Binary64 := (tnT b m x).1 * (tkY b (tnY b m)).1
/-- The row of `A` and `B`. -/
def tnG : ℕ := if word 0 < tnτ b m x then 1 else 0
def tnA : Binary64 := abD' b false (tnG b m x) (tnτ b m x) (tkN b (tkY b (tnY b m)).1)
def tnB : Binary64 := abD' b true (tnG b m x) (tnτ b m x) (tkN b (tkY b (tnY b m)).1) * (tkY b (tkY b (tnY b m))).1

variable (y : Bool)
/-- The row of `R`. -/
def tnI : ℕ := ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tkK (tnT b m x).1 (tD y) (tI y)))).setWidth 32 + BitVec.ofNat 32 (tR y)).toNat
def tnW : Binary64 := tkW b (tnT b m x) (tG y) (tI y) (tD y)
def tnO : Binary64 × Binary64 :=
  otR b (tnY b m) (tnH b m x 16) (arV b ((airRow (tnI b m x y)).map dw) (tnW b m x y)).1 (arL b ((airRow (tnI b m x y)).map dw) (tnW b m x y))
    (arD b ((airRow (tnI b m x y)).map dw) (tnW b m x y)) (tnA b m x) (tnB b m x)
def tnV : Binary64 := (tnO b m x y).1 + (tnO b m x y).2
end

variable {n : ℕ} {m x : Binary64} {Y σ : ℝ}

/-- The sum before its last rounding. -/
theorem turn_sum {a : List ℤ} {f₀ f₁ : ℝ → ℝ} {ρ : ℕ} (ρ1 : ρ ≤ 20) (b y : Bool) (h : Inp n m x Y σ)
    (hr : ∀ i, (if y then i < 33 else 33 ≤ i ∧ i < 63) → ∃ r, RowOK a ρ i r)
    (hE : |tE f₀ f₁ a n (θn n * σ)| ≤ ρ / 200 / 2 ^ 53 * (|aQ 100 a (θn n * σ)| + 8 * |aQ₁ 100 a (θn n * σ)|))
    (hV : |tV f₀ f₁ a n (θn n * σ)| ≤ 4 * (ρ / 200 / 2 ^ 53 * (|aQ 100 a (θn n * σ)| + 8 * |aQ₁ 100 a (θn n * σ)|))) :
    tnC b m x < 8 ∧ tnI b m x y < 63 ∧ Fin64 (tnO b m x y).1 ∧ Fin64 (tnO b m x y).2 ∧ |val (tnO b m x y).1 + val (tnO b m x y).2| ≤ 2 ^ 20 ∧
      |val (tnO b m x y).1 + val (tnO b m x y).2 - sN f₀ f₁ n (val x)| ≤ 99 / 100 * rlim (sN f₀ f₁ n (val x)) (|dN f₀ f₁ n (val x)| / 2 ^ 53) := by
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast h.hn
  have n1 : (n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h.hn1
  have G := h.G
  have θ8 := θn_ge h.hn
  have θ0 : 0 < θn n := by linarith only [θ8]
  have hyy : Rb (tnY b m) Y (1 / 2 ^ 73) (1 / 2 ^ 280) := cb_ok b h.fm (by rw [h.vm]; exact n0) (by rw [h.vm]; exact n1) h.Y0 (by rw [h.vm]; exact h.hY)
  have aY1 : |Y| ≤ 1 := by rw [abs_of_pos h.Y0]; linarith only [G.y1]
  -- the cell of `Z`
  obtain ⟨j, hj, ej, hs, cells⟩ := sq_part b h
  have ej : tnC b m x = j := by
    rw [tnC, tnZ, ej, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the sign
  obtain ⟨g, hg⟩ : ∃ g, g = 0 ∧ σ ≤ 0 ∨ g = 1 ∧ 0 ≤ σ := by
    rcases le_total σ 0 with s | s
    exacts [⟨0, .inl ⟨rfl, s⟩⟩, ⟨1, .inr ⟨rfl, s⟩⟩]
  obtain ⟨c, -, -, -, B, -, -, -, H1, -⟩ := cells g hg
  obtain ⟨T1, T2, T3, T4⟩ := t_part b h B hs H1 hyy
  have eT : tnT b m x = tkT b (sqS b m x) (zmD b ((zmRow j 0).map dw) (sqP b (sqZ b m (sqS b m x)))) (tnY b m) := by rw [tnT, tnH, ej, tnZ]
  rw [← eT] at T1
  obtain ⟨fτ, eτ, s1, s0⟩ := sign_part h B T1 T2 T3 T4 (tkY2_ok (b := b) hyy aY1).1
  have hg : tnG b m x = 0 ∧ σ ≤ 0 ∨ tnG b m x = 1 ∧ 0 ≤ σ := by
    have z0 : val (word 0) = 0 := by obtain ⟨-, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel); exact v.trans Rat.cast_zero
    have L := lt_iff (a := word 0) (by decide +kernel) fτ
    rw [z0] at L
    unfold tnG tnτ
    split_ifs with q
    exacts [.inr ⟨rfl, s1 (L.1 q)⟩, .inl ⟨rfl, s0 fun h => q (L.2 h)⟩]
  clear H1 T1 T2 T3 T4 s1 s0 B c
  obtain ⟨c, hc, cg, C, B, l0, l1, ok, H1, H2⟩ := cells _ hg
  obtain ⟨T1, -, -, T4⟩ := t_part b h B hs H1 hyy
  rw [← eT] at T1
  have hq : c.q < 16 := by
    simp only [Mc.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hq⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ok
    exact hq
  obtain ⟨fA, fB, eA, eB, mA, mα, mB, mβ⟩ := ab_part b h C hq fτ eτ hyy
  rw [cg] at fA fB eA eB mA mB
  obtain ⟨i, ei, ir, w1, fw, w2, w3⟩ := row_part b y h B T1 T4
  -- the class, the row and the box
  obtain ⟨k, hk, ka⟩ := class_at h.hn h.hn1 h.hY
  obtain ⟨r, hr⟩ := hr i ir
  have i63 : i < 63 := by cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ir <;> omega
  obtain ⟨r1, r2, -, -, r5, -⟩ := r.base_ok hr.base
  rw [hr.num] at r1 r2 r5
  have rw' : r.hw = hwI i := by rw [Row.hw, hr.num]; rfl
  have hw27 : (hwI i : ℝ) ≤ 27 := by unfold hwI; split_ifs <;> norm_num
  have S0 : 0 < TF.S σ := by linarith only [B.s0]
  obtain ⟨X, q, tm, u, Gr, p1, p2, p3, p4, p5, p6⟩ := pick hr.base (hr.box b) hk ka hc C.c S0 l0 l1 θ0 (T := θn n * σ) (mul_comm _ _) (by linarith only [G.t0]) G.t2 G.s0 fw
    (by rw [r5, rw']; exact w1) (by rw [r5]; exact w2)
  have pa := p4.a; have pb := p4.b
  rw [cg] at pa pb
  have hv : |θn n * σ - rowP i / 64| ≤ 27 / 128 + 1 / 2 ^ 40 := w1.trans (by linarith only [hw27])
  have e1 : (rowP i : ℝ) / 64 + (θn n * σ - rowP i / 64) = θn n * σ := by ring
  have f1 := hr.f _ w1 (by rw [e1]; linarith only [G.t0])
  have f2 := hr.d _ w1 (by rw [e1]; linarith only [G.t0])
  rw [e1] at f1 f2
  -- the sizes
  have k1 : 1 ≤ κ' := le_trans (by norm_num) κ'_ge
  have k2 : κ' ≤ 13 / 10 := by rw [κ', kap]; norm_num
  have q1 : √(TF.S σ) ≤ 5 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [B.s1]⟩
  have q0 : 1 / 2 ≤ √(TF.S σ) := Real.le_sqrt_of_sq_le (by linarith only [B.s0])
  have Φ0 : 1 / 2 ≤ κ' * √(TF.S σ) := by have := mul_le_mul k1 q0 (by norm_num) (by linarith only [k1]); linarith only [this]
  have Φ1 : |κ' * √(TF.S σ)| ≤ 4 := by
    rw [abs_of_pos (by linarith only [Φ0])]
    exact (mul_le_mul k2 q1 (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  have P0 : 1 / 2 ^ 40 ≤ Y * (κ' * √(TF.S σ)) := le_trans (by norm_num) (mul_le_mul G.y0 Φ0 (by norm_num) h.Y0.le)
  have kB : (27 * k.q : ℝ) / 1000 + 1 ≤ k.B := by
    have : 27 * k.q < 1000 * (27 * k.q / 1000) + 1000 := by omega
    have : (27 * k.q : ℝ) ≤ 1000 * ((27 * k.q / 1000 : ℕ) : ℝ) + 1000 := by exact_mod_cast this.le
    rw [Cls.B]; push_cast; linarith only [this]
  have mb : ∀ {z : ℝ}, |z| ≤ Y ^ 4 * (27 / 1000) + 1 / 2 ^ 41 → |z| ≤ k.B / 2 ^ 40 := fun {z} hz => by linarith only [hz, ka.q, kB]
  have cS : |cφ σ * TF.S σ / θn n| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos θ0, div_le_iff₀ θ0, abs_mul, abs_of_pos S0]
    have := mul_le_mul (show |cφ σ| ≤ 1 / 4 from abs_le.2 ⟨B.c0, by linarith only [B.c1]⟩) B.s1 S0.le (by norm_num)
    linarith only [this, θ8]
  have σt : θn n * σ / θn n = σ := by field_simp
  have s133 : σ ≤ 133 / 200 := G.s1.trans (by norm_num)
  have s129 : -129 / 200 ≤ σ := le_trans (by norm_num) G.s0
  have A1 := TurnErr.a1_le h.hn (t := θn n * σ) (by rw [σt]; exact s129) (by rw [σt]; exact s133)
  have B1 := TurnErr.b1_le h.hn s129 s133
  rw [σt] at A1
  have ρ0 : (ρ : ℝ) ≤ 20 := by exact_mod_cast ρ1
  have K := core (b := b) (i := i) (Y := Y) (Φ := κ' * √(TF.S σ)) (ι := iota) (α := al n σ) (β := be n σ) (E := tE f₀ f₁ a n (θn n * σ)) (A₁ := a1 n σ) (B₁ := b1 n σ)
    (V₁ := tV f₀ f₁ a n (θn n * σ)) (Q := aQ 100 a (θn n * σ)) (Q₁ := aQ₁ 100 a (θn n * σ)) (y := tnY b m) (pp := tnH b m x 16) (A := tnA b m x) (B := tnB b m x)
    r1 r2 i63 p1 p2 p3 p4 hv w2 (w3 _ _ _ p4.rH p5 p6) ka.B ρ1 f1 f2 iota_pos iota_near hyy (by rw [tnH, ej]; exact H2) (tab_rP hc) aY1 Φ1 P0 fA fB mA mα (eA.trans pa) (mb mB) (mb mβ)
    (eB.trans (by
      have := mul_le_mul ka.q pb (by positivity) (by positivity)
      linarith only [this])) hE (hV.trans (by
        have := mul_le_mul_of_nonneg_right (show 4 * ((ρ : ℝ) / 200 / 2 ^ 53) ≤ 1 / 2 ^ 53 by linarith only [ρ0]) (by positivity : 0 ≤ |aQ 100 a (θn n * σ)| + 8 * |aQ₁ 100 a (θn n * σ)|)
        linarith only [this])) (A1.trans (by
          have := mul_le_mul p5 (mb mβ) (abs_nonneg _) (by positivity)
          linarith only [this])) (B1.trans (by linarith only [mα])) cS
  have sc := TurnErr.scale h.hn h.Y0 h.hY iota_pos iota_cube
  have V := TurnErr.val_eq f₀ f₁ a h.hn (t := θn n * σ) (by linarith only [G.t0]) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right s133 θ0.le) sc
  have D := TurnErr.der_eq f₀ f₁ a h.hn (t := θn n * σ) (by rw [σt]; exact S0) sc
  rw [σt, ← G.xe] at V D
  rw [V, D]
  have eO : tnI b m x y = i := ei
  refine ⟨by rw [ej]; exact hj, by rw [eO]; exact i63, ?_⟩
  rw [tnO, eO]
  exact K

/-- **The value near `x = n`.** -/
theorem turn_val (b y : Bool) (h : Inp n m x Y σ) :
    tnC b m x < 8 ∧ tnI b m x y < 63 ∧ Fin64 (tnV b m x y) ∧ |val (tnV b m x y) - sN ((if y then yR else jR) 0) ((if y then yR else jR) 1) n (val x)| ≤
      ulp (sN ((if y then yR else jR) 0) ((if y then yR else jR) 1) n (val x)) + |dN ((if y then yR else jR) 0) ((if y then yR else jR) 1) n (val x)| / 2 ^ 53 := by
  have t0 : ((-81 / 16 : ℚ) : ℝ) ≤ θn n * σ := by push_cast; linarith only [h.G.t0]
  have K : ∀ {v d : ℝ}, tnC b m x < 8 ∧ tnI b m x y < 63 ∧ Fin64 (tnO b m x y).1 ∧ Fin64 (tnO b m x y).2 ∧ |val (tnO b m x y).1 + val (tnO b m x y).2| ≤ 2 ^ 20 ∧
      |val (tnO b m x y).1 + val (tnO b m x y).2 - v| ≤ 99 / 100 * rlim v (|d| / 2 ^ 53) → tnC b m x < 8 ∧ tnI b m x y < 63 ∧ Fin64 (tnV b m x y) ∧ |val (tnV b m x y) - v| ≤ ulp v + |d| / 2 ^ 53 :=
    fun {v d} ⟨c, i, f1, f2, s, e⟩ => by
      obtain ⟨f, r, -⟩ := op_add f1 f2 (s.trans (by norm_num))
      exact ⟨c, i, f, by rw [tnV, r]; exact rnd_lim e (by positivity)⟩
  cases y
  · have R := Mathri.Special.BesselN.F64.Rel.rel_j h.hn t0 h.G.t2
    exact K (turn_sum (a := aJ) (ρ := 18) (by norm_num) b false h (fun i hi => Cert.TurnRowsJ.ok i hi.1 hi.2) (R.1.trans (le_of_eq (by push_cast; ring)))
      (R.2.trans (le_of_eq (by push_cast; ring))))
  · have R := Mathri.Special.BesselN.F64.Rel.rel_y h.hn t0 h.G.t2
    exact K (turn_sum (a := aY) (ρ := 11) (by norm_num) b true h (fun i hi => Cert.TurnRowsY.ok i (Nat.zero_le _) hi) (R.1.trans (le_of_eq (by push_cast; ring)))
      (R.2.trans (le_of_eq (by push_cast; ring))))

end Mathri.Special.BesselN.F64
