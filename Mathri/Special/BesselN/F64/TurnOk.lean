/-
The value near `x = n` from its parts (`core`): with the box test, the pair before the last rounding is within `0.99` of the bound of `rnd_lim`.
-/
module

public import Mathri.Special.BesselN.F64.TurnBox
public import Mathri.Special.BesselN.F64.TurnOut
public import Mathri.Special.BesselN.F64.TurnRun
public import Mathri.Special.BesselN.F64.TurnGrp
public import Mathri.Special.BesselN.F64.Rnd
public import Mathri.Special.BesselN.F64.FitAirD
import Mathri.Special.BesselN.F64.TurnHead
import Mathri.Special.BesselN.F64.LomErr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.Special.RiemannZeta (wz wordsOK)
open TransForm (TF)
open Mathri.Poly (forceN forceN_eq forceZ forceZ_eq)

/-- The output against its exact form, in the units of `test_ok`. -/
theorem out_near {b : Bool} {y p : Binary64 × Binary64} {h l D A B : Binary64} {Y Φ : ℝ} {rP rQ : ℕ} (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) (hp : Rb p Φ (rP / 2 ^ 80) (1 / 2 ^ 280))
    (hr : rP ≤ 2 ^ 54) (hq : rP ≤ rQ) (hY : |Y| ≤ 1) (hΦ : |Φ| ≤ 4) (hP : 1 / 2 ^ 40 ≤ Y * Φ) (fh : Fin64 h) (fl : Fin64 l) (fD : Fin64 D) (fA : Fin64 A) (fB : Fin64 B)
    (h1 : |val h| ≤ 2 ^ 10) (hA : |val A| ≤ 22 / 10 ^ 6) {V W : ℝ} (hV : |(val h + val l) * 2 ^ 128| ≤ V) (V1 : V ≤ 2 ^ 138) (hW : |val B * (val D * 2 ^ 128)| ≤ W) (W1 : W ≤ 2 ^ 132) :
    let r := otR b y p h l D A B
    Fin64 r.1 ∧ Fin64 r.2 ∧ |(val r.1 + val r.2) / (Y * Φ) * 2 ^ 128 - ((val h + val l) * 2 ^ 128 * (1 + val A) - val B * (val D * 2 ^ 128))| ≤
      ((51 / 10 * (V * (22 / 10 ^ 6)) + 401 / 100 * W) / 2 ^ 53 + V / 2 ^ 102 + 1 / 2 ^ 72) * (1 + 1 / 2 ^ 18) +
        (1 + 1 / 2 ^ 8) * (rQ / 2 ^ 80 * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 72) * (V + W) + 2 ^ 38 := by
  have p128 : (0 : ℝ) < 2 ^ 128 := by positivity
  have V0 : 0 ≤ V := (abs_nonneg _).trans hV
  have W0 : 0 ≤ W := (abs_nonneg _).trans hW
  rw [abs_mul, abs_of_pos p128, ← le_div_iff₀ p128] at hV
  rw [← mul_assoc, abs_mul, abs_of_pos p128, ← le_div_iff₀ p128] at hW
  have V2 : V / 2 ^ 128 ≤ 2 ^ 10 := by rw [div_le_iff₀ p128]; exact V1.trans (by norm_num)
  have W2 : W / 2 ^ 128 ≤ 2 ^ 4 := by rw [div_le_iff₀ p128]; exact W1.trans (by norm_num)
  have h2 : |val l| ≤ 2 ^ 11 := by
    have := abs_sub (val h + val l) (val h)
    rw [add_sub_cancel_left] at this
    refine this.trans ?_
    linarith only [hV, V2, h1]
  have F := otF_ok b fh fl fD fA fB h1 h2 hV V2 hA (by norm_num) hW W2
  have r0 : (rP : ℝ) ≤ 2 ^ 54 := by exact_mod_cast hr
  have V3 : 0 ≤ V / 2 ^ 128 := by positivity
  have W3 : 0 ≤ W / 2 ^ 128 := by positivity
  have p0 : 0 < Y * Φ := lt_of_lt_of_le (by positivity) hP
  obtain ⟨f1, f2, R⟩ := otR_ok hy hp F hY hΦ (hP.trans (le_abs_self _)) (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [r0]) V3 V2 W3 W2
    (by positivity) (by norm_num at V2 W2 ⊢; linarith only [V2, W2])
  refine ⟨f1, f2, ?_⟩
  change |val (otR b y p h l D A B).1 + val (otR b y p h l D A B).2 - _| ≤ _ at R
  generalize val (otR b y p h l D A B).1 + val (otR b y p h l D A B).2 = z at R ⊢
  rw [abs_of_pos p0] at R
  have e : z / (Y * Φ) * 2 ^ 128 - ((val h + val l) * 2 ^ 128 * (1 + val A) - val B * (val D * 2 ^ 128)) =
      (z - Y * Φ * ((val h + val l) * (1 + val A) - val B * val D)) / (Y * Φ) * 2 ^ 128 := by
    rw [sub_div, mul_div_cancel_left₀ _ p0.ne']; ring
  rw [e, abs_mul, abs_of_pos p128, abs_div, abs_of_pos p0]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' p0).2 R) p128.le).trans ?_
  have q : (rP : ℝ) / 2 ^ 80 ≤ rQ / 2 ^ 80 := div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 8) * (1 + 1 / 2 ^ 18))) (add_nonneg V0 W0)
  linarith only [q]

/-- The output is not large. -/
private theorem sum_le {b : Bool} {y p : Binary64 × Binary64} {h l D A B : Binary64} {Y Φ : ℝ} {rP : ℕ} (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) (hp : Rb p Φ (rP / 2 ^ 80) (1 / 2 ^ 280))
    (hr : rP ≤ 2 ^ 54) (hY : |Y| ≤ 1) (hΦ : |Φ| ≤ 4) (hP : 1 / 2 ^ 40 ≤ Y * Φ) (fh : Fin64 h) (fl : Fin64 l) (fD : Fin64 D) (fA : Fin64 A) (fB : Fin64 B)
    (h1 : |val h| ≤ 2 ^ 10) (hA : |val A| ≤ 22 / 10 ^ 6) (hV : |(val h + val l) * 2 ^ 128| ≤ 2 ^ 138) (hW : |val B * (val D * 2 ^ 128)| ≤ 2 ^ 132) :
    |val (otR b y p h l D A B).1 + val (otR b y p h l D A B).2| ≤ 2 ^ 20 := by
  obtain ⟨-, -, k⟩ := out_near (b := b) hy hp hr le_rfl hY hΦ hP fh fl fD fA fB h1 hA hV le_rfl hW le_rfl
  generalize val (otR b y p h l D A B).1 + val (otR b y p h l D A B).2 = z at k ⊢
  have r0 : (rP : ℝ) ≤ 2 ^ 54 := by exact_mod_cast hr
  have p0 : 0 < Y * Φ := lt_of_lt_of_le (by positivity) hP
  have pm : Y * Φ ≤ 4 := by
    have := mul_le_mul hY hΦ (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_of_pos p0] at this; linarith only [this]
  have a1 : |1 + val A| ≤ 2 := by have := abs_add_le 1 (val A); rw [abs_one] at this; linarith only [this, hA]
  have q := mul_le_mul hV a1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at q
  have t := abs_add_le (z / (Y * Φ) * 2 ^ 128 - ((val h + val l) * 2 ^ 128 * (1 + val A) - val B * (val D * 2 ^ 128)))
    ((val h + val l) * 2 ^ 128 * (1 + val A) - val B * (val D * 2 ^ 128))
  rw [sub_add_cancel] at t
  have t2 := abs_sub ((val h + val l) * 2 ^ 128 * (1 + val A)) (val B * (val D * 2 ^ 128))
  have u : |z / (Y * Φ)| ≤ 2 ^ 13 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 128)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)] at t
    refine t.trans ((add_le_add k (t2.trans (add_le_add q hW))).trans ?_)
    have r0 : (rP : ℝ) ≤ 18014398509481984 := r0.trans (by norm_num)
    norm_num; linarith only [r0]
  rw [abs_div, abs_of_pos p0, div_le_iff₀ p0] at u
  linarith only [u, pm]

/-- What the box test says of the errors of the row. -/
theorem test_e {ρ f fd L tm w : ℕ} {c : Cls} {G : Grp} {r : AirB} (H : test ρ f fd L c G r tm w = true) :
    let R := mg r.lo r.hi + 2 ^ 96
    let D := mg r.D.lo r.D.hi + 2 ^ 96
    e₁I f (teI G.rH tm w) R D r ≤ 2 ^ 95 ∧ e₃I fd L (teI G.rH tm w) D r ≤ 2 ^ 95 ∧ R ≤ 2 ^ 138 ∧ R + 8 * D ≤ 2 ^ 143 := by
  simp only [test, forceN_eq, forceZ_eq, Bool.and_eq_true] at H
  exact ⟨Nat.le_of_ble_eq_true H.1.1.1.1, Nat.le_of_ble_eq_true H.1.1.1.2, Nat.le_of_ble_eq_true H.1.1.2, Nat.le_of_ble_eq_true H.1.2⟩

/-- The scale. -/
theorem lim_scale {P z v d : ℝ} (P0 : 0 < P) (h : |z / P * 2 ^ 128 - v * 2 ^ 128| ≤ 99 / 100 * max ((|v * 2 ^ 128| + |d * 2 ^ 128|) / 2 ^ 53 / 2) (|d * 2 ^ 128| / 2 ^ 53)) :
    |z - P * v| ≤ 99 / 100 * rlim (P * v) (|P * d| / 2 ^ 53) := by
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have e : z / P * 2 ^ 128 - v * 2 ^ 128 = (z - P * v) / P * 2 ^ 128 := by field_simp
  rw [e, abs_mul, abs_mul v, abs_mul d, abs_of_pos p, abs_div, abs_of_pos P0] at h
  rw [rlim, abs_mul P, abs_mul P, abs_of_pos P0]
  have m : max ((|v| * 2 ^ 128 + |d| * 2 ^ 128) / 2 ^ 53 / 2) (|d| * 2 ^ 128 / 2 ^ 53) = max ((|v| + |d|) / 2 ^ 53 / 2) (|d| / 2 ^ 53) * 2 ^ 128 := by
    rw [max_mul_of_nonneg _ _ p.le]; congr 1 <;> ring
  rw [m, ← mul_assoc] at h
  have h := (div_le_iff₀ P0).1 (le_of_mul_le_mul_right h p)
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, max_mul_of_nonneg _ _ P0.le]
  congr 2 <;> ring

/-- **The value from its parts.** `p/64 + v` is the exact place, `w` the computed one in the row `i`. -/
theorem core {b : Bool} {ρ f fd L tm u i : ℕ} {k : Cls} {G : Grp} {c : Mc} {C : AirC} {x : IV} {q : AirB} {w A B : Binary64}
    {σ θ v Q Q₁ Y Φ ι α β E A₁ B₁ V₁ : ℝ} {y pp : Binary64 × Binary64} (hC : airC i = some C) (hL : airL i = L) (hi : i < 63) (hq : airI b C x = some q)
    (gx : x.Good 128 w (val w)) (ht : test ρ f fd L k G q tm u = true) (gA : G.At c σ θ) (hv : |v| ≤ 27 / 128 + 1 / 2 ^ 40) (hw : |val w - v| ≤ 1 / 2 ^ 40)
    (hτ : |val w - v| * 2 ^ 128 ≤ teI G.rH tm u) (kB : k.B ≤ 2 ^ 30) (ρ1 : ρ ≤ 20)
    (fR : |rv 2 (airRow i) v - isp / 2 ^ 90 * Q| ≤ (f : ℝ) / 2 ^ 128) (fD : |rD i v - isp / 2 ^ 90 * Q₁| ≤ (fd : ℝ) / 2 ^ 128) (i0 : 0 < ι) (hι : |isp / 2 ^ 90 - ι| ≤ ι / 2 ^ 87)
    (hy : Rb y Y (1 / 2 ^ 73) (1 / 2 ^ 280)) (hp : Rb pp Φ (c.rP / 2 ^ 80) (1 / 2 ^ 280)) (hr : c.rP ≤ 2 ^ 54) (hY : |Y| ≤ 1) (hΦ : |Φ| ≤ 4) (hP : 1 / 2 ^ 40 ≤ Y * Φ)
    (fA : Fin64 A) (fB : Fin64 B) (hA : |val A| ≤ 22 / 10 ^ 6) (hα : |α| ≤ 22 / 10 ^ 6) (hAa : |val A - α| ≤ G.a / 2 ^ 128) (hB : |val B| ≤ k.B / 2 ^ 40)
    (hβ : |β| ≤ k.B / 2 ^ 40) (hBb : |val B - β| ≤ k.q * G.b / 2 ^ 168 + 1 / 2 ^ 128) (hE : |E| ≤ ρ / 200 / 2 ^ 53 * (|Q| + 8 * |Q₁|))
    (hV : |V₁| ≤ 1 / 2 ^ 53 * (|Q| + 8 * |Q₁|)) (h1 : |A₁| ≤ tm / 2 ^ 20 * (k.B / 2 ^ 40) + 42 / 10 ^ 6) (h2 : |B₁| ≤ 22 / 10 ^ 5) (hc : |cφ σ * TF.S σ / θ| ≤ 1 / 16) :
    let T := (airRow i).map dw
    let r := otR b y pp (arV b T w).1 (arL b T w) (arD b T w) A B
    Fin64 r.1 ∧ Fin64 r.2 ∧ |val r.1 + val r.2| ≤ 2 ^ 20 ∧ |val r.1 + val r.2 - Y * Φ * (ι * Q * (1 + α) - β * (ι * Q₁) + ι * E)| ≤ 99 / 100 * rlim (Y * Φ * (ι * Q * (1 + α) - β * (ι * Q₁) + ι * E))
      (|Y * Φ * (θ / TF.S σ * (ι * Q₁ + cφ σ * TF.S σ / θ * (ι * Q) + (A₁ * (ι * Q) + B₁ * (ι * Q₁) + ι * V₁ +
        cφ σ * TF.S σ / θ * (α * (ι * Q) - β * (ι * Q₁) + ι * E))))| / 2 ^ 53) := by
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have hw0 : |val w| ≤ 27 / 128 + 1 / 2 ^ 38 := by
    have := abs_add_le (val w - v) v; rw [sub_add_cancel] at this; linarith only [this, hv, hw]
  obtain ⟨f1, -, f2, -, e1, lo, hi', gD⟩ := airI_ok hC hq gx (hw0.trans (by norm_num))
  have hh := head_le b hi gx.fin hw0
  have wd : wordsOK 128 (airRow i) ((airRow i).map (wz 128)) = true := by
    unfold airC at hC
    split at hC
    · rename_i h; simp only [Bool.and_eq_true] at h; exact h.1.1
    · exact absurd hC (by simp)
  obtain ⟨n1, n2⟩ := row_near wd (v := val w) (w := v) (τ := |val w - v|) (hw0.trans (by norm_num)) (hv.trans (by norm_num)) (by rw [abs_sub_comm])
  rw [hL, Int.cast_natCast] at n1 n2
  obtain ⟨τ, τe⟩ : ∃ τ, τ = |val w - v| := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [τe]; exact abs_nonneg _
  rw [← τe] at hw hτ n1 n2
  obtain ⟨t1, t2, t3, t4⟩ := test_e ht
  dsimp only
  generalize (arV b ((airRow i).map dw) w).1 = h at *
  generalize arL b ((airRow i).map dw) w = l at *
  generalize arD b ((airRow i).map dw) w = D at *
  generalize rv 2 (airRow i) (val w) = Rw at *
  generalize rv 2 (airRow i) v = Rv at *
  generalize rD i (val w) = Dw at *
  generalize rD i v = Dv at *
  have mul : ∀ {s t : ℝ}, |s| ≤ t → |s * 2 ^ 128| ≤ t * 2 ^ 128 := fun h => by rw [abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_right h p.le
  have fit : ∀ {Z z : ℝ} {f : ℕ}, |Z - isp / 2 ^ 90 * z| ≤ (f : ℝ) / 2 ^ 128 → |Z * 2 ^ 128 - ι * z * 2 ^ 128| ≤ (f : ℝ) + |ι * z * 2 ^ 128| / 2 ^ 86 := fun {Z z f} h => by
    have a := abs_add_le (Z - isp / 2 ^ 90 * z) ((isp / 2 ^ 90 - ι) * z)
    rw [show Z - isp / 2 ^ 90 * z + (isp / 2 ^ 90 - ι) * z = Z - ι * z by ring, abs_mul] at a
    have b := mul_le_mul_of_nonneg_right hι (abs_nonneg z)
    have c := mul (a.trans (add_le_add h b))
    rw [show Z * 2 ^ 128 - ι * z * 2 ^ 128 = (Z - ι * z) * 2 ^ 128 by ring]
    refine c.trans ?_
    rw [abs_mul (ι * z), abs_mul ι, abs_of_pos i0, abs_of_pos p]
    have := mul_nonneg (mul_nonneg i0.le (abs_nonneg z)) p.le
    rw [add_mul, div_mul_cancel₀ _ p.ne']
    linarith only [this]
  have hP' := pre_ok (R := mg q.lo q.hi + 2 ^ 96) (D := mg q.D.lo q.D.hi + 2 ^ 96) (Rc := (val h + val l) * 2 ^ 128) (Dc := val D * 2 ^ 128) (Rw := Rw * 2 ^ 128) (Dw := Dw * 2 ^ 128)
    (Rv := Rv * 2 ^ 128) (Dv := Dv * 2 ^ 128) (Rt := ι * Q * 2 ^ 128) (Dt := ι * Q₁ * 2 ^ 128) (by push_cast; rfl) (by push_cast; rfl) t1 t2 hτ τ0
    (by rw [← sub_mul, abs_mul, abs_of_pos p]; exact e1) lo hi' (by rw [← sub_mul, abs_mul, abs_of_pos p]; exact gD.e) gD.lo gD.hi
    (by
      rw [← sub_mul]; refine (mul n1).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos p]; field_simp)
    (by rw [← sub_mul]; refine (mul n2).trans (le_of_eq ?_); field_simp) (fit fR) (fit fD)
  have P0 : 0 < Y * Φ := lt_of_lt_of_le (by positivity) hP
  have O := fun V W => out_near (b := b) (V := V) (W := W) hy hp hr gA.rP hY hΦ hP f1 f2 gD.fin fA fB hh hA
  have R1 : |(val h + val l) * 2 ^ 128| ≤ 2 ^ 138 := hP'.rc.trans (by exact_mod_cast t3)
  have D1 : |val D * 2 ^ 128| ≤ 2 ^ 140 := by
    have t4 : ((mg q.lo q.hi + 2 ^ 96 : ℕ) : ℝ) + 8 * ((mg q.D.lo q.D.hi + 2 ^ 96 : ℕ) : ℝ) ≤ 2 ^ 143 := by exact_mod_cast t4
    linarith only [hP'.dc, t4, Nat.cast_nonneg (α := ℝ) (mg q.lo q.hi + 2 ^ 96)]
  have W1 : |val B * (val D * 2 ^ 128)| ≤ 2 ^ 132 := by
    have kB : (k.B : ℝ) ≤ 2 ^ 30 := by exact_mod_cast kB
    rw [abs_mul]
    refine (mul_le_mul (hB.trans (div_le_div_of_nonneg_right kB (by positivity))) D1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨g1, g2, -⟩ := O (|(val h + val l) * 2 ^ 128|) (|val B * (val D * 2 ^ 128)|) le_rfl R1 le_rfl W1
  refine ⟨g1, g2, sum_le (b := b) hy hp hr hY hΦ hP f1 f2 gD.fin fA fB hh hA R1 W1, lim_scale P0 ?_⟩
  have sc : ∀ {κ s : ℝ}, |s| ≤ κ * (|Q| + 8 * |Q₁|) → |ι * s * 2 ^ 128| ≤ κ * (|ι * Q * 2 ^ 128| + 8 * |ι * Q₁ * 2 ^ 128|) := fun {κ s} h => by
    rw [abs_mul, abs_mul ι, abs_mul (ι * Q), abs_mul ι, abs_mul (ι * Q₁), abs_mul ι, abs_of_pos i0, abs_of_pos p]
    have := mul_le_mul_of_nonneg_left h (mul_pos i0 p).le
    linarith only [this]
  refine test_ok (Rc := (val h + val l) * 2 ^ 128) (Dc := val D * 2 ^ 128) (Ac := val A) (Bc := val B) (α := α) (β := β) (E := ι * E * 2 ^ 128) (A₁ := A₁) (B₁ := B₁)
    (V₁ := ι * V₁ * 2 ^ 128) (c' := cφ σ * TF.S σ / θ) (X := θ / TF.S σ) ht hP' lo hi' gD.lo gD.hi ρ1 hA hα hAa hB hβ hBb (sc hE) (fun V W a b c d => (O V W a b c d).2.2)
    (by ring) (by ring) h1 h2 (sc hV) gA.X gA.pl gA.ph hc kB

end Mathri.Special.BesselN.F64
