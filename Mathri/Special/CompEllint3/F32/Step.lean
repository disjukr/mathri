/-
The arithmetic-geometric steps of `comp_ellint_3f` in binary64. The state after `j` steps of `Mathri.Real.CS` is held as `a`, `b`,
`2^j·P`, `2^j·A` and `4^j·W`, which saves the halvings of the last three. `stp` is a step (`stp_spec`), `cel` six of them and the
value (`Mathri.Special.CompEllint3.F32.Cel`).
-/
module

public import Mathri.Special.Real.CelEnd
public import Mathri.Special.F64.Ap
public import Mathri.IR
import Mathri.F64.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.CompEllint3.F32

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

abbrev half : Binary64 := d64 0x3fe0000000000000

/-- `a, b, 2^j·P, 2^j·A, 4^j·W`. -/
structure St where
  a : Binary64
  b : Binary64
  P : Binary64
  A : Binary64
  W : Binary64

/-- `4^j·ab/(2^j P)`, by the word of `4^j` and `1/(2^j P)`. -/
def gF (c : ℕ) (s : St) (r : Binary64) : Binary64 := ((d64 c * s.a) * s.b) * r
def dbl (x : Binary64) : Binary64 := x + x

/-- A step. -/
def stp (c : ℕ) (s : St) : St :=
  let r := d64 0x3ff0000000000000 / s.P
  let g := gF c s r
  ⟨(s.a + s.b) * half, ExecFloat.Binary.sqrt (s.a * s.b), s.P + g, s.A + s.W * r, dbl (s.A * g + s.W)⟩

/-- The first, from `a = 1`, `W = r = 1/P`, `A = α`. -/
def fst (b P r α : Binary64) : St :=
  let g := b * r
  ⟨(d64 0x3ff0000000000000 + b) * half, ExecFloat.Binary.sqrt b, P + g, α + r * r, dbl (α * g + r)⟩

/-- The value `(π/2)·f·(A a + W)/(a (a + P))` after six steps. -/
def fin (f : Binary64) (s : St) : Binary64 :=
  let t := d64 0x4050000000000000 * s.a
  ((f * d64 0x3ff921fb54442d18) * (s.A * t + s.W)) / (t * (t + s.P))

def cel (f b P r α : Binary64) : Binary64 :=
  fin f (stp 0x4090000000000000 (stp 0x4070000000000000 (stp 0x4050000000000000 (stp 0x4030000000000000 (stp 0x4010000000000000 (fst b P r α))))))

/-! ## In the reals -/

/-- The ranges of the states. -/
structure Rg (q : ℕ) (s : CS) : Prop where
  a1 : s.a ≤ 1
  b0 : 1 / 2 ^ 12 ≤ s.b
  ab : s.b ≤ s.a
  P0 : 1 / 2 ^ 13 ≤ s.P
  P1 : s.P ≤ 2 ^ q
  A0 : 0 ≤ s.A
  W0 : 0 ≤ s.W

theorem Rg.next {q : ℕ} {s : CS} (h : Rg q s) (hq : 13 ≤ q) : Rg q s.next := by
  have b0 : 0 < s.b := lt_of_lt_of_le (by positivity) h.b0
  have a0 : 0 < s.a := b0.trans_le h.ab
  have P0 : 0 < s.P := lt_of_lt_of_le (by positivity) h.P0
  have A0 := h.A0
  have W0 := h.W0
  have m : 0 < s.a * s.b := mul_pos a0 b0
  have b1 : s.b ≤ √(s.a * s.b) := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right h.ab b0.le)
  have am : √(s.a * s.b) ≤ (s.P + s.a * s.b / s.P) / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : ((s.P + s.a * s.b / s.P) / 2) ^ 2 = s.a * s.b + ((s.P - s.a * s.b / s.P) / 2) ^ 2 := by field_simp; ring
    rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)
  have g : s.a * s.b / s.P ≤ 2 ^ q := by
    rw [div_le_iff₀ P0]
    have k1 : (2 : ℝ) ^ 13 ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
    have k2 : (1 : ℝ) ≤ 2 ^ q * s.P := by
      have := mul_le_mul k1 h.P0 (by positivity) (by positivity)
      norm_num at this ⊢; linarith only [this]
    have k3 : s.a * s.b ≤ 1 * 1 := mul_le_mul h.a1 (h.ab.trans h.a1) b0.le zero_le_one
    linarith only [k2, k3]
  refine ⟨?_, h.b0.trans b1, ?_, ?_, ?_, ?_, ?_⟩
  · show (s.a + s.b) / 2 ≤ 1
    linarith only [h.a1, h.ab]
  · show √(s.a * s.b) ≤ (s.a + s.b) / 2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := sq_nonneg (s.a - s.b)
    linarith only [this]
  · show _ ≤ (s.P + s.a * s.b / s.P) / 2
    refine le_trans (le_trans ?_ h.b0) (b1.trans am); norm_num
  · show (s.P + s.a * s.b / s.P) / 2 ≤ _
    linarith only [g, h.P1]
  · show 0 ≤ (s.A + s.W / s.P) / 2
    positivity
  · show 0 ≤ (s.A * (s.a * s.b / s.P) + s.W) / 2
    positivity

/-! ## In binary64 -/

/-- `s` holds the real state `S` after `j` steps. -/
structure Sta (K : ℝ) (Q N j : ℕ) (s : St) (S : CS) : Prop where
  a : Ap K 12 s.a S.a
  b : Ap K 12 s.b S.b
  P : Ap K Q s.P (2 ^ j * S.P)
  A : Ap K N s.A (2 ^ j * S.A)
  W : Ap K N s.W (4 ^ j * S.W)

theorem half_ap {K : ℝ} (hK : 0 ≤ K) : Ap K 1 half (1 / 2) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact (Ap.exact f (by rw [e]; norm_num) (by norm_num) (.inr (by norm_num)) (by norm_num)).mono hK le_rfl

theorem rg_ap {q : ℕ} {S : CS} (h : Rg q S) {K : ℝ} {n : ℕ} {a b : Binary64} (ha : Ap K n a S.a) (hb : Ap K n b S.b) :
    Ap K 12 a S.a ∧ Ap K 12 b S.b := by
  have p : (1 : ℝ) ≤ 2 ^ 12 := by norm_num
  exact ⟨ha.range (h.b0.trans h.ab) (h.a1.trans p), hb.range h.b0 ((h.ab.trans h.a1).trans p)⟩

/-- `2^j·P` in its range. -/
theorem rg_P {q j : ℕ} {S : CS} (h : Rg q S) {K : ℝ} {n Q : ℕ} (hj : j ≤ 6) (hQ : q + 6 ≤ Q) (hq : 13 ≤ q) {P : Binary64} (hP : Ap K n P (2 ^ j * S.P)) :
    Ap K Q P (2 ^ j * S.P) := by
  have j1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have j2 : (2 : ℝ) ^ j ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hj
  have P0 : 0 ≤ S.P := le_trans (by positivity) h.P0
  refine hP.range ?_ ?_
  · refine le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (show 13 ≤ Q by omega))) (h.P0.trans ?_)
    exact le_mul_of_one_le_left P0 j1
  · refine (mul_le_mul j2 h.P1 P0 (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {K : ℝ} {Q N : ℕ}

/-- `x·g + w`, doubled. -/
private theorem dbl_ap {x : Binary64} {X : ℝ} {n : ℕ} (h : Ap K n x X) (hK : K ≤ 2 ^ 20) (hn : n + 1 ≤ 1000) : Ap (K + 1) (n + 1) (dbl x) (2 * X) := by
  rw [two_mul]; exact h.add h hK hn

/-- **A step.** -/
theorem stp_spec {q j c : ℕ} {s : St} {S : CS} (h : Sta K Q N j s S) (hR : Rg q S) (hK : 0 ≤ K) (hK' : K ≤ 2 ^ 17) (hc : Ap 0 12 (d64 c) (4 ^ j))
    (hq : 13 ≤ q) (hQ : q + 6 ≤ Q) (hj : j ≤ 5) (hN : Q ≤ N) (hNQ : N + Q + 38 ≤ 1000) :
    Sta (4 * K + 12) Q (N + Q + 38) (j + 1) (stp c s) S.next := by
  have P0 : 0 < S.P := lt_of_lt_of_le (by positivity) hR.P0
  have l0 : K ≤ 2 ^ 20 := hK'.trans (by norm_num)
  norm_num at hK'
  have T : ∀ {x : ℝ}, x ≤ 5 * K + 20 → x ≤ 2 ^ 20 := fun h => h.trans (by norm_num; linarith only [hK'])
  have one : Ap 0 0 (d64 0x3ff0000000000000) 1 := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact Ap.exact f (by exact_mod_cast e) zero_le_one (.inr (by norm_num)) (by norm_num)
  have r := one.div h.P (by positivity) le_rfl hK (by norm_num) l0 (by omega)
  have g1 := hc.mul h.a le_rfl hK (by norm_num) l0 (by omega)
  have g2 := g1.mul h.b (by linarith only [hK]) hK (T (by linarith only [hK])) l0 (by omega)
  have g := g2.mul r (by linarith only [hK]) (by linarith only [hK]) (T (by linarith only [hK])) (T (by linarith only [hK])) (by omega)
  have eg : 4 ^ j * S.a * S.b * (1 / (2 ^ j * S.P)) = 2 ^ j * (S.a * S.b / S.P) := by
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; field_simp
  rw [eg] at g
  have g' := g.mono (show _ ≤ 3 * K + 8 by linarith only []) (show _ ≤ Q + 36 by omega)
  have R' := hR.next hq
  have a := ((h.a.add h.b l0 (by norm_num)).mul (half_ap le_rfl) (by linarith only [hK]) le_rfl (T (by linarith only [hK])) (by norm_num) (by norm_num))
  rw [show (S.a + S.b) * (1 / 2) = S.next.a by show _ = (S.a + S.b) / 2; ring] at a
  have b := ((h.a.mul h.b hK hK l0 l0 (by norm_num)).mono (n' := 2 * 12) le_rfl (by norm_num)).sqrt (T (by linarith only [hK])) (by norm_num)
  have ab := rg_ap R' (a.mono (show _ ≤ 4 * K + 12 by linarith only [hK]) (show _ ≤ 14 by norm_num))
    (b.mono (show _ ≤ 4 * K + 12 by linarith only [hK]) (show _ ≤ 14 by norm_num))
  have P := (h.P.mono (show K ≤ 3 * K + 8 by linarith only [hK]) (show Q ≤ Q + 36 by omega)).add g' (T (by linarith only [hK])) (by omega)
  rw [show 2 ^ j * S.P + 2 ^ j * (S.a * S.b / S.P) = 2 ^ (j + 1) * S.next.P by
    show _ = _ * ((S.P + S.a * S.b / S.P) / 2); ring] at P
  have wr := h.W.mul r hK (by linarith only [hK]) l0 (T (by linarith only [hK])) (by omega)
  rw [show 4 ^ j * S.W * (1 / (2 ^ j * S.P)) = 2 ^ j * (S.W / S.P) by
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; field_simp] at wr
  have wr' := wr.mono (show _ ≤ 2 * K + 4 by linarith only []) (show _ ≤ N + Q by omega)
  have A := (h.A.mono (show K ≤ 2 * K + 4 by linarith only [hK]) (show N ≤ N + Q by omega)).add wr' (T (by linarith only [hK])) (by omega)
  rw [show 2 ^ j * S.A + 2 ^ j * (S.W / S.P) = 2 ^ (j + 1) * S.next.A by show _ = _ * ((S.A + S.W / S.P) / 2); ring] at A
  have ag := h.A.mul g' hK (by linarith only [hK]) l0 (T (by linarith only [hK])) (by omega)
  rw [show 2 ^ j * S.A * (2 ^ j * (S.a * S.b / S.P)) = 4 ^ j * (S.A * (S.a * S.b / S.P)) by
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring] at ag
  have W := dbl_ap ((ag.mono (show _ ≤ 4 * K + 10 by linarith only []) (show _ ≤ N + Q + 36 by omega)).add
    (h.W.mono (show K ≤ 4 * K + 10 by linarith only [hK]) (show N ≤ N + Q + 36 by omega)) (T (by linarith only [hK])) (by omega))
    (T (by linarith only [hK])) (by omega)
  rw [show 2 * (4 ^ j * (S.A * (S.a * S.b / S.P)) + 4 ^ j * S.W) = 4 ^ (j + 1) * S.next.W by
    show _ = _ * ((S.A * (S.a * S.b / S.P) + S.W) / 2); ring] at W
  exact ⟨ab.1, ab.2, (rg_P (q := q) (Q := Q) R' (by omega) hQ hq P).mono (by linarith only [hK]) le_rfl,
    A.mono (by linarith only [hK]) (by omega), W.mono (by linarith only []) (by omega)⟩

/-- The start: `a = 1`, `b = √m₁`, `P`, `A = α`, `W = 1/P`. -/
noncomputable def s0 (B P α : ℝ) : CS := ⟨1, B, P, α, P⁻¹⟩

theorem fst_spec {q : ℕ} {b P r α : Binary64} {B Pr Al : ℝ} (hb : Ap 5 12 b B) (hP : Ap 8 Q P Pr) (hr : Ap 8 Q r Pr⁻¹) (hα : Ap 0 0 α Al)
    (hR : Rg q (s0 B Pr Al)) (hq : 13 ≤ q) (hQ : q + 6 ≤ Q) (hQ' : Q ≤ 80) :
    Sta 20 Q (2 * Q + 14) 1 (fst b P r α) (s0 B Pr Al).next := by
  have one : Ap 0 0 (d64 0x3ff0000000000000) 1 := by
    obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact Ap.exact f (by exact_mod_cast e) zero_le_one (.inr (by norm_num)) (by norm_num)
  have P0 : 0 < Pr := lt_of_lt_of_le (by positivity) hR.P0
  have g := (hb.mul hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)).mono (show _ ≤ (15 : ℝ) by norm_num) (show _ ≤ Q + 12 by omega)
  have R' := hR.next hq
  have a := ((one.mono (show _ ≤ (5 : ℝ) by norm_num) (show 0 ≤ 12 by norm_num)).add hb (by norm_num) (by norm_num)).mul (half_ap le_rfl)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 + B) * (1 / 2) = (s0 B Pr Al).next.a by show _ = (1 + B) / 2; ring] at a
  have sb := (hb.mono (n' := 2 * 6) le_rfl (by norm_num)).sqrt (by norm_num) (by norm_num)
  rw [show √B = (s0 B Pr Al).next.b by show _ = √(1 * B); rw [one_mul]] at sb
  have ab := rg_ap R' (a.mono (show _ ≤ (20 : ℝ) by norm_num) (show _ ≤ 14 by norm_num)) (sb.mono (show _ ≤ (20 : ℝ) by norm_num) (show _ ≤ 14 by norm_num))
  have P1 := (hP.mono (show _ ≤ (15 : ℝ) by norm_num) (show Q ≤ Q + 12 by omega)).add g (by norm_num) (by omega)
  rw [show Pr + B * Pr⁻¹ = 2 ^ 1 * (s0 B Pr Al).next.P by show _ = _ * ((Pr + 1 * B / Pr) / 2); ring] at P1
  have rr := hr.mul hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  have A := (hα.mono (show _ ≤ (8 + 8 + 2 : ℝ) by norm_num) (show 0 ≤ Q + Q by omega)).add rr (by norm_num) (by omega)
  rw [show Al + Pr⁻¹ * Pr⁻¹ = 2 ^ 1 * (s0 B Pr Al).next.A by show _ = _ * ((Al + Pr⁻¹ / Pr) / 2); ring] at A
  have W := dbl_ap (((hα.mul g le_rfl (by norm_num) (by norm_num) (by norm_num) (by omega)).mono (show _ ≤ (17 : ℝ) by norm_num) (show _ ≤ Q + 12 by omega)).add
    (hr.mono (show _ ≤ (17 : ℝ) by norm_num) (show Q ≤ Q + 12 by omega)) (by norm_num) (by omega)) (by norm_num) (by omega)
  rw [show 2 * (Al * (B * Pr⁻¹) + Pr⁻¹) = 4 ^ 1 * (s0 B Pr Al).next.W by show _ = _ * ((Al * (1 * B / Pr) + Pr⁻¹) / 2); ring] at W
  exact ⟨ab.1, ab.2, (rg_P (q := q) (Q := Q) R' (by norm_num) hQ hq P1).mono (by norm_num) le_rfl,
    A.mono (by norm_num) (by omega), W.mono (by norm_num) (by omega)⟩

end Mathri.Special.CompEllint3.F32
