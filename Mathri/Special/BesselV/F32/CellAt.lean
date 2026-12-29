/-
A cell of a table at computed coordinates (`cell_val`), from the check of the cell (`cellOK`), and the numbers of the cells and the
places in them from `v·c - 1/2` (`plc_ok`).
-/
module

public import Mathri.Special.BesselV.F32.CellE
public import Mathri.Special.BesselV.F32.Fn
public import Mathri.Special.BesselN.F32.OscPQ
import Mathri.Special.BesselN.F32.TrnEval
import Mathri.Special.BesselV.F32.PreSpec
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselV.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselN.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The number and the place -/

private theorem wh : Fin64 (f64w 0xbfe0000000000000) ∧ val (f64w 0xbfe0000000000000) = -1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

theorem fr_ok {y : Binary64} {K : ℕ} (hK : K ≤ 2 ^ 20) (fy : Fin64 y) (h0 : -1 / 2 ≤ val y) (h1 : val y < K - 1 / 2) :
    ∃ i < K, ixW y = BitVec.ofNat 32 i ∧ Fin64 (frF y) ∧ val (frF y) = val y - i ∧ |val (frF y)| ≤ 1 / 2 := by
  obtain ⟨i, hi, m, w, f, v⟩ := rintK hK fy h0 h1
  obtain ⟨f1, v1⟩ := Mathri.Tgamma.sub_rint_exact fy f (M := (i : ℤ)) v (by exact_mod_cast m)
  refine ⟨i, hi, w, f1, by rw [frF, v1]; simp, ?_⟩
  rw [frF, v1]; exact_mod_cast m

/-- `s·c - 1/2`, not below `-1/2`. -/
theorem half_ok (fma : Bool) {s c : Binary64} (fs : Fin64 s) (fc : Fin64 c) (h0 : 0 ≤ val s * val c) (h1 : val s * val c ≤ 2 ^ 5) :
    let y := maM .nearest fma s c (f64w 0xbfe0000000000000)
    Fin64 y ∧ -1 / 2 ≤ val y ∧ |val y - (val s * val c - 1 / 2)| ≤ 1001 / 1000 / 2 ^ 53 * (2 * (val s * val c) + 1 / 2) + 1 / 2 ^ 199 := by
  intro y
  obtain ⟨fh, vh⟩ := wh
  obtain ⟨fy, ey⟩ := mas_ok fma fs fc fh (by rw [abs_of_nonneg h0]; exact h1.trans (p2_le (by norm_num)))
    (by rw [vh]; norm_num)
  have g0 : OnGrid 0 := onGrid_zero
  have g1 : OnGrid (-1 / 2) := ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩
  refine ⟨fy, ?_, ?_⟩
  · change Fin64 y at fy
    cases fma
    · have f1 : Fin64 (s * c) := mul_fin fs fc (by
        rw [abs_of_nonneg h0, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]; exact h1.trans (p2_le (by norm_num)))
      have b0 : 0 ≤ val (s * c) := by rw [mul_val f1]; exact rn_ge g0 h0
      have e : val y = _ := add_val (a := s * c) (b := f64w 0xbfe0000000000000) fy
      rw [e, vh]; exact rn_ge g1 (by linarith only [b0])
    · have e : val y = _ := fma_val (a := s) (b := c) (c := f64w 0xbfe0000000000000) fy
      rw [e, vh]; exact rn_ge g1 (by linarith only [h0])
  · rw [vh] at ey
    have t := abs_add_le (val s * val c) (-1 / 2)
    rw [abs_of_nonneg h0, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at t
    rw [abs_of_nonneg h0] at ey
    rw [show val s * val c - 1 / 2 = val s * val c + -1 / 2 by ring]
    refine ey.trans ?_
    linarith only [t]

/-! ## The cell -/

/-- `t = α·a - 1/2 - i` and `u = g₁·b + g₂·b² - 1/2 - j` in the cell `c`. -/
def geoOK (c : Cel) (α : ℤ) (g₁ g₂ : ℚ) (i j : ℕ) : Bool :=
  decide (0 < c.A ∧ 0 < c.a₁ ∧ 0 < c.B ∧ 0 < c.b₁ ∧ c.T ≠ 0 ∧ c.U ≠ 0 ∧ c.qu.length ≤ 3 ∧
    (2 * c.t₀ * c.a₁ - 2 * c.t₁ * c.a₀ : ℤ) = -(1 + 2 * i) * c.T * c.a₁ ∧ c.t₁ * c.A = α * c.a₁ * c.T ∧
    (c.qu.getD 0 0 : ℚ) / c.U = g₁ * (c.b₀ / c.B) + g₂ * (c.b₀ / c.B) ^ 2 - 1 / 2 - j ∧
    (c.qu.getD 1 0 : ℚ) / c.U = g₁ * (c.b₁ / c.B) + 2 * g₂ * (c.b₀ / c.B) * (c.b₁ / c.B) ∧ (c.qu.getD 2 0 : ℚ) / c.U = g₂ * (c.b₁ / c.B) ^ 2)

private theorem ev3 (z : ℝ) : ∀ q : List ℤ, q.length ≤ 3 → ev1 z q = q.getD 0 0 + z * (q.getD 1 0 + z * q.getD 2 0)
  | [], _ => by simp [ev1]
  | [_], _ => by simp [ev1]
  | [_, _], _ => by simp [ev1]
  | [_, _, _], _ => by simp [ev1]

theorem cell_val (fma : Bool) {sp : List (ℕ × ℕ)} {kt ku : ℕ} (hkt : kt ≤ 4) (hku : ku ≤ 4) (hs : sp.length ≤ 2 ^ kt) {T : List (BitVec 64)}
    {o : ℕ} {c : Cel} {n k m m' : ℕ} {e₁ e₂ S : ℤ} {L : List (ℤ × ℤ × List (ℤ × ℤ))} {P Q : List (List ℤ)}
    (h : cellOK c n k m m' e₁ e₂ S L (cwN sp T o) P Q = true) {B : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ 20) (ho : cwOK sp ku T o B = true)
    (hd : dls (cwN sp T o) ≤ B * 2 ^ 120)
    {α : ℤ} {g₁ g₂ : ℚ} {i j : ℕ} (hg : geoOK c α g₁ g₂ i j = true) {r : BitVec 32} (hr : r.toNat = o)
    {t u : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1) (fu : Fin64 u) (hu : |val u| ≤ 1) {a b : ℝ}
    (a0 : c.a₀ ≤ c.A * a) (a1 : c.A * a ≤ c.a₀ + c.a₁) (b0 : c.b₀ ≤ c.B * b) (b1 : c.B * b ≤ c.b₀ + c.b₁)
    (et : |val t - (α * a - 1 / 2 - i)| ≤ 1 / 2 ^ 41) (eu : |val u - (g₁ * b + g₂ * b ^ 2 - 1 / 2 - j)| ≤ 1 / 2 ^ 41)
    (hT : |α * a - 1 / 2 - i| ≤ 1) (hU : |g₁ * b + g₂ * b ^ 2 - 1 / 2 - j| ≤ 1) :
    Fin64 (cwF fma sp kt ku T r t u) ∧ |val (cwF fma sp kt ku T r t u) - ev2 a b P / S| ≤ e₁ / e₂ * (ev2 a b Q / S) + (B : ℝ) / 2 ^ 40 := by
  obtain ⟨f, e⟩ := cwF_ok fma hkt hku hs ho hB1 hB hr ft ht fu hu
  refine ⟨f, ?_⟩
  simp only [geoOK, decide_eq_true_eq] at hg
  obtain ⟨A0, w0, B0, z0, hT0, hU0, l3, k1, k2, q0, q1, q2⟩ := hg
  have A0' : (0 : ℝ) < c.A := by exact_mod_cast A0
  have w0' : (0 : ℝ) < c.a₁ := by exact_mod_cast w0
  have B0' : (0 : ℝ) < c.B := by exact_mod_cast B0
  have z0' : (0 : ℝ) < c.b₁ := by exact_mod_cast z0
  have T0' : (c.T : ℝ) ≠ 0 := by exact_mod_cast hT0
  have U0' : (c.U : ℝ) ≠ 0 := by exact_mod_cast hU0
  have hw : (c.a₀ + c.a₁ * ((c.A * a - c.a₀) / c.a₁)) / c.A = a := by field_simp; ring
  have hz : (c.b₀ + c.b₁ * ((c.B * b - c.b₀) / c.b₁)) / c.B = b := by field_simp; ring
  have s := cellOK_spec h (w := (c.A * a - c.a₀) / c.a₁) (z := (c.B * b - c.b₀) / c.b₁) (div_nonneg (by linarith only [a0]) w0'.le)
    ((div_le_one w0').2 (by linarith only [a1])) (div_nonneg (by linarith only [b0]) z0'.le) ((div_le_one z0').2 (by linarith only [b1]))
  rw [hw, hz] at s
  have k1' : 2 * (c.t₀ : ℝ) * c.a₁ - 2 * c.t₁ * c.a₀ = -(1 + 2 * i) * c.T * c.a₁ := by exact_mod_cast k1
  have k2' : (c.t₁ : ℝ) * c.A = α * c.a₁ * c.T := by exact_mod_cast k2
  have hw' : (c.t₀ + c.t₁ * ((c.A * a - c.a₀) / c.a₁)) / c.T = α * a - 1 / 2 - i := by
    rw [div_eq_iff T0']; field_simp
    linear_combination k1' + 2 * a * k2'
  have hz' : ev1 ((c.B * b - c.b₀) / c.b₁) c.qu / c.U = g₁ * b + g₂ * b ^ 2 - 1 / 2 - j := by
    rw [ev3 _ _ l3]
    have q0' := congrArg (Rat.cast : ℚ → ℝ) q0
    have q1' := congrArg (Rat.cast : ℚ → ℝ) q1
    have q2' := congrArg (Rat.cast : ℚ → ℝ) q2
    push_cast at q0' q1' q2'
    generalize (c.B * b - c.b₀) / (c.b₁ : ℝ) = Z at hz
    rw [← hz, add_div, mul_div_assoc, add_div, mul_div_assoc, q0', q1', q2', add_div]
    ring
  rw [hw', hz'] at s
  have l := ev2_lip ht hu hT hU et eu (cwN sp T o)
  have hd' : (dls (cwN sp T o) : ℝ) ≤ B * 2 ^ 120 := by exact_mod_cast hd
  have l2 : |ev2 (val t) (val u) (cwN sp T o) / 2 ^ 120 - ev2 (α * a - 1 / 2 - i) (g₁ * b + g₂ * b ^ 2 - 1 / 2 - j) (cwN sp T o) / 2 ^ 120| ≤ (B : ℝ) / 2 ^ 41 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)]
    linarith only [l, hd']
  have t1 := abs_sub_le (val (cwF fma sp kt ku T r t u)) (ev2 (val t) (val u) (cwN sp T o) / 2 ^ 120)
    (ev2 (α * a - 1 / 2 - i) (g₁ * b + g₂ * b ^ 2 - 1 / 2 - j) (cwN sp T o) / 2 ^ 120)
  have t2 := abs_sub_le (val (cwF fma sp kt ku T r t u)) (ev2 (α * a - 1 / 2 - i) (g₁ * b + g₂ * b ^ 2 - 1 / 2 - j) (cwN sp T o) / 2 ^ 120)
    (ev2 a b P / S)
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  linarith only [t1, t2, e, l2, s, B0]

/-- The table's polynomial is more than `1/2`. -/
def lowOK (N : List (List ℤ)) : Bool := decide (2 ^ 119 + (ls N : ℤ) ≤ 2 * (N.headD []).headD 0)

theorem low_ok {N : List (List ℤ)} (h : lowOK N = true) {t u : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ 1) : 1 / 2 ≤ ev2 t u N / 2 ^ 120 := by
  rw [lowOK, decide_eq_true_eq] at h
  rw [le_div_iff₀ (by positivity)]
  match N, h with
  | [], h => simp [ls] at h
  | [] :: N, h => simp only [List.headD_cons, List.headD_nil] at h; omega
  | (c :: r) :: N, h =>
    have e := ev2_le ht hu ((0 :: r) :: N)
    have k : (ls ((0 :: r) :: N) : ℤ) + c.natAbs = ls ((c :: r) :: N) := by simp [ls, Poly.l1]; ring
    simp only [List.headD_cons] at h
    have h' : ((ls ((0 :: r) :: N) : ℤ) : ℝ) + 2 ^ 119 ≤ c := by
      have : (ls ((0 :: r) :: N) : ℤ) + 2 ^ 119 ≤ c := by omega
      exact_mod_cast this
    simp only [ev2, ev1] at e ⊢
    push_cast at e h' ⊢
    linarith only [(abs_le.1 e).1, h']

private theorem ls_eq : ∀ M : List (List ℤ), ls M = l1M M
  | [] => rfl
  | r :: M => by rw [ls, ls_eq M, l1M]

/-- The size of the table's polynomial. -/
theorem ab_ok {sp : List (ℕ × ℕ)} {ku o b : ℕ} {T : List (BitVec 64)} (h : cwOK sp ku T o b = true) {t u : ℝ} (ht : |t| ≤ 1)
    (hu : |u| ≤ 1) : |ev2 t u (cwN sp T o) / 2 ^ 120| ≤ (b : ℝ) := by
  simp only [cwOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)]
  refine ((ev2_le ht hu _).trans ?_)
  rw [ls_eq]; exact_mod_cast h.2

/-- With a dominant first coefficient the error is relative. -/
theorem cell_rel {V T δ : ℝ} {e₁ e₂ : ℤ} (hV : 1 / 4 ≤ V) (h : |V - T| ≤ e₁ / e₂ * T + δ) (e0 : (0 : ℝ) ≤ e₁ / e₂) (e1 : (e₁ : ℝ) / e₂ ≤ 1 / 100)
    (δ0 : 0 ≤ δ)
    (δ1 : δ ≤ 1 / 100) : 1 / 5 ≤ T ∧ |V - T| ≤ (e₁ / e₂ + 5 * δ) * T := by
  have d0 : e₁ / e₂ * T ≤ 1 / 100 * |T| := (mul_le_mul_of_nonneg_left (le_abs_self T) e0).trans (mul_le_mul_of_nonneg_right e1 (abs_nonneg T))
  have T0 : 0 ≤ T := by
    by_contra c
    rw [not_le] at c
    rw [abs_of_neg c] at d0
    linarith only [(abs_le.1 h).2, d0, hV, δ1, c]
  rw [abs_of_nonneg T0] at d0
  have T1 : 1 / 5 ≤ T := by linarith only [(abs_le.1 h).2, d0, hV, δ1]
  refine ⟨T1, h.trans ?_⟩
  have := mul_le_mul_of_nonneg_left T1 δ0
  linarith only [this]

end Mathri.Special.BesselV.F32
