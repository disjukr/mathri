/-
`J_a` and `Y_a`, `a ≥ 6`, below the transition by their forms: `J` by one form (`rel_j`), `Y` from cell to cell (`y_low`, `y_wide`, `y_join`), in the
state of `Mathri.Special.BesselJV.ExpPsi`; and `x·Y'` against `Y` (`Ps.d_ge`).
-/
module

public import Mathri.Special.BesselJV.ExpPsi
public import Mathri.Special.BesselJV.ExpCell
public import Mathri.Special.BesselJV.Real
public import Mathri.Special.BesselN.ExpRel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.BesselJV

open Filter Topology
open Mathri.Special.BesselN hiding along_of y_join y_step cell_y

/-! ## Limits at 0 -/

theorem jV_lim0 {a : ℝ} (ha : 0 < a) : Tendsto (jV a) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (x / 2) ^ a) (𝓝[>] 0) (𝓝 0) := by
    have c : ContinuousAt (fun x : ℝ => (x / 2) ^ a) 0 := (continuousAt_id.div_const 2).rpow_const (.inr ha.le)
    have := c.tendsto
    simp only [zero_div, Real.zero_rpow ha.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => BesselV.gE a (-(x ^ 2 / 4))) (𝓝[>] 0) (𝓝 (BesselV.gE a (-(0 ^ 2 / 4)))) := by
    have c : ContinuousAt (fun x : ℝ => BesselV.gE a (-(x ^ 2 / 4))) 0 :=
      ContinuousAt.comp (g := BesselV.gE a) (f := fun x : ℝ => -(x ^ 2 / 4)) (BesselV.gE_has a _).continuousAt (by fun_prop)
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have := h1.mul h2
  rw [zero_mul] at this
  exact this

theorem jD_lim {a : ℝ} (ha : 0 < a) : Tendsto (jD a) (𝓝[>] 0) (𝓝 0) := by
  have i : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have := ((jV_lim0 ha).const_mul a).sub (i.mul (jV_lim0 (add_pos ha one_pos)))
  rw [mul_zero, zero_mul, sub_zero] at this
  exact this

theorem eS_lim (c : Ec) (s : ℝ) (M : List (List ℤ)) {n : ℝ} (n0 : 0 < n) : ∃ w, Tendsto (eS c s M n) (𝓝[>] 0) (𝓝 w) := by
  obtain ⟨-, g, w⟩ := k_lim n0
  have a : Tendsto (fun x => (ea c n x, eb c n x)) (𝓝[>] 0) (𝓝 ((4000 / c.p * 1 : ℝ), ((c.D * (n ^ 2 / n ^ 3) - c.A) / c.B : ℝ))) :=
    (w.const_mul (4000 / c.p : ℝ)).prodMk_nhds (((g.const_mul (c.D : ℝ)).sub_const (c.A : ℝ)).div_const _)
  exact ⟨_, (((ev2_cont M).tendsto _).comp a).div_const (s * 2 ^ 54)⟩

private theorem z_lim {n : ℝ} (n0 : 0 < n) {y d W W₁ : ℝ → ℝ} (hy : Tendsto y (𝓝[>] 0) (𝓝 0)) (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hw : ∃ w, Tendsto W (𝓝[>] 0) (𝓝 w)) (hw₁ : ∃ w, Tendsto W₁ (𝓝[>] 0) (𝓝 w)) : Tendsto (zE (-1) n y d W W₁) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨w₁, hw₁⟩ := hw₁
  have a := a_lim n0
  have k' := (k_lim n0).1
  have r : Tendsto (rE n) (𝓝[>] 0) (𝓝 (rE n 0)) :=
    ((show Continuous (rE n) by unfold rE; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have := ((a.mul hw).mul hd).sub (hy.mul (a.mul ((((k'.div_const 2).sub (r.const_mul (-1))).mul hw).add (k'.mul hw₁))))
  convert this using 1
  · rfl
  · simp

/-! ## `J` -/

/-- `(z - r)/H`, `(z + r)/H` and the bound of the residual, in rationals. -/
def Ec.lo (c : Ec) (z : ℤ) (r : ℕ) : ℚ := (z - r) / (c.H * 2 ^ 54)
def Ec.hi (c : Ec) (z : ℤ) (r : ℕ) : ℚ := (z + r) / (c.H * 2 ^ 54)
def Ec.k0 (c : Ec) (R : ℕ) : ℚ := R / (16000 * c.B ^ 2 * c.H * 2 ^ 54)
def Ec.k1 (c : Ec) (R : ℕ) : ℚ := R / (16000 * c.B ^ 2 * c.H * 2 ^ 54 * c.A)
def Ec.g (c : Ec) : ℚ := (c.A + c.B) / c.D

theorem Ec.lo_pos {c : Ec} (hc : c.ok = true) {z : ℤ} {r : ℕ} (h : (r : ℤ) < z) : (0 : ℝ) < c.lo z r := by
  obtain ⟨-, -, -, -, H0⟩ := Ec.ok_spec hc
  have : (0 : ℝ) < z - r := by exact_mod_cast sub_pos.2 h
  rw [Ec.lo]; push_cast; positivity

/-- `E` at the right end, `E'` left of it. -/
def jOK (c : Ec) (z : ℤ) (r R : ℕ) (Q E E' : ℚ) : Bool :=
  decide (c.A = 0 ∧ c.k0 R / (3 * c.lo z r) * c.g ≤ Q ∧ Q < 1 ∧ E + (1 + E) / (1 - Q) * Q ≤ E' ∧ E' < 1)

theorem rel_j {n : ℝ} (hn : 6 ≤ n) {c : Ec} (hc : c.ok = true) {M : List (List ℤ)} {z : ℤ} {r r₁ R m : ℕ} (hz : Sz c M z r r₁) (hr : (r : ℤ) < z)
    (h0 : hd0OK c M = true) (hR : Strip R (resZ m c (-1) M) 0 15) {Q E E' : ℚ} (ok : jOK c z r R Q E E' = true) {e : ℝ} (en : e < n)
    (ge : gE n e = c.g) {c' : ℝ} (hc' : 0 < c') (he : |jV n e / c' / (aE (-1) n e * eW c M n e) - 1| ≤ E) {x : ℝ} (hx : 0 < x) (hxe : x ≤ e) :
    |jV n x / c' / (aE (-1) n x * eW c M n x) - 1| ≤ E' ∧ 0 < jV n x ∧ rE n x * jV n x ≤ jD n x := by
  obtain ⟨A0, o1, o2, o3, o4⟩ := of_decide_eq_true ok
  have o1 := (Rat.cast_le (K := ℝ)).2 o1
  have o2 := (Rat.cast_lt (K := ℝ)).2 o2
  have o3 := (Rat.cast_le (K := ℝ)).2 o3
  have o4 := (Rat.cast_lt (K := ℝ)).2 o4
  push_cast at o1 o2 o3 o4
  have n0 : 0 < n := by linarith only [hn]
  obtain ⟨-, -, B0, D0, -⟩ := Ec.ok_spec hc
  have cell : ∀ t, 0 < t → t ≤ e → (c.A : ℝ) / c.D ≤ gE n t ∧ gE n t ≤ (c.A + c.B) / c.D := fun t a b => by
    constructor
    · rw [A0, Int.cast_zero, zero_div]; exact (gE_pos a (b.trans_lt en)).le
    · have := (BesselN.gE_mono a b en).1
      rw [ge, Ec.g] at this; push_cast at this; exact this
  have H := along_of hn (y := fun x => jV n x / c') (d := fun x => jD n x / c')
    (fun x hx => ((jV_has n hx).div_const c').congr_deriv (by ring))
    (fun x hx => ((jD_has n hx).div_const c').congr_deriv (by ring)) hc (σ := -1) (by norm_num) hz hr (K := c.k0 R)
    (fun x a b i => (resZ_le hc h0 hR a b i).trans (le_of_eq (by rw [Ec.k0]; push_cast; ring))) (I := (0 < ·)) en (fun _ h => h) cell
  rw [Int.cast_neg, Int.cast_one] at H
  have ly := (jV_lim0 n0).div_const c'
  have ld := (jD_lim n0).div_const c'
  rw [zero_div] at ly ld
  have lz := z_lim n0 ly ld (eS_lim c c.H M n0) (eS_lim c (c.B * c.H) (eN c.A c.B 0 M) n0)
  have m0 := Ec.lo_pos hc hr
  have q := fun t (a : 0 < t) (b : t ≤ e) => rec_near (x := t) H ly ld lz m0 (fun t a b => (le_of_eq (by rw [Ec.lo]; push_cast; ring)).trans
    (hz.le hc a (b.trans_lt en) (inE_of hc hn a (b.trans_lt en) (cell t a b).1 (cell t a b).2)).1.1) he (q := Q) (by rw [ge]; exact o1) o2 a b
  have pos : ∀ t, 0 < t → t ≤ e → |jV n t / c' / (aE (-1) n t * eW c M n t) - 1| ≤ E' ∧ 0 < jV n t := fun t a b => by
    have q := q t a b
    rw [abs_one] at q
    have q := q.trans o3
    refine ⟨q, ?_⟩
    have p := mul_pos (aE_pos (-1) a (b.trans_lt en)) (H.hW t a b)
    have : 0 < jV n t / c' / (aE (-1) n t * eW c M n t) := by linarith only [(abs_le.1 q).1, o4]
    exact (div_pos_iff_of_pos_right hc').1 ((div_pos_iff_of_pos_right p).1 this)
  have D := nonneg_of_lim (f := jD n) hx (fun t _ _ => jD_has n ‹_›) (fun t a b => by
    have p := (pos t a (b.trans hxe)).2
    have tn := (b.trans hxe).trans_lt en
    have : 0 ≤ (n ^ 2 - t ^ 2) / t * jV n t := by
      rw [← rE_sq a tn]; positivity
    exact this.trans (le_of_eq (by ring))) (jD_lim n0)
  have d := (rec_d H ly ld hx hxe).1
  rw [abs_div, abs_div, abs_of_pos hc', ← mul_div_assoc, abs_of_nonneg D, abs_of_pos (pos x hx hxe).2] at d
  exact ⟨(pos x hx hxe).1, (pos x hx hxe).2, (div_le_div_iff_of_pos_right hc').1 d⟩

/-! ## `Y` -/

/-- `μ` of the state on a cell. -/
def Ec.mu (c : Ec) (z : ℤ) (r : ℕ) : ℚ := c.lo z r ^ 2 * (2 - c.g)

def lowOK (c : Ec) (z : ℤ) (r R : ℕ) (Q Ψ Ψ' : ℚ) : Bool :=
  decide (c.A = 0 ∧ 0 < 2 - 6 * c.g ∧ c.k0 R * c.hi z r / ((2 - 6 * c.g) * c.lo z r ^ 2) * (c.g / 3) ≤ Q ∧ Q < 1 ∧
    Ψ + (1 + Ψ) / (1 - Q) * (Q + c.k0 R * c.hi z r / (2 - 6 * c.g) * c.g ^ 2 / c.mu z r) ≤ Ψ')

def wideOK (c : Ec) (z : ℤ) (r R : ℕ) (Q Ψ Ψ' : ℚ) : Bool :=
  decide (0 < c.A ∧ 0 < 2 - 3 * c.g ∧ c.k1 R * c.hi z r * c.g / ((2 - 3 * c.g) * c.lo z r ^ 2) * (c.g / (3 * (c.A / c.D))) ≤ Q ∧ Q < 1 ∧
    Ψ + (1 + Ψ) / (1 - Q) * (Q + c.k1 R * c.hi z r * c.g / (2 - 3 * c.g) * c.g / c.mu z r) ≤ Ψ')

section
variable {n : ℝ} {y d : ℝ → ℝ} {c : Ec} {M : List (List ℤ)} {z : ℤ} {r r₁ R m : ℕ} {Q Ψ Ψ' : ℚ} {e x : ℝ}

theorem y_low (hn : 6 ≤ n) (hy : ∀ x, 0 < x → HasDerivAt y (d x / x) x) (hd : ∀ x, 0 < x → HasDerivAt d ((n ^ 2 - x ^ 2) * y x / x) x)
    (hc : c.ok = true) (hz : Sz c M z r r₁) (hr : (r : ℤ) < z) (h0 : hd0OK c M = true) (hR : Strip R (resZ m c 1 M) 0 15)
    (ok : lowOK c z r R Q Ψ Ψ' = true) (hx : 0 < x) (hxe : x ≤ e) (en : e < n) (ge : gE n e = c.g)
    (h : Ps Ψ (c.mu z r) n y d (eW c M n) (eW₁ c M n) e) : Ps Ψ' (c.mu z r) n y d (eW c M n) (eW₁ c M n) x := by
  obtain ⟨A0, o0, o1, o2, o3⟩ := of_decide_eq_true ok
  have o0 := (Rat.cast_lt (K := ℝ)).2 o0
  have o1 := (Rat.cast_le (K := ℝ)).2 o1
  have o2 := (Rat.cast_lt (K := ℝ)).2 o2
  have o3 := (Rat.cast_le (K := ℝ)).2 o3
  simp only [Ec.mu] at o3 h ⊢
  push_cast at o0 o1 o2 o3 h ⊢
  have cell : ∀ t, x ≤ t → t ≤ e → (c.A : ℝ) / c.D ≤ gE n t ∧ gE n t ≤ (c.A + c.B) / c.D := fun t a b => by
    have a := hx.trans_le a
    constructor
    · rw [A0, Int.cast_zero, zero_div]; exact (gE_pos a (b.trans_lt en)).le
    · have := (BesselN.gE_mono a b en).1
      rw [ge, Ec.g] at this; push_cast at this; exact this
  have H := along_of hn hy hd hc (σ := 1) (by norm_num) hz hr (K := c.k0 R)
    (fun x a b i => (resZ_le hc h0 hR a b i).trans (le_of_eq (by rw [Ec.k0]; push_cast; ring))) (I := (x ≤ ·)) en (fun _ h => hx.trans_le h) cell
  rw [Int.cast_one] at H
  have b := fun t a b => (hz.le hc (hx.trans_le a) (b.trans_lt en) (inE_of hc hn (hx.trans_le a) (b.trans_lt en) (cell t a b).1 (cell t a b).2)).1
  exact h.low H hxe (Ec.lo_pos hc hr) o0 ge.le (by linarith only) (fun t a k => (le_of_eq (by rw [Ec.lo]; push_cast; ring)).trans (b t a k).1)
    (fun t a k => (b t a k).2.trans (le_of_eq (by rw [Ec.hi]; push_cast; ring))) o1 le_rfl o2 o3

theorem y_wide (hn : 6 ≤ n) (hy : ∀ x, 0 < x → HasDerivAt y (d x / x) x) (hd : ∀ x, 0 < x → HasDerivAt d ((n ^ 2 - x ^ 2) * y x / x) x)
    (hc : c.ok = true) (hz : Sz c M z r r₁) (hr : (r : ℤ) < z) (hR : Strip R (resG m c 1 M) 0 15)
    (ok : wideOK c z r R Q Ψ Ψ' = true) (hx : 0 < x) (hxe : x ≤ e) (en : e < n) (ge : gE n e = c.g) (gx : (c.A : ℝ) / c.D ≤ gE n x)
    (h : Ps Ψ (c.mu z r) n y d (eW c M n) (eW₁ c M n) e) : Ps Ψ' (c.mu z r) n y d (eW c M n) (eW₁ c M n) x := by
  obtain ⟨A0, o0, o1, o2, o3⟩ := of_decide_eq_true ok
  have o0 := (Rat.cast_lt (K := ℝ)).2 o0
  have o1 := (Rat.cast_le (K := ℝ)).2 o1
  have o2 := (Rat.cast_lt (K := ℝ)).2 o2
  have o3 := (Rat.cast_le (K := ℝ)).2 o3
  simp only [Ec.mu] at o3 h ⊢
  push_cast at o0 o1 o2 o3 h ⊢
  obtain ⟨-, -, -, D0, -⟩ := Ec.ok_spec hc
  have A0' : (0 : ℝ) < c.A := by exact_mod_cast A0
  have cell : ∀ t, x ≤ t → t ≤ e → (c.A : ℝ) / c.D ≤ gE n t ∧ gE n t ≤ (c.A + c.B) / c.D := fun t a b => by
    refine ⟨gx.trans (BesselN.gE_mono hx a (b.trans_lt en)).1, ?_⟩
    have := (BesselN.gE_mono (hx.trans_le a) b en).1
    rw [ge, Ec.g] at this; push_cast at this; exact this
  have H := along_of hn hy hd hc (σ := 1) (by norm_num) hz hr (K := c.k1 R)
    (fun x a b i => (resG_le hc A0 hR a b i).trans (le_of_eq (by rw [Ec.k1]; push_cast; ring))) (I := (x ≤ ·)) en (fun _ h => hx.trans_le h) cell
  rw [Int.cast_one] at H
  have b := fun t a b => (hz.le hc (hx.trans_le a) (b.trans_lt en) (inE_of hc hn (hx.trans_le a) (b.trans_lt en) (cell t a b).1 (cell t a b).2)).1
  exact h.wide H hxe (Ec.lo_pos hc hr) o0 ge.le (by linarith only) (by positivity : (0 : ℝ) < c.A / c.D) (fun t a b => (cell t a b).1)
    (fun t a k => (le_of_eq (by rw [Ec.lo]; push_cast; ring)).trans (b t a k).1)
    (fun t a k => (b t a k).2.trans (le_of_eq (by rw [Ec.hi]; push_cast; ring))) o1 le_rfl o2 o3
end

/-- `κ₀`, `κ₁` of the edge between two cells, `K` and `K'` from `jeOK`. -/
def jumpOK (c c' : Ec) (L : ℕ) (z z' : ℤ) (r r' r₁' K K' : ℕ) (m Ψ Ψ' : ℚ) : Bool :=
  decide (0 < m ∧ m ≤ c.lo z r ∧ m ≤ c'.lo z' r' ∧ 0 < c'.mu z' r' ∧ c'.mu z' r' ≤ c.mu z r ∧
    Ψ + (1 + Ψ) * (K / (c.H * c'.H * c.p ^ L * 2 ^ 54) / m + c.g * (c'.hi z' r' * (K' / (c.B * c.H * (c'.B * c'.H) * c.p ^ L * 2 ^ 54)) +
      r₁' / (c'.B * c'.H * 2 ^ 54) * (K / (c.H * c'.H * c.p ^ L * 2 ^ 54))) / c'.mu z' r') ≤ Ψ')

private theorem eN_len (A B : ℤ) : ∀ (M : List (List ℤ)) (i : ℤ), (eN A B i M).length = M.length
  | [], _ => rfl
  | r :: M, i => by rw [eN, List.length_cons, eN_len A B M, List.length_cons]

theorem y_join {n : ℝ} (hn : 6 ≤ n) {y d : ℝ → ℝ} {c c' : Ec} {M M' : List (List ℤ)} {z z' : ℤ} {r r' r₁ r₁' K K' : ℕ} (hc : c.ok = true)
    (hc' : c'.ok = true) (hz : Sz c M z r r₁) (hz' : Sz c' M' z' r' r₁') (j0 : jeOK K c c' c.H c'.H M M' = true)
    (j1 : jeOK K' c c' (c.B * c.H) (c'.B * c'.H) (eN c.A c.B 0 M) (eN c'.A c'.B 0 M') = true) {m Ψ Ψ' : ℚ}
    (ok : jumpOK c c' M.length z z' r r' r₁' K K' m Ψ Ψ' = true) {x : ℝ} (hx : 0 < x) (hx1 : x < n) (gx : gE n x = c.g)
    (h : Ps Ψ (c'.mu z' r') n y d (eW c' M' n) (eW₁ c' M' n) x) : Ps Ψ' (c.mu z r) n y d (eW c M n) (eW₁ c M n) x := by
  obtain ⟨m0, m1, m2, u0, u1, o⟩ := of_decide_eq_true ok
  have m0 := (Rat.cast_lt (K := ℝ)).2 m0
  have m1 := (Rat.cast_le (K := ℝ)).2 m1
  have m2 := (Rat.cast_le (K := ℝ)).2 m2
  have u0 := (Rat.cast_lt (K := ℝ)).2 u0
  have u1 := (Rat.cast_le (K := ℝ)).2 u1
  have o := (Rat.cast_le (K := ℝ)).2 o
  push_cast at m0 m1 m2 u0 u1 o
  have gx' : gE n x = (c.A + c.B) / c.D := by rw [gx, Ec.g]; push_cast; ring
  have eA := j0
  rw [jeOK, Bool.and_eq_true, decide_eq_true_eq] at eA
  have eA : (c'.A : ℝ) * c.D = (c.A + c.B) * c'.D := by exact_mod_cast eA.1.2.1
  obtain ⟨-, A0, B0, D0, -⟩ := Ec.ok_spec hc
  obtain ⟨-, A0', B0', D0', -⟩ := Ec.ok_spec hc'
  have g2 : gE n x = c'.A / c'.D := by rw [gx', div_eq_div_iff D0.ne' D0'.ne']; linear_combination -eA
  have i := inE_of hc hn hx hx1 (by rw [gx']; exact div_le_div_of_nonneg_right (by linarith only [B0]) D0.le) gx'.le
  have i' := inE_of hc' hn hx hx1 g2.ge (by rw [g2]; exact div_le_div_of_nonneg_right (by linarith only [B0']) D0'.le)
  have s := hz.le hc hx hx1 i
  have s' := hz'.le hc' hx hx1 i'
  have k0 := jeOK_spec hc hc' j0 hx hx1 gx' i'.a1
  have k1 := jeOK_spec hc hc' j1 hx hx1 gx' i'.a1
  rw [abs_sub_comm] at k0 k1
  rw [eN_len] at k1
  push_cast at k0 k1
  refine h.join hx hx1 m0 (m2.trans ?_) s'.1.2 (m1.trans ?_) s'.2 k0 k1 gx.le u0 u1 (le_trans (le_of_eq ?_) o)
  · refine le_trans (le_of_eq ?_) s'.1.1; rw [Ec.lo]; push_cast; ring
  · refine le_trans (le_of_eq ?_) s.1.1; rw [Ec.lo]; push_cast; ring
  · rw [Ec.hi]; push_cast; ring

/-- `x·Y'` where `y = Y/c`: `ρ·r·y ≤ -d`. -/
theorem Ps.d_ge {Ψ μ n x : ℝ} {y d W W₁ : ℝ → ℝ} (h : Ps Ψ μ n y d W W₁ x) (hx : 0 < x) (hn : x < n) {m M₁ G ρ : ℝ} (m0 : 0 < m) (μ0 : 0 < μ)
    (w0 : m ≤ W x) (w₁ : |W₁ x| ≤ M₁) (hG : gE n x ≤ G) (hE : Ψ ≤ 1 / 2) (hρ : ρ ≤ 1 - G / 2 - G * M₁ / m - 2 * (μ * Ψ) / m ^ 2) :
    0 < y x ∧ ρ * rE n x * y x ≤ -d x := by
  obtain ⟨E, ζ, ⟨h1, h2⟩, c⟩ := h
  have a0 := aE_pos 1 hx hn; have r0 := rE_pos hx hn; have g0 := gE_pos hx hn; have k0 := kE_pos hx hn
  have W0 := m0.trans_le w0
  have E0 := (abs_nonneg _).trans h1
  have ζ0 : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (by positivity)
  have ζ1 : ζ ≤ μ * Ψ := by rw [← div_le_iff₀' μ0]; linarith only [c, E0]
  have E1 : E ≤ 1 / 2 := by linarith only [c, hE, div_nonneg ζ0 μ0.le]
  have G0 := g0.le.trans hG
  have M0 := (abs_nonneg _).trans w₁
  have p := mul_pos a0 W0
  have b : aE 1 n x * W x ≤ 2 * y x := by
    have := (abs_le.1 h1).1
    have q : 1 / 2 ≤ y x / (aE 1 n x * W x) := by linarith only [this, E1]
    rw [le_div_iff₀ p] at q
    linarith only [q]
  have y0 : 0 < y x := by linarith only [b, p]
  refine ⟨y0, ?_⟩
  have k1 : kE n x ≤ G * rE n x := by
    rw [(k_r hx hn).1]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left g0.le (by linarith only [wE_pos hx hn])).trans hG) r0.le
  have e : y x * (aE 1 n x * (rE n x * W x)) = aE 1 n x * W x * -d x + zE 1 n y d W W₁ x + y x * aE 1 n x * (kE n x * (W x / 2 + W₁ x)) := by
    rw [zE, fD]; ring
  have s : |W x / 2 + W₁ x| ≤ W x / 2 + M₁ := (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < W x / 2)]; linarith only [w₁])
  have s0 : kE n x * (W x / 2 + W₁ x) ≤ G * rE n x * (W x / 2 + M₁) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) k0.le).trans (mul_le_mul k1 s (abs_nonneg _) (by positivity))
  have s1 := mul_le_mul_of_nonneg_left s0 (by positivity : 0 ≤ y x * aE 1 n x)
  have s2 := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ζ * (aE 1 n x * rE n x) / W x)
  rw [show ζ * (aE 1 n x * rE n x) / W x * (aE 1 n x * W x) = ζ * (aE 1 n x ^ 2 * rE n x) by field_simp] at s2
  refine le_of_mul_le_mul_left ?_ p
  have s3 : M₁ ≤ M₁ / m * W x := by rw [div_mul_eq_mul_div, le_div_iff₀ m0]; exact mul_le_mul_of_nonneg_left w0 M0
  have s4 : ζ * (aE 1 n x * rE n x) / W x ≤ μ * Ψ / m ^ 2 * (aE 1 n x * rE n x) * W x := by
    rw [div_le_iff₀ W0, show μ * Ψ / m ^ 2 * (aE 1 n x * rE n x) * W x * W x = μ * Ψ * (aE 1 n x * rE n x) * (W x ^ 2 / m ^ 2) by ring]
    have t := (one_le_div (by positivity)).2 (pow_le_pow_left₀ m0.le w0 2)
    exact (mul_le_mul_of_nonneg_right ζ1 (by positivity)).trans (le_mul_of_one_le_right (mul_nonneg (ζ0.trans ζ1) (by positivity)) t)
  have s5 := mul_le_mul_of_nonneg_right s4 (by positivity : 0 ≤ 2 * y x)
  have s6 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ y x * aE 1 n x * (G * rE n x))
  have s7 := mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ y x * aE 1 n x * rE n x * W x)
  have z : (1 - G / 2 - G * M₁ / m - 2 * (μ * Ψ) / m ^ 2) * (y x * aE 1 n x * rE n x * W x) = y x * (aE 1 n x * (rE n x * W x)) -
    y x * aE 1 n x * (G * rE n x * (W x / 2)) - y x * aE 1 n x * (G * rE n x) * (M₁ / m * W x) -
      μ * Ψ / m ^ 2 * (aE 1 n x * rE n x) * W x * (2 * y x) := by ring
  rw [z] at s7
  linarith only [e, le_abs_self (zE 1 n y d W W₁ x), h2, s1, s2, s5, s6, s7]

end Mathri.Special.BesselJV
