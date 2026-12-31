/-
What the check of a row gives. `URow.near`: the true `x` is within `3·2^-32` relatively of `a·λ(z/√a, I)`, from the
check of each piece (`UP.ok`) and that of the row (`URow.ok`).
-/
module

public import Mathri.Special.GammaIncInv.URow
public import Mathri.Special.GammaIncInv.UCore
public import Mathri.Special.GammaIncInv.UPsi0
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb FloatLib.Numerics Set

theorem endOf_last : ∀ (P : UP) (Ps : List UP), endOf P Ps = (lastP P Ps).hi
  | _, [] => rfl
  | _, Q :: Ps => endOf_last Q Ps

namespace URow

theorem Z_mem (r : URow) : r.Z ∈ r.P :: r.Ps := by
  unfold Z
  cases h : (r.P :: r.Ps)[r.j]? with
  | none => simp
  | some x => exact List.mem_of_getElem? h

end URow

theorem reach_ok {I : AI} {r : ℚ} {n : Int} {q : ℕ} (h : reach I r n q = true) (hq : 0 < q) (h1 : 0 < I.q1) {s : ℝ} (hs : s ^ 2 ≤ (I.am + 2 * I.ah) / I.q1) {t : ℝ}
    (ht : |t| ≤ r * s) : |t| ≤ n / q := by
  simp only [reach, Bool.and_eq_true, decide_eq_true_eq] at h
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have q1 : (0 : ℝ) < I.q1 := by exact_mod_cast h1
  have n0 : (0 : ℝ) ≤ n := by exact_mod_cast h.1
  have h2 : (r ^ 2 * (I.am + 2 * I.ah) * q ^ 2 : ℝ) ≤ n ^ 2 * I.q1 := by exact_mod_cast h.2
  refine ht.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, div_pow, le_div_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r ^ 2 * q ^ 2)
  have k2 : (r ^ 2 * q ^ 2 * ((I.am + 2 * I.ah) / I.q1) : ℝ) ≤ n ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ q1]; linarith only [h2]
  linarith only [k, k2]

/-- `Ψ` along the row. -/
theorem psi_row {un : Bool} {I : AI} {C : UP.Cst} {P : UP} {Ps : List UP} {w i : ℝ} (hw : |w| ≤ 2) (hi : i = (I.am + I.ah * w) / I.q1) (i0 : 0 < i) (hj : joins P Ps = true)
    (hP : ∀ S ∈ P :: Ps, S.ok un I C 39 = true) {s t : ℝ} (h1 : P.lo ≤ s) (h2 : s ≤ t) (h3 : t ≤ endOf P Ps) :
    |psiU i t (lamU un (spl (fun P => P.R w) P Ps t)) (lamU1 un (spl (fun P => P.R w) P Ps t) (spl (fun P => P.R1 w) P Ps t)) -
      psiU i s (lamU un (spl (fun P => P.R w) P Ps s)) (lamU1 un (spl (fun P => P.R w) P Ps s) (spl (fun P => P.R1 w) P Ps s))| ≤
      1 / 2 ^ 39 * gU i t - 1 / 2 ^ 39 * gU i s := by
  refine spl_sum (F := fun t => psiU i t (lamU un (spl (fun P => P.R w) P Ps t)) (lamU1 un (spl (fun P => P.R w) P Ps t) (spl (fun P => P.R1 w) P Ps t)))
    (G := fun t => 1 / 2 ^ 39 * gU i t) hj (fun S m s t h1 h2 h3 => ?_) s t h1 h2 h3
  have es := spl_eq w hj m (t := s) ⟨h1, h2.trans h3⟩
  have et := spl_eq w hj m (t := t) ⟨h1.trans h2, h3⟩
  simp only [es.1, es.2, et.1, et.2]
  have g : ∀ t ∈ Icc S.lo S.hi, UP.Good un C (1 / 2 ^ 39) i t (S.R w t) (S.R1 w t) (S.R2 w t) := fun t ht => by rw [hi]; exact UP.good (hP S m) hw ht
  exact psi_step i0 (fun t => S.hasDerivAt_R w t) (fun t => S.hasDerivAt_R1 w t) (fun t ht => (g t ht).r0) (fun t ht => (g t ht).d0) (fun t ht => (g t ht).res) h1 h2 h3

theorem hasDerivAt_lam {un : Bool} {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => lamU un (f t)) (lamU1 un (f t) f') t := by
  cases un
  · simpa [lamU, lamU1] using h
  · have := h.pow 4
    simp only [lamU, lamU1, ite_true]
    exact this.congr_deriv (by push_cast; ring)

/-- The range of `Ψ` in `z`. -/
theorem gU_le {a z : ℝ} (ha : 1 ≤ a) (hz : |z| ≤ 33 / 2) : |gU (1 / a) (z / √a)| ≤ 1221 / 8 := by
  have a0 : 0 < a := by linarith only [ha]
  have s1 : 1 ≤ √a := Real.one_le_sqrt.2 ha
  have s0 : 0 < √a := by linarith only [s1]
  have e : gU (1 / a) (z / √a) = z * |z| / 2 + z / √a := by
    unfold gU
    rw [abs_div, abs_of_pos s0, div_mul_div_comm, Real.mul_self_sqrt a0.le]; field_simp
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have k1 : |z * |z| / 2| ≤ (33 / 2) * (33 / 2) / 2 := by
    rw [abs_div, abs_mul, abs_abs, abs_two]
    exact div_le_div_of_nonneg_right (mul_self_le_mul_self (abs_nonneg _) hz) (by norm_num)
  have k2 : |z / √a| ≤ 33 / 2 := by
    rw [abs_div, abs_of_pos s0]; exact (div_le_self (abs_nonneg _) s1).trans hz
  linarith only [k1, k2]

/-- `f` between its ends, from the sign of the derivative. -/
theorem row_mono {A : Row} (h : 0 ≤ (Ex.poly [rder A]).lo) {w : ℝ} (hw : |w| ≤ 2) : (rat (-2) A : ℝ) ≤ rv A w := by
  have key : MonotoneOn (rv A) (Icc (-2) 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hasDerivAt_rv A x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_rv A x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(hasDerivAt_rv A x).deriv]
    have := Ex.lo_le (w := 0) (z := x) (by norm_num) (abs_le.2 (interior_subset hx)) (Ex.poly [rder A])
    rw [ev_row] at this
    exact le_trans (by exact_mod_cast h) this
  have := key (show (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 by constructor <;> norm_num) (abs_le.1 hw) (abs_le.1 hw).1
  rw [← rv_rat]; push_cast; exact this

theorem lastP_pos : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → 0 < (lastP P Ps).q0
  | P, [], h => (joins_pos h).2
  | P, Q :: Ps, h => by
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (lastP_pos h.2 : 0 < (lastP Q Ps).q0)

theorem hi_le_endOf : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → ∀ {S : UP}, S ∈ P :: Ps → S.hi ≤ endOf P Ps
  | P, [], _, S, m => by rw [List.mem_singleton.1 m]; exact le_rfl
  | P, Q :: Ps, h, S, m => by
    have p := joins_pos h
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 m with rfl | m
    · have q := joins_pos h.2
      have e := (UP.of_join h.1.2 p.1 p.2 q.1 q.2 0).1
      exact (e.le.trans (UP.lo_lt_hi q.1 q.2).le).trans (hi_le_endOf h.2 (by simp))
    · exact hi_le_endOf h.2 m

theorem rat_rsc (k c : Int) : ∀ r : Row, rat k (rsc c r) = c * rat k r
  | [] => by simp [rat, rsc]
  | a :: r => by simp only [rat, rsc, rat_rsc k c r]; ring

theorem rderN_rsc (c : Int) : ∀ (n : Int) (r : Row), rderN n (rsc c r) = rsc c (rderN n r)
  | _, [] => rfl
  | n, a :: r => by simp only [rderN, rsc, rderN_rsc c (n + 1) r]; congr 1; ring

theorem rder_rsc (c : Int) : ∀ r : Row, rder (rsc c r) = rsc c (rder r)
  | [] => rfl
  | a :: r => by simp only [rder, rsc]; exact rderN_rsc c 1 r

namespace URow

/-- The pieces reach past every `y` in the range. -/
theorem rng {r : URow} (h : r.ok = true) {a w : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1) :
    ∀ y ∈ Icc (-(33 / 2) : ℝ) (1 / 40), r.P.lo ≤ sg (!r.un) * y / √a ∧ sg (!r.un) * y / √a ≤ endOf r.P r.Ps := by
  obtain ⟨un, I, C, P, Ps, j, B⟩ := r
  simp only at hi ⊢
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hj, hB⟩, hc⟩, hb⟩, hR⟩ := h
  have hZ := Z_mem ⟨un, I, C, P, Ps, j, B⟩
  set Z := URow.Z ⟨un, I, C, P, Ps, j, B⟩ with hZ'
  clear_value Z
  have a0 : 0 < a := by linarith only [ha]
  have i0 : 0 < 1 / a := by positivity
  have i1 : 1 / a ≤ 1 := (div_le_one a0).2 ha
  have s1 : 1 ≤ √a := Real.one_le_sqrt.2 ha
  have s0 : 0 < √a := by linarith only [s1]
  have hB' := hB
  simp only [Base.ok, Bool.and_eq_true, decide_eq_true_eq] at hB'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hB'
  have q1 : (0 : ℝ) < I.q1 := by exact_mod_cast z4
  have ah0 : (0 : ℝ) < I.ah := by exact_mod_cast z5
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have p := joins_pos hj
  have pl : 0 < (lastP P Ps).q0 := lastP_pos hj
  -- `√I`
  have ss : (1 / √a) ^ 2 = 1 / a := by rw [div_pow, Real.sq_sqrt a0.le, one_pow]
  have sI : (1 / √a) ^ 2 ≤ (I.am + 2 * I.ah) / I.q1 := by
    rw [ss, hi]; refine div_le_div_of_nonneg_right ?_ q1.le
    have := mul_le_mul_of_nonneg_left w2 ah0.le; linarith only [this]
  have sig : |sg (!un)| = 1 := by cases un <;> simp [sg]
  have Zlo : Z.lo = 0 := by rw [UP.lo, z1]; push_cast; simp
  have zq : (0 : ℝ) < Z.q0 := by exact_mod_cast z3
  have Z0 : (0 : ℝ) ∈ Icc Z.lo Z.hi := ⟨Zlo.le, by rw [← Zlo]; exact (UP.lo_lt_hi z2 z3).le⟩
  intro y hy
  have T : ∀ {r t : ℝ}, |t| ≤ r → |t / √a| ≤ r * (1 / √a) := fun {r t} ht => by
    rw [abs_div, abs_of_pos s0, mul_one_div]; exact div_le_div_of_nonneg_right ht s0.le
  have R0 : ∀ {q : ℚ} {t : ℝ}, t ≤ 0 → |t| ≤ q → reach I q (-(P.tm - 2 * P.th)) P.q0 = true → P.lo ≤ t / √a := fun {q t} h0 ht hr => by
    have := (abs_le.1 (reach_ok hr p.2 z4 sI (T ht))).1
    rw [UP.lo]; push_cast at this
    calc _ = -(-((P.tm : ℝ) - 2 * P.th) / P.q0) := by ring
      _ ≤ _ := this
  have R1 : ∀ {q : ℚ} {t : ℝ}, |t| ≤ q → reach I q ((lastP P Ps).tm + 2 * (lastP P Ps).th) (lastP P Ps).q0 = true → t / √a ≤ endOf P Ps := fun {q t} ht hr => by
    have := (abs_le.1 (reach_ok hr pl z4 sI (T ht))).2
    rw [endOf_last, UP.hi]; push_cast at this; exact this
  have L0 : P.lo ≤ 0 := (lo_le_of_mem hj hZ).trans Zlo.le
  have E0 : 0 ≤ endOf P Ps := Z0.2.trans (hi_le_endOf hj hZ)
  cases un
  · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hR
    obtain ⟨⟨⟨⟨r1, r2⟩, -⟩, -⟩, -⟩ := hR
    have e : sg (!false) * y = -y := by simp [sg]
    rw [e]
    rcases le_total y 0 with c | c
    · exact ⟨L0.trans (div_nonneg (by linarith only [c]) s0.le), R1 (q := 33 / 2) (by push_cast; rw [abs_neg, abs_of_nonpos c]; linarith only [hy.1]) r2⟩
    · exact ⟨R0 (q := 1 / 40) (by linarith only [c]) (by push_cast; rw [abs_neg, abs_of_nonneg c]; linarith only [hy.2]) r1,
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [c]) s0.le).trans E0⟩
  · simp only [ite_true, Bool.and_eq_true] at hR
    obtain ⟨⟨⟨r1, r2⟩, -⟩, -⟩ := hR
    have e : sg (!true) * y = y := by simp [sg]
    rw [e]
    rcases le_total y 0 with c | c
    · exact ⟨R0 (q := 33 / 2) c (by push_cast; rw [abs_of_nonpos c]; linarith only [hy.1]) r1, (div_nonpos_of_nonpos_of_nonneg c s0.le).trans E0⟩
    · exact ⟨L0.trans (div_nonneg c s0.le), R1 (q := 1 / 40) (by push_cast; rw [abs_of_nonneg c]; linarith only [hy.2]) r2⟩

/-- One of the pieces contains `y`. -/
theorem cover {r : URow} (h : r.ok = true) {a w y : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2) (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1)
    (y0 : -(71 / 5) ≤ y) (y1 : y ≤ 1 / 50) : ∃ S ∈ r.P :: r.Ps, sg (!r.un) * y / √a ∈ Icc S.lo S.hi := by
  obtain ⟨r1, r2⟩ := rng h ha hw hi y ⟨by linarith only [y0], by linarith only [y1]⟩
  have hj : joins r.P r.Ps = true := by simp only [ok, Bool.and_eq_true] at h; exact h.1.1.1.1
  obtain ⟨Q, m, i, -⟩ := spl_mem hj r1 r2
  exact ⟨Q, m, i⟩

/-- **The row.** `up` is `!un`: `Q` for `λ = R`, `P` for `λ = R^4`. -/
theorem near {r : URow} (h : r.ok = true) (hP : ∀ S ∈ r.P :: r.Ps, S.ok r.un r.I r.C 39 = true) {a w y x : ℝ} (ha : 1 ≤ a) (hw : |w| ≤ 2)
    (hi : 1 / a = (r.I.am + r.I.ah * w) / r.I.q1) (y0 : -(71 / 5) ≤ y) (y1 : y ≤ 1 / 50) (hx : 0 < x) (hp : tl (!r.un) a x = ndtr y)
    {S : UP} (hS : S ∈ r.P :: r.Ps) (hη : sg (!r.un) * y / √a ∈ Icc S.lo S.hi) :
    |x - a * lamU r.un (S.R w (sg (!r.un) * y / √a))| ≤ 3 / 2 ^ 32 * x := by
  obtain ⟨un, I, C, P, Ps, j, B⟩ := r
  simp only at hP hi hp hS hη ⊢
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨hj, hB⟩, hc⟩, hb⟩, hR⟩ := h'
  have hZ := Z_mem ⟨un, I, C, P, Ps, j, B⟩
  set Z := URow.Z ⟨un, I, C, P, Ps, j, B⟩ with hZ'
  clear_value Z
  have a0 : 0 < a := by linarith only [ha]
  have i0 : 0 < 1 / a := by positivity
  have i1 : 1 / a ≤ 1 := (div_le_one a0).2 ha
  have s1 : 1 ≤ √a := Real.one_le_sqrt.2 ha
  have s0 : 0 < √a := by linarith only [s1]
  have b0 := Base.psi0 hB hw (by rw [← hi]; exact i0)
  rw [← hi] at b0
  have hB' := hB
  simp only [Base.ok, Bool.and_eq_true, decide_eq_true_eq] at hB'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hB'
  have q1 : (0 : ℝ) < I.q1 := by exact_mod_cast z4
  have ah0 : (0 : ℝ) < I.ah := by exact_mod_cast z5
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have p := joins_pos hj
  have pl : 0 < (lastP P Ps).q0 := lastP_pos hj
  -- `√I`
  have ss : (1 / √a) ^ 2 = 1 / a := by rw [div_pow, Real.sq_sqrt a0.le, one_pow]
  have sI : (1 / √a) ^ 2 ≤ (I.am + 2 * I.ah) / I.q1 := by
    rw [ss, hi]; refine div_le_div_of_nonneg_right ?_ q1.le
    have := mul_le_mul_of_nonneg_left w2 ah0.le; linarith only [this]
  have sig : |sg (!un)| = 1 := by cases un <;> simp [sg]
  have Zlo : Z.lo = 0 := by rw [UP.lo, z1]; push_cast; simp
  have zq : (0 : ℝ) < Z.q0 := by exact_mod_cast z3
  have Z0 : (0 : ℝ) ∈ Icc Z.lo Z.hi := ⟨Zlo.le, by rw [← Zlo]; exact (UP.lo_lt_hi z2 z3).le⟩
  set f := spl (fun P => P.R w) P Ps with hf
  set g := spl (fun P => P.R1 w) P Ps with hg
  have f00 : f 0 = Z.R w 0 ∧ g 0 = Z.R1 w 0 := spl_eq w hj hZ Z0
  rw [← f00.1, ← f00.2] at b0
  -- the range
  have rng : ∀ y ∈ Icc (-(33 / 2) : ℝ) (1 / 40), P.lo ≤ sg (!un) * y / √a ∧ sg (!un) * y / √a ≤ endOf P Ps :=
    URow.rng (r := ⟨un, I, C, P, Ps, j, B⟩) h ha hw hi
  have good : ∀ t, P.lo ≤ t → t ≤ endOf P Ps → ∃ e, UP.Good un C (1 / 2 ^ 39) (1 / a) t (f t) (g t) e := fun t h1 h2 => by
    obtain ⟨Q, m, i, H⟩ := spl_mem hj h1 h2
    refine ⟨Q.R2 w t, ?_⟩
    rw [hf, hg, H, H, hi]
    exact UP.good (hP Q m) hw i
  have hd : ∀ t, HasDerivAt (fun t => lamU un (f t)) (lamU1 un (f t) (g t)) t := fun t => hasDerivAt_lam (hasDerivAt_spl w hj t)
  have lam_pos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < lamU un u ∧ 0 < lamU1 un u v ∧ lamU1 un u v * u = (if un then 4 else 1) * v * lamU un u := fun {u v} hu hv => by
    cases un
    · simp only [lamU, lamU1, Bool.false_eq_true, ite_false]; exact ⟨hu, hv, by ring⟩
    · simp only [lamU, lamU1, ite_true]; exact ⟨by positivity, by positivity, by ring⟩
  have hη' := spl_eq w hj hS hη
  rw [← hη'.1, ← hf]
  refine core (L := fun t => lamU un (f t)) (L1 := fun t => lamU1 un (f t) (g t)) (β := C.b / 4) ha hd (fun y hy => ?_) ?_ ?_ y0 y1 hx hp
  · obtain ⟨r1, r2⟩ := rng y hy
    obtain ⟨e, G⟩ := good _ r1 r2
    have G0 := G.r0
    obtain ⟨l0, l1, l2⟩ := lam_pos G.r0 G.d0
    refine ⟨l0, l1, ?_, ?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ G0
      rw [l2]
      have := mul_le_mul_of_nonneg_right G.up l0.le
      linarith only [this]
    · refine le_of_mul_le_mul_right ?_ G0
      rw [mul_assoc, l2]
      have k1 := mul_le_mul_of_nonneg_right G.dn l0.le
      have k2 : (C.c : ℝ) ≤ 9 := by exact_mod_cast hc
      have k3 : 0 ≤ (if un then 4 else 1) * g (sg (!un) * y / √a) * lamU un (f (sg (!un) * y / √a)) := by
        have := G.d0; cases un <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; positivity)
      have k4 := mul_le_mul_of_nonneg_right k2 k3
      linarith only [k1, k4]
    · set t := sg (!un) * y / √a with ht
      have L0 : P.lo ≤ 0 := (lo_le_of_mem hj hZ).trans Zlo.le
      have E0 : 0 ≤ endOf P Ps := Z0.2.trans (hi_le_endOf hj hZ)
      have gz : gU (1 / a) 0 = 0 := by simp [gU]
      have gb : |gU (1 / a) t| ≤ 1221 / 8 := by
        rw [ht]; refine gU_le ha ?_
        rw [abs_mul, sig, one_mul, abs_le]; exact ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
      have k : |psiU (1 / a) t (lamU un (f t)) (lamU1 un (f t) (g t)) - psiU (1 / a) 0 (lamU un (f 0)) (lamU1 un (f 0) (g 0))| ≤ 1 / 2 ^ 39 * (1221 / 8) := by
        rcases le_total t 0 with c | c
        · have := psi_row hw hi i0 hj hP r1 c E0
          rw [abs_sub_comm, gz] at this
          refine this.trans ?_
          have := (abs_le.1 gb).1
          linarith only [this]
        · have := psi_row hw hi i0 hj hP L0 c r2
          rw [gz] at this
          refine this.trans ?_
          have := (abs_le.1 gb).2
          linarith only [this]
      have k2 := abs_add_le (psiU (1 / a) t (lamU un (f t)) (lamU1 un (f t) (g t)) - psiU (1 / a) 0 (lamU un (f 0)) (lamU1 un (f 0) (g 0)))
        (psiU (1 / a) 0 (lamU un (f 0)) (lamU1 un (f 0) (g 0)))
      rw [sub_add_cancel] at k2
      refine k2.trans ((add_le_add k b0).trans (by norm_num))
  · have k : (C.b : ℝ) ^ 2 * (I.am + 2 * I.ah) ≤ 36 * I.q1 := by exact_mod_cast hb
    have k2 : (C.b * (1 / √a)) ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left sI (by positivity)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ q1]; linarith only [k]
    have := (abs_le_of_sq_le_sq' k2 (by norm_num)).2
    calc _ = C.b * (1 / √a) / 4 := by ring
      _ ≤ _ := by linarith only [this]
  · have ev' : f 0 = rv (pat (-2) Z.Q) w / 2 ^ Z.k := by
      rw [f00.1, UP.R, rv_pat]
      have : Z.z 0 = -2 := by rw [← Zlo]; exact UP.z_lo z2 z3
      rw [this]; push_cast; rfl
    have K0 : (0 : ℝ) < 2 ^ Z.k := by positivity
    have w0 : 0 ≤ w + 2 := by linarith only [w1]
    cases un
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hR
      obtain ⟨⟨⟨-, hh⟩, e1⟩, e2⟩ := hR
      simp only [Bool.not_false, ite_true]
      -- `λ(0) ≥ 1 - I`
      have v0 : 1 - 1 / a ≤ f 0 := by
        have e1' : ((2 ^ Z.k * ((I.q1 : ℝ) - (I.am - 2 * I.ah)) : ℝ)) ≤ rat (-2) (pat (-2) Z.Q) * I.q1 := by exact_mod_cast e1
        have key : MonotoneOn (fun x => I.q1 * rv (pat (-2) Z.Q) x + 2 ^ Z.k * I.ah * x) (Icc (-2) 2) := by
          have D : ∀ x, HasDerivAt (fun x => I.q1 * rv (pat (-2) Z.Q) x + 2 ^ Z.k * I.ah * x) (I.q1 * rv (rder (pat (-2) Z.Q)) x + 2 ^ Z.k * I.ah) x := fun x =>
            (((hasDerivAt_rv _ x).const_mul _).add ((hasDerivAt_id x).const_mul _)).congr_deriv (by simp)
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (D x).continuousAt.continuousWithinAt)
            (fun x _ => (D x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
          rw [(D x).deriv]
          have := Ex.lo_le (w := 0) (z := x) (by norm_num) (abs_le.2 (interior_subset hx)) (Ex.add (Ex.mul (Ex.cst I.q1) (Ex.poly [rder (pat (-2) Z.Q)])) (Ex.cst (2 ^ Z.k * I.ah)))
          simp only [Ex.ev, ev, mul_zero, add_zero] at this
          push_cast at this
          exact le_trans (by exact_mod_cast e2) this
        have := key (show (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 by constructor <;> norm_num) (abs_le.1 hw) w1
        simp only at this
        rw [show rv (pat (-2) Z.Q) (-2) = (rat (-2) (pat (-2) Z.Q) : ℝ) by rw [← rv_rat]; push_cast; rfl] at this
        rw [ev', hi, le_div_iff₀ K0, ← sub_nonneg]
        have q1' := q1.ne'
        rw [show rv (pat (-2) Z.Q) w - (1 - (I.am + I.ah * w) / I.q1) * 2 ^ Z.k = (rv (pat (-2) Z.Q) w * I.q1 - (I.q1 - (I.am + I.ah * w)) * 2 ^ Z.k) / I.q1 by field_simp]
        exact div_nonneg (by linarith only [this, e1']) q1.le
      have E := (rng (-(33 / 2)) ⟨le_rfl, by norm_num⟩).2
      have e : sg (!false) * -(33 / 2) = 33 / 2 := by simp [sg]
      rw [e] at E
      have t0 : 0 ≤ 33 / 2 / √a := by positivity
      have L0 : P.lo ≤ 0 := (lo_le_of_mem hj hZ).trans Zlo.le
      have mv := (convex_Icc (0 : ℝ) (33 / 2 / √a)).mul_sub_le_image_sub_of_le_deriv (f := f) (C := 1 / 2)
        (fun u _ => (hasDerivAt_spl w hj u).continuousAt.continuousWithinAt) (fun u _ => (hasDerivAt_spl w hj u).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_) 0 (left_mem_Icc.2 t0) _ (right_mem_Icc.2 t0) t0
      · have k1 : 1 / a ≤ 1 / √a := by
          rw [← ss, sq]; exact mul_le_of_le_one_left (by positivity) ((div_le_one s0).2 s1)
        have k2 : 33 / 2 / √a = 33 / 2 * (1 / √a) := by ring
        have k3 : 0 < 1 / √a := by positivity
        simp only [lamU, Bool.false_eq_true, ite_false]
        rw [k2] at mv ⊢
        linarith only [mv, v0, k1, k3]
      · have hu := interior_subset hu
        rw [(hasDerivAt_spl w hj u).deriv]
        obtain ⟨Q, m, i, H⟩ := spl_mem hj (L0.trans hu.1) (hu.2.trans E)
        rw [H]
        have h2 := List.all_eq_true.1 hh Q m
        rw [UP.half, decide_eq_true_eq] at h2
        have hok := hP Q m
        simp only [UP.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
        have l := Ex.lo_le hw (UP.abs_z h1 h3 i) (Ex.poly (pmap rder Q.Q))
        have c1 : (0 : ℝ) < Q.th := by exact_mod_cast h1
        have c2 : (0 : ℝ) < Q.q0 := by exact_mod_cast h3
        have h2' : (Q.th * 2 ^ Q.k : ℝ) ≤ 2 * (Ex.poly (pmap rder Q.Q)).lo * Q.q0 := by exact_mod_cast h2
        have l' : ((Ex.poly (pmap rder Q.Q)).lo : ℝ) ≤ ev (pmap rder Q.Q) w (Q.z u) := l
        have k := mul_le_mul_of_nonneg_right l' c2.le
        have K1 : (0 : ℝ) < 2 ^ Q.k := by positivity
        rw [UP.R1, div_mul_div_comm, le_div_iff₀ (by positivity)]
        linarith only [k, h2']
    · simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at hR
      obtain ⟨⟨-, e1⟩, e2⟩ := hR
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have v0 : f 0 ≤ 1 := by
        have := row_mono (A := rsc (-1) (pat (-2) Z.Q)) (by rw [rder_rsc]; exact e2) hw
        rw [rv_rsc, rat_rsc] at this
        have e1' : (rat (-2) (pat (-2) Z.Q) : ℝ) ≤ 2 ^ Z.k := by exact_mod_cast e1
        rw [ev', div_le_one K0]; push_cast at this; linarith only [this, e1']
      have E := (rng (-(33 / 2)) ⟨le_rfl, by norm_num⟩).1
      have e : sg (!true) * -(33 / 2) = -(33 / 2) := by simp [sg]
      rw [e] at E
      have t0 : -(33 / 2) / √a < 0 := div_neg_of_neg_of_pos (by norm_num) s0
      have E0 : 0 ≤ endOf P Ps := Z0.2.trans (hi_le_endOf hj hZ)
      have mono : StrictMonoOn (fun t => lamU true (f t)) (Icc (-(33 / 2) / √a) 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u hu => ?_)
        rw [(hd u).deriv]
        have hu := interior_subset hu
        obtain ⟨_, G⟩ := good u (E.trans hu.1) (hu.2.trans E0)
        exact (lam_pos G.r0 G.d0).2.1
      have k := mono (left_mem_Icc.2 t0.le) (right_mem_Icc.2 t0.le) t0
      have f0 : 0 ≤ f 0 := by obtain ⟨_, G⟩ := good 0 (E.trans t0.le) E0; exact G.r0.le
      have k2 : lamU true (f 0) ≤ 1 := by simp only [lamU, ite_true]; exact pow_le_one₀ f0 v0
      exact k.trans_le k2

end URow

end Mathri.Special.GammaIncInv
