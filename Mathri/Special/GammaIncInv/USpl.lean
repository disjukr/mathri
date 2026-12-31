/-
The pieces of `UCell.lean` in a row, joined with their slopes (`UP.join`): one differentiable function on the whole line (`spl`).
-/
module

public import Mathri.Special.GammaIncInv.UCell
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Set

/-- The function that is `f P` on the piece `P`, the first and the last continued. -/
noncomputable def spl (f : UP → ℝ → ℝ) : UP → List UP → ℝ → ℝ
  | P, [], t => f P t
  | P, Q :: Ps, t => if t ≤ P.hi then f P t else spl f Q Ps t

def joins : UP → List UP → Bool
  | P, [] => decide (0 < P.th) && decide (0 < P.q0)
  | P, Q :: Ps => decide (0 < P.th) && decide (0 < P.q0) && P.join Q && joins Q Ps

/-- The end of the last piece. -/
noncomputable def endOf : UP → List UP → ℝ
  | P, [] => P.hi
  | _, Q :: Ps => endOf Q Ps

theorem ev_at (c k : Int) (w z : ℝ) : ∀ p : Poly, ev (pmap (fun r => [c * rat k r]) p) w z = c * ev p w k
  | [] => by simp [pmap, ev]
  | r :: p => by
    simp only [pmap, ev, rv, ev_at c k w z p, rv_rat]; push_cast; ring

theorem ev_at_der (c k : Int) (w z : ℝ) : ∀ p : Poly, ev (pmap (fun r => [c * rat k (rder r)]) p) w z = c * ev (pmap rder p) w k
  | [] => by simp [pmap, ev]
  | r :: p => by
    simp only [pmap, ev, rv, ev_at_der c k w z p, rv_rat]; push_cast; ring

namespace UP

theorem lo_lt_hi {P : UP} (h : 0 < P.th) (hq : 0 < P.q0) : P.lo < P.hi := by
  have h0' : (0 : ℝ) < P.th := by exact_mod_cast h
  have hq' : (0 : ℝ) < P.q0 := by exact_mod_cast hq
  exact div_lt_div_of_pos_right (by linarith only [h0']) hq'

theorem z_hi {P : UP} (h : 0 < P.th) (hq : 0 < P.q0) : P.z P.hi = 2 := by
  have h0' : (P.th : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hq' : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [z, hi]; field_simp; ring

theorem z_lo {P : UP} (h : 0 < P.th) (hq : 0 < P.q0) : P.z P.lo = -2 := by
  have h0' : (P.th : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hq' : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [z, lo]; field_simp; ring

theorem of_join {P Q : UP} (h : P.join Q = true) (h1 : 0 < P.th) (h2 : 0 < P.q0) (h3 : 0 < Q.th) (h4 : 0 < Q.q0) (w : ℝ) :
    P.hi = Q.lo ∧ P.R w P.hi = Q.R w P.hi ∧ P.R1 w P.hi = Q.R1 w P.hi := by
  simp only [join, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  have p1 : (P.th : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have p2 : (P.q0 : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have p3 : (Q.th : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
  have p4 : (Q.q0 : ℝ) ≠ 0 := by exact_mod_cast h4.ne'
  have e : P.hi = Q.lo := by
    have : ((P.tm + 2 * P.th) * Q.q0 : ℝ) = (Q.tm - 2 * Q.th) * P.q0 := by exact_mod_cast k2
    rw [hi, lo, div_eq_div_iff p2 p4, this]
  refine ⟨e, ?_, ?_⟩
  · have a := congrArg (fun p => ev p w 0) k3
    have b := ev_at 1 2 w 0 P.Q
    have c := ev_at 1 (-2) w 0 Q.Q
    simp only [one_mul] at b c
    simp only [b, c] at a
    push_cast at a
    rw [one_mul, one_mul] at a
    rw [R, z_hi h1 h2, e, R, z_lo h3 h4, a, k1]
  · have a := congrArg (fun p => ev p w 0) k4
    simp only [ev_at_der] at a
    push_cast at a
    rw [R1, z_hi h1 h2, e, R1, z_lo h3 h4, ← k1]
    have K0 : (2 : ℝ) ^ P.k ≠ 0 := by positivity
    field_simp
    linarith only [a]

end UP

theorem joins_pos : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → 0 < P.th ∧ 0 < P.q0
  | P, [], h => by simpa [joins] using h
  | P, Q :: Ps, h => by
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1

/-- The function at a point: a piece that holds it. -/
theorem spl_mem : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → ∀ {t : ℝ}, P.lo ≤ t → t ≤ endOf P Ps →
    ∃ Q ∈ P :: Ps, t ∈ Icc Q.lo Q.hi ∧ ∀ f, spl f P Ps t = f Q t
  | P, [], _, t, h1, h2 => ⟨P, by simp, ⟨h1, h2⟩, fun _ => rfl⟩
  | P, Q :: Ps, h, t, h1, h2 => by
    have p := joins_pos h
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases c : t ≤ P.hi
    · exact ⟨P, by simp, ⟨h1, c⟩, fun f => by simp only [spl, ite_eq_left c]⟩
    · have q := joins_pos h.2
      have e := (UP.of_join h.1.2 p.1 p.2 q.1 q.2 0).1
      obtain ⟨S, m, i, H⟩ := spl_mem h.2 (t := t) (by rw [← e]; exact (not_le.1 c).le) h2
      exact ⟨S, List.mem_cons_of_mem _ m, i, fun f => by simp only [spl, ite_eq_right c, H]⟩

theorem lo_le_of_mem : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → ∀ {S : UP}, S ∈ P :: Ps → P.lo ≤ S.lo
  | P, [], _, S, m => by rw [List.mem_singleton.1 m]
  | P, Q :: Ps, h, S, m => by
    have p := joins_pos h
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact le_rfl
    · have q := joins_pos h.2
      have e := (UP.of_join h.1.2 p.1 p.2 q.1 q.2 0).1
      exact ((UP.lo_lt_hi p.1 p.2).le.trans_eq e).trans (lo_le_of_mem h.2 m)

/-- On a piece it is that piece's polynomial. -/
theorem spl_eq (w : ℝ) : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → ∀ {S : UP}, S ∈ P :: Ps → ∀ {t : ℝ}, t ∈ Icc S.lo S.hi →
    spl (fun P => P.R w) P Ps t = S.R w t ∧ spl (fun P => P.R1 w) P Ps t = S.R1 w t
  | P, [], _, S, m, t, _ => by rw [List.mem_singleton.1 m]; exact ⟨rfl, rfl⟩
  | P, Q :: Ps, h, S, m, t, i => by
    have p := joins_pos h
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    have q := joins_pos h.2
    obtain ⟨e, e1, e2⟩ := UP.of_join h.1.2 p.1 p.2 q.1 q.2 w
    rcases List.mem_cons.1 m with rfl | m
    · simp only [spl, ite_eq_left i.2, and_self]
    · by_cases c : t ≤ P.hi
      · have ht : t = P.hi := le_antisymm c (e.le.trans ((lo_le_of_mem h.2 m).trans i.1))
        have H := spl_eq w h.2 m i
        have H' := spl_eq w h.2 (S := Q) (by simp) (t := t) ⟨by rw [ht, e], by rw [ht, e]; exact (UP.lo_lt_hi q.1 q.2).le⟩
        simp only [spl, ite_eq_left c]
        rw [← H.1, ← H.2, H'.1, H'.2, ht]
        exact ⟨e1, e2⟩
      · simp only [spl, ite_eq_right c]
        exact spl_eq w h.2 m i

theorem hasDerivAt_glue {f g : ℝ → ℝ} {c d : ℝ} (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) (e : f c = g c) :
    HasDerivAt (fun t => if t ≤ c then f t else g t) d c := by
  have h1 : HasDerivWithinAt (fun t => if t ≤ c then f t else g t) d (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun t ht => ite_eq_left ht) (ite_eq_left le_rfl)
  have h2 : HasDerivWithinAt (fun t => if t ≤ c then f t else g t) d (Ici c) c :=
    hg.hasDerivWithinAt.congr (fun t ht => by
      rcases (mem_Ici.1 ht).eq_or_lt with h | h
      · subst h; simp [e]
      · exact ite_eq_right (not_le.2 h)) (by simp [e])
  have := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

theorem hasDerivAt_spl (w : ℝ) : ∀ {P : UP} {Ps : List UP}, joins P Ps = true → ∀ t : ℝ,
    HasDerivAt (spl (fun P => P.R w) P Ps) (spl (fun P => P.R1 w) P Ps t) t
  | P, [], _, t => P.hasDerivAt_R w t
  | P, Q :: Ps, h, t => by
    have p := joins_pos h
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    have q := joins_pos h.2
    obtain ⟨e, e1, e2⟩ := UP.of_join h.1.2 p.1 p.2 q.1 q.2 w
    have ih := hasDerivAt_spl w h.2 t
    have k : spl (fun P => P.R w) P (Q :: Ps) = fun t => if t ≤ P.hi then P.R w t else spl (fun P => P.R w) Q Ps t := by
      funext t; simp only [spl]
    rcases lt_trichotomy t P.hi with c | c | c
    · simp only [spl, ite_eq_left c.le]
      refine (P.hasDerivAt_R w t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds c] with s hs
      simp only [ite_eq_left (le_of_lt (mem_Iio.1 hs))]
    · have H := spl_eq w h.2 (S := Q) (by simp) (t := t) ⟨by rw [c, e], by rw [c, e]; exact (UP.lo_lt_hi q.1 q.2).le⟩
      rw [k]
      simp only [spl, ite_eq_left c.le]
      subst c
      rw [H.2, ← e2] at ih
      exact hasDerivAt_glue (P.hasDerivAt_R w _) ih (by rw [H.1, e1])
    · simp only [spl, ite_eq_right (not_le.2 c)]
      refine ih.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds c] with s hs
      simp only [ite_eq_right (not_le.2 (mem_Ioi.1 hs))]

/-- A bound of the change of `F` on every piece adds up. -/
theorem spl_sum {F G : ℝ → ℝ} : ∀ {P : UP} {Ps : List UP}, joins P Ps = true →
    (∀ S ∈ P :: Ps, ∀ s t : ℝ, S.lo ≤ s → s ≤ t → t ≤ S.hi → |F t - F s| ≤ G t - G s) →
    ∀ s t : ℝ, P.lo ≤ s → s ≤ t → t ≤ endOf P Ps → |F t - F s| ≤ G t - G s
  | P, [], _, H, s, t, h1, h2, h3 => H P (by simp) s t h1 h2 h3
  | P, Q :: Ps, h, H, s, t, h1, h2, h3 => by
    have p := joins_pos h
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq] at h
    have q := joins_pos h.2
    have e := (UP.of_join h.1.2 p.1 p.2 q.1 q.2 0).1
    have ih := spl_sum h.2 (fun S m => H S (List.mem_cons_of_mem _ m))
    by_cases c : t ≤ P.hi
    · exact H P (by simp) s t h1 h2 c
    · have c := (not_le.1 c).le
      by_cases c' : s ≤ P.hi
      · have k1 := H P (by simp) s P.hi h1 c' le_rfl
        have k2 := ih P.hi t e.ge c h3
        have := abs_add_le (F t - F P.hi) (F P.hi - F s)
        rw [sub_add_sub_cancel] at this
        linarith only [this, k1, k2]
      · exact ih s t (e.ge.trans (not_le.1 c').le) h2 h3

end Mathri.Special.GammaIncInv
