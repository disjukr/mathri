/-
`jyV` rounded, for all binary32 `v` with `|v| ≤ 2^24` and `x > 0` (`jy_ok`): the regions, and the order `v = ±a`.
-/
module

public import Mathri.Special.BesselJV.F32.Dom
public import Mathri.Special.BesselJV.F32.Main
public import Mathri.Special.BesselJV.Order
public import Mathri.Promise.Cond
import Mathri.Special.BesselJV.F32.Comb
import Mathri.Special.BesselJV.F32.Rnd
import Mathri.Special.BesselJV.F32.OscPart
import Mathri.Special.BesselJV.F32.ExpPart
import Mathri.Special.BesselJV.F32.TrnPart
import Mathri.Special.BesselJV.F32.SmallLowPart

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem zz : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩
private theorem six : Fin64 (f64w 0x4018000000000000) ∧ val (f64w 0x4018000000000000) = 6 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4018000000000000) (q := 6) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

private theorem nd_ok (nb al : Bool) (e : Binary64) : ndF al nb e = e ∨ al = false ∧ nb = false ∧ Fin64 (ndF al nb e) ∧ val (ndF al nb e) = 0 := by
  cases al <;> cases nb <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl, zz⟩

variable {a x : Binary64}

/-- **Outside the oscillating region.** -/
private theorem pr_ok (fma y nb : Bool) (h : Aj a x) (t : tsO (s2F x a) (a * a) = false) : ∃ J Y : Binary64, PartOK (val a) (val x) J Y ∧
    let p := prV fma y nb a x (s2F x a) (a * a)
    (p.1 = J ∨ y = true ∧ nb = false ∧ Fin64 p.1 ∧ val p.1 = 0) ∧ (p.2.1 = Y ∨ y = false ∧ nb = false ∧ Fin64 p.2.1 ∧ val p.2.1 = 0) := by
  obtain ⟨fd, ed, -⟩ := d_ok h
  obtain ⟨fm, em⟩ := m_ok h
  have Yo := fun e => nd_ok nb y e
  have Jo : ∀ e, ndF (!y) nb e = e ∨ y = true ∧ nb = false ∧ Fin64 (ndF (!y) nb e) ∧ val (ndF (!y) nb e) = 0 := fun e => by
    have := nd_ok nb (!y) e; rwa [Bool.not_eq_false'] at this
  unfold prV
  by_cases c : a < f64w 0x4018000000000000
  · rw [ite_eq_left c]
    rw [lt_iff h.fa six.1, six.2] at c
    obtain ⟨fy, vy⟩ := h.sy
    exact ⟨_, _, sm_all fma h.fa h.fx h.a0 c h.gr h.x0 fy vy (tsO_small h c t), .inl rfl, Yo _⟩
  · rw [ite_eq_right c]
    rw [lt_iff h.fa six.1, six.2, not_lt] at c
    by_cases e : tsE (s2F x a) (a * a) = true
    · rw [ite_eq_left e]
      obtain ⟨xa, g⟩ := tsE_tt h e
      exact ⟨_, _, ep_ok fma h.fa h.fx fd fm c h.a1 h.x0 xa ed em g, Jo _, Yo _⟩
    · rw [ite_eq_right e]
      refine ⟨_, _, tr_ok fma h.fa fd c h.a1 h.xp (Re.mono (e := 304 / 100 / 2 ^ 53) ed (by norm_num)) (h.gap c) (tsE_ff h (by simpa using e)) (tsO_ff h t), Jo _, Yo _⟩

private theorem jy_tt (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) (uv ux : BitVec 32) (v : Binary64) (t : tsO (s2F x a) (a * a) = true) :
    jyV fma HI MID y uv ux v a x = osV fma HI MID y (ngF uv a) v a x (s2F x a) (a * a) ux := ite_eq_left t
private theorem jy_ff (fma : Bool) (HI MID : List (BitVec 64)) (y : Bool) (uv ux : BitVec 32) (v : Binary64) (t : ¬ tsO (s2F x a) (a * a) = true) :
    jyV fma HI MID y uv ux v a x = rfF fma y (ngF uv a) (prV fma y (fcF (ngF uv a)) a x (s2F x a) (a * a)).1 (prV fma y (fcF (ngF uv a)) a x (s2F x a) (a * a)).2.1 :=
  ite_eq_right t

private theorem ng_ok (h : Aj a x) {v : Binary64} {uv : BitVec 32} (hu : uv.toNat < 2 ^ 31 ∧ val v = val a ∨ 2 ^ 31 ≤ uv.toNat ∧ val v = -val a) :
    Fin64 (ngF uv a) ∧ (val (ngF uv a) = 0 ∧ val v = val a ∨ val (ngF uv a) = val a ∧ val v = -val a) := by
  unfold ngF
  rw [show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  rcases hu with ⟨c, e⟩ | ⟨c, e⟩
  · rw [ite_eq_left c]; exact ⟨zz.1, .inl ⟨zz.2, e⟩⟩
  · rw [ite_eq_right (not_lt.2 c)]; exact ⟨h.fa, .inr ⟨rfl, e⟩⟩

variable (fma y : Bool) (h : Aj a x) {v : Binary64} {uv : BitVec 32} (fv : Fin64 v)
    (hu : uv.toNat < 2 ^ 31 ∧ val v = val a ∨ 2 ^ 31 ≤ uv.toNat ∧ val v = -val a) {z : Binary32} (fz : F32.Fin32 z) (vz : |F32.val z| = val x)
include h hu

include fv fz vz in
private theorem jy_os (t : tsO (s2F x a) (a * a) = true) {w : Binary64}
    (hw : w = osV fma (Mathri.Sin.phHI Mathri.Real.piLo 129) (Mathri.Sin.phMID Mathri.Real.piLo 129) y (ngF uv a) v a x (s2F x a) (a * a) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z))) :
    Fin64 w ∧ F32.CondClose (rndF w) (fV y (val v) (val x)) |val x * deriv (fV y (val v)) (val x)| 0 := by
  obtain ⟨fb, hb⟩ := ng_ok h hu
  obtain ⟨e1, e2⟩ := ord_of y h.a0 h.xp hb rfl rfl
  rw [e1, e2]
  obtain ⟨fd, ed, -⟩ := d_ok h
  obtain ⟨fm, em⟩ := m_ok h
  obtain ⟨S1, S2⟩ := tsO_tt h t
  obtain ⟨f, e⟩ := os_ok fma y fd fm h.fa fb fv hb ed em h.na h.a1 h.fx h.xp h.x1 fz vz S1 S2
    (c := if y then Real.sin (Real.pi * val (ngF uv a)) else Real.cos (Real.pi * val (ngF uv a)))
    (s := if y then -Real.cos (Real.pi * val (ngF uv a)) else Real.sin (Real.pi * val (ngF uv a)))
    (by cases y <;> simp [Real.cos_sub_pi_div_two]) (by cases y <;> simp [Real.sin_sub_pi_div_two])
  rw [← hw] at f e
  refine ⟨f, rnd_al f (abs_nonneg _) (e.trans ?_)⟩
  rw [CV, aL, aL, abs_abs]
  exact mul_le_mul_of_nonneg_right (by norm_num) (aL_nonneg _ _)

private theorem jy_rf (t : ¬ tsO (s2F x a) (a * a) = true) {w : Binary64}
    (hw : w = rfF fma y (ngF uv a) (prV fma y (fcF (ngF uv a)) a x (s2F x a) (a * a)).1 (prV fma y (fcF (ngF uv a)) a x (s2F x a) (a * a)).2.1) :
    Fin64 w ∧ F32.CondClose (rndF w) (fV y (val v) (val x)) |val x * deriv (fV y (val v)) (val x)| 0 := by
  obtain ⟨fb, hb⟩ := ng_ok h hu
  obtain ⟨e1, e2⟩ := ord_of y h.a0 h.xp hb rfl rfl
  rw [e1, e2, hw]
  obtain ⟨J, Y, P, hJ, hY⟩ := pr_ok fma y (fcF (ngF uv a)) h (by simpa using t)
  have g : F32.OnGrid (val (ngF uv a)) := by
    rcases hb with ⟨b, -⟩ | ⟨b, -⟩ <;> rw [b]
    · exact ⟨0, 0, by simp, by norm_num, by norm_num⟩
    · exact h.ga
  refine rf_ok fma y fb (hb.imp And.left And.left) h.a0 h.a1 (g149 g) (fun a1 => ?_) P hJ hY rfl rfl
  rcases hb with ⟨b, -⟩ | ⟨b, -⟩
  · exact ⟨0, by rw [b]; simp⟩
  · exact g23 g (by rw [b]; exact a1)

include fv fz vz in
/-- **`jyV`**, rounded. -/
theorem jy_ok {w : Binary64}
    (hw : w = jyV fma (Mathri.Sin.phHI Mathri.Real.piLo 129) (Mathri.Sin.phMID Mathri.Real.piLo 129) y uv (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) v a x) :
    Fin64 w ∧ F32.CondClose (rndF w) (fV y (val v) (val x)) |val x * deriv (fV y (val v)) (val x)| 0 := by
  by_cases t : tsO (s2F x a) (a * a) = true
  · exact jy_os fma y h fv hu fz vz t (hw.trans (jy_tt _ _ _ _ _ _ _ t))
  · exact jy_rf fma y h hu t (hw.trans (jy_ff _ _ _ _ _ _ _ t))

end Mathri.Special.BesselJV.F32
