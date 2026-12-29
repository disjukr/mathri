/-
The two arms of the halvings of the binary64 `ellint_3`: four with a fifth where `z < 60σ` (`halfN`), and ten with the logarithm where
`1 - k² sin²φ < 0.05` (`halfH`). Both give the sum and the weight of the end (`ArmOk`).
-/
module

public import Mathri.Special.Ellint3.F64.Step
import Mathri.Special.Ellint3.F64.Zb
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `2^j`. -/
def wt (j : ℕ) : Binary64 := d64 (0x3ff0000000000000 + j * 2 ^ 52)

theorem wt_ok : ∀ {j : ℕ}, j ≤ 10 → Fin64 (wt j) ∧ val (wt j) = 2 ^ j := by
  have k : ∀ j ≤ 10, Mathri.F64.decodes (0x3ff0000000000000 + j * 2 ^ 52) ((2 : ℚ) ^ j) = true := by decide +kernel
  intro j hj
  have := of_decodes (k j hj)
  exact ⟨this.1, by unfold wt; rw [this.2]; push_cast; rfl⟩

variable {N m σ z κ kK C E k2 : ℝ} {n nN : ℕ} {K s2 : Pair} {v : HV}
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

/-- The state before the halvings. -/
def hs0 (v : HV) : HS := ⟨v, (d64 0, d64 0)⟩

theorem hs0_ok (h : HOk κ (9 / 8) N m σ 1 v) : StOk κ C n N m σ 0 (hs0 v) := by
  obtain ⟨f, z⟩ := zero_ok
  refine ⟨?_, wp_zero f f z z⟩
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  exact h

/-- The first step. -/
def hsF (b : Bool) (K : Pair) (v : HV) : HS :=
  let r := hRt b v.x v.y v.z v.p
  ⟨hMv r.1 v, tTay b r.2 (tE b K r.2)⟩

theorem hsF_ok (h : HOk κ (9 / 8) N m σ 1 v) (c : Cx κ kK n N m σ K) (b : Bool) (hE : |eZ N m σ 1| ≤ E) (E1 : E ≤ 1722 / 10000) (hC : cT κ kK E ≤ C) :
    StOk κ C n N m σ 1 (hsF b K v) := by
  have o : StOk κ C n N m σ 0 (hs0 v) := hs0_ok h
  have d := o.id c b (by omega)
  have hk := c.hk
  have hj := c.hj
  have k0 := c.k0
  have j0 := c.j0
  have n1 := c.n1
  norm_num at hk hj
  have E0 := (abs_nonneg _).trans hE
  have t := tTay_ok b (n1.2.trans (by norm_num)) d.hi d.I0 (by norm_num; linarith only [hk]) d.he (by positivity) (by norm_num; linarith only [hk, hj]) (hE.trans E1)
  refine ⟨d.hv, ?_⟩
  rw [show aSum N m σ 1 = 1 / dZ N m σ (zs m σ 0) * rcI (eZ N m σ (zs m σ 0)) by simp [aSum, aT]]
  refine t.mono (le_trans ?_ (hC.trans (by norm_num))) (by norm_num) (by omega)
  have a := mul_le_mul_of_nonneg_left hE (show 0 ≤ kK + 3 * κ + 2 ^ 26 by positivity)
  have b := mul_le_mul hE hE (abs_nonneg _) E0
  change _ + 36 / 100 * ((kK + 3 * κ + 2 ^ 26) * |eZ N m σ 1|) + 7 / 2 * 2 ^ 47 * (|eZ N m σ 1| * |eZ N m σ 1|) + _ ≤ _
  unfold cT
  generalize |eZ N m σ 1| = A at *
  norm_num at a ⊢
  linarith only [a, b, E1]

theorem aSum_nn (c : Cx κ kK n N m σ K) : ∀ i, 0 ≤ aSum N m σ i
  | 0 => le_rfl
  | i + 1 => add_nonneg (aSum_nn c i) (mul_nonneg (mul_nonneg (one_div_nonneg.2 (dZ_pos (zs_st c.st i) c.hN).le)
      (rcI_nn (abs_le.1 (eZ_abs (zs_st c.st i) c.hN)).1)) (by positivity))

/-- The normal arm, with the weight of the end. -/
def halfN (b : Bool) (W : L64Words) (K s2 : Pair) (v : HV) : HS × Binary64 :=
  let s := hsS b K (wt 3) (hsS b K (wt 2) (hsT b K (wt 1) (hsF b K v)))
  if s.v.z.1 < d64 0x404e000000000000 * s2.1 then (hsL b W K (wt 4) s, wt 5) else (s, wt 4)

/-- The hard one. -/
def halfH (b : Bool) (W : L64Words) (K : Pair) (v : HV) : HS :=
  let f := fun j s => hsL b W K (wt j) s
  f 9 (f 8 (f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 (hs0 v))))))))))

/-- What an arm gives after `i` steps: the end is at most the part `sh` of the sum. -/
structure ArmOk (κ C sh : ℝ) (n : ℕ) (N m σ : ℝ) (i : ℕ) (s : HS) : Prop where
  o : StOk κ C n N m σ i s
  z : 59 * σ ≤ zs m σ i
  S0 : 0 ≤ aSum N m σ i
  sh : 341 / 1000 * (2 ^ i / (zs m σ i * √(zs m σ i))) ≤ sh * (2 * aSum N m σ i)

/-- The sign of `e`. -/
theorem eZ_np (h : StZ m σ z) (hN : N < 1) (n0 : 0 ≤ N) (nm : N ≤ m) : eZ N m σ z ≤ 0 := by
  have := h.s0
  have d := (one_div_pos.2 (dZ_pos h hN)).le
  have a := mul_nonneg (mul_nonneg n0 (sub_nonneg.2 hN.le)) (sub_nonneg.2 nm)
  have := mul_nonneg (mul_nonneg a (by positivity : 0 ≤ σ * σ * σ)) (mul_nonneg d d)
  unfold eZ
  linarith only [this]

theorem eZ_nn (h : StZ m σ z) (hN : N < 1) (hc : N ≤ 0 ∨ m ≤ N) : 0 ≤ eZ N m σ z := by
  have := h.s0
  have d := (one_div_pos.2 (dZ_pos h hN)).le
  have a : 0 ≤ N * (1 - N) * (N - m) := by
    rcases hc with g | g
    · have := mul_nonneg (mul_nonneg (neg_nonneg.2 g) (sub_nonneg.2 hN.le)) (by linarith only [g, h.m0] : 0 ≤ m - N)
      linarith only [this]
    · exact mul_nonneg (mul_nonneg (h.m0.trans g) (sub_nonneg.2 hN.le)) (sub_nonneg.2 g)
  exact mul_nonneg (mul_nonneg a (by positivity)) (mul_nonneg d d)

theorem halfN_ok (h : HOk κ (9 / 8) N m σ 1 v) (c : Cx κ kK n N m σ K) (hK : KT kK (9 / 8) 289 K (N * (1 - N) * (N - m) * (σ * σ * σ)) ∧ n = 60)
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (b : Bool) (s0 : 0 < σ) (hs2 : Wp k2 (9 / 8) nN s2 σ) (hk2 : k2 ≤ 2 ^ 46)
    (hq : 499 / 10000 ≤ 1 - m * σ) (hE : |eZ N m σ 1| ≤ E) (E1 : E ≤ 1722 / 10000) (hR : 0 ≤ N ∧ N ≤ m ∨ E ≤ 1255 / 10000)
    (hC : cT κ kK E ≤ C) (hC' : cS κ ≤ C) (C1 : C ≤ 2 ^ 46) :
    ∃ i, (i = 4 ∨ i = 5) ∧ (halfN b W K s2 v).2 = wt i ∧ ArmOk κ C (1 / 32) n N m σ i (halfN b W K s2 v).1 := by
  have st := c.st
  have s1 : σ ≤ 1 := st.x
  have S := aSum_nn c
  have z2 := z_ge2 st hq
  have z3 := z_ge3 st hq
  have z4 := z_ge4 st hq
  have e : ∀ {j}, 257 / 100 ≤ zs m σ j → |eZ N m σ (zs m σ j)| ≤ 1 / 100 := fun {j} hz => e2_le (zs_st st j) s1 c.hN c.N1 hz
  have w := fun j (hj : j ≤ 10) => wt_ok hj
  have o1 := hsF_ok h c b hE E1 hC
  have o2 := hsT_ok o1 c b (by omega) (w 1 (by omega)).1 (w 1 (by omega)).2 ((c.e_le 1).trans hE) E1 hC C1 (S 1)
  have o3 := hsS_ok o2 c hK b (by omega) (w 2 (by omega)).1 (w 2 (by omega)).2 (e z2) hC' C1 (S 2)
  have o4 := hsS_ok o3 c hK b (by omega) (w 3 (by omega)).1 (w 3 (by omega)).2 (e (le_trans (by norm_num) z3)) hC' C1 (S 3)
  have R : ∀ j, 954 / 1000 ≤ rcI (eZ N m σ (zs m σ j)) := fun j =>
    rcI_ge (((c.e_le j).trans hE).trans E1) (hR.imp (fun q => eZ_np (zs_st st j) c.hN q.1 q.2) fun q => ((c.e_le j).trans hE).trans q)
  have arm : ∀ {i s}, StOk κ C n N m σ (i + 4) s → 599 / 10 * σ ≤ zs m σ (i + 4) → ArmOk κ C (1 / 32) n N m σ (i + 4) s := fun {i s} o hz =>
    ⟨o, by linarith only [hz, s0], S _, share_ok st c.hN c.N1 hz (fun j _ => R j) (S i)⟩
  unfold halfN
  extract_lets s
  split
  · have o5 := (hsL_ok (E := E) o4 c b hI (by omega) (w 4 (by omega)).1 (w 4 (by omega)).2 (fun _ => (c.e_le 4).trans hE) E1 hC (fun q => by
      have := (abs_le.1 (e (j := 4) (le_trans (by norm_num) z4))).1
      exact absurd q (not_lt.2 (by linarith only [this]))) C1 (S 4)).1
    exact ⟨5, .inr rfl, rfl, arm (i := 1) o5 (by have := z_ge5 st hq; linarith only [this, s1])⟩
  · next hn =>
    refine ⟨4, .inl rfl, rfl, arm (i := 0) o4 ?_⟩
    obtain ⟨f60, v60⟩ : Fin64 (d64 0x404e000000000000) ∧ val (d64 0x404e000000000000) = 60 := by
      have := of_decodes (w := 0x404e000000000000) (q := 60) (by decide +kernel); push_cast at this; exact this
    have a := abs_le.1 (hs2.head' (hk2.trans (by norm_num)) (by norm_num))
    rw [abs_of_pos s0] at a
    have q : |val (d64 0x404e000000000000) * val s2.1| ≤ 61 := by
      rw [v60, abs_le]; constructor <;> linarith only [a.1, a.2, s0, s1]
    obtain ⟨f, -, r⟩ := op_mul f60 hs2.fh (q.trans (by norm_num))
    have hk := c.hk
    have o4h := o4.h.hz
    have zp := (zs_st st 4).z0
    have b1 := abs_le.1 (o4h.head' (by push_cast; norm_num at hk ⊢; linarith only [hk]) (by push_cast; norm_num))
    rw [abs_of_pos zp] at b1
    have lt := not_lt.1 (mt (lt_iff o4h.fh f).2 hn)
    have r' := abs_le.1 r
    have q0 : |val (d64 0x404e000000000000) * val s2.1| ≤ 61 * σ := by
      rw [v60, abs_le]; constructor <;> linarith only [a.1, a.2, s0]
    rw [v60] at r' q0
    change 599 / 10 * σ ≤ zs m σ 4
    linarith only [b1.2, lt, r'.1, q0, a.1, s0, z4, s1, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90)]

theorem halfH_ok (h : HOk κ (9 / 8) N m σ 1 v) (c : Cx κ kK n N m σ K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (b : Bool)
    (hx : 1 / 2 ^ 124 ≤ 1 - σ) (hE : 0 ≤ N ∧ N ≤ m ∨ (N ≤ 0 ∨ m ≤ N) ∧ |eZ N m σ 1| ≤ 172 / 1000)
    (hC : cT κ kK (1721 / 10000) ≤ C) (hL : 0 < N ∧ N < m → cL κ kK ≤ C) (C1 : C ≤ 2 ^ 46) : ArmOk κ C (1 / 100) n N m σ 10 (halfH b W K v) := by
  have st := c.st
  have s1 : σ ≤ 1 := st.x
  have S := aSum_nn c
  have z10 := (z_ge10 st hx).2
  have step : ∀ {j s}, j ≤ 9 → StOk κ C n N m σ j s → StOk κ C n N m σ (j + 1) (hsL b W K (wt j) s) := fun {j s} hj o => by
    have w := wt_ok (j := j) (by omega)
    have ej := c.e_le j
    refine (hsL_ok (E := 1721 / 10000) o c b hI hj w.1 w.2 (fun q => ?_) (by norm_num) hC (fun q => ?_) C1 (S j)).1
    · rcases hE with g | g
      · have := eZ_np (zs_st st j) c.hN g.1 g.2
        rw [abs_le]; constructor <;> linarith only [this, q]
      · exact (ej.trans g.2).trans (by norm_num)
    · have key : ¬ (N ≤ 0 ∨ m ≤ N) := fun g => by linarith only [q, eZ_nn (zs_st st j) c.hN g]
      exact hL ⟨by_contra fun g => key (.inl (not_lt.1 g)), by_contra fun g => key (.inr (not_lt.1 g))⟩
  have o := step le_rfl (step (by omega) (step (by omega) (step (by omega) (step (by omega) (step (by omega) (step (by omega) (step (by omega) (step (by omega)
    (step (by omega) (hs0_ok (C := C) (n := n) h))))))))))
  refine ⟨o, by linarith only [z10, s1], S 10, share_far (i := 6) st c.hN c.N1 (by change _ ≤ zs m σ 10; linarith only [z10, s1]) (fun j _ => ?_) (S 6)⟩
  rcases hE with g | g
  · have a := eZ_np (zs_st st j) c.hN g.1 g.2
    have q := eZ_one (N := N) (zs_st st j) c.hN
    have d := one_div_pos.2 (dZ_pos (N := N) (zs_st st j) c.hN)
    have p0 := (zs_st st j).p c.hN
    have p1 := (zs_st st (j + 1)).p c.hN
    have r0 := Real.sqrt_pos.2 p0
    have := mul_pos (mul_pos (mul_pos two_pos r0) p1) d
    change 1 + _ = 2 * √(zs m σ j - N * σ) * (zs m σ (j + 1) - N * σ) * _ at q
    linarith only [rcI_one (by linarith only [q, this]) a]
  · linarith only [(rcI_size (((c.e_le j).trans g.2).trans (by norm_num))).1]

end Mathri.Special.Ellint3.F64
