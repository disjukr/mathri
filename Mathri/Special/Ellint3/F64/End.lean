/-
The end of the binary64 `ellint_3`'s halvings: with `W = x + y + z + 2p` and `S = aSum i` after `i` of them,

    `X(N, φ) = N sin³φ·(2S + 2ⁱ·5√5/(W√W)·J)`,

`J` the integral of `Mathri.Real.X_end` (`X_rest`); `hEnd` computes the bracket (`hEnd_ok`).
-/
module

public import Mathri.Special.Ellint3.F64.Step
public import Mathri.Special.Ellint3.F64.EndF
public import Mathri.Special.Ellint3.F64.EndE
import Mathri.Special.Ellint3.F64.EndS
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats Mathri.Real Mathri.Real.EllSer

set_option exponentiation.threshold 2000

variable {N m σ : ℝ}

/-- `X` after `i` halvings. -/
theorem X_rest (h : StZ m σ 1) (s0 : 0 < σ) (hN : N < 1) (hNm : N ^ 2 ≤ m) (i : ℕ) (hz : 59 * σ ≤ zs m σ i) {W : ℝ}
    (hW : W = 5 * zs m σ i - (1 + m + 2 * N) * σ) :
    ∃ J, incX N m (Real.arcsin √σ) = N * (σ * √σ) * (2 * aSum N m σ i + 2 ^ i * (5 * √5 / 3) / (W * √W) * (1 + (3 * J - 1))) ∧ 290 * σ ≤ W ∧
      |J - itM [eE2 N m ((1 + m + 2 * N) / 5) * (5 * (σ / W)) ^ 2, eE3 N m ((1 + m + 2 * N) / 5) * (5 * (σ / W)) ^ 3,
        eE4 N m ((1 + m + 2 * N) / 5) * (5 * (σ / W)) ^ 4, eE5 N m ((1 + m + 2 * N) / 5) * (5 * (σ / W)) ^ 5] 2 serQ| ≤ 1 / 2 ^ 56 ∧
      |3 * J - 1| ≤ 1 / 2 ^ 12 := by
  have z := zs_st h i
  have m1 := h.m1
  have m0 := h.m0
  have W1 : 290 * σ ≤ W := by
    have : (1 + m + 2 * N) * σ ≤ 4 * σ := mul_le_mul_of_nonneg_right (by linarith only [m1, hN]) s0.le
    rw [hW]; linarith only [this, hz, s0]
  have W0 : 0 < W := by linarith only [W1, s0]
  have T0 : 0 ≤ σ / W := by positivity
  have T1 : 5 * (σ / W) ≤ 1 / 58 := by
    rw [← mul_div_assoc, div_le_div_iff₀ W0 (by norm_num)]; linarith only [W1]
  have T : 5 * (σ / W) = σ / (zs m σ i - (1 + m + 2 * N) / 5 * σ) := by
    rw [show W = 5 * (zs m σ i - (1 + m + 2 * N) / 5 * σ) by rw [hW]; ring] at W0 ⊢
    have : 0 < zs m σ i - (1 + m + 2 * N) / 5 * σ := by linarith only [W0]
    field_simp
  have c1 := incX_chain h hN i
  rw [sumX_eq h hN, X_end z (by linarith only [hz, s0]) hN hNm rfl T] at c1
  have L := serQ_le hN.le hNm m1 rfl (by positivity) T1
  have rs := Real.sq_sqrt s0.le
  have rW := Real.sqrt_pos.2 W0
  have k : 5 * (σ / W) * √(5 * (σ / W)) = σ * √σ * ((5 * √5) / (W * √W)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div s0.le]; field_simp
  have e := serQ_err L
  have g := serQ_sz L
  generalize (∫ w in (0 : ℝ)..1, w ^ 2 * _) = J at c1 e
  refine ⟨J, ?_, W1, e.trans (by norm_num), ?_⟩
  · rw [c1, k]; ring
  · have a := abs_le.1 e
    have b := abs_le.1 g
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- The bracket of `X_rest`. -/
def hEnd (b : Bool) (s2 m N A3 : Pair) (w : Binary64) (s : HS) : Pair :=
  let B := pNrm (rAdd A3 (pSc s.v.p (d64 0x4000000000000000)))
  let i := d64 0x3ff0000000000000 / B.1
  pNrm (rAdd (pSc s.S (d64 0x4000000000000000)) (endE b B w i (qe b (s2.1 * i) m.1 N.1)))

theorem two_ok : Fin64 (d64 0x4000000000000000) ∧ val (d64 0x4000000000000000) = 2 ^ 1 := by
  have := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

variable {κ kK C k2 sh : ℝ} {n i nN : ℕ} {K s2 mp Np : Pair} {s : HS} {w : Binary64}

/-- The sum `W`. -/
theorem hW_ok (o : HOk k2 sh N m σ (zs m σ i) s.v) (st : StZ m σ 1) (hN : N < 1) (N1 : -1 ≤ N) (hi : i ≤ 10) (hk : k2 ≤ 2 ^ 45) (l0 : 0 ≤ sh) (hl : sh ≤ 2 ^ 8 - 6) {W : ℝ}
    (hW : W = 5 * zs m σ i - (1 + m + 2 * N) * σ) :
    Wp (k2 + 3 * 2 ^ 7) (9 / 8) 133 (pNrm (rAdd (hA s.v) (pSc s.v.p (d64 0x4000000000000000)))) W ∧ 1 ≤ W ∧ W ≤ 2 ^ 24 := by
  have z := zs_st st i
  obtain ⟨z1, z2⟩ := zs_ge st i
  have x0 := sub_nonneg.2 z.x
  have y0 := z.y.le
  have p0 := (z.p hN).le
  obtain ⟨c, c1, -⟩ := hA_ok o st hi hk l0 hl rfl
  have p := o.hp.sc two_ok.1 two_ok.2 (hk.trans (by norm_num)) (by linarith only [hl]) (by norm_num)
  have d := (c.mono (l' := sh + 2) (n' := 132) (by linarith only [] : k2 + 2 ^ 8 ≤ k2 + 2 ^ 8) (by linarith only [l0]) (by norm_num)).radd
    (p.mono (by linarith only [] : k2 ≤ k2 + 2 ^ 8) (by linarith only [] : sh ≤ sh + 2) (by norm_num))
    (mul_nonneg (by linarith only [c1]) (by positivity)) (by norm_num at hk ⊢; linarith only [hk]) (by linarith only [hl]) (by linarith only [l0]) (by norm_num)
  have e : 3 * zs m σ i - (1 + m) * σ + (zs m σ i - N * σ) * 2 ^ 1 = W := by rw [hW]; ring
  rw [e] at d
  refine ⟨(d.nrm (by norm_num at hk ⊢; linarith only [hk]) (by linarith only [hl]) (by norm_num)).mono (by linarith only []) le_rfl (by norm_num), ?_, ?_⟩
  · rw [← e]; linarith only [c1, p0]
  · have q : (4 : ℝ) ^ i ≤ 2 ^ 20 := (pow_le_pow_right₀ (by norm_num) hi).trans (by norm_num)
    have := mul_nonneg (by linarith only [N1, st.m0] : 0 ≤ 2 + m + 2 * N) st.s0
    have s1 : σ ≤ 1 := st.x
    rw [hW]; linarith only [this, z2, q, s1]

/-- The product `s2/W`. -/
private theorem hT_ok {W : ℝ} (hs2 : Wp k2 (9 / 8) nN s2 σ) (hk2 : k2 ≤ 2 ^ 46) (s0 : 0 < σ) (W0 : 0 < W) (W1 : 290 * σ ≤ W)
    (fi : Fin64 w) (hi : |val w - 1 / W| ≤ (9 / 8 + 2) / 2 ^ 53 * (1 / W)) :
    Fin64 (s2.1 * w) ∧ |val (s2.1 * w) - σ / W| ≤ 1 / 2 ^ 58 := by
  have a := hs2.head_err
  rw [abs_of_pos s0] at a
  have k' : 9 / 8 / 2 ^ 53 + k2 / 2 ^ 100 ≤ (13 / 8) / 2 ^ 53 := by
    have : k2 / 2 ^ 100 ≤ (1 / 2) / 2 ^ 53 := (div_le_div_of_nonneg_right hk2 (by positivity)).trans (by norm_num)
    linarith only [this]
  have a := a.trans (mul_le_mul_of_nonneg_right k' s0.le)
  have iW : 0 < 1 / W := by positivity
  have q : σ * (1 / W) ≤ 1 / 290 := by rw [mul_one_div, div_le_div_iff₀ W0 (by norm_num)]; linarith only [W1]
  have q0 : 0 < σ * (1 / W) := mul_pos s0 iW
  have p := prod_err a hi (abs_of_pos s0).le (abs_of_pos iW).le
  have p' : |val s2.1 * val w - σ * (1 / W)| ≤ 5 / 2 ^ 53 * (1 / 290) := by
    refine p.trans ?_
    have e : σ * ((9 / 8 + 2) / 2 ^ 53 * (1 / W)) + 1 / W * (13 / 8 / 2 ^ 53 * σ) + 13 / 8 / 2 ^ 53 * σ * ((9 / 8 + 2) / 2 ^ 53 * (1 / W)) = ((9 / 8 + 2) / 2 ^ 53 + 13 / 8 / 2 ^ 53 + 13 / 8 / 2 ^ 53 * ((9 / 8 + 2) / 2 ^ 53)) * (σ * (1 / W)) := by ring
    rw [e]
    exact mul_le_mul (by norm_num) q q0.le (by norm_num)
  have p2 := abs_add_le (val s2.1 * val w - σ * (1 / W)) (σ * (1 / W))
  rw [sub_add_cancel, abs_of_pos q0] at p2
  obtain ⟨f, -, e⟩ := op_mul hs2.fh fi (p2.trans (by linarith only [p', q, (by norm_num : (1 : ℝ) ≤ 2 ^ 1000)]))
  refine ⟨f, ?_⟩
  have := abs_add_le (val (s2.1 * w) - val s2.1 * val w) (val s2.1 * val w - σ * (1 / W))
  rw [sub_add_sub_cancel, mul_one_div] at this
  rw [mul_one_div] at p' p2 q
  linarith only [this, e, p', p2, q, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90)]

/-- The end against the sum. -/
private theorem share {W z φ : ℝ} (z0 : 0 < z) (h : 4932 / 1000 * z ≤ W) (hφ : |φ| ≤ 1 / 2 ^ 12) :
    2 ^ i * (5 * √5 / 3) / (W * √W) * (1 + φ) ≤ 341 / 1000 * (2 ^ i / (z * √z)) := by
  have rz := Real.sqrt_pos.2 z0
  have W0 : 0 < W := by linarith only [h, z0]
  have a : 222 / 100 * √z ≤ √W := by
    rw [show (222 / 100 : ℝ) * √z = √((222 / 100) ^ 2 * z) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [h, z0])
  have b := mul_le_mul h a (by positivity) W0.le
  have r5 : √5 ≤ 22361 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have φ1 := (abs_le.1 hφ).2
  have zz : 0 < z * √z := by positivity
  have p : (0 : ℝ) < 2 ^ i := by positivity
  rw [show 2 ^ i * (5 * √5 / 3) / (W * √W) * (1 + φ) = 2 ^ i * (5 * √5 / 3 * (1 + φ)) / (W * √W) by ring,
    show 341 / 1000 * (2 ^ i / (z * √z)) = 341 / 1000 * 2 ^ i / (z * √z) by ring, div_le_div_iff₀ (mul_pos W0 (Real.sqrt_pos.2 W0)) zz]
  have c : (5 * √5 / 3) * (1 + φ) ≤ 37278 / 10000 := (mul_le_mul (by linarith only [r5] : 5 * √5 / 3 ≤ 372684 / 100000) (by linarith only [φ1] : 1 + φ ≤ 1 + 1 / 2 ^ 12) (by have := (abs_le.1 hφ).1; linarith only [this]) (by norm_num)).trans (by norm_num)
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c zz.le) p.le
  have e := mul_le_mul_of_nonneg_left b p.le
  have f : 0 < 2 ^ i * (z * √z) := mul_pos p zz
  linarith only [d, e, f]

theorem hEnd_ok (o : StOk κ C n N m σ i s) (c : Cx κ kK n N m σ K) (b : Bool) (s0 : 0 < σ) (hNm : N ^ 2 ≤ m) (hi : i ≤ 10) (fw : Fin64 w) (hw : val w = 2 ^ i)
    (hz : 59 * σ ≤ zs m σ i) (hs2 : Wp k2 (9 / 8) nN s2 σ) (hk2 : k2 ≤ 2 ^ 46) (hm : Wp k2 (9 / 8) nN mp m) (hNp : Wp k2 7 nN Np N)
    (hκ : κ ≤ 2 ^ 44) (hC : C ≤ 2 ^ 46 - 2 ^ 12) (C0 : 0 ≤ C) (S0 : 0 ≤ aSum N m σ i) (sh0 : 0 ≤ sh) (sh1 : sh ≤ 1 / 16)
    (hsh : 341 / 1000 * (2 ^ i / (zs m σ i * √(zs m σ i))) ≤ sh * (2 * aSum N m σ i)) :
    ∃ V, incX N m (Real.arcsin √σ) = N * (σ * √σ) * V ∧ 0 < V ∧ 2 * aSum N m σ i ≤ V ∧
      Wp (C + sh * (3 / 2 * κ + 415 / 100 * 2 ^ 47) + 2 ^ 37) (9 / 8) (n + 39) (hEnd b s2 mp Np (hA s.v) w s) V := by
  obtain ⟨W, hW⟩ : ∃ W, W = 5 * zs m σ i - (1 + m + 2 * N) * σ := ⟨_, rfl⟩
  obtain ⟨J, eX, W1, eJ, hJ⟩ := X_rest c.st s0 c.hN hNm i hz hW
  have i1 : (i : ℝ) ≤ 10 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := by positivity
  have κ0 : 0 ≤ κ := c.k0
  have m1 := c.st.m1
  have m0 := c.st.m0
  obtain ⟨hB, W2, W3⟩ := hW_ok o.h c.st c.hN c.N1 hi (by norm_num at hκ ⊢; linarith only [hκ, i1]) (by positivity) (by linarith only [i1]) hW
  have W0 : 0 < W := by linarith only [W2]
  unfold hEnd
  extract_lets B inv
  have hB' := hB.mono (k' := κ + 2 ^ 23) (by linarith only [i1]) le_rfl le_rfl
  have kb : κ + 2 ^ 23 ≤ 2 ^ 46 := by norm_num at hκ ⊢; linarith only [hκ]
  obtain ⟨fi, hi1⟩ := endI_ok hB' W2 W3 kb (by norm_num)
  have iW : 0 < 1 / W := by positivity
  obtain ⟨ft, et⟩ := hT_ok hs2 hk2 s0 W0 W1 fi hi1
  have k2' : k2 / 2 ^ 100 ≤ (1 / 2) / 2 ^ 53 := (div_le_div_of_nonneg_right hk2 (by positivity)).trans (by norm_num)
  have em : |val mp.1 - m| ≤ 1 / 2 ^ 52 := by
    have a := hm.head_err
    rw [abs_of_nonneg m0] at a
    refine a.trans ((mul_le_mul (by linarith only [k2'] : _ ≤ 2 / (2 : ℝ) ^ 53) m1 m0 (by positivity)).trans (by norm_num))
  have aN : |N| ≤ 1 := abs_le.2 ⟨c.N1, c.hN.le⟩
  have en : |val Np.1 - N| ≤ 1 / 2 ^ 49 :=
    hNp.head_err.trans ((mul_le_mul (by linarith only [k2'] : _ ≤ 8 / (2 : ℝ) ^ 53) aN (abs_nonneg _) (by positivity)).trans (by norm_num))
  have T1 : σ / W ≤ 1 / 290 := by rw [div_le_div_iff₀ W0 (by norm_num)]; linarith only [W1]
  obtain ⟨fq, eq⟩ := qe_spec b ft hm.fh hNp.fh (by positivity) T1 et em en aN m0 m1 rfl
  have ef : |val (qe b (s2.1 * inv) mp.1 Np.1) - (3 * J - 1)| ≤ 7 / 2 ^ 57 := by
    have a := abs_le.1 eq; have d := abs_le.1 eJ
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, d.1, d.2]
  obtain ⟨E, hE, E1, E2, f1, f2, lo, er⟩ := endE_ok (n := i) b hB' W2 W3 kb (by norm_num) fw hw hi fi
    (hi1.trans (mul_le_mul_of_nonneg_right (by norm_num) iW.le)) fq ef (by norm_num) hJ
  have hC' : C + 2 ^ 8 * i ≤ 2 ^ 46 := by norm_num at hC ⊢; linarith only [hC, i1]
  have S := (o.S.sc two_ok.1 two_ok.2 (hC'.trans (by norm_num)) (by linarith only [i1]) (by have := c.n1.2; omega)).mono (n' := n + 38) le_rfl le_rfl (by omega)
  have z0 := (zs_st c.st i).z0
  have sha : E ≤ sh * (2 * aSum N m σ i) := by
    rw [hE]
    refine (share z0 ?_ hJ).trans hsh
    have : (1 + m + 2 * N) * σ ≤ 4 * σ := mul_le_mul_of_nonneg_right (by linarith only [m1, c.hN]) s0.le
    rw [hW]; linarith only [this, hz, s0]
  have E0 : 0 < E := lt_of_lt_of_le (by positivity) E1
  have R := endS_ok (sh := sh) (eE := 3 / 2 * κ + 415 / 100 * 2 ^ 47) S (by positivity) hC' (by linarith only [i1]) (by omega) (by have := c.n1.2; omega) E1 E2 f1 f2 lo
    (er.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num; linarith only []) (by positivity)) E0.le)) (by positivity)
    (by norm_num at hκ ⊢; linarith only [hκ])
    (by have := mul_nonneg sh0 E0.le; linarith only [sha, this]) sh1 (by positivity)
  refine ⟨aSum N m σ i * 2 ^ 1 + E, by rw [eX, hE]; ring, by positivity, by linarith only [E0], R.mono ?_ le_rfl (by omega)⟩
  norm_num; linarith only [i1]

end Mathri.Special.Ellint3.F64
