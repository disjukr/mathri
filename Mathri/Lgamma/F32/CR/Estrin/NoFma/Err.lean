/-
`L - log v` of `Mathri.Lgamma.lgmOut`, in any rounding mode (`lgmOut_spec`): the steps of
`Mathri.Lgamma.lgfOut_spec`, each rounding within `2u`, `r` and `k` still exact.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.NoFma.Fn
public import Mathri.Lgamma.F32.CR.Estrin.Log
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Ops
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Erf Mathri.Real FloatLib.Floats
open Mathri.IR (Mode)

private theorem ln2w_err : Fin64 (f64w wLN2) ∧ |val (f64w wLN2) - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLN2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨h1, h2⟩ := ln2_mem
  unfold f64w; rw [v]
  unfold ln2Lo at h1
  unfold ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- The check of `q` in any mode. -/
def lgQMOK (Q : List ℕ) : Bool :=
  lgQ.okM (-1 / 63) (1 / 63) (Q.map dq) &&
    decide ((lgQ.bndM (-1 / 63) (1 / 63) (Q.map dq)).e ≤ 1 / 2 ^ 49)

/-- `q` in the mode `m`. -/
private theorem lgQM_spec (m : Mode) {Q : List ℕ} (h : ∃ A, lgQOK Q A = true) (hM : lgQMOK Q = true)
    {r : Binary64} (hf : Fin64 r) (hr : |val r| ≤ 1 / 63) :
    Fin64 (lgQ.fltM m r Q) ∧ ∃ q : ℝ, |q| ≤ 1 ∧ |val (lgQ.fltM m r Q) - q| ≤ 1 / 2 ^ 47 ∧
      |val r + val r ^ 2 * q - Real.log (1 + val r)| ≤ 1 / 2 ^ 53 := by
  obtain ⟨-, q, q1, qe, hlog⟩ := lgQ_spec h hf hr
  obtain ⟨A, hA⟩ := h
  simp only [lgQOK, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨hfin, -⟩, hT⟩, -⟩, he⟩, -⟩, -⟩ := hA
  simp only [lgQMOK, Bool.and_eq_true, decide_eq_true_eq] at hM
  obtain ⟨hTM, heM⟩ := hM
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have a1 : (((-1 / 63 : ℚ)) : ℝ) ≤ val r := by push_cast; linarith only [r1]
  have a2 : val r ≤ (((1 / 63 : ℚ)) : ℝ) := by push_cast; exact r2
  have hn := Tr.spec hf a1 a2 (getD_dq hfin) lgQ hT
  have hm := Tr.specM m hf a1 a2 (getD_dq hfin) lgQ hTM
  obtain ⟨-, -, -, ne⟩ := hn
  obtain ⟨mf, -, -, me⟩ := hm
  have he' := (Rat.cast_le (K := ℝ)).2 he
  have heM' := (Rat.cast_le (K := ℝ)).2 heM
  push_cast at he' heM'
  refine ⟨mf, q, q1, ?_, hlog⟩
  have h1 := abs_sub_le (val (lgQ.fltM m r Q)) (lgQ.real (val r) (Q.map dq)) (val (lgQ.flt r Q))
  have h2 := abs_sub_le (val (lgQ.fltM m r Q)) (val (lgQ.flt r Q)) q
  rw [abs_sub_comm (lgQ.real (val r) (Q.map dq))] at h1
  have tot : (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 50 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 47 := by norm_num
  linarith only [h1, h2, ne, me, he', heM', qe, tot]

/-- `r²·q` from its rounded factors `P` and `Q`. -/
private theorem errM_mul {r P Q q t : ℝ} (hrsq : r ^ 2 ≤ 1 / 3969) (hrs0 : 0 ≤ r ^ 2)
    (hη : t ≤ 1 / 2 ^ 200) (pe : |P - r ^ 2| ≤ 1 / 2 ^ 52 * r ^ 2 + t) (q1 : |q| ≤ 1)
    (qe : |Q - q| ≤ 1 / 2 ^ 47) :
    |P| ≤ 1 / 3000 ∧ |Q| ≤ 2 ∧ |P * Q - r ^ 2 * q| ≤ 1 / 50 / 2 ^ 53 := by
  have p1 : |P - r ^ 2| ≤ 1 / 1000 / 2 ^ 53 := by
    have h4 : (1 : ℝ) / 2 ^ 52 * r ^ 2 ≤ 1 / 2 ^ 52 * (1 / 3969) :=
      mul_le_mul_of_nonneg_left hrsq (by norm_num)
    have h5 : (1 : ℝ) / 2 ^ 52 * (1 / 3969) + 1 / 2 ^ 200 ≤ 1 / 1000 / 2 ^ 53 := by norm_num
    linarith only [pe, h4, h5, hη]
  have p2 : |P| ≤ 1 / 3000 := by
    have h3 := abs_sub_abs_le_abs_sub (P) (r ^ 2)
    rw [abs_of_nonneg hrs0] at h3
    have h5 : (1 : ℝ) / 1000 / 2 ^ 53 + 1 / 3969 ≤ 1 / 3000 := by norm_num
    linarith only [h3, h5, p1, hrsq]
  have q2 : |Q| ≤ 2 := by
    have h3 := abs_sub_abs_le_abs_sub (Q) q
    have h5 : (1 : ℝ) / 2 ^ 47 ≤ 1 := by norm_num
    linarith only [h3, h5, qe, q1]
  refine ⟨p2, q2, ?_⟩
  have e : P * Q - r ^ 2 * q = (P - r ^ 2) * Q + r ^ 2 * (Q - q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hrs0]
  have h3 := mul_le_mul p1 q2 (abs_nonneg _) (by norm_num)
  have h4 := mul_le_mul hrsq qe (abs_nonneg _) (by norm_num)
  have h5 : (1 : ℝ) / 1000 / 2 ^ 53 * 2 + 1 / 3969 * (1 / 2 ^ 47) ≤ 1 / 50 / 2 ^ 53 := by norm_num
  linarith only [h3, h4, h5]

/-- A rounding within `2u·|z| + 2η` of `z`, `|z| ≤ B`, is within `B/2^52` and a little. -/
private theorem step {v z B e : ℝ} (h : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B)
    (he : B / 2 ^ 52 + 1 / 2 ^ 200 ≤ e) : |v - z| ≤ e := by
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by
    have h1 : (2 : ℝ) ^ 201 ≤ 2 ^ 1075 := pow_le_pow_right₀ one_le_two (by omega)
    have h2 : η ≤ 1 / 2 ^ 201 := by
      rw [show η = 1 / 2 ^ 1075 by unfold η; rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
      exact one_div_le_one_div_of_le (by positivity) h1
    have h3 : (2 : ℝ) * (1 / 2 ^ 201) = 1 / 2 ^ 200 := by rw [pow_succ _ 200]; field_simp
    linarith only [h2, h3]
  have e2 : 2 * u * |z| ≤ B / 2 ^ 52 := by
    rw [hu, show (2 : ℝ) * (1 / 2 ^ 53) * |z| = |z| / 2 ^ 52 by ring]
    exact div_le_div_of_nonneg_right hz (by positivity)
  exact h.trans ((add_le_add e2 hη).trans he)

private theorem le64 {B : ℝ} (h : B ≤ 2 ^ 64) : B ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num))

/-- **`L - log v`** as computed in the mode `m`. -/
theorem lgmOut_spec (m : Mode) {T : List (BitVec 64)} {Q : List ℕ} (h : LgOK T Q)
    (hM : lgQMOK Q = true) {v : Binary32} (hv : F32.Fin32 v) (h1 : 1 / 2 ^ 126 ≤ F32.val v)
    (h2 : F32.val v ≤ 1) {L : Binary64} (hL : Fin64 L) (hL1 : |val L| ≤ 1) :
    Fin64 (lgmOut m T Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)) L) ∧
      |val (lgmOut m T Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)) L) -
        (val L - Real.log (F32.val v))| ≤
          (11 * |Real.log (F32.val v)| + 5 * |val L| + 8) / 2 ^ 53 := by
  obtain ⟨j, ⟨hj, -⟩, ic, lc, ic0, hlc, hlc2, -, -, bf, bv, rf0, rr0, hvr, zf, af, hr1, hzg, A, B, hA, hB,
    Af, Bf, hAB⟩ := lg_red h hv h1 h2
  obtain ⟨cf, ce⟩ := ln2w_err
  set w := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  have hv0 : 0 < F32.val v := lt_of_lt_of_le (by norm_num) h1
  have hlc2' : |(lc : ℝ)| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hlc2; push_cast at this; exact this
  have hic : |Real.log ic| ≤ 1 / 2 + 1 / 2 ^ 54 := by
    have e : Real.log ic = (lc + Real.log ic) + -(lc : ℝ) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith only [hlc, hlc2']
  set r := val (lgfR T w) with hrd
  have rr : |r| ≤ 1 / 63 := rr0
  obtain ⟨r1, r2⟩ := abs_le.1 rr
  -- `r` is exact
  obtain ⟨xf, xv⟩ := extM_spec m zf
  obtain ⟨of1, ov1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  obtain ⟨o1f, o1v⟩ : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
    obtain ⟨a, b⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨a, by rw [show f64w 0x3ff0000000000000 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      from rfl, b]; norm_num⟩
  have hprod : val (extM m (lgZ w)) * val (f64w (lgTab T w 0)) = 1 + r := by
    rw [xv, hr1]; ring
  have hzg' : OnGrid (1 + r) := by
    have e : 1 + r = F32.val (lgZ w) * val (f64w (lgTab T w 0)) := by rw [hr1]; ring
    rw [e]; exact hzg
  have h1r : |1 + r| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [r1, r2]
  obtain ⟨mf, mv⟩ := mulM_exact m xf af (by rw [hprod]; exact le64 (h1r.trans (by norm_num)))
    (by rw [hprod]; exact hzg')
  rw [hprod] at mv
  have hsub : val (ExecFloat.Binary.mul (extM m (lgZ w)) (f64w (lgTab T w 0)) m) -
      val (f64w 0x3ff0000000000000) = r := by rw [mv, o1v]; ring
  obtain ⟨Rf, Rv⟩ := subM_exact m mf o1f (by rw [hsub]; exact le64 (rr.trans (by norm_num)))
    (by rw [hsub]; exact onGrid_val rf0)
  rw [hsub] at Rv
  have hR : Fin64 (lgmR m T w) ∧ val (lgmR m T w) = r := ⟨Rf, Rv⟩
  obtain ⟨Rf', Rv'⟩ := hR
  -- `k` is exact
  set K : Binary64 := ExecFloat.Binary.sub
    (ExecFloat.Binary.ofNatBits (((lgfE w >>> 23).setWidth 64) + 0x4330000000000000#64).toNat : Binary64)
    (f64w 0x4330000000000100) m with hKd
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj18 : (j : ℝ) ≤ 126 := by exact_mod_cast hj
  have hK : Fin64 K ∧ val K = -(j : ℝ) := by
    have e1 : (ExecFloat.Binary.ofNatBits (((lgfE w >>> 23).setWidth 64) +
        0x4330000000000000#64).toNat : Binary64) = ExecFloat.Binary.ofNatBits A.toNat := by rw [hA]
    have e2 : f64w 0x4330000000000100 = f64w B.toNat := by rw [hB]; rfl
    have hg : OnGrid (-(j : ℝ)) := by
      have := onGrid_of_int (-(j : ℤ)) 0 (by rw [abs_neg, Nat.abs_cast]; omega) (by norm_num)
      simpa using this
    rw [hKd, e1, e2]
    obtain ⟨f, val'⟩ := subM_exact m Af Bf
      (by rw [hAB, abs_neg, abs_of_nonneg hj0]; exact le64 (hj18.trans (by norm_num)))
      (by rw [hAB]; exact hg)
    exact ⟨f, by rw [val', hAB]⟩
  obtain ⟨Kf, Kv⟩ := hK
  -- the logarithm
  obtain ⟨qf, q, q1, qe, hlog⟩ := lgQM_spec m h.q hM Rf' (by rw [Rv']; exact rr)
  rw [Rv'] at hlog
  have hlogv : Real.log (F32.val v) = -(j * Real.log 2) + Real.log (1 + r) - Real.log ic := by
    have h1r' : 0 < 1 + r := by linarith only [r1]
    have h3 := congrArg Real.log hvr
    rw [Real.log_mul hv0.ne' (by exact_mod_cast ic0.ne'), Real.log_div h1r'.ne' (by positivity),
      Real.log_pow] at h3
    linarith only [h3]
  set ℓ := Real.log (F32.val v)
  set c := val (f64w wLN2)
  set qh := lgQ.fltM m (lgmR m T w) Q
  have hrsq : r ^ 2 ≤ 1 / 3969 := by
    have := pow_le_pow_left₀ (abs_nonneg r) rr 2
    rw [sq_abs] at this; norm_num at this ⊢; exact this
  have hrs0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hrq : |r ^ 2 * q| ≤ 1 / 3969 := by
    rw [abs_mul, abs_of_nonneg hrs0]
    calc r ^ 2 * |q| ≤ 1 / 3969 * 1 := mul_le_mul hrsq q1 (abs_nonneg _) (by norm_num)
      _ = 1 / 3969 := mul_one _
  have hl1 : |Real.log (1 + r)| ≤ 1 / 60 := by
    have h3 := abs_sub_abs_le_abs_sub (Real.log (1 + r)) (r + r ^ 2 * q)
    rw [abs_sub_comm] at h3
    have h4 := abs_add_le r (r ^ 2 * q)
    have h5 : (1 : ℝ) / 2 ^ 53 + 1 / 63 + 1 / 3969 ≤ 1 / 60 := by norm_num
    linarith only [h3, h4, h5, hlog, rr, hrq]
  -- the head
  set S := -(j : ℝ) * c + lc with hS
  have hSe : |S - (ℓ - Real.log (1 + r))| ≤ (j / 4 + 1 / 2) / 2 ^ 53 := by
    have e : S - (ℓ - Real.log (1 + r)) = -(j * (c - Real.log 2)) + (lc + Real.log ic) := by
      rw [hS, hlogv]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hj0]
    have h3 := mul_le_mul_of_nonneg_left ce hj0
    have e2 : ((j : ℝ) / 4 + 1 / 2) / 2 ^ 53 = j * (1 / 2 ^ 55) + 1 / 2 ^ 54 := by ring
    rw [e2]; linarith only [h3, hlc]
  have hjl : (j : ℝ) ≤ 3 / 2 * |ℓ| + 1 := by
    have h3 : (69 : ℝ) / 100 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have h4 : |j * Real.log 2| ≤ |ℓ| + |Real.log (1 + r)| + |Real.log ic| := by
      have e : (j : ℝ) * Real.log 2 = -ℓ + Real.log (1 + r) + -Real.log ic := by rw [hlogv]; ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_neg, abs_neg]
    rw [abs_of_nonneg (mul_nonneg hj0 (by linarith only [h3]))] at h4
    have h7 := mul_le_mul_of_nonneg_left h3 hj0
    have h8 : (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 := by norm_num
    linarith only [h4, hic, h7, h8, hl1, abs_nonneg ℓ]
  have hℓ : |ℓ| ≤ 90 := by
    have h3 : Real.log 2 ≤ 7 / 10 := by have := Real.log_two_lt_d9; linarith only [this]
    have h5 : |Real.log ic| ≤ 1 := hic.trans (by norm_num)
    have h2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h7 : (j : ℝ) * Real.log 2 ≤ 126 * (7 / 10) := mul_le_mul hj18 h3 h2' (by norm_num)
    rw [hlogv]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg, abs_of_nonneg (mul_nonneg hj0 h2')]
    linarith only [h7, hl1, h5]
  have hSa : |S| ≤ |ℓ| + 1 / 50 := by
    have h3 := abs_sub_abs_le_abs_sub S (ℓ - Real.log (1 + r))
    have h4 := abs_sub ℓ (Real.log (1 + r))
    have h5 : ((j : ℝ) / 4 + 1 / 2) / 2 ^ 53 ≤ 1 / 1000 := by
      have : ((j : ℝ) / 4 + 1 / 2) / 2 ^ 53 ≤ 32 / 2 ^ 53 :=
        div_le_div_of_nonneg_right (by linarith only [hj18]) (by norm_num)
      exact this.trans (by norm_num)
    linarith only [h3, h4, h5, hl1, hSe]
  have ha0 := abs_nonneg ℓ
  have hLa := abs_nonneg (val L)
  have c1 : |c| ≤ 1 := by
    have h3 := abs_sub_abs_le_abs_sub c (Real.log 2)
    have h4 : |Real.log 2| ≤ 7 / 10 := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      have := Real.log_two_lt_d9; linarith only [this]
    have h5 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 10 := by norm_num
    linarith only [h3, h4, h5, ce]
  -- `k * LN2`
  have kc : |val K * val (f64w wLN2)| ≤ 126 := by
    rw [Kv, abs_mul, abs_neg, abs_of_nonneg hj0]
    exact (mul_le_mul hj18 c1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨jf, je⟩ := mulM_err m Kf cf (le64 (kc.trans (by norm_num)))
  set J := ExecFloat.Binary.mul K (f64w wLN2) m with hJ
  rw [Kv] at je
  have jS : |-(j : ℝ) * c| ≤ |ℓ| + 3 / 5 := by
    have e : -(j : ℝ) * c = S - lc := by rw [hS]; ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hSa, hlc2']
  have je' := step (e := (|ℓ| + 7 / 10) / 2 ^ 52) je jS (by
    have h9 : (1 : ℝ) / 2 ^ 200 ≤ (1 / 10) / 2 ^ 52 := by norm_num
    rw [show (|ℓ| + 7 / 10) / 2 ^ 52 = (|ℓ| + 3 / 5) / 2 ^ 52 + (1 / 10) / 2 ^ 52 by ring]
    linarith only [h9])
  have small : ∀ x : ℝ, x ≤ 100 → x / 2 ^ 52 ≤ 1 / 1000 := fun x hx =>
    (div_le_div_of_nonneg_right hx (by positivity)).trans (by norm_num)
  have Ja : |val J| ≤ |ℓ| + 61 / 100 := by
    have h3 := abs_sub_abs_le_abs_sub (val J) (-(j : ℝ) * c)
    have h4 := small (|ℓ| + 7 / 10) (by linarith only [hℓ])
    linarith only [h3, h4, je', jS]
  -- `+ lc`
  have s1b : |val J + val (f64w (lgTab T w 1))| ≤ |ℓ| + 1 / 20 := by
    have e : val J + val (f64w (lgTab T w 1)) = S + (val J - -(j : ℝ) * c) := by rw [bv, hS]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h4 := small (|ℓ| + 7 / 10) (by linarith only [hℓ])
    linarith only [hSa, h4, je']
  obtain ⟨s1f, s1e⟩ := addM_err m jf bf (le64 (s1b.trans (by linarith only [hℓ])))
  set s1 := ExecFloat.Binary.add J (f64w (lgTab T w 1)) m with hs1
  have s1e' := step (e := (|ℓ| + 1 / 10) / 2 ^ 52) s1e s1b (by
    have h9 : (1 : ℝ) / 2 ^ 200 ≤ (1 / 20) / 2 ^ 52 := by norm_num
    rw [show (|ℓ| + 1 / 10) / 2 ^ 52 = (|ℓ| + 1 / 20) / 2 ^ 52 + (1 / 20) / 2 ^ 52 by ring]
    linarith only [h9])
  have s1a : |val s1| ≤ |ℓ| + 3 / 50 := by
    have h3 := abs_sub_abs_le_abs_sub (val s1) (val J + val (f64w (lgTab T w 1)))
    have h4 := small (|ℓ| + 1 / 10) (by linarith only [hℓ])
    linarith only [h3, h4, s1e', s1b]
  -- `+ r`
  have s12 : |val s1 + val (lgmR m T w)| ≤ |ℓ| + 2 / 25 := by
    rw [Rv']; have := abs_add_le (val s1) r; linarith only [this, s1a, rr]
  obtain ⟨s2f, s2e⟩ := addM_err m s1f Rf' (le64 (s12.trans (by linarith only [hℓ])))
  set s2 := ExecFloat.Binary.add s1 (lgmR m T w) m with hs2
  have s2e' := step (e := (|ℓ| + 1 / 10) / 2 ^ 52) s2e s12 (by
    have h9 : (1 : ℝ) / 2 ^ 200 ≤ (1 / 50) / 2 ^ 52 := by norm_num
    rw [show (|ℓ| + 1 / 10) / 2 ^ 52 = (|ℓ| + 2 / 25) / 2 ^ 52 + (1 / 50) / 2 ^ 52 by ring]
    linarith only [h9])
  rw [Rv'] at s2e'
  have s2a : |val s2| ≤ |ℓ| + 9 / 100 := by
    have h3 := abs_sub_abs_le_abs_sub (val s2) (val s1 + r)
    have h4 := small (|ℓ| + 1 / 10) (by linarith only [hℓ])
    rw [Rv'] at s12
    linarith only [h3, h4, s2e', s12]
  -- `L -`
  have x1 : |val L - val s2| ≤ |val L| + |ℓ| + 9 / 100 := by
    have := abs_sub (val L) (val s2); linarith only [this, s2a]
  obtain ⟨Xf, Xe⟩ := subM_err m hL s2f (le64 (x1.trans (by linarith only [hℓ, hL1])))
  set X := ExecFloat.Binary.sub L s2 m with hX
  have Xe' := step (e := (|val L| + |ℓ| + 1 / 10) / 2 ^ 52) Xe x1 (by
    have h9 : (1 : ℝ) / 2 ^ 200 ≤ (1 / 100) / 2 ^ 52 := by norm_num
    rw [show (|val L| + |ℓ| + 1 / 10) / 2 ^ 52 =
      (|val L| + |ℓ| + 9 / 100) / 2 ^ 52 + (1 / 100) / 2 ^ 52 by ring]
    linarith only [h9])
  have x2 : |val X| ≤ |val L| + |ℓ| + 1 / 10 := by
    have h3 := abs_sub_abs_le_abs_sub (val X) (val L - val s2)
    have h4 := small (|val L| + |ℓ| + 1 / 10) (by linarith only [hℓ, hL1])
    linarith only [h3, h4, Xe', x1]
  -- `r²`
  have hrr : val (lgmR m T w) * val (lgmR m T w) = r ^ 2 := by rw [Rv']; ring
  obtain ⟨pf, pe⟩ := mulM_err m Rf' Rf' (le64 (by
    rw [hrr, abs_of_nonneg hrs0]; exact hrsq.trans (by norm_num)))
  set P := ExecFloat.Binary.mul (lgmR m T w) (lgmR m T w) m with hP
  rw [hrr, abs_of_nonneg hrs0] at pe
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by
    have h1 : (2 : ℝ) ^ 201 ≤ 2 ^ 1075 := pow_le_pow_right₀ one_le_two (by omega)
    have h2 : η ≤ 1 / 2 ^ 201 := by
      rw [show η = 1 / 2 ^ 1075 by unfold η; rw [one_div, ← zpow_natCast, ← zpow_neg]; rfl]
      exact one_div_le_one_div_of_le (by positivity) h1
    have h3 : (2 : ℝ) * (1 / 2 ^ 201) = 1 / 2 ^ 200 := by rw [pow_succ _ 200]; field_simp
    linarith only [h2, h3]
  rw [hu, show (2 : ℝ) * (1 / 2 ^ 53) = 1 / 2 ^ 52 by ring] at pe
  obtain ⟨p2, q2, pq⟩ := errM_mul hrsq hrs0 hη pe q1 qe
  -- the last step
  have nf : Fin64 (-P) := neg_fin pf
  have nv : val (-P) = -val P := val_neg pf
  have pq0 : |val (-P) * val qh| ≤ 1 / 1000 := by
    rw [nv, abs_mul, abs_neg]
    exact (mul_le_mul p2 q2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨tf, te⟩ := mulM_err m nf qf (le64 (pq0.trans (by norm_num)))
  set t := ExecFloat.Binary.mul (-P) qh m with ht
  have te' := step (e := (1 / 100) / 2 ^ 52) te pq0 (by norm_num)
  have ta : |val t| ≤ 1 / 500 := by
    have h3 := abs_sub_abs_le_abs_sub (val t) (val (-P) * val qh)
    have h4 : (1 / 100 : ℝ) / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith only [h3, h4, te', pq0]
  have y1 : |val t + val X| ≤ |val L| + |ℓ| + 1 / 8 := by
    have := abs_add_le (val t) (val X); linarith only [this, ta, x2]
  obtain ⟨yf, ye⟩ := addM_err m tf Xf (le64 (y1.trans (by linarith only [hℓ, hL1])))
  have hy : lgmOut m T Q w L = ExecFloat.Binary.add t X m := rfl
  rw [hy]
  refine ⟨yf, ?_⟩
  set y := ExecFloat.Binary.add t X m
  have ye' := step (e := (|val L| + |ℓ| + 3 / 20) / 2 ^ 52) ye y1 (by
    have h9 : (1 : ℝ) / 2 ^ 200 ≤ (1 / 40) / 2 ^ 52 := by norm_num
    rw [show (|val L| + |ℓ| + 3 / 20) / 2 ^ 52 =
      (|val L| + |ℓ| + 1 / 8) / 2 ^ 52 + (1 / 40) / 2 ^ 52 by ring]
    linarith only [h9])
  have e : val y - (val L - ℓ) = (val y - (val t + val X)) + (val t - val (-P) * val qh) +
      -(val P * val qh - r ^ 2 * q) + (val X - (val L - val s2)) + -(val s2 - (val s1 + r)) +
      -(val s1 - (val J + val (f64w (lgTab T w 1)))) + -(val J - -(j : ℝ) * c) +
      -(S - (ℓ - Real.log (1 + r))) + -(r + r ^ 2 * q - Real.log (1 + r)) := by
    rw [nv, hS, bv]; ring
  have k5 := div_le_div_of_nonneg_right (show (j : ℝ) / 4 + 1 / 2 ≤ 3 / 8 * |ℓ| + 3 / 4 by
    linarith only [hjl]) (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
  rw [e]
  have a9 : ∀ a b c d f g i k l : ℝ, |a + b + c + d + f + g + i + k + l| ≤
      |a| + |b| + |c| + |d| + |f| + |g| + |i| + |k| + |l| := fun a b c d f g i k l =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (abs_add4 _ _ _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  refine (a9 _ _ _ _ _ _ _ _ _).trans ?_
  rw [abs_neg, abs_neg, abs_neg, abs_neg, abs_neg, abs_neg]
  have tot : (|val L| + |ℓ| + 3 / 20) / 2 ^ 52 + (1 / 100) / 2 ^ 52 + 1 / 50 / 2 ^ 53 +
      (|val L| + |ℓ| + 1 / 10) / 2 ^ 52 + (|ℓ| + 1 / 10) / 2 ^ 52 + (|ℓ| + 1 / 10) / 2 ^ 52 +
      (|ℓ| + 7 / 10) / 2 ^ 52 + (3 / 8 * |ℓ| + 3 / 4) / 2 ^ 53 + 1 / 2 ^ 53 ≤
      (11 * |ℓ| + 5 * |val L| + 8) / 2 ^ 53 := by
    rw [← sub_nonneg]
    have e2 : (11 * |ℓ| + 5 * |val L| + 8) / 2 ^ 53 -
        ((|val L| + |ℓ| + 3 / 20) / 2 ^ 52 + (1 / 100) / 2 ^ 52 + 1 / 50 / 2 ^ 53 +
          (|val L| + |ℓ| + 1 / 10) / 2 ^ 52 + (|ℓ| + 1 / 10) / 2 ^ 52 + (|ℓ| + 1 / 10) / 2 ^ 52 +
          (|ℓ| + 7 / 10) / 2 ^ 52 + (3 / 8 * |ℓ| + 3 / 4) / 2 ^ 53 + 1 / 2 ^ 53) =
        (5 / 8 * |ℓ| + |val L| + 391 / 100) / 2 ^ 53 := by ring
    rw [e2]; positivity
  linarith only [ye', te', pq, Xe', s2e', s1e', je', hSe.trans k5, hlog, tot]

end Mathri.Lgamma
