/-
**The oscillating region of the binary32 `J_n` and `Y_n`** (`oscJ_spec`, `oscY_spec`): for every `n` from 2 to `2^32 - 1` and every binary32
`x > 0` that passes `tstF`, the binary64 value `oscF` is within `1e-8·(|f| + 2·|D|)` of `f = J_n(x)` or `Y_n(x)`, `D = x·f'(x)`, with FMA or without.
-/
module

public import Mathri.Special.BesselN.F32.OscPhase
public import Mathri.Special.BesselN.F32.OscBd
import Mathri.Special.BesselN.F32.OscReal
import Mathri.Special.BesselN.F32.OscRot
import Mathri.Special.BesselN.OscD

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Sin Mathri.Special.BesselN Mathri.Special.BesselJ Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem w3 : Fin64 (f64w 0x4008000000000000) ∧ val (f64w 0x4008000000000000) = 3 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4008000000000000) (q := 3) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- The phase, whichever its form. -/
private theorem ph_ok (fma y : Bool) {s m r x : Binary64} {z : Binary32} {n : BitVec 32} {S R : ℝ} (fs : Fin64 s) (fm : Fin64 m)
    (es : Rl (val s) S (304 / 100)) (em : Rl (val m) ((n.toNat : ℝ) ^ 2) (101 / 100)) (fr : Fin64 r) (er : Rl (val r) R (254 / 100))
    (n1 : 1 ≤ n.toNat) (hx : Xs x) (fz : F32.Fin32 z) (vz : |F32.val z| = val x) (hS : S = val x ^ 2 - (n.toNat : ℝ) ^ 2)
    (S1 : 64 ≤ S) (S2 : S ≤ 2 ^ 256) (hR : R = √S) (hg : (n.toNat : ℝ) ^ 2 * (1 / R) ^ 3 ≤ 101 / 1000) :
    let c := decide (f64w 0x4008000000000000 * s < m)
    let t := (if c then r else nF n) / (if c then nF n else x + r)
    let F := phF (if c then phD y else phU (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) n)
    Ph (sF fma c (nF n * t) (t * t) F) (thN n.toNat (dY y) (val x)) (1 / R + (n.toNat : ℝ) ^ 2 * (1 / R) ^ 3) := by
  intro c t F
  have S0 : 0 < S := by linarith only [S1]
  have R1 : 8 ≤ R := hR ▸ Real.le_sqrt_of_sq_le (by linarith only [S1])
  have R2 : R ^ 2 = S := by rw [hR]; exact Real.sq_sqrt S0.le
  have n0 : (1 : ℝ) ≤ (n.toNat : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast n1)
  obtain ⟨f3, e3⟩ := rl_mul w3.1 fs (by rw [w3.2]; exact Rl.refl 3) es le_rfl (by norm_num) (by norm_num) (.inr (by
    rw [abs_of_pos (by positivity)]
    refine ⟨le_trans (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 990)) (by linarith only [S1]), ?_⟩
    exact (mul_le_mul (by norm_num : (3 : ℝ) ≤ 2 ^ 2) S2 S0.le (by positivity)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have a := e3.pos (by positivity) (by norm_num)
  have b := em.pos (by positivity) (by norm_num)
  obtain ⟨fn, vn⟩ := nF_spec n
  have hn : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  by_cases h : f64w 0x4008000000000000 * s < m
  · have hc : c = true := decide_eq_true h
    rw [lt_iff f3 fm] at h
    have k : 3 * R ^ 2 ≤ (n.toNat : ℝ) ^ 2 * (1 + 1 / 2 ^ 41) := by
      rw [R2]; norm_num at a b ⊢; linarith only [a.1, b.2, h, S0, n0]
    have := ph_low fma y fr fn vn er n1 hn hx.p (by rw [hR, hS]) R1 k hg
    simp only [t, F, hc, ite_true]
    exact this
  · have hc : c = false := decide_eq_false h
    rw [lt_iff f3 fm, not_lt] at h
    have k : (n.toNat : ℝ) ^ 2 * (1 - 1 / 2 ^ 41) ≤ 3 * R ^ 2 := by
      rw [R2]; norm_num at a b ⊢; linarith only [a.2, b.1, h, S0, n0]
    have := ph_high fma y fr fn vn er n1 hx fz vz (by rw [hR, hS]) R1 k hg
    simp only [t, F, hc, Bool.false_eq_true, ite_false]
    exact this

private theorem size_le {v w e B : ℝ} (h : |v - w| ≤ e) (hw : |w| ≤ B) : |v| ≤ B + e := by
  linarith only [abs_sub_abs_le_abs_sub v w, h, hw]

/-- The program against the oscillating form of any `f` and `D`. -/
private theorem osc_core (fma y : Bool) {x : Binary64} {z : Binary32} {n : BitVec 32} {f D : ℝ} (hx : Xs x) (fz : F32.Fin32 z)
    (vz : |F32.val z| = val x) (n2 : 2 ≤ n.toNat) (ht : tstF (s2F x (nF n)) (nF n * nF n) = true)
    (hf : ∀ (X : ℝ), X = val x → 0 < X → (n.toNat : ℝ) ^ 2 < X ^ 2 → uN ((n.toNat : ℝ) ^ 2) X ≤ 1 / 8 → gN ((n.toNat : ℝ) ^ 2) X ≤ 101 / 1000 →
      |√(2 / Real.pi) * yO n.toNat (dY y) (polM 8 (1000 / 101) 0 PZ) (polM 8 (1000 / 101) 0 QZ) X - f| ≤
          329 / 100 * (6824248 / 2 ^ 50) * (uN ((n.toNat : ℝ) ^ 2) X + gN ((n.toNat : ℝ) ^ 2) X / 3) * √(2 / Real.pi * uN ((n.toNat : ℝ) ^ 2) X) ∧
        |√(2 / Real.pi) * dO n.toNat (dY y) (polM 8 (1000 / 101) 0 PZ) (polM 8 (1000 / 101) 0 QZ) X - D| * √(uN ((n.toNat : ℝ) ^ 2) X) ≤
          37 / 10 * (6824248 / 2 ^ 50) * (uN ((n.toNat : ℝ) ^ 2) X + gN ((n.toNat : ℝ) ^ 2) X / 3) * √(2 / Real.pi)) :
    let v := oscF fma (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) y x (nF n) (nF n * nF n) (s2F x (nF n))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) n
    Fin64 v ∧ |val v - f| ≤ 1 / 10 ^ 8 * (|f| + 2 * |D|) := by
  intro v
  have n1 : 1 ≤ n.toNat := by omega
  obtain ⟨S1, S3⟩ := tst_true hx n1 ht
  obtain ⟨fn, vn⟩ := nF_spec n
  obtain ⟨fs, es⟩ := s2F_err hx n
  have s1 : 64 ≤ val (s2F x (nF n)) := by
    rw [tstF] at ht
    split_ifs at ht with h
    rwa [lt_iff fs w64.1, w64.2, not_lt] at h
  have N1 : (1 : ℝ) ≤ n.toNat := by exact_mod_cast n1
  have N2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have M1 : (1 : ℝ) ≤ (n.toNat : ℝ) ^ 2 := one_le_pow₀ N1
  have M2 : (n.toNat : ℝ) ^ 2 ≤ 2 ^ 64 := (pow_le_pow_left₀ (by linarith only [N1]) N2 2).trans (by norm_num)
  have en : Rl (val (nF n)) (n.toNat : ℝ) 0 := by rw [vn]; exact Rl.refl _
  obtain ⟨fm, em⟩ := rl_mul fn fn en en le_rfl (by norm_num) (by norm_num) (.inr (by
    rw [← sq, abs_of_pos (by positivity)]
    exact ⟨(by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num) : (1 : ℝ) / 2 ^ 990 ≤ 1).trans M1,
      M2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩))
  rw [← sq] at em
  have em := em.mono (show (0 + 0 + 101 / 100 : ℝ) ≤ 101 / 100 by norm_num)
  have S2 : val x ^ 2 - (n.toNat : ℝ) ^ 2 ≤ 2 ^ 256 := by
    have := pow_le_pow_left₀ hx.p.le hx.l 2
    rw [← pow_mul, show 128 * 2 = 256 from rfl] at this
    linarith only [this, M1]
  obtain ⟨fr, er, fu, eu, u8, fg, eg⟩ := ug_err fs fm es em S1 S2 s1 M1 M2
  obtain ⟨b1, b2⟩ := ug_ok S1 (by rw [← pow_mul]; exact S3)
  have xn : (n.toNat : ℝ) ^ 2 < val x ^ 2 := by linarith only [S1]
  have b3 : gN ((n.toNat : ℝ) ^ 2) (val x) ≤ 101 / 1000 := b2.trans (by norm_num)
  obtain ⟨hf, hD⟩ := hf _ rfl hx.p xn b1 b3
  have ph := ph_ok fma y fs fm es em fr er n1 hx fz vz rfl S1 S2 rfl b3
  have hU : 1 / √(val x ^ 2 - (n.toNat : ℝ) ^ 2) = uN ((n.toNat : ℝ) ^ 2) (val x) := rfl
  have hG : (n.toNat : ℝ) ^ 2 * uN ((n.toNat : ℝ) ^ 2) (val x) ^ 3 = gN ((n.toNat : ℝ) ^ 2) (val x) := rfl
  rw [hU] at eu ph
  rw [hU, hG] at eg
  rw [hG] at ph
  have U0 := uN_pos xn
  have G0 : 0 < gN ((n.toNat : ℝ) ^ 2) (val x) := by rw [← hG]; positivity
  have U1 : 1 / 2 ^ 128 ≤ uN ((n.toNat : ℝ) ^ 2) (val x) := by
    rw [← hU]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith only [S1])) ((Real.sqrt_le_sqrt S2).trans (le_of_eq ?_))
    rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by rw [← pow_mul]]; exact Real.sqrt_sq (by positivity)
  obtain ⟨fP, fQ, p, q, -, -, eP, eQ, hs⟩ := pq_ok fma fu fg eu eg U0 b1 u8 G0 (b2.trans (by norm_num))
  obtain ⟨⟨P1, P2⟩, Q1, P3, Q3⟩ := pq_bd U0.le b1 G0.le b3
  obtain ⟨fS, lS, m, e, h1, h2, h3⟩ := ph
  have pq5 : p ≤ 1 / 100 ∧ q ≤ 1 / 100 := by
    have k : √(p ^ 2 + q ^ 2) ≤ 1 / 100 := by
      have : 0 ≤ 329 / 100 * (6824248 / 2 ^ 50) * (uN ((n.toNat : ℝ) ^ 2) (val x) + gN ((n.toNat : ℝ) ^ 2) (val x) / 3) := by positivity
      norm_num at hs this ⊢; linarith only [hs, this]
    exact ⟨(Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg q])).trans k, (Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg p])).trans k⟩
  have R := rotF_ok fma fP fQ fu fS
    ((size_le eP (abs_le.2 ⟨by linarith only [P1], P2⟩)).trans (by norm_num; linarith only [pq5.1]))
    ((size_le eQ Q1).trans (by norm_num; linarith only [pq5.2])) eu U1 b1 lS
  refine ⟨R.1, ?_⟩
  have sq2 : √(2 / Real.pi * uN ((n.toNat : ℝ) ^ 2) (val x)) = √(2 / Real.pi) * √(uN ((n.toNat : ℝ) ^ 2) (val x)) :=
    Real.sqrt_mul (by have := Real.pi_pos; positivity) _
  refine osc_real (θ := thN n.toNat (dY y) (val x)) U0 b1 G0.le b3 (a_pos) sq2 ⟨P1, P2⟩ Q1 P3 Q3 ?_ hD ⟨m, h1⟩ h2 h3 eP eQ hs R.2
  rw [sq2, mul_assoc (√(2 / Real.pi)), ← sq2]
  exact hf

/-- **`J_n`** where it oscillates. -/
theorem oscJ_spec (fma : Bool) {x : Binary64} {z : Binary32} {n : BitVec 32} (hx : Xs x) (fz : F32.Fin32 z)
    (vz : |F32.val z| = val x) (n2 : 2 ≤ n.toNat) (ht : tstF (s2F x (nF n)) (nF n * nF n) = true) :
    let v := oscF fma (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) false x (nF n) (nF n * nF n) (s2F x (nF n))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) n
    Fin64 v ∧ |val v - sN (jR 0) (jR 1) n.toNat (val x)| ≤ 1 / 10 ^ 8 * (|sN (jR 0) (jR 1) n.toNat (val x)| + 2 * |dN (jR 0) (jR 1) n.toNat (val x)|) := by
  refine osc_core fma false hx fz vz n2 ht fun X hX x0 hN hu hg => ?_
  subst hX
  have h1 := osc_j n2 BesselN.pz BesselN.qz (by norm_num) res_cert (by norm_num) x0 hN hu hg
  have h2 := osc_dj n2 BesselN.pz BesselN.qz (by norm_num) res_cert (by norm_num) (by norm_num) x0 hN hu hg
  rw [show dY false = -(Real.pi / 4) by simp [dY]]
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- **`Y_n`** where it oscillates. -/
theorem oscY_spec (fma : Bool) {x : Binary64} {z : Binary32} {n : BitVec 32} (hx : Xs x) (fz : F32.Fin32 z)
    (vz : |F32.val z| = val x) (n2 : 2 ≤ n.toNat) (ht : tstF (s2F x (nF n)) (nF n * nF n) = true) :
    let v := oscF fma (phHI Mathri.Real.piLo 129) (phMID Mathri.Real.piLo 129) true x (nF n) (nF n * nF n) (s2F x (nF n))
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) n
    Fin64 v ∧ |val v - sN (yR 0) (yR 1) n.toNat (val x)| ≤ 1 / 10 ^ 8 * (|sN (yR 0) (yR 1) n.toNat (val x)| + 2 * |dN (yR 0) (yR 1) n.toNat (val x)|) := by
  refine osc_core fma true hx fz vz n2 ht fun X hX x0 hN hu hg => ?_
  subst hX
  have h1 := osc_y n2 BesselN.pz BesselN.qz (by norm_num) res_cert (by norm_num) x0 hN hu hg
  have h2 := osc_dy n2 BesselN.pz BesselN.qz (by norm_num) res_cert (by norm_num) (by norm_num) x0 hN hu hg
  rw [show dY true = -(Real.pi / 4) - Real.pi / 2 by simp [dY]]
  push_cast at h1 h2
  exact ⟨h1, h2⟩

end Mathri.Special.BesselN.F32
