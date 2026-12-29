/-
**The oscillating region** of the binary32 `jv` and `yv` (`os_ok`): the binary64 value is within `14/10^9·(|f| + 2·|x·f'|)` of `J_v(x)` or `Y_v(x)`,
`v < 0` too.
-/
module

public import Mathri.Special.BesselJV.F32.Part
public import Mathri.Special.BesselJV.F32.OscPh
import Mathri.Special.BesselJV.OscTurn
import Mathri.Special.BesselJV.F32.Cells
import Mathri.Special.BesselJV.F32.Lip
import Mathri.Special.BesselJV.F32.Num
import Mathri.Special.BesselJV.F32.Rug
import Mathri.Special.BesselN.F32.OscPQ
import Mathri.Special.BesselN.F32.OscRot
import Mathri.Special.BesselV.F32.CellAt
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

private theorem wP : Fin64 (f64w 0x40273a92e1600984) ∧ |val (f64w 0x40273a92e1600984) - 10000 / 861| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f, v⟩ := wq_ok (w := 0x40273a92e1600984) (q := 0x173a92e1600984 / 2 ^ 49) (by decide +kernel)
  exact ⟨f, by rw [v, abs_le]; norm_num⟩
private theorem wG : Fin64 (f64w 0x4023e68701460cbc) ∧ |val (f64w 0x4023e68701460cbc) - 2000 / 201| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f, v⟩ := wq_ok (w := 0x4023e68701460cbc) (q := 0x13e68701460cbc / 2 ^ 49) (by decide +kernel)
  exact ⟨f, by rw [v, abs_le]; norm_num⟩

/-- The place `κ·G - 1`. -/
private theorem pl_ok (fma : Bool) {g k : Binary64} (fg : Fin64 g) (fk : Fin64 k) {G κ : ℝ} (hg : BesselN.F32.Rl (val g) G 15) (hk : |val k - κ| ≤ 1 / 2 ^ 49)
    (κ0 : 9 ≤ κ) (κ1 : κ ≤ 12) (G0 : 0 ≤ G) (G1 : G ≤ 1 / 5) (G2 : κ * G ≤ 1995 / 1000) :
    Fin64 (maM .nearest fma g k (f64w 0xbff0000000000000)) ∧ |val (maM .nearest fma g k (f64w 0xbff0000000000000))| ≤ 1 ∧
      |val (maM .nearest fma g k (f64w 0xbff0000000000000)) - (κ * G - 1)| ≤ 1 / 10 ^ 13 := by
  rw [BesselN.F32.Rl, abs_of_nonneg G0] at hg
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  have e : |val g * val k - κ * G| ≤ 50 / 2 ^ 53 := by
    have h1 := mul_le_mul_of_nonneg_right hg (abs_nonneg (val k))
    have h2 := mul_le_mul_of_nonneg_left hk G0
    have h3 : |val k| ≤ 13 := by rw [abs_le]; norm_num at k1 k2 ⊢; constructor <;> linarith only [k1, k2, κ0, κ1]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 15 / 2 ^ 53 * G)
    rw [← abs_mul] at h1
    rw [show val g * val k - κ * G = (val g - G) * val k + G * (val k - κ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul G, abs_of_nonneg G0]
    norm_num [-abs_mul] at h1 h2 h4 ⊢; linarith only [h1, h2, h4, G0, G1]
  have g0 : 0 ≤ val g := by
    have := (abs_le.1 hg).1
    have m := mul_nonneg G0 (by norm_num : (0 : ℝ) ≤ 1 - 15 / 2 ^ 53)
    linarith only [this, m]
  have k0 : 0 ≤ val k := by norm_num at k1 ⊢; linarith only [k1, κ0]
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨f, b, r⟩ := one_ok fma fg fk (mul_nonneg g0 k0) (by norm_num at e2 ⊢; linarith only [e2, G2])
  refine ⟨f, b, ?_⟩
  rw [abs_le] at r ⊢
  norm_num at r e1 e2 ⊢
  constructor <;> linarith only [r.1, r.2, e1, e2, G2]

private theorem lsP : 100 * ls (nP ++ []) ≤ 150 * 2 ^ 120 := by decide +kernel
private theorem lsQ : 100 * ls (nQ ++ []) ≤ 50 * 2 ^ 120 := by decide +kernel

private theorem sz {N : List (List ℤ)} {k : ℕ} (h : 100 * ls N ≤ k * 2 ^ 120) {a b v e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hv : |v - ev2 a b N / 2 ^ 120| ≤ e) :
    |v| ≤ k / 100 + e := by
  have h' : (100 : ℝ) * ls N ≤ k * 2 ^ 120 := by exact_mod_cast h
  have t : |ev2 a b N / 2 ^ 120| ≤ (k : ℝ) / 100 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120), div_le_iff₀ (by positivity)]
    refine (ev2_le ha hb _).trans ?_; linarith only [h']
  linarith only [abs_sub_abs_le_abs_sub v (ev2 a b N / 2 ^ 120), hv, t]

private theorem i2 {m n : ℕ} (h : m ≤ n) : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ m := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- **The oscillating region**: `b = 0`, `v = a` or `b = a`, `v = -a`. -/
theorem os_ok (fma y : Bool) {d m a b v x : Binary64} {z : Binary32} (fd : Fin64 d) (fm : Fin64 m) (fa : Fin64 a) (fb : Fin64 b) (fv : Fin64 v)
    (hv : val b = 0 ∧ val v = val a ∨ val b = val a ∧ val v = -val a) (ed : BesselN.F32.Rl (val d) (val x ^ 2 - val a ^ 2) (304 / 100))
    (em : BesselN.F32.Rl (val m) (val a ^ 2) (101 / 100)) (na : val a = 0 ∨ 1 / 2 ^ 149 ≤ val a) (a2 : val a ≤ 2 ^ 24) (fx : Fin64 x)
    (x0 : 0 < val x) (x1 : val x ≤ 2 ^ 128) (fz : F32.Fin32 z) (vz : |F32.val z| = val x) (S1 : 339995 / 10000 ≤ val x ^ 2 - val a ^ 2)
    (S2 : 25 * val a ^ 4 ≤ (val x ^ 2 - val a ^ 2) ^ 3) {c s : ℝ}
    (hc : c = Real.cos (Real.pi * val b - (if y then Real.pi / 2 else 0))) (hs : s = Real.sin (Real.pi * val b - (if y then Real.pi / 2 else 0))) :
    let w := osV fma (Mathri.Sin.phHI Mathri.Real.piLo 129) (Mathri.Sin.phMID Mathri.Real.piLo 129) y b v a x d m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z))
    Fin64 w ∧ |val w - (c * jV (val a) (val x) - s * yV (val a) (val x))| ≤ 21 / 10 ^ 9 * CV (val a) (val x) c s := by
  intro w
  have a0 : 0 ≤ val a := na.elim (fun h => h.ge) fun h => (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 149).trans h
  have S0 : 0 < val x ^ 2 - val a ^ 2 := by linarith only [S1]
  have xa : val a ^ 2 < val x ^ 2 := by linarith only [S0]
  have S3 : val x ^ 2 - val a ^ 2 ≤ 2 ^ 256 := by
    have := pow_le_pow_left₀ x0.le x1 2
    rw [← pow_mul, show 128 * 2 = 256 from rfl] at this
    linarith only [this, sq_nonneg (val a)]
  have hM : val a ^ 2 = 0 ∨ 1 / 2 ^ 300 ≤ val a ^ 2 ∧ val a ^ 2 ≤ 2 ^ 64 := na.imp (fun h => by rw [h, zero_pow two_ne_zero]) fun h =>
    ⟨(i2 (by norm_num : 298 ≤ 300)).trans ((by rw [div_pow, one_pow, ← pow_mul] : (1 : ℝ) / 2 ^ 298 = (1 / 2 ^ 149) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) h 2)),
      (pow_le_pow_left₀ a0 a2 2).trans (by norm_num)⟩
  obtain ⟨⟨fr, er⟩, ⟨fu, eu⟩, fg, eg⟩ := ug_ok fd fm ed em (by linarith only [S1]) (S3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hM
  have R2 := Real.sq_sqrt S0.le
  have R1 : 58309 / 10000 ≤ √(val x ^ 2 - val a ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [S1])
  have hU : 1 / √(val x ^ 2 - val a ^ 2) = uN (val a ^ 2) (val x) := rfl
  have hG : val a ^ 2 * uN (val a ^ 2) (val x) ^ 3 = gN (val a ^ 2) (val x) := rfl
  have U2 : uN (val a ^ 2) (val x) ≤ 343 / 2000 := by
    rw [← hU]
    have : 2000 / 343 ≤ √(val x ^ 2 - val a ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith only [S1])
    exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
  have G2 : gN (val a ^ 2) (val x) ≤ 1 / 5 := by
    rw [← hG, ← hU]
    generalize √(val x ^ 2 - val a ^ 2) = R at *
    have R0 : 0 < R := by linarith only [R1]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← R2] at S2
    calc _ = val a ^ 4 := by ring
      _ ≤ (R ^ 2) ^ 3 / 25 := by linarith only [S2]
      _ = _ := by ring
  have ph := ph_ok fma y fd fm fa fb fv hv ed em fr er na a2 fx x0 x1 fz vz rfl (by linarith only [R1]) (by rw [hU, hG]; exact G2)
  rw [hU] at eu eg ph
  rw [hG] at eg ph
  have U0 := uN_pos xa
  have G0 : 0 ≤ gN (val a ^ 2) (val x) := gN_nn xa
  have U1 : 1 / 2 ^ 128 ≤ uN (val a ^ 2) (val x) := by
    rw [← hU]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 S0) ((Real.sqrt_le_sqrt S3).trans (le_of_eq ?_))
    rw [show (2 : ℝ) ^ 256 = (2 ^ 128) ^ 2 by rw [← pow_mul]]; exact Real.sqrt_sq (by positivity)
  obtain ⟨ft, t1, et⟩ := pl_ok fma fu wP.1 (eu.mono (by norm_num)) wP.2 (by norm_num) (by norm_num) U0.le (U2.trans (by norm_num)) (by linarith only [U2])
  obtain ⟨fn, n1, en⟩ := pl_ok fma fg wG.1 (eg.mono (by norm_num)) wG.2 (by norm_num) (by norm_num) G0 G2 (by linarith only [G2])
  obtain ⟨fP, eP⟩ := cxF_at fma (sp := spP) (sq := []) (kt := 3) (ku := 4) (by norm_num) (by norm_num) (by decide) pOK.1 (by norm_num) (by norm_num) pOK.2
    (r := 768#32) (r' := 0#32) rfl rfl ft t1 fn n1 et en (by norm_num)
  obtain ⟨fQ, eQ⟩ := cxF_at fma (sp := spQ) (sq := []) (kt := 3) (ku := 4) (by norm_num) (by norm_num) (by decide) qOK.1 (by norm_num) (by norm_num) qOK.2
    (r := 827#32) (r' := 0#32) rfl rfl ft t1 fn n1 et en (by norm_num)
  have eP := eP.trans (by norm_num : _ ≤ (1 / 10 ^ 12 : ℝ))
  have eQ := eQ.trans (by norm_num : _ ≤ (1 / 10 ^ 12 : ℝ))
  have p1 : |10000 / 861 * uN (val a ^ 2) (val x) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [U0, U2]
  have p2 : |2000 / 201 * gN (val a ^ 2) (val x) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [G0, G2]
  have sP := sz (k := 150) lsP p1 p2 eP
  have sQ := sz (k := 50) lsQ p1 p2 eQ
  change |_ - ev2 _ _ (nP ++ []) / 2 ^ 120| ≤ _ at eP
  change |_ - ev2 _ _ (nQ ++ []) / 2 ^ 120| ≤ _ at eQ
  rw [List.append_nil, tP_eq] at eP
  rw [List.append_nil, tQ_eq] at eQ
  obtain ⟨fS, lS, k, e, h1, h2, h3⟩ := ph
  have R := rotF_ok1 fma fP fQ fu fS (sP.trans (by norm_num)) (sQ.trans (by norm_num)) (eu.mono (by norm_num)) U1 (U2.trans (by norm_num)) lS
  refine ⟨R.1, ?_⟩
  have sq2 : √(2 / Real.pi * uN (val a ^ 2) (val x)) = rA * √(uN (val a ^ 2) (val x)) :=
    Real.sqrt_mul (by have := Real.pi_pos; positivity) _
  have R := R.2
  rw [sq2] at R
  rw [hc, hs]
  set ψ := Real.pi * val b - (if y then Real.pi / 2 else 0) with hψ
  refine le_trans (osc_dev a0 x0 xa U2 G2 eP eQ ψ h1 (h2.trans (by norm_num)) (h3.trans (by norm_num)) ?_) (by
    rw [CV]; linarith only [aL_cv (Real.cos ψ * jV (val a) (val x) - Real.sin ψ * yV (val a) (val x)) (Real.cos ψ * jD (val a) (val x) - Real.sin ψ * yD (val a) (val x))])
  refine le_trans (le_of_eq_of_le ?_ R) (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg rA_pos.le (Real.sqrt_nonneg _)))
  have e1 : ∀ p : ℝ, thV (val a) (-(Real.pi / 4)) (val x) + ψ + (Real.pi * p + 2 * Real.pi * k - (thV (val a) (-(Real.pi / 4)) (val x) + ψ)) =
    Real.pi * p + k * (2 * Real.pi) := fun p => by ring
  rw [e1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rfl

end Mathri.Special.BesselJV.F32
