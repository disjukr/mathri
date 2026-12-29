/-
The last step (`rotF_ok`): `p`, `q` turned by the phase `s` in half turns, times the amplitude `√(2u/π)`.
-/
module

public import Mathri.Special.BesselN.F32.OscPoly
public import Mathri.Special.BesselN.F32.OscArg
public import Mathri.Special.BesselN.F32.OscRel
public import Mathri.Special.BesselN.F32.OscSf
import Mathri.Special.BesselN.F32.RowsErr
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.Poly Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 Mathri.Special.RiemannZeta FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Tgamma (wMagic)

set_option exponentiation.threshold 2000

private theorem co_l1 : wordsOK 120 OscData.coW (OscData.coW.map (wz 120)) = true ∧ dl (OscData.coW.map (wz 120)) ≤ 2 ^ 130 := by decide +kernel
private theorem si_l1 : wordsOK 120 OscData.siW (OscData.siW.map (wz 120)) = true ∧ dl (OscData.siW.map (wz 120)) ≤ 2 ^ 130 := by decide +kernel

/-- A polynomial in the rounded square. -/
private theorem po_ok (fma : Bool) {W : List ℕ} (h : wordsOK 120 W (W.map (wz 120)) = true ∧ dl (W.map (wz 120)) ≤ 2 ^ 130)
    (hf : (∀ c ∈ fls W, Fin64 c) ∧ absF (fls W) ≤ 2 ^ 10) (hl : (fls W).length ≤ 2 ^ 3) {z : Binary64} (fz : Fin64 z) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4)
    (hz : |val z - t| ≤ 1 / 2 ^ 54) : Fin64 (poF fma 3 W z) ∧ |val (poF fma 3 W z) - pvF (fls W) t| ≤ 12 / 10 ^ 12 := by
  have z1 : |val z| ≤ 1 := by
    rw [abs_le] at hz ⊢; norm_num at hz ⊢; constructor <;> linarith only [hz.1, hz.2, t0, t1]
  obtain ⟨f, e⟩ := est5 fma fz z1 (k := 3) (by norm_num) hf.1 hl (hf.2.trans (by norm_num))
  obtain ⟨-, w, -⟩ := wordsOK_spec h.1
  have d := (dl_spec (W.map (wz 120)) z1 (abs_le.2 ⟨by linarith only [t0], by linarith only [t1]⟩ : |t| ≤ 1)).trans
    (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
  rw [← w, ← w, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)] at d
  have h2 : ((dl (W.map (wz 120)) : ℕ) : ℝ) ≤ 2 ^ 130 := by exact_mod_cast h.2
  have n9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have e := e.trans (add_le_add_right n9 _)
  generalize ((dl (W.map (wz 120)) : ℕ) : ℝ) = D at *
  have a := mul_le_mul_of_nonneg_left hf.2 (by positivity : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) / 2 ^ 48)
  refine ⟨f, ?_⟩
  have t := abs_sub_le (val (est .nearest fma (pw5 z) 3 (fls W))) (pvF (fls W) (val z)) (pvF (fls W) t)
  change |val (est .nearest fma (pw5 z) 3 (fls W)) - _| ≤ _
  push_cast at a e
  norm_num at d h2 a e t ⊢; linarith only [d, h2, a, e, t]

private theorem w2pi : Fin64 (f64w 0x3fe45f306dc9c883) ∧ Rl (val (f64w 0x3fe45f306dc9c883)) (2 / Real.pi) 1 := by
  have := w_kap false
  rw [ite_eq_right (by decide), kap, ite_eq_right (by decide)] at this
  exact this

/-- The amplitude, with the sign of `z`'s last bit. -/
private theorem amp_ok {u z : Binary64} {U : ℝ} (fu : Fin64 u) (hu : Rl (val u) U 4) (U1 : 1 / 2 ^ 128 ≤ U) (U2 : U ≤ 1) :
    Fin64 (ampF u z) ∧ ∃ a : ℝ, |a - √(2 / Real.pi * U)| ≤ 1 / 10 ^ 15 * √(2 / Real.pi * U) ∧
      val (ampF u z) = if ExecFloat.Binary.toNatBits z % 2 = 0 then a else -a := by
  have U0 : 0 < U := (by positivity : (0 : ℝ) < 1 / 2 ^ 128).trans_le U1
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have c1 : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [p4]
  have c2 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith only [p3]
  set V := 2 / Real.pi * U with hV
  have V1 : 1 / 2 ^ 130 ≤ V := by
    refine le_trans ?_ (mul_le_mul c1 U1 (by positivity) (by linarith only [c1])); norm_num
  have V0 : 0 < V := (by positivity : (0 : ℝ) < 1 / 2 ^ 130).trans_le V1
  have V2 : V ≤ 1 := (mul_le_mul c2 U2 U0.le zero_le_one).trans (by norm_num)
  have pw : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 130 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, e1⟩ := rl_mul w2pi.1 fu w2pi.2 hu (by norm_num) (by norm_num) (by norm_num) (.inr (by
    rw [abs_of_pos V0]; exact ⟨pw.trans V1, V2.trans (one_le_pow₀ (by norm_num))⟩))
  have s1 : √V ≤ 1 := Real.sqrt_le_one.2 V2
  have s0 : V ≤ √V := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left V0.le V2)
  have sp : 0 < √V := Real.sqrt_pos.2 V0
  obtain ⟨f2, e2⟩ := rl_sqrt f1 e1 (by norm_num) V0 (.inr (by
    rw [abs_of_pos sp]; exact ⟨(pw.trans V1).trans s0, s1.trans (one_le_pow₀ (by norm_num))⟩))
  have b : ampF u z = if ExecFloat.Binary.toNatBits z % 2 = 0 then ExecFloat.Binary.sqrt (f64w 0x3fe45f306dc9c883 * u)
      else -ExecFloat.Binary.sqrt (f64w 0x3fe45f306dc9c883 * u) := by
    have sh : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) <<< 63 = if ExecFloat.Binary.toNatBits z % 2 = 0 then 0#64 else 0x8000000000000000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      split_ifs <;> simp <;> omega
    rw [ampF, sh]
    split_ifs with h
    · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
    · exact sp64_xor_neg _
  refine ⟨?_, val (ExecFloat.Binary.sqrt (f64w 0x3fe45f306dc9c883 * u)), ?_, ?_⟩
  · rw [b]; split_ifs
    · exact f2
    · exact neg_fin f2
  · rw [Rl, abs_of_pos sp] at e2
    exact e2.trans (mul_le_mul_of_nonneg_right (by norm_num) sp.le)
  · rw [b]; split_ifs
    · rfl
    · exact val_neg f2

private theorem cos_half (a : ℝ) (k : ℤ) : Real.cos (Real.pi * a) = (if k % 2 = 0 then 1 else -1) * Real.cos (Real.pi * (a - k)) ∧
    Real.sin (Real.pi * a) = (if k % 2 = 0 then 1 else -1) * Real.sin (Real.pi * (a - k)) := by
  obtain ⟨j, h⟩ : ∃ j : ℤ, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rcases h with rfl | rfl
  · rw [ite_eq_left (by omega), one_mul, one_mul, show Real.pi * a = Real.pi * (a - (2 * j : ℤ)) + j * (2 * Real.pi) by push_cast; ring]
    exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩
  · rw [ite_eq_right (by omega), show Real.pi * a = Real.pi * (a - (2 * j + 1 : ℤ)) + Real.pi + j * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨by ring, by ring⟩

/-- **The rotation** and the amplitude. -/
theorem rotF_ok1 (fma : Bool) {p q u s : Binary64} {U : ℝ} (fp : Fin64 p) (fq : Fin64 q) (fu : Fin64 u) (fs : Fin64 s) (hp : |val p| ≤ 2)
    (hq : |val q| ≤ 1) (hu : Rl (val u) U 4) (U1 : 1 / 2 ^ 128 ≤ U) (U2 : U ≤ 1) (hs : |val s| ≤ 2 ^ 40) :
    Fin64 (rotF fma p q u s) ∧
      |val (rotF fma p q u s) - (val p * Real.cos (Real.pi * val s) - val q * Real.sin (Real.pi * val s)) * √(2 / Real.pi * U)| ≤
        53 / 10 ^ 11 * √(2 / Real.pi * U) := by
  obtain ⟨k, k1, fh, vh, bk⟩ := half_ok fs hs
  obtain ⟨c2, s2⟩ := cos_half (val s) k
  set h := s - (mgF s - f64w wMagic) with hh
  rw [← vh] at k1 c2 s2
  have hz : |val h * val h| ≤ 1 / 4 := by rw [abs_mul]; exact (mul_le_mul k1 k1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fz, vz⟩ := mul_ok fh fh (hz.trans (by norm_num))
  have ez : |val (h * h) - val h ^ 2| ≤ 1 / 2 ^ 54 := by
    have := rn_err (val h * val h)
    rw [vz, sq]; norm_num [-abs_mul] at this hz ⊢; linarith only [this, hz]
  have z1 : val h ^ 2 ≤ 1 / 4 := by rw [sq]; exact (le_abs_self _).trans hz
  obtain ⟨fc, ec⟩ := po_ok fma co_l1 co_fin (by decide) fz (sq_nonneg _) z1 ez
  obtain ⟨fi, ei⟩ := po_ok fma si_l1 si_fin (by decide) fz (sq_nonneg _) z1 ez
  have nc := co_near k1
  have ni := si_near k1
  set C := val (poF fma 3 OscData.coW (h * h)) with hC
  set I := val (poF fma 3 OscData.siW (h * h)) with hI
  have c1 : |C - Real.cos (Real.pi * val h)| ≤ 243 / 10 ^ 12 := by
    have := abs_sub_le C (pvF (fls OscData.coW) (val h ^ 2)) (Real.cos (Real.pi * val h))
    norm_num at this ec nc ⊢; linarith only [this, ec, nc]
  have i1 : |val h * I - Real.sin (Real.pi * val h)| ≤ 34 / 10 ^ 12 := by
    have e1 : |val h * (I - pvF (fls OscData.siW) (val h ^ 2))| ≤ 1 / 2 * (12 / 10 ^ 12) := by
      rw [abs_mul]; exact mul_le_mul k1 ei (abs_nonneg _) (by norm_num)
    have e2 := ni.trans (mul_le_mul_of_nonneg_right k1 (by norm_num))
    have := abs_add_le (val h * (I - pvF (fls OscData.siW) (val h ^ 2))) (val h * pvF (fls OscData.siW) (val h ^ 2) - Real.sin (Real.pi * val h))
    rw [show val h * (I - pvF (fls OscData.siW) (val h ^ 2)) + (val h * pvF (fls OscData.siW) (val h ^ 2) - Real.sin (Real.pi * val h)) =
      val h * I - Real.sin (Real.pi * val h) by ring] at this
    norm_num [-abs_mul] at this e1 e2 ⊢; linarith only [this, e1, e2]
  have aC : |C| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub C (Real.cos (Real.pi * val h))
    have a := Real.abs_cos_le_one (Real.pi * val h)
    norm_num at c1; linarith only [this, c1, a]
  have aI : |I| ≤ 1025 := by
    have a := (pvF_le (h := val h ^ 2) (cs := fls OscData.siW) (abs_le.2 ⟨by linarith only [sq_nonneg (val h)], by linarith only [z1]⟩)).trans si_fin.2
    have := abs_sub_abs_le_abs_sub I (pvF (fls OscData.siW) (val h ^ 2))
    norm_num at ei a; linarith only [this, ei, a]
  -- the products
  have q1 : |val q * val h| ≤ 1 / 2 := by rw [abs_mul]; exact (mul_le_mul hq k1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨f1, v1⟩ := mul_ok fq fh (q1.trans (by norm_num))
  have r1 := rn_err (val q * val h)
  rw [← v1] at r1
  have r1' : |val (q * h) - val q * val h| ≤ 1 / 2 ^ 53 := by norm_num [-abs_mul] at r1 q1 ⊢; linarith only [r1, q1]
  have q2 : |val (q * h)| ≤ 51 / 100 := by
    have := abs_sub_abs_le_abs_sub (val (q * h)) (val q * val h)
    norm_num [-abs_mul] at r1' q1 this ⊢; linarith only [r1', q1, this]
  have q3 : |val (q * h) * I| ≤ 600 := by rw [abs_mul]; exact (mul_le_mul q2 aI (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f2, v2⟩ := mul_ok f1 fi (q3.trans (by norm_num))
  change val (q * h * poF fma 3 OscData.siW (h * h)) = Model.roundAt fmt (val (q * h) * I) at v2
  have r2 := rn_err (val (q * h) * I)
  rw [← v2] at r2
  have q4 : |val (q * h * poF fma 3 OscData.siW (h * h)) - val q * (val h * I)| ≤ 1 / 10 ^ 12 := by
    have e1 : |(val (q * h) - val q * val h) * I| ≤ 1 / 2 ^ 53 * 1025 := by rw [abs_mul]; exact mul_le_mul r1' aI (abs_nonneg _) (by norm_num)
    have := abs_add_le (val (q * h * poF fma 3 OscData.siW (h * h)) - val (q * h) * I) ((val (q * h) - val q * val h) * I)
    rw [show val (q * h * poF fma 3 OscData.siW (h * h)) - val (q * h) * I + (val (q * h) - val q * val h) * I =
      val (q * h * poF fma 3 OscData.siW (h * h)) - val q * (val h * I) by ring] at this
    norm_num [-abs_mul] at r2 q3 e1 this ⊢; linarith only [r2, q3, e1, this]
  have fn := neg_fin f2
  have vn := val_neg f2
  set w := q * h * poF fma 3 OscData.siW (h * h) with hw
  have aw : |val w| ≤ 2 := by
    have e1 : |val q * (val h * I)| ≤ 1001 / 1000 := by
      rw [abs_mul]
      have a := Real.abs_sin_le_one (Real.pi * val h)
      have := abs_sub_abs_le_abs_sub (val h * I) (Real.sin (Real.pi * val h))
      have b : |val h * I| ≤ 1001 / 1000 := by norm_num [-abs_mul] at i1 this ⊢; linarith only [i1, this, a]
      exact (mul_le_mul hq b (abs_nonneg _) zero_le_one).trans (by norm_num)
    have := abs_sub_abs_le_abs_sub (val w) (val q * (val h * I))
    norm_num [-abs_mul] at q4 this e1 ⊢; linarith only [q4, this, e1]
  have M : |val p * C| + |val (-w)| ≤ 5 := by
    rw [vn, abs_neg, abs_mul]
    have := mul_le_mul hp aC (abs_nonneg _) (by norm_num)
    linarith only [this, aw]
  obtain ⟨f3, e3⟩ := ma_ok fma fp fc fn M (by norm_num)
  change |val (maM .nearest fma p (poF fma 3 OscData.coW (h * h)) (-w)) - (val p * C + val (-w))| ≤ _ at e3
  set v := maM .nearest fma p (poF fma 3 OscData.coW (h * h)) (-w) with hv
  rw [vn] at e3
  set c := Real.cos (Real.pi * val h) with hc
  set t := Real.sin (Real.pi * val h) with ht
  have e4 : |val v - (val p * c - val q * t)| ≤ 525 / 10 ^ 12 := by
    have m1 : |val p * (C - c)| ≤ 2 * (243 / 10 ^ 12) := by rw [abs_mul]; exact mul_le_mul hp c1 (abs_nonneg _) (by norm_num)
    have m2 : |val q * (val h * I - t)| ≤ 1 * (34 / 10 ^ 12) := by rw [abs_mul]; exact mul_le_mul hq i1 (abs_nonneg _) (by norm_num)
    rw [abs_le] at e3 m1 m2 q4 ⊢
    norm_num at e3 m1 m2 q4 ⊢
    constructor <;> linarith only [e3.1, e3.2, m1.1, m1.2, m2.1, m2.2, q4.1, q4.2]
  have av : |val v| ≤ 5 := by
    have t1 := abs_add_le (val p * C) (-val w)
    have := abs_sub_abs_le_abs_sub (val v) (val p * C + -val w)
    have m := mul_le_mul hp aC (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at m
    rw [abs_neg] at t1
    norm_num [-abs_mul] at e3 t1 m this ⊢; linarith only [e3, t1, m, aw, this]
  -- the amplitude
  obtain ⟨fa, a, ea, va⟩ := amp_ok (z := mgF s) fu hu U1 U2
  set A := √(2 / Real.pi * U) with hA
  have p4 := Real.pi_lt_four
  have p3 := Real.pi_gt_three
  have V1 : 1 / 2 ^ 130 ≤ 2 / Real.pi * U := by
    refine le_trans ?_ (mul_le_mul (by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [p4] : 1 / 2 ≤ 2 / Real.pi) U1 (by positivity) (by positivity))
    norm_num
  have A1 : 1 / 2 ^ 65 ≤ A := Real.le_sqrt_of_sq_le ((by norm_num : ((1 : ℝ) / 2 ^ 65) ^ 2 = 1 / 2 ^ 130).trans_le V1)
  have A0 : 0 < A := (by positivity : (0 : ℝ) < 1 / 2 ^ 65).trans_le A1
  have A2 : A ≤ 1 := Real.sqrt_le_one.2 ((mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith only [p3] : 2 / Real.pi ≤ 1) U2
    (by linarith only [U1, (by positivity : (0 : ℝ) < 1 / 2 ^ 128)]) zero_le_one).trans (by norm_num))
  have aa : |a| ≤ A * (1001 / 1000) := by
    have := abs_sub_abs_le_abs_sub a A
    rw [abs_of_pos A0] at this
    norm_num at ea; linarith only [this, ea, A0]
  set σ : ℝ := if k % 2 = 0 then 1 else -1 with hσ
  have aσ : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
  have va' : val (ampF u (mgF s)) = σ * a := by
    rw [va, bk, hσ]
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h]
  have pa : |val v * val (ampF u (mgF s))| ≤ A * 6 := by
    rw [va', abs_mul, abs_mul, aσ, one_mul]
    exact (mul_le_mul av aa (abs_nonneg _) (by norm_num)).trans (by linarith only [A0])
  obtain ⟨f5, v5⟩ := mul_ok f3 fa (pa.trans (by linarith only [A2, (by norm_num : (6 : ℝ) ≤ 2 ^ 64)]))
  refine ⟨f5, ?_⟩
  change |val (v * ampF u (mgF s)) - _| ≤ _
  have r5 := rn_err (val v * val (ampF u (mgF s)))
  rw [← v5, va'] at r5
  rw [va'] at pa
  rw [c2, s2]
  have x1 : |val v * σ * (a - A)| ≤ 5 * (1 / 10 ^ 15 * A) := by
    rw [abs_mul, abs_mul, aσ, mul_one]; exact mul_le_mul av ea (abs_nonneg _) (by norm_num)
  have x2 : |(val v - (val p * c - val q * t)) * (σ * A)| ≤ 525 / 10 ^ 12 * A := by
    rw [abs_mul, abs_mul, aσ, one_mul, abs_of_pos A0]; exact mul_le_mul_of_nonneg_right e4 A0.le
  rw [show val (v * ampF u (mgF s)) - (val p * (σ * c) - val q * (σ * t)) * A = (val (v * ampF u (mgF s)) - val v * (σ * a)) + val v * σ * (a - A) +
    (val v - (val p * c - val q * t)) * (σ * A) by ring]
  have t1 := abs_add_le ((val (v * ampF u (mgF s)) - val v * (σ * a)) + val v * σ * (a - A)) ((val v - (val p * c - val q * t)) * (σ * A))
  have t2 := abs_add_le (val (v * ampF u (mgF s)) - val v * (σ * a)) (val v * σ * (a - A))
  refine t1.trans ((add_le_add (t2.trans (add_le_add r5 x1)) x2).trans ?_)
  have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 135 * A := le_trans (by norm_num) (mul_le_mul_of_nonneg_left A1 (by positivity))
  have pa' := div_le_div_of_nonneg_right pa (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  refine (add_le_add (add_le_add (add_le_add pa' this) le_rfl) le_rfl).trans ?_
  norm_num; linarith only [A0]

theorem rotF_ok (fma : Bool) {p q u s : Binary64} {U : ℝ} (fp : Fin64 p) (fq : Fin64 q) (fu : Fin64 u) (fs : Fin64 s) (hp : |val p| ≤ 2)
    (hq : |val q| ≤ 1) (hu : Rl (val u) U 4) (U1 : 1 / 2 ^ 128 ≤ U) (U2 : U ≤ 1 / 8) (hs : |val s| ≤ 2 ^ 40) :
    Fin64 (rotF fma p q u s) ∧
      |val (rotF fma p q u s) - (val p * Real.cos (Real.pi * val s) - val q * Real.sin (Real.pi * val s)) * √(2 / Real.pi * U)| ≤
        53 / 10 ^ 11 * √(2 / Real.pi * U) :=
  rotF_ok1 fma fp fq fu fs hp hq hu U1 (U2.trans (by norm_num)) hs

end Mathri.Special.BesselN.F32
