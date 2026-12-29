/-
The arguments of the program below the transition region: `r = √(n² - x²)`, `1/r` and `g = n²/r³` (`arg_all`), and the exponent `η`
(`eta_ok`): its error is at most `257·(η + r) + 30·r + 1` in units of `2^-40`, or both `η` and the value are at least 198.
-/
module

public import Mathri.Special.BesselN.F32.ExpFn
public import Mathri.Special.BesselN.F32.TrnTst
public import Mathri.Special.BesselN.Exp
public import Mathri.Special.BesselN.ExpFin
import Mathri.Special.BesselN.F32.OscTst
import Mathri.Special.BesselN.F32.RowsLog
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselN Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem midp {V : ℝ} {j k : ℕ} (h1 : 1 / 2 ^ j ≤ V) (h2 : V ≤ 2 ^ k) (hj : j ≤ 990) (hk : k ≤ 1000) : Mid V := .inr (by
  rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ j).trans h1)]
  exact ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)).trans h1, h2.trans (pow_le_pow_right₀ (by norm_num) hk)⟩)

private theorem w1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- What the test gives, on the reals. -/
theorem tstE_real {n x : ℝ} (hn : 16 ≤ n) (hx : 0 < x) (h0 : 0 < n ^ 2 - x ^ 2) (h1 : 16 * n ^ 4 ≤ (n ^ 2 - x ^ 2) ^ 3 * (1 + 1 / 2 ^ 41)) :
    x < n ∧ s3 * gE n x ≤ 99 / 100 := by
  have hxn : x < n := by nlinarith only [h0, hn, hx]
  refine ⟨hxn, ?_⟩
  have r0 := rE_pos hx hxn
  have g0 := gE_pos hx hxn
  have e : gE n x * rE n x ^ 3 = n ^ 2 := by rw [gE]; field_simp
  rw [← rE_sq hx hxn] at h1
  have e2 : n ^ 4 = gE n x ^ 2 * (rE n x ^ 2) ^ 3 := by rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, ← e]; ring
  rw [e2] at h1
  have r6 : 0 < (rE n x ^ 2) ^ 3 := by positivity
  have h2 : 16 * gE n x ^ 2 ≤ 1 + 1 / 2 ^ 41 := le_of_mul_le_mul_right (by linarith only [h1]) r6
  have g1 : gE n x ≤ 2501 / 10000 := by
    by_contra c
    have := pow_lt_pow_left₀ (not_le.1 c) (by norm_num) (by norm_num : 2 ≠ 0)
    norm_num at h2 this; linarith only [h2, this]
  have s : s3 ≤ 3915 / 1000 := by rw [s3]; norm_num
  calc _ ≤ 3915 / 1000 * (2501 / 10000) := mul_le_mul s g1 g0.le (by norm_num)
    _ ≤ _ := by norm_num

/-- `r`, `u = 1/r` and `g`. -/
theorem arg_all {x : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat) (hxn : val x < n.toNat) (hr : 49 / 5 ≤ rE n.toNat (val x)) :
    let r := ExecFloat.Binary.sqrt (-(s2F x (nF n)))
    let u := f64w 0x3ff0000000000000 / r
    let g := nF n * nF n * u * (u * u)
    (Fin64 r ∧ Rl (val r) (rE n.toNat (val x)) (26 / 10)) ∧ (Fin64 u ∧ Rl (val u) (1 / rE n.toNat (val x)) (37 / 10)) ∧
      Fin64 g ∧ Rl (val g) (gE n.toNat (val x)) 16 := by
  intro r u g
  obtain ⟨fn, vn⟩ := nF_spec n
  obtain ⟨fs, es⟩ := s2F_err hx n
  have n1 : (16 : ℝ) ≤ n.toNat := by exact_mod_cast n16
  have n2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have S0 : 0 < (n.toNat : ℝ) ^ 2 - val x ^ 2 := by nlinarith only [hx.p, hxn]
  have hR : rE n.toNat (val x) = √((n.toNat : ℝ) ^ 2 - val x ^ 2) := rfl
  have rn : rE n.toNat (val x) ≤ 2 ^ 32 := by
    refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩ : _ ≤ (n.toNat : ℝ)).trans n2
    linarith only [sq_nonneg (val x)]
  have en' : Rl (val (-(s2F x (nF n)))) ((n.toNat : ℝ) ^ 2 - val x ^ 2) (304 / 100) := by
    rw [val_neg fs, Rl, show -val (s2F x (nF n)) - ((n.toNat : ℝ) ^ 2 - val x ^ 2) = -(val (s2F x (nF n)) - (val x ^ 2 - (n.toNat : ℝ) ^ 2)) by ring,
      abs_neg, abs_sub_comm ((n.toNat : ℝ) ^ 2)]
    exact es
  obtain ⟨fr, er⟩ := rl_sqrt (neg_fin fs) en' (by norm_num) S0 (by rw [← hR]; exact midp (j := 0) (by norm_num; linarith only [hr]) rn (by norm_num) (by norm_num))
  rw [← hR] at er
  have r0 := rE_pos hx.p hxn
  have er : Rl (val r) (rE n.toNat (val x)) (26 / 10) := er.mono (by norm_num)
  set R := rE n.toNat (val x)
  have u0 : 1 / 2 ^ 32 ≤ 1 / R := one_div_le_one_div_of_le r0 rn
  have u1 : 1 / R ≤ 1 := by rw [div_le_one r0]; linarith only [hr]
  obtain ⟨fu, eu⟩ := rl_div w1.1 fr (by rw [w1.2]; exact Rl.refl 1) er le_rfl (by norm_num) (by norm_num) (by norm_num) r0.ne'
    (midp (k := 0) u0 (by norm_num at u1 ⊢; exact u1) (by norm_num) (by norm_num))
  have eu : Rl (val u) (1 / R) (37 / 10) := eu.mono (by norm_num)
  have en : Rl (val (nF n)) (n.toNat : ℝ) 0 := by rw [vn]; exact Rl.refl _
  have n3 : (1 : ℝ) ≤ n.toNat * n.toNat := one_le_mul_of_one_le_of_one_le (by linarith only [n1]) (by linarith only [n1])
  have n4 : (n.toNat : ℝ) * n.toNat ≤ 2 ^ 64 := (mul_le_mul n2 n2 (by positivity) (by positivity)).trans (by norm_num)
  obtain ⟨f1, e1⟩ := rl_mul fn fn en en le_rfl (by norm_num) (by norm_num) (midp (j := 0) (by norm_num; exact n3) n4 (by norm_num) (by norm_num))
  have U0 : 0 < 1 / R := by positivity
  have a1 : 1 / 2 ^ 32 ≤ (n.toNat : ℝ) * n.toNat * (1 / R) := u0.trans (le_mul_of_one_le_left U0.le n3)
  have a2 : (n.toNat : ℝ) * n.toNat * (1 / R) ≤ 2 ^ 64 := (mul_le_of_le_one_right (by linarith only [n3]) u1).trans n4
  obtain ⟨f2, e2⟩ := rl_mul f1 fu e1 eu (by norm_num) (by norm_num) (by norm_num) (midp a1 a2 (by norm_num) (by norm_num))
  have b1 : 1 / 2 ^ 64 ≤ 1 / R * (1 / R) := (le_of_eq (by norm_num)).trans (mul_le_mul u0 u0 (by positivity) U0.le)
  have b2 : 1 / R * (1 / R) ≤ 1 := (mul_le_mul u1 u1 U0.le zero_le_one).trans_eq (one_mul 1)
  obtain ⟨f3, e3⟩ := rl_mul fu fu eu eu (by norm_num) (by norm_num) (by norm_num) (midp (k := 0) b1 (by norm_num at b2 ⊢; exact b2) (by norm_num) (by norm_num))
  obtain ⟨f4, e4⟩ := rl_mul f2 f3 e2 e3 (by norm_num) (by norm_num) (by norm_num) (midp (j := 96) (k := 64)
    ((le_of_eq (by norm_num)).trans (mul_le_mul a1 b1 (by positivity) (by positivity)))
    ((mul_le_of_le_one_right (by positivity) b2).trans a2) (by norm_num) (by norm_num))
  refine ⟨⟨fr, er⟩, ⟨fu, eu⟩, f4, ?_⟩
  have e : gE n.toNat (val x) = (n.toNat : ℝ) * n.toNat * (1 / R) * (1 / R * (1 / R)) := by change (n.toNat : ℝ) ^ 2 / R ^ 3 = _; field_simp
  rw [e]; exact e4.mono (by norm_num)

/-- `η ≥ 0`. -/
theorem etaE_nn {n x : ℝ} (hx : 0 < x) (hxn : x < n) : 0 ≤ etaE n x := by
  have r0 := rE_pos hx hxn
  have e := rE_sq hx hxn
  have n0 := hx.trans hxn
  rw [etaE, ← Real.log_div (by positivity) hx.ne']
  set r := rE n x
  have hrn : r < n := by nlinarith only [e, hx, r0, n0]
  have a : 0 ≤ (n + r) / x - 1 := by rw [sub_nonneg, le_div_iff₀ hx]; linarith only [hxn, r0]
  have h := Real.le_log_one_add_of_nonneg a
  rw [add_sub_cancel] at h
  have b : r / n ≤ 2 * ((n + r) / x - 1) / ((n + r) / x - 1 + 2) := by
    rw [show (n + r) / x - 1 = (n + r - x) / x by field_simp, show (n + r - x) / x + 2 = (n + r + x) / x by field_simp; ring, ← mul_div_assoc,
      div_div_div_cancel_right₀ hx.ne', div_le_div_iff₀ n0 (by positivity)]
    nlinarith only [e, mul_pos (sub_pos.2 hxn) r0, mul_self_nonneg (n - x)]
  have := mul_le_mul_of_nonneg_left (b.trans h) n0.le
  rw [mul_div_cancel₀ _ n0.ne'] at this
  linarith only [this]

/-- `n ≤ 33100·r`. -/
private theorem n_le {n x : ℝ} (hx : 0 < x) (hxn : x < n) (n2 : n ≤ 2 ^ 32) (hs : s3 * gE n x ≤ 99 / 100) : n ≤ 33100 * rE n x := by
  have r0 := rE_pos hx hxn
  have e : gE n x * rE n x ^ 3 = n ^ 2 := by rw [gE]; field_simp
  have rn : rE n x ≤ n := Real.sqrt_le_iff.2 ⟨(hx.trans hxn).le, by linarith only [sq_nonneg x]⟩
  have s : 39 / 10 ≤ s3 := by rw [s3]; norm_num
  have g0 := gE_pos hx hxn
  have g : gE n x ≤ 254 / 1000 := by linarith only [hs, mul_le_mul_of_nonneg_right s g0.le]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc n ^ 2 = gE n x * rE n x * rE n x ^ 2 := by rw [← e]; ring
    _ ≤ 254 / 1000 * 2 ^ 32 * rE n x ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul g (rn.trans n2) r0.le (by norm_num)) (by positivity)
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem log_near {q Q : ℝ} (hQ : 0 < Q) (h : |q - Q| ≤ 5 / 2 ^ 53 * Q) : 0 < q ∧ |Real.log q - Real.log Q| ≤ 6 / 2 ^ 53 := by
  have h' := abs_le.1 h
  have q0 : 0 < q := by norm_num at h'; linarith only [h'.1, hQ]
  refine ⟨q0, ?_⟩
  have a := Real.log_le_sub_one_of_pos (div_pos q0 hQ)
  have b := Real.log_le_sub_one_of_pos (div_pos hQ q0)
  rw [Real.log_div q0.ne' hQ.ne'] at a
  rw [Real.log_div hQ.ne' q0.ne'] at b
  have a1 : q / Q ≤ 1 + 5 / 2 ^ 53 := by rw [div_le_iff₀ hQ]; linarith only [h'.2]
  have b1 : Q / q ≤ 1 + 6 / 2 ^ 53 := by rw [div_le_iff₀ q0]; norm_num at h' ⊢; linarith only [h'.1, hQ]
  rw [abs_le]; norm_num at a1 b1 ⊢; constructor <;> linarith only [a, b, a1, b1]

/-- The exponent before the test against 200. -/
private theorem eta0 (fma : Bool) {x r : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat) (hxn : val x < n.toNat)
    (hs : s3 * gE n.toNat (val x) ≤ 99 / 100) (hr : 49 / 5 ≤ rE n.toNat (val x)) (fr : Fin64 r) (er : Rl (val r) (rE n.toNat (val x)) (26 / 10)) :
    let e := maM .nearest fma (nF n) (lg fma ((nF n + r) / x)) (-r)
    Fin64 e ∧ |val e - etaE n.toNat (val x)| ≤
      (257 * (etaE n.toNat (val x) + rE n.toNat (val x)) + 30 * rE n.toNat (val x) + 1) / 2 ^ 40 := by
  intro e
  obtain ⟨fn, vn⟩ := nF_spec n
  have n1 : (16 : ℝ) ≤ n.toNat := by exact_mod_cast n16
  have n2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have n3 : (n.toNat : ℝ) ≤ 4294967296 := by exact_mod_cast n.isLt.le
  have n0 : (0 : ℝ) < n.toNat := by linarith only [n1]
  have r0 := rE_pos hx.p hxn
  have nl := n_le hx.p hxn n2 hs
  have η0 := etaE_nn hx.p hxn
  have x0 := hx.p
  have rn : rE n.toNat (val x) ≤ n.toNat := Real.sqrt_le_iff.2 ⟨n0.le, by linarith only [sq_nonneg (val x)]⟩
  have hη : (n.toNat : ℝ) * Real.log ((n.toNat + rE n.toNat (val x)) / val x) = etaE n.toNat (val x) + rE n.toNat (val x) := by
    rw [etaE, Real.log_div (by positivity) x0.ne']; ring
  have xl : 1 / 2 ^ 149 ≤ val x := by
    rcases sum_grid hx 0 with h | h
    · rw [Int.cast_zero, add_zero] at h; exact absurd h x0.ne'
    · rwa [Int.cast_zero, add_zero, abs_of_pos x0] at h
  set R := rE n.toNat (val x)
  set η := etaE n.toNat (val x)
  set X := val x
  have en : Rl (val (nF n)) (n.toNat : ℝ) (26 / 10) := by rw [vn]; exact (Rl.refl _).mono (by norm_num)
  obtain ⟨f1, e1⟩ := rl_add fn fr en er (by norm_num) n0.le r0.le (midp (j := 0) (k := 33) (by norm_num; linarith only [n1, r0])
    (by norm_num; linarith only [n3, rn]) (by norm_num) (by norm_num))
  have q0 : 1 ≤ (n.toNat + R) / X := by rw [le_div_iff₀ x0]; linarith only [hxn, r0]
  have q1 : (n.toNat + R) / X ≤ 2 ^ 182 := by
    rw [div_le_iff₀ x0]
    have := mul_le_mul_of_nonneg_left xl (by positivity : (0 : ℝ) ≤ 2 ^ 182)
    norm_num at this ⊢; linarith only [this, n3, rn]
  obtain ⟨fq, eq⟩ := rl_div f1 hx.f e1 (Rl.refl _) (by norm_num) le_rfl (by norm_num) (by norm_num) x0.ne'
    (midp (j := 0) (by norm_num; exact q0) q1 (by norm_num) (by norm_num))
  set Q := (n.toNat + R) / X with hQ
  have Q0 : 0 < Q := by linarith only [q0]
  obtain ⟨p0, lq⟩ := log_near Q0 (by have := eq.mono (k' := 5) (by norm_num); rwa [Rl, abs_of_pos Q0] at this)
  have q2 : 1 / 2 ^ 150 ≤ val ((nF n + r) / x) := by
    have := (eq.pos Q0 (by norm_num)).1
    norm_num at this ⊢; linarith only [this, q0]
  obtain ⟨fl, el⟩ := lg_all fma fq q2
  have L0 : 0 ≤ Real.log Q := Real.log_nonneg q0
  set L := Real.log Q
  set l := val (lg fma ((nF n + r) / x))
  set L' := Real.log (val ((nF n + r) / x))
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have dl : |l - L| ≤ 1 / 2 ^ 32 * L + 7 / 2 ^ 53 := by
    have a := abs_sub_abs_le_abs_sub L' L
    rw [abs_of_nonneg L0] at a
    have t := abs_sub_le l L' L
    norm_num at el lq tiny ⊢; linarith only [el, lq, tiny, a, t]
  have dn : |n.toNat * l - (η + R)| ≤ 1 / 2 ^ 32 * (η + R) + 29 / 2 ^ 40 * R := by
    rw [← hη, ← mul_sub, abs_mul, abs_of_pos n0]
    have := mul_le_mul_of_nonneg_left dl n0.le
    norm_num at this nl ⊢; linarith only [this, nl]
  have L1 : L ≤ 2 ^ 182 := (Real.log_le_sub_one_of_pos Q0).trans (by linarith only [q1])
  have ηb : η + R ≤ 2 ^ 214 := by
    rw [← hη]; exact (mul_le_mul n2 L1 L0 (by positivity)).trans (by norm_num)
  rw [Rl, abs_of_pos r0] at er
  have a1 := abs_le.1 dn
  have a2 := abs_le.1 er
  have hM : |val (nF n) * l| + |val (-r)| ≤ 2 * (η + R) + 2 * R := by
    rw [vn, val_neg fr, abs_neg]
    have b1 : |(n.toNat : ℝ) * l| ≤ 2 * (η + R) := by
      rw [abs_le]; norm_num at a1; constructor <;> linarith only [a1.1, a1.2, η0, r0]
    have b2 : |val r| ≤ 2 * R := by rw [abs_le]; norm_num at a2; constructor <;> linarith only [a2.1, a2.2, r0]
    exact add_le_add b1 b2
  have M9 : 2 * (η + R) + 2 * R ≤ 2 ^ 900 := by
    have : (2 : ℝ) ^ 216 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine le_trans ?_ this
    norm_num at ηb ⊢; linarith only [ηb, η0]
  obtain ⟨fe, ee⟩ := ma_ok fma fn fl (neg_fin fr) hM M9
  refine ⟨fe, ?_⟩
  change |val e - _| ≤ _ at ee
  rw [vn, val_neg fr] at ee
  have a3 := abs_le.1 ee
  rw [abs_le]; norm_num at a1 a2 a3 ⊢
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, η0, r0]

private theorem w200 : Fin64 (f64w 0x4069000000000000) ∧ val (f64w 0x4069000000000000) = 200 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4069000000000000) (q := 200) (by decide +kernel)
  exact ⟨f, by rw [f64w, v]; norm_num⟩

/-- **The exponent**: near `η`, or 200 where `η ≥ 198`. -/
theorem eta_ok (fma : Bool) {x r : Binary64} {n : BitVec 32} (hx : Xs x) (n16 : 16 ≤ n.toNat) (hxn : val x < n.toNat)
    (hs : s3 * gE n.toNat (val x) ≤ 99 / 100) (hr : 49 / 5 ≤ rE n.toNat (val x)) (fr : Fin64 r) (er : Rl (val r) (rE n.toNat (val x)) (26 / 10)) :
    Fin64 (etF fma x (nF n) r) ∧ |val (etF fma x (nF n) r)| ≤ 200 ∧ rE n.toNat (val x) ≤ 2 ^ 32 ∧
      (|val (etF fma x (nF n) r) - etaE n.toNat (val x)| ≤ (51900 + 288 * rE n.toNat (val x)) / 2 ^ 40 ∧ etaE n.toNat (val x) ≤ 202 ∨
        val (etF fma x (nF n) r) = 200 ∧ 198 ≤ etaE n.toNat (val x)) := by
  obtain ⟨fe, ee⟩ := eta0 fma hx n16 hxn hs hr fr er
  have η0 := etaE_nn hx.p hxn
  have n2 : (n.toNat : ℝ) ≤ 2 ^ 32 := by exact_mod_cast n.isLt.le
  have r1 : rE n.toNat (val x) ≤ 2 ^ 32 :=
    (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by linarith only [sq_nonneg (val x)]⟩ : _ ≤ (n.toNat : ℝ)).trans n2
  have r0 := rE_pos hx.p hxn
  rw [etF]
  set e := maM .nearest fma (nF n) (lg fma ((nF n + r) / x)) (-r)
  have a := abs_le.1 ee
  norm_num at a r1
  split_ifs with h
  · rw [lt_iff fe w200.1, w200.2] at h
    refine ⟨fe, ?_, by norm_num; exact r1, .inl ⟨?_, by linarith only [a.1, h, r1, η0]⟩⟩
    · rw [abs_le]; constructor <;> linarith only [a.1, a.2, h, r1, η0]
    · refine ee.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith only [a.1, h, r1, η0, r0]
  · rw [lt_iff fe w200.1, w200.2, not_lt] at h
    exact ⟨w200.1, by rw [w200.2]; norm_num, by norm_num; exact r1, .inr ⟨w200.2, by linarith only [a.2, h, r1, η0]⟩⟩

end Mathri.Special.BesselN.F32
