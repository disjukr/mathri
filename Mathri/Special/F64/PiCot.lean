/-
`π·cot(πa)` as a pair of doubles for `2^-60 ≤ a < 2^52`, `2a` not an integer (`piCot`, `piCot_spec`): `v = a - n`, `n` the
nearest integer, is exact (`fracN`), `v = K/128 + t` is `tanpi`'s reduction, and `cot(πv) = -tan(π(v + 1/2))` is the kernel
of the binary64 `tanpi` at `K + 64`: `Mathri.Pi.tauKer` with FMA (`b`), `Mathri.Pi.tanKerN` without.
-/
module

public import Mathri.Special.F64.PairSum
public import Mathri.Pi.F64.TauFn
public import Mathri.Pi.F64.NoFma.TauRow
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Tgamma.F64.Red
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Pi Mathri.Sin Mathri.Tan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `2^52`, `-π` and its low part. -/
def w2p52 : ℕ := 0x4330000000000000
def wNPi : ℕ := 0xc00921fb54442d18
def wNPiL : ℕ := 0xbca1a62633145c07

/-- `a` less the nearest integer, for `0 ≤ a ≤ 2^52`. -/
def fracN (a : Binary64) : Binary64 := a - ((a + d64 w2p52) - d64 w2p52)

private theorem w2p52_spec : Fin64 (d64 w2p52) ∧ val (d64 w2p52) = 2 ^ 52 := by
  have := of_decodes (w := w2p52) (q := 2 ^ 52) (by decide +kernel)
  push_cast at this; exact this

/-- **The reduction**, exact. -/
theorem fracN_spec {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 2 ^ 52) :
    ∃ n : ℤ, |val a - n| ≤ 1 / 2 ∧ Fin64 (fracN a) ∧ val (fracN a) = val a - n := by
  obtain ⟨fC, vC⟩ := w2p52_spec
  obtain ⟨fk, vk⟩ := add_ok fa fC (by rw [vC, abs_of_nonneg (by positivity)]; norm_num at h1 ⊢; linarith only [h1])
  rw [vC] at vk
  set w := val a + 2 ^ 52 with hw
  have hn0 : |((round w : ℤ) : ℝ) - w| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round w
  have hrw : |(round w : ℤ)| ≤ 2 ^ 53 := by
    rw [abs_le] at hn0
    have h2 : ((round w : ℤ) : ℝ) < 2 ^ 53 + 1 := by linarith only [hn0.2, h1, hw]
    have h3 : (0 : ℝ) < ((round w : ℤ) : ℝ) := by linarith only [hn0.1, h0, hw]
    have h2' : (round w : ℤ) < 2 ^ 53 + 1 := by exact_mod_cast h2
    have h3' : (0 : ℤ) < round w := by exact_mod_cast h3
    rw [abs_le]; constructor <;> omega
  have hg : OnGrid ((round w : ℤ) : ℝ) := by simpa using onGrid_of_int_le (round w) 0 hrw (by norm_num)
  have e1 : |val (a + d64 w2p52) - w| ≤ 1 / 2 := by rw [vk]; exact (round_nearest hg w).trans hn0
  have g52 : OnGrid ((2 : ℝ) ^ 52) := by simpa using onGrid_of_int 1 52 (by norm_num) (by norm_num)
  have lo : 2 ^ 52 ≤ val (a + d64 w2p52) := by rw [vk]; exact rn_ge g52 (by linarith only [h0, hw])
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (a + d64 w2p52) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fk) 52 (by rw [abs_of_nonneg (by linarith only [lo])]; exact_mod_cast lo)
    exact ⟨n, by rw [hn]; norm_num⟩
  have e2 := abs_le.1 e1
  have hM : |((N - 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith only [e2.1, e2.2, h0, h1, hw]
  have hMe : (N : ℝ) - 2 ^ 52 = ((N - 2 ^ 52 : ℤ) : ℝ) := by push_cast; ring
  obtain ⟨fr, vr⟩ := sub_ex fk fC (by rw [hN, vC, hMe]; exact onGrid_int _ (by exact_mod_cast hM))
    (by rw [hN, vC, hMe]; exact hM.le.trans (by norm_num))
  rw [hN, vC, hMe] at vr
  have hd : |val a - (N - 2 ^ 52 : ℤ)| ≤ 1 / 2 := by
    push_cast; rw [← hN, abs_le]; constructor <;> linarith only [e2.1, e2.2, hw]
  obtain ⟨f, v⟩ := Mathri.Tgamma.sub_rint_exact fa fr vr hd
  exact ⟨_, hd, f, v⟩

/-! ## The pair -/

/-- `tan(iπ/128 + tπ)`, as a pair. -/
def tanP (b : Bool) (T W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  if b then ((tauKer T i t).1, (tauKer T i t).2.1 * (tauKer T i t).2.2) else tanKerN W i t

/-- `π·cot(πv)`. -/
def piCot (b : Bool) (T W : List (BitVec 64)) (v : Binary64) : Binary64 × Binary64 :=
  let r := tanP b T W (ppIdx (ppRed45 v).2 + 64#32) (ppRed45 v).1
  let c := r.1 * d64 wNPi
  let e := mulE b r.1 (d64 wNPi) c
  (c, if b then ExecFloat.Binary.fma r.1 (d64 wNPiL) (ExecFloat.Binary.fma r.2 (d64 wNPi) e)
    else r.1 * d64 wNPiL + (r.2 * d64 wNPi + e))

private theorem tanP_spec (b : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ} {t : Binary64} {v : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ)) (hv : v = Real.tan (K * Real.pi / 128 + val t * Real.pi))
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + val t * Real.pi)|)
    (h1 : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + val t * Real.pi)|) :
    Fin64 (tanP b T.ws W i t).1 ∧ Fin64 (tanP b T.ws W i t).2 ∧
      |val (tanP b T.ws W i t).1 + val (tanP b T.ws W i t).2 - v| ≤ 219 / 2 ^ 69 * |v| ∧
      |val (tanP b T.ws W i t).2| ≤ 1 / 2 ^ 41 * |v| ∧ 1 / 2 ^ 61 ≤ |v| ∧ |v| ≤ 2 ^ 61 := by
  have hcp : 0 < |Real.cos (K * Real.pi / 128 + val t * Real.pi)| := lt_of_lt_of_le (by norm_num) h1
  have hm : |v| * |Real.cos (K * Real.pi / 128 + val t * Real.pi)| =
      |Real.sin (K * Real.pi / 128 + val t * Real.pi)| := by
    rw [hv, Real.tan_eq_sin_div_cos, abs_div, div_mul_cancel₀ _ hcp.ne']
  have hv0 := abs_nonneg v
  have lo : 1 / 2 ^ 61 ≤ |v| := by
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (K * Real.pi / 128 + val t * Real.pi)) hv0
    linarith only [this, hm, h0]
  have up : |v| ≤ 2 ^ 61 := by
    have := mul_le_mul_of_nonneg_left h1 hv0
    linarith only [this, hm, Real.abs_sin_le_one (K * Real.pi / 128 + val t * Real.pi)]
  cases b
  · have H := tanKerN_spec hok hcr hW hi ft ht hz hv h0 h1
    simp only [tanP, Bool.false_eq_true, ite_false]
    exact ⟨H.fq, H.fl, H.h1, H.h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hv0), lo, up⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := tauKer_spec hok hcr hw hi ft ht hz h0 h1
    rw [← hv] at g4 g5
    simp only [tanP, ite_true]
    obtain ⟨f, e⟩ := mul_ok g2 g3 (by linarith only [g5, up])
    have er := rn_err (val (tauKer T.ws i t).2.1 * val (tauKer T.ws i t).2.2)
    rw [← e] at er
    refine ⟨g1, f, ?_, ?_, lo, up⟩
    · obtain ⟨a1, a2⟩ := abs_le.1 g4
      obtain ⟨b1, b2⟩ := abs_le.1 er
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, g5, lo]
    · have := abs_le_of_sub er
      linarith only [this, g5, lo]

private theorem npi_spec : Fin64 (d64 wNPi) ∧ Fin64 (d64 wNPiL) ∧
    |val (d64 wNPi) + val (d64 wNPiL) + Real.pi| ≤ 1 / 2 ^ 94 ∧ |val (d64 wNPi)| ≤ 22 / 7 ∧ 1 ≤ |val (d64 wNPi)| ∧
    |val (d64 wNPiL)| ≤ 1 / 2 ^ 52 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wNPi) (q := -(7074237752028440 / 2 ^ 51)) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wNPiL) (q := -(4967757600021511 / 2 ^ 105)) (by decide +kernel)
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · rw [show val (d64 wNPi) = _ from v1, show val (d64 wNPiL) = _ from v2]
    push_cast
    rw [abs_le]
    constructor <;> linarith only [Mathri.Real.pi_mem96.1, Mathri.Real.pi_mem96.2]
  all_goals first | rw [show val (d64 wNPi) = _ from v1] | rw [show val (d64 wNPiL) = _ from v2]
  all_goals push_cast; norm_num [abs_div]

/-- The product with `-π`, on real numbers. -/
private theorem npi_real {h l τ P Q c e m y : ℝ} (hT : |h + l - τ| ≤ 219 / 2 ^ 69 * |τ|) (hl : |l| ≤ 1 / 2 ^ 41 * |τ|)
    (hτ : 1 / 2 ^ 61 ≤ |τ|) (hP : |P + Q + Real.pi| ≤ 1 / 2 ^ 94) (hP1 : |P| ≤ 22 / 7) (hQ : |Q| ≤ 1 / 2 ^ 52)
    (he : |e - (h * P - c)| ≤ |h * P| / 2 ^ 105 + 1 / 2 ^ 199) (hc : |c - h * P| ≤ |h * P| / 2 ^ 53 + 1 / 2 ^ 200)
    (hm : |m - (l * P + e)| ≤ (|l * P| + |l * P + e|) / 2 ^ 52 + 1 / 2 ^ 198)
    (hy : |y - (h * Q + m)| ≤ (|h * Q| + |h * Q + m|) / 2 ^ 52 + 1 / 2 ^ 198) :
    |c + y - -Real.pi * τ| ≤ 220 / 2 ^ 69 * |Real.pi * τ| ∧ |y| ≤ 1 / 2 ^ 40 * |Real.pi * τ| := by
  have hπ : |Real.pi * τ| = Real.pi * |τ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have π1 := Real.pi_gt_d4
  have hτ0 := abs_nonneg τ
  have hπ2 : 314 / 100 * |τ| ≤ Real.pi * |τ| := mul_le_mul_of_nonneg_right (by linarith only [π1]) hτ0
  have hh : |h| ≤ (1 + 1 / 2 ^ 40) * |τ| := by
    have a := abs_le_of_sub hT
    have b := abs_sub (h + l) l
    rw [add_sub_cancel_right] at b
    linarith only [a, b, hl, hτ0]
  have hhP : |h * P| ≤ 4 * |τ| := by
    rw [abs_mul]; have := mul_le_mul hh hP1 (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have hhQ : |h * Q| ≤ 1 / 2 ^ 51 * |τ| := by
    rw [abs_mul]; have := mul_le_mul hh hQ (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have hlP : |l * P| ≤ 4 / 2 ^ 41 * |τ| := by
    rw [abs_mul]; have := mul_le_mul hl hP1 (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have he1 : |e| ≤ 5 / 2 ^ 53 * |τ| := by
    have a := abs_le_of_sub he
    rw [abs_sub_comm (h * P)] at a
    linarith only [a, hc, hhP, hτ]
  have hle := abs_add_le (l * P) e
  have hm1 := abs_le_of_sub hm
  have hqm := abs_add_le (h * Q) m
  have hy1 := abs_le_of_sub hy
  have hy2 : |y| ≤ 5 / 2 ^ 41 * |τ| := by linarith only [hy1, hqm, hm1, hle, he1, hlP, hhQ, hτ, hτ0]
  rw [hπ]
  refine ⟨?_, by linarith only [hy2, hπ2, hτ0]⟩
  have hTπ : |(h + l - τ) * Real.pi| ≤ 219 / 2 ^ 69 * (Real.pi * |τ|) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right hT Real.pi_pos.le; linarith only [this]
  have hPQ : |h * (P + Q + Real.pi)| ≤ 2 / 2 ^ 94 * |τ| := by
    rw [abs_mul]; have := mul_le_mul hh hP (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have hlQ : |l * (P + Real.pi)| ≤ 2 / 2 ^ 92 * |τ| := by
    have a : |P + Real.pi| ≤ 1 / 2 ^ 51 := by
      have := abs_sub (P + Q + Real.pi) Q
      rw [show P + Q + Real.pi - Q = P + Real.pi by ring] at this
      linarith only [this, hP, hQ]
    rw [abs_mul]; have := mul_le_mul hl a (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have e0 : c + y - -Real.pi * τ = (y - (h * Q + m)) + (m - (l * P + e)) + (e - (h * P - c)) +
      h * (P + Q + Real.pi) + l * (P + Real.pi) - (h + l - τ) * Real.pi := by ring
  rw [e0]
  refine (abs_sub _ _).trans ?_
  have t1 := abs_add_le ((y - (h * Q + m)) + (m - (l * P + e)) + (e - (h * P - c)) + h * (P + Q + Real.pi)) (l * (P + Real.pi))
  have t2 := abs_add_le ((y - (h * Q + m)) + (m - (l * P + e)) + (e - (h * P - c))) (h * (P + Q + Real.pi))
  have t3 := abs_add_le ((y - (h * Q + m)) + (m - (l * P + e))) (e - (h * P - c))
  have t4 := abs_add_le (y - (h * Q + m)) (m - (l * P + e))
  linarith only [t1, t2, t3, t4, hy, hm, he, hTπ, hPQ, hlQ, hqm, hm1, hle, he1, hlP, hhQ, hhP, hτ, hτ0, hπ2]

/-- **The pair** against `π·cot(πv)`, written as `π·tan(π/2 - πv)`. -/
theorem piCot_spec (b : Bool) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {v : Binary64} (fv : Fin64 v) (h0 : 1 / 2 ^ 60 ≤ |val v|)
    (h1 : |val v| ≤ 1 / 2) (h2 : ∀ n : ℤ, 2 * val v ≠ n) {B : ℝ} (hB : B = Real.pi * Real.tan (Real.pi * -val v + Real.pi / 2)) :
    Fin64 (piCot b T.ws W v).1 ∧ Fin64 (piCot b T.ws W v).2 ∧
      |val (piCot b T.ws W v).1 + val (piCot b T.ws W v).2 - B| ≤ 220 / 2 ^ 69 * |B| ∧
      |val (piCot b T.ws W v).2| ≤ 1 / 2 ^ 40 * |B| ∧ |B| ≤ 2 ^ 63 := by
  have h0' : (2 : ℝ) ^ (-60 : ℤ) ≤ |val v| := by norm_num at h0 ⊢; exact h0
  obtain ⟨K, -, hi, ft, vt, ht, hz⟩ := ppRed45_spec fv h0' (lt_of_le_of_lt h1 (by norm_num))
  have hi' := Mathri.Cos.idx_add64 hi
  set t := (ppRed45 v).1
  set i := ppIdx (ppRed45 v).2 + 64#32
  have ha : ((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi = Real.pi * val v + Real.pi / 2 := by
    rw [vt]; push_cast; ring
  have hs : 1 / 2 ^ 61 ≤ |Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi)| := by
    rw [ha, Real.sin_add_pi_div_two]
    exact cos_pi_lower64_signed (onGrid_val fv) fun n h => h2 (2 * n + 1) (by rw [h]; push_cast; ring)
  have hc : 1 / 2 ^ 61 ≤ |Real.cos (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi)| := by
    rw [ha, Real.cos_add_pi_div_two, abs_neg]
    exact sin_pi_lower64_signed (onGrid_val fv) h0' fun n h => h2 (2 * n) (by rw [h]; push_cast; ring)
  obtain ⟨f1, f2, e1, e2, e3, e4⟩ := tanP_spec b hok hcr hw hW hi' ft ht hz rfl hs hc
  rw [ha] at e1 e2 e3 e4
  have eB : B = -Real.pi * Real.tan (Real.pi * val v + Real.pi / 2) := by
    rw [hB, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, mul_neg, Real.cos_neg, Real.sin_neg, neg_neg, div_neg]; ring
  obtain ⟨g1, g2, p1, p2, p3, p4⟩ := npi_spec
  set τ := Real.tan (Real.pi * val v + Real.pi / 2)
  have eBa : |B| = |Real.pi * τ| := by rw [eB, neg_mul, abs_neg]
  have hBu : |B| ≤ 2 ^ 63 := by
    rw [eBa, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul (Real.pi_lt_d2.le) e4 (abs_nonneg _) (by norm_num); linarith only [this]
  unfold piCot
  dsimp only
  set h := (tanP b T.ws W i t).1
  set l := (tanP b T.ws W i t).2
  have hτ0 := abs_nonneg τ
  have hh : |val h| ≤ (1 + 1 / 2 ^ 40) * |τ| := by
    have a := abs_le_of_sub e1
    have b := abs_sub (val h + val l) (val l)
    rw [add_sub_cancel_right] at b
    linarith only [a, b, e2, hτ0]
  have hhl : 1 / 2 ^ 62 ≤ |val h| := by
    have a := abs_sub_abs_le_abs_sub τ (val h + val l)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val h) (val l)
    linarith only [a, b, e1, e2, e3]
  have hhP : |val h * val (d64 wNPi)| ≤ 4 * |τ| := by
    rw [abs_mul]; have := mul_le_mul hh p2 (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  obtain ⟨fc, fe, ec, ee⟩ := mulE_spec b f1 g1 (le_trans (by norm_num) hhl) (hh.trans (by norm_num at e4 ⊢; linarith only [e4]))
    (le_trans (by norm_num) p3) (p2.trans (by norm_num)) (by linarith only [hhP, e4])
  set c := h * d64 wNPi
  set e := mulE b h (d64 wNPi) c
  have hhQ : |val h * val (d64 wNPiL)| ≤ |τ| := by
    rw [abs_mul]; have := mul_le_mul hh p4 (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have hlP : |val l * val (d64 wNPi)| ≤ |τ| := by
    rw [abs_mul]; have := mul_le_mul e2 p2 (abs_nonneg _) (by positivity); linarith only [this, hτ0]
  have he1 : |val e| ≤ |τ| := by
    have a := abs_le_of_sub ee
    rw [abs_sub_comm (val h * _)] at a
    linarith only [a, ec, hhP, e3]
  have hle := abs_add_le (val l * val (d64 wNPi)) (val e)
  rw [eBa, eB]
  suffices H : ∃ m y : Binary64, Fin64 y ∧
      (if b then ExecFloat.Binary.fma h (d64 wNPiL) (ExecFloat.Binary.fma l (d64 wNPi) e)
        else h * d64 wNPiL + (l * d64 wNPi + e)) = y ∧
      |val m - (val l * val (d64 wNPi) + val e)| ≤
        (|val l * val (d64 wNPi)| + |val l * val (d64 wNPi) + val e|) / 2 ^ 52 + 1 / 2 ^ 198 ∧
      |val y - (val h * val (d64 wNPiL) + val m)| ≤
        (|val h * val (d64 wNPiL)| + |val h * val (d64 wNPiL) + val m|) / 2 ^ 52 + 1 / 2 ^ 198 by
    obtain ⟨m, y, fy, ey, hm, hy⟩ := H
    rw [ey]
    obtain ⟨r1, r2⟩ := npi_real e1 e2 e3 p1 p2 p4 ee ec hm hy
    exact ⟨fc, fy, r1, r2, by rw [← eBa]; exact hBu⟩
  have z1 := abs_nonneg (val l * val (d64 wNPi))
  have z2 := abs_nonneg (val h * val (d64 wNPiL))
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
  cases b
  · obtain ⟨fa, va⟩ := mul_ok f2 g1 (by linarith only [hlP, e4])
    have ea := rn_err (val l * val (d64 wNPi)); rw [← va] at ea
    have ha1 := abs_le_of_sub ea
    have hs1 := abs_add_le (val (l * d64 wNPi)) (val e)
    obtain ⟨fm, vm⟩ := add_ok fa fe (by linarith only [hs1, ha1, hlP, he1, e4])
    have em := rn_err (val (l * d64 wNPi) + val e); rw [← vm] at em
    have hm1 := abs_le_of_sub em
    obtain ⟨fb, vb⟩ := mul_ok f1 g2 (by linarith only [hhQ, e4])
    have eb := rn_err (val h * val (d64 wNPiL)); rw [← vb] at eb
    have hb1 := abs_le_of_sub eb
    have hs2 := abs_add_le (val (h * d64 wNPiL)) (val (l * d64 wNPi + e))
    obtain ⟨fy, vy⟩ := add_ok fb fm (by linarith only [hs2, hb1, hm1, hs1, ha1, hlP, he1, hhQ, e4])
    have ey := rn_err (val (h * d64 wNPiL) + val (l * d64 wNPi + e)); rw [← vy] at ey
    refine ⟨l * d64 wNPi + e, _, fy, rfl, ?_, ?_⟩
    · have t := abs_add_le (val (l * d64 wNPi + e) - (val (l * d64 wNPi) + val e)) (val (l * d64 wNPi) - val l * val (d64 wNPi))
      rw [show val (l * d64 wNPi + e) - (val (l * d64 wNPi) + val e) + (val (l * d64 wNPi) - val l * val (d64 wNPi)) =
        val (l * d64 wNPi + e) - (val l * val (d64 wNPi) + val e) by ring] at t
      have t2 := abs_add_le (val l * val (d64 wNPi) + val e) (val (l * d64 wNPi) - val l * val (d64 wNPi))
      rw [show val l * val (d64 wNPi) + val e + (val (l * d64 wNPi) - val l * val (d64 wNPi)) =
        val (l * d64 wNPi) + val e by ring] at t2
      linarith only [t, t2, em, ea, abs_nonneg (val l * val (d64 wNPi) + val e), z1]
    · set m := l * d64 wNPi + e
      have t := abs_add_le (val (h * d64 wNPiL + m) - (val (h * d64 wNPiL) + val m)) (val (h * d64 wNPiL) - val h * val (d64 wNPiL))
      rw [show val (h * d64 wNPiL + m) - (val (h * d64 wNPiL) + val m) + (val (h * d64 wNPiL) - val h * val (d64 wNPiL)) =
        val (h * d64 wNPiL + m) - (val h * val (d64 wNPiL) + val m) by ring] at t
      have t2 := abs_add_le (val h * val (d64 wNPiL) + val m) (val (h * d64 wNPiL) - val h * val (d64 wNPiL))
      rw [show val h * val (d64 wNPiL) + val m + (val (h * d64 wNPiL) - val h * val (d64 wNPiL)) =
        val (h * d64 wNPiL) + val m by ring] at t2
      linarith only [t, t2, ey, eb, abs_nonneg (val h * val (d64 wNPiL) + val m), z2]
  · have fm : Fin64 (ExecFloat.Binary.fma l (d64 wNPi) e) := fma_fin f2 g1 fe (by linarith only [hle, hlP, he1, e4, big])
    have em := rn_err (val l * val (d64 wNPi) + val e); rw [← fma_val fm] at em
    have hm1 := abs_le_of_sub em
    have hs2 := abs_add_le (val h * val (d64 wNPiL)) (val (ExecFloat.Binary.fma l (d64 wNPi) e))
    have fy : Fin64 (ExecFloat.Binary.fma h (d64 wNPiL) (ExecFloat.Binary.fma l (d64 wNPi) e)) :=
      fma_fin f1 g2 fm (by linarith only [hs2, hm1, hle, hlP, he1, hhQ, e4, big])
    have ey := rn_err (val h * val (d64 wNPiL) + val (ExecFloat.Binary.fma l (d64 wNPi) e)); rw [← fma_val fy] at ey
    refine ⟨ExecFloat.Binary.fma l (d64 wNPi) e, _, fy, rfl, ?_, ?_⟩
    · linarith only [em, z1, abs_nonneg (val l * val (d64 wNPi) + val e)]
    · linarith only [ey, z2, abs_nonneg (val h * val (d64 wNPiL) + val (ExecFloat.Binary.fma l (d64 wNPi) e))]

/-! ## The program -/

/-- `tanP`, on `[t, i, …]`. -/
def tanPIR (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  if b then .unpack (names := ["q0", "rr", "inv"])
    (.call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_tan" .hot (tauKerIR T) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    (.tcons (v# 2) (.tcons (.mul64 (v# 1) (v# 0)) .tnil))
  else .call (ps := [.u32, .f64]) (params := ["i", "t"]) "pi64_tan_nf" .hot (tanKerNIR W) (.tcons (v# 1) (.tcons (v# 0) .tnil))

theorem tanPIR_eval (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} (t : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (tanPIR b T W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons i ρ)) =
      ((tanP b T W i t).1, (tanP b T W i t).2, ()) := by
  cases b
  · simp only [tanPIR, tanP, Bool.false_eq_true, ite_false]
    exact tanKerNIR_eval W i t
  · simp only [tanPIR, tanP, ite_true]
    have h := tauKerIR_eval T i t
    show (Exp.evalP _ (.tcons (v# 2) (.tcons (.mul64 (v# 1) (v# 0)) .tnil)) (Env.pushT ((tauKerIR T).evalP _ (.cons t (.cons i .nil))) _)) = _
    rw [h]; rfl

/-- `piCot`, on `[v, …]`. -/
def piCotIR (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "v = K/128 + t exactly, |t| <= 1/256; cot(pi*v) = -tan(pi*(K + 64)/128 + pi*t).") <|
  .let_ "kf" (.add64 (v# 0) (.f64 wC45)) <|
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC45))) <|
  .let_ "i" (.iadd (.trunc (.bits64 (v# 1))) (.word 64#32)) <|
  .let_ "u" (v# 1) <|
  .unpack (names := ["h", "l"]) (tanPIR b T W) <|
  -- [l, h, u, i, t, kf, v, …]
  .note (.rem "\nThe product with -pi, as c + y.") <|
  .let_ "c" (.mul64 (v# 1) (.f64 wNPi)) <|
  .let_ "e" (mulEIR b (v# 2) (.f64 wNPi) (v# 0)) <|
  .tcons (v# 1) (.tcons (if b then .fma64 (v# 3) (.f64 wNPiL) (.fma64 (v# 2) (.f64 wNPi) (v# 0))
    else .add64 (.mul64 (v# 3) (.f64 wNPiL)) (.add64 (.mul64 (v# 2) (.f64 wNPi)) (v# 0))) .tnil)

theorem piCotIR_eval (b : Bool) (T W : List (BitVec 64)) {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (piCotIR b T W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
      ((piCot b T W v).1, (piCot b T W v).2, ()) := by
  cases b <;>
  · simp only [piCotIR, Exp.evalP, Env.get, tanPIR_eval, Env.pushT, List.reverseAux, mulEIR_eval, Bool.false_eq_true, ite_false, ite_true]
    rfl

end Mathri.Special.F64
