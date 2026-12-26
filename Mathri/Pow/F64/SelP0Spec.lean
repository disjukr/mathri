/-
`p0_spec`, the promise of the kernel of `Mathri.Pow.F64.SelP0Ker` on `|x|`: where its flag is `0`, the value
is within `2^p` ulp of `2^(y·log2|x|)`, and it is `1` exactly for `y = 0` and `|x| = 1`.
-/
module

public import Mathri.Pow.F64.SelP0Ker
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.FastRow
import Mathri.Pow.F64.CR.FastLog
import Mathri.Pow.F64.CR.FastStage
import Mathri.Pow.F64.CR.FastMul
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.Far
import Mathri.Pow.F64.Ops
import Mathri.F64.Ovf
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.TQ
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Exp2 (wSH44 p0TabOK)
open Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddTab4OK ddExpOK ddIn rOf)

set_option exponentiation.threshold 2000

private theorem rn (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 :=
  weaken_η (roundAt_err z)

/-- `log(1 + r)` against `r`. -/
private theorem log_near {r : ℝ} (hr : |r| ≤ 3 / 1024) : |Real.log (1 + r) - r| ≤ 51 / 100 * r ^ 2 := by
  have h1 : |-r| < 1 := by rw [abs_neg]; exact hr.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le h1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg] at h
  norm_num at h
  have d : |r| ^ 3 / (1 - |r|) ≤ 1 / 100 * r ^ 2 := by
    rw [div_le_iff₀ (by linarith only [hr]), show |r| ^ 3 = |r| * r ^ 2 by rw [← sq_abs r]; ring]
    have c : |r| ≤ 1 / 100 * (1 - |r|) := by linarith only [hr]
    refine (mul_le_mul_of_nonneg_right c (sq_nonneg r)).trans (le_of_eq ?_); ring
  have e := h.trans d
  obtain ⟨a, b⟩ := abs_le.1 e
  have s := sq_nonneg r
  rw [abs_le]; constructor <;> nlinarith only [a, b, s]

/-- `sh` against the logarithm: well within `1/400`. -/
theorem sh_near {X : ℝ} (hX : Real.logb 2 X ≠ 0) {r s0 ll : Binary64} (I : Dd.In X r s0 ll)
    (fs : Fin64 (fsSh r s0)) : |val (fsSh r s0) - Real.logb 2 X| ≤ |Real.logb 2 X| / 400 := by
  have c1h : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
    have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hr := I.hr
  have fp : Fin64 (r * d64 wC1h) := mul_fin I.fr c1h.1 (by
    rw [abs_mul, c1h.2]
    have : |val r| * |(3248660424278399 / 2251799813685248 : ℝ)| ≤ 3 / 1024 * 2 :=
      mul_le_mul hr (by norm_num) (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  have vp := mul_val fp
  have vs : val (fsSh r s0) = Model.roundAt fmt (val s0 + val (r * d64 wC1h)) := add_val fs
  have ep := rn (val r * val (d64 wC1h))
  rw [← vp, c1h.2] at ep
  have es := rn (val s0 + val (r * d64 wC1h))
  rw [← vs] at es
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have l0 : (0 : ℝ) < Real.log 2 := by linarith only [l1]
  have cl : |3248660424278399 / 2251799813685248 * Real.log 2 - 1| ≤ 3 / 1000000 := by
    rw [abs_le]; constructor <;> linarith only [l1, l2]
  have lg := log_near hr
  have pos : 0 < 1 + val r := by linarith only [(abs_le.1 hr).1]
  have gl : Real.logb 2 (1 + val r) * Real.log 2 = Real.log (1 + val r) := by
    unfold Real.logb; rw [div_mul_cancel₀ _ l0.ne']
  generalize hG : Real.logb 2 (1 + val r) = G at *
  generalize Real.log (1 + val r) = g at *
  generalize val (r * d64 wC1h) = P at *
  generalize val (fsSh r s0) = S at *
  have r2 : val r ^ 2 ≤ 3 / 1024 * |val r| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have P0 : |P| ≤ 2 * |val r| + 1 / 2 ^ 199 := by
    have := abs_sub_abs_le_abs_sub P (val r * (3248660424278399 / 2251799813685248))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)] at this ep
    linarith only [this, ep, abs_nonneg (val r)]
  have rc : |val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1)| ≤ |val r| * (3 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left cl (abs_nonneg _)
  have ep' : |P - val r * (3248660424278399 / 2251799813685248)| ≤ |val r| / 2 ^ 50 + 1 / 2 ^ 199 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)] at ep
    linarith only [ep, abs_nonneg (val r)]
  rcases I.cs with ⟨s00, l00, eL⟩ | ⟨-, -, s1, l1', e1, L1⟩
  · rw [hG] at eL
    rw [eL] at hX ⊢
    rw [s00, zero_add] at es
    have r0 : 1 / 2 ^ 61 ≤ |val r| := by
      obtain ⟨n, hn⟩ := I.gr
      have n0 : n ≠ 0 := fun h => hX (by rw [← hG, hn, h, Int.cast_zero, zero_div, add_zero, Real.logb_one])
      have : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
      rw [hn, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 61)]
      exact div_le_div_of_nonneg_right this (by positivity)
    have key : |(S - G) * Real.log 2| ≤ |G * Real.log 2| / 500 := by
      have eS : |S - P| ≤ |P| / 2 ^ 53 + 1 / 2 ^ 200 := by linarith only [es]
      have a : |(S - val r * (3248660424278399 / 2251799813685248)) * Real.log 2| ≤
          |val r| / 2 ^ 49 + 1 / 2 ^ 197 := by
        rw [abs_mul, abs_of_pos l0]
        have t := abs_sub_le S P (val r * (3248660424278399 / 2251799813685248))
        have u : |S - val r * (3248660424278399 / 2251799813685248)| ≤ |val r| / 2 ^ 49 + 1 / 2 ^ 197 := by
          linarith only [t, eS, ep', P0, abs_nonneg (val r)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [l2])).trans u
      have e : (S - G) * Real.log 2 = (S - val r * (3248660424278399 / 2251799813685248)) * Real.log 2 +
          val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1) + (val r - g) := by
        rw [sub_mul S G, gl]; ring
      have t1 := abs_add_le ((S - val r * (3248660424278399 / 2251799813685248)) * Real.log 2 +
          val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1)) (val r - g)
      have t2 := abs_add_le ((S - val r * (3248660424278399 / 2251799813685248)) * Real.log 2)
        (val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1))
      have lg' : |val r - g| ≤ |val r| * (16 / 10000) := by
        rw [abs_sub_comm]; linarith only [lg, r2, abs_nonneg (val r)]
      have gb : 998 / 1000 * |val r| ≤ |g| := by
        have t := abs_sub_abs_le_abs_sub (val r) g
        linarith only [t, lg', abs_nonneg (val r)]
      rw [e, gl]
      linarith only [t1, t2, a, rc, lg', gb, r0]
    rw [abs_mul, abs_mul, abs_of_pos l0, mul_div_right_comm] at key
    have := le_of_mul_le_mul_right key l0
    exact this.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0 : ℝ) < 400) (by norm_num))
  · rw [hG] at e1
    generalize Real.logb 2 X = L at *
    have eS : |S - (val s0 + P)| ≤ 1 / 2 ^ 41 := by
      have t := abs_add_le (val s0) P
      have r3 := hr
      linarith only [es, t, s1, P0, r3]
    have a : |g / Real.log 2 - val r * (3248660424278399 / 2251799813685248)| ≤ 634 / 100000000 := by
      have e : g / Real.log 2 - val r * (3248660424278399 / 2251799813685248) =
          ((g - val r) - val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1)) / Real.log 2 := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos l0, div_le_iff₀ l0]
      have t := abs_sub (g - val r) (val r * (3248660424278399 / 2251799813685248 * Real.log 2 - 1))
      have r4 : val r ^ 2 ≤ (3 / 1024) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      linarith only [t, lg, rc, r4, hr, l1]
    have eG : G = g / Real.log 2 := by rw [eq_div_iff l0.ne', gl]
    have e : S - L = (S - (val s0 + P)) + (P - val r * (3248660424278399 / 2251799813685248)) -
        (g / Real.log 2 - val r * (3248660424278399 / 2251799813685248)) - val ll +
        (val s0 + val ll + G - L) := by rw [eG]; ring
    have t1 := abs_add_le ((S - (val s0 + P)) + (P - val r * (3248660424278399 / 2251799813685248)) -
        (g / Real.log 2 - val r * (3248660424278399 / 2251799813685248)) - val ll) (val s0 + val ll + G - L)
    have t2 := abs_sub ((S - (val s0 + P)) + (P - val r * (3248660424278399 / 2251799813685248)) -
        (g / Real.log 2 - val r * (3248660424278399 / 2251799813685248))) (val ll)
    have t3 := abs_sub ((S - (val s0 + P)) + (P - val r * (3248660424278399 / 2251799813685248)))
      (g / Real.log 2 - val r * (3248660424278399 / 2251799813685248))
    have t4 := abs_add_le (S - (val s0 + P)) (P - val r * (3248660424278399 / 2251799813685248))
    rw [e]
    linarith only [t1, t2, t3, t4, eS, ep', a, l1', e1, L1, hr]

/-! ## The end -/

/-- `T + T·q`, with `T·q` rounded or not, against `V`. -/
private theorem sum_near (nf : Bool) {X V : ℝ} {T q : Binary64} (K : Ker X (1 / 2 ^ 55 - 1 / 2 ^ 61) T q)
    (lo : (2 : ℝ) ^ (-1003 : ℤ) ≤ val T)
    (hV : |V - val T * (1 + val q)| ≤ val T * (1 / 2 ^ 55 - 1 / 2 ^ 61)) :
    998 / 1000 * val T ≤ pTs nf (val T * val q) + val T ∧
      |pTs nf (val T * val q) + val T - V| ≤ val T * (1 / 2 ^ 55) := by
  obtain ⟨-, -, d⟩ := ma_tq nf K.fT K.fq K.t0 K.t1 (K.q1.trans (by norm_num)) fun _ => lo
  have x1 : xE nf ≤ 1 / 2 ^ 62 := by unfold xE; split_ifs; exacts [le_rfl, by positivity]
  have d := d.trans (mul_le_mul_of_nonneg_left x1 K.t0.le)
  have hq := mul_le_mul_of_nonneg_left K.q1 K.t0.le
  rw [← abs_of_pos K.t0, ← abs_mul, abs_of_pos K.t0] at hq
  obtain ⟨q1, -⟩ := abs_le.1 hq
  obtain ⟨d1, -⟩ := abs_le.1 d
  refine ⟨by linarith only [q1, d1, K.t0], ?_⟩
  have t := abs_sub (pTs nf (val T * val q) - val T * val q) (V - val T * (1 + val q))
  rw [show pTs nf (val T * val q) - val T * val q - (V - val T * (1 + val q)) =
    pTs nf (val T * val q) + val T - V by ring] at t
  linarith only [t, d, hV, K.t0]

/-- The end of `p0`. -/
private theorem end0 (nf : Bool) {X : ℝ} {T q : Binary64} (K : Ker X (1 / 2 ^ 55 - 1 / 2 ^ 61) T q)
    (hX : |X| ≤ 1020 + 1 / 32) (lo : nf = true → -1001 ≤ X) {p : ℤ} (hp : 0 ≤ p) :
    Close64 (ma nf T q T) ((2 : ℝ) ^ X) p := by
  have m := K.top (by norm_num) hX
  have f : Fin64 (ma nf T q T) ∧ |val (ma nf T q T) - (2 : ℝ) ^ X| ≤ ulp ((2 : ℝ) ^ X) := by
    cases nf
    · refine fma_tq_faithful' K.fT K.fq K.t0 m (K.q1.trans (by norm_num)) (ε := 1 / 2 ^ 55) ?_ le_rfl
      have := K.hV
      rw [abs_sub_comm] at this
      rw [show val T * val q + val T = val T * (1 + val q) by ring]
      linarith only [this, K.t0]
    · have low := K.low (by norm_num) (lo rfl)
      obtain ⟨fz, vz, -⟩ := ma_tq true K.fT K.fq K.t0 K.t1 (K.q1.trans (by norm_num)) fun _ => low
      obtain ⟨s1, hS⟩ := sum_near true K low K.hV
      rw [vz]
      refine ⟨fz, faithful (hS.trans ?_)⟩
      have v2 := (abs_le.1 hS).2
      have h2 := ulp_ge ((2 : ℝ) ^ X)
      rw [abs_of_pos (by linarith only [v2, s1, K.t0]), zpow_neg] at h2
      norm_num at h2 v2 ⊢
      linarith only [s1, h2, v2, K.t0]
  exact .inl ⟨f.1, f.2.trans (le_mul_of_one_le_left ((abs_nonneg _).trans f.2) (one_le_zpow₀ (by norm_num) hp))⟩

/-! ## `y` next to `0` -/

theorem rnd_le {z b : ℝ} (h : |z| ≤ b) : |Model.roundAt fmt z| ≤ 101 / 100 * b + 1 / 2 ^ 200 := by
  have e := rn z
  have t := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  linarith only [e, t, h, abs_nonneg z]

theorem mul_le {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (h : A * B ≤ 2 ^ 100) :
    Fin64 (a * b) ∧ |val (a * b)| ≤ 101 / 100 * (A * B) + 1 / 2 ^ 200 := by
  have m : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have f : Fin64 (a * b) := mul_fin fa fb (m.trans (h.trans (by norm_num)))
  exact ⟨f, by rw [mul_val f]; exact rnd_le m⟩

theorem ma_le (nf : Bool) {a b c : Binary64} {A B C D : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 90)
    (hD : 103 / 100 * (A * B + C) + 1 / 2 ^ 198 ≤ D) : Fin64 (ma nf a b c) ∧ |val (ma nf a b c)| ≤ D := by
  have m : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have C0 := (abs_nonneg _).trans hc
  have AB := (abs_nonneg _).trans m
  cases nf
  · have s : |val a * val b + val c| ≤ A * B + C := (abs_add_le _ _).trans (add_le_add m hc)
    have f : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (s.trans (h.trans (by norm_num)))
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c)| ≤ D
    rw [fma_val f]
    have := rnd_le s
    linarith only [this, hD, AB, C0]
  · obtain ⟨fm, vm⟩ := mul_le fa fb ha hb ((by linarith only [h, C0] : A * B ≤ 2 ^ 90).trans (by norm_num))
    have s : |val (a * b) + val c| ≤ 101 / 100 * (A * B) + 1 / 2 ^ 200 + C :=
      (abs_add_le _ _).trans (add_le_add vm hc)
    have f : Fin64 (a * b + c) := add_fin fm fc (s.trans (by
      have : A * B ≤ 2 ^ 90 := by linarith only [h, C0]
      have : C ≤ 2 ^ 90 := by linarith only [h, AB]
      have e : (103 : ℝ) / 100 * 2 ^ 90 + 2 ^ 90 + 1 ≤ 2 ^ (1023 : ℤ) := by norm_num
      have : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
      linarith))
    refine ⟨f, ?_⟩
    change |val (a * b + c)| ≤ D
    rw [add_val f]
    have := rnd_le s
    linarith only [this, hD, AB, C0]

theorem const_le {w : BitVec 64} (h : (absW (d64 w.toNat)).toNat < (0x4000000000000000#64).toNat) :
    Fin64 (d64 w.toNat) ∧ |val (d64 w.toNat)| ≤ 2 := by
  obtain ⟨f, v⟩ := Fs.fs_lt (by decide) (by decide) h
  refine ⟨f, v.le.trans (le_of_eq ?_)⟩
  change wordAbs 0x4000000000000000 = 2
  unfold wordAbs; norm_num

/-- `v` is the shift exactly. -/
theorem v_shift (nf : Bool) {y m : Binary64} (fy : Fin64 y) (fm : Fin64 m)
    (h : |val y * val m| ≤ 1 / 2 ^ 55) : fsV nf y m = d64 wSH44 := by
  have sh : Fin64 (d64 wSH44) ∧ val (d64 wSH44) = 3 * 2 ^ 43 := by
    have := of_decodes (w := wSH44) (q := 3 * 2 ^ 43) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have key : ∃ z : ℝ, |z - 3 * 2 ^ 43| ≤ 1 / 2 ^ 54 ∧ Fin64 (fsV nf y m) ∧
      val (fsV nf y m) = Model.roundAt fmt z := by
    unfold fsV
    cases nf
    · refine ⟨val y * val m + 3 * 2 ^ 43, ?_, ?_⟩
      · rw [add_sub_cancel_right]; exact h.trans (by norm_num)
      have f : Fin64 (ExecFloat.Binary.fma y m (d64 wSH44)) := fma_fin fy fm sh.1 (by
        rw [sh.2]
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add h le_rfl).trans (by norm_num))
      exact ⟨f, (fma_val f).trans (by rw [sh.2])⟩
    · have fm' : Fin64 (y * m) := mul_fin fy fm (h.trans (by norm_num))
      have vm : |val (y * m)| ≤ 1 / 2 ^ 54 := by
        rw [mul_val fm']
        exact (rnd_le h).trans (by norm_num)
      refine ⟨val (y * m) + 3 * 2 ^ 43, by rw [add_sub_cancel_right]; exact vm, ?_⟩
      have f : Fin64 (y * m + d64 wSH44) := add_fin fm' sh.1 (by
        rw [sh.2]
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add vm le_rfl).trans (by norm_num))
      exact ⟨f, (add_val f).trans (by rw [sh.2])⟩
  obtain ⟨z, hz, fv, vv⟩ := key
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have z0 : 0 < z := by
    have : (0 : ℝ) < 3 * 2 ^ 43 - 1 / 2 ^ 54 := by norm_num
    linarith only [z1, this]
  have zt : |z| < 2 ^ (45 : ℤ) := by
    rw [abs_of_pos z0]
    have : (3 : ℝ) * 2 ^ 43 + 1 / 2 ^ 54 < 2 ^ (45 : ℤ) := by norm_num
    linarith only [z2, this]
  have u := ulp_le_of_lt (E := 45) z0.ne' (by norm_num) zt
  have r := Model.abs_roundAt_sub_le fmt z
  rw [← vv] at r
  have u' : ulp z ≤ 1 / 256 := u.trans (le_of_eq (by norm_num))
  have r' : |val (fsV nf y m) - z| ≤ 1 / 512 := by
    refine r.trans ?_
    change ulp z / 2 ≤ 1 / 512
    linarith only [u']
  obtain ⟨r1, r2⟩ := abs_le.1 r'
  have big : (2 : ℝ) ^ (44 : ℤ) ≤ |val (fsV nf y m)| := by
    refine le_trans ?_ (le_abs_self _)
    have : (2 : ℝ) ^ (44 : ℤ) ≤ 3 * 2 ^ 43 - 1 / 2 ^ 54 - 1 / 512 := by norm_num
    linarith only [this, r1, z1]
  obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val fv) 44 big
  have e : (2 : ℝ) ^ ((44 : ℤ) - 52) = 1 / 256 := by norm_num
  rw [e] at hk
  have kk : k = 3 * 2 ^ 51 := by
    have a : |((k - 3 * 2 ^ 51 : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      have c : (3 : ℝ) * 2 ^ 43 * 256 = 3 * 2 ^ 51 := by norm_num
      have d : (1 : ℝ) / 2 ^ 54 ≤ 1 / 1024 := by norm_num
      constructor <;> linarith only [hk, r1, r2, z1, z2, c, d]
    rw [← Int.cast_abs] at a
    have : |k - 3 * 2 ^ 51| < 1 := by exact_mod_cast a
    have := Int.abs_lt_one_iff.1 this
    omega
  have vv' : val (fsV nf y m) = 3 * 2 ^ 43 := by
    rw [hk, kk]; norm_num
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel (fsV nf y m))
    (y := ExecFloat.Binary.toModel (d64 wSH44)) (vv'.trans sh.2.symm)
    (fun h' => by
      have : val (fsV nf y m) = 0 := h'
      rw [vv'] at this
      norm_num at this)
  generalize fsV nf y m = a at this ⊢
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits (d64 wSH44)]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel a).bits.toNat = _
  rw [this]; rfl

/-- The kernel where `|y| < 2^-70`: the index is `0` and `q` is tiny. -/
private theorem tiny (nf : Bool) {E : List (BitVec 64)} (h1 : TabZ E) {y sh lo m : Binary64} {L : ℝ}
    (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo) (fm : Fin64 m) (hy : |val y| ≤ 1 / 2 ^ 70)
    (hs : |val sh| ≤ 1101) (hl : |val lo| ≤ 9) (hm : |val m| ≤ 1200) (hL : |val sh - L| ≤ |L| / 400) :
    Ker (val y * L) (1 / 2 ^ 55 - 1 / 2 ^ 61) (fsT (fsExp E) (fsV nf y m))
      (fsq0 nf (y * sh - (fsV nf y m - d64 wSH44)) (fsTl nf y sh lo) (fsTt (fsExp E) (fsV nf y m))) := by
  have ys : |val y * val sh| ≤ 1 / 2 ^ 59 := by
    rw [abs_mul]
    exact (mul_le_mul hy hs (abs_nonneg _) (by positivity)).trans (by norm_num)
  have ev : fsV nf y m = d64 wSH44 := v_shift nf fy fm (by
    rw [abs_mul]
    exact (mul_le_mul hy hm (abs_nonneg _) (by positivity)).trans (by norm_num))
  have sh44 : Fin64 (d64 wSH44) := (of_decodes (w := wSH44) (q := 3 * 2 ^ 43) (by decide +kernel)).1
  have zz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have one := one_val64
  rw [ev, h1.1, h1.2]
  -- `th` and `tl`
  obtain ⟨fth, vth⟩ := mul_le fy fs hy hs (by norm_num)
  have vth' : |val (y * sh)| ≤ 1 / 2 ^ 58 := by
    rw [mul_val fth]
    exact (rnd_le ys).trans (by norm_num)
  have ftl : Fin64 (fsTl nf y sh lo) ∧ |val (fsTl nf y sh lo)| ≤ 1 / 2 ^ 64 := by
    have a2 : |val y| ≤ 2 ^ 64 := hy.trans (by norm_num)
    have b2 : |val sh| ≤ 2 ^ 64 := hs.trans (by norm_num)
    obtain ⟨-, fP, eP⟩ := pdTP_spec nf fy fs a2 b2 (ys.trans (by norm_num))
    have er := rn (val y * val sh)
    rw [← mul_val fth] at er
    have P : |val (pdTP nf y sh (y * sh))| ≤ 1 / 2 ^ 93 := by
      have t := abs_sub_abs_le_abs_sub (val (pdTP nf y sh (y * sh))) (val y * val sh - val (y * sh))
      rw [abs_sub_comm] at er
      have c : (1 : ℝ) / 9007199254740992 * (1 / 2 ^ 59) + 1 / 2 ^ 200 + 1 / 2 ^ 94 ≤ 1 / 2 ^ 93 := by norm_num
      linarith only [t, eP, er, ys, c]
    unfold fsTl
    exact ma_le nf fy fl fP hy hl P (by norm_num) (by norm_num)
  obtain ⟨ft, vt⟩ := ftl
  generalize fsTl nf y sh lo = t at *
  have hX : |val y * L| ≤ 1 / 2 ^ 58 := by
    have a := abs_sub_abs_le_abs_sub L (val sh)
    rw [abs_sub_comm] at a
    have b : |L| ≤ 2 * |val sh| := by linarith only [a, hL, abs_nonneg L]
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left b (abs_nonneg (val y))
    rw [abs_mul] at ys
    linarith only [this, ys]
  generalize y * sh = u at *
  have d0 : Fin64 (d64 wSH44 - d64 wSH44) ∧ val (d64 wSH44 - d64 wSH44) = 0 := by
    have f : Fin64 (d64 wSH44 - d64 wSH44) := sub_fin sh44 sh44 (by rw [sub_self, abs_zero]; positivity)
    exact ⟨f, by rw [sub_val f, sub_self]; exact roundAt_of_onGrid onGrid_zero⟩
  have rr : Fin64 (u - (d64 wSH44 - d64 wSH44)) ∧ val (u - (d64 wSH44 - d64 wSH44)) = val u := by
    have f : Fin64 (u - (d64 wSH44 - d64 wSH44)) := sub_fin fth d0.1 (by
      rw [d0.2, sub_zero]; exact vth'.trans (by norm_num))
    exact ⟨f, by rw [sub_val f, d0.2, sub_zero]; exact roundAt_of_onGrid (onGrid_val fth)⟩
  have va : |val (u - (d64 wSH44 - d64 wSH44))| ≤ 1 / 2 ^ 58 := by rw [rr.2]; exact vth'
  have fa := rr.1
  generalize u - (d64 wSH44 - d64 wSH44) = a at *
  have vre0 : |val a + val t| ≤ 1 / 2 ^ 57 :=
    (abs_add_le _ _).trans ((add_le_add va vt).trans (by norm_num))
  have fre : Fin64 (a + t) := add_fin fa ft (vre0.trans (by norm_num))
  have vre : |val (a + t)| ≤ 1 / 2 ^ 56 := by
    rw [add_val fre]; exact (rnd_le vre0).trans (by norm_num)
  obtain ⟨fr2, vr2⟩ := mul_le fre fre vre vre (by norm_num)
  have vr2' : |val ((a + t) * (a + t))| ≤ 1 / 2 ^ 100 := vr2.trans (by norm_num)
  have ln : Fin64 (d64 wLN) ∧ |val (d64 wLN)| ≤ 2 := const_le (w := BitVec.ofNat 64 wLN) (by decide +kernel)
  have e2c : Fin64 (d64 wE2) ∧ |val (d64 wE2)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE2) (by decide +kernel)
  have e3 : Fin64 (d64 wE3) ∧ |val (d64 wE3)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE3) (by decide +kernel)
  have e4 : Fin64 (d64 wE4) ∧ |val (d64 wE4)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE4) (by decide +kernel)
  have e5 : Fin64 (d64 wE5) ∧ |val (d64 wE5)| ≤ 2 := const_le (w := BitVec.ofNat 64 wE5) (by decide +kernel)
  have q : Fin64 (fsq0 nf a t (d64 0)) ∧ |val (fsq0 nf a t (d64 0))| ≤ 1 / 2 ^ 56 := by
    unfold fsq0 fsQe
    obtain ⟨f1, x1⟩ := ma_le nf (D := 1 / 2 ^ 62) ft ln.1 zz.1 vt ln.2 (C := 0) (by rw [zz.2, abs_zero])
      (by norm_num) (by norm_num)
    obtain ⟨f2, x2⟩ := ma_le nf (D := 3) fre e5.1 e4.1 vre e5.2 e4.2 (by norm_num) (by norm_num)
    obtain ⟨f3, x3⟩ := ma_le nf (D := 3) fre e3.1 e2c.1 vre e3.2 e2c.2 (by norm_num) (by norm_num)
    obtain ⟨f4, x4⟩ := ma_le nf (D := 4) fr2 f2 f3 vr2' x2 x3 (by norm_num) (by norm_num)
    obtain ⟨f5, x5⟩ := ma_le nf (D := 1 / 2 ^ 61) fr2 f4 f1 vr2' x4 x1 (by norm_num) (by norm_num)
    exact ma_le nf fa ln.1 f5 va ln.2 x5 (by norm_num) (by norm_num)
  obtain ⟨fq, vq⟩ := q
  generalize fsq0 nf a t (d64 0) = q at *
  refine ⟨one.1, fq, by rw [one.2]; norm_num, by rw [one.2]; exact one_le_zpow₀ (by norm_num) (by norm_num),
    vq.trans (by norm_num), ?_⟩
  rw [one.2, one_mul, one_mul]
  generalize val y * L = X at *
  have w : |(2 : ℝ) ^ X - 1| ≤ 2 * |X| := by
    have l1 := Real.log_two_gt_d9
    have l2 := Real.log_two_lt_d9
    have a : |Real.log 2 * X| = Real.log 2 * |X| := by
      rw [abs_mul, abs_of_pos (by linarith only [l1])]
    have b : Real.log 2 * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right (by linarith only [l2]) (abs_nonneg _)
    have c : |X| ≤ 1 := hX.trans (by norm_num)
    have := Real.abs_exp_sub_one_le (x := Real.log 2 * X) (by rw [a]; linarith only [b, c])
    rw [Real.rpow_def_of_pos (by norm_num)]
    rw [a] at this
    linarith only [this, b]
  have s := abs_sub ((2 : ℝ) ^ X - 1) (val q)
  rw [show (2 : ℝ) ^ X - 1 - val q = 2 ^ X - (1 + val q) by ring] at s
  have c : 2 * (1 / 2 ^ 58) + 1 / 2 ^ 56 ≤ (1 : ℝ) / 2 ^ 55 - 1 / 2 ^ 61 := by norm_num
  linarith only [s, w, hX, vq, c]

/-! ## The promise -/

/-- `+∞` or `+0` for `|th| ≥ 1080`, with `X` next to `y·log2|x|` (for `n` rounded to binary64): which one, and
how far `X` is. -/
theorem p0_far (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {y ax : Binary64} (fy : Fin64 y)
    (fx : Fin64 ax) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ax) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (val ax)| ≤ 1 / 2 ^ 34 * |val y * Real.logb 2 (val ax)|)
    (h : ¬ (absW (y * fsSh (rOf nf T ax) (ddIn T ax).2.1)).toNat < w1080.toNat) :
    Fin64 (fsSh (rOf nf T ax) (ddIn T ax).2.1) ∧
      ((satV (y * fsSh (rOf nf T ax) (ddIn T ax).2.1) = d64 0 ∧ X ≤ -1076) ∨
        (satV (y * fsSh (rOf nf T ax) (ddIn T ax).2.1) = ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat ∧
          1024 ≤ X)) := by
  have I := Dd.ddIn_specR nf hT fx hlo
  generalize rOf nf T ax = r, (ddIn T ax).2.1 = s0, (ddIn T ax).2.2 = ll at *
  have x0 : 0 < val ax := lt_of_lt_of_le (two_zpow_pos _) hlo
  have x1 : val ax ≠ 1 := fun hx => by
    rcases I.cs with ⟨s00, l00, eL⟩ | ⟨-, -, -, -, -, b⟩
    · rw [hx, Real.logb_one] at eL
      obtain ⟨a, -⟩ := abs_le.1 I.hr
      have pos : 0 < 1 + val r := by linarith only [a]
      have r0 : val r = 0 := by
        have e := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) pos
        rw [← eL, Real.rpow_zero] at e
        linarith only [e]
      have sh := (z_log nf ⟨I.fr, r0⟩ ⟨I.fs, s00⟩ ⟨I.ft, l00⟩).1
      exact h (by rw [z_absW (z_mul fy sh.1 (.inr sh.2))]; decide)
    · rw [hx, Real.logb_one, abs_zero] at b
      norm_num at b
  have L0 : Real.logb 2 (val ax) ≠ 0 := Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) x0 x1
  have H := inL_of_in L0 I
  obtain ⟨fs, -⟩ := fsLog_spec nf H
  have near := sh_near L0 I fs
  generalize Real.logb 2 (val ax) = L at *
  refine ⟨fs, ?_⟩
  obtain ⟨b1, b2⟩ := (big fy fs).2 h
  rw [b2]
  have a := mul_le_mul_of_nonneg_left near (abs_nonneg (val y))
  rw [← abs_mul, mul_sub, mul_div_assoc', ← abs_mul] at a
  generalize val y * val (fsSh r s0) = Z at *
  generalize val y * L = Y at *
  obtain ⟨u1, u2⟩ := abs_le.1 hX
  split_ifs with g
  · refine .inl ⟨rfl, ?_⟩
    rw [abs_of_neg g] at b1
    have Y0 : Y < 0 := by
      by_contra n
      rw [abs_of_nonneg (not_lt.1 n)] at a
      have := (abs_le.1 a).1
      linarith only [this, g, b1, not_lt.1 n]
    rw [abs_of_neg Y0] at a u2
    exact (by linarith only [(abs_le.1 a).1, b1, u2])
  · refine .inr ⟨rfl, ?_⟩
    rw [abs_of_nonneg (not_lt.1 g)] at b1
    have Y0 : 0 ≤ Y := by
      by_contra n
      rw [abs_of_neg (not_le.1 n)] at a
      have := (abs_le.1 a).2
      linarith only [this, b1, not_le.1 n]
    rw [abs_of_nonneg Y0] at a u1
    exact (by linarith only [(abs_le.1 a).2, b1, u1])

/-- `p0_far` within `2^p` ulp. -/
theorem p0_sat (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {y ax : Binary64} (fy : Fin64 y)
    (fx : Fin64 ax) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ax) {p : ℤ} (hp : 0 ≤ p) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (val ax)| ≤ 1 / 2 ^ 34 * |val y * Real.logb 2 (val ax)|)
    (h : ¬ (absW (y * fsSh (rOf nf T ax) (ddIn T ax).2.1)).toNat < w1080.toNat) :
    Fin64 (fsSh (rOf nf T ax) (ddIn T ax).2.1) ∧
      Close64 (satV (y * fsSh (rOf nf T ax) (ddIn T ax).2.1)) ((2 : ℝ) ^ X) p := by
  obtain ⟨fs, h'⟩ := p0_far nf hT fy fx hlo hX h
  refine ⟨fs, ?_⟩
  rcases h' with ⟨e, k⟩ | ⟨e, k⟩
  · rw [e]; exact low_close hp k
  · rw [e]; exact high_close p k

private theorem lim_le (nf : Bool) : (Fs.Red.bP0 nf).toNat ≤ w1080.toNat := by cases nf <;> decide

private theorem lim_abs (nf : Bool) : wordAbs (Fs.Red.bP0 nf).toNat = if nf then 1000 else 1020 := by
  cases nf
  · change wordAbs 0x408fe00000000000 = 1020; unfold wordAbs; norm_num
  · change wordAbs 0x408f400000000000 = 1000; unfold wordAbs; norm_num

theorem p0_spec (nf : Bool) {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) (h1 : TabZ E) {y ax : Binary64} (fy : Fin64 y) (fx : Fin64 ax)
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ax) {p : ℤ} (hp : 0 ≤ p) {o : Binary64 × BitVec 64 × Unit}
    (ho : o = p0Run nf E (Fs.Red.bP0 nf) y (rOf nf T ax) (ddIn T ax).2.1 (ddIn T ax).2.2) (h : o.2.1 = 0#64) :
    Close64 o.1 ((2 : ℝ) ^ (val y * Real.logb 2 (val ax))) p ∧
      (val y = 0 ∨ val ax = 1 → o.1 = d64 0x3ff0000000000000) ∧
      Fin64 (fsSh (rOf nf T ax) (ddIn T ax).2.1) ∧
      ((absW (y * fsSh (rOf nf T ax) (ddIn T ax).2.1)).toNat < w1080.toNat → Fin64 o.1 ∧ val o.1 ≠ 0) := by
  have I := Dd.ddIn_specR nf hT fx hlo
  generalize rOf nf T ax = r, (ddIn T ax).2.1 = s0, (ddIn T ax).2.2 = ll at *
  subst ho
  unfold p0Run at h ⊢
  simp only at h ⊢
  have cz := coldW_zero (lim_le nf) h
  have x0 : 0 < val ax := lt_of_lt_of_le (two_zpow_pos _) hlo
  -- at `|x| = 1` the parts of the logarithm are `0`
  have zl : val ax = 1 → Z (fsSh r s0) ∧ Z (fsLo nf r s0 ll) ∧ Z (fsM nf r s0) := fun hx => by
    rcases I.cs with ⟨s00, l00, eL⟩ | ⟨-, -, -, -, -, b⟩
    · rw [hx, Real.logb_one] at eL
      obtain ⟨a, -⟩ := abs_le.1 I.hr
      have pos : 0 < 1 + val r := by linarith only [a]
      have r0 : val r = 0 := by
        have e := Real.rpow_logb (b := 2) (by norm_num) (by norm_num) pos
        rw [← eL, Real.rpow_zero] at e
        linarith only [e]
      exact z_log nf ⟨I.fr, r0⟩ ⟨I.fs, s00⟩ ⟨I.ft, l00⟩
    · rw [hx, Real.logb_one, abs_zero] at b
      norm_num at b
  have parts : Fin64 (fsSh r s0) ∧ Fin64 (fsLo nf r s0 ll) ∧ Fin64 (fsM nf r s0) := by
    by_cases hx : val ax = 1
    · obtain ⟨a, b, c⟩ := zl hx
      exact ⟨a.1, b.1, c.1⟩
    · have H := inL_of_in (Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) x0 hx) I
      obtain ⟨a, b, c, -⟩ := fsLog_spec nf H
      exact ⟨a, b, c⟩
  by_cases zero : val y = 0 ∨ val ax = 1
  · have X : val y * Real.logb 2 (val ax) = 0 := by
      rcases zero with c | c
      · rw [c, zero_mul]
      · rw [c, Real.logb_one, mul_zero]
    have zz : val y = 0 ∨ (val (fsSh r s0) = 0 ∧ val (fsLo nf r s0 ll) = 0 ∧ val (fsM nf r s0) = 0) :=
      zero.imp_right fun c => ⟨(zl c).1.2, (zl c).2.1.2, (zl c).2.2.2⟩
    have th := z_mul fy parts.1 (zz.imp_right And.left)
    have at0 : (absW (y * fsSh r s0)).toNat < w1080.toNat := by rw [z_absW th]; decide
    obtain ⟨-, tl⟩ := cz.resolve_left (not_not.2 at0)
    have ft := (Fs.fs_lt (by decide) (by decide) tl).1
    have one := one_exact nf h1 fy parts.1 parts.2.1 parts.2.2 zz ft
    rw [ite_eq_left (decide_eq_true at0), one, X]
    have v1 : val (d64 0x3ff0000000000000) = 1 := one_val64.2
    exact ⟨one_close p, fun _ => rfl, parts.1, fun _ => ⟨one_val64.1, by rw [v1]; norm_num⟩⟩
  suffices K : Close64 (if decide ((absW (y * fsSh r s0)).toNat < w1080.toNat) then
      ma nf (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
        (fsq0 nf (y * fsSh r s0 - (fsV nf y (fsM nf r s0) - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))
          (fsTt (fsExp E) (fsV nf y (fsM nf r s0)))) (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
      else satV (y * fsSh r s0)) ((2 : ℝ) ^ (val y * Real.logb 2 (val ax))) p ∧
      ((absW (y * fsSh r s0)).toNat < w1080.toNat → Fin64 (if decide ((absW (y * fsSh r s0)).toNat < w1080.toNat) then
      ma nf (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
        (fsq0 nf (y * fsSh r s0 - (fsV nf y (fsM nf r s0) - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))
          (fsTt (fsExp E) (fsV nf y (fsM nf r s0)))) (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
      else satV (y * fsSh r s0)) ∧ val (if decide ((absW (y * fsSh r s0)).toNat < w1080.toNat) then
      ma nf (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
        (fsq0 nf (y * fsSh r s0 - (fsV nf y (fsM nf r s0) - d64 wSH44)) (fsTl nf y (fsSh r s0) (fsLo nf r s0 ll))
          (fsTt (fsExp E) (fsV nf y (fsM nf r s0)))) (fsT (fsExp E) (fsV nf y (fsM nf r s0)))
      else satV (y * fsSh r s0)) ≠ 0) from ⟨K.1, fun c => absurd c zero, parts.1, K.2⟩
  obtain ⟨y0, x1⟩ := not_or.1 zero
  have L0 : Real.logb 2 (val ax) ≠ 0 := Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) x0 x1
  have H := inL_of_in L0 I
  obtain ⟨fs, fl, fm, s1, s2, l1, -, -, m1⟩ := fsLog_spec nf H
  have near := sh_near L0 I fs
  have Lmin := log_ne_one fx x0 x1
  generalize Real.logb 2 (val ax) = L at *
  have shL : |L| * (399 / 400) ≤ |val (fsSh r s0)| := by
    have a := abs_sub_abs_le_abs_sub L (val (fsSh r s0))
    rw [abs_sub_comm] at a
    linarith only [a, near]
  have bg := big fy fs
  by_cases at0 : (absW (y * fsSh r s0)).toNat < w1080.toNat
  swap
  · -- `+∞` or `+0`
    refine ⟨?_, fun c => absurd c at0⟩
    rw [ite_eq_right (fun c => at0 (of_decide_eq_true c))]
    obtain ⟨b1, b2⟩ := bg.2 at0
    rw [b2]
    have a := mul_le_mul_of_nonneg_left near (abs_nonneg (val y))
    rw [← abs_mul, mul_sub, mul_div_assoc', ← abs_mul] at a
    generalize val y * val (fsSh r s0) = Z at *
    generalize val y * L = Y at *
    split_ifs with g
    · rw [abs_of_neg g] at b1
      have Y0 : Y < 0 := by
        by_contra n
        rw [abs_of_nonneg (not_lt.1 n)] at a
        have := (abs_le.1 a).1
        linarith only [this, g, b1, not_lt.1 n]
      rw [abs_of_neg Y0] at a
      exact low_close hp (by linarith only [(abs_le.1 a).1, b1])
    · rw [abs_of_nonneg (not_lt.1 g)] at b1
      have Y0 : 0 ≤ Y := by
        by_contra n
        rw [abs_of_neg (not_le.1 n)] at a
        have := (abs_le.1 a).2
        linarith only [this, b1, not_le.1 n]
      rw [abs_of_nonneg Y0] at a
      exact high_close p (by linarith only [(abs_le.1 a).2, b1])
  -- the exponential
  rw [ite_eq_left (decide_eq_true at0)]
  have fin : ∀ {o : Binary64} {X : ℝ}, Close64 o ((2 : ℝ) ^ X) 0 → |X| ≤ 1022 →
      Close64 o ((2 : ℝ) ^ X) p ∧ (_ → Fin64 o ∧ val o ≠ 0) := fun {o X} c hX => by
    obtain ⟨x1, x2⟩ := abs_le.1 hX
    exact ⟨c.mono hp, fun (_ : (absW (y * fsSh r s0)).toNat < w1080.toNat) => close_ne (by norm_num) c x1 x2⟩
  obtain ⟨atl, tll⟩ := cz.resolve_left (not_not.2 at0)
  obtain ⟨fth, th1⟩ := Fs.fs_lt (by cases nf <;> decide) (by cases nf <;> decide) atl
  rw [lim_abs] at th1
  obtain ⟨-, tl1⟩ := Fs.fs_lt (by decide) (by decide) tll
  rw [show wordAbs wTl.toNat = 1 / 64 by
    change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num] at tl1
  have th2 : |val (y * fsSh r s0)| < 1020 := th1.trans_le (by split_ifs <;> norm_num)
  have y2 : |val y| ≤ 2 ^ 64 := by
    by_contra c
    have c := not_le.1 c
    have a := bg.1 at0
    rw [abs_mul] at a
    have b : (2 : ℝ) ^ 64 * (1 / 2 ^ 53 * (399 / 400)) ≤ |val y| * |val (fsSh r s0)| :=
      mul_le_mul c.le ((mul_le_mul_of_nonneg_right Lmin (by norm_num)).trans shL) (by positivity) (abs_nonneg _)
    have d : (1100 : ℝ) < 2 ^ 64 * (1 / 2 ^ 53 * (399 / 400)) := by norm_num
    linarith only [a, b, d]
  by_cases y1 : 1 / 2 ^ 70 ≤ |val y|
  swap
  · have lo9 : |val (fsLo nf r s0 ll)| ≤ 9 := l1.trans (by
      have := div_le_div_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ 7)
      exact this.trans (by norm_num))
    have m2 : |val (fsM nf r s0)| ≤ 1200 := by
      have a := abs_sub_abs_le_abs_sub (val (fsM nf r s0)) (val (fsSh r s0) + val (fsLo nf r s0 ll))
      have b := abs_add_le (val (fsSh r s0)) (val (fsLo nf r s0 ll))
      linarith only [a, b, m1, lo9, s2, abs_nonneg (val (fsSh r s0)),
        div_le_div_of_nonneg_right s2 (by positivity : (0 : ℝ) ≤ 2 ^ 28),
        show (1101 : ℝ) / 2 ^ 28 ≤ 1 by norm_num]
    have K := tiny nf h1 fy fs fl fm (not_le.1 y1).le s2 lo9 m2 near
    have X1 : |val y * L| ≤ 1 := by
      have b : |L| ≤ 2000 := by linarith only [shL, s2, abs_nonneg L]
      rw [abs_mul]
      exact (mul_le_mul (not_le.1 y1).le b (abs_nonneg _) (by positivity)).trans (by norm_num)
    exact fin (end0 nf K (X1.trans (by norm_num)) (fun _ => by linarith only [(abs_le.1 X1).1]) le_rfl)
      (X1.trans (by norm_num))
  · have hX : |val y * L - val y * L| ≤ 1 / 2 ^ 90 := by rw [sub_self, abs_zero]; positivity
    have K := fk0_spec nf hE hE' H fy y1 y2 hX fth th2 tl1
    have xb := fk_X nf H fy y1 y2 hX th2 tl1
    exact fin (end0 nf K (xb.trans (by linarith only [th2])) (fun e => by
      rw [ite_eq_left e] at th1
      linarith only [(abs_le.1 (xb.trans (add_le_add th1.le le_rfl))).1]) le_rfl)
      (xb.trans (by linarith only [th2]))

end Mathri.Pow.F64.Sel
