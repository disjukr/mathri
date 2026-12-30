/-
The sine and the cosine of the reduced phase: `cos f - 1` and `sin f - f` by polynomials (`osCm_ok`, `osSm_ok`), and the addition theorem with an entry of the
table (`os_cos`, `os_sin`). `Nr x z e m`: the double `x` is within `e` of `z`, and `|z| ≤ m`.
-/
module

public import Mathri.Special.BesselN.F64.OsVal
import Mathri.Special.BesselN.F64.LomErr
import Mathri.Special.BesselN.F64.PairErr
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox
import Mathri.Sin.F64.CR.FastTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Special.BesselN.F64

open Mathri.F64 FloatLib.Floats
open Mathri.IR.SL (word)

set_option exponentiation.threshold 2000

structure Nr (x : Binary64) (z e m : ℝ) : Prop where
  f : Fin64 x
  e : |val x - z| ≤ e
  m : |z| ≤ m

section
variable {x y v : Binary64} {z z' z'' e e' e'' m m' m'' E M : ℝ}

theorem Nr.self (f : Fin64 x) (h : |val x| ≤ m) : Nr x (val x) 0 m := ⟨f, by rw [sub_self, abs_zero], h⟩

theorem Nr.near (h : Nr x z e m) (h1 : |z - z'| ≤ e') (h2 : e + e' ≤ E) (h3 : |z'| ≤ M) : Nr x z' E M :=
  ⟨h.f, (abs_sub_le _ z _).trans ((add_le_add h.e h1).trans h2), h3⟩

theorem Nr.bd (h : Nr x z e m) : |val x| ≤ m + e := by
  have := abs_add_le (val x - z) z
  rw [sub_add_cancel] at this; linarith only [this, h.e, h.m]

private theorem lim {z Z : ℝ} (h : |z| ≤ Z) (hZ : Z ≤ 8) : |z| ≤ 2 ^ 1000 := h.trans (hZ.trans (by norm_num))

theorem Nr.add (h : Nr x z e m) (h' : Nr y z' e' m') (hM : |z + z'| ≤ M) (hE : e + e' + (M + (e + e')) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ E) (hb : M + (e + e') ≤ 8) : Nr (x + y) (z + z') E M := by
  have d : |val x + val y - (z + z')| ≤ e + e' := by rw [add_sub_add_comm]; exact tri2 h.e h'.e
  have b := tri2 d hM
  rw [sub_add_cancel] at b
  obtain ⟨f, -, r⟩ := op_add h.f h'.f (lim (b.trans (by linarith only)) hb)
  exact ⟨f, (abs_sub_le _ (val x + val y) _).trans (by linarith only [r, d, b, hE]), hM⟩

theorem Nr.neg (h : Nr x z e m) : Nr (-x) (-z) e m := ⟨neg_fin h.f, by rw [val_neg h.f, neg_sub_neg, abs_sub_comm]; exact h.e, by rw [abs_neg]; exact h.m⟩

theorem Nr.sub (h : Nr x z e m) (h' : Nr y z' e' m') (hM : |z - z'| ≤ M) (hE : e + e' + (M + (e + e')) / 2 ^ 53 + 1 / 2 ^ 1000 ≤ E) (hb : M + (e + e') ≤ 8) : Nr (x - y) (z - z') E M := by
  have d : |val x - val y - (z - z')| ≤ e + e' := by
    rw [sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add h.e h'.e)
  have b := tri2 d hM
  rw [sub_add_cancel] at b
  obtain ⟨f, -, r⟩ := op_sub h.f h'.f (lim (b.trans (by linarith only)) hb)
  exact ⟨f, (abs_sub_le _ (val x - val y) _).trans (by linarith only [r, d, b, hE]), hM⟩

private theorem mul_d (h : Nr x z e m) (h' : Nr y z' e' m') : |val x * val y - z * z'| ≤ e * (m' + e') + m * e' ∧ |val x * val y| ≤ (m + e) * (m' + e') := by
  refine ⟨?_, mul_le' h.bd h'.bd⟩
  rw [show val x * val y - z * z' = (val x - z) * val y + z * (val y - z') by ring]
  exact tri2 (mul_le' h.e h'.bd) (mul_le' h.m h'.e)

theorem Nr.mul (h : Nr x z e m) (h' : Nr y z' e' m') (hM : m * m' ≤ M) (hE : e * (m' + e') + m * e' + (m + e) * (m' + e') / 2 ^ 53 + 1 / 2 ^ 1000 ≤ E) (hb : (m + e) * (m' + e') ≤ 8) :
    Nr (x * y) (z * z') E M := by
  obtain ⟨d, b⟩ := mul_d h h'
  obtain ⟨f, -, r⟩ := op_mul h.f h'.f (lim b hb)
  exact ⟨f, (abs_sub_le _ (val x * val y) _).trans (by linarith only [r, d, b, hE]), (mul_le' h.m h'.m).trans hM⟩

/-- `x*y + v`. -/
theorem Nr.ma (b : Bool) (h : Nr x z e m) (h' : Nr y z' e' m') (h'' : Nr v z'' e'' m'') (hM : |z * z' + z''| ≤ M)
    (hE : e * (m' + e') + m * e' + (m + e) * (m' + e') / 2 ^ 53 + e'' + (M + (e * (m' + e') + m * e' + (m + e) * (m' + e') / 2 ^ 53 + e'' + 1 / 2 ^ 1000)) / 2 ^ 53 + 2 / 2 ^ 1000 ≤ E)
    (hb : (m + e) * (m' + e') ≤ 8) (hb' : m'' + e'' ≤ 8) : Nr (maD b x y v) (z * z' + z'') E M := by
  obtain ⟨d, k⟩ := mul_d h h'
  obtain ⟨f, q, r1, r2⟩ := maD_ok b h.f h'.f h''.f k h''.bd (hb.trans (by norm_num)) (hb'.trans (by norm_num))
  have t := tri3 r1 d h''.e
  rw [show q - val x * val y + (val x * val y - z * z') + (val v - z'') = q + val v - (z * z' + z'') by ring] at t
  have t2 := tri2 t hM
  rw [sub_add_cancel] at t2
  exact ⟨f, (abs_sub_le _ (q + val v) _).trans (by linarith only [r1, r2, t, t2, k, hE]), hM⟩
end

/-! ## `cos f - 1` and `sin f - f` -/

private theorem wd {w : ℕ} {q : ℚ} (h : decodes w q = true) {c e m : ℝ} (h1 : |((q : ℚ) : ℝ) - c| ≤ e) (h2 : |c| ≤ m) : Nr (word w) c e m := by
  have k := of_decodes h
  exact ⟨k.1, by rw [show val (word w) = _ from k.2]; exact h1, h2⟩

private theorem c6 : Nr (word 0xbf56c16c16c16c17) (-1 / 720) (1 / 2 ^ 60) (1 / 700) := by
  refine wd (q := -6405119470038039 / 2 ^ 62) (by decide +kernel) ?_ ?_
  · push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
private theorem c4 : Nr (word 0x3fa5555555555555) (1 / 24) (1 / 2 ^ 57) (1 / 23) := by
  refine wd (q := 6004799503160661 / 2 ^ 57) (by decide +kernel) ?_ ?_
  · push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
private theorem c2 : Nr (word 0xbfe0000000000000) (-1 / 2) 0 (1 / 2) := by
  refine wd (q := -1 / 2) (by decide +kernel) ?_ ?_
  · push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
private theorem s7 : Nr (word 0xbf2a01a01a01a01a) (-1 / 5040) (1 / 2 ^ 60) (1 / 5000) := by
  refine wd (q := -7320136537186330 / 2 ^ 65) (by decide +kernel) ?_ ?_
  · push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
private theorem s5 : Nr (word 0x3f81111111111111) (1 / 120) (1 / 2 ^ 59) (1 / 119) := by
  refine wd (q := 4803839602528529 / 2 ^ 59) (by decide +kernel) ?_ ?_
  · push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num
private theorem s3 : Nr (word 0xbfc5555555555555) (-1 / 6) (1 / 2 ^ 55) (1 / 6) := by
  refine wd (q := -6004799503160661 / 2 ^ 55) (by decide +kernel) ?_ ?_
  · push_cast; rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> norm_num

variable {f : Binary64 × Binary64}

private theorem sq_le {t : ℝ} (h : |t| ≤ 1 / 80) : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 / 6400 := ⟨sq_nonneg t, by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg t) h 2).trans (by norm_num)⟩

private theorem r2_ok (f1 : Fin64 f.1) (h : |val f.1| ≤ 1 / 80) : Nr (osR2 f) (val f.1 ^ 2) (1 / 6400 / 2 ^ 53 + 2 / 2 ^ 1000) (1 / 6400) := by
  have a := Nr.self f1 h
  have := a.mul a (E := 1 / 6400 / 2 ^ 53 + 2 / 2 ^ 1000) (M := 1 / 6400) (by norm_num) (by norm_num) (by norm_num)
  rw [← sq] at this; exact this

private theorem cos_t {t : ℝ} (h : |t| ≤ 1 / 80) : |t ^ 2 * (t ^ 2 * (t ^ 2 * (-1 / 720) + 1 / 24) + -1 / 2) - (Real.cos t - 1)| ≤ 14 / 10 ^ 5 / 2 ^ 53 := by
  have k := Mathri.Real.abs_cos_sub_taylor_le t 7
  rw [show 7 + 1 = 2 * 3 + 2 by norm_num, Mathri.Real.cos_taylor_even] at k
  have p := pow_le_pow_left₀ (abs_nonneg t) h 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at k
  norm_num [Nat.factorial] at k
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (k.trans (le_trans (div_le_div_of_nonneg_right p (by norm_num)) (by norm_num)))
  congr 1; ring

private theorem sin_t {t : ℝ} (h : |t| ≤ 1 / 80) : |t * t ^ 2 * (t ^ 2 * (t ^ 2 * (-1 / 5040) + 1 / 120) + -1 / 6) - (Real.sin t - t)| ≤ 14 / 10 ^ 5 / 2 ^ 53 := by
  have k := Mathri.Real.abs_sin_sub_taylor_le t 7
  rw [show 7 + 1 = 2 * 3 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at k
  have p := pow_le_pow_left₀ (abs_nonneg t) h 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at k
  norm_num [Nat.factorial] at k
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (k.trans (le_trans (div_le_div_of_nonneg_right p (by norm_num)) (by norm_num)))
  congr 1; ring

theorem cos_sz {t : ℝ} (h : |t| ≤ 1 / 80) : |Real.cos t - 1| ≤ 8 / 10 ^ 5 := by
  have := Real.one_sub_sq_div_two_le_cos (x := t)
  have := sq_le h
  rw [abs_le]; constructor <;> linarith [Real.cos_le_one t]

theorem sin_sz {t : ℝ} (h : |t| ≤ 1 / 80) : |Real.sin t - t| ≤ 4 / 10 ^ 7 :=
  (Mathri.Real.abs_sin_sub_self_le t).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) h 3) (by norm_num)).trans (by norm_num))

theorem osCm_ok (b : Bool) (f1 : Fin64 f.1) (h : |val f.1| ≤ 1 / 80) : Nr (osCm b f) (Real.cos (val f.1) - 1) (4 / 10 ^ 4 / 2 ^ 53) (8 / 10 ^ 5) := by
  have r := r2_ok f1 h
  obtain ⟨t0, t1⟩ := sq_le h
  have p := r.ma b c6 c4 (E := 12 / 100 / 2 ^ 53) (M := 1 / 20) (by rw [abs_le]; constructor <;> linarith only [t0, t1]) (by norm_num) (by norm_num) (by norm_num)
  have q := r.ma b p c2 (E := 51 / 100 / 2 ^ 53) (M := 1 / 2) (by
    have a := mul_le_mul_of_nonneg_left t1 t0
    have c := mul_nonneg t0 t0
    rw [abs_le]; constructor <;> linarith only [t0, t1, a, c]) (by norm_num) (by norm_num) (by norm_num)
  exact (r.mul q (E := 25 / 10 ^ 5 / 2 ^ 53) (M := 1) (by norm_num) (by norm_num) (by norm_num)).near (cos_t h) (by norm_num) (cos_sz h)

theorem osSm_ok (b : Bool) (f1 : Fin64 f.1) (h : |val f.1| ≤ 1 / 80) : Nr (osSm b f) (Real.sin (val f.1) - val f.1) (2 / 10 ^ 4 / 2 ^ 53) (4 / 10 ^ 7) := by
  have r := r2_ok f1 h
  obtain ⟨t0, t1⟩ := sq_le h
  have p := r.ma b s7 s5 (E := 1 / 10 / 2 ^ 53) (M := 1 / 100) (by rw [abs_le]; constructor <;> linarith only [t0, t1]) (by norm_num) (by norm_num) (by norm_num)
  have q := r.ma b p s3 (E := 1 / 2 / 2 ^ 53) (M := 1 / 5) (by
    have a := mul_le_mul_of_nonneg_left t1 t0
    have c := mul_nonneg t0 t0
    rw [abs_le]; constructor <;> linarith only [t0, t1, a, c]) (by norm_num) (by norm_num) (by norm_num)
  have a := (Nr.self f1 h).mul r (E := 1 / 10 ^ 5 / 2 ^ 53) (M := 1 / 500000) (by norm_num) (by norm_num) (by norm_num)
  exact (a.mul q (E := 5 / 10 ^ 5 / 2 ^ 53) (M := 1) (by norm_num) (by norm_num) (by norm_num)).near (sin_t h) (by norm_num) (sin_sz h)

/-! ## The table -/

private def lowOK : List ℚ → Bool
  | _ :: b :: _ :: d :: l => decide (|b| ≤ 1 / 2 ^ 54) && decide (|d| ≤ 1 / 2 ^ 54) && lowOK l
  | _ => true

private theorem low_spec : ∀ {l : List ℚ} (i : ℕ), lowOK l = true → 4 * i + 3 < l.length → |l.getD (4 * i + 1) 0| ≤ 1 / 2 ^ 54 ∧ |l.getD (4 * i + 3) 0| ≤ 1 / 2 ^ 54
  | a :: b :: c :: d :: l, 0, h, _ => by
    simp only [lowOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | a :: b :: c :: d :: l, i + 1, h, hl => by
    simp only [lowOK, Bool.and_eq_true] at h
    have := low_spec i h.2 (by simp only [List.length_cons] at hl; omega)
    rw [show 4 * (i + 1) + 1 = 4 * i + 1 + 1 + 1 + 1 + 1 by ring, show 4 * (i + 1) + 3 = 4 * i + 3 + 1 + 1 + 1 + 1 by ring]
    simpa only [List.getD_cons_succ] using this
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | [_, _], _, _, h => absurd h (by simp)
  | [_, _, _], _, _, h => absurd h (by simp)

set_option maxRecDepth 100000 in
private theorem T_low : lowOK Sin.F64.TableData.T.qs = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem T_len : Sin.F64.TableData.T.qs.length = 1024 := by decide +kernel

/-- The four words of an entry. -/
structure Ent (sh sl ch cl : Binary64) (s c : ℝ) : Prop where
  f : Fin64 sh ∧ Fin64 sl ∧ Fin64 ch ∧ Fin64 cl
  h1 : |val sh| ≤ 1
  h2 : |val ch| ≤ 1
  h3 : |val sl| ≤ 1 / 2 ^ 54
  h4 : |val cl| ≤ 1 / 2 ^ 54
  hs : |val sh + val sl - s| ≤ 1 / 2 ^ 100
  hc : |val ch + val cl - c| ≤ 1 / 2 ^ 100

theorem osT_ok {j : BitVec 32} {K : ℤ} (h : (j.toNat : ℤ) % 256 = K % 256) : Ent (osT j 0) (osT j 1) (osT j 2) (osT j 3) (Real.sin (K * Real.pi / 128)) (Real.cos (K * Real.pi / 128)) := by
  have hi : j.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have e : (K % 256).toNat = j.toNat % 256 := by omega
  obtain ⟨e1, e2⟩ := Sin.sincos_mod256 K
  rw [e] at e1 e2
  rw [e1, e2]
  unfold osT
  generalize j.toNat % 256 = i at hi
  have ok := Sin.F64.TableData.T_ok
  obtain ⟨g, s, c⟩ := Sin.d1Tab_spec ok hi
  obtain ⟨k1, k2⟩ := Sin.D1Tab.entriesCR ok Sin.d1TabCR_ok hi
  obtain ⟨l1, l2⟩ := low_spec i T_low (by rw [T_len]; omega)
  have v : ∀ n, n < 4 → Fin64 (word (Sin.F64.TableData.T.ws.getD (4 * i + n) 0).toNat) ∧ val (word (Sin.F64.TableData.T.ws.getD (4 * i + n) 0).toNat) = Sin.F64.TableData.T.v (4 * i + n) :=
    fun n hn => Sin.D1Tab.decodes_all ok (by omega)
  obtain ⟨f0, v0⟩ := v 0 (by norm_num)
  obtain ⟨f1, v1⟩ := v 1 (by norm_num)
  obtain ⟨f2, v2⟩ := v 2 (by norm_num)
  obtain ⟨f3, v3⟩ := v 3 (by norm_num)
  have l1' := (Rat.cast_le (K := ℝ)).2 l1
  have l2' := (Rat.cast_le (K := ℝ)).2 l2
  push_cast at l1' l2'
  have one : ∀ {x : ℝ}, |x| ≤ 1 → 1 / 2 ^ 100 * |x| ≤ 1 / 2 ^ 100 := fun h => by linarith only [h]
  exact ⟨⟨f0, f1, f2, f3⟩, s.1, c.1, by rw [v1]; exact l1', by rw [v3]; exact l2',
    by rw [v0, v1]; exact k1.trans (one (Real.abs_sin_le_one _)), by rw [v2, v3]; exact k2⟩

/-! ## The addition theorem -/

variable {φ sh sl ch cl t d : ℝ}

private theorem ang (ht : |t| ≤ 1 / 80) (hd : |d| ≤ 1 / 2 ^ 59) : |Real.cos (t + d) - 1 - (Real.cos t - 1)| ≤ 1 / 2 ^ 64 ∧ |Real.sin (t + d) - t - (Real.sin t - t) - d| ≤ 1 / 2 ^ 70 := by
  have d2 := (cos_sz (hd.trans (by norm_num : _ ≤ (1 : ℝ) / 80)))
  have q := Real.one_sub_sq_div_two_le_cos (x := d)
  have dd : d ^ 2 ≤ 1 / 2 ^ 118 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg d) hd 2).trans (by norm_num)
  have a1 : |Real.cos d - 1| ≤ 1 / 2 ^ 118 := by rw [abs_le]; constructor <;> linarith only [q, dd, Real.cos_le_one d, sq_nonneg d]
  have a2 : |Real.sin d - d| ≤ 1 / 2 ^ 118 := (Mathri.Real.abs_sin_sub_self_le d).trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg d) hd 3) (by norm_num)).trans (by norm_num))
  have a3 : |Real.sin d| ≤ 1 / 2 ^ 58 := by have := tri2 a2 hd; rw [sub_add_cancel] at this; linarith only [this]
  have a4 : |Real.sin t| ≤ 1 / 79 := by have := tri2 (sin_sz ht) ht; rw [sub_add_cancel] at this; linarith only [this]
  constructor
  · rw [Real.cos_add, show Real.cos t * Real.cos d - Real.sin t * Real.sin d - 1 - (Real.cos t - 1) = Real.cos t * (Real.cos d - 1) - Real.sin t * Real.sin d by ring]
    exact (abs_sub _ _).trans ((add_le_add (mul_le' (Real.abs_cos_le_one t) a1) (mul_le' a4 a3)).trans (by norm_num))
  · rw [Real.sin_add, show Real.sin t * Real.cos d + Real.cos t * Real.sin d - t - (Real.sin t - t) - d = Real.sin t * (Real.cos d - 1) + (Real.cos t - 1) * Real.sin d + (Real.sin d - d) by ring]
    exact (tri3 (mul_le' (Real.abs_sin_le_one t) a1) (mul_le' (cos_sz ht) a3) a2).trans (by norm_num)

variable (h1 : |sh| ≤ 1) (h2 : |ch| ≤ 1) (h3 : |sl| ≤ 1 / 2 ^ 54) (h4 : |cl| ≤ 1 / 2 ^ 54) (hs : |sh + sl - Real.sin φ| ≤ 1 / 2 ^ 100) (hc : |ch + cl - Real.cos φ| ≤ 1 / 2 ^ 100)
  (ht : |t| ≤ 1 / 80) (hd : |d| ≤ 1 / 2 ^ 59)
include h1 h2 h3 h4 hs hc ht hd

theorem os_cos : |ch + cl - sh * t - sl * t - sh * d + ch * (Real.cos t - 1) - sh * (Real.sin t - t) - Real.cos (φ + (t + d))| ≤ 1 / 10 ^ 3 / 2 ^ 53 := by
  obtain ⟨a1, a2⟩ := ang ht hd
  have k1 := abs_le.1 (mul_le' hc (Real.abs_cos_le_one (t + d)))
  have k2 := abs_le.1 (mul_le' hs (Real.abs_sin_le_one (t + d)))
  have k3 := abs_le.1 (mul_le' h4 (cos_sz ht))
  have k4 := abs_le.1 (mul_le' (tri2 h2 h4) a1)
  have k5 := abs_le.1 (mul_le' h3 (tri2 (sin_sz ht) hd))
  have k6 := abs_le.1 (mul_le' (tri2 h1 h3) a2)
  rw [Real.cos_add φ]
  generalize Real.cos (t + d) = A at *
  generalize Real.sin (t + d) = B at *
  norm_num at k1 k2 k3 k4 k5 k6
  rw [abs_le]; constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2]

theorem os_sin : |sh + ch * t + (sh * (Real.cos t - 1) + ch * (Real.sin t - t)) - Real.sin (φ + (t + d))| ≤ 53 / 100 / 2 ^ 53 := by
  obtain ⟨a1, a2⟩ := ang ht hd
  have k1 := abs_le.1 (mul_le' hs (Real.abs_cos_le_one (t + d)))
  have k2 := abs_le.1 (mul_le' hc (Real.abs_sin_le_one (t + d)))
  have k3 := abs_le.1 (mul_le' h3 (cos_sz ht))
  have k4 := abs_le.1 (mul_le' (tri2 h1 h3) a1)
  have k5 := abs_le.1 (mul_le' h4 (tri3 ht (sin_sz ht) hd))
  have k6 := abs_le.1 (mul_le' (tri2 h2 h4) a2)
  have k7 := abs_le.1 (mul_le' h2 hd)
  have k8 := abs_le.1 h3
  rw [Real.sin_add φ]
  generalize Real.cos (t + d) = A at *
  generalize Real.sin (t + d) = B at *
  norm_num at k1 k2 k3 k4 k5 k6 k7 k8
  rw [abs_le]; constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2, k6.1, k6.2, k7.1, k7.2, k8.1, k8.2]

end Mathri.Special.BesselN.F64
