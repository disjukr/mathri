/-
What the any-mode programs of `x·g(y)` in binary32 share (`xlogyf`, `xlog1pyf`, `entrf`, `rel_entrf`,
`kl_divf`), which run in binary64 in the caller's mode: the last rounding on the words, an infinity from
beyond the largest finite binary32 on (`rsignW`, `rsignW_spec`), the product by a logarithm (`prodW`),
and the shell of `Mathri.Special.F32.XLogFn` run in a mode (`shellW_spec`).
-/
module

public import Mathri.Special.F32.XLogFn
public import Mathri.Special.F32.LogAt
public import Mathri.Special.F32.AnyRnd
public import Mathri.Pow.Spec
public import Mathri.F64.Mode
public import Mathri.IR.LinMode
import Mathri.Special.F32.XLogSpec
import Mathri.Special.F64.CallD
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.RoundUlp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F64.TwoSum

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The largest finite binary32, as a binary64, and its negative. -/
def wMax32 : Nat := 0x47efffffe0000000
def wMin32 : Nat := 0xc7efffffe0000000

/-- A binary64 rounded to binary32 to nearest in every mode, `±∞` beyond the largest finite one. -/
def rsignW (P : Binary64) : Binary32 :=
  if decide (d64 wMax32 < P) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if decide (P < d64 wMin32) then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else F32.rndWF P

/-- `rsignW` on a variable. -/
def rsignWIR {Γ : List Ty} (P : Var Γ .f64) : Exp Γ .f32 :=
  .ite (.lt64 (.f64 wMax32) (.var P)) (.ofBits (.word 0x7f800000#32))
    (.ite (.lt64 (.var P) (.f64 wMin32)) (.ofBits (.word 0xff800000#32)) (F32.rndWIR (.var P)))

theorem rsignWIR_evalM (m : IR.Mode) (pool : Nat → Binary32) {Γ : List Ty} (P : Var Γ .f64) (ρ : Env Γ) :
    (rsignWIR P).evalM m pool ρ = rsignW (ρ.get P) := by
  simp only [rsignWIR, rsignW, Exp.evalM, F32.rndWIR_evalM, d64]
  rfl

private theorem maxR32_eq : F32.maxR = 340282346638528859811704183484516925440 := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem maxR32_eq' : F32.maxR = 16777215 * 2 ^ (104 : ℤ) := by rw [maxR32_eq]; norm_num

private theorem wMax32_val : F64.Fin64 (d64 wMax32) ∧ F64.val (d64 wMax32) = F32.maxR := by
  have := F64.of_decodes (w := wMax32) (q := 340282346638528859811704183484516925440)
    (by decide +kernel)
  exact ⟨this.1, this.2.trans (by rw [maxR32_eq]; norm_num)⟩

private theorem wMin32_val : F64.Fin64 (d64 wMin32) ∧ F64.val (d64 wMin32) = -F32.maxR := by
  have := F64.of_decodes (w := wMin32) (q := -340282346638528859811704183484516925440)
    (by decide +kernel)
  exact ⟨this.1, this.2.trans (by rw [maxR32_eq]; norm_num)⟩

/-- A tiny binary64 rounds to a zero. -/
private theorem rndW_tiny {P : Binary64} (fP : F64.Fin64 P) (h : |F64.val P| ≤ 1 / 2 ^ 400) :
    F32.Fin32 (F32.rndWF P) ∧ F32.val (F32.rndWF P) = 0 := by
  have hM : (1 : ℝ) ≤ (Model.posMaxFinite F32.fmt).toReal := by
    change 1 ≤ F32.maxR
    rw [maxR32_eq]; norm_num
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 := by norm_num
  have t1 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
  obtain ⟨f, e⟩ := F32.rndWF_spec fP ((h.trans (t400.trans t1)).trans hM)
  refine ⟨f, ?_⟩
  have r := F32.round_err (F64.val P)
  have hu : F32.u ≤ 1 := by unfold F32.u; norm_num
  have hη : F32.η = 1 / 2 ^ 150 := by unfold F32.η; norm_num
  have b : |F32.val (F32.rndWF P)| < 1 / 2 ^ 149 := by
    have h1 := abs_sub_abs_le_abs_sub (F32.val (F32.rndWF P)) (F64.val P)
    have h2 := mul_le_mul_of_nonneg_right hu (abs_nonneg (F64.val P))
    have h3 : 2 * (1 / 2 ^ 200) + 2 * (1 / 2 ^ 200) + 1 / 2 ^ 150 < (1 : ℝ) / 2 ^ 149 := by norm_num
    have h4 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 := t400
    rw [hη] at r
    linarith only [h1, h2, h3, h4, h, r, e]
  obtain ⟨n, c, hn, -, hc⟩ := F32.onGrid_val f
  by_contra h0
  have n0 : n ≠ 0 := fun k => h0 (by rw [hn, k]; simp)
  have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
  have p : (0 : ℝ) < 2 ^ c := zpow_pos (by norm_num) c
  have l : (1 : ℝ) / 2 ^ 149 ≤ 2 ^ c := by
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [hn, abs_mul, abs_of_pos p] at b
  have := mul_le_mul_of_nonneg_right n1 p.le
  linarith only [b, this, l]

/-- **The last rounding**, on a binary64 within `2^-25` of `s`; an infinity has the sign of `s`. -/
theorem rsignW_close {P : Binary64} {s : ℝ} (fP : F64.Fin64 P)
    (h : |F64.val P - s| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 38) * |s| + 1 / 2 ^ 800) :
    (F32.Fin32 (rsignW P) ∧ |F32.val (rsignW P) - s| ≤ 2 ^ (0 : ℤ) * F32.ulp s) ∨
    (rsignW P = F32.inf32 ∧ F32.maxR < s + 2 ^ (0 : ℤ) * F32.ulp s ∧ 0 ≤ s) ∨
    (rsignW P = F32.ninf32 ∧ s - 2 ^ (0 : ℤ) * F32.ulp s < -F32.maxR ∧ s < 0) := by
  obtain ⟨f1, v1⟩ := wMax32_val
  obtain ⟨f2, v2⟩ := wMin32_val
  have u0 : 0 ≤ F32.ulp s := by
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec s
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have s0 := abs_nonneg s
  have hm := maxR32_eq
  have big : (1 : ℝ) / 2 ^ 800 ≤ 1 := by norm_num
  have up := F32.ulp_ge s
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at up
  have over : F32.maxR < |F64.val P| → F32.maxR < |s| + F32.ulp s := fun k => by
    have h1 := abs_sub_abs_le_abs_sub (F64.val P) s
    norm_num only at h up h1
    rw [hm] at k ⊢
    linarith only [h, h1, k, up, s0, big]
  have sign : F32.maxR < |F64.val P| → (0 < F64.val P → |s| = s) ∧ (F64.val P < 0 → |s| = -s) := fun k => by
    have h1 := (abs_le.1 h)
    rw [hm] at k
    refine ⟨fun p => abs_of_nonneg ?_, fun p => abs_of_nonpos ?_⟩
    · by_contra c
      rw [abs_of_neg (not_le.1 c)] at h1
      rw [abs_of_pos p] at k
      norm_num only at h1
      linarith only [h1.2, k, c, big]
    · by_contra c
      rw [abs_of_pos (not_le.1 c)] at h1
      rw [abs_of_neg p] at k
      norm_num only at h1
      linarith only [h1.1, k, c, big]
  unfold rsignW
  by_cases a : d64 wMax32 < P
  · have a' := (F64.lt_iff f1 fP).1 a
    rw [v1] at a'
    have p : 0 < F64.val P := lt_trans (by rw [hm]; norm_num) a'
    have k : F32.maxR < |F64.val P| := by rwa [abs_of_pos p]
    rw [ite_eq_left (decide_eq_true a)]
    have e := (sign k).1 p
    refine .inr (.inl ⟨rfl, ?_, e ▸ abs_nonneg s⟩)
    have := over k
    rw [e] at this
    rwa [zpow_zero, one_mul]
  rw [ite_eq_right (fun c => a (of_decide_eq_true c))]
  by_cases b : P < d64 wMin32
  · have b' := (F64.lt_iff fP f2).1 b
    rw [v2] at b'
    have p : F64.val P < 0 := lt_trans b' (by rw [hm]; norm_num)
    have k : F32.maxR < |F64.val P| := by rw [abs_of_neg p]; linarith only [b']
    rw [ite_eq_left (decide_eq_true b)]
    have e := (sign k).2 p
    have o := over k
    rw [e] at o
    refine .inr (.inr ⟨rfl, by rw [zpow_zero, one_mul]; linarith only [o], ?_⟩)
    have s0' : s ≤ 0 := by have := abs_nonneg s; rw [e] at this; linarith only [this]
    refine lt_of_le_of_ne s0' fun z => ?_
    rw [z, neg_zero] at o
    have : F32.ulp 0 ≤ F32.maxR := by
      have h1 : F32.ulp 0 ≤ F32.ulp 1 := Model.ulpAt_mono F32.fmt (by rw [abs_zero]; exact abs_nonneg _)
      have h2 : F32.ulp 1 ≤ 1 := by
        refine (F32.ulp_le_pow (E := 0) one_ne_zero (by norm_num) (by norm_num)).trans (by norm_num)
      exact (h1.trans h2).trans (by rw [maxR32_eq]; norm_num)
    linarith only [o, this]
  rw [ite_eq_right (fun c => b (of_decide_eq_true c))]
  have a' := not_lt.1 (fun c => a ((F64.lt_iff f1 fP).2 c))
  have b' := not_lt.1 (fun c => b ((F64.lt_iff fP f2).2 c))
  rw [v1] at a'
  rw [v2] at b'
  left
  have inM : |F64.val P| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    rw [← maxR32_eq']; exact abs_le.2 ⟨b', a'⟩
  by_cases t : 1 / 2 ^ 500 ≤ |s|
  · have := rndW_faithful_max (F := s) fP inM (by
      refine h.trans ?_
      have t8 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 40 * (1 / 2 ^ 500) := by norm_num
      have := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 40)
      norm_num only at this t8 ⊢
      linarith only [this, t8, s0])
    exact ⟨this.1, by rw [zpow_zero, one_mul]; exact this.2⟩
  · have t' := not_le.1 t
    have tP : |F64.val P| ≤ 1 / 2 ^ 400 := by
      have h1 := abs_sub_abs_le_abs_sub (F64.val P) s
      have t8 : 2 * (1 / 2 ^ 500) + 1 / 2 ^ 800 ≤ (1 : ℝ) / 2 ^ 400 := by norm_num
      have h2 : (1 / 2 ^ 26 + 1 / 2 ^ 38) * |s| ≤ 1 * |s| :=
        mul_le_mul_of_nonneg_right (by norm_num) s0
      linarith only [h, h1, h2, t', t8]
    obtain ⟨f, v⟩ := rndW_tiny fP tP
    refine ⟨f, ?_⟩
    rw [v, zero_sub, abs_neg, zpow_zero, one_mul]
    obtain ⟨c, hc, hu, -⟩ := F32.ulp_spec s
    rw [hu]
    refine t'.le.trans (le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) hc))
    norm_num

/-- `rsignW` in the promise of the `x·g(y)` products. -/
theorem rsignW_spec {P : Binary64} {s : ℝ} (fP : F64.Fin64 P)
    (h : |F64.val P - s| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 38) * |s| + 1 / 2 ^ 800) :
    F32.XLog.Close (rsignW P) s 0 :=
  (rsignW_close fP h).imp_right fun h => h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩

/-- `rsignW` in `pow`'s promise. -/
theorem rsignW_pow {P : Binary64} {s : ℝ} (fP : F64.Fin64 P)
    (h : |F64.val P - s| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 38) * |s| + 1 / 2 ^ 800) :
    Pow.Close32 (rsignW P) s 0 := by
  have hm : Pow.max32 = F32.maxR := by
    rw [maxR32_eq, Pow.max32_def]; norm_num
  rcases rsignW_close fP h with h | ⟨h1, h2, p⟩ | ⟨h1, h2, p⟩
  · exact .inl h
  · rw [zpow_zero, one_mul] at h2
    refine .inr ⟨?_, ?_⟩
    · rw [h1]; unfold Pow.infOf32; rw [ite_eq_right (not_lt.2 p)]; rfl
    · rw [abs_of_nonneg p, zpow_zero, one_mul, hm]; exact h2
  · rw [zpow_zero, one_mul] at h2
    refine .inr ⟨?_, ?_⟩
    · rw [h1]; unfold Pow.infOf32; rw [ite_eq_left p]; rfl
    · rw [abs_of_neg p, zpow_zero, one_mul, hm]; linarith only [h2]

/-- **The product by a logarithm** `L` of `G`. -/
theorem prodW (m : IR.Mode) {X L : Binary64} {G : ℝ} (fX : F64.Fin64 X) (fL : F64.Fin64 L)
    (hX : |F64.val X| ≤ 2 ^ 128) (hG : |G| ≤ 2 ^ 10)
    (hL : |F64.val L - G| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 40) * |G| + 1 / 2 ^ 999) :
    F64.Fin64 (mul64M m X L) ∧
      |F64.val (mul64M m X L) - F64.val X * G| ≤
        (1 / 2 ^ 26 + 1 / 2 ^ 39) * |F64.val X * G| + 1 / 2 ^ 850 := by
  have a0 := abs_nonneg (F64.val X)
  have e1 : |F64.val X * F64.val L - F64.val X * G| ≤
      (1 / 2 ^ 26 + 1 / 2 ^ 40) * |F64.val X * G| + 1 / 2 ^ 870 := by
    rw [← mul_sub, abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hL a0
    have h2 := mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 999)
    have h3 : (2 : ℝ) ^ 128 * (1 / 2 ^ 999) ≤ 1 / 2 ^ 870 := by norm_num
    generalize (1 : ℝ) / 2 ^ 999 = w at *
    linarith only [h1, h2, h3]
  have e2 : |F64.val X * G| ≤ 2 ^ 138 := by
    rw [abs_mul]; exact (mul_le_mul hX hG (abs_nonneg _) (by positivity)).trans (by norm_num)
  have t : (1 : ℝ) / 2 ^ 870 ≤ 1 := by norm_num
  have e3 : |F64.val X * F64.val L| ≤ 2 * |F64.val X * G| + 1 / 2 ^ 870 := by
    have h1 := abs_sub_abs_le_abs_sub (F64.val X * F64.val L) (F64.val X * G)
    have h2 : (1 / 2 ^ 26 + 1 / 2 ^ 40) * |F64.val X * G| ≤ 1 * |F64.val X * G| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h1, h2, e1]
  obtain ⟨f, e⟩ := mulM_err m fX fL (by
    refine e3.trans (le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : 140 ≤ 1023)))
    have : (2 : ℝ) ^ 140 = 4 * 2 ^ 138 := by norm_num
    have one : (1 : ℝ) ≤ 2 ^ 138 := one_le_pow₀ (by norm_num)
    rw [this]; generalize (2 : ℝ) ^ 138 = B at *
    linarith only [e2, t, one])
  refine ⟨f, ?_⟩
  change |F64.val (ExecFloat.Binary.mul X L m) - _| ≤ _
  have hu : 2 * F64.u = 1 / 2 ^ 52 := by unfold F64.u; norm_num
  have hη : 2 * F64.η ≤ 1 / 2 ^ 900 := by norm_num [F64.η]
  rw [hu] at e
  have tri := abs_sub_le (F64.val (ExecFloat.Binary.mul X L m)) (F64.val X * F64.val L) (F64.val X * G)
  have t2 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 870) + 1 / 2 ^ 900 + 1 / 2 ^ 870 ≤ 1 / 2 ^ 850 := by norm_num
  have h4 := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have h5 : (1 / 2 ^ 26 + 1 / 2 ^ 40) * |F64.val X * G| + 1 / 2 ^ 52 * (2 * |F64.val X * G|) ≤
      (1 / 2 ^ 26 + 1 / 2 ^ 39) * |F64.val X * G| := by
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith only [tri, e, e1, h4, h5, t2, hη]

/-- A logarithm within `16` ulp, as a bound relative to it. -/
theorem log_rel {L : Binary64} {G : ℝ} (h : |F64.val L - G| ≤ 2 ^ 4 * F64.ulp G) :
    |F64.val L - G| ≤ 1 / 2 ^ 48 * |G| + 1 / 2 ^ 1000 := by
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left (F64.ulp64_le G) (by positivity : (0 : ℝ) ≤ 2 ^ 4)
  refine this.trans ?_
  have t : (2 : ℝ) ^ 4 * (1 / 2 ^ 1074) ≤ 1 / 2 ^ 1000 := by norm_num
  have e : (2 : ℝ) ^ 4 * (1 / 2 ^ 52) = 1 / 2 ^ 48 := by norm_num
  rw [mul_add, ← mul_assoc, e]
  linarith only [t]

/-- The logarithm of a binary32 `y > 0` that `LogAt` gives. -/
theorem logAt32 {l : Binary64 → Binary64} (hl : LogAt l) {Y : Binary64} (fY : F64.Fin64 Y)
    (h1 : 1 / 2 ^ 149 ≤ F64.val Y) (h2 : F64.val Y ≤ 2 ^ 129) :
    F64.Fin64 (l Y) ∧ |Real.log (F64.val Y)| ≤ 2 ^ 10 ∧
      |F64.val (l Y) - Real.log (F64.val Y)| ≤
        1 / 2 ^ 48 * |Real.log (F64.val Y)| + 1 / 2 ^ 1000 := by
  obtain ⟨f, e⟩ := hl Y fY h1
  refine ⟨f, ?_, log_rel e⟩
  have p : (0 : ℝ) < 1 / 2 ^ 149 := by positivity
  have a := Real.log_le_log p h1
  have b := Real.log_le_log (p.trans_le h1) h2
  rw [one_div, Real.log_inv, Real.log_pow] at a
  rw [Real.log_pow] at b
  have L := Real.log_two_lt_d9
  push_cast at a b
  rw [abs_le]; constructor <;> linarith only [a, b, L]

/-- A finite positive binary32 is in `[2^-149, 2^128]`. -/
theorem pos32_bounds {x : Binary32} (fx : F32.Fin32 x) (hx : 0 < F32.val x) :
    1 / 2 ^ 149 ≤ F32.val x ∧ F32.val x ≤ 2 ^ 128 := by
  constructor
  · obtain ⟨n, e, hn, -, he⟩ := F32.onGrid_val fx
    have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
    have hn0 : 0 < (n : ℝ) := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) p.le
      rw [hn] at hx; linarith only [this, hx]
    have hn1 : (1 : ℝ) ≤ n := by
      have : 0 < n := by exact_mod_cast hn0
      exact_mod_cast this
    rw [hn, show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]
    refine (zpow_le_zpow_right₀ (by norm_num) he).trans ?_
    have := mul_le_mul_of_nonneg_right hn1 p.le
    linarith only [this]
  · refine (le_abs_self _).trans ((F32.abs_val_le_max fx).trans ?_)
    change F32.maxR ≤ _
    rw [maxR32_eq]; norm_num

/-- **The shell of the `x·g(y)` products** around a kernel `kr`. -/
theorem shellW_spec {g : ℝ → ℝ} {lo pt : Binary32} {qlo qpt : ℝ}
    (hlo : F32.Fin32 lo ∧ F32.val lo = qlo) (hpt : F32.Fin32 pt ∧ F32.val pt = qpt) (hlp : qlo < qpt)
    (kr : Binary32 → Binary32 → Binary32)
    (hk : ∀ x y : Binary32, F32.Fin32 x → F32.Fin32 y → F32.val x ≠ 0 → qlo < F32.val y →
      F32.XLog.Close (kr x y) (F32.val x * g (F32.val y)) 0) :
    F32.XLog.Spec32 g qlo qpt (F32.XLog.shell lo pt kr) 0 := by
  obtain ⟨flo, vlo⟩ := hlo
  obtain ⟨fpt, vpt⟩ := hpt
  have he := F32.XLog.shell_ends flo fpt (by rw [vlo, vpt]; exact hlp) kr
  rw [vlo, vpt] at he
  refine ⟨fun x y fx fy hy => ?_, he⟩
  by_cases h0 : F32.val x = 0
  · rw [he.2.1 x y fx h0 (F32.not_nan_of_fin fy), h0, zero_mul]
    have z : F32.Fin32 F32.zero32 ∧ F32.val F32.zero32 = 0 := by
      have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
    refine .inl ⟨z.1, ?_⟩
    rw [z.2, sub_self, abs_zero, zpow_zero, one_mul]
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec 0
    exact hc ▸ (zpow_pos (by norm_num) c).le
  · rw [F32.XLog.shell_main kr fx h0 fy ((F32.lt_iff flo fy).2 (by rw [vlo]; exact hy))]
    exact hk x y fx fy h0 hy

/-- `x·L` rounded, `L` a logarithm close to `G`. -/
theorem kerW_close (m : IR.Mode) {x : Binary32} (fx : F32.Fin32 x) {L : Binary64} {G : ℝ}
    (fL : F64.Fin64 L) (hG : |G| ≤ 2 ^ 10)
    (hL : |F64.val L - G| ≤ (1 / 2 ^ 26 + 1 / 2 ^ 40) * |G| + 1 / 2 ^ 999) :
    F32.XLog.Close (rsignW (mul64M m (extM m x) L)) (F32.val x * G) 0 := by
  obtain ⟨fX, vX⟩ := extM_spec m fx
  have hx : |F64.val (extM m x)| ≤ 2 ^ 128 := by
    rw [vX]
    refine (F32.abs_val_le_max fx).trans ?_
    change F32.maxR ≤ _
    rw [maxR32_eq]; norm_num
  obtain ⟨f, e⟩ := prodW m fX fL hx hG hL
  rw [vX] at e
  refine rsignW_spec f (e.trans ?_)
  have h1 : (1 / 2 ^ 26 + 1 / 2 ^ 39) * |F32.val x * G| ≤
      (1 / 2 ^ 26 + 1 / 2 ^ 38) * |F32.val x * G| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have h2 : (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 800 := by norm_num
  linarith only [h1, h2]

/-- A bound within `2^-48` is within the one `kerW_close` needs. -/
theorem loose {a G : ℝ} (h : a ≤ 1 / 2 ^ 48 * |G| + 1 / 2 ^ 1000) :
    a ≤ (1 / 2 ^ 26 + 1 / 2 ^ 40) * |G| + 1 / 2 ^ 999 := by
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) (by norm_num))

private theorem ite_evalM (m : IR.Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) {c' : Bool} {a' b' : t.denote}
    (hc : c.evalM m pool ρ = c') (ha : a.evalM m pool ρ = a') (hb : b.evalM m pool ρ = b') :
    (Exp.ite c a b).evalM m pool ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

/-- The shell of the `x·g(y)` products, run in a mode. -/
theorem shellIR_evalM (m : IR.Mode) (nm sfx : String) (lo pt : Nat) (kr : Exp [.f32, .f32] .f32)
    (x y : Binary32) :
    (F32.XLog.shellIR nm sfx lo pt kr).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      F32.XLog.shell (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt)
        (fun x y => kr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))) x y := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hp
  have nr : ∀ {t : Ty} (e : Exp [.f32, .f32] t) (v : t.denote), e.noRnd = true →
      e.eval (.cons y (.cons x .nil)) = v → e.evalM m pool (.cons y (.cons x .nil)) = v :=
    fun e v h he => by rw [Exp.evalM_of_noRnd m _ _ h, hp]; exact he
  have hc := nr _ _ (show (F32.XLog.coldIR lo pt).noRnd = true from rfl)
    (F32.XLog.coldIR_eval lo pt x y)
  unfold F32.XLog.shellIR F32.XLog.shell
  exact ite_evalM m pool _ _ _ _ (nr _ _ rfl rfl)
    (ite_evalM m pool _ _ _ _ (nr _ _ rfl rfl)
      (ite_evalM m pool _ _ _ _ (nr _ _ rfl rfl) rfl hc) hc) hc

end Mathri.Special.F32
