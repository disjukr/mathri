/-
`csinhf_pe0` and `ccoshf_pe0` for the directed modes keep the promises of round-to-nearest.
-/
module

public import Mathri.Complex.Sinh.F32.AnyMode.Fn
import Mathri.F32.InTiny
import Mathri.Complex.NonFinite
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

/-! ## The main arm -/

private theorem abs_mono {F : ℝ → ℝ} (hF : F = Real.sinh ∨ F = Real.cosh) {a b : ℝ}
    (h : |a| ≤ |b|) : |F a| ≤ |F b| := by
  rcases hF with rfl | rfl
  · rw [Real.abs_sinh, Real.abs_sinh]; exact Real.sinh_le_sinh.2 h
  · rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)]; exact Real.cosh_le_cosh.2 h

private theorem mul_pos_of {F : ℝ → ℝ} (hF : F = Real.sinh ∨ F = Real.cosh) {a b : ℝ}
    (h : 0 < a * b) : 0 < F a * F b := by
  rcases hF with rfl | rfl
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos (Real.sinh_pos_iff.2 h1) (Real.sinh_pos_iff.2 h2)
    · exact mul_pos_of_neg_of_neg (Real.sinh_neg_iff.2 h1) (Real.sinh_neg_iff.2 h2)
  · exact mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- One part: `F` is `sinh` or `cosh`, `G` is `sin y` or `cos y`. -/
theorem partM {m : Mode} (hm : m.Dir) {F : ℝ → ℝ} {x : Binary32} {fa gb : Binary64} {G : ℝ}
    (hx : F32.Fin32 x) (hF : F = Real.sinh ∨ F = Real.cosh)
    (hfa : Rel fa (F (val (cutF (extF x)))) ud) (hgb : Rel gb G ud) (hG1 : |G| ≤ 1)
    (hG : G = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |G|) :
    Close32 (near32M m (dirM m) (ExecFloat.Binary.mul fa gb m)) (F (F32.val x) * G) 0 := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨-, f2, f3⟩ := cutF_spec fx
  rw [vx] at f3
  set t := val (cutF (extF x))
  have hX : t = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |t| := by
    by_cases h0 : t = 0
    · exact .inl h0
    right
    rcases f3 with h | ⟨h, -⟩
    · rw [h] at h0 ⊢; exact min32 hx h0
    · rw [h]; norm_num
  have hle : |F t| ≤ Real.cosh t := by
    rcases hF with rfl | rfl
    · exact abs_sinh_le_cosh t
    · rw [abs_of_pos (Real.cosh_pos t)]
  have hup : |F t| ≤ 2 ^ (300 : ℤ) := by
    have := hle.trans ((cosh_le_exp_abs t).trans (exp_le_two_pow 300 (f2.trans (by norm_num))))
    exact_mod_cast this
  have hlo : F t = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |F t| := by
    rcases hF with rfl | rfl
    · by_cases h0 : t = 0
      · left; rw [h0, Real.sinh_zero]
      · right; exact le_trans (hX.resolve_left h0) (abs_le_abs_sinh t)
    · right
      rw [abs_of_pos (Real.cosh_pos t)]
      exact le_trans (by norm_num) (Real.one_le_cosh t)
  have h299 : F t * G = 0 ∨ (2 : ℝ) ^ (-299 : ℤ) ≤ |F t * G| := by
    rcases hlo with h | h
    · left; rw [h, zero_mul]
    rcases hG with h' | h'
    · left; rw [h', mul_zero]
    right
    rw [abs_mul]
    calc (2 : ℝ) ^ (-299 : ℤ) = 2 ^ (-149 : ℤ) * 2 ^ (-150 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul h h' (by positivity) (abs_nonneg _)
  have hn : F t * G = 0 ∨ ((2 : ℝ) ^ (-600 : ℤ) ≤ |F t * G| ∧ |F t * G| ≤ 2 ^ (400 : ℤ)) := by
    refine h299.imp id fun h => ⟨(zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h, ?_⟩
    rw [abs_mul]
    calc |F t| * |G| ≤ 2 ^ (300 : ℤ) * 1 := mul_le_mul hup hG1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hw := relM_mul m hfa hgb hn
  have h300 : F t * G = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |F t * G| :=
    h299.imp id fun h => (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h
  rcases f3 with h | ⟨h1, h2, h3⟩
  · rw [← h]
    exact near32_close hm hw (h300.imp id fun h => (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)
  rcases hG with h' | h'
  · rw [h', mul_zero] at hw ⊢
    exact near32_close hm hw (.inl rfl)
  have hbig : (2 : ℝ) ^ 280 ≤ |F t| := by
    have h200 : (200 : ℝ) ≤ |t| := h1.ge
    rcases hF with rfl | rfl
    · exact sinh_ge 280 (le_trans (by norm_num) h200)
    · refine (sinh_ge 280 (t := t) (le_trans (by norm_num) h200)).trans ?_
      rw [abs_of_pos (Real.cosh_pos t)]; exact abs_sinh_le_cosh t
  have hG0 : G ≠ 0 := by
    rintro rfl; rw [abs_zero] at h'; exact absurd h' (not_le.2 (by positivity))
  have hmono : |F t| ≤ |F (F32.val x)| := abs_mono hF (by rw [h1]; exact h2.le)
  have hsign : 0 < F t * F (F32.val x) := mul_pos_of hF h3
  refine near32_big (v := F t * G) (hw.mono (by norm_num)) ?_ ?_ ?_
  · rw [abs_mul]
    calc (2 : ℝ) ^ 130 = 2 ^ 280 * 2 ^ (-150 : ℤ) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul hbig h' (by positivity) (abs_nonneg _)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hmono (abs_nonneg _)
  · have := mul_pos hsign (mul_self_pos.2 hG0)
    linarith only [this]

/-! ## The certified programs -/

section

variable (R : RealsM) {m : Mode} (hm : m.Dir)
include hm

omit hm in
private theorem cosh_t {x : Binary32} (hx : F32.Fin32 x) :
    Real.cosh (val (cutF (extF x))) < 2 ^ 1024 := by
  obtain ⟨-, h, -⟩ := cutF_spec (F64.ext_spec hx).1
  refine ((cosh_le_exp_abs _).trans (exp_le_two_pow 300 (h.trans (by norm_num)))).trans_lt ?_
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem sh_t {x : Binary32} (hx : F32.Fin32 x) : Rel ((gsinh R).runM m (cutF (extF x)))
    (Real.sinh (val (cutF (extF x)))) ud :=
  rel_gsinh hm (cutF_spec (F64.ext_spec hx).1).1 R.sinh_ok
    ((abs_sinh_le_cosh _).trans_lt (cosh_t hx))

private theorem ch_t {x : Binary32} (hx : F32.Fin32 x) : Rel ((gcosh R).runM m (cutF (extF x)))
    (Real.cosh (val (cutF (extF x)))) ud :=
  rel_gcosh hm (cutF_spec (F64.ext_spec hx).1).1 R.cosh_ok (cosh_t hx)

private theorem s_t {y : Binary32} (hy : F32.Fin32 y) :
    Rel ((gsin R).runM m (extF y)) (Real.sin (F32.val y)) ud := by
  have := rel_gsin (n := "mathri_c_gsin") hm (F64.ext_spec hy).1 R.sin_ok
  rwa [(F64.ext_spec hy).2] at this

private theorem c_t {y : Binary32} (hy : F32.Fin32 y) :
    Rel ((gcos R).runM m (extF y)) (Real.cos (F32.val y)) ud := by
  have := rel_gcos (n := "mathri_c_gcos") hm (F64.ext_spec hy).1 R.cos_ok
  rwa [(F64.ext_spec hy).2] at this

omit hm in
private theorem sin_0 {y : Binary32} (hy : F32.Fin32 y) :
    Real.sin (F32.val y) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.sin (F32.val y)| := by
  by_cases h : F32.val y = 0
  · left; rw [h, Real.sin_zero]
  · right
    obtain ⟨f, v⟩ := F64.ext_spec hy
    have := sin_lower64 f (e := -149) (by norm_num) (by rw [v]; exact min32 hy h)
    rwa [v] at this

omit hm in
private theorem cos_0 {y : Binary32} (hy : F32.Fin32 y) :
    Real.cos (F32.val y) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.cos (F32.val y)| := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := cos_lower64 f
  rw [v] at this
  exact .inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans this)

omit hm in
private theorem sin_ne {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    Real.sin (F32.val y) ≠ 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := sin_lower64 f (e := -149) (by norm_num) (by rw [v]; exact min32 hy h)
  rw [v] at this
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

omit hm in
private theorem cos_ne {y : Binary32} (hy : F32.Fin32 y) : Real.cos (F32.val y) ≠ 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := cos_lower64 f
  rw [v] at this
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

theorem csinhfAlt_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((csinhfAlt R).runM m x y) (Complex.sinh (c32 (x, y))) 0 := by
  have e : (csinhfAlt R).runM m x y = _ :=
    (shellE_finM m x y _ _ (sinhSpecial (gsin R) (gcos R)) hx hy).trans
      (mainA_ev m x y (gsinh R) (gcos R) (gcosh R) (gsin R) hx hy)
  rw [e]
  unfold CClose32 c32
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2]
  exact ⟨partM hm hx (.inl rfl) (sh_t R hm hx) (c_t R hm hy) (Real.abs_cos_le_one _) (cos_0 hy),
    partM hm hx (.inr rfl) (ch_t R hm hx) (s_t R hm hy) (Real.abs_sin_le_one _) (sin_0 hy)⟩

theorem ccoshfAlt_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((ccoshfAlt R).runM m x y) (Complex.cosh (c32 (x, y))) 0 := by
  have e : (ccoshfAlt R).runM m x y = _ :=
    (shellE_finM m x y _ _ (coshSpecial (gsin R) (gcos R)) hx hy).trans
      (mainA_ev m x y (gcosh R) (gcos R) (gsinh R) (gsin R) hx hy)
  rw [e]
  unfold CClose32 c32
  rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2]
  exact ⟨partM hm hx (.inr rfl) (ch_t R hm hx) (c_t R hm hy) (Real.abs_cos_le_one _) (cos_0 hy),
    partM hm hx (.inl rfl) (sh_t R hm hx) (s_t R hm hy) (Real.abs_sin_le_one _) (sin_0 hy)⟩

/-! ### The special values -/

omit hm in
/-- At zero the guarded odd functions are the argument. -/
private theorem odd_zero (f : Fn1D) (n : String) {z : Binary32} (hz : Zero32 z) :
    (gOdd f n).runM m (extF z) = extF z :=
  gOdd_zero f n m (fin_ext_zero hz).1 (fin_ext_zero hz).2

omit hm in
private theorem sin_at {z : Binary32} (hz : Zero32 z) : (gsin R).runM m (extF z) = extF z :=
  odd_zero _ _ hz

omit hm in
private theorem sinh_at {z : Binary32} (hz : Zero32 z) :
    (gsinh R).runM m (cutF (extF z)) = extF z := by
  rw [(ext_zero_cases hz).2.2]; exact odd_zero _ _ hz

omit hm in
private theorem one_at (f : Fn1D) (n : String) {z : Binary32} (hz : Zero32 z) :
    (gEven f n).runM m (extF z) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
  rw [gEven_runM, ite_eq_left]
  obtain ⟨f', v⟩ := fin_ext_zero hz
  by_contra c
  have := (tiny_iff f').2 c
  rw [v, abs_zero] at this
  exact absurd this (not_le.2 (by positivity))

private theorem near_zero {z : Binary32} (hz : Zero32 z) : near32M m (dirM m) (extF z) = z := by
  have h := near32_zero hm
  rcases eq_zero32 hz.1 hz.2 with rfl | rfl
  · rw [ext_zero.1]; exact h.1
  · rw [ext_zero.2]; exact h.2

omit hm in
private theorem pos_val {a : Binary64} {v : ℝ} (h : Rel a v ud) (hv : 1 ≤ v) : 0 < val a := by
  have h2 := (abs_le.1 h.2).1
  rw [ud_eq, abs_of_pos (by linarith only [hv])] at h2
  linarith only [hv, h2]

theorem csinhfAlt_ends : CsinhEnds32 ((csinhfAlt R).runM m) := by
  have udl : ud < 1 := by rw [ud_eq]; norm_num
  have sp : ∀ x y : Binary32, ¬ (F32.Fin32 x ∧ F32.Fin32 y) →
      (csinhfAlt R).runM m x y = evM m x y (sinhSpecial (gsin R) (gcos R)) :=
    fun x y h => shellE_notM m x y _ _ _ h
  have v := fun x y => sinhSpecial_evM m x y (gsin R) (gcos R) (fun y hy => c_t R hm hy)
    (fun y hy => s_t R hm hy) (fun y hy h => sin_ne hy h) (fun y hy => cos_ne hy)
  refine csinhf_ends_of (S := fun y => (gsin R).runM m (extF y))
    (C := fun y => (gcos R).runM m (extF y)) udl (fun y hy => s_t R hm hy)
    (fun y hy => c_t R hm hy) (fun y hy h => sin_ne hy h) (fun y hy => cos_ne hy)
    (fun x y hx hy => ?_) (fun x y hx hy => (sp x y fun h => hx h.1).trans ((v x y).1 hy))
    (fun x y hx hy h0 => (sp x y fun h => hx h.1).trans ((v x y).2.1 hx hy h0))
    (fun x y hy => (sp x y fun h => hy h.2).trans ((v x y).2.2 hy))
  have e : (csinhfAlt R).runM m x y = _ :=
    (shellE_finM m x y _ _ (sinhSpecial (gsin R) (gcos R)) hx hy.1).trans
      (mainA_ev m x y (gsinh R) (gcos R) (gcosh R) (gsin R) hx hy.1)
  rw [e]
  have z1 := (ext_zero_cases hy).1
  refine ⟨?_, fun h => ?_⟩
  · have c := ch_t R hm hx
    have p := pos_val c (Real.one_le_cosh _)
    show near32M m (dirM m) (ExecFloat.Binary.mul _ _ m) = y
    rw [sin_at R hy, mul64_zero m _ c.1 z1, (pos_mul_zero c.1 p z1).1]
    exact near_zero hm hy
  · have w1 := (ext_zero_cases h).1
    show near32M m (dirM m) (ExecFloat.Binary.mul _ _ m) = x
    have one : (gcos R).runM m (extF y) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 :=
      one_at _ _ hy
    have o1 : F64.Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) := by decide
    rw [sinh_at R h, one, zero_mul64 m _ o1 w1]
    have e1 : extF x * (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = extF x := by
      rcases w1 with w | w <;> rw [w] <;> decide +kernel
    rw [e1]
    exact near_zero hm h

theorem ccoshfAlt_ends : CcoshEnds32 ((ccoshfAlt R).runM m) := by
  have udl : ud < 1 := by rw [ud_eq]; norm_num
  have sp : ∀ x y : Binary32, ¬ (F32.Fin32 x ∧ F32.Fin32 y) →
      (ccoshfAlt R).runM m x y = evM m x y (coshSpecial (gsin R) (gcos R)) :=
    fun x y h => shellE_notM m x y _ _ _ h
  have v := fun x y => coshSpecial_evM m x y (gsin R) (gcos R) (fun y hy => c_t R hm hy)
    (fun y hy => s_t R hm hy) (fun y hy h => sin_ne hy h) (fun y hy => cos_ne hy)
  refine ccoshf_ends_of (S := fun y => (gsin R).runM m (extF y))
    (C := fun y => (gcos R).runM m (extF y)) udl (fun y hy => s_t R hm hy)
    (fun y hy => c_t R hm hy) (fun y hy h => sin_ne hy h) (fun y hy => cos_ne hy)
    (fun x y hx hy => ?_) (fun x y hx hy => (sp x y fun h => hx h.1).trans ((v x y).1 hx hy))
    (fun x y hx hy h0 => (sp x y fun h => hx h.1).trans ((v x y).2.1 hx hy h0))
    (fun x y hy => (sp x y fun h => hy h.2).trans ((v x y).2.2 hy))
  have e : (ccoshfAlt R).runM m x y = _ :=
    (shellE_finM m x y _ _ (coshSpecial (gsin R) (gcos R)) hx.1 hy.1).trans
      (mainA_ev m x y (gcosh R) (gcos R) (gsinh R) (gsin R) hx.1 hy.1)
  rw [e]
  have ch : (gcosh R).runM m (cutF (extF x)) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
    rw [(ext_zero_cases hx).2.2]; exact one_at _ _ hx
  have co : (gcos R).runM m (extF y) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 :=
    one_at _ _ hy
  have one : F32.Fin32 (near32M m (dirM m) (ExecFloat.Binary.mul
        (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
        (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m)) ∧
      near32M m (dirM m) (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
        (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m) =
        ExecFloat.Binary.ofNatBits 0x3f800000 := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · show F32.Fin32 (near32M m (dirM m) (ExecFloat.Binary.mul _ _ m))
    rw [ch, co]; exact one.1
  · show F32.val (near32M m (dirM m) (ExecFloat.Binary.mul _ _ m)) = 1
    rw [ch, co, one.2, F32.one32_spec.2]
  · show near32M m (dirM m) (ExecFloat.Binary.mul _ _ m) = rndF (extF x * extF y)
    have z1 := (ext_zero_cases hy).1
    rw [sinh_at R hx, sin_at R hy, mul64_zero m _ (fin_ext_zero hx).1 z1]
    rcases eq_zero32 hx.1 hx.2 with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;>
      rcases hm with rfl | rfl | rfl <;> decide +kernel

theorem csinhfAlt_sound : CsinhSpec32 ((csinhfAlt R).runM m) 0 :=
  ⟨fun _ _ hx hy => csinhfAlt_close R hm hx hy, csinhfAlt_ends R hm⟩

theorem ccoshfAlt_sound : CcoshSpec32 ((ccoshfAlt R).runM m) 0 :=
  ⟨fun _ _ hx hy => ccoshfAlt_close R hm hx hy, ccoshfAlt_ends R hm⟩

end

end Mathri.Complex.Sinh
