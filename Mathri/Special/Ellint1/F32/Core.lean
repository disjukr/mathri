/-
`F(φ)/sin φ` in binary64 for `0 ≤ φ ≤ π/2` (`corF`), from `c ≈ cos φ`, `q ≈ 1 - k² sin² φ`, `s2 ≈ sin² φ`, `m = k²` and
`m1 ≈ 1 - k²`: two halvings and `p6` where `q ≥ 0.05`, six and `p3` elsewhere, out of line. `corF_spec`: relatively within
`4.6·10^-9`, under `2^-27.6`.
-/
module

public import Mathri.Special.Ellint1.F32.Step
public import Mathri.Special.Ellint1.F32.Ser
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Special.Real.EllRed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Mathri.Special.Ellint1.F32

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.EllSer FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The sum about the center: `C/√A·P(s2/A)`, `A = x + y + z`. -/
def endF (P : Binary64 → Binary64) (C : ℕ) (r : Binary64 × Binary64 × Binary64) (s2 : Binary64) : Binary64 :=
  let A := r.1 + r.2.1 + r.2.2
  d64 C / ExecFloat.Binary.sqrt A * P (s2 / A)

/-- After `n` halvings; `C` the word of `2^n·√3`. -/
def armF (P : Binary64 → Binary64) (n C : ℕ) (c q s2 : Binary64) : Binary64 :=
  let f := fst c (ExecFloat.Binary.sqrt q)
  endF P C (tri (n - 1) f.1 f.2.1 f.2.2) s2

def corF (b : Bool) (c q s2 m m1 : Binary64) : Binary64 :=
  if q < d64 0x3fa999999999999a then armF (fun t => p3 b t m m1) 6 0x405bb67ae8584caa c q s2
  else armF (fun t => p6 b t m m1) 2 0x401bb67ae8584caa c q s2

section IR

variable {Γ : List Ty}

private theorem let_eval {nm : String} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (pool : ℕ → Binary32) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalP pool ρ = b.evalP pool (.cons (e.evalP pool ρ) ρ) := rfl

/-- The kernel `ops` of `[t, m, m1]`: `t` in front, `m1`, `m` at `v# (a + 1)`, `v# (a + 2)`. -/
def pIR (b : Bool) (six : Bool) (t m m1 : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) (params := ["m1", "m", "t"])
    ((if b then "ellint_f" else "ellint_f_nofma") ++ if six then "_ser" else "_ser_slow") .hot
    (kIR (Γ := []) (if six then (if b then p6Ops else p6OpsN) else if b then p3Ops else p3OpsN) (if six then p6C else p3C) 3)
    (.tcons m1 (.tcons m (.tcons t .tnil)))

theorem pIR_eval (pool : ℕ → Binary32) (b six : Bool) (t m m1 : Exp Γ .f64) (ρ : Env Γ) :
    (pIR b six t m m1).evalP pool ρ =
      (if six then p6 b else p3 b) (t.evalP pool ρ) (m.evalP pool ρ) (m1.evalP pool ρ) := by
  cases six
  · exact kIR_eval (Γ := []) (if b then p3Ops else p3OpsN) p3C 3 pool
      (.cons (t.evalP pool ρ) (.cons (m.evalP pool ρ) (.cons (m1.evalP pool ρ) .nil)))
  · exact kIR_eval (Γ := []) (if b then p6Ops else p6OpsN) p6C 3 pool
      (.cons (t.evalP pool ρ) (.cons (m.evalP pool ρ) (.cons (m1.evalP pool ρ) .nil)))

/-- `armF`, on `[m1, m, s2, q, c]`. -/
def armIR (b six : Bool) (n C : ℕ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "d" (.sqrt64 (v# 3)) <| .let_ "cd" (.add64 (v# 5) (v# 0)) <| .let_ "c1" (.add64 (v# 6) (.f64 0x3ff0000000000000)) <|
  .let_ "d1" (.add64 (v# 2) (.f64 0x3ff0000000000000)) <|
  -- [d1, c1, cd, d, m1, m, s2, q, c]
  .let_ "x0" (.mul64 (v# 2) (v# 1)) <| .let_ "y0" (.mul64 (v# 3) (v# 1)) <| .let_ "z0" (.mul64 (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["xn", "yn", "zn"]) (triIR (n - 1)) <|
  -- [zn, yn, xn, z0, y0, x0, d1, c1, cd, d, m1, m, s2, q, c]
  .let_ "A" (.add64 (.add64 (v# 2) (v# 1)) (v# 0)) <|
  .let_ "t" (.div64 (v# 13) (v# 0)) <|
  .mul64 (.div64 (.f64 C) (.sqrt64 (v# 1))) (pIR b six (v# 0) (v# 13) (v# 12))

theorem armIR_eval (pool : ℕ → Binary32) (b six : Bool) (n C : ℕ) (c q s2 m m1 : Binary64) (ρ : Env Γ) :
    (armIR b six n C).evalP pool (.cons m1 (.cons m (.cons s2 (.cons q (.cons c ρ))))) =
      armF (fun t => (if six then p6 b else p3 b) t m m1) n C c q s2 := by
  unfold armIR armF endF fst
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, let_eval]
  refine (tri_unpack pool (n - 1) _ _ _ _ _ _).trans ?_
  refine (let_eval _ _ _ _).trans ((let_eval _ _ _ _).trans ?_)
  exact congrArg₂ (fun u v : Binary64 => u * v) rfl (pIR_eval pool b six _ _ _ _)

/-- `corF`, on `[m1, m, s2, q, c]`: a function of its own. -/
def corBody (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "F(phi)/sin(phi) from c = cos(phi), q = 1 - k^2 sin(phi)^2, s2 = sin(phi)^2, m = k^2, m1 = 1 - m:") <|
  .note (.rem "two halvings of the angle, in Carlson's form, and a series about the mean of x, y, z.") <|
  .ite (.expect (.lt64 (v# 3) (.f64 0x3fa999999999999a)) false)
    (.call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["c", "q", "s2", "m", "m1"]) (if b then "ellint_1f_slow" else "ellint_1f_nofma_slow")
      .cold (.note (.rem "q < 0.05: six halvings.") <| armIR (Γ := []) b false 6 0x405bb67ae8584caa)
      (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
    (armIR (Γ := []) b true 2 0x401bb67ae8584caa)

theorem corBody_eval (pool : ℕ → Binary32) (b : Bool) (c q s2 m m1 : Binary64) :
    (corBody b).evalP pool (.cons m1 (.cons m (.cons s2 (.cons q (.cons c .nil))))) = corF b c q s2 m m1 := by
  have h1 := armIR_eval (Γ := []) pool b false 6 0x405bb67ae8584caa c q s2 m m1 .nil
  have h2 := armIR_eval (Γ := []) pool b true 2 0x401bb67ae8584caa c q s2 m m1 .nil
  refine Eq.trans ?_ (congrArg₂ (fun u v : Binary64 => if q < d64 0x3fa999999999999a then u else v) h1 h2)
  unfold corBody
  show (if decide (q < d64 0x3fa999999999999a) = true then _ else _) = _
  simp only [decide_eq_true_eq]
  rfl

end IR

/-! ## The value -/

/-- What the arguments approximate, with `σ = sin² φ`. -/
structure CorIn (m σ : ℝ) (c q s2 mf m1 : Binary64) : Prop where
  st : StZ m σ 1
  q0 : 1 / 2 ^ 48 ≤ 1 - m * σ
  hc : Ap 1024 64 c √(1 - σ)
  hq : Ap 8192 64 q (1 - m * σ)
  hs : Ap 8192 128 s2 σ
  fm : Fin64 mf
  em : val mf = m
  f1 : Fin64 m1
  e1 : |val m1 - (1 - m)| ≤ 1 / 2 ^ 52

variable {m σ : ℝ} {c q s2 mf m1 : Binary64}

/-- The first kind over `√σ`, as the series has it: `C·I`. -/
theorem F_ser (h : StZ m σ 1) (n : ℕ) {T : ℝ} (hT : T = σ / (3 * zs m σ (n + 1) - (1 + m) * σ)) :
    incF m (Real.arcsin √σ) = √σ * (2 ^ (n + 1) * √3 / √(3 * zs m σ (n + 1) - (1 + m) * σ) * ∫ w in (0 : ℝ)..1, w ^ 0 *
      (√(1 - (3 * (1 - m + m ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3 * (w ^ 2) ^ 3)))⁻¹) := by
  have z := zs_st h (n + 1)
  have hz := zs_lt h n
  set ζ := zs m σ (n + 1)
  have A0 : 0 < 3 * ζ - (1 + m) * σ := by linarith only [z.y, hz, z.z0]
  have ht : 3 * T = σ / (ζ - (1 + m) / 3 * σ) := by
    have : 0 < ζ - (1 + m) / 3 * σ := by linarith only [A0]
    rw [hT]; field_simp
  rw [incF_chain h (n + 1), F_end z hz ht, hT, show 3 * (σ / (3 * ζ - (1 + m) * σ)) = σ * 3 / (3 * ζ - (1 + m) * σ) by ring,
    Real.sqrt_div (by have := h.s0; positivity), Real.sqrt_mul h.s0, ← hT]
  have e : ∀ w : ℝ, (1 - m + m ^ 2) / 3 * (σ * 3 / (3 * ζ - (1 + m) * σ)) ^ 2 * (w ^ 2) ^ 2 +
      (2 - m) * (1 - 2 * m) * (1 + m) / 27 * (σ * 3 / (3 * ζ - (1 + m) * σ)) ^ 3 * (w ^ 2) ^ 3 =
      3 * (1 - m + m ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3 * (w ^ 2) ^ 3 := fun w => by
    rw [hT]; ring
  simp only [e]
  ring

/-- The first kind over `√σ` is at least `1`. -/
theorem one_le_F (h : StZ m σ 1) (s0 : 0 < σ) {F : ℝ} (hF : incF m (Real.arcsin √σ) = √σ * F) : 1 ≤ F := by
  have a := le_incF (m := m) (φ := Real.arcsin √σ) (by have := h.ang; unfold angZ at this; rwa [div_one] at this)
  have r := Real.sqrt_pos.2 s0
  have b := Real.sin_le (Real.arcsin_nonneg.2 r.le)
  rw [Real.sin_arcsin (by linarith only [r]) (Real.sqrt_le_one.2 h.x)] at b
  rw [hF] at a
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact b.trans a) r

/-- `2^n·√3` rounded. -/
theorem c3_ap {C : ℕ} {Q : ℚ} {n : ℕ} (h : decodes C Q = true) (hQ : Q = 3900231685776981 / 2251799813685248 * 2 ^ n) (hn : n ≤ 6) :
    Ap 1 8 (d64 C) (2 ^ n * √3) := by
  obtain ⟨f, e⟩ := of_decodes h
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r0 := Real.sqrt_nonneg 3
  have a1 : √3 ≤ 3900231685776981 / 2251799813685248 * (1 + 1 / 2 ^ 53) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have a2 : 3900231685776981 / 2251799813685248 * (1 - 1 / 2 ^ 53) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have p2 : (2 : ℝ) ^ n ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hn
  have ev : val (d64 C) = 2 ^ n * (3900231685776981 / 2251799813685248) := by rw [hQ] at e; push_cast at e; rw [mul_comm]; exact e
  have s1 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  refine ⟨f, by positivity, .inr ?_, ?_, ?_⟩
  · have := mul_le_mul p1 s1 zero_le_one p.le
    exact le_trans (by norm_num) this
  · have := mul_le_mul p2 (show √3 ≤ 2 by linarith only [a1]) r0 (by positivity)
    exact this.trans (by norm_num)
  · rw [ev, ← mul_sub, abs_mul, abs_of_pos p, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    rw [abs_le]
    constructor <;> linarith only [a1, a2, s1]

/-- **The sum about the center.** -/
theorem endF_spec {P : Binary64 → Binary64} {C n : ℕ} {k : ℝ} {j : ℕ} {ζ Pv T Δ R : ℝ} {r : Binary64 × Binary64 × Binary64}
    (h : Tri m σ ζ k j r.1 r.2.1 r.2.2) (hs : Ap 8192 128 s2 σ) (hC : Ap 1 8 (d64 C) (2 ^ n * √3)) (hx : σ < ζ)
    (k0 : 0 ≤ k) (hk : k ≤ 10000) (hj : j ≤ 75) (hj4 : 8 ≤ j) (hΔ : Δ = 3 * ζ - (1 + m) * σ) (hT : T = σ / Δ) (T1 : T ≤ 18 / 100)
    (hP : ∀ t : Binary64, Fin64 t → |val t - T| ≤ 1 / 2 ^ 38 → Fin64 (P t) ∧ |val (P t) - Pv| ≤ 1 / 2 ^ 36)
    (P0 : 98 / 100 ≤ Pv) (P1 : Pv ≤ 102 / 100) (hR : R = 2 ^ n * √3 / √Δ) (R1 : R ≤ 20) :
    Fin64 (endF P C r s2) ∧ |val (endF P C r s2) - R * Pv| ≤ 1 / 2 ^ 34 * (R * Pv) := by
  have hk1 : k ≤ 2 ^ 20 := hk.trans (by norm_num)
  have hk2 : k + 1 ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have hk3 : k + 1 + 1 ≤ 2 ^ 20 := by norm_num; linarith only [hk]
  have A := ((h.hx.add h.hy hk1 (by omega)).add (h.hz.mono (by linarith only [] : k ≤ k + 1) (by omega : 2 * j ≤ 2 * j + 1)) hk2 (by omega))
  rw [show ζ - σ + (ζ - m * σ) + ζ = Δ by rw [hΔ]; ring, show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at A
  have m1 := h.st.m1
  have m0 := h.st.m0
  have s0 := h.st.s0
  have A0 : 0 < Δ := by rw [hΔ]; linarith only [h.st.y, hx, h.st.z0]
  have t := hs.div A A0 (by norm_num) (by linarith only [k0]) (by norm_num) hk3 (by omega)
  have q := hC.div (A.sqrt hk3 (by omega)) (Real.sqrt_pos.2 A0) zero_le_one (by linarith only [k0]) (by norm_num)
    (by norm_num; linarith only [hk]) (by omega)
  rw [← hT] at t
  rw [← hR] at q
  have T0 : 0 ≤ T := t.nn
  have et := t.err.trans (mul_le_mul (div_le_div_of_nonneg_right (show 8192 + (k + 1 + 1) + 2 ≤ 2 ^ 15 by norm_num; linarith only [hk]) (by positivity)) T1 T0 (by positivity))
  obtain ⟨fP, eP⟩ := hP _ t.fin (et.trans (by norm_num))
  unfold endF
  simp only
  set p := P (s2 / (r.1 + r.2.1 + r.2.2))
  set d := d64 C / ExecFloat.Binary.sqrt (r.1 + r.2.1 + r.2.2)
  have R0 : 0 ≤ R := q.nn
  have eq := q.err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show 1 + ((k + 1 + 1) / 2 + 2) + 2 ≤ 2 ^ 13 by norm_num; linarith only [hk]) (by positivity)) R0)
  have ap : |val p| ≤ 103 / 100 := by
    have := abs_le.1 eP
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, P0, P1]
  have ad : |val d| ≤ 21 := by
    have := abs_le.1 eq
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, R0, R1]
  have big : |val d * val p| ≤ 2 ^ 64 := by
    rw [abs_mul]; exact (mul_le_mul ad ap (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f, e⟩ := mul_ok q.fin fP big
  refine ⟨f, ?_⟩
  rw [e]
  have e1 := rn_err (val d * val p)
  have e2 : |val d * val p - R * Pv| ≤ 1 / 2 ^ 39 * R * (103 / 100) + R * (1 / 2 ^ 36) := by
    rw [show val d * val p - R * Pv = (val d - R) * val p + R * (val p - Pv) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (eq.trans (le_of_eq (by ring))) ap (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg R0]; exact mul_le_mul_of_nonneg_left eP R0
  have e3 := abs_sub_abs_le_abs_sub (val d * val p) (R * Pv)
  rw [abs_of_nonneg (mul_nonneg R0 (by linarith only [P0]))] at e3
  have b0 := mul_le_mul_of_nonneg_left P0 R0
  have R2 : 1 / 2 ^ 90 ≤ R := by
    refine le_trans ?_ (q.lo.resolve_left (by rw [hR]; positivity))
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (abs_sub_le _ (val d * val p) _).trans ?_
  linarith only [e1, e2, e3, b0, R2]

/-- The halvings of the program. -/
theorem halv_spec (h : CorIn m σ c q s2 mf m1) (n : ℕ) (hn : n ≤ 5) :
    let f := fst c (ExecFloat.Binary.sqrt q)
    Tri m σ (zs m σ (n + 1)) (8200 + 8 * n) (65 + n) (tri n f.1 f.2.1 f.2.2).1 (tri n f.1 f.2.1 f.2.2).2.1 (tri n f.1 f.2.1 f.2.2).2.2 := by
  intro f
  have D := (h.hq.mono le_rfl (by norm_num : 64 ≤ 2 * 32)).sqrt (by norm_num) (by norm_num)
  have a := fst_spec h.st (k := 4098) (j := 63) (h.hc.mono (by norm_num) le_rfl) (D.mono (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  have := tri_spec n 1 a (by norm_num) (by norm_num; linarith only [n5]) (by omega)
  rw [show 1 + n = n + 1 by omega, show (2 : ℝ) * 4098 + 4 = 8200 by norm_num] at this
  exact this

private theorem ab_le {T t : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (T0 : 0 ≤ T) (hT : T ≤ t) :
    |3 * (1 - m + m ^ 2) * T ^ 2| ≤ 3 * t ^ 2 ∧ |(2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3| ≤ 2 * t ^ 3 := by
  have p2 := pow_le_pow_left₀ T0 hT 2
  have p3 := pow_le_pow_left₀ T0 hT 3
  have q0 : 0 ≤ 1 - m + m ^ 2 := by nlinarith only [m0, m1]
  have q1 : 1 - m + m ^ 2 ≤ 1 := by nlinarith only [m0, m1]
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [q1]) p2 (by positivity) (by norm_num)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg T0 3)]
    refine mul_le_mul ?_ p3 (by positivity) (by norm_num)
    have e : (2 - m) * (1 - 2 * m) * (1 + m) = (2 + m * (1 - m)) * (1 - 2 * m) := by ring
    have a0 := mul_nonneg m0 (sub_nonneg.2 m1)
    rw [e, abs_le]
    constructor
    · nlinarith only [mul_nonneg a0 m0, mul_nonneg a0 (sub_nonneg.2 m1), m1, m0, a0]
    · nlinarith only [mul_nonneg a0 m0, mul_nonneg a0 (sub_nonneg.2 m1), m1, m0, a0]

/-- One arm: `ζ` bounds `T`, the series is within `δ`. -/
private theorem arm (h : CorIn m σ c q s2 mf m1) (s0 : 0 < σ) {n C : ℕ} (hn : n ≤ 5) {P : Binary64 → Binary64} {l : List Mono} {δ t : ℝ} {X Y : ℚ}
    (hC : Ap 1 8 (d64 C) (2 ^ (n + 1) * √3)) (t0 : 0 < t) (t1 : t ≤ 18 / 100)
    (hz : 1 / t ≤ 3 * zs m σ (n + 1) - (1 + m) * σ) (hR : (2 ^ (n + 1) * √3) ^ 2 ≤ 400 * (3 * zs m σ (n + 1) - (1 + m) * σ))
    (hX : 3 * t ^ 2 ≤ X) (hY : 2 * t ^ 3 ≤ Y)
    (hs : ∀ a b : ℝ, LeL [a, b] [X, Y] → |(∫ w in (0 : ℝ)..1, w ^ 0 * (√(1 - (a * (w ^ 2) ^ 2 + b * (w ^ 2) ^ 3)))⁻¹) - itM [a, b] 0 l| ≤ δ)
    (hδ : δ ≤ 44 / 10 ^ 10) (h1 : ∀ a b : ℝ, LeL [a, b] [X, Y] → |itM [a, b] 0 l - 1| ≤ 2 / 100)
    (hP : ∀ (u : Binary64) (T : ℝ), PIn u mf m1 T m →
      Fin64 (P u) ∧ |val (P u) - itM [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] 0 l| ≤ 1 / 2 ^ 36) :
    ∃ F, incF m (Real.arcsin √σ) = √σ * F ∧ 1 ≤ F ∧ F ≤ 21 ∧ Fin64 (armF P (n + 1) C c q s2) ∧
      |val (armF P (n + 1) C c q s2) - F| ≤ 46 / 10 ^ 10 * F := by
  have H := halv_spec h n hn
  simp only at H
  have hx := zs_lt h.st n
  have e := F_ser h.st n rfl
  have m0 := h.st.m0
  have m1' := h.st.m1
  set Δ := 3 * zs m σ (n + 1) - (1 + m) * σ with hΔ
  set T := σ / Δ with hT
  have Δ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hz
  have T0 : 0 ≤ T := div_nonneg h.st.s0 Δ0.le
  have T1 : T ≤ t := by
    rw [hT, div_le_iff₀ Δ0]
    rw [div_le_iff₀ t0] at hz
    linarith only [hz, h.st.x]
  obtain ⟨b1, b2⟩ := ab_le m0 m1' T0 T1
  have L : LeL [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] [X, Y] := ⟨b1.trans hX, b2.trans hY, trivial⟩
  have k1 := hs _ _ L
  have k2 := abs_le.1 (h1 _ _ L)
  set Pv := itM [3 * (1 - m + m ^ 2) * T ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3] 0 l
  set I := ∫ w in (0 : ℝ)..1, w ^ 0 *
    (√(1 - (3 * (1 - m + m ^ 2) * T ^ 2 * (w ^ 2) ^ 2 + (2 - m) * (1 - 2 * m) * (1 + m) * T ^ 3 * (w ^ 2) ^ 3)))⁻¹
  have n5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  have R1 : 2 ^ (n + 1) * √3 / √Δ ≤ 20 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 Δ0), ← Real.sqrt_sq (by positivity : 0 ≤ 2 ^ (n + 1) * √3),
      show (20 : ℝ) = √(20 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (hR.trans (by norm_num))
  have E := endF_spec (P := P) (C := C) (n := n + 1) (Pv := Pv) H h.hs hC hx (by positivity) (by linarith only [n5]) (by omega) (by omega) hΔ hT (T1.trans t1)
    (fun u fu hu => hP u T ⟨fu, h.fm, h.f1, T0, T1.trans t1, hu, h.em, m0, m1', h.e1⟩) (by linarith only [k2.1]) (by linarith only [k2.2]) rfl R1
  set R := 2 ^ (n + 1) * √3 / √Δ
  have R0 : 0 ≤ R := by positivity
  have F1 := one_le_F h.st s0 e
  have a1 : |R * Pv - R * I| ≤ R * (44 / 10 ^ 10) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg R0, abs_sub_comm]; exact mul_le_mul_of_nonneg_left (k1.trans hδ) R0
  have a2 := abs_le.1 (k1.trans hδ)
  have a3 : R * (979 / 1000) ≤ R * I := mul_le_mul_of_nonneg_left (by linarith only [a2.1, k2.1]) R0
  have a4 : R * I ≤ R * (1021 / 1000) := mul_le_mul_of_nonneg_left (by linarith only [a2.2, k2.2]) R0
  have a5 : R * Pv ≤ R * (102 / 100) := mul_le_mul_of_nonneg_left (by linarith only [k2.2]) R0
  refine ⟨R * I, e, F1, by linarith only [a4, R1], E.1, (abs_sub_le _ (R * Pv) _).trans ?_⟩
  have E2 : |val (armF P (n + 1) C c q s2) - R * Pv| ≤ 1 / 2 ^ 34 * (R * Pv) := E.2
  linarith only [E2, a1, a3, a5, R0]

private theorem ser_one {a b : ℝ} {l : List Mono} {X Y : ℚ} (h : LeL [a, b] [X, Y]) (hk : ∀ t ∈ l, 2 ≤ t.2.2)
    (hb : bdM [X, Y] l ≤ 1 / 10) : |itM [a, b] 0 ((1, [0, 0], 0) :: l) - 1| ≤ 2 / 100 := by
  have := itM_le h 0 2 hk
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb' this
  rw [itM_cons, show ((1 : ℚ) : ℝ) * mon [a, b] [0, 0] / (2 * ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) = 1 by norm_num [mon], add_sub_cancel_left]
  refine this.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hb']

/-- **The first kind over `sin φ`.** -/
theorem corF_spec (b : Bool) (h : CorIn m σ c q s2 mf m1) (s0 : 0 < σ) :
    ∃ F, incF m (Real.arcsin √σ) = √σ * F ∧ 1 ≤ F ∧ F ≤ 21 ∧ Fin64 (corF b c q s2 mf m1) ∧
      |val (corF b c q s2 mf m1) - F| ≤ 46 / 10 ^ 10 * F := by
  have r3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have ms : (1 + m) * σ ≤ 2 := (mul_le_mul (by linarith only [h.st.m1] : 1 + m ≤ 2) h.st.x h.st.s0 (by norm_num)).trans (by norm_num)
  unfold corF
  split_ifs with hq
  · have z := z_ge6 h.st h.q0
    refine arm h s0 (n := 5) (l := serF3) (t := 1 / (3748 / 100)) (X := 43 / 20000) (Y := 39 / 1000000) le_rfl
      (c3_ap (Q := 3900231685776981 / 35184372088832) (by decide +kernel) (by norm_num) le_rfl) (by norm_num) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) (fun a b L => serF3s_err L) (by norm_num) (fun a b L => ser_one L (by decide) (by decide +kernel))
      (fun u T hu => p3_spec b hu)
    · rw [one_div_one_div]; linarith only [z, ms]
    · rw [mul_pow, r3]; norm_num; linarith only [z, ms]
  · have q5 : 499 / 10000 ≤ 1 - m * σ := by
      obtain ⟨f5, e5⟩ := of_decodes (w := 0x3fa999999999999a) (q := 3602879701896397 / 72057594037927936) (by decide +kernel)
      have a := not_lt.1 (mt (lt_iff h.hq.fin f5).2 hq)
      rw [e5] at a
      push_cast at a
      have b := (abs_le.1 h.hq.err).2
      have : (8192 : ℝ) / 2 ^ 52 * (1 - m * σ) ≤ 1 / 2 ^ 20 * 1 := mul_le_mul (by norm_num)
        (by linarith only [mul_nonneg h.st.m0 h.st.s0]) h.hq.nn (by positivity)
      linarith only [a, b, this]
    have z := z_ge2 h.st q5
    refine arm h s0 (n := 1) (l := serF6) (t := 1 / (571 / 100)) (X := 47 / 500) (Y := 7 / 625) (by norm_num)
      (c3_ap (Q := 3900231685776981 / 562949953421312) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) (fun a b L => serF6_err L) (by norm_num) (fun a b L => ser_one L (by decide) (by decide +kernel))
      (fun u T hu => p6_spec b hu)
    · rw [one_div_one_div]; linarith only [z, ms]
    · rw [mul_pow, r3]; norm_num; linarith only [z, ms]

end Mathri.Special.Ellint1.F32
