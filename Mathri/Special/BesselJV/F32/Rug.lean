/-
`r = √s`, `u = 1/r`, `g = m·u³` as computed for the binary32 `jv` and `yv` (`ug_ok`), and the places `k·x - 1` in a cell (`one_ok`).
-/
module

public import Mathri.Special.BesselJV.F32.Num
public import Mathri.Special.BesselN.F32.OscRel
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselK.F32 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselN Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32

set_option exponentiation.threshold 2000

theorem w1 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := wq_ok (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem wm1 : Fin64 (f64w 0xbff0000000000000) ∧ val (f64w 0xbff0000000000000) = -1 := by
  obtain ⟨f, v⟩ := wq_ok (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem mid2 {V : ℝ} {m n : ℕ} (h0 : 1 / 2 ^ m ≤ V) (h1 : V ≤ 2 ^ n) (hm : m ≤ 990) (hn : n ≤ 1000) : Mid V := by
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) h0
  refine .inr ⟨?_, ?_⟩
  · rw [abs_of_pos V0]; exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)).trans h0
  · rw [abs_of_pos V0]; exact h1.trans (pow_le_pow_right₀ (by norm_num) hn)

/-- `r`, `u` and `g` as computed. -/
theorem ug_ok {s m : Binary64} {S M : ℝ} (fs : Fin64 s) (fm : Fin64 m) (es : Rl (val s) S (304 / 100)) (em : Rl (val m) M (101 / 100))
    (S1 : 16 ≤ S) (S2 : S ≤ 2 ^ 258) (hM : M = 0 ∨ 1 / 2 ^ 300 ≤ M ∧ M ≤ 2 ^ 64) :
    let r := ExecFloat.Binary.sqrt s
    let u := f64w 0x3ff0000000000000 / r
    (Fin64 r ∧ Rl (val r) (√S) (254 / 100)) ∧ (Fin64 u ∧ Rl (val u) (1 / √S) (356 / 100)) ∧
      Fin64 (m * u * (u * u)) ∧ Rl (val (m * u * (u * u))) (M * (1 / √S) ^ 3) (148 / 10) := by
  intro r u
  have S0 : 0 < S := by linarith only [S1]
  have R1 : 4 ≤ √S := Real.le_sqrt_of_sq_le (by linarith only [S1])
  have R0 : 0 < √S := by linarith only [R1]
  have R2 : √S ≤ 2 ^ 129 := by
    refine (Real.sqrt_le_sqrt S2).trans (le_of_eq ?_)
    rw [show (2 : ℝ) ^ 258 = (2 ^ 129) ^ 2 by rw [← pow_mul]]; exact Real.sqrt_sq (by positivity)
  obtain ⟨fr, er⟩ := rl_sqrt fs es (by norm_num) S0 (mid2 (m := 0) (n := 129) (by rw [pow_zero]; linarith only [R1]) R2 (by norm_num) (by norm_num))
  have er := er.mono (show (304 / 100 / 2 + 101 / 100 : ℝ) ≤ 254 / 100 by norm_num)
  have e1 : Rl (val (f64w 0x3ff0000000000000)) 1 0 := by rw [w1.2]; exact Rl.refl _
  have U1 : 1 / √S ≤ 1 := (one_div_le_one_div_of_le (by norm_num) R1).trans (by norm_num)
  have U2 : 1 / 2 ^ 129 ≤ 1 / √S := one_div_le_one_div_of_le R0 R2
  have U0 : 0 < 1 / √S := by positivity
  obtain ⟨fu, eu⟩ := rl_div w1.1 fr e1 er le_rfl (by norm_num) (by norm_num) (by norm_num) R0.ne'
    (mid2 (n := 0) U2 (by rw [pow_zero]; exact U1) (by norm_num) (by norm_num))
  have eu := eu.mono (show (0 + 254 / 100 + 101 / 100 : ℝ) ≤ 356 / 100 by norm_num)
  refine ⟨⟨fr, er⟩, ⟨fu, eu⟩, ?_⟩
  change Fin64 u at fu
  change Rl (val u) _ _ at eu
  generalize 1 / √S = U at *
  have m1 : Mid (M * U) := by
    rcases hM with rfl | ⟨M1, M2⟩
    · exact .inl (zero_mul _)
    · have a := mul_le_mul M1 U2 (by positivity) (le_trans (by positivity) M1)
      rw [div_mul_div_comm, one_mul, ← pow_add] at a
      exact mid2 a ((mul_le_mul M2 U1 U0.le (by positivity)).trans (le_of_eq (mul_one _))) (by norm_num) (by norm_num)
  obtain ⟨f2, e2⟩ := rl_mul fm fu em eu (by norm_num) (by norm_num) (by norm_num) m1
  have UU1 : 1 / 2 ^ 258 ≤ U * U := (by rw [div_mul_div_comm, one_mul, ← pow_add] : (1 : ℝ) / 2 ^ 258 = 1 / 2 ^ 129 * (1 / 2 ^ 129)).trans_le
    (mul_le_mul U2 U2 (by positivity) U0.le)
  have UU2 : U * U ≤ 1 := (mul_le_mul U1 U1 U0.le zero_le_one).trans (mul_one _).le
  obtain ⟨f3, e3⟩ := rl_mul fu fu eu eu (by norm_num) (by norm_num) (by norm_num)
    (mid2 (n := 0) UU1 (by rw [pow_zero]; exact UU2) (by norm_num) (by norm_num))
  have m2 : Mid (M * U * (U * U)) := by
    rcases hM with rfl | ⟨M1, M2⟩
    · exact .inl (by rw [zero_mul, zero_mul])
    · have a := mul_le_mul M1 U2 (by positivity) (le_trans (by positivity) M1)
      have b := mul_le_mul a UU1 (by positivity) (mul_nonneg (le_trans (by positivity) M1) U0.le)
      rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul, ← pow_add, ← pow_add] at b
      have c := mul_le_mul (mul_le_mul M2 U1 U0.le (by positivity)) UU2 (by positivity) (by positivity)
      rw [mul_one, mul_one] at c
      exact mid2 b c (by norm_num) (by norm_num)
  obtain ⟨f4, e4⟩ := rl_mul f2 f3 e2 e3 (by norm_num) (by norm_num) (by norm_num) m2
  refine ⟨f4, ?_⟩
  rw [show M * U ^ 3 = M * U * (U * U) by ring]
  exact e4.mono (by norm_num)

/-- The product of numbers with relative errors, over nearly the whole range. -/
theorem mul_rw {a b : Binary64} {A B e f : ℝ} (fa : Fin64 a) (fb : Fin64 b) (h : Re (val a) A e) (k : Re (val b) B f) (e0 : 0 ≤ e)
    (hs : e + f + e * f ≤ 1 / 2) (l : 1 / 2 ^ 900 ≤ |A * B|) (u : |A * B| ≤ 2 ^ 900) :
    Fin64 (a * b) ∧ Re (val (a * b)) (A * B) (e + f + e * f + 2 / 2 ^ 53) := by
  have m := h.mul k e0
  have s := m.abs_le
  have s1 := mul_le_mul_of_nonneg_right hs (abs_nonneg (A * B))
  have t : |A * B| / 2 ≤ |val a * val b| := by
    have := abs_sub_abs_le_abs_sub (A * B) (val a * val b)
    rw [abs_sub_comm] at this
    rw [Re] at m; linarith only [this, m, s1]
  have o : (2 : ℝ) ^ 901 = 2 * 2 ^ 900 := by rw [pow_succ]; ring
  have g := mul_fin fa fb (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_cast]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num : 901 ≤ 1023))
    linarith only [s, s1, u, o])
  refine ⟨g, ?_⟩
  have r := rl_rn (z := val a * val b) (.inr (le_trans (by
    refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 901 ≤ 1000))).trans ?_
    rw [o, div_div, mul_comm]) (le_trans (div_le_div_of_nonneg_right l (by norm_num : (0 : ℝ) ≤ 2)) t)))
  rw [BesselN.F32.Rl, ← mul_val g] at r
  have q := abs_sub_le (val (a * b)) (val a * val b) (A * B)
  rw [Re] at m ⊢
  have r' : |val (a * b) - val a * val b| ≤ 2 / 2 ^ 53 * |A * B| := by
    refine r.trans ?_
    norm_num [-abs_mul] at s s1 ⊢; linarith only [s, s1, abs_nonneg (A * B)]
  linarith only [q, m, r']

/-- `x·k - 1`, not outside `[-1, 1]`. -/
theorem one_ok (fma : Bool) {x k : Binary64} (fx : Fin64 x) (fk : Fin64 k) (h0 : 0 ≤ val x * val k) (h1 : val x * val k ≤ 2) :
    let y := maM .nearest fma x k (f64w 0xbff0000000000000)
    Fin64 y ∧ |val y| ≤ 1 ∧ |val y - (val x * val k - 1)| ≤ 1001 / 1000 / 2 ^ 53 * (val x * val k + 1) + 1 / 2 ^ 199 := by
  intro y
  have g2 : OnGrid 2 := by simpa using onGrid_int 2 (by norm_num)
  have g1 : OnGrid (-1) := by simpa using onGrid_int (-1) (by norm_num)
  have g0 : OnGrid 0 := by simpa using onGrid_int 0 (by norm_num)
  have big : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => le_2_1023 h
  have fin : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 → |Model.roundAt fmt (p + -1)| ≤ 1 := fun {p} a b => by
    rw [abs_le]; exact ⟨rn_ge g1 (by linarith only [a]), rn_le onGrid_one (by linarith only [b])⟩
  have ab1 : ∀ {p : ℝ}, 0 ≤ p → p ≤ 2 → |p + -1| ≤ 1 := fun {p} a b => by rw [abs_le]; constructor <;> linarith only [a, b]
  cases fma
  · have e : y = x * k + f64w 0xbff0000000000000 := rfl
    obtain ⟨fp, vp⟩ := mul_ok fx fk (by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num))
    have p0 : 0 ≤ val (x * k) := by rw [vp]; exact rn_ge g0 h0
    have p2 : val (x * k) ≤ 2 := by rw [vp]; exact rn_le g2 h1
    obtain ⟨fy, vy⟩ := add_ok fp wm1.1 (by rw [wm1.2]; exact (ab1 p0 p2).trans (by norm_num))
    rw [wm1.2] at vy
    rw [e]
    refine ⟨fy, by rw [vy]; exact fin p0 p2, ?_⟩
    have r1 := rn_err (val x * val k)
    have r2 := rn_err (val (x * k) + -1)
    rw [← vp, abs_of_nonneg h0] at r1
    have a := ab1 p0 p2
    have a2 : |val (x * k) + -1| ≤ 1 := a
    rw [vy, show Model.roundAt fmt (val (x * k) + -1) - (val x * val k - 1) =
      (Model.roundAt fmt (val (x * k) + -1) - (val (x * k) + -1)) + (val (x * k) - val x * val k) by ring]
    refine (abs_add_le _ _).trans ?_
    have a3 := div_le_div_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    norm_num at r1 r2 a3 ⊢; linarith only [r1, r2, a3, h0]
  · have e : y = ExecFloat.Binary.fma x k (f64w 0xbff0000000000000) := rfl
    have a := ab1 h0 h1
    have fy := fma_fin fx fk wm1.1 (by rw [wm1.2]; exact big (a.trans (by norm_num)))
    have vy := fma_val fy
    rw [wm1.2] at vy
    rw [e]
    refine ⟨fy, by rw [vy]; exact fin h0 h1, ?_⟩
    have r2 := rn_err (val x * val k + -1)
    have a3 := div_le_div_of_nonneg_right a (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    rw [vy, show val x * val k - 1 = val x * val k + -1 by ring]
    norm_num at r2 a3 ⊢; linarith only [r2, a3, h0]

end Mathri.Special.BesselJV.F32
