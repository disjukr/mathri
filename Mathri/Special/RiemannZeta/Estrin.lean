/-
A polynomial by Estrin's scheme in binary64, in any rounding mode, with FMA or without: `est … k cs` for at
most `2^k` coefficients from the powers `P j` of the argument, `P j` near `h^(2^j)`, and the program
`estIR`. For `|h| ≤ 1` it is within `k·2^-48·Σ|c_i|` of the polynomial, but for underflow (`est_spec`), whatever the
coefficients are up to `2^1000`.
-/
module

public import Mathri.F64.MulAddM
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.RiemannZeta

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `Σ_i cs[i]·h^i` from `P j ≈ h^(2^j)`, for at most `2^k` coefficients. -/
def est (m : Mode) (fma : Bool) (P : ℕ → Binary64) : ℕ → List Binary64 → Binary64
  | 0, cs => cs.headD (ExecFloat.Binary.ofNatBits 0)
  | k + 1, cs => if cs.length ≤ 2 ^ k then est m fma P k cs
    else maM m fma (P k) (est m fma P k (cs.drop (2 ^ k))) (est m fma P k (cs.take (2 ^ k)))

/-- `est` as a program. -/
def estIR (fma : Bool) {Γ : List Ty} (P : ℕ → Exp Γ .f64) : ℕ → List (Exp Γ .f64) → Exp Γ .f64
  | 0, cs => cs.headD (.f64 0)
  | k + 1, cs => if cs.length ≤ 2 ^ k then estIR fma P k cs
    else maIR fma (P k) (estIR fma P k (cs.drop (2 ^ k))) (estIR fma P k (cs.take (2 ^ k)))

theorem estIR_evalM (m : Mode) (fma : Bool) {Γ : List Ty} (P : ℕ → Exp Γ .f64) (rd : ℕ → Binary32)
    (ρ : Env Γ) : ∀ (k : ℕ) (cs : List (Exp Γ .f64)),
    (estIR fma P k cs).evalM m rd ρ = est m fma (fun j => (P j).evalM m rd ρ) k (cs.map fun c => c.evalM m rd ρ)
  | 0, cs => by cases cs <;> rfl
  | k + 1, cs => by
    unfold estIR est
    rw [List.length_map]
    split_ifs
    · exact estIR_evalM m fma P rd ρ k cs
    · rw [maIR_evalM, estIR_evalM m fma P rd ρ k, estIR_evalM m fma P rd ρ k, List.map_drop, List.map_take]

/-- Four powers `h`, `h²`, `h⁴`, `h⁸`, for `est`. -/
def pw4 (h h2 h4 h8 : Binary64) : ℕ → Binary64
  | 0 => h
  | 1 => h2
  | 2 => h4
  | _ => h8

/-- `pw4` in a program, on `[h8, h4, h2, h, …]`. -/
def pw4IR {Γ : List Ty} : ℕ → Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64
  | 0 => v# 3
  | 1 => v# 2
  | 2 => v# 1
  | _ => v# 0

theorem pw4IR_evalM (m : Mode) (rd : ℕ → Binary32) {Γ : List Ty} (h h2 h4 h8 : Binary64) (ρ : Env Γ) :
    (fun j => (pw4IR j).evalM m rd (.cons h8 (.cons h4 (.cons h2 (.cons h ρ))))) = pw4 h h2 h4 h8 := by
  funext j
  rcases j with _ | _ | _ | j <;> rfl

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 23 * 2 ^ 1000 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 1002 := by norm_num [η]

variable (m : Mode)

private theorem fmaM_err {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤ 2 * u * |val a * val b + val c| + 2 * η := by
  have key : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)
  exact ⟨key.1, by rw [key.2]; exact roundAtM_err m _⟩

/-- One step: `a·b + c` for `|a| ≤ 1`. -/
theorem maM_big (fma : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha : |val a| ≤ 1) {B C : ℝ} (hb : |val b| ≤ B) (hc : |val c| ≤ C) (hs : B + C ≤ 2 ^ 1001) :
    Fin64 (maM m fma a b c) ∧
      |val (maM m fma a b c) - (val a * val b + val c)| ≤ 1 / 2 ^ 50 * (B + C) + 1 / 2 ^ 1000 := by
  have e2 : 2 * u = 1 / 2 ^ 52 := by rw [hu]; norm_num
  have B0 := (abs_nonneg _).trans hb
  have C0 := (abs_nonneg _).trans hc
  have hab : |val a * val b| ≤ B := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  have hz : |val a * val b + val c| ≤ B + C := (abs_add_le _ _).trans (add_le_add hab hc)
  have T : (2 : ℝ) ^ 1001 = 2 * 2 ^ 1000 := by norm_num
  have T0 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  have n1 : (1 : ℝ) / 2 ^ 1000 = 4 * (1 / 2 ^ 1002) := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 1002 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have n0 : (0 : ℝ) ≤ 1 / 2 ^ 1002 := by positivity
  have hh := hη
  have hB := h1023
  cases fma with
  | true =>
    obtain ⟨f, e⟩ := fmaM_err m fa fb fc (by rw [hB]; linarith only [hz, hs, T, T0])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma a b c m) - _| ≤ _
    rw [e2] at e
    generalize (1 : ℝ) / 2 ^ 1002 = n at *
    generalize η = e0 at *
    rw [n1]
    linarith only [e, hz, hh, n0, B0, C0]
  | false =>
    obtain ⟨f1, e1⟩ := mulM_err m fa fb (by rw [hB]; linarith only [hab, C0, hs, T, T0])
    rw [e2] at e1
    have k1 := abs_le_of_sub e1
    have k2 : |val (ExecFloat.Binary.mul a b m) + val c| ≤ 2 * (B + C) + 1 := by
      refine (abs_add_le _ _).trans ?_
      generalize (1 : ℝ) / 2 ^ 1002 = n at *
      linarith only [k1, hab, hc, hh, n2, B0, C0]
    obtain ⟨f, e⟩ := addM_err m f1 fc (by rw [hB]; linarith only [k2, hs, T, T0])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m) - _| ≤ _
    rw [e2] at e
    have k3 := abs_add_le (val (ExecFloat.Binary.mul a b m)) (val c)
    have t := abs_sub_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul a b m) c m))
      (val (ExecFloat.Binary.mul a b m) + val c) (val a * val b + val c)
    rw [show val (ExecFloat.Binary.mul a b m) + val c - (val a * val b + val c) =
      val (ExecFloat.Binary.mul a b m) - val a * val b by ring] at t
    generalize (1 : ℝ) / 2 ^ 1002 = n at *
    generalize η = e0 at *
    rw [n1]
    linarith only [t, e, e1, k1, k3, hab, hc, hh, n0, B0, C0]

/-- `Σ_i cs[i]·h^i` of a list of binary64. -/
noncomputable def pvF (cs : List Binary64) (h : ℝ) : ℝ := cs.foldr (fun c s => val c + h * s) 0

/-- `Σ_i |cs[i]|`. -/
noncomputable def absF (cs : List Binary64) : ℝ := cs.foldr (fun c s => |val c| + s) 0

theorem absF_nonneg : ∀ cs : List Binary64, 0 ≤ absF cs
  | [] => le_rfl
  | _ :: cs => add_nonneg (abs_nonneg _) (absF_nonneg cs)

theorem abs_pvF_le {h : ℝ} (hh : |h| ≤ 1) : ∀ cs : List Binary64, |pvF cs h| ≤ absF cs
  | [] => by simp [pvF, absF]
  | c :: cs => by
    have ih := abs_pvF_le hh cs
    simp only [pvF, absF, List.foldr_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans ih

theorem pvF_split (h : ℝ) : ∀ (n : ℕ) (cs : List Binary64), n ≤ cs.length →
    pvF cs h = h ^ n * pvF (cs.drop n) h + pvF (cs.take n) h
  | 0, cs, _ => by simp [pvF]
  | n + 1, [], hn => by simp at hn
  | n + 1, c :: cs, hn => by
    have ih := pvF_split h n cs (by simpa using hn)
    simp only [pvF, List.foldr_cons, List.drop_succ_cons, List.take_succ_cons] at ih ⊢
    rw [ih]; ring

theorem absF_split : ∀ (n : ℕ) (cs : List Binary64), absF cs = absF (cs.drop n) + absF (cs.take n)
  | 0, cs => by simp [absF]
  | n + 1, [] => by simp [absF]
  | n + 1, c :: cs => by
    have ih := absF_split n cs
    simp only [absF, List.foldr_cons, List.drop_succ_cons, List.take_succ_cons] at ih ⊢
    rw [ih]; ring

/-- **Estrin's scheme.** -/
theorem est_spec (fma : Bool) {P : ℕ → Binary64} {h : ℝ} (hh : |h| ≤ 1) :
    ∀ (k : ℕ), k ≤ 16 → (∀ j < k, Fin64 (P j) ∧ |val (P j)| ≤ 1 ∧ |val (P j) - h ^ 2 ^ j| ≤ 1 / 2 ^ 49) →
    ∀ cs : List Binary64, (∀ c ∈ cs, Fin64 c) → cs.length ≤ 2 ^ k → absF cs ≤ 2 ^ 1000 →
    Fin64 (est m fma P k cs) ∧
      |val (est m fma P k cs) - pvF cs h| ≤ k * (1 / 2 ^ 48 * absF cs) + 4 ^ k * (1 / 2 ^ 998)
  | 0, _, _, cs, hf, hl, _ => by
    rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩
    · obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f0, ?_⟩
      show |val (ExecFloat.Binary.ofNatBits 0 : Binary64) - 0| ≤ _
      rw [v0]; simp
    · refine ⟨hf c (by simp), ?_⟩
      show |val c - (val c + h * 0)| ≤ _
      simp
    · simp at hl
  | k + 1, hk, hP, cs, hf, hl, hA => by
    have hP' := fun j hj => hP j (Nat.lt_succ_of_lt hj)
    unfold est
    have kR : (k : ℝ) ≤ 15 := by exact_mod_cast (by omega : k ≤ 15)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have A0 := absF_nonneg cs
    split_ifs with hc
    · obtain ⟨f, e⟩ := est_spec fma hh k (by omega) hP' cs hf hc hA
      refine ⟨f, e.trans (add_le_add (mul_le_mul_of_nonneg_right (by push_cast; linarith only []) (by positivity))
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)))⟩
    · rw [not_le] at hc
      have eA := absF_split (2 ^ k) cs
      have d0 := absF_nonneg (cs.drop (2 ^ k))
      have t0 := absF_nonneg (cs.take (2 ^ k))
      obtain ⟨f1, e1⟩ := est_spec fma hh k (by omega) hP' (cs.drop (2 ^ k))
        (fun c hc => hf c (List.mem_of_mem_drop hc))
        (by rw [List.length_drop]; have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega)
        (by linarith only [eA, hA, t0])
      obtain ⟨f2, e2⟩ := est_spec fma hh k (by omega) hP' (cs.take (2 ^ k))
        (fun c hc => hf c (List.mem_of_mem_take hc)) (by rw [List.length_take]; exact min_le_left _ _)
        (by linarith only [eA, hA, d0])
      obtain ⟨fp, p1, p2⟩ := hP k (Nat.lt_succ_self k)
      have b1 := abs_pvF_le hh (cs.drop (2 ^ k))
      have b2 := abs_pvF_le hh (cs.take (2 ^ k))
      rw [pvF_split h (2 ^ k) cs hc.le, eA]
      rw [eA] at hA
      generalize pvF (cs.drop (2 ^ k)) h = X at *
      generalize pvF (cs.take (2 ^ k)) h = Y at *
      generalize absF (cs.drop (2 ^ k)) = AX at *
      generalize absF (cs.take (2 ^ k)) = AY at *
      generalize est m fma P k (cs.drop (2 ^ k)) = x at *
      generalize est m fma P k (cs.take (2 ^ k)) = y at *
      have zz : (1 : ℝ) / 2 ^ 998 = 4 * (1 / 2 ^ 1000) := by norm_num
      have q1 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
      have q2 : (4 : ℝ) ^ k ≤ 2 ^ 32 := (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 16)).trans (by norm_num)
      have z1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have T0 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
      have T1 : (2 : ℝ) ^ 1000 = 2 ^ 100 * 2 ^ 900 := by norm_num
      have T2 : (2 : ℝ) ^ 1001 = 2 ^ 101 * 2 ^ 900 := by norm_num
      rw [zz] at e1 e2 ⊢
      rw [pow_succ (4 : ℝ) k]
      generalize (4 : ℝ) ^ k = q at *
      have z0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
      have g : ∀ {r : ℝ}, 0 ≤ r → (k : ℝ) * r ≤ 15 * r := fun hr => mul_le_mul_of_nonneg_right kR hr
      have g1 := g (by positivity : 0 ≤ 1 / 2 ^ 48 * AX)
      have g2 := g (by positivity : 0 ≤ 1 / 2 ^ 48 * AY)
      have g4 := mul_le_mul_of_nonneg_right q1 z0
      have g5 := mul_le_mul_of_nonneg_right q2 z0
      have hx : |val x| ≤ (1 + 1 / 2 ^ 44) * AX + 4 * (q * (1 / 2 ^ 1000)) := by
        have := abs_le_of_sub e1; linarith only [this, b1, g1, d0]
      have hy : |val y| ≤ (1 + 1 / 2 ^ 44) * AY + 4 * (q * (1 / 2 ^ 1000)) := by
        have := abs_le_of_sub e2; linarith only [this, b2, g2, t0]
      obtain ⟨f, e⟩ := maM_big m fma fp f1 f2 p1 hx hy (by
        rw [T2]; rw [T1] at hA; linarith only [hA, z1, T0, g5])
      refine ⟨f, ?_⟩
      have s1 : |val (P k) * val x - h ^ 2 ^ k * X| ≤
          k * (1 / 2 ^ 48 * AX) + q * (4 * (1 / 2 ^ 1000)) + 1 / 2 ^ 49 * AX := by
        have : val (P k) * val x - h ^ 2 ^ k * X = val (P k) * (val x - X) + (val (P k) - h ^ 2 ^ k) * X := by ring
        rw [this]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) p1).trans e1
        · rw [abs_mul]; exact mul_le_mul p2 b1 (abs_nonneg _) (by norm_num)
      have s2 := abs_sub_le (val (maM m fma (P k) x y)) (val (P k) * val x + val y) (h ^ 2 ^ k * X + Y)
      have s3 := abs_add_le (val (P k) * val x - h ^ 2 ^ k * X) (val y - Y)
      rw [show val (P k) * val x + val y - (h ^ 2 ^ k * X + Y) =
        (val (P k) * val x - h ^ 2 ^ k * X) + (val y - Y) by ring] at s2
      push_cast
      generalize (1 : ℝ) / 2 ^ 1000 = n at *
      refine (s2.trans (add_le_add e (s3.trans (add_le_add s1 e2)))).trans ?_
      have w1 : ((k : ℝ) + 1) * (1 / 2 ^ 48 * (AX + AY)) =
        k * (1 / 2 ^ 48 * AX) + k * (1 / 2 ^ 48 * AY) + 1 / 2 ^ 48 * (AX + AY) := by ring
      rw [w1]
      generalize (k : ℝ) * (1 / 2 ^ 48 * AX) = kx at *
      generalize (k : ℝ) * (1 / 2 ^ 48 * AY) = ky at *
      linarith only [g4, d0, t0, z0]

end Mathri.Special.RiemannZeta
