/-
The straight-line programs of `Mathri.IR.SL` whose result is a pair or one value, and their polynomials:

* `outOK`, `out_spec`: the values `0` and `i` of a run against their ideals, from the check of the rounding errors;
* `evw ws t`: the polynomial with the words `ws` as coefficients, and `polyNear`, `polyNear_spec`: a check by
  computation that it is close to `Σ a_k·t^k` with rational `a_k`.
-/
module

public import Mathri.IR.SL.Sound
public import Mathri.Erf.F32.Poly
public import Mathri.Special.Real.PolyIv

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Poly FloatLib.Floats

/-! ## The rounding errors -/

/-- `ρ = 1`. -/
def oneCfg : SL.Cfg := ⟨2 ^ 256, 0⟩

theorem oneCfg_ok : oneCfg.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold oneCfg; push_cast; norm_num, .inr (by simp [oneCfg])⟩

/-- The error of the value `0` is below `E·2^-256`, and the value `i` is its own ideal. -/
def outOK (ops : List SL.Op) (as : List SL.AV) (i E : ℕ) : Bool :=
  match SL.absRun oneCfg ops as with
  | some (a :: rs) => decide (a.p = 0 ∧ a.e ≤ E) && (match (a :: rs)[i]? with
    | some b => decide (i = 0 ∨ b.e = 0)
    | none => false)
  | _ => false

theorem out_spec {ops : List SL.Op} {as : List SL.AV} {i E : ℕ} (h : outOK ops as i E = true) {xs : List Binary64} {Xs : List ℝ}
    (hg : SL.Goods 1 as xs Xs) :
    Fin64 ((SL.run ops xs).getD 0 (SL.word 0)) ∧ Fin64 ((SL.run ops xs).getD i (SL.word 0)) ∧
      |val ((SL.run ops xs).getD 0 (SL.word 0)) - (SL.irun ops xs Xs).getD 0 0| ≤ E / 2 ^ 256 ∧
      (i = 0 ∨ val ((SL.run ops xs).getD i (SL.word 0)) = (SL.irun ops xs Xs).getD i 0) := by
  unfold outOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i a rs hr
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  split at h2
  swap; · exact absurd h2 Bool.false_ne_true
  rename_i b hb
  obtain ⟨hp, he⟩ := of_decide_eq_true h1
  have G := SL.absRun_good oneCfg_ok ops hg hr
  obtain ⟨f0, H0⟩ := SL.goods_get G (i := 0) rfl
  obtain ⟨fi, Hi⟩ := SL.goods_get G hb
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  refine ⟨f0, fi, ?_, (of_decide_eq_true h2).imp id fun hz => ?_⟩
  · have := H0.e
    rw [hp, pow_zero, mul_one, SL.S_eq] at this
    rw [le_div_iff₀ S0]
    exact this.trans (by exact_mod_cast he)
  · have := Hi.e
    rw [hz, Nat.cast_zero, zero_mul, SL.S_eq] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by nlinarith only [this, S0]) (abs_nonneg _)))

/-- The bounds of an input. -/
theorem good_of {m l e g : ℕ} {x : Binary64} {X : ℝ} (fx : Fin64 x) (hm : |X| * 2 ^ 256 ≤ m) (hl : (l : ℝ) ≤ |X| * 2 ^ 256)
    (he : |val x - X| * 2 ^ 256 ≤ e) (hg : g < 1074 → ∃ k : ℤ, val x * 2 ^ g = k) : (⟨m, l, e, 0, g⟩ : SL.AV).Good 1 x X :=
  ⟨fx, by rw [SL.S_eq, pow_zero, mul_one]; exact hm, by rw [SL.S_eq, pow_zero, mul_one]; exact hl,
    by rw [SL.S_eq, pow_zero, mul_one]; exact he, hg⟩

/-! ## The polynomials -/

/-- `w₀ + w₁·t + …`. -/
noncomputable def evw : List ℕ → ℝ → ℝ
  | [], _ => 0
  | w :: ws, t => val (SL.word w) + t * evw ws t

/-- `w_j - a_(k+j)`, `j < N`, in multiples of `2^-P`, rounded down. -/
def difL (P : ℕ) (a : ℕ → ℚ) : ℕ → ℕ → List ℕ → List ℤ
  | _, 0, _ => []
  | k, N + 1, ws => ⌊(dq (ws.headD 0) - a k) * 2 ^ P⌋ :: difL P a (k + 1) N ws.tail

theorem word_zero' : val (SL.word 0) = 0 := by
  have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2; push_cast at this; exact this

theorem difL_spec {P : ℕ} {a : ℕ → ℚ} {t : ℝ} (ht : |t| ≤ 1 / 2) : ∀ {N k : ℕ} {ws : List ℕ}, ws.length ≤ N →
    ws.all isFinW = true →
    |2 ^ P * (evw ws t - ∑ j ∈ Finset.range N, (a (k + j) : ℝ) * t ^ j) - ev (difL P a k N ws) t| ≤ 2
  | 0, k, ws, hl, _ => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; simp [evw, difL, ev]
  | N + 1, k, ws, hl, hf => by
    have key : ∀ (w0 : ℕ) (w' : List ℕ), w'.length ≤ N → w'.all isFinW = true → val (SL.word w0) = dq w0 →
        |2 ^ P * (val (SL.word w0) + t * evw w' t - ∑ j ∈ Finset.range (N + 1), (a (k + j) : ℝ) * t ^ j) -
          ev (⌊(dq w0 - a k) * 2 ^ P⌋ :: difL P a (k + 1) N w') t| ≤ 2 := by
      intro w0 w' h1 h2 h3
      have ih := difL_spec (P := P) (a := a) ht (k := k + 1) h1 h2
      rw [Finset.sum_range_succ', ev, h3]
      have e : ∑ j ∈ Finset.range N, (a (k + (j + 1)) : ℝ) * t ^ (j + 1) = t * ∑ j ∈ Finset.range N, (a (k + 1 + j) : ℝ) * t ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + (j + 1) = k + 1 + j by ring]; ring
      rw [e, add_zero, pow_zero, mul_one]
      set A := ∑ j ∈ Finset.range N, (a (k + 1 + j) : ℝ) * t ^ j
      have f1 : ((⌊(dq w0 - a k) * 2 ^ P⌋ : ℤ) : ℝ) ≤ (dq w0 - a k) * 2 ^ P := by exact_mod_cast Int.floor_le ((dq w0 - a k) * 2 ^ P)
      have f2 : ((dq w0 : ℝ) - a k) * 2 ^ P ≤ (⌊(dq w0 - a k) * 2 ^ P⌋ : ℤ) + 1 := by
        exact_mod_cast (Int.lt_floor_add_one ((dq w0 - a k) * 2 ^ P)).le
      rw [show 2 ^ P * ((dq w0 : ℝ) + t * evw w' t - (t * A + a k)) - ((⌊(dq w0 - a k) * 2 ^ P⌋ : ℤ) + t * ev (difL P a (k + 1) N w') t) =
        (((dq w0 : ℝ) - a k) * 2 ^ P - (⌊(dq w0 - a k) * 2 ^ P⌋ : ℤ)) + t * (2 ^ P * (evw w' t - A) - ev (difL P a (k + 1) N w') t) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith only [f1])]
      have := mul_le_mul ht ih (abs_nonneg _) (by norm_num)
      linarith only [f2, this]
    cases ws with
    | nil =>
      have := key 0 [] (Nat.zero_le _) rfl (by rw [word_zero']; exact_mod_cast (by decide +kernel : (0 : ℚ) = dq 0))
      rw [word_zero', evw, mul_zero, add_zero] at this
      exact this
    | cons w w' =>
      rw [List.all_cons, Bool.and_eq_true] at hf
      exact key w w' (Nat.le_of_succ_le_succ hl) hf.2 (of_decodes (decodes_dq hf.1)).2

/-- `|w(t) - Σ_{j<N} a_j·t^j| ≤ E/2^P` for `|t| ≤ r/2^s ≤ 1/2`. -/
def polyNear (P : ℕ) (a : ℕ → ℚ) (N : ℕ) (ws : List ℕ) (s : ℕ) (r : ℤ) (E : ℕ) : Bool :=
  decide (ws.length ≤ N ∧ 2 * r ≤ 2 ^ s ∧ 2 ≤ E) && ws.all isFinW && supIv s 0 r (difL P a 0 N ws) (E - 2)

theorem polyNear_spec {P N s E : ℕ} {a : ℕ → ℚ} {ws : List ℕ} {r : ℤ} (h : polyNear P a N ws s r E = true) {t : ℝ}
    (ht : |t| ≤ (r : ℝ) / 2 ^ s) : |evw ws t - ∑ j ∈ Finset.range N, (a j : ℝ) * t ^ j| ≤ E / 2 ^ P := by
  simp only [polyNear, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hr, hE⟩, hf⟩, hs⟩ := h
  have hr' : 2 * (r : ℝ) ≤ 2 ^ s := by exact_mod_cast hr
  have ht2 : |t| ≤ 1 / 2 := ht.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr'])
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have k1 := supIv_spec hs (t := t) (by rw [Int.cast_zero, zero_sub, neg_div]; exact t1) (by rw [Int.cast_zero, zero_add]; exact t2)
  have k2 := difL_spec (P := P) (a := a) ht2 (k := 0) hl hf
  simp only [zero_add] at k2
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  rw [Nat.cast_sub hE, Nat.cast_two] at k1
  rw [le_div_iff₀ hP, mul_comm]
  nth_rewrite 1 [← abs_of_pos hP]
  rw [← abs_mul]
  set X := (2 : ℝ) ^ P * (evw ws t - ∑ j ∈ Finset.range N, (a j : ℝ) * t ^ j)
  have := abs_add_le (X - ev (difL P a 0 N ws) t) (ev (difL P a 0 N ws) t)
  rw [sub_add_cancel] at this
  linarith only [this, k1, k2]

end Mathri.Special.F64
