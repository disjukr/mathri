/-
`x·g(y)` in binary64 outside round-to-nearest, for `xlogy`, `xlog1py` and `entr`: the signed product of
`Mathri.F64.XLog.sprodIR` in the caller's mode, on `g(y)` within one ulp in that mode, for `|x| < 2^1000`,
where no product overflows. The logarithm's ulp and that of the product make 4 ulp.

For two arguments (`xAnyFn`): a NaN from `|x| ≥ 2^1000` up, where the C takes the program of
round-to-nearest (`Mathri.TryMode`); `xTry_spec` is the promise of the two together.
-/
module

public import Mathri.Special.F64.XLogSpec
public import Mathri.Promise.Try
import FloatLib.Floats.Formats.Flocq.Theory.Error.Directed
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Mode
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.IR Mathri.F64 Mathri.F64.Pair FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^1000`. -/
def wBig : Nat := 0x7e70000000000000

/-- `sprod` in the mode `m`. -/
noncomputable def sprodM (m : Mode) (x L : Binary64) : Binary64 :=
  let P := ExecFloat.Binary.mul (if decide (x < d64 0) then -x else x)
    (if decide (L < d64 0) then -L else L) m
  if decide (x < d64 0) then (if decide (L < d64 0) then P else -P)
  else if decide (L < d64 0) then -P else P

theorem sprodIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (x L : Binary64) (ρ : Env Γ) :
    sprodIR.evalM m pool (.cons L (.cons x ρ)) = sprodM m x L := by
  simp only [sprodIR, sprodM, Exp.evalM, Env.get]

/-- `L` is `g` at `y`, within one ulp of any rounding mode, and `g` is no larger than `log` gets. -/
def NearLog (L : Binary64) (G : ℝ) : Prop := Fin64 L ∧ |val L - G| ≤ 1 / 2 ^ 52 * |G| ∧ |G| ≤ 1024

/-- A logarithm within one ulp of a `G` that is not tiny. -/
theorem nearLog_of {L : Binary64} {G : ℝ} (fL : Fin64 L) (h : |val L - G| ≤ ulp G)
    (lo : 1 / 2 ^ 1000 ≤ |G|) (hi : |G| ≤ 1024) : NearLog L G := by
  refine ⟨fL, h.trans ?_, hi⟩
  have g0 : G ≠ 0 := by
    intro k; rw [k, abs_zero] at lo; exact absurd lo (not_le.2 (by positivity))
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (abs_pos.2 g0) (one_lt_two (α := ℝ))
  have hn : -1001 < n := by
    have : (2 : ℝ) ^ (-1000 : ℤ) < 2 ^ (n + 1) := by
      refine lt_of_le_of_lt ?_ h2
      rw [zpow_neg, ← one_div]; exact_mod_cast lo
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  refine (ulp_le_of_lt g0 (show -1021 ≤ n + 1 by omega) h2).trans ?_
  rw [show n + 1 - 53 = n - 52 by ring, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

private theorem roundAt_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- `ulp w ≤ 2·ulp v` for `0 < w ≤ 2v`. -/
private theorem ulp_two {v w : ℝ} (w0 : 0 < w) (h : w ≤ 2 * v) : ulp w ≤ 2 * ulp v := by
  have v0 : 0 < v := by linarith only [w0, h]
  obtain ⟨c, hc, e, hv, -⟩ := ulp_spec v
  rw [abs_of_pos v0] at hv
  have hw : |w| < 2 ^ (c + 54) := by
    rw [abs_of_pos w0, show c + 54 = c + 53 + 1 by ring, zpow_add_one₀ (by norm_num)]
    linarith only [h, hv]
  have := ulp_le_of_lt w0.ne' (by omega) hw
  rw [show c + 54 - 53 = c + 1 by ring, zpow_add_one₀ (by norm_num), ← e] at this
  linarith only [this]

/-- The product of the magnitudes, within 4 ulp. -/
private theorem prodM_close (m : Mode) {a b : Binary64} {A G : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (ha : val a = A) (A0 : 0 ≤ A) (A1 : A ≤ 2 ^ 1000) (hb : |val b - G| ≤ 1 / 2 ^ 52 * G)
    (G0 : 0 ≤ G) (G1 : G ≤ 1024) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - A * G| ≤ 4 * ulp (A * G) := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have h52 : 1 / 2 ^ 52 * G ≤ G := mul_le_of_le_one_left G0 (by norm_num)
  have b0 : 0 ≤ val b := by
    have : 0 ≤ G - 1 / 2 ^ 52 * G := by linarith only [h52]
    linarith only [b1, this]
  have b3 : val b ≤ 2048 := by linarith only [b2, h52, G1]
  have z0 : 0 ≤ A * val b := mul_nonneg A0 b0
  have z1 : |val a * val b| ≤ 2 ^ (1023 : ℤ) := by
    rw [ha, abs_of_nonneg z0, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1000 * 2 ^ 23 from by norm_num]
    exact mul_le_mul A1 (b3.trans (by norm_num)) b0 (by positivity)
  obtain ⟨f, v⟩ := mulM_spec m fa fb z1
  refine ⟨f, ?_⟩
  rw [v, ha]
  have v0 : 0 ≤ A * G := mul_nonneg A0 G0
  have ed : |A * val b - A * G| ≤ 1 / 2 ^ 52 * (A * G) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg A0]
    exact (mul_le_mul_of_nonneg_left hb A0).trans (le_of_eq (by ring))
  have u0 : 0 ≤ ulp (A * G) := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  have hu := ulp_ge (A * G)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonneg v0] at hu
  have h1 := roundAt_ulp m (A * val b)
  have h2 := abs_sub_le (Model.roundAt fmt (A * val b) m) (A * val b) (A * G)
  have e52 : 1 / 2 ^ 52 * (A * G) = 2 * (1 / 2 ^ 53 * (A * G)) := by ring
  rcases eq_or_lt_of_le z0 with z | z
  · have h3 : |Model.roundAt fmt (A * val b) m - A * val b| ≤ 0 := by
      rw [← z, Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2
        ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) m, sub_self, abs_zero]
    linarith only [h2, h3, ed, hu, e52, u0]
  · have h3 : A * val b ≤ 2 * (A * G) := by
      have := (abs_le.1 ed).2
      have := mul_le_of_le_one_left v0 (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1)
      linarith only [‹A * val b - A * G ≤ _›, this]
    have := ulp_two z h3
    linarith only [h1, h2, ed, hu, e52, this]

/-- **The signed product in the mode `m`** for `|x| < 2^1000`. -/
theorem sprodM_close (m : Mode) {x L : Binary64} {G : ℝ} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ 1000)
    (h : NearLog L G) : Close64 (sprodM m x L) (val x * G) 2 := by
  obtain ⟨fL, hL, hG⟩ := h
  have z : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this
  have neg : ∀ {y : Binary64}, Fin64 y → Fin64 (if decide (y < d64 0) then -y else y) ∧
      val (if decide (y < d64 0) then -y else y) = |val y| ∧ (y < d64 0 → val y < 0) ∧
      (¬ y < d64 0 → 0 ≤ val y) := by
    intro y fy
    by_cases k : y < d64 0
    · have k' := (lt_iff fy z.1).1 k
      rw [z.2] at k'
      rw [ite_eq_left (decide_eq_true k), val_neg fy]
      exact ⟨neg_fin fy, (abs_of_neg k').symm, fun _ => k', fun n => absurd k n⟩
    · have k' := not_lt.1 (fun j => k ((lt_iff fy z.1).2 j))
      rw [z.2] at k'
      rw [ite_eq_right (fun j => k (of_decide_eq_true j))]
      exact ⟨fy, (abs_of_nonneg k').symm, fun n => absurd n k, fun _ => k'⟩
  obtain ⟨fa, va, xn, xp⟩ := neg fx
  obtain ⟨fb, vb, ln, lp⟩ := neg fL
  have hbG : |val (if decide (L < d64 0) then -L else L) - abs G| ≤ 1 / 2 ^ 52 * |G| := by
    rw [vb]; exact (abs_abs_sub_abs_le _ _).trans hL
  obtain ⟨f, e⟩ := prodM_close m fa fb va (abs_nonneg _) hx hbG (abs_nonneg _) hG
  rw [← abs_mul] at e
  -- the signs
  have h52 : 1 / 2 ^ 52 * |G| ≤ |G| / 2 := by
    have := abs_nonneg G
    norm_num; linarith only [this]
  obtain ⟨d1, d2⟩ := abs_le.1 hL
  have gn : L < d64 0 → G ≤ 0 := fun k => by
    by_contra c
    rw [abs_of_pos (not_le.1 c)] at d1 h52
    linarith only [d1, h52, ln k, not_le.1 c]
  have gp : ¬ L < d64 0 → 0 ≤ G := fun k => by
    by_contra c
    rw [abs_of_neg (not_le.1 c)] at d2 h52
    linarith only [d2, h52, lp k, not_le.1 c]
  have us : ulp |val x * G| = ulp (val x * G) := by
    rcases abs_cases (val x * G) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exact ulp_neg _
  rw [us] at e
  have p4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  unfold sprodM
  dsimp only
  generalize hP : ExecFloat.Binary.mul (if decide (x < d64 0) then -x else x)
    (if decide (L < d64 0) then -L else L) m = P at f e ⊢
  have cp : 0 ≤ val x * G → Close64 P (val x * G) 2 := fun c => by
    rw [abs_of_nonneg c] at e
    exact .inl ⟨f, by rw [p4]; exact e⟩
  have cn : val x * G ≤ 0 → Close64 (-P) (val x * G) 2 := fun c => by
    rw [abs_of_nonpos c] at e
    refine .inl ⟨neg_fin f, ?_⟩
    rw [p4, val_neg f, show -val P - val x * G = -(val P - -(val x * G)) by ring, abs_neg]
    exact e
  by_cases k : x < d64 0
  · by_cases j : L < d64 0
    · simp only [k, j, decide_true, ite_true]
      exact cp (mul_nonneg_of_nonpos_of_nonpos (xn k).le (gn j))
    · simp only [k, j, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
      exact cn (mul_nonpos_of_nonpos_of_nonneg (xn k).le (gp j))
  · by_cases j : L < d64 0
    · simp only [k, j, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
      exact cn (mul_nonpos_of_nonneg_of_nonpos (xp k) (gn j))
    · simp only [k, j, decide_false, Bool.false_eq_true, ite_false]
      exact cp (mul_nonneg (xp k) (gp j))

/-! ## Two arguments -/

/-- `x·l(y)` on `[y, x]`, a NaN from `|x| = 2^1000` up; `nm` is the C name of `l`. -/
def xkerIR (nm : String) (l : Exp [.f64] .f64) : Exp [.f64, .f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.word 0x7e70000000000000#64)) true)
    (.let_ "" (.call (ps := [.f64]) nm .hot l (.tcons (v# 0) .tnil))
      (.unpack (ts := [.f64, .f64]) (.tcons (v# 2) (.tcons (v# 0) .tnil)) sprodIR))
    (.note (.rem "|x| too large: left to round-to-nearest.") (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- The program of the caller's mode around a logarithm `l`, a program on `[y]`. -/
def xAnyFn (nm : String) (lo pt : Nat) (l : Exp [.f64] .f64) (name : String) : Fn2D :=
  ⟨name, shellIR nm "" lo pt (xkerIR (nm ++ "_log") l)⟩

private theorem coldIR_evalM (m : Mode) (pool : Nat → Binary32) (lo pt : Nat) (x y : Binary64)
    (e : (coldIR lo pt).noRnd = true) :
    (coldIR lo pt).evalM m pool (.cons y (.cons x .nil)) =
      cold (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt) x y := by
  rw [Exp.evalM_of_noRnd m _ _ e]
  generalize hlo : (ExecFloat.Binary.ofNatBits lo : Binary64) = lo'
  generalize hpt : (ExecFloat.Binary.ofNatBits pt : Binary64) = pt'
  subst hlo hpt
  rfl

private theorem cold_noRnd (lo pt : Nat) : (coldIR lo pt).noRnd = true := rfl

/-- What `xAnyFn` computes: the shell around the product, or a NaN. -/
noncomputable def xAnyF (lo pt : Nat) (l : Binary64 → Binary64) (m : Mode) : Binary64 → Binary64 → Binary64 :=
  shell (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt) fun x y =>
    if (wAbs x).toNat < wBig then sprodM m x (l y) else qnan

theorem xAnyFn_runM (nm : String) (lo pt : Nat) (l : Exp [.f64] .f64) (name : String) (m : Mode)
    (lm : Binary64 → Binary64)
    (hl : ∀ y, l.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = lm y) (x y : Binary64) :
    (xAnyFn nm lo pt l name).runM m x y = xAnyF lo pt lm m x y := by
  have hc := coldIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w) lo pt x y (cold_noRnd lo pt)
  have hk : (xkerIR (nm ++ "_log") l).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) =
      if (wAbs x).toNat < wBig then sprodM m x (lm y) else qnan := by
    simp only [xkerIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux, sprodIR_evalM, hl,
      decide_eq_true_eq]
    rfl
  have s : (xAnyFn nm lo pt l name).runM m x y =
      if decide ((wAbs x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then
        if decide ((wAbs y).toNat < (0x7ff0000000000000#64).toNat) then
          if decide (ExecFloat.Binary.ofNatBits lo < y) then
            (xkerIR (nm ++ "_log") l).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
              (.cons y (.cons x .nil))
          else (coldIR lo pt).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
        else (coldIR lo pt).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else (coldIR lo pt).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  rw [s, hk, hc]
  rfl

/-- **The two programs together** keep the promise: `f` in round-to-nearest, and outside it the program
of the caller's mode where that returns no NaN. -/
theorem xTry_spec {g : ℝ → ℝ} {qlo qpt : ℝ} {lo pt : Nat}
    (hlo : Fin64 (ExecFloat.Binary.ofNatBits lo : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits lo : Binary64) = qlo)
    (hpt : Fin64 (ExecFloat.Binary.ofNatBits pt : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits pt : Binary64) = qpt) (hlp : qlo < qpt)
    {f : Binary64 → Binary64 → Binary64} (hf : Spec64 g qlo qpt f 2) (m : Mode)
    {l : Binary64 → Binary64}
    (hl : ∀ y : Binary64, Fin64 y → qlo < val y → NearLog (l y) (g (val y))) :
    Spec64 g qlo qpt (fun x y =>
      if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (xAnyF lo pt l m x y) = false then xAnyF lo pt l m x y
      else f x y) 2 := by
  obtain ⟨flo, vlo⟩ := hlo
  obtain ⟨fpt, vpt⟩ := hpt
  have he : Ends qlo qpt (xAnyF lo pt l m) := by
    rw [← vlo, ← vpt]
    exact shell_ends flo fpt (by rw [vlo, vpt]; exact hlp) _
  have pick : ∀ x y : Binary64, (fun a b => if m ≠ .nearest ∧
        ExecFloat.Binary.isNaN (xAnyF lo pt l m a b) = false then xAnyF lo pt l m a b else f a b) x y =
      xAnyF lo pt l m x y ∨ (fun a b => if m ≠ .nearest ∧
        ExecFloat.Binary.isNaN (xAnyF lo pt l m a b) = false then xAnyF lo pt l m a b else f a b) x y =
      f x y := fun x y => by
    dsimp only
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨hfc, e1, e2, e3, e4, e5, e6⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := he
  refine ⟨fun x y fx fy hy => ?_, fun x y h => ?_, fun x y a b c => ?_, fun x y a b => ?_,
    fun x y a b c => ?_, fun x y a b => ?_, fun x y a => ?_⟩
  · dsimp only
    split_ifs with c
    swap
    · exact hfc x y fx fy hy
    by_cases h0 : val x = 0
    · rw [g2 x y fx h0 (not_nan_of_fin fy), h0, zero_mul]
      refine .inl ⟨zero64_spec.1, ?_⟩
      rw [zero64_spec.2, sub_self, abs_zero]
      exact mul_nonneg (by positivity)
        ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0))
    · have em := shell_main (lo := ExecFloat.Binary.ofNatBits lo) (pt := ExecFloat.Binary.ofNatBits pt)
        (fun x y => if (wAbs x).toNat < wBig then sprodM m x (l y) else qnan) fx h0 fy
        ((lt_iff flo fy).2 (by rw [vlo]; exact hy))
      unfold xAnyF at c ⊢
      rw [em] at c ⊢
      by_cases big : (wAbs x).toNat < wBig
      swap
      · rw [ite_eq_right big] at c
        exact absurd c.2 (by decide)
      rw [ite_eq_left big]
      refine sprodM_close m fx ?_ (hl y fy hy)
      rw [wAbs_toNat] at big
      have := (word_cmp fx (c := wBig) (by decide)).1 big
      rw [show wordAbs wBig = 2 ^ 1000 by unfold wordAbs wBig; norm_num] at this
      exact this.le
  · rcases pick x y with k | k <;> rw [k]
    exacts [g1 x y h, e1 x y h]
  · rcases pick x y with k | k <;> rw [k]
    exacts [g2 x y a b c, e2 x y a b c]
  · rcases pick x y with k | k <;> rw [k]
    exacts [g3 x y a b, e3 x y a b]
  · rcases pick x y with k | k <;> rw [k]
    exacts [g4 x y a b c, e4 x y a b c]
  · rcases pick x y with k | k <;> rw [k]
    exacts [g5 x y a b, e5 x y a b]
  · rcases pick x y with k | k <;> rw [k]
    exacts [g6 x y a, e6 x y a]

end Mathri.F64.XLog
