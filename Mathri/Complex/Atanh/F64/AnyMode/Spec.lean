/-
`catanh_pe4` in the directed modes: the partial program decides within 16 ulp (`atanh_any`), and
with round-to-nearest's program behind it keeps the promise (`atanh_ok`).
-/
module

public import Mathri.Complex.Atanh.F64.AnyMode.Fn
public import Mathri.Complex.Atanh.F64.AnyMode.Kernel
public import Mathri.Complex.Atanh.Spec
public import Mathri.Complex.Asin.F64.AnyMode.Spec
public import Mathri.Complex.OrElse
import Mathri.Complex.Atanh.F64.AnyMode.Re
import Mathri.Complex.Atanh.F64.AnyMode.Im
import Mathri.Complex.Atanh.F64.AnyMode.Huge
import Mathri.Complex.Atanh.F64.AnyMode.Bounds
import Mathri.Asinh.F64.AnyMode.NoFma.In
import Mathri.Atan2.F64.AnyMode.NoFma.Spec
import Mathri.Complex.Asin.F64.Core
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.Complex.Sqrt.Sign
import Mathri.Complex.Sqrt.Sign64
import Mathri.Complex.Asin.F64.Special

@[expose] public section

namespace Mathri.Complex.Atanh.F64.AnyMode

set_option exponentiation.threshold 2000

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val ulp)
open Mathri.Complex.Asin.F64.AnyMode (pool0 nansE okP one Partial orElse_ends orElse_close
  sgE64_evalM nan_sg nans_evalM inf_not_fin)

/-! ## The guard -/

private theorem wv {w : ℕ} {q : ℚ} (h : F64.decodes w q = true) (hq : 0 ≤ q) (hw : w < 2 ^ 63) :
    F64.wordVal w = q := by
  obtain ⟨f, v⟩ := F64.of_decodes h
  have a := Mathri.Asinh.NF.abs_axw f
  rw [v, abs_of_nonneg (by exact_mod_cast hq)] at a
  have e : (Mathri.Asinh.NF.axw (ExecFloat.Binary.ofNatBits w)).toNat = w := by
    rw [Mathri.Asinh.NF.axw_toNat, F64.toNatBits_ofNatBits_lt _ (by omega), Nat.mod_eq_of_lt hw]
  rw [e] at a
  exact a.symm

/-- What the guard says of `X` and `Y`, both with a clear sign bit. -/
def okQ (m : Mode) (X Y : Binary64) : Bool :=
  (okE (Γ := [.f64, .f64]) (v# 1) (v# 0)).evalM m pool0 (.cons Y (.cons X .nil))

theorem okQ_spec {m : Mode} {x y : Binary64} (h : okQ m (abs64F x) (abs64F y) = true) :
    Fin64 x ∧ Fin64 y ∧ 0 < val (abs64F x) ∧ val (abs64F x) ≠ 1 ∧
      1 / 2 ^ 990 ≤ val (abs64F y) := by
  have nx : ExecFloat.Binary.toNatBits (abs64F x) < 2 ^ 63 := abs64F_pz x
  have ny : ExecFloat.Binary.toNatBits (abs64F y) < 2 ^ 63 := abs64F_pz y
  have finx : ∀ z, Fin64 (abs64F z) → Fin64 z := fun z h => by
    rw [abs64F_eq] at h
    change ExecFloat.Binary.isFinite z = true
    change ExecFloat.Binary.isFinite (ExecFloat.Binary.abs z) = true at h
    unfold ExecFloat.Binary.isFinite at h ⊢
    rw [ExecFloat.Binary.toModel_abs] at h
    exact (Formats.BinaryInterchange.Model.isFinite_abs _).symm.trans h |>.symm ▸ rfl
  have e : okQ m (abs64F x) (abs64F y) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (abs64F x)) - 1#64).toNat
          < 0x7fefffffffffffff then
        (if ExecFloat.Binary.toNatBits (abs64F x) = 0x3ff0000000000000 then false
        else decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (abs64F y)) -
          0x0210000000000000#64).toNat < 0x7de0000000000000))
      else false := by
    unfold okQ okE
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    have a : ∀ z : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).toNat =
        ExecFloat.Binary.toNatBits z := fun z => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F64.toNatBits_lt64 z)]
    have b : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (abs64F x)) = 0x3ff0000000000000#64 ↔
        ExecFloat.Binary.toNatBits (abs64F x) = 0x3ff0000000000000 := by
      rw [BitVec.toNat_eq, a]; rfl
    have c : (0x7fefffffffffffff#64 : BitVec 64).toNat = 0x7fefffffffffffff := by decide
    have d : (0x7de0000000000000#64 : BitVec 64).toNat = 0x7de0000000000000 := by decide
    simp only [b, c, d]
  rw [e] at h
  generalize hX : abs64F x = X at *
  generalize hY : abs64F y = Y at *
  split_ifs at h with h1 h2
  have h3 := of_decide_eq_true h
  have u64 : ∀ z : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).toNat =
      ExecFloat.Binary.toNatBits z := fun z => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F64.toNatBits_lt64 z)]
  have xb : 1 ≤ ExecFloat.Binary.toNatBits X ∧
      ExecFloat.Binary.toNatBits X < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, u64] at h1
    have := F64.toNatBits_lt64 X
    have c : (1#64 : BitVec 64).toNat = 1 := by decide
    rw [c] at h1
    omega
  have yb : 0x0210000000000000 ≤ ExecFloat.Binary.toNatBits Y ∧
      ExecFloat.Binary.toNatBits Y < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, u64] at h3
    have := F64.toNatBits_lt64 Y
    have c : (0x0210000000000000#64 : BitVec 64).toNat = 0x0210000000000000 := by decide
    rw [c] at h3
    omega
  have axX : (Mathri.Asinh.NF.axw X).toNat = ExecFloat.Binary.toNatBits X := by
    rw [Mathri.Asinh.NF.axw_toNat, Nat.mod_eq_of_lt nx]
  have axY : (Mathri.Asinh.NF.axw Y).toNat = ExecFloat.Binary.toNatBits Y := by
    rw [Mathri.Asinh.NF.axw_toNat, Nat.mod_eq_of_lt ny]
  have fX : Fin64 X := (Mathri.Asinh.NF.fin_axw X).2 (by rw [axX]; exact xb.2)
  have fY : Fin64 Y := (Mathri.Asinh.NF.fin_axw Y).2 (by rw [axY]; exact yb.2)
  have aX := Mathri.Asinh.NF.abs_axw fX
  have x0 : 0 ≤ val X := by
    rw [← hX]; rw [← hX] at fX
    rw [(abs64F_spec (finx x fX)).2]; exact abs_nonneg _
  rw [axX, abs_of_nonneg x0] at aX
  refine ⟨finx x (hX ▸ fX), finx y (hY ▸ fY), ?_, ?_, ?_⟩
  · have w0 : F64.wordVal 0 = ((0 : ℚ) : ℝ) := wv (by decide +kernel) le_rfl (by norm_num)
    rw [Rat.cast_zero] at w0
    rw [aX, ← w0]
    exact F64.wordVal_lt xb.1
  · have w1 : F64.wordVal 0x3ff0000000000000 = ((1 : ℚ) : ℝ) :=
      wv (by decide +kernel) (by norm_num) (by norm_num)
    rw [Rat.cast_one] at w1
    rw [aX, ← w1]
    rcases lt_or_gt_of_ne h2 with c | c
    · exact (F64.wordVal_lt c).ne
    · exact (F64.wordVal_lt c).ne'
  · have w2 : F64.wordVal 0x0210000000000000 = ((1 / 2 ^ 990 : ℚ) : ℝ) :=
      wv (by decide +kernel) (by positivity) (by norm_num)
    have aY := Mathri.Asinh.NF.abs_axw fY
    have y0 : 0 ≤ val Y := by
      rw [← hY]; rw [← hY] at fY
      rw [(abs64F_spec (finx y fY)).2]; exact abs_nonneg _
    rw [axY, abs_of_nonneg y0] at aY
    have le : F64.wordVal 0x0210000000000000 ≤ F64.wordVal (ExecFloat.Binary.toNatBits Y) := by
      rcases eq_or_lt_of_le yb.1 with e | c
      · rw [← e]
      · exact (F64.wordVal_lt c).le
    rw [w2, ← aY] at le
    refine le_trans (le_of_eq ?_) le
    push_cast; ring

/-! ## The kernel -/

/-- Where `X` is positive and not 1 and `Y` is `2^-990` or more, both parts are within 16 ulp,
the imaginary one unless NaN. -/
theorem red_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {X Y : Binary64}
    (hX : Fin64 X) (px : 0 ≤ val X) (h1 : val X ≠ 1) (hY : Fin64 Y) (ly : 1 / 2 ^ 990 ≤ val Y) :
    (Fin64 (redV m X Y).1 ∧ F64.Close64 (redV m X Y).1 (reA (val X) (val Y)) 4) ∧
      (NaN64 (redV m X Y).2 ∨ (Fin64 (redV m X Y).2 ∧ F64.Close64 (redV m X Y).2
        (ang ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y) / 2) 4)) := by
  have py : 0 < val Y := lt_of_lt_of_le (by positivity) ly
  have c1 : Fin64 (ExecFloat.Binary.ofNatBits 0x3e30000000000000) ∧
      val (ExecFloat.Binary.ofNatBits 0x3e30000000000000) = 1 / 2 ^ 28 := by
    have := F64.of_decodes (w := 0x3e30000000000000) (q := 1 / 2 ^ 28) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by push_cast; rfl)⟩
  have c2 : Fin64 (ExecFloat.Binary.ofNatBits 0x5f30000000000000) ∧
      val (ExecFloat.Binary.ofNatBits 0x5f30000000000000) = 2 ^ 500 := by
    have := F64.of_decodes (w := 0x5f30000000000000) (q := 2 ^ 500) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by push_cast; rfl)⟩
  have fm : Fin64 (hgH X Y) := by unfold hgH; split_ifs <;> assumption
  have mx : val (hgH X Y) = max (val X) (val Y) := by
    unfold hgH
    split_ifs with h
    · rw [F64.lt_iff hX hY] at h; rw [max_eq_right h.le]
    · rw [F64.lt_iff hX hY] at h; rw [max_eq_left (not_lt.1 h)]
  unfold redV
  by_cases ht : hgH X Y < ExecFloat.Binary.ofNatBits 0x3e30000000000000
  · rw [ite_eq_left ht]
    rw [F64.lt_iff fm c1.1, mx, c1.2] at ht
    have xs : val X ≤ 1 / 2 ^ 28 := (le_max_left _ _).trans ht.le
    have ys : val Y ≤ 1 / 2 ^ 28 := (le_max_right _ _).trans ht.le
    have r := reA_tiny (Y := val Y) px xs (by rwa [abs_of_pos py])
    have i := ang_tiny px xs py ys
    have v0 : 0 ≤ reA (val X) (val Y) := by
      unfold reA
      exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (qA_nonneg _ _))) (by norm_num)
    have a0 := ang_pos ((1 - val X) * (1 + val X) - val Y ^ 2) (2 * val Y)
    have one16 : ∀ (w : Binary64) (v : ℝ), Fin64 w → 0 ≤ v → |val w - v| ≤ 1 / 2 ^ 52 * v →
        F64.Close64 w v 4 := fun w v fw v0 h => by
      refine done2 fw (h.trans ?_) v0
      have e : (1 : ℝ) / 2 ^ 52 = Mathri.Complex.Asin.F64.AnyMode.ud := ud_pow.symm
      have u0 := Mathri.Complex.Asin.F64.AnyMode.ud_pos
      rw [e]
      have z : 0 ≤ Mathri.Complex.Asin.F64.AnyMode.ud * v := mul_nonneg u0.le v0
      have q : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
      linarith only [z, q]
    exact ⟨⟨hX, one16 _ _ hX v0 r⟩, .inr ⟨hY, one16 _ _ hY (div_nonneg a0.le (by norm_num)) i⟩⟩
  rw [ite_eq_right ht]
  by_cases hn : hgH X Y < ExecFloat.Binary.ofNatBits 0x5f30000000000000
  · rw [ite_eq_left hn]
    rw [F64.lt_iff fm c2.1, mx, c2.2] at hn
    have bx : val X ≤ 2 ^ 500 := (le_max_left _ _).trans hn.le
    have by' : val Y ≤ 2 ^ 500 := (le_max_right _ _).trans hn.le
    have r := midRe_spec hm hX px bx h1 hY py.le by'
    have i := midIm_spec hm hX px bx h1 hY ly by'
    exact ⟨r, i⟩
  rw [ite_eq_right hn]
  rw [F64.lt_iff fm c2.1, mx, c2.2, not_lt] at hn
  obtain ⟨fr, r, i⟩ := huge_spec (m := m) hX px hY ly hn
  exact ⟨⟨fr, r⟩, .inr ⟨halfPi_spec.1, i⟩⟩

/-! ## The program -/

theorem withRedE_evalM (m : Mode) (X : Exp [.f64, .f64] .f64) (Y : Exp [.f64, .f64, .f64] .f64)
    (out : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])) (x y ax ay : Binary64)
    (hX : X.evalM m pool0 (.cons y (.cons x .nil)) = ax)
    (hY : Y.evalM m pool0 (.cons ax (.cons y (.cons x .nil))) = ay) :
    (withRedE X Y out).evalM m pool0 (.cons y (.cons x .nil)) =
      if okQ m ax ay then
        out.evalM m pool0 (.cons (redV m ax ay).2 (.cons (redV m ax ay).1
          (.cons ay (.cons ax (.cons y (.cons x .nil))))))
      else (nansE : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])).evalM m pool0
        (.cons ay (.cons ax (.cons y (.cons x .nil)))) := by
  have r := redE_evalM m ax ay
  unfold withRedE
  generalize redE = R at r ⊢
  simp only [Exp.evalM, hX, hY]
  have c : (okE (Γ := [.f64, .f64, .f64, .f64]) (v# 1) (v# 0)).evalM m pool0
      (.cons ay (.cons ax (.cons y (.cons x .nil)))) = okQ m ax ay := rfl
  rw [c]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  change out.evalM m pool0 (Env.pushT (R.evalM m pool0 (.cons ay (.cons ax .nil)))
    (.cons ay (.cons ax (.cons y (.cons x .nil))))) = _
  rw [r]
  rfl

private theorem atanh_any {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x y : Binary64) : Partial (atanhAlt.runM m x y) x y (atanhC (c64 (x, y))) := by
  have e : atanhAlt.runM m x y =
      ((atanhE.evalM m pool0 (.cons y (.cons x .nil))).1,
        (atanhE.evalM m pool0 (.cons y (.cons x .nil))).2.1) := rfl
  have s : atanhE.evalM m pool0 (.cons y (.cons x .nil)) =
      if okQ m (abs64F x) (abs64F y) then
        (sg64 x (redV m (abs64F x) (abs64F y)).1,
          sg64 y (redV m (abs64F x) (abs64F y)).2, ())
      else (nansE : Exp [.f64, .f64, .f64, .f64] _).evalM m pool0
        (.cons (abs64F y) (.cons (abs64F x) (.cons y (.cons x .nil)))) := by
    unfold atanhE
    rw [withRedE_evalM m _ _ _ x y (abs64F x) (abs64F y) rfl rfl]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    simp only [pairE, Exp.evalM, sgE64_evalM, Env.get]
  rw [e, s]
  by_cases ok : okQ m (abs64F x) (abs64F y) = true
  swap
  · rw [ite_eq_right ok]; exact .inl (nans_evalM m _)
  rw [ite_eq_left ok]
  obtain ⟨fx, fy, x0, h1, ly⟩ := okQ_spec ok
  have fX := (abs64F_spec fx).1
  have fY := (abs64F_spec fy).1
  have vx := (abs64F_spec fx).2
  have vy := (abs64F_spec fy).2
  obtain ⟨⟨fr, cr⟩, ci⟩ := red_spec hm fX x0.le h1 fY ly
  rcases ci with h | ⟨fi, ci⟩
  · exact .inr (.inl (nan_sg h))
  have xne : val x ≠ 0 := fun z => by rw [vx, z, abs_zero] at x0; exact lt_irrefl _ x0
  have yne : val y ≠ 0 := fun z => by
    rw [vy, z, abs_zero] at ly; exact absurd ly (not_le.2 (by positivity))
  refine .inr (.inr ⟨fx, fy, xne, yne, ?_⟩)
  obtain ⟨n1, n2⟩ := neg64_val fx
  obtain ⟨n3, n4⟩ := neg64_val fy
  rw [vx] at cr ci h1
  rw [vy] at cr ci
  have rex : (atanhC ⟨val x, val y⟩).re =
      (if neg64 x then -reA |val x| |val y| else reA |val x| |val y|) := by
    have q : reA (val x) (val y) = reA |val x| |val y| := by
      unfold reA qA; rw [abs_abs, sq_abs]
    rw [atanhC_re (fun h => yne h.2), q]
    rcases lt_or_gt_of_ne xne with c | c
    · rw [ite_eq_left c, n2 c, neg_one_mul]; rfl
    · rw [ite_eq_right (not_lt.2 c.le), n1 c, one_mul]; rfl
  have imy : (atanhC ⟨val x, val y⟩).im =
      (if neg64 y then -(ang ((1 - |val x|) * (1 + |val x|) - |val y| ^ 2) (2 * |val y|) / 2)
        else ang ((1 - |val x|) * (1 + |val x|) - |val y| ^ 2) (2 * |val y|) / 2) := by
    rw [sq_abs]
    rcases lt_or_gt_of_ne yne with c | c
    · rw [atanhC_im_neg c, abs_of_neg c, n4 c]; rfl
    · rw [atanhC_im c, abs_of_pos c, n3 c]; rfl
  unfold CClose64 c64
  rw [rex, imy]
  dsimp only
  exact ⟨close64_sg fr cr, close64_sg fi ci⟩

/-- **`catanh` in the directed modes.** -/
theorem atanh_ok {g : Binary64 → Binary64 → Binary64 × Binary64} (h : Spec64 g 4) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) : Spec64 (orElse (atanhAlt.runM m) g) 4 := by
  have n : ∀ x y, ¬ (Fin64 x ∧ Fin64 y ∧ val x ≠ 0 ∧ val y ≠ 0) →
      orElse (atanhAlt.runM m) g x y = g x y := fun _ _ => orElse_ends (atanh_any hm)
  refine ⟨fun x y fx fy c => orElse_close (atanh_any hm x y) (h.main x y fx fy c),
    fun x y fx fy a z => ?_, fun x y fx fy a z => ?_, fun x y fx z => ?_,
    fun x y fx fy a z => ?_, fun x y i => ?_, fun x y i j k => ?_⟩
  · rw [n x y (fun c => c.2.2.2 z)]; exact h.cut x y fx fy a z
  · rw [n x y (fun c => c.2.2.2 z)]; exact h.pole x y fx fy a z
  · rw [n x y (fun c => c.2.2.1 z)]; exact h.zeroRe x y fx z
  · rw [n x y (fun c => c.2.2.2 z)]; exact h.zeroIm x y fx fy a z
  · rw [n x y (fun c => by
      rcases i with i | i
      · exact inf_not_fin i c.1
      · exact inf_not_fin i c.2.1)]
    exact h.inf x y i
  · rw [n x y (fun c => by
      rcases k with a | a
      · exact not_fin_nan64 a c.1
      · exact not_fin_nan64 a c.2.1)]
    exact h.nan x y i j k

end Mathri.Complex.Atanh.F64.AnyMode
