/-
The slow path of `mathri_atan2_in` without FMA in every rounding mode (`Mathri.Atan2.F64.AnyMode.inSlowIR`):
the program of the round-to-nearest `atan2_in` with its fast path removed, the integer accurate path and
the tiny branch, whose exact test holds for a quotient rounded in any mode. Its scaling is exact.
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Tiny
public import Mathri.Atan2.F64.IN.Inst
public import Mathri.Atan2.Promise
public import Mathri.Atan2.EndsIn
public import Mathri.Promise.AnyModeIn
public import Mathri.IR.LinMode
import Mathri.Atan2.F64.AnyMode.Spec
import all Mathri.Atan2.F64.IN.TailSpec
import all Mathri.Atan2.F64.IN.Fn
import all Mathri.Atan2.F64.IN.GenSpec
import all Mathri.Atan2.F64.IN.Spec
import Mathri.Atan2.F64.Spec
import Mathri.F64.EndsX
import Mathri.F64.Special
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open Mathri.Atan (a64Pool wPI2h wPIh)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The slow path -/

/-- The accurate path's answer. -/
noncomputable def inAcc : Binary64 → Binary64 → Bool → Bool → Binary64 :=
  a2AccM (a2WordF a64Pool Mathri.Atan2.F64.IN.Inst.accWBody)

/-- The ends of the accurate path. -/
noncomputable def inTailF (A B : Binary64) (xpos inv : Bool) : Binary64 × Binary64 :=
  endsSF (inAcc A B xpos inv)
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inAcc A B xpos inv)))

/-- The tail by the accurate path alone. -/
def inTailIR {Γ : List Ty} : Exp (Tail64Ctx Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["lo", "hi"]) (Mathri.Atan.arcEndsIR (Mathri.Log2.withBitsIR
    (.note (.rem "No fast path here: the accurate (truncated) path in every case.") <|
    .call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"]) "atan2_in_accurate" .cold
      (.ofBits64 Mathri.Atan2.F64.IN.Inst.accWBody)
      (.tcons (a2CodeIR (v# 2) (v# 3))
        (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 0)) .tnil))))))
    (a2PairIR (v# 1) (v# 0))

/-- `atan2_in` without a rounded operation that matters, on `[x, y]`. -/
def inSlowIR : Exp [.f64, .f64] (.tup [.f64, .f64]) := atan2InIR (a2GenInIR a2TinyInIR inTailIR)

private theorem accW_noRnd : Mathri.Atan2.F64.IN.Inst.accWBody.noRnd = true := by
  unfold Mathri.Atan2.F64.IN.Inst.accWBody a2AccInWIR
  exact Lin.compile_noRnd _ (fun _ _ h => h) _ _ _

private theorem ends_noRnd {Γ : List Ty} : (Mathri.F64.endsSIR (Γ := Γ)).noRnd = true := rfl

private theorem inTailIR_evalM (m : Mode) {Γ : List Ty} (a b : Binary64) (xp iv : Bool)
    (yv xv : Binary64) (ρ : Env Γ) :
    (inTailIR (Γ := Γ)).evalM m a64Pool
        (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      ((inTailF a b xp iv).1, (inTailF a b xp iv).2, ()) := by
  have e : (inTailIR (Γ := Γ)).evalM m a64Pool
        (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      (inTailIR (Γ := Γ)).evalP a64Pool
        (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) := by
    refine Exp.evalM_of_noRnd m _ _ ?_ _
    simp only [inTailIR, Mathri.Atan.arcEndsIR, Mathri.Log2.withBitsIR, a2CodeIR, a2PairIR, Exp.noRnd]
    simp [accW_noRnd, ends_noRnd]
  rw [e]
  unfold inTailIR
  have h : (Mathri.Atan.arcEndsIR (Γ := Tail64Ctx Γ) (Mathri.Log2.withBitsIR
      (.note (.rem "No fast path here: the accurate (truncated) path in every case.") <|
      .call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"]) "atan2_in_accurate" .cold
        (.ofBits64 Mathri.Atan2.F64.IN.Inst.accWBody)
        (.tcons (a2CodeIR (v# 2) (v# 3))
          (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 0)) .tnil)))))).evalP a64Pool
        (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      ((inTailF a b xp iv).1, (inTailF a b xp iv).2, ()) := by
    refine Mathri.Atan.arcEndsIR_eval _ _ ?_
    refine (Mathri.Log2.withBitsIR_eval _ _).trans ?_
    cases xp <;> cases iv <;> rfl
  simp only [Exp.evalP, a2PairIR, h]
  rfl

/-! ## The scaling is exact -/

theorem pos_eq {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (h : val a = val b) : a = b := by
  have bits : ∀ z : Binary64, Fin64 z → 0 < val z → ExecFloat.Binary.toNatBits z < 2 ^ 63 ∧
      val z = wordVal (ExecFloat.Binary.toNatBits z) := by
    intro z fz hz
    obtain ⟨-, s1, -, -⟩ := val_word_sign z fz
    have s : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
      by_contra c; push Not at c
      linarith only [s1 c, hz]
    exact ⟨s, val_eq_wordVal fz s⟩
  obtain ⟨-, va⟩ := bits a fa ha
  obtain ⟨-, vb⟩ := bits b fb (h ▸ ha)
  have e : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits a) (ExecFloat.Binary.toNatBits b) with c | c | c
    · have := wordVal_lt c; rw [← va, ← vb, h] at this; exact absurd this (lt_irrefl _)
    · exact c
    · have := wordVal_lt c; rw [← va, ← vb, h] at this; exact absurd this (lt_irrefl _)
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, e]

/-- A tiny positive word times `2^968` is exact, so the same in every mode. -/
theorem scale_eq (m : Mode) {w : BitVec 64} (h0 : 1 ≤ w.toNat) (h1 : w.toNat < wScT) :
    ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits w.toNat) (d64 wSc) m =
      d64 w.toNat * d64 wSc := by
  have hw : w.toNat < 0x7ff0000000000000 := by unfold wScT at h1; omega
  obtain ⟨f, v⟩ : Fin64 (d64 w.toNat) ∧ val (d64 w.toNat) = wordVal w.toNat := by
    obtain ⟨-, v⟩ := tinyIn_dec_val hw
    refine ⟨fin_of_word hw, ?_⟩
    have e : ExecFloat.Binary.toNatBits (d64 w.toNat) = w.toNat := bits_lt64 _ (by omega)
    rw [val_eq_wordVal (fin_of_word hw) (by rw [e]; omega), e]
  obtain ⟨fs, vs⟩ : Fin64 (d64 wSc) ∧ val (d64 wSc) = 2 ^ (968 : ℤ) := by
    have h : wSc < 0x7ff0000000000000 := by unfold wSc; norm_num
    obtain ⟨g, u⟩ := tinyIn_dec_val h
    refine ⟨g, ?_⟩
    rw [u, show wM wSc = 2 ^ 52 by unfold wM wE wSc; norm_num,
      show wE wSc = 1991 by unfold wE wSc; norm_num]
    rw [show ((2 ^ 52 : ℕ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num, ← zpow_add₀ (two_ne_zero)]
    norm_num
  have we : wE w.toNat ≤ 56 := by unfold wE wScT at *; omega
  have wm : wM w.toNat < 2 ^ 53 := wM_lt _ (by unfold wScT at h1; omega)
  have vw : val (d64 w.toNat) = (wM w.toNat : ℝ) * 2 ^ ((wE w.toNat : ℤ) - 1075) :=
    (tinyIn_dec_val hw).2
  have grid : OnGrid (val (d64 w.toNat) * val (d64 wSc)) := by
    have := onGrid_of_int (wM w.toNat : ℤ) ((wE w.toNat : ℤ) - 1075 + 968)
      (by rw [Nat.abs_cast]; exact_mod_cast wm) (by unfold wE; omega)
    rwa [vw, vs, mul_assoc, ← zpow_add₀ (two_ne_zero), ← Int.cast_natCast]
  have pos : 0 < val (d64 w.toNat) * val (d64 wSc) := by
    have p : 0 < val (d64 w.toNat) := by
      rw [v]
      have := wordVal_le h0
      rw [show wordVal 1 = 1 / 2 ^ 1074 by unfold wordVal; norm_num] at this
      exact lt_of_lt_of_le (by positivity) this
    exact mul_pos p (vs ▸ two_zpow_pos _)
  have size : |val (d64 w.toNat) * val (d64 wSc)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos pos, vw, vs, mul_assoc, ← zpow_add₀ (two_ne_zero)]
    have h1 : (wM w.toNat : ℝ) ≤ 2 ^ (53 : ℤ) := by
      rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]; exact_mod_cast wm.le
    have h2 : (2 : ℝ) ^ ((wE w.toNat : ℤ) - 1075 + 968) ≤ 2 ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine (mul_le_mul h1 h2 (two_zpow_pos _).le (by positivity)).trans ?_
    rw [← zpow_add₀ (two_ne_zero)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, u1⟩ := mulM_exact m f fs size grid
  obtain ⟨g2, u2⟩ := mulM_exact .nearest f fs size grid
  have r : d64 w.toNat * d64 wSc = ExecFloat.Binary.mul (d64 w.toNat) (d64 wSc) .nearest := rfl
  rw [r]
  exact pos_eq g1 g2 (by rw [u1]; exact pos) (by rw [u1, u2])

/-! ## The general case and the whole slow path -/

/-- The general case of the slow path. -/
noncomputable def inGen (m : Mode) : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64 :=
  a2GenK a2Up (a2TinyInM m) inTailF

/-- The slow path's model. -/
noncomputable def inSlowF (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  atan2GIn (inGen m) y x

private theorem inGen_evalM (m : Mode) {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ)
    (x0 : 1 ≤ ax.toNat) (y0 : 1 ≤ ay.toNat) :
    (a2GenInIR a2TinyInIR inTailIR).evalM m a64Pool (.cons ux (.cons ax (.cons ay ρ))) =
      tupP (inGen m ux ax ay) := by
  unfold inGen
  refine Eq.trans ?_ (a2GenK_map tupP a2Up (a2TinyInM m) inTailF ux ax ay).symm
  have sc : ∀ p q : BitVec 64, 1 ≤ p.toNat → p.toNat < q.toNat + 1 → q.toNat < wScT →
      ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits p.toNat) (d64 wSc) m =
        d64 p.toNat * d64 wSc := fun p q h h' h'' => scale_eq m h (by omega)
  have wsct : (BitVec.ofNat 64 wScT).toNat = wScT := by
    rw [BitVec.toNat_ofNat]; unfold wScT; norm_num
  simp only [a2GenInIR, a2NormIR, a2UpIR, a2PairIR, Exp.evalM, Env.get, a2TinyInIR_evalM,
    inTailIR_evalM, a2GenK, decide_eq_true_eq]
  by_cases inv : ax.toNat < ay.toNat
  · simp only [inv, decide_true, ↓reduceIte]
    by_cases s : ay.toNat < (BitVec.ofNat 64 wScT).toNat
    · have s' : ay.toNat < wScT := wsct ▸ s
      simp only [s, ↓reduceIte]
      rw [scale_eq m x0 (by omega), scale_eq m (by omega) s']
      rfl
    · simp only [s, ↓reduceIte]
      rfl
  · simp only [inv, decide_false, ↓reduceIte]
    by_cases s : ax.toNat < (BitVec.ofNat 64 wScT).toNat
    · have s' : ax.toNat < wScT := wsct ▸ s
      simp only [s, ↓reduceIte]
      rw [scale_eq m y0 (by omega), scale_eq m x0 s']
      rfl
    · simp only [s, ↓reduceIte]
      rfl

private theorem inMag_evalM (m : Mode)
    (g : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') (.tup [.f64, .f64]))
    (gF : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64)
    (hg : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'), 1 ≤ ax.toNat → 1 ≤ ay.toNat →
      g.evalM m a64Pool (.cons ux (.cons ax (.cons ay ρ))) = tupP (gF ux ax ay))
    (ax ay ux : BitVec 64) {Γ : List Ty} (ρ : Env Γ) :
    (a2MagInIR g).evalM m a64Pool (.cons ax (.cons ay (.cons ux ρ))) =
      tupP (a2MagIn gF ux ax ay) := by
  have gen : ¬ ax.toNat < (1#64).toNat → ¬ ay.toNat < (1#64).toNat →
      (g (Γ' := .u64 :: .u64 :: .u64 :: Γ)).evalM m a64Pool (.cons ux (.cons ax (.cons ay
        (.cons ax (.cons ay (.cons ux ρ)))))) = tupP (gF ux ax ay) := fun h h' =>
    hg _ _ _ _ (Nat.le_of_not_lt h) (Nat.le_of_not_lt h')
  simp only [a2MagInIR, a2UpIR, a2PairIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold a2MagIn
  split_ifs
  all_goals first
    | exact gen (by assumption) (by assumption)
    | rfl

theorem inSlow_evalM (m : Mode) (y x : Binary64) :
    inSlowIR.evalM m a64Pool (.cons x (.cons y .nil)) =
      ((inSlowF m y x).1, (inSlowF m y x).2, ()) := by
  show _ = tupP (inSlowF m y x)
  simp only [inSlowIR, atan2InIR, a2NegIR, a2PairIR, Exp.evalM, Env.pushT, List.reverseAux, Env.get,
    inMag_evalM m (a2GenInIR a2TinyInIR inTailIR) (inGen m) (fun ux ax ay ρ h h' =>
      inGen_evalM m ux ax ay ρ h h'), decide_eq_true_eq]
  unfold inSlowF atan2GIn
  dsimp only
  split_ifs <;> rfl

/-! ## The slow path encloses -/

/-- Strict ends around the magnitude `a2F`, on finite nonzero `y`, `x`. -/
private theorem inGen_enclX (m : Mode) {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x)
    (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    EnclX (inGen m (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)).1
      (inGen m (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)).2 (a2F (val y) (val x)) := by
  have hacc : A2AccInSpec inAcc := a2AccIn_spec Mathri.Atan2.F64.CR.AccData.inst
    Mathri.Atan2.F64.CR.Inst.lin
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, hQm, hF, hout⟩ :=
    a2Gen_cases a2Up (a2TinyInM m) inTailF hy hx hy0 hx0
  have hT := tmdIn_G64 hy hx hy0 hx0
  unfold inGen
  rw [hF] at hT ⊢
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 < val a / val b := div_pos ha hb
  rcases hout with ⟨rfl, rfl, hQ, hb967, hr⟩ | ⟨himp, hQ, hr⟩ |
      ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
  · rw [hr]
    have hb1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hb967
    simpa only [a2G, ite_true, Bool.false_eq_true, ite_false] using
      a2TinyInM_spec m fa fb ha hb1022 (hQ.trans (by norm_num))
  · rw [hr]
    exact a2Clamp_enclX xpos inv himp (Real.arctan_pos.2 hQ0)
      ((Real.arctan_le_self hQ0.le).trans hQ)
  · rw [hr, ← hq]
    rw [← hq] at hT
    have hG0 : 0 ≤ a2G xpos inv (Real.arctan (val A / val B)) := by
      rw [hq, ← hF]; exact a2F_nonneg _ _
    have hB0 : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
    have h := hacc A B xpos inv fA fB hB1 hB2 hAB hQ.le (fun z fz => by
      rw [abs_of_nonneg hG0]
      exact hT (by rw [← hQm, ← hq]; exact hQ.le) z fz)
    unfold inTailF
    obtain ⟨hY0, -⟩ := a2G_bnd (tail_atan_ge fA fB hB1 hB2 hQ) ((div_le_one hB0).2 hAB) xpos inv
    have hYa : |a2G xpos inv (Real.arctan (val A / val B))| =
        a2G xpos inv (Real.arctan (val A / val B)) := abs_of_pos (lt_trans (by norm_num) hY0)
    refine enclX_of_ne h (fun z fz e => ?_) ?_
    · have h' := hT (by rw [← hQm, ← hq]; exact hQ.le) z fz
      rw [e, sub_self, abs_zero] at h'
      have : 0 ≤ a2G xpos inv (Real.arctan (val A / val B)) / 2 ^ 224 := by positivity
      linarith only [h', this]
    · rw [hYa]
      exact le_trans (by norm_num) hY0.le

/-- **The slow path** on finite nonzero `y`, `x`: strict ends around `atan2`. -/
theorem inSlow_enclX (m : Mode) {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x)
    (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    EnclX (inSlowF m y x).1 (inSlowF m y x).2 (atan2R (val y) (val x)) := by
  have u2 := a2Up_eq wPI2h (by unfold wPI2h; norm_num)
  have h1 := w64_fin hy
  have h2 := w64_nonzero hy hy0
  have h3 := w64_fin hx
  have h4 := w64_nonzero hx hx0
  unfold inSlowF
  rw [atan2GIn_num (inGen m) (w64_not_nan_of_fin hy) (w64_not_nan_of_fin hx), magI_eq64]
  have hm : magIN64 (inGen m (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
      (bits64 y &&& 0x7fffffffffffffff#64)) (ExecFloat.Binary.toNatBits x)
      (ExecFloat.Binary.toNatBits x % 2 ^ 63) (ExecFloat.Binary.toNatBits y % 2 ^ 63) =
      inGen m (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) := by
    unfold magIN64; split_ifs <;> first | rfl | (exfalso; omega)
  rw [hm]
  have hE := inGen_enclX m hy hx hy0 hx0
  have hF0 : 0 < a2F (val y) (val x) := by
    have hq : 0 < |val y| / |val x| := div_pos (abs_pos.2 hy0) (abs_pos.2 hx0)
    have h0 := Real.arctan_pos.2 hq
    have h1 := Real.arctan_lt_pi_div_two (|val y| / |val x|)
    have hp := Real.pi_pos
    unfold a2F; split_ifs <;> linarith
  rw [atan2R_sgn64 hy hy0 hx0]
  split_ifs with hs
  · rw [one_mul]; exact hE
  · rw [neg_one_mul]
    obtain ⟨wl, wh⟩ := ends_words hE hF0
    rw [a2Neg_eq wl wh]
    refine enclX_neg64 wl wh ?_ hF0
    rwa [show ∀ z : Binary64, d64 (ExecFloat.Binary.toNatBits z) = z from
      fun z => ExecFloat.Binary.ofNatBits_toNatBits z,
      show ∀ z : Binary64, d64 (ExecFloat.Binary.toNatBits z) = z from
      fun z => ExecFloat.Binary.ofNatBits_toNatBits z]

end Mathri.Atan2.F64.AnyMode
