/-
The slow path of `mathri_atan2pi_in` without FMA in every rounding mode
(`Mathri.Atanpi.F64.AnyMode.NoFma.inSlowIR`): the program of the round-to-nearest `atan2pi_in` with
the integer accurate paths only. Its roundings are products by powers of two that are exact.
-/
module

public import Mathri.Atanpi.F64.IN.Atan2Gen
public import Mathri.Atan2.F64.AnyMode.NoFma.InSlow
import all Mathri.Atanpi.F64.IN.Atan2Shell
import all Mathri.Atanpi.F64.IN.Atan2GenSpec
import Mathri.Atanpi.F64.IN.Atan2Spec
import Mathri.Atanpi.F64.IN.Atan2TailSpec
import Mathri.Atanpi.F64.CR.Atan2TailSpec
import Mathri.Atanpi.F64.IN.Atan2TinySpec
import Mathri.F64.EndsX
import Mathri.F64.Special
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.ModeZiv
import Mathri.F64.Mode
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma

open Mathri.IR Mathri.Atanpi Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Atan (a64Pool wPI2h wPIh)
open Mathri.Atanpi (a2pT_bounds)
open Mathri.Atan2 (a2GenK a2GenK_map a2Norm a2NormIR wSc wScT Tail64Ctx Tiny64Ctx a2PairIR a2CodeIR
  a2WordF a2AccM a2F a2F_nonneg a2G)
open Mathri.Atan2.F64.AnyMode (scale_eq pos_eq)
open Mathri.Atanpi.F64.IN.Atan2Gen (accW tinyW)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The tiny branch -/

/-- `a2pTinyInAcc` with its `a·2^64` in the mode. -/
def inTnF (m : Mode) (a b : Binary64) : Binary64 × Binary64 :=
  let sub := decide ((bits64 a).toNat < (0x0010000000000000#64).toNat)
  let w := a2WordF a64Pool tinyW (bits64 (if sub then ExecFloat.Binary.mul a (d64 w2p64) m else a))
    (bits64 b) (if sub then 1#64 else 0#64)
  (ofW64 (decLo64 w), ofW64 (decHi64 w))

/-- The tiny branch: the accurate path alone. -/
def inTnIR {Γ : List Ty} : Exp (Tiny64Ctx Γ) (.tup [.f64, .f64]) :=
  .note (.rem "No fast path here: the accurate (integer) path in every case.") <|
    a2pTinyInAccIR tinyW (.succ (.succ (.succ .zero))) (.succ (.succ .zero))

private theorem tinyW_noRnd : tinyW.noRnd = true := by
  unfold tinyW a2tWIR
  exact Lin.compile_noRnd _ (fun _ _ h => h) _ _ _

private theorem inTnIR_evalM (m : Mode) {Γ : List Ty} (a b : Binary64) (ρ : Env Γ) :
    (inTnIR (Γ := Γ)).evalM m a64Pool
        (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) =
      ((inTnF m a b).1, (inTnF m a b).2, ()) := by
  have w : ∀ (ρ' : Env [.u64, .u64, .u64]), tinyW.evalM m a64Pool ρ' = tinyW.evalP a64Pool ρ' :=
    fun ρ' => Exp.evalM_of_noRnd m _ _ tinyW_noRnd ρ'
  simp only [inTnIR, a2pTinyInAccIR, a2pTinyInBodyIR, a2PairIR, Exp.evalM, Env.get, Env.pushT,
    List.reverseAux, w, decide_eq_true_eq]
  simp only [inTnF, decLo64, decHi64, ofW64, a2WordF, bits64, d64, decide_eq_true_eq]

private theorem inTnF_eq (m : Mode) {a b : Binary64} (fa : Fin64 a) (ha : 0 < val a) :
    inTnF m a b = a2pTinyInAcc (a2WordF a64Pool tinyW) a b := by
  have e : decide ((bits64 a).toNat < (0x0010000000000000#64).toNat) = true →
      ExecFloat.Binary.mul a (d64 w2p64) m = a * d64 w2p64 := by
    intro h
    rw [decide_eq_true_eq, show (0x0010000000000000#64).toNat = 2 ^ 52 by decide, sp64_bits] at h
    obtain ⟨fs, vs⟩ : Fin64 (d64 w2p64) ∧ val (d64 w2p64) = 2 ^ (64 : ℤ) := by
      have h := of_decodes (w := w2p64) (q := 2 ^ 64) (by decide +kernel)
      exact ⟨h.1, h.2.trans (by norm_num)⟩
    have av : val a ≤ 1 := by
      obtain ⟨-, s1, -, -⟩ := val_word_sign a fa
      have s : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by omega
      rw [val_eq_wordVal fa s]
      refine (wordVal_le h.le).trans ?_
      unfold wordVal wordAbs; norm_num
    have grid : OnGrid (val a * val (d64 w2p64)) := by
      obtain ⟨k, j, ea, hk, hj⟩ := onGrid_val fa
      have := onGrid_of_int k (j + 64) hk (by omega)
      rwa [zpow_add₀ (by norm_num), ← mul_assoc, ← ea, ← vs] at this
    have size : |val a * val (d64 w2p64)| ≤ 2 ^ (1023 : ℤ) := by
      rw [vs, abs_of_pos (mul_pos ha (two_zpow_pos _))]
      refine (mul_le_mul_of_nonneg_right av (two_zpow_pos _).le).trans ?_
      rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨g1, u1⟩ := mulM_exact m fa fs size grid
    obtain ⟨g2, u2⟩ := mulM_exact .nearest fa fs size grid
    have r : a * d64 w2p64 = ExecFloat.Binary.mul a (d64 w2p64) .nearest := rfl
    rw [r]
    exact pos_eq g1 g2 (by rw [u1]; exact mul_pos ha (vs ▸ two_zpow_pos _)) (by rw [u1, u2])
  unfold inTnF a2pTinyInAcc a2pTinyW
  dsimp only
  cases h : decide ((bits64 a).toNat < (0x0010000000000000#64).toNat)
  · rfl
  · rw [e h]

/-! ## The tail -/

/-- The accurate path's answer. -/
noncomputable def inAcc : Binary64 → Binary64 → Bool → Bool → Binary64 :=
  a2AccM (a2WordF a64Pool accW)

/-- The ends of the accurate path. -/
noncomputable def inTailF (A B : Binary64) (xpos inv : Bool) : Binary64 × Binary64 :=
  endsSF (inAcc A B xpos inv)
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (inAcc A B xpos inv)))

/-- The tail by the accurate path alone. -/
def inTailIR {Γ : List Ty} : Exp (Tail64Ctx Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["lo", "hi"]) (Mathri.Atan.arcEndsIR (Mathri.Log2.withBitsIR
    (.note (.rem "No fast path here: the accurate (truncated) path in every case.") <|
    .call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"]) "atan2pi_in_accurate" .cold
      (.ofBits64 accW)
      (.tcons (a2CodeIR (v# 2) (v# 3))
        (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 0)) .tnil))))))
    (a2PairIR (v# 1) (v# 0))

private theorem accW_noRnd : accW.noRnd = true := by
  unfold accW a2pAccInWIR
  exact Lin.compile_noRnd _ (fun _ _ h => h) _ _ _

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
    simp [accW_noRnd]
    rfl
  rw [e]
  unfold inTailIR
  have h : (Mathri.Atan.arcEndsIR (Γ := Tail64Ctx Γ) (Mathri.Log2.withBitsIR
      (.note (.rem "No fast path here: the accurate (truncated) path in every case.") <|
      .call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"]) "atan2pi_in_accurate" .cold
        (.ofBits64 accW)
        (.tcons (a2CodeIR (v# 2) (v# 3))
          (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 0)) .tnil)))))).evalP a64Pool
        (.cons a (.cons b (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      ((inTailF a b xp iv).1, (inTailF a b xp iv).2, ()) := by
    refine Mathri.Atan.arcEndsIR_eval _ _ ?_
    refine (Mathri.Log2.withBitsIR_eval _ _).trans ?_
    cases xp <;> cases iv <;> rfl
  simp only [Exp.evalP, a2PairIR, h]
  rfl

/-! ## The general case and the whole slow path -/

/-- The general case of the slow path. -/
noncomputable def inGen (m : Mode) : BitVec 64 → BitVec 64 → BitVec 64 → Binary64 × Binary64 :=
  a2pGenIn (inTnF m) inTailF

/-- The slow path's model. -/
noncomputable def inSlowF (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  atan2pGIn (inGen m) y x

/-- `atan2pi_in` without a rounded operation that matters, on `[x, y]`. -/
def inSlowIR : Exp [.f64, .f64] (.tup [.f64, .f64]) := atan2pInIR (a2pGenInIR inTnIR inTailIR)

private abbrev tp (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

private theorem inGen_evalM (m : Mode) {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ)
    (x0 : 1 ≤ ax.toNat) (y0 : 1 ≤ ay.toNat) :
    (a2pGenInIR inTnIR inTailIR).evalM m a64Pool (.cons ux (.cons ax (.cons ay ρ))) =
      tp (inGen m ux ax ay) := by
  unfold inGen a2pGenIn
  by_cases he : ax = ay
  · simp only [a2pGenInIR, a2pDupIR, a2PairIR, Exp.evalM, Env.get, he, decide_true, ite_true,
      decide_eq_true_eq]
    split_ifs <;> rfl
  rw [ite_eq_right he]
  refine Eq.trans ?_ (a2GenK_map (fun g => tp (g (a2pXp ux))) a2pClampIn
    (fun a b _ => inTnF m a b) (fun A B xp iv _ => inTailF A B xp iv) ux ax ay).symm
  have wsct : (BitVec.ofNat 64 wScT).toNat = wScT := by
    rw [BitVec.toNat_ofNat]; unfold wScT; norm_num
  simp only [a2pGenInIR, a2NormIR, a2PairIR, Exp.evalM, Env.get, inTnIR_evalM,
    inTailIR_evalM, he, decide_false, Bool.false_eq_true, ite_false, a2GenK, a2pClampIn_pi2,
    a2pClampIn_pi, decide_eq_true_eq]
  by_cases hx : ux.toNat < (0x8000000000000000#64).toNat
  all_goals
    simp only [hx, decide_true, decide_false, ite_true, ite_false]
    by_cases inv : ax.toNat < ay.toNat
    · simp only [inv, ↓reduceIte]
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
      g.evalM m a64Pool (.cons ux (.cons ax (.cons ay ρ))) = tp (gF ux ax ay))
    (ax ay ux : BitVec 64) {Γ : List Ty} (ρ : Env Γ) :
    (a2pMagInIR g).evalM m a64Pool (.cons ax (.cons ay (.cons ux ρ))) =
      (a2pMag (fun u a b => (gF u a b).1) ux ax ay, a2pMag (fun u a b => (gF u a b).2) ux ax ay, ()) := by
  have gen : ¬ ax.toNat < (1#64).toNat → ¬ ay.toNat < (1#64).toNat →
      (g (Γ' := .u64 :: .u64 :: .u64 :: Γ)).evalM m a64Pool (.cons ux (.cons ax (.cons ay
        (.cons ax (.cons ay (.cons ux ρ)))))) = tp (gF ux ax ay) := fun h h' =>
    hg _ _ _ _ (Nat.le_of_not_lt h) (Nat.le_of_not_lt h')
  simp only [a2pMagInIR, a2pDupIR, a2PairIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold a2pMag
  split_ifs
  all_goals first
    | exact gen (by assumption) (by assumption)
    | rfl

theorem inSlow_evalM (m : Mode) (y x : Binary64) :
    inSlowIR.evalM m a64Pool (.cons x (.cons y .nil)) =
      ((inSlowF m y x).1, (inSlowF m y x).2, ()) := by
  show _ = tp (inSlowF m y x)
  simp only [inSlowIR, atan2pInIR, a2PairIR, Exp.evalM, Env.pushT, List.reverseAux, Env.get,
    inMag_evalM m (a2pGenInIR inTnIR inTailIR) (inGen m) (fun ux ax ay ρ h h' =>
      inGen_evalM m ux ax ay ρ h h'), decide_eq_true_eq]
  unfold inSlowF atan2pGIn atan2pG
  simp only [a2pXp, decide_eq_true_eq]
  split_ifs <;> rfl

/-! ## The slow path encloses -/

/-- Strict ends around `a2F/π`, on finite nonzero `y`, `x`. -/
private theorem inGen_enclX (m : Mode) {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x)
    (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    EnclX (inGen m (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)).1
      (inGen m (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)).2 (a2F (val y) (val x) / Real.pi) := by
  have hI := Mathri.Atan2.F64.CR.AccData.inst
  have hL := Mathri.Atan2.F64.CR.Inst.lin
  have hiff := absW_eq_iff hy hx hy0 hx0
  unfold inGen a2pGenIn
  by_cases he : (bits64 x &&& 0x7fffffffffffffff#64) = (bits64 y &&& 0x7fffffffffffffff#64)
  · rw [ite_eq_left he]
    exact a2pEq_enclX hx hx0 (hiff.1 he)
  rw [ite_eq_right he]
  have hne : |val y| ≠ |val x| := fun h => he (hiff.2 h)
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, hxp, hQm, hF, hout⟩ :=
    Mathri.Atan2.a2Gen_cases a2pClampIn (fun a b (_ : Bool) => inTnF m a b)
      (fun A B xp iv (_ : Bool) => inTailF A B xp iv) hy hx hy0 hx0
  have hX : a2pXp (bits64 x) = xpos := Bool.eq_iff_iff.2 ((a2pXp_iff hx hx0).trans hxp.symm)
  rw [hX]
  rw [hF]
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 < val a / val b := div_pos ha hb
  rcases hout with ⟨rfl, rfl, hQ, hb967, hr⟩ | ⟨himp, hQ, hr⟩ |
      ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
  · rw [hr]
    have eG : a2G true false (Real.arctan (val a / val b)) = Real.arctan (val a / val b) := by
      simp [a2G]
    rw [eG]
    show EnclX (inTnF m a b).1 (inTnF m a b).2 _
    rw [inTnF_eq m fa ha]
    refine a2pTinyInAcc_enclX a64Pool hI hL fa fb ha hb967 hQ fun z fz => ?_
    have hx0' : 0 < val x := hxp.1 rfl
    have hlt : |val y| < |val x| := by
      have h2 : a2F (val y) (val x) = Real.arctan (|val y| / |val x|) := by
        unfold a2F; rw [ite_eq_left hx0']
      rw [h2, eG] at hF
      have h3 := Real.arctan_injective hF
      have h4 : |val y| / |val x| < 1 := by
        rw [h3]; exact lt_of_le_of_lt hQ (by norm_num)
      rwa [div_lt_one (abs_pos.2 hx0)] at h4
    have hT := tmdIn_P hy hx hy0 hx0 hne (.inr ⟨hx0', hlt⟩) z fz
    rw [hF, eG] at hT
    have hA0 : 0 ≤ Real.arctan (val a / val b) / Real.pi :=
      div_nonneg (Real.arctan_nonneg.2 hQ0.le) Real.pi_pos.le
    rwa [abs_of_nonneg hA0]
  · rw [hr]
    exact a2pClampIn_enclX xpos inv himp (Real.arctan_pos.2 hQ0)
      ((Real.arctan_le_self hQ0.le).trans hQ)
  · rw [hr]
    dsimp only
    rw [← hq]
    have hG0 : 0 ≤ a2G xpos inv (Real.arctan (val A / val B)) / Real.pi := by
      rw [hq, ← hF]; exact div_nonneg (a2F_nonneg _ _) Real.pi_pos.le
    have hax : ∀ z : Binary64, Fin64 z →
        |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224 <
          |val z - a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| := fun z fz => by
      have hT := tmdIn_P hy hx hy0 hx0 hne (.inl (by rw [← hQm, ← hq]; exact hQ.le)) z fz
      rw [hF, ← hq] at hT
      rwa [abs_of_nonneg hG0]
    have h := a2pAccInM_encl hI hL fA fB hB1 hAB hQ.le xpos inv hax
    unfold inTailF inAcc accW
    refine enclX_of_ne h (fun z fz e => ?_) ?_
    · have h' := hax z fz
      rw [e, sub_self, abs_zero] at h'
      have : 0 ≤ |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224 := by positivity
      linarith only [h', this]
    · obtain ⟨hT0, -⟩ := a2pT_bounds hQ.le ((div_le_one (lt_of_lt_of_le (by norm_num) hB1)).2 hAB)
        xpos inv
      have hp4 := Real.pi_lt_d2
      have hY0 : 1 / 2 ^ 61 ≤ a2G xpos inv (Real.arctan (val A / val B)) / Real.pi := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 1 / 2 ^ 61 * Real.pi ≤ 1 / 2 ^ 61 * 3.15 :=
          mul_le_mul_of_nonneg_left hp4.le (by positivity)
        have h2 : (1 / 2 ^ 61 * 3.15 : ℝ) ≤ 1 / 2 ^ 59 := by norm_num
        linarith only [hT0, h1, h2]
      rw [abs_of_nonneg hG0]
      exact le_trans (by norm_num) hY0

/-- **The slow path keeps the promise of `atan2pi_in`.** -/
theorem inSlow_spec (m : Mode) : Atan2piSpec64In (inSlowF m) :=
  atan2pGIn_spec _ fun _ _ hy hx hy0 hx0 => inGen_enclX m hy hx hy0 hx0

end Mathri.Atanpi.F64.AnyMode.NoFma
