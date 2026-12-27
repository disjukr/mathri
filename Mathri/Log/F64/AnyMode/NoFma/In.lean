/-
The interval version without FMA of every rounding mode of the binary64 `log`, `log2` and `log10`
(`Mathri.Log.lnaInFn`, `lnaInFn_spec`).
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Fns
public import Mathri.F64.ModeEnds
public import Mathri.F64.InShellM
public import Mathri.Log2.F64.Fn
public import Mathri.Log10.F64.Pow
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.F64.Interval
import Mathri.F64.EndsZ
import Mathri.F64.MagExact
import Mathri.F64.Scale
import Mathri.Log2.F64.IN.Spec
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.EndsX
import Mathri.Log.F64.CR.FastSpec
import Mathri.IR.LinMode
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log.LFN Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The ends from a width -/

/-- The two ends around the value close to `h + l`, `w` the width, or those of the slow path. -/
def endsW (m : Mode) (w h l : Binary64) (slow : Binary64 × Binary64) : Binary64 × Binary64 :=
  if endsOKDD m w h l then
    endsSF (lbDD m w h l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m (lbDD m w h l) h l)))
  else slow

set_option maxRecDepth 8000 in
/-- **Where the test passes**, the ends are those of the interval version. -/
theorem endsW_ok (m : Mode) {w h l : Binary64} {Y M : ℝ} (E : LNAEnd h l w Y M)
    (hc : endsOKDD m w h l) : EndsOK (lbDD m w h l) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (errDD m (lbDD m w h l) h l))) Y := by
  obtain ⟨hc1, hc2⟩ := hc
  have M0 := E.hM0
  have hh := E.hh
  have e0 := E.e0
  have bl := E.hl
  have hH := E.hH
  have bw : |val w| ≤ 1 := by rw [abs_of_nonneg e0]; exact E.e1
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 13 → |z| ≤ 2 ^ (1023 : ℤ) := lna_big
  have tH : (2 : ℝ) ^ 11 = 2048 := by norm_num
  rw [tH] at hH
  obtain ⟨fa, va⟩ := subM_spec m E.fl E.fe (big ((abs_sub _ _).trans (by linarith only [bl, bw])))
  obtain ⟨fb, vb⟩ := addM_spec m E.fl E.fe (big ((abs_add_le _ _).trans (by linarith only [bl, bw])))
  have ra : RndM (val (ExecFloat.Binary.sub l w m)) (val l - val w) := by rw [va]; exact lcr_rnd m _
  have hhs : 1 / 2 ^ 61 ≤ |val h| := by linarith only [hh, M0]
  have ba : |val (ExecFloat.Binary.sub l w m)| ≤ |val h| / 3 := by
    have := (ra.abs_le (X := |val h| / 4 + |val h| / 2 ^ 40) (by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg e0]; linarith only [E.hlh, E.hew])).2
    linarith only [this, hhs]
  set a := ExecFloat.Binary.sub l w m with had
  obtain ⟨f1, v1⟩ := addM_spec m E.fh fa (big ((abs_add_le _ _).trans (by
    linarith only [ba, hH])))
  -- `lb` is the rounding of `Y`
  have hT : lcrTest m h l w = lbDD m w h l := by
    unfold zivEq lbDD ubDD at hc1
    unfold lcrTest lbDD
    exact ite_eq_left hc1
  have fy : Fin64 (lbDD m w h l) := f1
  have vy : val (lbDD m w h l) = Model.roundAt fmt Y m := by
    rcases lcrTest_spec m E.fh E.fl E.fe le_rfl E.e0 E.e1 E.hl E.hH E.hm E.hY1 E.hY2 with h0 | h0
    · rw [hT] at h0
      rw [h0] at fy
      exact absurd fy (nan_not_fin (by decide +kernel))
    · rw [hT] at h0
      have g9 : OnGrid ((2 : ℝ) ^ (900 : ℤ)) :=
        by simpa using onGrid_of_int_le 1 900 (by norm_num) (by norm_num)
      have hr : |Model.roundAt fmt Y m| ≤ maxR := by
        have h9 := abs_le.1 E.hY2
        have u1 := Model.roundAt_mono fmt h9.2 m
        have u2 := Model.roundAt_mono fmt h9.1 m
        rw [roundAtM_of_onGrid m g9] at u1
        rw [roundAtM_of_onGrid m (onGrid_neg g9)] at u2
        refine (abs_le.2 ⟨u2, u1⟩).trans ?_
        rw [maxR, posMax_eq]; norm_num
      unfold IsRound at h0
      rw [ite_eq_left hr] at h0
      exact h0.2.1
  set y := lbDD m w h l with hyd
  have hyv : val y = Model.roundAt fmt (val h + val a) m := v1
  have by1 : |val y - val h| ≤ |val h| / 2 := by
    have h2 : RndM (val y) (val h + val a) := by rw [hyv]; exact lcr_rnd m _
    have h3 : |val h + val a| ≤ 4 / 3 * |val h| :=
      (abs_add_le _ _).trans (by linarith only [ba])
    have d := (h2.abs_le h3).1
    have h4 := abs_sub_le (val y) (val h + val a) (val h)
    rw [add_sub_cancel_left] at h4
    linarith only [d, h4, ba, hhs]
  have gy : OnGrid (val h - val y) := by
    rw [hyv]
    refine f2s_first_onGrid m (onGrid_val E.fh) (onGrid_val fa) (by linarith only [ba, abs_nonneg (val h)]) ?_
    exact le_trans (by
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-939 : ℤ) * 2 ^ (-61 : ℤ) by
        rw [← zpow_add₀ (by norm_num)]; norm_num]
      exact (mul_le_of_le_one_left (two_zpow_pos _).le
        (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))).trans (by norm_num)) hhs
  obtain ⟨fs, vs⟩ := subM_exact m E.fh fy (big (by
    rw [abs_sub_comm]; linarith only [by1, hH])) gy
  have hV : |val h - val y + val l| ≤ 4096 := by
    have := abs_add_le (val h - val y) (val l)
    rw [abs_sub_comm (val h)] at this
    linarith only [this, by1, bl, hH]
  obtain ⟨fd, vd⟩ := addM_spec m fs E.fl (big (by rw [vs]; linarith only [hV]))
  rw [vs] at vd
  change Fin64 (errDD m y h l) at fd
  change val (errDD m y h l) = _ at vd
  set d := errDD m y h l
  rw [word64_abs_toNat, word64_abs_toNat] at hc2
  have hwd : |val w| < |val d| := abs_lt_of_mag E.fe fd hc2
  set D := val h - val y + val l with hD
  have hDv : |val h + val l - Y| < |D| := by
    have ed : RndM (val d) D := by rw [vd]; exact lcr_rnd m _
    have a1 := (ed.abs_le (le_refl |D|)).1
    have a2 := abs_sub_abs_le_abs_sub (val d) D
    rw [abs_of_nonneg e0] at hwd
    have hm := E.hm
    have l0 := abs_nonneg (val l)
    have δ0 := abs_nonneg (val h + val l - Y)
    by_contra hn
    rw [not_lt] at hn
    linarith only [hwd, a1, a2, hm, hn, l0, δ0, e0]
  have hd0 : val d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hwd; exact absurd hwd (not_lt.2 (abs_nonneg _))
  have hvD : |Y - val y - D| < |D| := by
    refine lt_of_le_of_lt (le_of_eq ?_) hDv
    rw [show Y - val y - D = -(val h + val l - Y) by rw [hD]; ring, abs_neg]
  have hpos : 0 < val d → 0 < Y - val y := fun hp => by
    have hDp : 0 < D := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_pos hDp] at hvD
    linarith only [(abs_lt.1 hvD).1]
  have hneg : val d < 0 → Y - val y < 0 := fun hp => by
    have hDn : D < 0 := by
      by_contra hn
      have := Model.roundAt_mono fmt (not_lt.1 hn) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_neg hDn] at hvD
    linarith only [(abs_lt.1 hvD).2]
  have hne : Y ≠ val y := fun h0 => by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have := hneg h; linarith only [this, h0]
    · have := hpos h; linarith only [this, h0]
  have hY0 : (0 : ℝ) < |Y| := (two_zpow_pos _).trans_le E.hY1
  refine ⟨fy, fun h0 => ?_, fun z fz => ⟨fun hz => ?_, fun hz => ?_⟩, signW_of_val fd hd0 hpos hneg,
    fun z fz hz => hne ?_⟩
  · rw [h0, zero_sub, abs_neg] at by1; linarith only [by1, hhs]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vy] at this
    linarith only [this, hz]
  · by_contra hn
    have := Model.roundAt_mono fmt (not_le.1 hn).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vy] at this
    linarith only [this, hz]
  · rw [vy, ← hz, roundAtM_of_onGrid m (onGrid_val fz)]

theorem endsW_enclX (m : Mode) {w h l : Binary64} {Y M : ℝ} (E : LNAEnd h l w Y M)
    {slow : Binary64 × Binary64} (hs : ¬ endsOKDD m w h l → EnclX slow.1 slow.2 Y) :
    EnclX (endsW m w h l slow).1 (endsW m w h l slow).2 Y := by
  unfold endsW
  split_ifs with hc
  · exact enclX_ends (endsW_ok m E hc)
  · exact hs hc

theorem lna_eq_of_val {x w : Binary64} (h : val x = val w) (h0 : val w ≠ 0) : x = w := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel w) h (fun h' => h0 (h.symm.trans h'))
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits w]
  change ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
  rw [this]; rfl

/-! ## The programs -/

private theorem endsSIR_free {Γ : List Ty} : (endsSIR (Γ := Γ)).noRnd = true := rfl

theorem endsWIR_evalM (m : Mode) {Γ : List Ty}
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]))
    (w l h : Binary64) (ρ : Env Γ) (s : Binary64 × Binary64)
    (hs : ∀ d ub lb : Binary64, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h ρ)))))) = (s.1, s.2, ())) :
    (endsWIR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons l (.cons h ρ))) =
      ((endsW m w h l s).1, (endsW m w h l s).2, ()) := by
  simp only [endsWIR, Exp.evalM, Env.get, hs, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ endsSIR_free,
    endsSIR_eval]
  unfold endsW endsOKDD zivEq lbDD ubDD errDD
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h
      (ExecFloat.Binary.sub l w m) m)) = BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add h (ExecFloat.Binary.add l w m) m))
  · simp only [h1, true_and, ite_true]
    split_ifs <;> rfl
  · simp only [h1, false_and, ite_false, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

/-- The main path in the mode `m`. -/
noncomputable def lnaInCore (m : Mode) (e : Bool) (P : LFWords) (N : LFWordsN)
    (accF : BitVec 64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  endsW m (lnaE m P (lnaV m P x) (lnaH m e P N x)) (lnaH m e P N x) (lnaL m e P N x)
    (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))

/-- `k - c` for the exponent field `k` of `y`, in the mode `m`, twice. -/
noncomputable def lnaPow (m : Mode) (y : Binary64) (c : Nat) : Binary64 × Binary64 :=
  (ExecFloat.Binary.sub (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 52)) (d64 c) m,
    ExecFloat.Binary.sub (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 52)) (d64 c) m)

/-- The word of `y` has a zero mantissa. -/
def LnaPow2 (y : Binary64) : Prop :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x000fffffffffffff#64 = 0#64

instance (y : Binary64) : Decidable (LnaPow2 y) := by unfold LnaPow2; infer_instance

/-- The table of `log10_in` hits `x`. -/
def LnaHit (x : Binary64) : Prop :=
  Mathri.Log10.lgPowT.getD (Mathri.Log10.lgPowI (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0 =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

instance (x : Binary64) : Decidable (LnaHit x) := by unfold LnaHit; infer_instance

/-- The exact results, else `body`. -/
noncomputable def lnaExact (m : Mode) (p2 p10 : Bool) (x : Binary64) (body : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  if p10 = true then
    if LnaHit x then
      (ExecFloat.Binary.ofNatBits (Mathri.Log10.lgPowK.getD (Mathri.Log10.lgPowI
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat,
        ExecFloat.Binary.ofNatBits (Mathri.Log10.lgPowK.getD (Mathri.Log10.lgPowI
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) 0).toNat)
    else body
  else if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 then (d64 0, d64 0)
  else if p2 = true ∧ LnaPow2 x then lnaPow m x 0x408ff80000000000
  else body

/-- The ends on a subnormal `x`, `xp = x·2^52`. -/
noncomputable def lnaInSub (m : Mode) (p2 : Bool) (accF : BitVec 64 → Binary64) (xp : Binary64) :
    Binary64 × Binary64 :=
  if p2 = true ∧ LnaPow2 xp then lnaPow m xp 0x4090cc0000000000
  else truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xp) ||| 0x8000000000000000#64))

/-- `lnaInFn` in the mode `m`. -/
noncomputable def lnaInF (m : Mode) (e p2 p10 : Bool) (P : LFWords) (N : LFWordsN)
    (accF : BitVec 64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if LnaNorm x then lnaExact m p2 p10 x (lnaInCore m e P N accF x)
  else if LnaSub x then lnaInSub m p2 accF (ExecFloat.Binary.mul x (d64 w2p52) m)
  else (l64Shell id x, l64Shell id x)

/-! ## The correctness -/

/-- What the interval version needs of its accurate path and its exact cases, for the logarithm to base
`b` with `L = log b`. -/
structure LnaAcc (p2 p10 : Bool) (L : ℝ) (accF : BitVec 64 → Binary64) : Prop where
  h2 : p2 = true → L = Real.log 2
  h10 : p10 = true → L = Real.log 10
  norm : ∀ x : Binary64, Fin64 x → 2 ^ (-1022 : ℤ) ≤ val x → val x ≠ 1 → (p2 = true → ¬ LnaPow2 x) →
    (p10 = true → ¬ LnaHit x) → EnclX (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
      (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2 (Real.log (val x) / L)
  sub : ∀ x : Binary64, LnaSub x → (p2 = true → ¬ LnaPow2 (x * d64 w2p52)) →
    EnclX (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 w2p52)) |||
        0x8000000000000000#64))).1
      (truncEnds (accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 w2p52)) |||
        0x8000000000000000#64))).2 (Real.log (val x) / L)

private theorem lna_enclX_exact {f : Binary64} {v : ℝ} (hf : Fin64 f) (h : val f = v) :
    EnclX f f v := h ▸ enclX_self hf

/-- `mul x 2^52` of a subnormal `x` is that of round-to-nearest. -/
private theorem lna_xp_eq (m : Mode) {x : Binary64} (hs : LnaSub x) :
    ExecFloat.Binary.mul x (d64 w2p52) m = x * d64 w2p52 := by
  rw [lna_sub_iff] at hs
  obtain ⟨f, v, l, -⟩ := lna_xp m hs
  obtain ⟨f', v', -, -⟩ := lna_xp .nearest hs
  have e : ExecFloat.Binary.mul x (d64 w2p52) (.nearest : Mode) = x * d64 w2p52 := rfl
  rw [e] at f' v'
  refine lna_eq_of_val (by rw [v, v']) ?_
  rw [v', ← v]
  exact (lt_of_lt_of_le (two_zpow_pos _) l).ne'

set_option maxRecDepth 8000 in
/-- **The enclosure** on every finite positive `x`, in any mode. -/
theorem lnaInF_pos (m : Mode) {e p2 p10 : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ}
    (hP : LFAllN P N L) (he : e = true → L = 1) {B φ cE p0 p1 p2' p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2' p3 p4 p5) (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true)
    {accF : BitVec 64 → Binary64} (A : LnaAcc p2 p10 L accF) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) :
    EnclX (lnaInF m e p2 p10 P N accF x).1 (lnaInF m e p2 p10 P N accF x).2 (Real.log (val x) / L) := by
  have hr : 1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
    have := (l64Test _ (toNatBits_lt64 x)).1 ((l64Test _ (toNatBits_lt64 x)).2 (word_pos64 hx hpos))
    exact this
  unfold lnaInF
  by_cases hn : LnaNorm x
  · rw [ite_eq_left hn]
    obtain ⟨-, hN⟩ := lq64_cond hn
    have core : val x ≠ 1 → (p2 = true → ¬ LnaPow2 x) → (p10 = true → ¬ LnaHit x) →
        EnclX (lnaInCore m e P N accF x).1 (lnaInCore m e P N accF x).2 (Real.log (val x) / L) := by
      intro h1 h2 h10
      have E := (lna_end m hQ hcE (lna_front m hP he hx hN h1).1).1
      exact endsW_enclX m E fun _ => A.norm x hx hN h1 h2 h10
    have one : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64 → val x = 1 := by
      intro h
      have h3 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h3
      rw [Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h3
      obtain ⟨-, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h3]
      simpa using v
    unfold lnaExact
    by_cases h10 : p10 = true
    · rw [ite_eq_left h10]
      by_cases hh : LnaHit x
      · rw [ite_eq_left hh]
        obtain ⟨f, v⟩ := Mathri.Log10.lgPow_hit hx hpos hh
        exact lna_enclX_exact f (by rw [v, A.h10 h10]; rfl)
      · rw [ite_eq_right hh]
        have hp2 : p2 = true → ¬ LnaPow2 x := fun h2 => by
          have := (A.h2 h2).symm.trans (A.h10 h10)
          have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 10)
          linarith
        refine core (fun h1 => hh ?_) hp2 fun _ => hh
        have := lf_eq_one hx h1
        subst this
        unfold LnaHit
        decide +kernel
    · rw [ite_eq_right h10]
      by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x3ff0000000000000#64
      · rw [ite_eq_left h1, one h1, Real.log_one, zero_div]
        obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
        exact lna_enclX_exact f (by rw [v]; norm_num)
      rw [ite_eq_right h1]
      by_cases h2 : p2 = true ∧ LnaPow2 x
      · rw [ite_eq_left h2]
        obtain ⟨E, -, -, hv, f, v⟩ := lna_pow2 m hn h2.2 (c := 0x408ff80000000000) (C := 1023)
          (by decide +kernel) (by norm_num)
        refine lna_enclX_exact f ?_
        change val (ExecFloat.Binary.sub _ _ m) = _
        rw [v, A.h2 h2.1, hv, lna_logb2]; push_cast; ring
      · rw [ite_eq_right h2]
        exact core (lna_ne_one hx h1) (fun a b => h2 ⟨a, b⟩) fun a => absurd a h10
  · rw [ite_eq_right hn]
    have hs : LnaSub x := by
      rw [lna_sub_iff]; rw [lna_norm_iff] at hn; omega
    rw [ite_eq_left hs, lna_xp_eq m hs]
    unfold lnaInSub
    by_cases h2 : p2 = true ∧ LnaPow2 (x * d64 w2p52)
    · rw [ite_eq_left h2]
      have hs' := hs
      rw [lna_sub_iff] at hs'
      have hxp := lna_xp_eq m hs
      obtain ⟨-, v, l, u⟩ := lna_xp m hs'
      rw [hxp] at v l u
      have hnp : LnaNorm (x * d64 w2p52) := by
        have f : Fin64 (x * d64 w2p52) := hxp ▸ (lna_xp m hs').1
        rw [lna_norm_iff]
        obtain ⟨w1, w2, -⟩ := l64_word f l
        exact ⟨w1, by norm_num at w2 ⊢; exact w2⟩
      obtain ⟨E, -, -, hv, f, w⟩ := lna_pow2 m hnp h2.2 (c := 0x4090cc0000000000) (C := 1075)
        (by decide +kernel) (by norm_num)
      refine lna_enclX_exact f ?_
      have hx2 : val x = 2 ^ (E - 1075) := by
        have e : (2 : ℝ) ^ (E - 1023) = 2 ^ (E - 1075) * 2 ^ 52 := by
          rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
        rw [v, e] at hv
        exact mul_right_cancel₀ (by positivity) hv
      change val (ExecFloat.Binary.sub _ _ m) = _
      rw [w, A.h2 h2.1, hx2, lna_logb2]; push_cast; ring
    · rw [ite_eq_right h2]
      exact A.sub x hs fun a b => h2 ⟨a, b⟩

/-- **The special inputs**, for a program that is `log2`'s shell, twice, off the positive finite words. -/
theorem lna_endsIn {f : Binary64 → Binary64 × Binary64} (h : ∀ x : Binary64,
    ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      f x = (l64Shell id x, l64Shell id x)) : Log2SpecEnds64In f := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := l64InShell_ends fun x => (x, 0#64)
  have key : ∀ x : Binary64,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      f x = l64InShell (fun x => (x, 0#64)) x := fun x hr => by
    rw [h x hr]
    unfold l64InShell
    rw [ite_eq_right fun c => hr ((l64Test _ (toNatBits_lt64 x)).1 c)]
    rfl
  have np : ∀ x : Binary64, (Fin64 x → 0 < val x → False) → f x = l64InShell (fun x => (x, 0#64)) x :=
    fun x hx => key x fun hr => hx (lna_pos hr).1 (lna_pos hr).2
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [np x fun _ p => by linarith only [p, hx]]; exact s1 x fx hx
  · rw [np x fun _ p => by linarith only [p, hx]]; exact s2 x fx hx
  · rw [np x fun fx _ => nan_not_fin hx fx]; exact s3 x hx
  · rw [key inf64 (by
      rw [show ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 by decide +kernel]; omega)]
    exact s4
  · rw [key ninf64 (by
      rw [show ExecFloat.Binary.toNatBits ninf64 = 0xfff0000000000000 by decide +kernel]; omega)]
    exact s5

/-- **The promise** of the model, in any mode. -/
theorem lnaInF_spec (m : Mode) {e p2 p10 : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ}
    (hP : LFAllN P N L) (he : e = true → L = 1) {B φ cE p0 p1 p2' p3 p4 p5 : ℚ}
    (hQ : LFPoly P (lfG L) 0 B φ cE p0 p1 p2' p3 p4 p5) (hcE : decodes (lnaW P) (4 * cE / 2 ^ 53) = true)
    {accF : BitVec 64 → Binary64} (A : LnaAcc p2 p10 L accF) :
    (∀ x : Binary64, Fin64 x → 0 < val x →
      EnclX (lnaInF m e p2 p10 P N accF x).1 (lnaInF m e p2 p10 P N accF x).2 (Real.log (val x) / L)) ∧
      Log2SpecEnds64In (lnaInF m e p2 p10 P N accF) := by
  refine ⟨fun x hx hpos => lnaInF_pos m hP he hQ hcE A hx hpos, lna_endsIn fun x hr => ?_⟩
  unfold lnaInF
  rw [ite_eq_right fun hn => hr (by rw [lna_norm_iff] at hn; omega),
    ite_eq_right fun hs => hr (by rw [lna_sub_iff] at hs; omega)]

end Mathri.Log
