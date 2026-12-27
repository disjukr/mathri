/-
The end of the fast paths of the interval versions in the caller's mode (`Mathri.TryIn`) of the functions
built on the binary64 `exp` kernels without FMA: a double-double `s + l` close to `V` with a width `w`, the
two-ended rounding test of `Mathri.F64.endsDD` on it, and the ends around `k lb` for a scaling `k`. Where the
test fails both ends are NaN. Also the constant ends of the arguments beyond the fast paths.
-/
module

public import Mathri.F64.ModeEnds
public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ
public import Mathri.F64.Directed
public import Mathri.Expm1.F64.AnyMode.Ends
public import Mathri.IR.LinMode
import Mathri.Expm1.F64.AnyMode.NoFma.BaseTinyCR
import Mathri.Sinh.F64.IN.Big
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.MagExact
import Mathri.F64.ModeZiv
import Mathri.F64.Word
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The NaN of an undecided interval. -/
def nanB : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The ends around `k lb` from `s + l` with the width `w`, or NaN. -/
def endsW (m : Mode) (w s l : Binary64) (k : Binary64 → Binary64) : Binary64 × Binary64 :=
  if endsOKDD m w s l then
    endsSF (k (lbDD m w s l)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (errDD m (lbDD m w s l) s l)))
  else (nanB, nanB)

/-- `(NaN, NaN)`: the caller takes the accurate path. -/
def nanPIR {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word (0x7ff8000000000000#64)))
    (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)

/-- `endsW` on `[w, l, s, …]`, `k` on `[d, ub, lb, w, l, s, …]`. -/
def endsWIR {Γ : List Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Rounding test: lb and ub are s + l moved down and up by w, more than its error. If they \
      are equal, no double lies strictly between lb and the result, whatever the rounding mode. If also \
      d, what lb lacks of s + l, exceeds w, its sign tells on which side of lb the result lies. Else \
      return NaN (undecided).") <|
    .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
    (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)))
      (.let_ "c" k (.let_ "e" (.bits64 (v# 1)) endsSIR)) nanPIR)))

private theorem endsSIR_free {Γ : List Ty} : (endsSIR (Γ := Γ)).noRnd = true := rfl

theorem nanPIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    (nanPIR (Γ := Γ)).evalM m pool ρ = (nanB, nanB, ()) := rfl

theorem endsWIR_evalM (m : Mode) {Γ : List Ty}
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) (w l s : Binary64) (ρ : Env Γ)
    (K : Binary64 → Binary64)
    (hk : ∀ d ub lb : Binary64, k.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons s ρ)))))) = K lb) :
    (endsWIR k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons l (.cons s ρ))) =
      ((endsW m w s l K).1, (endsW m w s l K).2, ()) := by
  simp only [endsWIR, Exp.evalM, Env.get, hk, decide_eq_true_eq, Exp.evalM_of_noRnd m _ _ endsSIR_free,
    endsSIR_eval, nanPIR_evalM]
  unfold endsW endsOKDD zivEq lbDD ubDD errDD
  by_cases h1 : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add s
      (ExecFloat.Binary.sub l w m) m)) = BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add s (ExecFloat.Binary.add l w m) m))
  · simp only [h1, true_and, ite_true]
    split_ifs <;> rfl
  · simp only [h1, false_and, ite_false, show (0#64).toNat = 0 from rfl, Nat.not_lt_zero]

/-! ## The analysis -/

/-- `k` scales the rounding of `V` by `K`, and the result is the rounding of `V·K`. -/
def Scales (m : Mode) (V K : ℝ) (k : Binary64 → Binary64) : Prop :=
  ∀ lb : Binary64, Fin64 lb → val lb = Model.roundAt fmt V m →
    Fin64 (k lb) ∧ val (k lb) = val lb * K ∧ val lb * K = Model.roundAt fmt (V * K) m

theorem scales_id (m : Mode) (V : ℝ) : Scales m V 1 id := fun lb f v =>
  ⟨f, by rw [mul_one]; rfl, by rw [mul_one, mul_one, v]⟩

/-- **The ends enclose `V·K`** wherever they are not NaN. -/
theorem endsW_encl (m : Mode) {s l w : Binary64} {V δ v K : ℝ} {k : Binary64 → Binary64}
    (fs : Fin64 s) (fl : Fin64 l) (fw : Fin64 w) (hs1 : 1 / 2 ^ 900 ≤ |val s|)
    (hs2 : |val s| ≤ 2 ^ 600) (hl : |val l| ≤ |val s| / 4) (hw : |val w| ≤ 2 ^ 600)
    (hV : |val s + val l - V| ≤ δ) (hδs : δ ≤ |val s| / 8)
    (hδ : δ + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w) (hK : 0 < K) (hv : v = V * K)
    (hk : Scales m V K k) (hn : ¬ ExecFloat.Binary.isNaN (endsW m w s l k).1 = true) :
    EnclX (endsW m w s l k).1 (endsW m w s l k).2 v := by
  unfold endsW at hn ⊢
  split_ifs at hn ⊢ with hc
  swap
  · exact absurd (show ExecFloat.Binary.isNaN (nanB, nanB).1 = true by decide +kernel) hn
  obtain ⟨hc1, hc2⟩ := hc
  -- `lb` is the rounding of `V`
  have hzw : zwF m s l w id = lbDD m w s l := by
    have : zwF m s l w id = if zivEq m w s l then lbDD m w s l else altNaN64 := rfl
    rw [this, ite_eq_left hc1]
  have hsl : |val l| ≤ 2 ^ 600 := hl.trans (le_trans (by
    linarith only [abs_nonneg (val s)]) hs2)
  have hz := zwBig_spec m id fs fl fw hs2 hsl hw hV hδ
  rw [hzw] at hz
  have hlb : Fin64 (lbDD m w s l) ∧ val (lbDD m w s l) = Model.roundAt fmt V m := by
    rcases hz with h | ⟨y, e, fy, vy⟩
    · exfalso
      have hc1' := hc1
      unfold zivEq at hc1'
      rw [h] at hc1'
      have hub : ubDD m w s l = altNaN64 := by
        have h2 := congrArg BitVec.toNat hc1'
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
          Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h2
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (ubDD m w s l), ← h2,
          ExecFloat.Binary.ofNatBits_toNatBits]
      have hd : ExecFloat.Binary.isNaN (lbDD m w s l) = true := by rw [h]; decide +kernel
      have big : (2 : ℝ) ^ 603 ≤ 2 ^ (1023 : ℤ) := by
        rw [show (2 : ℝ) ^ 603 = 2 ^ (603 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hwl : |val l| + |val w| ≤ 2 ^ 601 := by
        rw [show (2 : ℝ) ^ 601 = 2 ^ 600 + 2 ^ 600 by ring]; exact add_le_add hsl hw
      obtain ⟨g1, e1⟩ := subM_err m fl fw ((abs_sub _ _).trans (hwl.trans (le_trans (by norm_num) big)))
      have ha : |val (ExecFloat.Binary.sub l w m)| ≤ 2 ^ 602 := by
        have h3 := abs_le_of_sub e1
        have h4 : |val l - val w| ≤ 2 ^ 601 := (abs_sub _ _).trans hwl
        have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
        have hη : 2 * η ≤ 1 := by unfold η; norm_num
        rw [h2u] at h3
        have h5 : (1 : ℝ) / 2 ^ 52 * |val l - val w| ≤ |val l - val w| :=
          mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
        have h6 : (1 : ℝ) ≤ 2 ^ 600 := one_le_pow₀ (by norm_num)
        have h7 : (2 : ℝ) ^ 602 = 2 ^ 601 + 2 ^ 601 := by ring
        have h8 : (2 : ℝ) ^ 601 = 2 ^ 600 + 2 ^ 600 := by ring
        linarith only [h3, h4, h5, hη, h6, h7, h8]
      obtain ⟨f2, -⟩ := addM_spec m fs g1 ((abs_add_le _ _).trans (by
        refine (add_le_add hs2 ha).trans (le_trans ?_ big)
        have h7 : (2 : ℝ) ^ 603 = 8 * 2 ^ 600 := by ring
        have h8 : (2 : ℝ) ^ 602 = 4 * 2 ^ 600 := by ring
        have h9 : (0 : ℝ) ≤ 2 ^ 600 := by positivity
        linarith only [h7, h8, h9]))
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel (lbDD m w s l)) hd
      exact Bool.false_ne_true (this.symm.trans f2)
    · have : lbDD m w s l = y := e
      rw [this]; exact ⟨fy, vy⟩
  obtain ⟨fy, vy⟩ := hlb
  obtain ⟨fc, vc, vr⟩ := hk _ fy vy
  -- `d` has the sign of `V - lb`
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hV
  have s0 : 0 < |val s| := lt_of_lt_of_le (by positivity) hs1
  have hyV : |val (lbDD m w s l) - V| ≤ |V| / 2 ^ 52 + 1 / 2 ^ 1000 := by
    have h1 := roundAtM_err m V
    have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    have hη : 2 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
    rw [vy]; rw [h2u, show (1 : ℝ) / 2 ^ 52 * |V| = |V| / 2 ^ 52 by ring] at h1
    linarith only [h1, hη]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ |val s| / 2 ^ 100 := by
    have := div_le_div_of_nonneg_right hs1 (by positivity : (0 : ℝ) ≤ 2 ^ 100)
    rwa [div_div, ← pow_add] at this
  have Vhi : |V| ≤ |val s| * (3 / 2) := by
    have h1 := abs_sub_abs_le_abs_sub V (val s + val l)
    rw [abs_sub_comm V] at h1
    have h2 := abs_add_le (val s) (val l)
    linarith only [h1, h2, hV, hδs, hl, s0]
  have Vlo : |val s| * (1 / 2) ≤ |V| := by
    have h1 := abs_sub_abs_le_abs_sub (val s + val l) V
    have h2 := abs_sub_abs_le_abs_sub (val s) (-val l)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, hV, hδs, hl, s0]
  have hys : |val (lbDD m w s l) - val s| ≤ |val s| * (45 / 100) := by
    have h1 := abs_sub_le (val (lbDD m w s l)) V (val s)
    have h2 := abs_sub_le V (val s + val l) (val s)
    rw [abs_sub_comm V (val s + val l), add_sub_cancel_left] at h2
    have h3 : |V| / 2 ^ 52 ≤ |val s| / 100 := by
      have := div_le_div_of_nonneg_right Vhi (by positivity : (0 : ℝ) ≤ 2 ^ 52)
      linarith only [this, s0]
    linarith only [h1, h2, h3, hyV, hV, hδs, hl, tiny, s0]
  have gs := onGrid_val fs
  have gy := onGrid_val fy
  have ge : OnGrid (val s - val (lbDD m w s l)) := by
    have key : ∀ a b : ℝ, OnGrid a → OnGrid b → 0 < a → |b - a| ≤ a * (45 / 100) → OnGrid (a - b) := by
      intro a b ga gb a0 h
      obtain ⟨h1, h2⟩ := abs_le.1 h
      have e := sterbenz ga gb (by linarith only [h1, a0]) (by linarith only [h2, a0])
      have this := onGrid_roundAt (a - b)
      rwa [e] at this
    rcases lt_or_gt_of_ne (abs_pos.1 s0) with h | h
    · have := key (-val s) (-val (lbDD m w s l)) (onGrid_neg gs) (onGrid_neg gy) (neg_pos.2 h) (by
        rw [show -val (lbDD m w s l) - -val s = -(val (lbDD m w s l) - val s) by ring, abs_neg,
          ← abs_of_neg h]; exact hys)
      have := onGrid_neg this
      rwa [show -(-val s - -val (lbDD m w s l)) = val s - val (lbDD m w s l) by ring] at this
    · exact key _ _ gs gy h (by have t := hys; rwa [abs_of_pos h] at t)
  have big : (2 : ℝ) ^ 603 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 603 = 2 ^ (603 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h600 : (2 : ℝ) ^ 600 * 4 ≤ 2 ^ (1023 : ℤ) := by
    refine le_trans ?_ big
    rw [show (2 : ℝ) ^ 603 = 2 ^ 600 * 8 by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  obtain ⟨fs', vs'⟩ := subM_exact m fs fy (by
    rw [abs_sub_comm]; refine hys.trans (le_trans ?_ h600)
    exact mul_le_mul hs2 (by norm_num) (by norm_num) (by positivity)) ge
  have hD : |val s - val (lbDD m w s l) + val l| ≤ |val s| := by
    have := abs_add_le (val s - val (lbDD m w s l)) (val l)
    rw [abs_sub_comm (val s)] at this
    linarith only [this, hys, hl, s0]
  have h1023 : |val s| ≤ 2 ^ (1023 : ℤ) := hs2.trans (le_trans (by
    exact le_mul_of_one_le_right (by positivity) (by norm_num)) h600)
  obtain ⟨fd, vd⟩ := addM_spec m fs' fl (by rw [vs']; exact hD.trans h1023)
  rw [vs'] at vd
  change Fin64 (errDD m (lbDD m w s l) s l) at fd
  change val (errDD m (lbDD m w s l) s l) = _ at vd
  set y := lbDD m w s l with hy
  set d := errDD m y s l with hdd
  rw [word64_abs_toNat, word64_abs_toNat] at hc2
  have hwd : |val w| < |val d| := abs_lt_of_mag fw fd hc2
  set D := val s - val y + val l with hD'
  have w0 : 0 ≤ val w := by
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
    have h3 := abs_nonneg (val l)
    by_contra hh
    linarith only [hδ, hδ0, h2, h3, not_le.1 hh]
  have hDδ : δ < |D| := by
    have ed := roundAtM_err m D
    have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
    have hη : 4 * η ≤ 1 / 2 ^ 1000 := by unfold η; norm_num
    rw [← vd, h2u] at ed
    have a1 := abs_le_of_sub ed
    rw [abs_of_nonneg w0] at hwd
    by_contra hh
    rw [not_lt] at hh
    have h3 := abs_nonneg (val l)
    have h4 : (0 : ℝ) ≤ |val l| / 2 ^ 52 := by positivity
    rw [add_div] at hδ
    linarith only [a1, hwd, hh, hδ, h4, hη, hδ0, w0]
  have hd0 : val d ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hwd; exact absurd hwd (not_lt.2 (abs_nonneg _))
  have hvD : |V - val y - D| < |D| := by
    refine lt_of_le_of_lt ?_ hDδ
    rw [show V - val y - D = -(val s + val l - V) by rw [hD']; ring, abs_neg]; exact hV
  have hpos : 0 < val d → 0 < V - val y := fun hp => by
    have hDp : 0 < D := by
      by_contra hh
      have := Model.roundAt_mono fmt (not_lt.1 hh) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_pos hDp] at hvD
    linarith only [(abs_lt.1 hvD).1]
  have hneg : val d < 0 → V - val y < 0 := fun hp => by
    have hDn : D < 0 := by
      by_contra hh
      have := Model.roundAt_mono fmt (not_lt.1 hh) m
      rw [roundAtM_of_onGrid m onGrid_zero, ← vd] at this
      linarith only [this, hp]
    rw [abs_of_neg hDn] at hvD
    linarith only [(abs_lt.1 hvD).2]
  have hne : V ≠ val y := fun h0 => by
    rcases lt_or_gt_of_ne hd0 with h | h
    · have := hneg h; linarith only [this, h0]
    · have := hpos h; linarith only [this, h0]
  have y0 : val y ≠ 0 := fun h0 => by
    rw [h0, zero_sub, abs_neg] at hys; linarith only [hys, s0]
  have vcr : val (k y) = Model.roundAt fmt v m := by rw [vc, vr, hv]
  have hsign : SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d)) (v - val (k y)) := by
    rw [hv, vc, ← sub_mul]
    exact signW_mul (signW_of_val fd hd0 hpos hneg) hK
  have hvc : v ≠ val (k y) := by
    rw [hv, vc]
    intro h
    exact hne (mul_right_cancel₀ hK.ne' h)
  refine enclX_ends ⟨fc, by rw [vc]; exact mul_ne_zero y0 hK.ne', fun z fz => ⟨fun hz => ?_, fun hz => ?_⟩,
    hsign, fun z fz hz => hvc ?_⟩
  · by_contra hh
    have := Model.roundAt_mono fmt (not_le.1 hh).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vcr] at this
    linarith only [this, hz]
  · by_contra hh
    have := Model.roundAt_mono fmt (not_le.1 hh).le m
    rw [roundAtM_of_onGrid m (onGrid_val fz), ← vcr] at this
    linarith only [this, hz]
  · rw [vcr, ← hz, roundAtM_of_onGrid m (onGrid_val fz)]

/-! ## The constant ends beyond the fast paths -/

/-- The constant pair of the words `lo` and `hi`. -/
def constPIR {Γ : List Ty} (lo hi : Nat) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word (BitVec.ofNat 64 lo))) (.tcons (.ofBits64 (.word (BitVec.ofNat 64 hi))) .tnil)

/-- The pair of the words `lo` and `hi`. -/
def constP (lo hi : Nat) : Binary64 × Binary64 :=
  (ExecFloat.Binary.ofNatBits lo, ExecFloat.Binary.ofNatBits hi)

theorem constPIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (lo hi : Nat) (ρ : Env Γ)
    (h1 : lo < 2 ^ 64) (h2 : hi < 2 ^ 64) :
    (constPIR (Γ := Γ) lo hi).evalM m pool ρ = ((constP lo hi).1, (constP lo hi).2, ()) := by
  unfold constPIR constP
  simp only [Exp.evalM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem encl_const {c : Binary64} {v : ℝ} (h : TruncOK c v) {lo hi : Nat}
    (e : endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)) = constP lo hi) :
    EnclX (constP lo hi).1 (constP lo hi).2 v := by
  have := enclX_trunc h
  rwa [e] at this

/-- `[-1, -1 + 2^-53]`. -/
theorem encl_farNeg {v : ℝ} (h1 : -1 < v) (h2 : v < -(1 - 1 / 2 ^ 53)) :
    EnclX (constP 0xbff0000000000000 0xbfefffffffffffff).1
      (constP 0xbff0000000000000 0xbfefffffffffffff).2 v := by
  have h := truncOK_neg (Mathri.Sinh.pred1_truncOK (v := -v) (by linarith only [h2])
    (by linarith only [h1]))
  rw [neg_neg] at h
  exact encl_const h (by decide +kernel)

/-- `[1 - 2^-53, 1]`. -/
theorem encl_one {v : ℝ} (h1 : 1 - 1 / 2 ^ 53 < v) (h2 : v < 1) :
    EnclX (constP 0x3fefffffffffffff 0x3ff0000000000000).1
      (constP 0x3fefffffffffffff 0x3ff0000000000000).2 v :=
  encl_const (Mathri.Sinh.pred1_truncOK h1 h2) (by decide +kernel)

/-- `[largest finite, +inf]`. -/
theorem encl_maxInf {v : ℝ} (h : 2 ^ 1024 ≤ v) :
    EnclX (constP 0x7fefffffffffffff 0x7ff0000000000000).1
      (constP 0x7fefffffffffffff 0x7ff0000000000000).2 v :=
  encl_const (Mathri.Sinh.maxF_truncOK h) (by decide +kernel)

/-- `[-inf, -largest finite]`. -/
theorem encl_maxNeg {v : ℝ} (h : v ≤ -2 ^ 1024) :
    EnclX (constP 0xfff0000000000000 0xffefffffffffffff).1
      (constP 0xfff0000000000000 0xffefffffffffffff).2 v := by
  have h := truncOK_neg (Mathri.Sinh.maxF_truncOK (v := -v) (le_neg_of_le_neg h))
  rw [neg_neg] at h
  exact encl_const h (by decide +kernel)

/-! ## Scaling the ends, and the signed zeros -/

/-- `y ↦ y·t` for `t` a power of two, on a value that stays normal and finite. -/
theorem scales_pow (m : Mode) {V : ℝ} {t : Binary64} {ie : ℤ} (ft : Fin64 t) (vt : val t = 2 ^ ie)
    (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V|) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ ie|)
    (h2 : |V * 2 ^ ie| ≤ 2 ^ (1022 : ℤ)) :
    Scales m V (2 ^ ie) (fun y => ExecFloat.Binary.mul y t m) := by
  intro lb fl vl
  have e := roundAtM_mul_two_zpow m ie h0 h1
  have e' : val lb * val t = Model.roundAt fmt (V * 2 ^ ie) m := by rw [vl, vt, e]
  have hb : |val lb * val t| ≤ 2 ^ (1023 : ℤ) := by
    rw [e']
    have h := abs_le_of_sub (roundAtM_err m (V * 2 ^ ie))
    have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
    have hη : 2 * η ≤ 1 := by
      have : η ≤ 1 / 2 := by
        unfold η
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)
    have big : (2 : ℝ) ≤ 2 ^ (1022 : ℤ) := by
      refine le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) ?_
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have two : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [hu] at h
    rw [two]
    generalize (2 : ℝ) ^ (1022 : ℤ) = B at big h2 ⊢
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have hB : 1 / 2 ^ 52 * B ≤ 1 / 2 * B :=
      mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [big])
    linarith only [h, h2, this, hB, hη, big]
  obtain ⟨f, v⟩ := mulM_spec m fl ft hb
  have eq : val (ExecFloat.Binary.mul lb t m) = val lb * 2 ^ ie := by
    rw [v, e', roundAtM_of_onGrid m (onGrid_roundAtM m _), ← e', vt]
  exact ⟨f, eq, by rw [← e', vt]⟩

theorem scales_comp {m : Mode} {V K K' : ℝ} {k k' : Binary64 → Binary64} (h : Scales m V K k)
    (h' : Scales m (V * K) K' k') : Scales m V (K * K') (fun y => k' (k y)) := by
  intro lb fl vl
  obtain ⟨f, v, r⟩ := h lb fl vl
  obtain ⟨f', v', r'⟩ := h' (k lb) f (v.trans r)
  refine ⟨f', by rw [v', v, mul_assoc], ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← v, r']

theorem endsSF_zero (c : Binary64) {e : BitVec 64} (he : e &&& 0x7fffffffffffffff#64 = 0) :
    endsSF c e = (c, c) := by
  have h : e.toNat % 2 ^ 63 = 0 := by rw [← and_mask, he]; rfl
  have h' : e = 0#64 ∨ e = 0x8000000000000000#64 := by
    have := e.isLt
    have : e.toNat = 0 ∨ e.toNat = 2 ^ 63 := by omega
    rcases this with a | a
    · exact .inl (BitVec.eq_of_toNat_eq a)
    · exact .inr (BitVec.eq_of_toNat_eq a)
  have hc : ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat = c := by
    rw [word64_toNat]; exact ExecFloat.Binary.ofNatBits_toNatBits c
  have nz : ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63 = 0#64 := by
    rw [he]; decide
  have dn : ((0#64 : BitVec 64) + (e >>> 63)) >>> 1 = 0#64 := by
    rcases h' with a | a <;> rw [a] <;> decide
  have z (m : BitVec 64) : ((0#64 ^^^ m) - m) = 0#64 := by
    rw [BitVec.zero_xor, BitVec.sub_self]
  unfold endsSF
  dsimp only
  rw [nz, dn, show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl, z, BitVec.sub_zero, BitVec.add_zero, hc]

end Mathri.Expm1
