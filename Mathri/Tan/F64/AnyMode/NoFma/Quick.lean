/-
The quick FMA-free binary64 `tan` of every rounding mode, for the `_pN` from `p = 5`: the rows and
polynomials of `Mathri.Tan.tanNfQT`, but the quotient of the two heads of the sine and the cosine
with a single division, within `2^-48` of `tan x` (`tanNfQ_spec`).
-/
module

public import Mathri.Tan.F64.AnyMode.NoFma.Spec
import Mathri.F64.ModeDiv
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.Core
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.IR.Lin Mathri.Sin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- The heads `(h1 + l1, h2 + l2)` of the sine and the cosine. -/
noncomputable def tanNfND (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.add (anNfHL ws m 0#32 x).1 (anNfHL ws m 0#32 x).2 m,
    ExecFloat.Binary.add (anNfHL ws m 64#32 x).1 (anNfHL ws m 64#32 x).2 m)

/-- The quick function: `x` up to `2^-26`. -/
noncomputable def tanNfQ (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wTanNfTiny x then x
  else ExecFloat.Binary.div (tanNfND ws m x).1 (tanNfND ws m x).2 m

/-! ## The programs -/

/-- `(n, d)`, in the context `[ax, ux, x]`. -/
def tanNfNDIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "trig64_any_nf_red" .hot nfRedMIR
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    -- [rl, rh, i, …]
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (.unpack (ts := [.f64, .f64]) (names := ["v", "c"])
      (.call (ps := [.f64, .f64]) (params := ["r", "rl"]) "tan64_any_nf_poly" .hot tanNfPolyIR
        (.tcons (v# 0) (.tcons (v# 1) .tnil)))
      -- [c, v, r, rl, rh, i, …]
      (anRowCall ws false (v# 5) (v# 4) (v# 1) (v# 0)
        -- [l1, h1, c, v, r, rl, rh, i, …]
        (anRowCall ws false (.iadd (v# 7) (.word (64#32))) (v# 6) (v# 3) (v# 2)
          -- [l2, h2, l1, h1, …]
          (.tcons (.add64 (v# 3) (v# 2)) (.tcons (.add64 (v# 1) (v# 0)) .tnil))))))

theorem tanNfNDIR_evalM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (tanNfNDIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((tanNfND ws m x).1, (tanNfND ws m x).2, ()) := by
  have h := nfRedMIR_evalM m x
  simp only [tanNfNDIR, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [tanNfPolyIR_evalM, anRowCall_evalM, Exp.evalM, Env.get]
  simp only [tanNfND, anNfHL, anKer_eq_anRow, BitVec.add_zero]

/-- The quick program. -/
def tanNfQuickFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word (0x3e50000000000001#64))) false)
      (.note (.rem "tan x rounds to x or its neighbour up to 2^-26.") (v# 2))
      (.note (.rem "sin x over cos x by one division, within 2^-48 of tan x.")
        (.unpack (ts := [.f64, .f64]) (names := ["n", "d"]) (tanNfNDIR ws)
          (.div64 (v# 1) (v# 0))))))⟩

theorem tanNfQuickFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanNfQuickFn ws name).runM m x = tanNfQ ws m x := by
  have h := tanNfNDIR_evalM ws m x
  unfold env3 at h
  unfold tanNfQuickFn Fn1D.runM tanNfQ alt64Cond wTanNfTiny
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h1
  · rfl
  · rw [h]; rfl

/-! ## The bound -/

/-- A head `h + l` rounded in the mode, `v` of size `2^-61` to `1`. -/
private theorem quick_head (m : Mode) {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hv : |val h + val l - v| ≤ 336 / 2 ^ 69 * |v|) (v0 : 1 / 2 ^ 61 ≤ |v|) (v1 : |v| ≤ 1) :
    Fin64 (ExecFloat.Binary.add h l m) ∧
      |val (ExecFloat.Binary.add h l m) - v| ≤ 1 / 2 ^ 51 * |v| := by
  have t := abs_add_le (val h + val l - v) v
  rw [sub_add_cancel] at t
  have s2 : |val h + val l| ≤ 2 := by linarith only [t, hv, v1]
  obtain ⟨f, e⟩ := addM_err m fh fl (s2.trans (by
    refine le_trans (show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_⟩
  rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at e
  have e0 : 2 * η ≤ |v| / 2 ^ 70 := by
    have a : 2 * η ≤ (1 / 2 ^ 61) / 2 ^ 70 := by unfold η; norm_num
    exact a.trans (div_le_div_of_nonneg_right v0 (by positivity))
  have t2 := abs_sub_le (val (ExecFloat.Binary.add h l m)) (val h + val l) v
  have av := abs_nonneg v
  linarith only [t2, t, e, e0, hv, av]

/-- A quotient of two heads, within `2^-48`. -/
private theorem quick_quot (m : Mode) {n d : Binary64} {s c : ℝ} (fn : Fin64 n) (fd : Fin64 d)
    (en : |val n - s| ≤ 1 / 2 ^ 51 * |s|) (ed : |val d - c| ≤ 1 / 2 ^ 51 * |c|)
    (s0 : 1 / 2 ^ 61 ≤ |s|) (s1 : |s| ≤ 1) (c0 : 1 / 2 ^ 61 ≤ |c|) (c1 : |c| ≤ 1) :
    Fin64 (ExecFloat.Binary.div n d m) ∧
      |val (ExecFloat.Binary.div n d m) - s / c| ≤ 1 / 2 ^ 48 * |s / c| := by
  have cp : 0 < |c| := lt_of_lt_of_le (by positivity) c0
  have sp : 0 < |s| := lt_of_lt_of_le (by positivity) s0
  have c0' : c ≠ 0 := abs_pos.1 cp
  have dlow : |c| * (1 - 1 / 2 ^ 51) ≤ |val d| := by
    have t := abs_sub_abs_le_abs_sub c (val d)
    rw [abs_sub_comm] at t
    linarith only [t, ed]
  have dp : 0 < |val d| := lt_of_lt_of_le (mul_pos cp (by norm_num)) dlow
  have d0 : val d ≠ 0 := abs_pos.1 dp
  have v0 : 0 < |s / c| := abs_pos.2 (div_ne_zero (abs_pos.1 sp) c0')
  have vs : |s / c| * |c| = |s| := by rw [abs_div, div_mul_cancel₀ _ cp.ne']
  have v1 : |s / c| ≤ 2 ^ 61 := by
    rw [abs_div, div_le_iff₀ cp]
    have a := mul_le_mul_of_nonneg_left c0 (by positivity : (0 : ℝ) ≤ 2 ^ 61)
    rw [show (2 : ℝ) ^ 61 * (1 / 2 ^ 61) = 1 by norm_num] at a
    linarith only [a, s1]
  have v2 : 1 / 2 ^ 61 ≤ |s / c| := by
    rw [abs_div, le_div_iff₀ cp]
    have a := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 61)
    linarith only [a, s0]
  -- the exact quotient of the heads
  have q : |val n / val d - s / c| ≤ 1 / 2 ^ 49 * |s / c| := by
    have e : val n / val d - s / c = ((val n - s) - s / c * (val d - c)) / val d := by
      field_simp
      ring
    rw [e, abs_div, div_le_iff₀ dp]
    have t := abs_sub (val n - s) (s / c * (val d - c))
    rw [abs_mul] at t
    have t2 := mul_le_mul_of_nonneg_left ed v0.le
    have t3 := mul_le_mul_of_nonneg_left dlow (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49) v0.le)
    have e2 : |s / c| * (1 / 2 ^ 51 * |c|) = 1 / 2 ^ 51 * |s| := by rw [← vs]; ring
    have e3 : 1 / 2 ^ 49 * |s / c| * (|c| * (1 - 1 / 2 ^ 51)) =
        1 / 2 ^ 49 * (1 - 1 / 2 ^ 51) * |s| := by rw [← vs]; ring
    rw [e2] at t2
    rw [e3] at t3
    linarith only [t, t2, t3, en, sp]
  have qb : |val n / val d| ≤ 2 ^ 62 := by
    have t := abs_add_le (val n / val d - s / c) (s / c)
    rw [sub_add_cancel] at t
    linarith only [t, q, v1]
  obtain ⟨f, e⟩ := divM_err m fn fd d0 (qb.trans (by
    rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨f, ?_⟩
  rw [show 2 * u = 1 / 2 ^ 52 by rw [u_eq]; norm_num] at e
  have e0 : 2 * η ≤ |s / c| / 2 ^ 70 := by
    have a : 2 * η ≤ (1 / 2 ^ 61) / 2 ^ 70 := by unfold η; norm_num
    exact a.trans (div_le_div_of_nonneg_right v2 (by positivity))
  have t := abs_sub_le (val (ExecFloat.Binary.div n d m)) (val n / val d) (s / c)
  have t2 := abs_add_le (val n / val d - s / c) (s / c)
  rw [sub_add_cancel] at t2
  linarith only [t, t2, e, e0, q, v0]

/-- **The quick `tan` in the directed modes**, within `2^5` ulp; `x` itself at `±0`. -/
theorem tanNfQ_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (tanNfQ T.ws m x) ∧
      |val (tanNfQ T.ws m x) - Real.tan (val x)| ≤ 2 ^ (5 : ℤ) * ulp (Real.tan (val x)) ∧
      (val x = 0 → tanNfQ T.ws m x = x) := by
  by_cases h : alt64Cond wTanNfTiny x
  · have old := tanNfF_spec hok hcr hm hx
    have e : tanNfQ T.ws m x = tanNfF T.ws m x := by
      unfold tanNfQ tanNfF; rw [ite_eq_left h, ite_eq_left h]
    rw [e]
    refine ⟨old.1, old.2.1.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num)
      (by norm_num))), old.2.2⟩
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  have hlo : 1 / 2 ^ 26 ≤ |val x| := by
    have hw := toNatBits_lt64 x
    unfold alt64Cond wTanNfTiny at h
    rw [word64_abs_toNat,
      show (0x3e50000000000001#64).toNat = 997 * 2 ^ 52 + 1 from rfl] at h
    have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [show ((997 : ℕ) : ℤ) - 1023 = -26 by norm_num] at this
    rwa [show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by rw [zpow_neg]; norm_num]
  have hlo' : 1 / 2 ^ 27 ≤ |val x| := le_trans (by norm_num) hlo
  have s := anNfSin_near hok hcr m hx hlo'
  have c := Mathri.Cos.anNfCos_near hok hcr m hx hlo'
  have s0 : 1 / 2 ^ 61 ≤ |Real.sin (val x)| :=
    le_trans (by norm_num) (d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx))
  have c0 : 1 / 2 ^ 61 ≤ |Real.cos (val x)| :=
    le_trans (by norm_num) (Mathri.Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  have sb := Real.abs_sin_le_one (val x)
  have cb := Real.abs_cos_le_one (val x)
  obtain ⟨fn, en⟩ := quick_head m s.fh s.fl s.hv s0 sb
  obtain ⟨fd, ed⟩ := quick_head m c.fh c.fl c.hv c0 cb
  obtain ⟨f, e⟩ := quick_quot m fn fd en ed s0 sb c0 cb
  rw [← Real.tan_eq_sin_div_cos] at e
  have eq : tanNfQ T.ws m x =
      ExecFloat.Binary.div (tanNfND T.ws m x).1 (tanNfND T.ws m x).2 m := by
    unfold tanNfQ; rw [ite_eq_right h]
  rw [eq]
  refine ⟨f, e.trans ?_, fun z => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ulp_ge _) (by positivity))
    rw [show (2 : ℝ) ^ (5 : ℤ) * (2 ^ (-53 : ℤ) * |Real.tan (val x)|) =
      1 / 2 ^ 48 * |Real.tan (val x)| by rw [← mul_assoc]; norm_num]
  · rw [z, abs_zero] at hlo
    exact absurd hlo (by norm_num)

/-- **`tan` from `p = 5` with the quick program** in the directed modes. -/
theorem tanNfQ_alt64_spec {f : Fn1D} {p : ℤ} (hp : 5 ≤ p) (hf : TanSpec64 f.run p) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (name : String) (m : Mode) (hm : m.InC) :
    TanSpec64 (f.runAlt64 (tanNfQuickFn T.ws name) wAnInf m) p := by
  obtain ⟨h1, h2, h3⟩ := hf
  have key : ∀ x, f.runAlt64 (tanNfQuickFn T.ws name) wAnInf m x = f.run x ∨
      (alt64Cond wAnInf x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧
        f.runAlt64 (tanNfQuickFn T.ws name) wAnInf m x = tanNfQ T.ws m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, tanNfQuickFn_runM ..⟩
    · exact .inl rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨g1, g2, -⟩ := tanNfQ_spec hok hcr hd (anInf_cond hc)
      refine ⟨g1, g2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) ?_)⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, -, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd (anInf_cond hc) hx
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h3 x hx h0
    · exact (tanNfQ_spec hok hcr hd (anInf_cond hc)).2.2 h0

end Mathri.Tan
