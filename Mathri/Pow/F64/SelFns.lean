/-
The certified binary64 `pow`, `powr` and `pown` without unpredictable branches, within `2^p` ulp: the gate
and the kernel of `Mathri.Pow.F64.SelKer` in front of a whole certified program, called cold where the gate
fails or `lim ≤ |t| < 1080` (`frontS`, one compare).
-/
module

public import Mathri.Pow.F64.SelKer
public import Mathri.Pow.F64.SelSign
public import Mathri.Pow.F64.Front
public import Mathri.Pow.F64.CR.FastFns
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.CR.FastKer
import Mathri.F64.Err
import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F32.Shell
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Fs (P0 fsExp)
open Mathri.Pow.F64.Dd (ddTabOK ddTab4OK ddExpOK rOf)
open Mathri.Pow.F64.Lite

/-! ## The program in front -/

/-- `k` gives a value and the word of `|t|`: `slow` runs, cold, where `g` fails or that word is in
`[lo, lo + w)`. -/
def frontS {α : Ty} (g : Exp [α, .f64] .bool) (k : Exp [α, .f64] (.tup [.f64, .u64])) (lo w : BitVec 64)
    (name : String) (slow : Exp [α, .f64] .f64) : Exp [α, .f64] .f64 :=
  .ite g (.unpack (names := ["value", "at"]) k
      (.ite (.expect (.ult (.isub (.var .zero) (.word lo)) (.word w)) false)
        (.call (ps := [.f64, α]) (params := argNames α) name .cold slow
          (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil)))
        (.var (.succ .zero))))
    (.call (ps := [.f64, α]) (params := argNames α) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var
        .zero) .tnil)))

theorem frontS_eval {α : Ty} (g : Exp [α, .f64] .bool) (k : Exp [α, .f64] (.tup [.f64, .u64])) (lo w : BitVec 64)
    (name : String) (slow : Exp [α, .f64] .f64) (pool : Nat → Binary32) (ρ : Env [α, .f64]) :
    (frontS g k lo w name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ ¬((k.evalP pool ρ).2.1 - lo).toNat < w.toNat then (k.evalP pool ρ).1
      else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [frontS, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; simp_all)

theorem frontS_fails {α : Ty} (g : Exp [α, .f64] .bool) (hg : g.hasFail = false)
    (k : Exp [α, .f64] (.tup [.f64, .u64])) (hk : k.hasFail = false) (lo w : BitVec 64) (name : String)
    (slow : Exp [α, .f64] .f64) (pool : Nat → Binary32) (ρ : Env [α, .f64]) (hs : slow.failsP pool ρ = false) :
    (frontS g k lo w name slow).failsP pool ρ = false := by
  have e1 := Exp.failsP_of_hasFail pool _ hg ρ
  have e2 := Exp.failsP_of_hasFail pool _ hk ρ
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [frontS, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e1, e2,
    Bool.false_or, Bool.or_false]
  split_ifs <;> first | rfl | exact hs

/-! ## The kernels -/

/-- `(r, s)` of `|x|`, `x` the variable `x` of `Γ`; then `(y, r, s)`. -/
def redIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} (x : Var Γ .f64) (y : Var Γ .f64) :
    Exp Γ (.tup [.f64, .f64, .f64]) :=
  .let_ "ax" (.ofBits64 (.and (.bits64 (.var x)) (.word mask)))
    (ltInIR nf T (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ y))))))) (.tcons (v# 1)
      (.tcons (v# 0) .tnil))))

/-- On `[y, x]`, for `pow` and `powr`. -/
def powK (nf : Bool) (T E : List (BitVec 64)) (S : Poly) : Exp [.f64, .f64] (.tup [.f64, .u64]) :=
  .unpack (names := ["y", "r", "s"]) (redIR nf T (.succ .zero) .zero) (selIR nf E S)

/-- On `[n, x]`, for `pown`: the kernel on `RN(n)` and `|x|`, with the sign of `x^n` in `T` and in the value
of the select. -/
def pownK (nf : Bool) (T E : List (BitVec 64)) (S : Poly) : Exp [.u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "sg: the sign of x^n, the sign word of x times the low bit of n") <|
  .let_ "sg" (.and (.bits64 (v# 1)) (.shl (v# 0) 63))
  (.unpack (names := ["y", "r", "s"])
    (.let_ "y" (.cvt64 (v# 1)) (redIR nf T (.succ (.succ (.succ .zero))) .zero))
    (selIRs nf E S))

private theorem red_eval (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} (x : Var Γ .f64)
    (y : Var Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (redIR nf T x y).evalP pool ρ =
      (ρ.get y, rOf nf T (absX (ρ.get x)), sOf T (absX (ρ.get x)), ()) := by
  unfold redIR
  simp only [Exp.evalP]
  rw [show (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get x)) &&& mask).toNat :
    Binary64) = absX (ρ.get x) from rfl]
  rw [ltInIR_eval nf T (absX (ρ.get x)) ρ (f := fun r s => (ρ.get y, r, s, ())) (fun _ _ _ _ _ => rfl)]

theorem powK_eval (nf : Bool) (T E : List (BitVec 64)) (S : Poly) (x y : Binary64) :
    (powK nf T E S).evalP P0 (.cons y (.cons x .nil)) =
      selRun nf E S y (rOf nf T (absX x)) (sOf T (absX x)) := by
  unfold powK
  simp only [Exp.evalP]
  rw [red_eval nf T]
  exact selIR_eval nf E S _ _ _ _

/-- The sign word of `x^n`. -/
def sgW (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& (n <<< 63)

/-- The result with the sign of `x` for an odd `n`. -/
def sgnV (x : Binary64) (n : BitVec 64) (v : Binary64) : Binary64 := xorV (sgW x n) v

theorem pownK_eval (nf : Bool) (T E : List (BitVec 64)) (S : Poly) (x : Binary64) (n : BitVec 64) :
    (pownK nf T E S).evalP P0 (.cons n (.cons x .nil)) =
      selRunS nf E S (sgW x n) (cvt64F n) (rOf nf T (absX x)) (sOf T (absX x)) := by
  unfold pownK
  simp only [Exp.evalP, Env.get]
  rw [red_eval nf T]
  exact selIRs_eval nf E S _ _ _ _ _

/-! ## The sign -/

theorem sign_and {x : Binary64} (h : Norm x) (n : BitVec 64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& (n <<< 63) =
      if val x < 0 ∧ n.toInt % 2 = 1 then 0x8000000000000000#64 else 0#64 := by
  have hN : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    obtain ⟨-, w2, w3⟩ := word_cmp h.fin (c := 2 ^ 52) le_rfl
    by_contra c
    have := abs_val_lt_of_word (not_le.1 c)
    exact absurd h.abs (not_le.2 this)
  have hx := toNatBits_lt64 x
  have sg := sign_word h.fin hN
  have neg : val x < 0 ↔ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 :=
    ⟨fun c g => absurd (sg.1 g) (not_lt.2 c.le), fun c => sg.2 (not_lt.1 c)⟩
  have odd : n <<< 63 = if n.toInt % 2 = 1 then 0x8000000000000000#64 else 0#64 := by
    have p : n.toInt % 2 = 1 ↔ n.toNat % 2 = 1 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := n.isLt
      split <;> omega
    have q : n <<< 63 = if n.toNat % 2 = 1 then 0x8000000000000000#64 else 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      split_ifs with c
      · rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega
      · rw [show (0#64).toNat = 0 from rfl]; omega
    rw [q]; simp only [p]
  have m := sp64_sign_mask _ hx
  rw [odd]
  by_cases c : n.toInt % 2 = 1
  · rw [ite_eq_left c, m]
    simp only [neg, c, and_true]
    split_ifs <;> rfl
  · rw [ite_eq_right c, BitVec.and_zero]
    simp only [c, and_false, ite_false]

theorem sgnV_eq {x : Binary64} (h : Norm x) (n : BitVec 64) (v : Binary64) :
    sgnV x n v = if val x < 0 ∧ n.toInt % 2 = 1 then -v else v := by
  unfold sgnV sgW xorV
  rw [sign_and h]
  split_ifs
  · rw [BitVec.xor_comm, sp64_xor_neg]
  · rw [BitVec.zero_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v),
      ExecFloat.Binary.ofNatBits_toNatBits]

theorem close_neg {z : Binary64} {r : ℝ} {p : ℤ} (hr : r ≠ 0) (h : Close64 z r p) : Close64 (-z) (-r) p := by
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine .inl ⟨neg_fin hf, ?_⟩
    rw [val_neg hf, ulp_neg, show -val z - -r = -(val z - r) by ring, abs_neg]
    exact hb
  · refine .inr ⟨?_, by rw [abs_neg, ulp_neg]; exact hb⟩
    have n1 : -(ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
        ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by decide
    have n2 : -(ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) =
        ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by decide
    rw [hi]
    unfold infOf64
    rcases lt_or_gt_of_ne hr with g | g
    · rw [ite_eq_left g, ite_eq_right (by linarith : ¬ -r < 0)]; exact n2
    · rw [ite_eq_right (not_lt.2 g.le), ite_eq_left (by linarith : -r < 0)]; exact n1

/-! ## The certified programs -/

/-- What `sel_spec` asks of a kernel without a test below `1080`: the tier of `Mathri.Pow.F64.LiteRed` with
the one bound `lim`, and its errors. `w` is wide enough for `n` rounded to binary64. -/
structure SelOK (S : Poly) (nf : Bool) (lim : BitVec 64) (p : ℤ) (e d w κ ε : ℝ) : Prop where
  ok : Tier.OK ⟨S, .one lim, nf⟩ p e (53 / 100 / 2 ^ 53) d w
  hl : lim.toNat ≤ w1080.toNat
  hS : S.OK κ ε
  hκ0 : 0 ≤ κ
  hκ : κ ≤ 1 / 2 ^ 34
  he : 26 / 10 / 2 ^ 53 ≤ e
  hd : 0 ≤ d
  hw : w ≤ 1 / 2 ^ 34
  hwn : 102 / 100 / 2 ^ 53 ≤ w
  hlim0 : 2 ^ 52 ≤ lim.toNat
  hlim : wordAbs lim.toNat ≤ 1020
  hp30 : p ≤ 30

/-- Such a kernel. -/
structure SelTier (p : ℤ) where
  S : Poly
  nf : Bool
  lim : BitVec 64
  spec : ∃ e d w κ ε : ℝ, SelOK S nf lim p e d w κ ε
  nofail : ∀ {Γ : List Ty} (E : List (BitVec 64)), (selIR (Γ := Γ) nf E S).hasFail = false
  nofailS : ∀ {Γ : List Ty} (E : List (BitVec 64)), (selIRs (Γ := Γ) nf E S).hasFail = false
  nofailL : ∀ (T : List (BitVec 64)), (redIR nf T (Γ := [.f64, .f64]) (.succ .zero) .zero).hasFail = false

variable {p : ℤ}

/-- Where the word of `|t|` sends to `slow`. -/
theorem SelTier.range (K : SelTier p) (a : BitVec 64) :
    (a - K.lim).toNat < (w1080 - K.lim).toNat ↔ K.lim.toNat ≤ a.toNat ∧ a.toNat < w1080.toNat := by
  obtain ⟨_, _, _, _, _, F⟩ := K.spec
  have h := F.hl
  have h1 := a.isLt
  have h2 := K.lim.isLt
  have h3 := w1080.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  omega

variable {T E : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true)
  (hE : p0TabOK E = true) (hE' : ddExpOK E = true) (h1 : TabOne E)

include hT h4 hE hE' h1 in
private theorem powK_spec (K : SelTier p) (hp : 0 ≤ p) {x y : Binary64} (nx : Norm x) (fy : Fin64 y)
    (h : ¬(((powK K.nf T (fsExp E) K.S).evalP P0 (.cons y (.cons x .nil))).2.1 - K.lim).toNat <
      (w1080 - K.lim).toNat) :
    Close64 ((powK K.nf T (fsExp E) K.S).evalP P0 (.cons y (.cons x .nil))).1 ((2 : ℝ) ^ (val y *
        Real.logb 2 (val x))) p ∧
      (val y = 0 ∨ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 →
        ((powK K.nf T (fsExp E) K.S).evalP P0 (.cons y (.cons x .nil))).1 =
          ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  obtain ⟨fa, va, la⟩ := nx.absX
  obtain ⟨e, d, w, κ, ε, F⟩ := K.spec
  have w0 : 0 ≤ w := le_trans (by positivity) F.hwn
  rw [K.range, powK_eval] at h
  rw [powK_eval]
  have L : Real.logb 2 (val (absX x)) = Real.logb 2 (val x) := by rw [va, Real.logb_abs]
  obtain ⟨a, b⟩ := sel_spec (K := ⟨K.S, .one K.lim, K.nf⟩) F.ok rfl F.hl hp F.hS F.hκ0 F.hκ F.he F.hd F.hw
    hT h4 hE hE' h1 fy fa la (X := val y * Real.logb 2 (val x))
    (by rw [L, sub_self, abs_zero]; exact mul_nonneg w0 (abs_nonneg _)) (fun _ => by rw [L]) h
  refine ⟨a, fun g => b (g.imp_right fun g => ?_)⟩
  have : x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, g]
  rw [va, this, show val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 from one_val64.2, abs_one]

/-- `x^y` for a normal `|x|`, an even `y` below `0`. -/
private theorem powR_abs {x y : ℝ} (x0 : x ≠ 0) (hy : x < 0 → ∃ m : ℤ, y = (2 * m : ℤ)) :
    powR x y = (2 : ℝ) ^ (y * Real.logb 2 x) := by
  have d : 0 < x ∨ IsInt y := by
    rcases lt_or_gt_of_ne x0 with g | g
    · obtain ⟨m, hm⟩ := hy g
      exact .inr ⟨_, hm⟩
    · exact .inl g
  have no : ¬(x < 0 ∧ IsOddInt y) := fun ⟨g, k, hk⟩ => by
    obtain ⟨m, hm⟩ := hy g
    rw [hk] at hm
    have : (2 * k + 1 : ℤ) = 2 * m := by exact_mod_cast hm
    omega
  rw [powR_sign x0 d, ite_eq_right no, one_mul, ← Real.logb_abs, mul_comm y,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 x0)]

def powS (K : SelTier p) (hp : 0 ≤ p) (name slowName thm : String) (C : CertifiedPow) (hC : C.p ≤ p)
    (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    (h1 : TabOne E) : CertifiedPow where
  fn := ⟨name, frontS powG (powK K.nf T (fsExp E) K.S) K.lim (w1080 - K.lim) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, frontS powG (powK K.nf T (fsExp E) K.S) K.lim (w1080 - K.lim) slowName
        C.fn.body⟩
        x y = _ := fun x y => frontS_eval powG _ K.lim _ slowName C.fn.body _ _
    refine ⟨fun x y hd => ?_, PowEnds.patchExact C.sound.2 Fs.nan_fin64 Fs.one_bits64 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · obtain ⟨nx, fy, ev⟩ := powG_spec h.1
        rw [powR_abs nx.ne ev]
        exact (powK_spec hT h4 hE hE' h1 K hp nx fy h.2).1
      · exact (C.sound.1 x y hd).mono hC
    · rw [e]; split_ifs with h
      · obtain ⟨nx, fy, ev⟩ := powG_spec h.1
        refine .inr ⟨nx.fin, nx.ne, fy, fun g => ?_, fun g => (powK_spec hT h4 hE hE' h1 K hp nx fy h.2).2 g⟩
        obtain ⟨m, hm⟩ := ev g
        exact ⟨_, hm⟩
      · exact .inl rfl
  noFail x y := by
    refine frontS_fails powG rfl _ ?_ _ _ _ _ _ _ (C.noFail x y)
    change ((redIR K.nf T (.succ .zero) .zero).hasFail || (selIR K.nf (fsExp E) K.S).hasFail) = false
    rw [K.nofailL, K.nofail]; rfl

def powrS (K : SelTier p) (hp : 0 ≤ p) (name slowName thm : String) (C : CertifiedPowr) (hC : C.p ≤ p)
    (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    (h1 : TabOne E) : CertifiedPowr where
  fn := ⟨name, frontS powrG (powK K.nf T (fsExp E) K.S) K.lim (w1080 - K.lim) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x y, Fn2D.run ⟨name, frontS powrG (powK K.nf T (fsExp E) K.S) K.lim (w1080 - K.lim) slowName
        C.fn.body⟩
        x y = _ := fun x y => frontS_eval powrG _ K.lim _ slowName C.fn.body _ _
    refine ⟨fun x y hd => ?_, PowrEnds.patchExact C.sound.2 Fs.nan_fin64 Fs.one_bits64 fun x y => ?_⟩
    · rw [e]; split_ifs with h
      · obtain ⟨nx, x0, fy⟩ := powrG_spec h.1
        rw [powR_abs nx.ne fun g => absurd g (not_lt.2 x0.le)]
        exact (powK_spec hT h4 hE hE' h1 K hp nx fy h.2).1
      · exact (C.sound.1 x y hd).mono hC
    · rw [e]; split_ifs with h
      · obtain ⟨nx, x0, fy⟩ := powrG_spec h.1
        exact .inr ⟨nx.fin, x0, fy, fun g => (powK_spec hT h4 hE hE' h1 K hp nx fy h.2).2 g⟩
      · exact .inl rfl
  noFail x y := by
    refine frontS_fails powrG rfl _ ?_ _ _ _ _ _ _ (C.noFail x y)
    change ((redIR K.nf T (.succ .zero) .zero).hasFail || (selIR K.nf (fsExp E) K.S).hasFail) = false
    rw [K.nofailL, K.nofail]; rfl

/-- The kernel's logarithm is finite, and its value is finite and not `0` where it is used below `1080`. -/
private theorem signed_ok (K : SelTier p) {e d w κ ε : ℝ} (F : SelOK K.S K.nf K.lim p e d w κ ε)
    (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) {y ax : Binary64} (fx : Fin64 ax)
    (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val ax) {X : ℝ}
    (hX : |X - val y * Real.logb 2 (val ax)| ≤ w * |val y * Real.logb 2 (val ax)|) {o : Binary64}
    (a : Close64 o ((2 : ℝ) ^ X) p)
    (b : val y = 0 ∨ val ax = 1 → o = ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (h : ¬(K.lim.toNat ≤ (absW (y * ltL K.nf K.S (rOf K.nf T ax) (sOf T ax))).toNat ∧
      (absW (y * ltL K.nf K.S (rOf K.nf T ax) (sOf T ax))).toNat < w1080.toNat)) :
    Fin64 (ltL K.nf K.S (rOf K.nf T ax) (sOf T ax)) ∧
      ((absW (y * ltL K.nf K.S (rOf K.nf T ax) (sOf T ax))).toNat < w1080.toNat → Fin64 o ∧ val o ≠ 0) := by
  have pos : 0 < val ax := lt_of_lt_of_le (two_zpow_pos _) hx
  have v1 : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := one_val64.2
  have one : ∀ z : Binary64, z = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 → Fin64 z ∧ val z ≠ 0 :=
    fun z hz => by
      rw [hz]
      refine ⟨one_val64.1, ?_⟩
      rw [v1]
      norm_num
  by_cases hx1 : val ax = 1
  · obtain ⟨⟨fr, vr⟩, fs, vs⟩ := red_one K.nf hT h4 fx hx1
    exact ⟨(ltL_zero K.nf F.hS fr vr fs vs).1, fun _ => one o (b (.inr hx1))⟩
  have hL0 : Real.logb 2 (val ax) ≠ 0 := Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) pos hx1
  have H := inS_r K.nf hT h4 fx hx hL0
  obtain ⟨fl, el⟩ := ltL_spec K.nf F.hS F.hκ0 (F.hκ.trans (by norm_num)) (e := 26 / 10 / 2 ^ 53)
    (by norm_num) H
  refine ⟨fl, fun g => ?_⟩
  by_cases hy0 : val y = 0
  · exact one o (b (.inl hy0))
  have near : |val (ltL K.nf K.S (rOf K.nf T ax) (sOf T ax)) - Real.logb 2 (val ax)| ≤
      |Real.logb 2 (val ax)| / 2 ^ 20 := by
    have tot := (H.tot K.nf).1
    have xe0 : xe K.nf ≤ 161 / 100 / 2 ^ 53 := by unfold xe; split_ifs <;> norm_num
    have l0 := abs_nonneg (Real.logb 2 (val ax))
    have c := tot.trans (mul_le_mul_of_nonneg_right (add_le_add_right xe0 _) l0)
    have d := mul_le_mul_of_nonneg_right F.hκ l0
    linarith only [el, c, d, l0]
  have low : (absW (y * ltL K.nf K.S (rOf K.nf T ax) (sOf T ax))).toNat < K.lim.toNat := by
    by_contra c
    exact h ⟨not_lt.1 c, g⟩
  have top : K.lim.toNat < 0x7ff0000000000000 := lt_of_le_of_lt F.hl (by decide)
  obtain ⟨ft, vt⟩ := Fs.fs_lt F.hlim0 top low
  have vt' := vt.trans_le F.hlim
  generalize ltL K.nf K.S (rOf K.nf T ax) (sOf T ax) = l at *
  generalize Real.logb 2 (val ax) = L at *
  have yl : |val y * val l| ≤ 1021 := by
    have er : |Model.roundAt fmt (val y * val l) - val y * val l| ≤
        1 / 9007199254740992 * |val y * val l| + 1 / 2 ^ 200 := weaken_η (roundAt_err _)
    rw [← mul_val ft] at er
    have c := abs_sub_abs_le_abs_sub (val y * val l) (val (y * l))
    rw [abs_sub_comm] at c
    linarith only [er, c, vt']
  have yL : |val y * L| ≤ 1022 := by
    have c := mul_le_mul_of_nonneg_left near (abs_nonneg (val y))
    rw [← abs_mul, mul_sub, mul_div_assoc', ← abs_mul] at c
    have d := abs_sub_abs_le_abs_sub (val y * L) (val y * val l)
    rw [abs_sub_comm] at d
    linarith only [c, d, yl]
  have XX : |X| ≤ 1022 := by
    have c := hX.trans (mul_le_mul F.hw yL (abs_nonneg _) (by positivity))
    have d := abs_sub_abs_le_abs_sub X (val y * L)
    have yl' : |val y * L| ≤ 10215 / 10 := by
      have c' := mul_le_mul_of_nonneg_left near (abs_nonneg (val y))
      rw [← abs_mul, mul_sub, mul_div_assoc', ← abs_mul] at c'
      have d' := abs_sub_abs_le_abs_sub (val y * L) (val y * val l)
      rw [abs_sub_comm] at d'
      linarith only [c', d', yl]
    have e : (1 : ℝ) / 2 ^ 34 * 1022 ≤ 1 / 4 := by norm_num
    linarith only [c, d, yl', e]
  obtain ⟨x1, x2⟩ := abs_le.1 XX
  exact close_ne F.hp30 a x1 x2

include hT h4 hE hE' h1 in
private theorem pownK_spec (K : SelTier p) (hp : 0 ≤ p) {x : Binary64} (n : BitVec 64) (nx : Norm x)
    (h : ¬(((pownK K.nf T (fsExp E) K.S).evalP P0 (.cons n (.cons x .nil))).2.1 - K.lim).toNat <
      (w1080 - K.lim).toNat) :
    Close64 ((pownK K.nf T (fsExp E) K.S).evalP P0 (.cons n (.cons x .nil))).1 (val x ^ n.toInt) p ∧
      (n = 0#64 → ((pownK K.nf T (fsExp E) K.S).evalP P0 (.cons n (.cons x .nil))).1 =
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  obtain ⟨fa, va, la⟩ := nx.absX
  obtain ⟨e, d, w, κ, ε, F⟩ := K.spec
  rw [K.range, pownK_eval] at h
  rw [pownK_eval]
  have L : Real.logb 2 (val (absX x)) = Real.logb 2 (val x) := by rw [va, Real.logb_abs]
  -- `n` against `RN(n)`
  have N : Fin64 (cvt64F n) ∧ |(n.toInt : ℝ) - val (cvt64F n)| ≤ 102 / 100 / 2 ^ 53 * |val (cvt64F n)| ∧
      (|val (cvt64F n)| < 1536 → val (cvt64F n) = n.toInt) := by
    by_cases n0 : n = 0#64
    · have z : n.toInt = 0 := by rw [n0]; rfl
      obtain ⟨f, v⟩ := cvt64_small (n := n) (by rw [z]; norm_num)
      refine ⟨f, ?_, fun _ => v⟩
      rw [v, z, Int.cast_zero, sub_self, abs_zero, mul_zero]
    · obtain ⟨f, a, -, -⟩ := cvt64_near n0
      refine ⟨f, a, fun g => ?_⟩
      have b := abs_sub_abs_le_abs_sub (n.toInt : ℝ) (val (cvt64F n))
      have : |(n.toInt : ℝ)| ≤ 1537 := by
        have c := a.trans (mul_le_mul_of_nonneg_left g.le (by positivity : (0 : ℝ) ≤ 102 / 100 / 2 ^ 53))
        have d : (102 : ℝ) / 100 / 2 ^ 53 * 1536 ≤ 1 / 2 := by norm_num
        linarith only [b, c, d, g]
      have : |n.toInt| ≤ 1537 := by rw [← Int.cast_abs] at this; exact_mod_cast this
      exact (cvt64_small (this.trans (by norm_num))).2
  obtain ⟨fy, ny, ne⟩ := N
  have X : |(n.toInt : ℝ) * Real.logb 2 (val x) - val (cvt64F n) * Real.logb 2 (val (absX x))| ≤
      w * |val (cvt64F n) * Real.logb 2 (val (absX x))| := by
    rw [L]
    exact (cvt_mul ny _).trans (mul_le_mul_of_nonneg_right F.hwn (abs_nonneg _))
  obtain ⟨a, b⟩ := sel_spec (K := ⟨K.S, .one K.lim, K.nf⟩) F.ok rfl F.hl hp F.hS F.hκ0 F.hκ F.he F.hd F.hw
    hT h4 hE hE' h1 fy fa la X (fun g => by rw [L, ne g]) h
  change ¬(K.lim.toNat ≤ (selRun K.nf (fsExp E) K.S (cvt64F n) (rOf K.nf T (absX x))
    (sOf T (absX x))).2.1.toNat ∧ (selRun K.nf (fsExp E) K.S (cvt64F n) (rOf K.nf T (absX x))
    (sOf T (absX x))).2.1.toNat < w1080.toNat) at h
  have x0 := nx.ne
  have key := signed_ok K F hT h4 (y := cvt64F n) fa la X a b h
  have hs : IsSign (sgW x n) := by
    unfold sgW IsSign
    rw [sign_and nx]
    split_ifs
    exacts [.inr rfl, .inl rfl]
  rw [selRunS_eq K.nf (fsExp E) K.S hs fy key.1 key.2]
  change Close64 (sgnV x n _) _ p ∧ (n = 0#64 → sgnV x n _ = _)
  have pos : (0 : ℝ) < |val x| ^ n.toInt := zpow_pos (abs_pos.2 x0) _
  have pw : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val x)) = |val x| ^ n.toInt := by
    rw [← Real.logb_abs, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (abs_pos.2 x0), Real.rpow_intCast]
  rw [pw] at a
  rw [sgnV_eq nx]
  constructor
  · rcases lt_or_gt_of_ne x0 with g | g
    · by_cases o : n.toInt % 2 = 1
      · rw [ite_eq_left ⟨g, o⟩]
        have od : Odd n.toInt := Int.odd_iff.2 o
        have : val x ^ n.toInt = -|val x| ^ n.toInt := by
          rw [abs_of_neg g, od.neg_zpow, neg_neg]
        rw [this]
        exact close_neg pos.ne' a
      · rw [ite_eq_right fun c => o c.2]
        have ev : Even n.toInt := Int.even_iff.2 (by omega)
        rw [← ev.zpow_abs]; exact a
    · rw [ite_eq_right fun c => absurd c.1 (not_lt.2 g.le), ← abs_of_pos g]
      simpa only [abs_abs] using a
  · intro n0
    have z : n.toInt = 0 := by rw [n0]; rfl
    rw [ite_eq_right (fun c => by rw [z] at c; exact absurd c.2 (by norm_num))]
    refine b (.inl ?_)
    rw [(cvt64_small (n := n) (by rw [z]; norm_num)).2, z, Int.cast_zero]

def pownS (K : SelTier p) (hp : 0 ≤ p) (name slowName thm : String) (C : CertifiedPown) (hC : C.p ≤ p)
    (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    (h1 : TabOne E) : CertifiedPown where
  fn := ⟨name, frontS pownG (pownK K.nf T (fsExp E) K.S) K.lim (w1080 - K.lim) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, frontS pownG (pownK K.nf T (fsExp E) K.S) K.lim (w1080 - K.lim) slowName
        C.fn.body⟩ x n = _ := fun x n => frontS_eval pownG _ K.lim _ slowName C.fn.body _ _
    refine ⟨fun x n fx hx => ?_, PownEnds.patchExact C.sound.2 Fs.nan_fin64 fun x n => ?_⟩
    · rw [e]; split_ifs with h
      · exact (pownK_spec hT h4 hE hE' h1 K hp n (pownG_spec h.1) h.2).1
      · exact (C.sound.1 x n fx hx).mono hC
    · rw [e]; split_ifs with h
      · have nx := pownG_spec h.1
        exact .inr ⟨nx.fin, nx.ne, fun g => (pownK_spec hT h4 hE hE' h1 K hp n nx h.2).2 g⟩
      · exact .inl rfl
  noFail x n := by
    refine frontS_fails pownG rfl _ ?_ _ _ _ _ _ _ (C.noFail x n)
    have r : (redIR K.nf T (Γ := [.f64, .u64, .u64, .f64]) (.succ (.succ (.succ .zero))) .zero).hasFail = false := by
      cases K.nf <;> rfl
    simp only [pownK, Exp.hasFail, r]
    simp only [Bool.false_or, Bool.or_false]
    exact K.nofailS _

end Mathri.Pow.F64.Sel
