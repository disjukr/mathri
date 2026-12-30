/-
Logarithms and the exponential of pairs for the binary64 `betainc_reg`, in base 2, from the kernels of `pow`, `Mathri.Log2.ddLog2` and
`Mathri.Exp2.ddExp2`, with and without FMA (`b`):

* `lg2`: `log2 X` within `(|log2 X| + 65 + 3k/2)/2^100`, for `X` within `k/2^100` relative (`lg2_spec`);
* `xp2`: `2^X` as a pair in `[1/2, 2]` and an exponent, within `E + 2^-93` relative, for `X` within `E`, `-1900 ≤ X ≤ 1000` (`xp2_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.DW
public import Mathri.Log2.F64.Dd.NoFma
public import Mathri.Exp2.F64.Dd.NoFma
public import Mathri.Log2.F64.Data
public import Mathri.Log2.F64.Dd.Data
public import Mathri.Exp2.F64.Data
import Mathri.Log2.F64.Inst
import Mathri.Log2.F64.Dd.Cert
import Mathri.Log2.F64.Dd.Spec
import Mathri.Log2.F64.Dd.NoFma.Spec
import Mathri.Exp2.F64.Inst
import Mathri.Exp2.F64.Dd.Err
import Mathri.Exp2.F64.Dd.Spec
import Mathri.Exp2.F64.Dd.NoFma.Err
import Mathri.F64.FastSum
import Mathri.F64.Exact
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)
open Mathri.Log2 (ddLog2 ddLog2N ddLog2IR ddLog2NIR ddLog2IR_eval ddLog2NIR_eval w1024)
open Mathri.Exp2 (ddExp2 ddExp2N ddExp2IR ddExp2NIR ddExp2IR_eval ddExp2NIR_eval)

set_option exponentiation.threshold 2000

variable {E k : ℝ} {p : Pair} {X : ℝ}

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ## The logarithm -/

/-- `log2` of a pair. -/
noncomputable def lg2 (b : Bool) (p : Pair) : Pair :=
  if b then ddLog2 Mathri.Log2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q p.1 p.2 (d64 w1024)
  else ddLog2N Mathri.Log2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q p.1 p.2 (d64 w1024)

/-- `lg2`. -/
def lg2C {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) (nm b "dw_log2") .hot
    (.let_ "a" (.f64 w1024) <| .let_ "" (v# 1) <| .let_ "" (v# 3) <|
      if b then ddLog2IR Mathri.Log2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q else ddLog2NIR Mathri.Log2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q)
    (.tcons ph (.tcons pl .tnil))

attribute [local irreducible] ddLog2 ddLog2N ddLog2IR ddLog2NIR ExecFloat.Binary.ofNatBits in
theorem lg2C_eval {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    (lg2C b ph pl).evalP rwPool ρ = tP (lg2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)) := by
  cases b
  · simp only [lg2C, lg2, Bool.false_eq_true, ite_false, Exp.evalP, Env.pushT, List.reverseAux, Env.get, ddLog2NIR_eval, d64]
  · simp only [lg2C, lg2, ite_true, Exp.evalP, Env.pushT, List.reverseAux, Env.get, ddLog2IR_eval, d64]

/-- Base-2 logarithms of near values. -/
theorem logb_near {Y δ : ℝ} (hX : 0 < X) (hδ : δ ≤ 1 / 2 ^ 20) (h : |Y - X| ≤ δ * X) : |Real.logb 2 Y - Real.logb 2 X| ≤ 3 / 2 * δ := by
  have h' := abs_le.1 h
  have d0 : 0 ≤ δ := by
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.1 c) hX
    linarith only [this, (abs_nonneg _).trans h]
  have d1 : δ * X ≤ 1 / 2 ^ 20 * X := mul_le_mul_of_nonneg_right hδ hX.le
  have hY : 0 < Y := by linarith only [h'.1, d1, hX]
  have L := Mathri.Real.log2_gt
  have L0 := Mathri.Real.log2_pos
  have u1 : Real.log (Y / X) ≤ δ := by
    refine (Real.log_le_sub_one_of_pos (div_pos hY hX)).trans ?_
    rw [div_sub_one hX.ne', div_le_iff₀ hX]; exact h'.2
  have u2 : Real.log (X / Y) ≤ (1 + 1 / 2 ^ 19) * δ := by
    refine (Real.log_le_sub_one_of_pos (div_pos hX hY)).trans ?_
    rw [div_sub_one hY.ne', div_le_iff₀ hY]
    have h1 : δ * ((1 - 1 / 2 ^ 20) * X) ≤ δ * Y := mul_le_mul_of_nonneg_left (by linarith only [h'.1, d1]) d0
    linarith only [h'.1, h1, mul_nonneg d0 hX.le]
  rw [Real.log_div hY.ne' hX.ne'] at u1
  rw [Real.log_div hX.ne' hY.ne'] at u2
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos L0, div_le_iff₀ L0]
  have h3 : δ * (6931 / 10000) ≤ δ * Real.log 2 := mul_le_mul_of_nonneg_left L.le d0
  rw [abs_le]
  constructor <;> linarith only [u1, u2, h3, d0]

/-- **`log2` of a pair**: normalized, positive, normal. -/
theorem lg2_spec (b : Bool) (hp : Dw k p X) (hn : Nm p) (hX : 0 < X) (rX : Rg X) (hk : k ≤ 2 ^ 40) :
    Da ((|Real.logb 2 X| + 65 + 3 / 2 * k) / 2 ^ 100) (lg2 b p) (Real.logb 2 X) := by
  obtain ⟨-, h2, h3⟩ := Dw.head hp hk
  rw [abs_of_pos hX] at h2 h3
  have h3' := abs_le.1 h3
  have x0 : 0 < val p.1 := by linarith only [h3'.1, hX]
  have lo : (2 : ℝ)⁻¹ ^ 1022 ≤ val p.1 := by
    have := rX.lo
    rw [abs_of_pos hX] at this
    linarith only [h3'.1, this, hX, (by norm_num : (2 : ℝ)⁻¹ ^ 1022 ≤ 1 / 2 * (1 / 2 ^ 890))]
  have hn' : |val p.2| ≤ val p.1 / 2 ^ 53 := by have := hn; unfold Nm at this; rwa [abs_of_pos x0] at this
  have va : val (d64 w1024) = 1024 := by
    have := (of_decodes (w := w1024) (q := 1024) (by decide +kernel)).2; rw [this]; norm_num
  have err := hp.err
  have k1 := small_k hk X
  rw [abs_of_pos hX] at err k1
  have K0 : 0 ≤ k := by
    by_contra c
    have := mul_neg_of_neg_of_pos (show k / 2 ^ 100 < 0 by linarith only [not_le.1 c]) hX
    linarith only [this, (abs_nonneg _).trans err]
  have near := logb_near (δ := k / 2 ^ 100) hX (by rw [div_le_iff₀ (by positivity)]; norm_num at hk ⊢; linarith only [hk]) err
  have H : Fin64 (lg2 b p).1 ∧ Fin64 (lg2 b p).2 ∧ |val (lg2 b p).2| ≤ |val (lg2 b p).1| / 2 ^ 52 ∧
      |val (lg2 b p).1 + val (lg2 b p).2 - Real.logb 2 (val p.1 + val p.2)| ≤ |Real.logb 2 (val p.1 + val p.2)| / 2 ^ 100 + 1 / 2 ^ 94 := by
    cases b
    · have h := Mathri.Log2.ddLog2N_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.ddTab_ok Mathri.Log2.ddQ_ok hp.fh hp.fl lo hn' (Or.inl rfl)
      rw [va, add_sub_cancel_right] at h
      exact h
    · have h := Mathri.Log2.ddLog2_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.ddTab_ok Mathri.Log2.ddQ_ok hp.fh hp.fl lo hn' (Or.inl rfl)
      rw [va, add_sub_cancel_right] at h
      exact h
  obtain ⟨f1, f2, s, e⟩ := H
  refine ⟨f1, f2, by linarith only [s, abs_nonneg (val (lg2 b p).1)], ?_⟩
  have h := T e near
  rw [sub_add_sub_cancel] at h
  have h4 := T near (le_refl |Real.logb 2 X|)
  rw [sub_add_cancel] at h4
  linarith only [h, h4, hk, K0]

/-! ## The exponential -/

/-- The word of the exponent, `K + 2048`, from the big constant's sum `sb`, `c` being 2048 and what was added to the argument taken off. -/
def xpK (sb c : BitVec 64) : BitVec 64 := ((sb >>> 12) + c) &&& 0xfff#64

/-- `2^(p.1 + p.2)` as `(R.1 + R.2) 2^(K - 2048)`: `(R.1, R.2, K)`. -/
noncomputable def xp2 (b : Bool) (p : Pair) : Binary64 × Binary64 × BitVec 64 :=
  let s := decide (p.1 < d64 0xc08f400000000000)
  let q := pF2 (if s then p.1 + d64 0x408e000000000000 else p.1) p.2
  let r := if b then ddExp2 Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q q.1 q.2 else ddExp2N Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q q.1 q.2
  (r.1, r.2.1, xpK r.2.2 (if s then 1088#64 else 2048#64))

/-- `xp2`. -/
def xp2B (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64, .u64]) :=
  .note (.rem "2^(ph + pl) = (Rh + Rl) * 2^(K - 2048), K the third result: arguments below -1000 are moved up by 960, exactly.") <|
  .let_ "low" (.lt64 (v# 1) (.f64 0xc08f400000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Xh", "Xl"]) (pF2C (.ite (v# 0) (.add64 (v# 2) (.f64 0x408e000000000000)) (v# 2)) (v# 1)) <|
  .let_ "" (v# 0) <| .let_ "" (v# 2) <|
  .unpack (ts := [.f64, .f64, .u64]) (names := ["Rh", "Rl", "sb"])
    (if b then ddExp2IR Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q else ddExp2NIR Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q) <|
  .tcons (v# 2) (.tcons (v# 1) (.tcons
    (.and (.iadd (.shr (v# 0) 12) (.ite (v# 7) (.word 1088#64) (.word 2048#64))) (.word 0xfff#64)) .tnil))

@[inherit_doc xp2B]
def xp2C {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64, .f64]) (params := ["ph", "pl"]) (nm b "dw_exp2") .hot (xp2B b) (.tcons ph (.tcons pl .tnil))

attribute [local irreducible] ddExp2 ddExp2N ddExp2IR ddExp2NIR ExecFloat.Binary.ofNatBits in
theorem xp2B_eval (b : Bool) (ph pl : Binary64) :
    (xp2B b).evalP rwPool (.cons pl (.cons ph .nil)) = ((xp2 b (ph, pl)).1, (xp2 b (ph, pl)).2.1, (xp2 b (ph, pl)).2.2, ()) := by
  cases b
  · simp only [xp2B, xp2, xpK, Bool.false_eq_true, ite_false, Exp.evalP, Env.pushT, List.reverseAux, Env.get, pF2C_eval, ddExp2NIR_eval, d64]
  · simp only [xp2B, xp2, xpK, ite_true, Exp.evalP, Env.pushT, List.reverseAux, Env.get, pF2C_eval, ddExp2IR_eval, d64]

theorem xp2C_eval {Γ : List Ty} (b : Bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    (xp2C b ph pl).evalP rwPool ρ = ((xp2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)).1, (xp2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)).2.1,
      (xp2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ)).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (xp2B_eval b _ _)

/-- The exponent from its low 12 bits. -/
private theorem xpK_spec {sb c : BitVec 64} {K C : ℤ} (h : ((sb >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52)) (hc : (c.toNat : ℤ) = C)
    (h0 : 0 ≤ K + C) (h1 : K + C < 4096) : ((xpK sb c).toNat : ℤ) = K + C := by
  have h2 := congrArg BitVec.toNat h
  have e : (xpK sb c).toNat = ((sb >>> 12).toNat + c.toNat) % 2 ^ 64 % 4096 := by
    rw [xpK, BitVec.toNat_and, BitVec.toNat_add]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq] at h2
  rw [e]
  generalize (sb >>> 12).toNat = n at h2 ⊢
  generalize c.toNat = m at hc ⊢
  omega

/-- **`2^X` of a pair.** -/
theorem xp2_spec (b : Bool) (hp : Da E p X) (h0 : -1900 ≤ X) (h1 : X ≤ 1000) (hE : E ≤ 1 / 2 ^ 20) :
    ∃ K : ℤ, ((xp2 b p).2.2.toNat : ℤ) = K + 2048 ∧ X - 2 ≤ K ∧ K ≤ X + 1 ∧ 1 / 2 ≤ val (xp2 b p).1 ∧ val (xp2 b p).1 ≤ 2 ∧
      Dw (2 ^ 100 * E + 128) ((xp2 b p).1, (xp2 b p).2.1) ((2 : ℝ) ^ X / 2 ^ K) := by
  have E0 := hp.E0
  have ap : |val p.1| ≤ 1951 := by
    have h := T (T hp.err (show |X| ≤ 1950 by rw [abs_le]; constructor <;> linarith only [h0, h1])) ((abs_neg _).trans_le hp.sh)
    rw [show val p.1 + val p.2 - X + X + -val p.2 = val p.1 by ring] at h
    linarith only [h, hE, abs_nonneg (val p.1)]
  have a2 : |val p.2| ≤ 1 / 2 ^ 39 := hp.sh.trans (by linarith only [ap])
  have a2' := abs_le.1 a2
  have er := abs_le.1 hp.err
  obtain ⟨fc, vc⟩ := of_decodes (w := 0xc08f400000000000) (q := -1000) (by decide +kernel)
  obtain ⟨fs, vs⟩ := of_decodes (w := 0x408e000000000000) (q := 960) (by decide +kernel)
  push_cast at vc vs
  -- the kernel on the argument moved by `S`
  have core : ∀ {a : Binary64} {S : ℤ} {c : BitVec 64}, Fin64 a → val a = val p.1 + S → |val p.2| ≤ |val a| → -1001 ≤ val a → val a ≤ 1001 →
      (c.toNat : ℤ) = 2048 - S → 0 ≤ S → S ≤ 960 →
      let q := pF2 a p.2
      let r := if b then ddExp2 Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q q.1 q.2 else ddExp2N Mathri.Exp2.F64.Data.W Mathri.Log2.F64.Dd.Data.Q q.1 q.2
      ∃ K : ℤ, ((xpK r.2.2 c).toNat : ℤ) = K + 2048 ∧ X - 2 ≤ K ∧ K ≤ X + 1 ∧ 1 / 2 ≤ val r.1 ∧ val r.1 ≤ 2 ∧
        Dw (2 ^ 100 * E + 128) (r.1, r.2.1) ((2 : ℝ) ^ X / 2 ^ K) := by
    intro a S c fa va oa la ua hc S0 S1 q r
    obtain ⟨g1, g2, g3, g4, g5⟩ := f2_ord fa hp.fl (by
      have : |val a| ≤ 1001 := abs_le.2 ⟨la, ua⟩
      exact this.trans (by norm_num)) oa
    have ab : |val a + val p.2| ≤ 1002 := by rw [abs_le]; constructor <;> linarith only [la, ua, a2'.1, a2'.2]
    have g5' := abs_le.1 (g5.trans (show _ ≤ (1 : ℝ) / 2 ^ 40 by linarith only [ab]))
    have H : ∃ K : ℤ, ((r.2.2 >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52) ∧ Fin64 r.1 ∧ Fin64 r.2.1 ∧ 1 / 2 ≤ val r.1 ∧ val r.1 ≤ 2 ∧
        |val r.2.1| ≤ val r.1 / 2 ^ 50 ∧
        |(val r.1 + val r.2.1) * 2 ^ K - (2 : ℝ) ^ (val q.1 + val q.2)| ≤ (2 : ℝ) ^ (val q.1 + val q.2) * (127 / 128) / 2 ^ 93 ∧
        val q.1 - 1 + 1 / 8192 ≤ K ∧ K ≤ val q.1 + 1 / 8192 := by
      have c1 : -1021 < val q.1 := by linarith only [g5'.1, la, a2'.1]
      have c2 : val q.1 < 1022 := by linarith only [g5'.2, ua, a2'.2]
      have c3 : |val q.2| ≤ |val q.1| / 2 ^ 52 := by linarith only [g4, abs_nonneg (val q.1)]
      cases b
      · exact Mathri.Exp2.ddExp2N_err Mathri.Exp2.F64.Inst.inst Mathri.Log2.ddQ_ok g1 g2 c1 c2 c3
      · exact Mathri.Exp2.ddExp2_err Mathri.Exp2.F64.Inst.inst Mathri.Log2.ddQ_ok g1 g2 c1 c2 c3
    obtain ⟨K, k1, f1, f2, r1, r2, r3, r4, k2, k3⟩ := H
    have S0' : (0 : ℝ) ≤ S := by exact_mod_cast S0
    have S1' : (S : ℝ) ≤ 960 := by exact_mod_cast S1
    have K0 : -1003 ≤ K := by
      have : (-1003 : ℝ) ≤ K := by linarith only [k2, g5'.1, la, a2'.1]
      exact_mod_cast this
    have K1 : K ≤ 1003 := by
      have : (K : ℝ) ≤ 1003 := by linarith only [k3, g5'.2, ua, a2'.2]
      exact_mod_cast this
    refine ⟨K - S, ?_, ?_, ?_, r1, r2, f1, f2, ?_, ?_⟩
    · rw [xpK_spec k1 hc (by omega) (by omega)]; ring
    · push_cast; linarith only [k2, g5'.1, va, er.1, hE]
    · push_cast; linarith only [k3, g5'.2, va, er.2, hE, er.1]
    · show |val r.2.1| ≤ |val r.1| / _
      rw [abs_of_pos (show 0 < val r.1 by linarith only [r1])]; exact r3
    · -- the value
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = val p.1 + val p.2 - X := ⟨_, rfl⟩
      have d1 : |δ| ≤ E := by rw [hδ]; exact hp.err
      have e1 : (2 : ℝ) ^ (val q.1 + val q.2) = 2 ^ X * 2 ^ δ * 2 ^ S := by
        rw [g3, va, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add, hδ]; congr 1; ring
      have PS := two_zpow_pos S
      have PK := two_zpow_pos K
      have PX := Mathri.Real.two_rpow_pos X
      have d2 : |(2 : ℝ) ^ δ - 1| ≤ 3 / 4 * E := by
        have L0 := Mathri.Real.log2_pos
        have L1 := Real.log_two_lt_d9
        have t1 : |δ * Real.log 2| ≤ 7 / 10 * E := by
          rw [abs_mul, abs_of_pos L0, mul_comm]
          exact mul_le_mul (by linarith only [L1]) d1 (abs_nonneg _) (by norm_num)
        have t2 := Real.abs_exp_sub_one_sub_id_le (t1.trans (by linarith only [hE]))
        have t3 : (δ * Real.log 2) ^ 2 ≤ 1 / 2 ^ 20 * E := by
          rw [← sq_abs, sq]
          have := mul_le_mul t1 (t1.trans (show _ ≤ (1 : ℝ) / 2 ^ 20 by linarith only [hE, E0])) (abs_nonneg _) (by positivity)
          linarith only [this, E0]
        have h := T t2 t1
        rw [sub_add_cancel, ← Mathri.Real.two_rpow_eq] at h
        linarith only [h, t3, E0]
      have hV : (2 : ℝ) ^ X / 2 ^ (K - S) = 2 ^ X * 2 ^ S / 2 ^ K := by rw [zpow_sub₀ (by norm_num)]; field_simp
      obtain ⟨V, hV'⟩ : ∃ V, V = (2 : ℝ) ^ X * 2 ^ S / 2 ^ K := ⟨_, rfl⟩
      have V0 : 0 < V := by rw [hV']; positivity
      have eV : (2 : ℝ) ^ X * 2 ^ S = V * 2 ^ K := by rw [hV']; field_simp
      rw [hV, ← hV']
      rw [e1, show (2 : ℝ) ^ X * 2 ^ δ * 2 ^ S = 2 ^ X * 2 ^ S * 2 ^ δ by ring, eV,
        show (val r.1 + val r.2.1) * 2 ^ K - V * 2 ^ K * 2 ^ δ = (val r.1 + val r.2.1 - V * 2 ^ δ) * 2 ^ K by ring, abs_mul, abs_of_pos PK,
        show V * 2 ^ K * 2 ^ δ * (127 / 128) / 2 ^ 93 = V * 2 ^ δ * (127 / 128) / 2 ^ 93 * 2 ^ K by ring] at r4
      have r5 := le_of_mul_le_mul_right r4 PK
      have d3 : |V * 2 ^ δ - V| ≤ 3 / 4 * E * V := by
        rw [show V * 2 ^ δ - V = (2 ^ δ - 1) * V by ring, abs_mul, abs_of_pos V0]
        exact mul_le_mul_of_nonneg_right d2 V0.le
      have h := T r5 d3
      rw [sub_add_sub_cancel] at h
      refine h.trans ?_
      have EV : 0 ≤ E * V := mul_nonneg E0 V0.le
      have EV' : E * V ≤ 1 / 2 ^ 20 * V := mul_le_mul_of_nonneg_right hE V0.le
      rw [abs_of_pos V0, show (2 ^ 100 * E + 128) / 2 ^ 100 * V = E * V + 1 / 2 ^ 93 * V by ring]
      linarith only [(abs_le.1 d3).2, EV, EV', V0]
  unfold xp2
  by_cases hs : p.1 < d64 0xc08f400000000000
  · have hs' := (lt_iff hp.fh fc).1 hs
    rw [vc] at hs'
    have ap' : -1901 ≤ val p.1 := by linarith only [er.1, a2'.2, h0, hE]
    have ex : Model.roundAt fmt (val p.1 + val (d64 0x408e000000000000)) = val p.1 + val (d64 0x408e000000000000) := by
      have := sterbenz (onGrid_val fs) (onGrid_neg (onGrid_val hp.fh)) (by rw [vs]; linarith only [hs']) (by rw [vs]; linarith only [ap'])
      rwa [show val (d64 0x408e000000000000) - -val p.1 = val p.1 + val (d64 0x408e000000000000) by ring] at this
    obtain ⟨fa, va, -⟩ := op_add hp.fh fs (by
      rw [vs, abs_le]; constructor <;> linarith only [hs', ap', (by norm_num : (2000 : ℝ) ≤ 2 ^ 1000)])
    rw [ex, vs] at va
    simp only [hs, decide_true, ite_true]
    refine core (S := 960) fa (by rw [va]; norm_num) ?_ (by rw [va]; linarith only [ap']) (by rw [va]; linarith only [hs']) (by decide) (by norm_num) (by norm_num)
    rw [va, abs_of_neg (show val p.1 + 960 < 0 by linarith only [hs'])]
    linarith only [hs', a2]
  · have hs' : -1000 ≤ val p.1 := by
      have := mt (lt_iff hp.fh fc).2 hs
      rw [vc] at this
      exact not_lt.1 this
    simp only [hs, decide_false, Bool.false_eq_true, ite_false]
    exact core (S := 0) hp.fh (by push_cast; ring) (hp.sh.trans (by linarith only [abs_nonneg (val p.1)])) (by linarith only [hs'])
      (by linarith only [er.2, h1, a2'.1, hE]) (by decide) le_rfl (by norm_num)

end Mathri.Special.BetaincReg.F64
