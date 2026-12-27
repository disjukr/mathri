/-
`inBodyIR` of `Mathri.Log1p.F64.AnyMode.NoFma.Fn` on every input, in every mode (`inBody_spec`).
-/
module

public import Mathri.Log1p.F64.AnyMode.NoFma.Exact
import Mathri.F64.EndsSIR
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.IR.LinMode

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN Mathri.NoFma
  Mathri.Log1p.AnyMode FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem ite_evalM5 (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by rw [Exp.evalM]

/-- The width of the test on `[l, v2, h, …]`. -/
noncomputable def inE (m : Mode) (A : LPN) (v2 h : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul v2 (d64 (lnaW A.P)) m)
    (ExecFloat.Binary.mul (lfAbs h) (d64 lnaW67) m) m

/-- The ends from `h + l`, on `[l, v2, h, …]`. -/
theorem inEnd_evalM (m : Mode) (A : LPN) {Γ : List Ty}
    (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
      (.tup [.f64, .f64])) (l v2 h : Binary64) (ρ : Env Γ) (s : Binary64 × Binary64)
    (hs : ∀ d ub lb w l' h' : Binary64, slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons l' (.cons h' (.cons l (.cons v2 (.cons h ρ))))))))) =
        (s.1, s.2, ())) :
    (inEndIR A slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons v2 (.cons h ρ))) =
      ((endsW m (inE m A v2 h) h l s).1, (endsW m (inE m A v2 h) h l s).2, ()) := by
  have ev : ∀ ρ' : Env (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ),
      ρ' = .cons l (.cons h (.cons l (.cons v2 (.cons h ρ)))) →
      (lnaWidthAtIR A.P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ' = inE m A v2 h := by
    rintro _ rfl
    simp only [lnaWidthAtIR, Exp.evalM, Env.get, inE, lfAbs]
  have k := endsWIR_evalM m slow (inE m A v2 h) l h (.cons l (.cons v2 (.cons h ρ))) s
    (fun d ub lb => hs d ub lb _ l h)
  unfold inEndIR
  simp only [Exp.evalM, Env.get]
  rw [ev _ rfl]
  exact k

private theorem not_pow2_small {x : Binary64} (h1 : |val x| ≤ 1 / 2 ^ 8) (h0 : val x ≠ 0) :
    ¬ Pow2 x := by
  rintro ⟨n, hn⟩
  have a := abs_le.1 h1
  have s : (1 : ℝ) / 2 ^ 8 < 1 / 4 := by norm_num
  have l : (2 : ℝ) ^ (-1 : ℤ) < 2 ^ n := by
    rw [← hn, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [a.1, s]
  have u : (2 : ℝ) ^ n < 2 ^ (1 : ℤ) := by
    rw [← hn, zpow_one]; linarith only [a.2, s]
  have n0 : n = 0 := by
    have p := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 l
    have q := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 u
    omega
  rw [n0, zpow_zero] at hn
  exact h0 (by linarith only [hn])

private theorem exact_evalM (m : Mode) (A : LPN) (x : Binary64)
    (body : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])) :
    let pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w
    let ρ : Env [.f64, .f64, .f64, .f64] :=
      .cons (bigC m x) (.cons (bigU m x) (.cons (bigOne x) (.cons x .nil)))
    let r := ExecFloat.Binary.sub
      (cvt64M m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bigU m x)) >>> 52))
      (d64 0x408ff80000000000) m
    (exactIR A body).evalM m pool ρ =
      if A.p2 = true ∧ Fired m x then (r, r, ()) else body.evalM m pool ρ := by
  intro pool ρ r
  unfold exactIR
  cases h : A.p2
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and]
  simp only [↓reduceIte, true_and, bothIR, Exp.evalM, Env.get, ρ, decide_eq_true_eq]
  unfold Fired
  rfl

/-- What a finite `x > -1` needs. -/
theorem isIn_fin {L : ℝ} {Skip : Binary64 → Prop} {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    {r : Binary64 × Binary64} (he : ¬ Skip x → EnclX r.1 r.2 (Real.log (1 + val x) / L))
    (h0 : val x = 0 → r = (x, x)) : IsIn L Skip x r := by
  refine ⟨fun _ _ s => he s, fun e => ?_, fun e => ?_, fun h _ => absurd ⟨hx, h1.le⟩ h,
    fun _ => h0⟩
  · rw [e] at hx
    exact absurd hx pinf_not_fin
  · have w : ExecFloat.Binary.toNatBits x = 0xbff0000000000000 := by rw [e]; decide +kernel
    obtain ⟨f1, v1⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    push_cast at v1
    rw [e, v1] at h1
    exact absurd h1 (lt_irrefl _)

/-- **The interval version** on every input, in every mode. -/
theorem inBody_spec {A : LPN} {L : ℝ} (hA : LPNOK A L) {Skip : Binary64 → Prop} {m : Mode}
    {slow : SlowIR} {sF : Binary64 → Binary64 × Binary64} (hS : SlowOK A L Skip m slow sF)
    (hsub : A.e = false → ∀ x : Binary64, Fin64 x → |val x| ≤ 1 / 2 ^ 56 → ¬ AxLt x A.wSub →
      5 / 4 * 2 ^ (-1022 : ℤ) ≤ |Real.log (1 + val x) / L|) (x : Binary64) :
    ∃ r : Binary64 × Binary64,
      (inBodyIR A slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        (r.1, r.2, ()) ∧ IsIn L Skip x r := by
  set pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w with hpool
  have ax : ∀ w : BitVec 64, (Exp.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w) :
      Exp [.f64] .bool).evalM m pool (.cons x .nil) = true ↔ AxLt x w := fun w => by
    simp only [Exp.evalM, Env.get, AxLt, decide_eq_true_eq]
  have ux : (Exp.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64) : Exp [.f64] .bool).evalM m pool
      (.cons x .nil) = true ↔ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
      (0xbff0000000000000#64).toNat := by
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  have eqw : ∀ w : BitVec 64, (Exp.eq (.bits64 (v# 0)) (.word w) : Exp [.f64] .bool).evalM m pool
      (.cons x .nil) = true ↔ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = w := fun w => by
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  have word : ∀ w : BitVec 64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = w →
      x = ExecFloat.Binary.ofNatBits w.toNat := fun w h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)] at this
    rw [← this, ExecFloat.Binary.ofNatBits_toNatBits x]
  have fax : AxLt x 0x7ff0000000000000#64 ↔ Fin64 x := by
    unfold AxLt
    rw [ax_toNat]
    exact ⟨fun h => fin_of_magword h, fun h => word_fin h⟩
  have nz : Fin64 x → ¬ AxLt x wLpTiny → val x ≠ 0 := fun hx a h0 => a (by
    unfold AxLt
    rw [ax_toNat, word_zero hx h0]
    decide)
  have both : ∀ v : Exp [.f64] .f64, (bothIR v).evalM m pool (.cons x .nil) =
      (v.evalM m pool (.cons x .nil), v.evalM m pool (.cons x .nil), ()) := fun v => by
    simp only [bothIR, Exp.evalM, Env.get]
  have nan : ExecFloat.Binary.isNaN altNaN64 = true := by decide +kernel
  have nanw : ∀ Γ (ρ : Env Γ), (Exp.ofBits64 (.word 0x7ff8000000000000#64) : Exp Γ .f64).evalM m pool ρ =
      altNaN64 := fun _ ρ => by simp only [Exp.evalM]; rfl
  have winf : ExecFloat.Binary.toNatBits inf64 = 0x7ff0000000000000 := by decide +kernel
  have wneg : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) =
      0xbff0000000000000 := by decide +kernel
  have ofinf : (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) = inf64 := by
    rw [← winf, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨fm1, vm1⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  push_cast at vm1
  unfold inBodyIR
  rw [ite_evalM5]
  by_cases a : AxLt x wLpTiny
  · have hx : Fin64 x := fax.1 (lt_trans a (by decide))
    have h1 := tiny_le hx a
    have xm1 : -1 < val x := by
      have := abs_le.1 h1
      linarith only [this.1, show (1 : ℝ) / 2 ^ 56 < 1 by norm_num]
    obtain ⟨r, e, enc, z⟩ := tinyIn_spec hA hS hsub hx h1
    rw [ite_eq_left ((ax _).2 a)]
    exact ⟨r, e, isIn_fin hx xm1 enc z⟩
  rw [ite_eq_right (mt (ax _).1 a), ite_evalM5]
  by_cases b : AxLt x wLpSmall
  · have hx : Fin64 x := fax.1 (lt_trans b (by decide))
    have h1 := small_range hx b
    have xm1 : -1 < val x := by
      have := abs_le.1 h1
      linarith only [this.1, show (1 : ℝ) / 2 ^ 8 < 1 by norm_num]
    have h0 := nz hx a
    obtain ⟨M, E, -⟩ := lp_end m hA hx xm1 a
    rw [ite_eq_left ((ax _).2 b), smallIR_evalM m pool A _ x,
      inEnd_evalM m A _ _ _ _ _ (sF x) (fun d ub lb w l' h' => by
        simp only [Exp.evalM, Env.get]
        exact hS.eval _ x _)]
    refine ⟨_, rfl, isIn_fin hx xm1 (fun s => ?_) (fun h => absurd h h0)⟩
    have k := endsW_enclX m E (slow := sF x) (fun _ => hS.encl x hx xm1 h0
      (fun _ => not_pow2_small h1 h0) s)
    simp only [lpE, lpH, lpL, b, ↓reduceIte, lnaE, ← inE.eq_def] at k
    exact k
  rw [ite_eq_right (mt (ax _).1 b), ite_evalM5]
  by_cases c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
  · rw [ite_eq_left (ux.2 c), ite_evalM5]
    by_cases d : AxLt x 0x7ff0000000000000#64
    · have hx := fax.1 d
      have xm1 := gt_of_ux hx c
      have h0 := nz hx a
      have h2 := big_range hx b
      rw [ite_eq_left ((ax _).2 d), bigIR_evalM m pool A _ _ x, exact_evalM m A x]
      by_cases f : A.p2 = true ∧ Fired m x
      · rw [ite_eq_left f]
        refine ⟨(_, _), rfl, isIn_fin hx xm1 (fun _ => ?_) (fun h => absurd h h0)⟩
        rw [hS.p2 f.1]
        exact fired_spec m hx xm1 h2 f.2
      rw [ite_eq_right f]
      obtain ⟨M, E, -⟩ := lp_end m hA hx xm1 a
      rw [bigTailIR_evalM m pool A, inEnd_evalM m A _ _ _ _ _ (sF x) (fun d ub lb w l' h' => by
        simp only [Exp.evalM, Env.get]
        exact hS.eval _ x _)]
      refine ⟨_, rfl, isIn_fin hx xm1 (fun s => ?_) (fun h => absurd h h0)⟩
      have k := endsW_enclX m E (slow := sF x) (fun _ => hS.encl x hx xm1 h0
        (fun p2 hp => f ⟨p2, fired_of_pow2 m hx xm1 h2 hp⟩) s)
      simp only [lpE, lpH, lpL, b, ↓reduceIte, lnaE, ← inE.eq_def] at k
      exact k
    rw [ite_eq_right (mt (ax _).1 d), ite_evalM5]
    have nf : ¬ Fin64 x := fun h => d (fax.2 h)
    have n1 : x ≠ ExecFloat.Binary.ofNatBits 0xbff0000000000000 := fun e => nf (e ▸ fm1)
    by_cases i : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64
    · have ex : x = inf64 := by rw [← ofinf]; exact word _ i
      rw [ite_eq_left ((eqw _).2 i), both]
      simp only [Exp.evalM, Env.get]
      exact ⟨(x, x), rfl, fun h => absurd h nf, fun _ => by rw [ex], fun e => absurd e n1,
        fun _ h => absurd ex h, fun h => absurd h nf⟩
    have ni : x ≠ inf64 := fun e => i (by rw [e, winf])
    rw [ite_eq_right (mt (eqw _).1 i)]
    refine ⟨(altNaN64, altNaN64), ?_, fun h => absurd h nf, fun e => absurd e ni,
      fun e => absurd e n1, fun _ _ => ⟨nan, nan⟩, fun h => absurd h nf⟩
    rw [Exp.evalM, both, nanw]
  rw [ite_eq_right (mt ux.1 c), ite_evalM5]
  have ni : x ≠ inf64 := fun e => c (by rw [e, winf]; decide)
  by_cases e : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0xbff0000000000000#64
  · have ex : x = ExecFloat.Binary.ofNatBits 0xbff0000000000000 := word _ e
    have v1 : val x = -1 := by rw [ex, vm1]
    have hx : Fin64 x := ex ▸ fm1
    rw [ite_eq_left ((eqw _).2 e)]
    refine ⟨(ninf64, ninf64), ?_, fun _ h => absurd (v1 ▸ h) (lt_irrefl _), fun k => absurd k ni,
      fun _ => rfl, fun h _ => absurd ⟨hx, v1.ge⟩ h, fun _ h => ?_⟩
    · rw [Exp.evalM, both]
      simp only [Exp.evalM]
      rfl
    · rw [v1] at h; norm_num at h
  have n1 : x ≠ ExecFloat.Binary.ofNatBits 0xbff0000000000000 := fun k => e (by rw [k, wneg])
  rw [ite_eq_right (mt (eqw _).1 e)]
  refine ⟨(altNaN64, altNaN64), ?_, fun hx h => absurd (le_of_ux hx c) (not_le.2 h),
    fun k => absurd k ni, fun k => absurd k n1, fun _ _ => ⟨nan, nan⟩, fun hx h => ?_⟩
  · rw [Exp.evalM, both, nanw]
  · have := le_of_ux hx c
    rw [h] at this; norm_num at this

end Mathri.Log1p.AnyMode.NoFma
