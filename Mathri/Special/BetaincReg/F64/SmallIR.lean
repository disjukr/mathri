/-
The program of the small form of the binary64 `betainc_reg` (`F64.Small`): a body `…B`, its value `…B_eval` and a call `…C` for `smB`, `smM`,
`smW` and `smI`.
-/
module

public import Mathri.Special.BetaincReg.F64.Exp2IR
public import Mathri.Special.BetaincReg.F64.Small

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)

/-- A choice of a pair, part by part. -/
private theorem sel_pair (a b u v : Binary64) (g : Pair) :
    ((if decide (a < b) = true then u else g.1, if decide (a < b) = true then v else g.2) : Pair) = if a < b then (u, v) else g := by
  by_cases h : a < b
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]

/-! ## `B·H` -/

/-- `smStep`. -/
def smStepIR {Γ : List Ty} (g y B h : Exp Γ .f64) (K : ℕ × ℕ) : Exp Γ .f64 :=
  .mul64 (.add64 (.div64 (.f64 0x3ff0000000000000) (.add64 B (.f64 K.1))) h) (.div64 (.add64 g (.mul64 (.f64 K.2) y)) (.f64 K.1))

/-- The steps of `smB`, the last one `v# 0` or `h` itself. -/
def smGo : {Γ : List Ty} → (g y B : Var Γ .f64) → (h : Exp Γ .f64) → List (ℕ × ℕ) → Exp Γ .f64
  | _, _, _, _, h, [] => h
  | _, g, y, B, h, K :: l => .let_ "h" (smStepIR (.var g) (.var y) (.var B) h K) (smGo g.succ y.succ B.succ (v# 0) l)

theorem smGo_eval : ∀ (l : List (ℕ × ℕ)) {Γ : List Ty} (g y B : Var Γ .f64) (h : Exp Γ .f64) (ρ : Env Γ),
    (smGo g y B h l).evalP rwPool ρ = l.foldl (smStep (ρ.get g) (ρ.get y) (ρ.get B)) (h.evalP rwPool ρ)
  | [], _, _, _, _, _, _ => rfl
  | _ :: l, _, _, _, _, _, _ => smGo_eval l _ _ _ _ _

/-- `smB`, on `[B, yl, yh, Sl, Sh]`. -/
def smBB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "B*H, H = sum of c(k) y^k/(B + k) for k = 1, ..., 16, c(k)/c(k-1) = (k - A)/k, by Horner's scheme: in doubles but for") <|
  .note (.rem "the first coefficient g = (1 - A)*y = y*(1 + B)/2 - S, S = (A + (B - 1)/2)*y, and 1/(1 + B).") <|
  .unpack (ts := [.f64, .f64]) (names := ["oh", "ol"]) (t2sC (.f64 0x3fe0000000000000) (.mul64 (v# 0) (.f64 0x3fe0000000000000))) <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (pMulC b (v# 4) (v# 3) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["dh", "dl"]) (pAd2C (.neg64 (v# 8)) (.neg64 (v# 7)) (v# 1) (v# 0)) <|
  .note (.rem "Not above -2^-100, which is without effect: the products stay in range.") <|
  .let_ "tiny" (.lt64 (.f64 0xb9b0000000000000) (v# 1)) <|
  .let_ "gh" (.ite (v# 0) (.f64 0xb9b0000000000000) (v# 2)) <|
  .let_ "gl" (.ite (v# 1) (.f64 0) (v# 2)) <|
  .note (.rem "") <|
  .let_ "h" (smGo (.succ .zero) (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.f64 0) smK) <|
  .note (.rem "") <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivNC b (.f64 0x3fe0000000000000) (.f64 0) (v# 9) (v# 8)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (v# 1) (v# 0) (v# 2) (.f64 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 6) (v# 5) (v# 1) (v# 0)) <|
  pMulDC b (v# 1) (v# 0) (v# 16)

@[inherit_doc smBB]
def smBC {Γ : List Ty} (b : Bool) (Sh Sl yh yl B : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) (params := ["Sh", "Sl", "yh", "yl", "B"]) (nm b "betainc_small_sum") .hot (smBB b)
    (.tcons Sh (.tcons Sl (.tcons yh (.tcons yl (.tcons B .tnil)))))

theorem smBB_eval (b : Bool) (S y : Pair) (B : Binary64) :
    (smBB b).evalP rwPool (.cons B (.cons y.2 (.cons y.1 (.cons S.2 (.cons S.1 .nil))))) = tP (smB b S y B) := by
  simp only [smB, smG]
  rw [← sel_pair]
  ir_eval [smBB, t2sC_eval, pMulC_eval, pAd2C_eval, pDivNC_eval, pMulDC_eval, smGo_eval]

theorem smBC_eval {Γ : List Ty} (b : Bool) (Sh Sl yh yl B : Exp Γ .f64) (ρ : Env Γ) :
    (smBC b Sh Sl yh yl B).evalP rwPool ρ =
      tP (smB b (Sh.evalP rwPool ρ, Sl.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (B.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (smBB_eval b (_, _) (_, _) _)

/-! ## `2^X - 1` -/

/-- `smS`. -/
def smSIR {Γ : List Ty} (z : Var Γ .f64) : Exp Γ .f64 :=
  .mul64 (.mul64 (.var z) (.var z)) (.add64 (.f64 0x3fe0000000000000) (.mul64 (.var z) (.add64 (.f64 0x3fc5555555555555) (.mul64 (.var z)
    (.add64 (.f64 0x3fa5555555555555) (.mul64 (.var z) (.add64 (.f64 0x3f81111111111111) (.mul64 (.var z) (.add64 (.f64 0x3f56c16c16c16c17) (.mul64 (.var z)
      (.add64 (.f64 0x3f2a01a01a01a01a) (.mul64 (.var z) (.f64 0x3efa01a01a01a01a)))))))))))))

theorem smSIR_eval {Γ : List Ty} (z : Var Γ .f64) (ρ : Env Γ) : (smSIR z).evalP rwPool ρ = smS (ρ.get z) := rfl

/-- `smP2`. -/
def smP2IR {Γ : List Ty} (k : Exp Γ .u64) : Exp Γ .f64 := .ofBits64 (.shl (.isub k (.word 1025#64)) 52)

theorem smP2IR_eval {Γ : List Ty} (k : Exp Γ .u64) (ρ : Env Γ) : (smP2IR k).evalP rwPool ρ = smP2 (k.evalP rwPool ρ) := rfl

/-- `smF`. -/
def smFIR {Γ : List Ty} (b : Bool) (yh yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .u64]) (names := ["Dh", "Dl", "k"]) (x2C b yh yl) <|
  .unpack (ts := [.f64, .f64]) (names := ["th", "tl"]) (pMulDC b (v# 2) (v# 1) (smP2IR (v# 0))) <|
  pAd2C (.f64 0xbff0000000000000) (.f64 0) (v# 1) (v# 0)

theorem smFIR_eval {Γ : List Ty} (b : Bool) (yh yl : Exp Γ .f64) (ρ : Env Γ) :
    (smFIR b yh yl).evalP rwPool ρ = tP (smF b (yh.evalP rwPool ρ, yl.evalP rwPool ρ)) := by
  ir_eval [smFIR, x2C_eval, pMulDC_eval, pAd2C_eval, smP2IR_eval]

/-- `smM`, on `[xl, xh]`. -/
def smMB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "2^(xh + xl) - 1, xh < 0: by the series of expm1, its first term a pair, for xh > -2^-6.") <|
  .ite (.lt64 (.f64 0xbf90000000000000) (v# 1))
    (.unpack (ts := [.f64, .f64]) (names := ["z", "zl"]) (pMulC b (v# 1) (v# 0) (.f64 0x3fe62e42fefa39ef) (.f64 0x3c7abc9e3b39803f)) <|
      .let_ "q" (smSIR (.succ .zero)) <|
      pF2C (v# 2) (.add64 (v# 1) (v# 0)))
    (.note (.rem "Below 2^-200 the power is without effect.") <|
      .let_ "low" (.lt64 (v# 1) (.f64 0xc069000000000000)) <|
      smFIR b (.ite (v# 0) (.f64 0xc069000000000000) (v# 2)) (.ite (v# 0) (.f64 0) (v# 1)))

@[inherit_doc smMB]
def smMC {Γ : List Ty} (b : Bool) (xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["xh", "xl"]) (nm b "dw_exp2m1") .hot (smMB b) (.tcons xh (.tcons xl .tnil))

theorem smMB_eval (b : Bool) (x : Pair) : (smMB b).evalP rwPool (.cons x.2 (.cons x.1 .nil)) = tP (smM b x) := by
  simp only [smM, ln2P]
  rw [← sel_pair]
  simp only [smMB, tP, smSIR_eval, smFIR_eval, Exp.evalP, Env.pushT, List.reverseAux, Env.get, pMulC_eval, pF2C_eval, d64]
  by_cases h : ExecFloat.Binary.ofNatBits 0xbf90000000000000 < x.1
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [← sel_pair]

theorem smMC_eval {Γ : List Ty} (b : Bool) (xh xl : Exp Γ .f64) (ρ : Env Γ) :
    (smMC b xh xl).evalP rwPool ρ = tP (smM b (xh.evalP rwPool ρ, xl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (smMB_eval b (_, _))

/-! ## The two forms -/

/-- `smW`, on `[hl, hh, xl, xh]`. -/
def smWB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "1 - I = -((T - 1) + T*B*H), T = 2^(xh + xl), B*H = hh + hl: both terms are negative.") <|
  .unpack (ts := [.f64, .f64]) (names := ["mh", "ml"]) (smMC b (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Th", "Tl"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ph", "pl"]) (pMulC b (v# 1) (v# 0) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (v# 5) (v# 4) (v# 1) (v# 0)) <|
  .tcons (.neg64 (v# 1)) (.tcons (.neg64 (v# 0)) .tnil)

@[inherit_doc smWB]
def smWC {Γ : List Ty} (b : Bool) (xh xl hh hl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["xh", "xl", "hh", "hl"]) (nm b "betainc_small_q") .hot (smWB b)
    (.tcons xh (.tcons xl (.tcons hh (.tcons hl .tnil))))

theorem smWB_eval (b : Bool) (x h : Pair) :
    (smWB b).evalP rwPool (.cons h.2 (.cons h.1 (.cons x.2 (.cons x.1 .nil)))) = tP (smW b x h) := by
  ir_eval [smWB, smMC_eval, pMulC_eval, pAd2C_eval]

theorem smWC_eval {Γ : List Ty} (b : Bool) (xh xl hh hl : Exp Γ .f64) (ρ : Env Γ) :
    (smWC b xh xl hh hl).evalP rwPool ρ =
      tP (smW b (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (hh.evalP rwPool ρ, hl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (smWB_eval b (_, _) (_, _))

/-- `smI`, on `[hl, hh, xl, xh]`. -/
def smIB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64, .u64]) :=
  .note (.rem "I = T*(1 + B*H), T = 2^(xh + xl), B*H = hh + hl, as (vh + vl) * 2^(K - 2048), K the third result.") <|
  .unpack (ts := [.f64, .f64, .u64]) (names := ["Dh", "Dl", "K"]) (x2C b (v# 3) (v# 2)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (pAd2C (.f64 0x3ff0000000000000) (.f64 0) (v# 4) (v# 3)) <|
  .unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (pMulC b (v# 4) (v# 3) (v# 1) (v# 0)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 4) .tnil))

@[inherit_doc smIB]
def smIC {Γ : List Ty} (b : Bool) (xh xl hh hl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["xh", "xl", "hh", "hl"]) (nm b "betainc_small_p") .hot (smIB b)
    (.tcons xh (.tcons xl (.tcons hh (.tcons hl .tnil))))

theorem smIB_eval (b : Bool) (x h : Pair) :
    (smIB b).evalP rwPool (.cons h.2 (.cons h.1 (.cons x.2 (.cons x.1 .nil)))) = ((smI b x h).1, (smI b x h).2.1, (smI b x h).2.2, ()) := by
  ir_eval [smIB, x2C_eval, pMulC_eval, pAd2C_eval]

theorem smIC_eval {Γ : List Ty} (b : Bool) (xh xl hh hl : Exp Γ .f64) (ρ : Env Γ) :
    (smIC b xh xl hh hl).evalP rwPool ρ =
      ((smI b (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (hh.evalP rwPool ρ, hl.evalP rwPool ρ)).1,
        (smI b (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (hh.evalP rwPool ρ, hl.evalP rwPool ρ)).2.1,
        (smI b (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (hh.evalP rwPool ρ, hl.evalP rwPool ρ)).2.2, ()) :=
  (call_ev _ _ _ _ _ ρ).trans (smIB_eval b (_, _) (_, _))

end Mathri.Special.BetaincReg.F64
