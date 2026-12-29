/-
The arctangent of the pole's term (`atP` of `Mathri.Special.Ellint3.F64.At`) in MathriIR.
-/
module

public import Mathri.Special.Ellint3.F64.At
public import Mathri.Special.Ellint3.F64.OpsIR

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Log2 Mathri.Special.F64 Mathri.Special.CompEllint3.F64 FloatLib.Floats

set_option hygiene false in
/-- The value of an expression in the context `ρ`. -/
local notation "⟪" x "⟫" => Exp.evalP rwPool x ρ

/-- `paF`. -/
def paC {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["m"]) (n3 b "atan") .hot (paIR b) (.tcons m .tnil)

theorem paC_eval {Γ : List Ty} (b : Bool) (m : Exp Γ .f64) (ρ : Env Γ) : ⟪paC b m⟫ = paF b ⟪m⟫ :=
  paIR_eval b rwPool _ .nil

/-- `atT`. -/
def atTB (b : Bool) : Exp [.f64, .f64] .f64 :=
  .note (.rem "J = 128/pi atan(y/x) - 1/2 or so, from v = (y - x)/(y + x), not below 0.") <|
  .let_ "v" (.div64 (.sub64 (v# 1) (v# 0)) (.add64 (v# 1) (v# 0))) <|
  .let_ "z" (.mul64 (v# 0) (v# 0)) <|
  .let_ "t" (pFmIR b (v# 1) (pFmIR b (.mul64 (v# 0) (v# 0)) (pFmIR b (v# 0) (.f64 0xbff4a8d000000000) (.f64 0x4015b13c00000000)) (pFmIR b (v# 0) (.f64 0xc0299be400000000) (.f64 0x4044562680000000))) (.f64 0x403f500000000000)) <|
  .ite (.lt64 (v# 0) (.f64 0x0)) (.f64 0x0) (v# 0)

@[inherit_doc atTB]
def atTC {Γ : List Ty} (b : Bool) (y x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["y", "x"]) (n3 b "index") .hot (atTB b) (.tcons y (.tcons x .tnil))

theorem atTB_eval (b : Bool) (y x : Binary64) :
    (atTB b).evalP rwPool (.cons x (.cons y .nil)) = (atT b y x) := by
  cel_eval [atTB]

theorem atTC_eval {Γ : List Ty} (b : Bool) (y x : Exp Γ .f64) (ρ : Env Γ) :
    ⟪atTC b y x⟫ = (atT b ⟪y⟫ ⟪x⟫) :=
  (call_ev _ _ _ _ _ ρ).trans (atTB_eval b _ _)

/-- `tS` and `tC`. -/
def tabB : Exp [.f64] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "sin(j*pi/128) and cos(j*pi/128) in two words each, j in the low bits of J.") <|
  .let_ "i" (.shl (.and (.trunc (.bits64 (v# 0))) (.word 63#32)) 2) <|
  .tcons (.ofBits64 (.table "" Mathri.Sin.F64.TableData.T.ws (v# 0))) (.tcons (.ofBits64 (.table "" Mathri.Sin.F64.TableData.T.ws (.iadd (v# 0) (.word 1#32))))
    (.tcons (.ofBits64 (.table "" Mathri.Sin.F64.TableData.T.ws (.iadd (v# 0) (.word 2#32))))
      (.tcons (.ofBits64 (.table "" Mathri.Sin.F64.TableData.T.ws (.iadd (v# 0) (.word 3#32)))) .tnil)))

@[inherit_doc tabB]
def tabC {Γ : List Ty} (J : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .f64]) :=
  .call (ps := [.f64]) (params := ["J"]) "ellint_3_row" .hot tabB (.tcons J .tnil)

private theorem tab_ix (w : ℕ) : (((BitVec.ofNat 64 w).setWidth 32 &&& 63#32) <<< 2).toNat = 4 * (w % 64) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (63#32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq]
  omega

private theorem tab_tw {i : BitVec 32} {n : ℕ} (hn : n < 1024) (h : i.toNat = n) :
    (ExecFloat.Binary.ofNatBits (Mathri.Sin.F64.TableData.T.ws.getD (i.toNat % Mathri.Sin.F64.TableData.T.ws.length) 0).toNat : Binary64) = tw n := by
  rw [show Mathri.Sin.F64.TableData.T.ws.length = 1024 by decide +kernel, h, Nat.mod_eq_of_lt hn]; rfl

theorem tabC_eval {Γ : List Ty} (J : Exp Γ .f64) (ρ : Env Γ) :
    ⟪tabC J⟫ = ((tS (ExecFloat.Binary.toNatBits ⟪J⟫ % 64)).1, (tS (ExecFloat.Binary.toNatBits ⟪J⟫ % 64)).2,
      (tC (ExecFloat.Binary.toNatBits ⟪J⟫ % 64)).1, (tC (ExecFloat.Binary.toNatBits ⟪J⟫ % 64)).2, ()) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [tabB, Exp.evalP, Env.pushT, List.reverseAux, Env.get]
  have h := tab_ix (ExecFloat.Binary.toNatBits ⟪J⟫)
  have l : ExecFloat.Binary.toNatBits ⟪J⟫ % 64 < 64 := Nat.mod_lt _ (by norm_num)
  generalize ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ⟪J⟫)).setWidth 32 &&& 63#32) <<< 2 = i at *
  generalize ExecFloat.Binary.toNatBits ⟪J⟫ % 64 = j at *
  have a : ∀ c : ℕ, c < 4 → (i + BitVec.ofNat 32 c).toNat = 4 * j + c := fun c hc => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h]; omega
  rw [tab_tw (by omega) h, tab_tw (by omega) (a 1 (by omega)), tab_tw (by omega) (a 2 (by omega)), tab_tw (by omega) (a 3 (by omega))]
  rfl

/-- `aSer`. -/
def aSerB (b : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "z" (.mul64 (v# 1) (v# 1)) <|
  pF2C (v# 2) (pFmIR b (.mul64 (v# 2) (v# 0)) (paC b (v# 0)) (v# 1))

@[inherit_doc aSerB]
def aSerC {Γ : List Ty} (b : Bool) (uh ul : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["uh", "ul"]) (n3 b "atan_tail") .hot (aSerB b) (.tcons uh (.tcons ul .tnil))

theorem aSerB_eval (b : Bool) (uh ul : Binary64) :
    (aSerB b).evalP rwPool (.cons ul (.cons uh .nil)) = tP (aSer b (uh, ul)) := by
  cel_eval [aSerB, pF2C_eval, paC_eval]

theorem aSerC_eval {Γ : List Ty} (b : Bool) (uh ul : Exp Γ .f64) (ρ : Env Γ) :
    ⟪aSerC b uh ul⟫ = tP (aSer b (⟪uh⟫, ⟪ul⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (aSerB_eval b _ _)

/-- `atU`. -/
def atUB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(y C - x S)/(x C + y S), the tangent of the rest.") <|
  .unpack (ts := [.f64, .f64]) (names := ["ah", "al"]) (pMulC b (v# 7) (v# 6) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["ch", "cl"]) (pMulC b (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (rAddC (v# 3) (v# 2) (.neg64 (v# 1)) (.neg64 (v# 0))) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (rMulC b (v# 11) (v# 10) (v# 7) (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["fh", "fl"]) (rMulC b (v# 15) (v# 14) (v# 11) (v# 10)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (rAddC (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["qh", "ql"]) (pDivC b (v# 7) (v# 6) (v# 1) (v# 0)) <|
  pF2C (v# 1) (v# 0)

@[inherit_doc atUB]
def atUC {Γ : List Ty} (b : Bool) (yh yl xh xl Sh Sl Ch Cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["yh", "yl", "xh", "xl", "Sh", "Sl", "Ch", "Cl"]) (n3 b "atan_red") .hot (atUB b) (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons Sh (.tcons Sl (.tcons Ch (.tcons Cl .tnil))))))))

theorem atUB_eval (b : Bool) (yh yl xh xl Sh Sl Ch Cl : Binary64) :
    (atUB b).evalP rwPool (.cons Cl (.cons Ch (.cons Sl (.cons Sh (.cons xl (.cons xh (.cons yl (.cons yh .nil)))))))) = tP (atU b (yh, yl) (xh, xl) (Sh, Sl) (Ch, Cl)) := by
  cel_eval [atUB, pF2C_eval, pMulC_eval, pDivC_eval, rAddC_eval, rMulC_eval]

theorem atUC_eval {Γ : List Ty} (b : Bool) (yh yl xh xl Sh Sl Ch Cl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪atUC b yh yl xh xl Sh Sl Ch Cl⟫ = tP (atU b (⟪yh⟫, ⟪yl⟫) (⟪xh⟫, ⟪xl⟫) (⟪Sh⟫, ⟪Sl⟫) (⟪Ch⟫, ⟪Cl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (atUB_eval b _ _ _ _ _ _ _ _)

/-- `atP`. -/
def atPB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "atan(y/x) for y, x > 0: j*pi/128 and the arctangent of the rest.") <|
  .let_ "J" (.add64 (atTC b (v# 3) (v# 1)) (.f64 0x4338000000000000)) <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["Sh", "Sl", "Ch", "Cl"]) (tabC (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["uh", "ul"]) (atUC b (v# 8) (v# 7) (v# 6) (v# 5) (v# 3) (v# 2) (v# 1) (v# 0)) <|
  .unpack (ts := [.f64, .f64]) (names := ["sh", "sl"]) (aSerC b (v# 1) (v# 0)) <|
  .let_ "t" (.sub64 (v# 8) (.f64 0x4338000000000000)) <|
  pAd2C (.mul64 (v# 0) (.f64 0x3f9921fb54442d00)) (.mul64 (v# 0) (.f64 0x3c98469898cc5170)) (v# 2) (v# 1)

@[inherit_doc atPB]
def atPC {Γ : List Ty} (b : Bool) (yh yl xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["yh", "yl", "xh", "xl"]) (n3 b "at") .hot (atPB b) (.tcons yh (.tcons yl (.tcons xh (.tcons xl .tnil))))

theorem atPB_eval (b : Bool) (yh yl xh xl : Binary64) :
    (atPB b).evalP rwPool (.cons xl (.cons xh (.cons yl (.cons yh .nil)))) = tP (atP b (yh, yl) (xh, xl)) := by
  cel_eval [atPB, pAd2C_eval, atTC_eval, tabC_eval, aSerC_eval, atUC_eval]

theorem atPC_eval {Γ : List Ty} (b : Bool) (yh yl xh xl : Exp Γ .f64) (ρ : Env Γ) :
    ⟪atPC b yh yl xh xl⟫ = tP (atP b (⟪yh⟫, ⟪yl⟫) (⟪xh⟫, ⟪xl⟫)) :=
  (call_ev _ _ _ _ _ ρ).trans (atPB_eval b _ _ _ _)

end Mathri.Special.Ellint3.F64
