/-
The program of the kernel of the binary64 `betainc_reg` for a parameter below 8, `ker1C`: the scaling, the small form and the choice of the path.
-/
module

public import Mathri.Special.BetaincReg.F64.KerIR
import Mathri.Special.BetaincReg.F64.IREv
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (nm)

/-! ## `log2 x` -/

/-- `m300` after `pSd _ (w300 _)`: a logarithm of what may be scaled by `2^300`. -/
def lsB (b : Bool) : Exp [.f64, .f64, .bool] (.tup [.f64, .f64]) :=
  .note (.rem "log2(ph + pl), less 300 if t.") <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lgC b (v# 1) (v# 0)) <|
  pAd2C (v# 1) (v# 0) (.ite (v# 4) (.f64 0xc072c00000000000) (.f64 0)) (.f64 0)

@[inherit_doc lsB]
def lsC {Γ : List Ty} (b : Bool) (t : Exp Γ .bool) (ph pl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.bool, .f64, .f64]) (params := ["t", "ph", "pl"]) (nm b "betainc_log2_scaled") .hot (lsB b) (.tcons t (.tcons ph (.tcons pl .tnil)))

theorem lsC_eval {Γ : List Ty} (b : Bool) (t : Exp Γ .bool) (ph pl : Exp Γ .f64) (ρ : Env Γ) :
    (lsC b t ph pl).evalP rwPool ρ = tP (m300 (t.evalP rwPool ρ) (lg2 b (ph.evalP rwPool ρ, pl.evalP rwPool ρ))) := by
  refine (call_ev _ _ _ _ _ ρ).trans ?_
  simp only [lsB, m300, lgC_eval, pAd2C_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64]

/-- `lxP` with `x` scaled, on `[xl, xh, yl, yh]`. -/
def lxB (b : Bool) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "log2(x), x = 1 - y.") <|
  .ite (.lt64 (v# 3) (.f64 0x3eb0000000000000)) (lg1mC b (v# 3) (v# 2))
    (.let_ "t" (.lt64 (v# 1) (.f64 0x0df0000000000000)) <|
    .let_ "s" (.ite (v# 0) (.f64 0x52b0000000000000) (.f64 0x3ff0000000000000)) <|
    lsC b (v# 1) (.mul64 (v# 3) (v# 0)) (.mul64 (v# 2) (v# 0)))

@[inherit_doc lxB]
def lxC {Γ : List Ty} (b : Bool) (yh yl xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["yh", "yl", "xh", "xl"]) (nm b "betainc_log2_x") .hot (lxB b) (.tcons yh (.tcons yl (.tcons xh (.tcons xl .tnil))))

theorem lxB_eval (b : Bool) (y x : Pair) :
    (lxB b).evalP rwPool (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 .nil)))) = tP (lxP b (kxt x) y (pSd x (w300 (kxt x)))) := by
  unfold lxB lxP kxt w300 pSd
  simp only [lg1mC_eval, lsC_eval, Exp.evalP, Env.get, d64, decide_eq_true_eq]
  split_ifs <;> rfl

theorem lxC_eval {Γ : List Ty} (b : Bool) (yh yl xh xl : Exp Γ .f64) (ρ : Env Γ) : (lxC b yh yl xh xl).evalP rwPool ρ =
    tP (lxP b (kxt (xh.evalP rwPool ρ, xl.evalP rwPool ρ)) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (pSd (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (w300 (kxt (xh.evalP rwPool ρ, xl.evalP rwPool ρ))))) :=
  (call_ev _ _ _ _ _ ρ).trans (lxB_eval b (_, _) (_, _))

/-! ## The small form alone -/

/-- One parameter below 8, the small form. -/
noncomputable def kS (b : Bool) (S y lS : Pair) (n B : Binary64) : KR :=
  let X := smX b lS (lnF b B n) B
  let H := smB b S y B
  if X.1 < d64 0xc03c000000000000 then ((smI b X H).1, (smI b X H).2.1, (smI b X H).2.2, true) else ((smW b X H).1, (smW b X H).2, 2048#64, false)

/-- `kS`, on `[B, n, Ll, Lh, yl, yh, Sl, Sh]`. -/
def kSB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .u64, .bool]) :=
  .note (.rem "B <= 1 and near x = 1: 1 - I, or I where it is below about 2^-28.") <|
  .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "hh", "hl"]) (smPC b (v# 3) (v# 2) (v# 1) (v# 7) (v# 6) (v# 5) (v# 4) (v# 0)) <|
  .ite (.lt64 (v# 3) (.f64 0xc03c000000000000))
    (.unpack (ts := [.f64, .f64, .u64]) (names := ["vh", "vl", "k"]) (smIC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
      .tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.bconst true) .tnil))))
    (.unpack (ts := [.f64, .f64]) (names := ["vh", "vl"]) (smWC b (v# 3) (v# 2) (v# 1) (v# 0)) <|
      .tcons (v# 1) (.tcons (v# 0) (.tcons (.word 2048#64) (.tcons (.bconst false) .tnil))))

@[inherit_doc kSB]
def kSC {Γ : List Ty} (b : Bool) (Sh Sl yh yl Lh Ll n B : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["Sh", "Sl", "yh", "yl", "Lh", "Ll", "n", "B"]) (nm b "betainc_small_only") .hot (kSB b)
    (.tcons Sh (.tcons Sl (.tcons yh (.tcons yl (.tcons Lh (.tcons Ll (.tcons n (.tcons B .tnil))))))))

theorem kSB_eval (b : Bool) (S y lS : Pair) (n B : Binary64) :
    (kSB b).evalP rwPool (.cons B (.cons n (.cons lS.2 (.cons lS.1 (.cons y.2 (.cons y.1 (.cons S.2 (.cons S.1 .nil)))))))) = tK (kS b S y lS n B) := by
  unfold kSB kS
  simp only [smPC_eval, smIC_eval, smWC_eval, tP, tQ, Exp.evalP, Env.pushT, List.reverseAux, Env.get, d64, decide_eq_true_eq]
  split_ifs <;> rfl

theorem kSC_eval {Γ : List Ty} (b : Bool) (Sh Sl yh yl Lh Ll n B : Exp Γ .f64) (ρ : Env Γ) : (kSC b Sh Sl yh yl Lh Ll n B).evalP rwPool ρ =
    tK (kS b (Sh.evalP rwPool ρ, Sl.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (Lh.evalP rwPool ρ, Ll.evalP rwPool ρ) (n.evalP rwPool ρ)
      (B.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kSB_eval b (_, _) (_, _) (_, _) _ _)

/-! ## The front factor and the paths -/

/-- The word whose low three bits are `⌊B⌋`. -/
def cW (B : Binary64) : BitVec 32 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cR B + d64 0x4338000000000000))).setWidth 32

private theorem cW_eq (B : Binary64) : cN B = (cW B).toNat % 8 := by
  unfold cN cW
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `cR` and `cW`, on `[B]`. -/
def cB : Exp [.f64] (.tup [.f64, .u32]) :=
  .note (.rem "The integer part of B, and a word with it in the low 3 bits.") <|
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 0x4338000000000000)) (.f64 0x4338000000000000)) <|
  .let_ "c" (.ite (.lt64 (v# 1) (v# 0)) (.sub64 (v# 0) (.f64 0x3ff0000000000000)) (v# 0)) <|
  .tcons (v# 0) (.tcons (.trunc (.bits64 (.add64 (v# 0) (.f64 0x4338000000000000)))) .tnil)

@[inherit_doc cB]
def cC {Γ : List Ty} (B : Exp Γ .f64) : Exp Γ (.tup [.f64, .u32]) := .call (ps := [.f64]) (params := ["B"]) "betainc_unit" .hot cB (.tcons B .tnil)

private theorem cB_eval (B : Binary64) : cB.evalP rwPool (.cons B .nil) = (cR B, cW B, ()) := by
  unfold cW cR rR
  simp only [cB, Exp.evalP, Env.get, d64, decide_eq_true_eq]

theorem cC_eval {Γ : List Ty} (B : Exp Γ .f64) (ρ : Env Γ) : (cC B).evalP rwPool ρ = (cR (B.evalP rwPool ρ), cW (B.evalP rwPool ρ), ()) :=
  (call_ev _ _ _ _ _ ρ).trans (cB_eval _)

/-- The exponent of the front factor, `cR` and `cW`, on `[Ll, Lh, xl, xh, yl, yh, B, a]`. -/
def kEB (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64, .u32]) :=
  .unpack (ts := [.f64, .u32]) (names := ["c", "w"]) (cC (v# 6)) <|
  .unpack (ts := [.f64, .f64]) (names := ["gh", "gl"]) (lxC b (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .unpack (ts := [.f64, .f64]) (names := ["eh", "el"]) (frEC b (v# 2) (v# 3) (v# 11) (v# 10) (v# 1) (v# 0) (v# 5) (v# 4)) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 5) (.tcons (v# 4) .tnil)))

@[inherit_doc kEB]
def kEC {Γ : List Ty} (b : Bool) (a B yh yl xh xl Lh Ll : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64, .u32]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["a", "B", "yh", "yl", "xh", "xl", "Lh", "Ll"]) (nm b "betainc_exponent") .hot (kEB b)
    (.tcons a (.tcons B (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons Lh (.tcons Ll .tnil))))))))

theorem kEB_eval (b : Bool) (a B : Binary64) (y x lS : Pair) :
    (kEB b).evalP rwPool (.cons lS.2 (.cons lS.1 (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 (.cons B (.cons a .nil)))))))) =
      ((kExit b a B y x lS).1, (kExit b a B y x lS).2, cR B, cW B, ()) := by
  unfold kEB kExit
  rw [cW_eq]
  simp only [cC_eval, lxC_eval, frEC_eval, tP, Exp.evalP, Env.pushT, List.reverseAux, Env.get, Prod.mk.eta]

theorem kEC_eval {Γ : List Ty} (b : Bool) (a B yh yl xh xl Lh Ll : Exp Γ .f64) (ρ : Env Γ) : (kEC b a B yh yl xh xl Lh Ll).evalP rwPool ρ =
    ((kExit b (a.evalP rwPool ρ) (B.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
      (Lh.evalP rwPool ρ, Ll.evalP rwPool ρ)).1,
      (kExit b (a.evalP rwPool ρ) (B.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
        (Lh.evalP rwPool ρ, Ll.evalP rwPool ρ)).2,
      cR (B.evalP rwPool ρ), cW (B.evalP rwPool ρ), ()) :=
  (call_ev _ _ _ _ _ ρ).trans (kEB_eval b _ _ (_, _) (_, _) (_, _))

/-- The value over the front factor, on `[q, xl, xh, yl, yh, al, ah, B, P]`. -/
def kfB (b : Bool) (I : StE) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool] (.tup [.f64, .f64]) :=
  .ite (v# 8) (seFC b (v# 6) (v# 5) (v# 7) (v# 4) (v# 3)) (kFC b I (v# 7) (v# 6) (v# 5) (v# 4) (v# 3) (v# 2) (v# 1) (v# 0))

@[inherit_doc kfB]
def kfC {Γ : List Ty} (b : Bool) (I : StE) (P : Exp Γ .bool) (B ah al yh yl xh xl q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["lower", "B", "ah", "al", "yh", "yl", "xh", "xl", "q"]) (nm b "betainc_either") .hot
    (kfB b I) (.tcons P (.tcons B (.tcons ah (.tcons al (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons q .tnil)))))))))

theorem kfB_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (P : Bool) (B q : Binary64) (ap y x : Pair) :
    (kfB b I).evalP rwPool (.cons q (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 (.cons ap.2 (.cons ap.1 (.cons B (.cons P .nil))))))))) =
      tP (if P then seF b ap B y else kF b St B ap y x q) := by
  unfold kfB
  cases P <;> simp only [seFC_eval, kFC_eval b hI, Exp.evalP, Env.get, Bool.false_eq_true, ite_true, ite_false, Prod.mk.eta]

theorem kfC_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (P : Exp Γ .bool) (B ah al yh yl xh xl q : Exp Γ .f64) (ρ : Env Γ) :
    (kfC b I P B ah al yh yl xh xl q).evalP rwPool ρ = tP (if P.evalP rwPool ρ then
      seF b (ah.evalP rwPool ρ, al.evalP rwPool ρ) (B.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) else
      kF b St (B.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
        (q.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kfB_eval b hI _ _ _ (_, _) (_, _) (_, _))

/-- The paths, from the exponent `E`. -/
noncomputable def kQ (b bo P : Bool) (St : StF) (a B c : Binary64) (w : ℕ) (ap y x n : Pair) (q : Binary64) (sm : Bool) (T E : Pair) : KR :=
  if E.1 < d64 0xc09b0c0000000000 then (d64 0, d64 0, 2048#64, P)
  else kJ b bo sm P T (frD b w c B n.1 n.2 E) a B x (if P then seF b ap B y else kF b St B ap y x q)

/-- `kQ`, on `[el, eh, tl, th, sm, q, nl, nh, xl, xh, yl, yh, al, ah, w, c, B, a, P, bo]`. -/
def kQB (b : Bool) (I : StE) : Exp [.f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u32, .f64, .f64, .f64, .bool, .bool]
    (.tup [.f64, .f64, .u64, .bool]) :=
  .ite (.lt64 (v# 1) (.f64 0xc09b0c0000000000))
    (.tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 2048#64) (.tcons (v# 18) .tnil))))
    (.unpack (ts := [.f64, .f64, .u64]) (names := ["dh", "dl", "k"]) (frDC b (v# 14) (v# 15) (v# 16) (v# 7) (v# 6) (v# 1) (v# 0)) <|
    .unpack (ts := [.f64, .f64]) (names := ["fh", "fl"]) (kfC b I (v# 21) (v# 19) (v# 16) (v# 15) (v# 14) (v# 13) (v# 12) (v# 11) (v# 8)) <|
    kJC b (v# 24) (v# 9) (v# 23) (v# 8) (v# 7) (v# 4) (v# 3) (v# 2) (v# 22) (v# 21) (v# 14) (v# 13) (v# 1) (v# 0))

@[inherit_doc kQB]
def kQC {Γ : List Ty} (b : Bool) (I : StE) (bo P : Exp Γ .bool) (a B c : Exp Γ .f64) (w : Exp Γ .u32) (ah al yh yl xh xl nh nl q : Exp Γ .f64) (sm : Exp Γ .bool)
    (th tl eh el : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.bool, .bool, .f64, .f64, .f64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64, .f64, .f64])
    (params := ["both", "lower", "a", "B", "c", "w", "ah", "al", "yh", "yl", "xh", "xl", "nh", "nl", "q", "small", "th", "tl", "eh", "el"]) (nm b "betainc_paths") .hot
    (kQB b I) (.tcons bo (.tcons P (.tcons a (.tcons B (.tcons c (.tcons w (.tcons ah (.tcons al (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons nh (.tcons nl
      (.tcons q (.tcons sm (.tcons th (.tcons tl (.tcons eh (.tcons el .tnil))))))))))))))))))))

theorem kQB_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo P : Bool) (a B c : Binary64) (w : BitVec 32) (ap y x n : Pair) (q : Binary64)
    (sm : Bool) (T E : Pair) :
    (kQB b I).evalP rwPool (.cons E.2 (.cons E.1 (.cons T.2 (.cons T.1 (.cons sm (.cons q (.cons n.2 (.cons n.1 (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1
      (.cons ap.2 (.cons ap.1 (.cons w (.cons c (.cons B (.cons a (.cons P (.cons bo .nil)))))))))))))))))))) =
      tK (kQ b bo P St a B c (w.toNat % 8) ap y x n q sm T E) := by
  unfold kQB kQ
  rw [iteD]
  ir_ev [frDC_eval, kfC_eval b hI, kJC_eval, tT]
  generalize decide (E.1 < d64 0xc09b0c0000000000) = d
  cases d
  · rfl
  · rfl

theorem kQC_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo P : Exp Γ .bool) (a B c : Exp Γ .f64) (w : Exp Γ .u32)
    (ah al yh yl xh xl nh nl q : Exp Γ .f64) (sm : Exp Γ .bool) (th tl eh el : Exp Γ .f64) (ρ : Env Γ) :
    (kQC b I bo P a B c w ah al yh yl xh xl nh nl q sm th tl eh el).evalP rwPool ρ =
    tK (kQ b (bo.evalP rwPool ρ) (P.evalP rwPool ρ) St (a.evalP rwPool ρ) (B.evalP rwPool ρ) (c.evalP rwPool ρ) ((w.evalP rwPool ρ : BitVec 32).toNat % 8)
      (ah.evalP rwPool ρ, al.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (nh.evalP rwPool ρ, nl.evalP rwPool ρ)
      (q.evalP rwPool ρ) (sm.evalP rwPool ρ) (th.evalP rwPool ρ, tl.evalP rwPool ρ) (eh.evalP rwPool ρ, el.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kQB_eval b hI _ _ _ _ _ _ (_, _) (_, _) (_, _) (_, _) _ _ (_, _) (_, _))

/-- The front factor, or zero, and the paths. -/
noncomputable def kP (b bo : Bool) (St : StF) (a B : Binary64) (ap y x lS n : Pair) (q R : Binary64) (sm : Bool) (T : Pair) : KR :=
  kQ b bo (!decide ((if d64 0x3ff0000000000000 < B then B else d64 0x3fe0000000000000) < R)) St a B (cR B) (cN B) ap y x n q sm T (kExit b a B y x lS)

/-- `kP`, on `[tl, th, sm, R, q, nl, nh, Ll, Lh, xl, xh, yl, yh, al, ah, B, a, bo]`. -/
def kPB (b : Bool) (I : StE) : Exp [.f64, .f64, .bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool]
    (.tup [.f64, .f64, .u64, .bool]) :=
  .unpack (ts := [.f64, .f64, .f64, .u32]) (names := ["eh", "el", "c", "w"]) (kEC b (v# 16) (v# 15) (v# 12) (v# 11) (v# 10) (v# 9) (v# 8) (v# 7)) <|
  .let_ "limit" (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 19)) (v# 19) (.f64 0x3fe0000000000000)) <|
  .let_ "lower" (.ite (.lt64 (v# 0) (v# 8)) (.bconst false) (.bconst true)) <|
  kQC b I (v# 23) (v# 0) (v# 22) (v# 21) (v# 3) (v# 2) (v# 20) (v# 19) (v# 18) (v# 17) (v# 16) (v# 15) (v# 12) (v# 11) (v# 10) (v# 8) (v# 7) (v# 6) (v# 5) (v# 4)

@[inherit_doc kPB]
def kPC {Γ : List Ty} (b : Bool) (I : StE) (bo : Exp Γ .bool) (a B ah al yh yl xh xl Lh Ll nh nl q R : Exp Γ .f64) (sm : Exp Γ .bool) (th tl : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool, .f64, .f64])
    (params := ["both", "a", "B", "ah", "al", "yh", "yl", "xh", "xl", "Lh", "Ll", "nh", "nl", "q", "R", "small", "th", "tl"]) (nm b "betainc_front_paths") .hot (kPB b I)
    (.tcons bo (.tcons a (.tcons B (.tcons ah (.tcons al (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons Lh (.tcons Ll (.tcons nh (.tcons nl (.tcons q (.tcons R
      (.tcons sm (.tcons th (.tcons tl .tnil))))))))))))))))))

theorem kPB_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo : Bool) (a B : Binary64) (ap y x lS n : Pair) (q R : Binary64) (sm : Bool) (T : Pair) :
    (kPB b I).evalP rwPool (.cons T.2 (.cons T.1 (.cons sm (.cons R (.cons q (.cons n.2 (.cons n.1 (.cons lS.2 (.cons lS.1 (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1
      (.cons ap.2 (.cons ap.1 (.cons B (.cons a (.cons bo .nil)))))))))))))))))) = tK (kP b bo St a B ap y x lS n q R sm T) := by
  unfold kPB kP
  rw [cW_eq]
  rw [iteD]
  ir_ev [kEC_eval, kQC_eval b hI]
  generalize (if decide (d64 0x3ff0000000000000 < B) = true then B else d64 0x3fe0000000000000) = l
  generalize decide (l < R) = P
  cases P <;> rfl

theorem kPC_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo : Exp Γ .bool) (a B ah al yh yl xh xl Lh Ll nh nl q R : Exp Γ .f64)
    (sm : Exp Γ .bool) (th tl : Exp Γ .f64) (ρ : Env Γ) : (kPC b I bo a B ah al yh yl xh xl Lh Ll nh nl q R sm th tl).evalP rwPool ρ =
    tK (kP b (bo.evalP rwPool ρ) St (a.evalP rwPool ρ) (B.evalP rwPool ρ) (ah.evalP rwPool ρ, al.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ)
      (xh.evalP rwPool ρ, xl.evalP rwPool ρ) (Lh.evalP rwPool ρ, Ll.evalP rwPool ρ) (nh.evalP rwPool ρ, nl.evalP rwPool ρ) (q.evalP rwPool ρ) (R.evalP rwPool ρ)
      (sm.evalP rwPool ρ) (th.evalP rwPool ρ, tl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kPB_eval b hI _ _ _ (_, _) (_, _) (_, _) (_, _) (_, _) _ _ _ (_, _))

/-! ## The kernel -/

/-- `ker0` from the centre on. -/
noncomputable def kM (b bo : Bool) (St : StF) (a B : Binary64) (ap lam y x : Pair) (q R : Binary64) : KR :=
  let S := pMul b lam y
  let lS := m300 (kt R) (lg2 b S)
  let n := nC b lam
  let sm := !decide (d64 0x3ff0000000000000 < B) && !decide (d64 0x3fe0000000000000 < R)
  if (sm && !bo) = true then kS b S y lS n.1 B
  else kP b bo St a B ap y x lS n q R sm (if sm then smW b (smX b lS (lnF b B n.1) B) (smB b S y B) else (d64 0, d64 0))

theorem ker0_eq (b bo : Bool) (St : StF) (a B : Binary64) (ap y x : Pair) (q : Binary64) :
    ker0 b bo St a B ap y x q = if (lamP ap B).1 * q < d64 0x4097700000000000 then
      kM b bo St a B ap (lamP ap B) (pSd y (w300 (kt ((lamP ap B).1 * q)))) x q ((lamP ap B).1 * q) else (d64 0, d64 0, 2048#64, false) := by
  unfold ker0 kM kS kP kQ
  simp only [kR_eq]
  generalize (!decide (d64 0x3ff0000000000000 < B) && !decide (d64 0x3fe0000000000000 < (lamP ap B).1 * q)) = sm
  cases sm
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  · simp only [Bool.true_and, ite_true]

/-- `kM`, on `[R, q, xl, xh, yl, yh, ll, lh, al, ah, B, a, bo]`. -/
def kMB (b : Bool) (I : StE) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .bool] (.tup [.f64, .f64, .u64, .bool]) :=
  .unpack (ts := [.f64, .f64]) (names := ["Sh", "Sl"]) (pMulC b (v# 7) (v# 6) (v# 5) (v# 4)) <|
  .let_ "tiny" (.lt64 (v# 2) (.f64 0x1a70000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Lh", "Ll"]) (lsC b (v# 0) (v# 2) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["nh", "nl"]) (nCC b (v# 12) (v# 11)) <|
  .let_ "small" (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 17)) (.bconst false) (.ite (.lt64 (.f64 0x3fe0000000000000) (v# 7)) (.bconst false) (.bconst true))) <|
  .ite (.ite (v# 0) (.ite (v# 20) (.bconst false) (.bconst true)) (.bconst false))
    (kSC b (v# 7) (v# 6) (v# 13) (v# 12) (v# 4) (v# 3) (v# 2) (v# 18))
    (.unpack (ts := [.f64, .f64]) (names := ["th", "tl"])
      (.ite (v# 0)
        (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["Xh", "Xl", "Hh", "Hl"])
          (smPC b (v# 4) (v# 3) (v# 2) (v# 7) (v# 6) (v# 13) (v# 12) (v# 18)) <|
          smWC b (v# 3) (v# 2) (v# 1) (v# 0))
        (.tcons (.f64 0) (.tcons (.f64 0) .tnil))) <|
    kPC b I (v# 22) (v# 21) (v# 20) (v# 19) (v# 18) (v# 15) (v# 14) (v# 13) (v# 12) (v# 6) (v# 5) (v# 4) (v# 3) (v# 11) (v# 10) (v# 2) (v# 1) (v# 0))

@[inherit_doc kMB]
def kMC {Γ : List Ty} (b : Bool) (I : StE) (bo : Exp Γ .bool) (a B ah al lh ll yh yl xh xl q R : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.bool, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["both", "a", "B", "ah", "al", "lh", "ll", "yh", "yl", "xh", "xl", "q", "R"]) (nm b "betainc_near") .hot (kMB b I)
    (.tcons bo (.tcons a (.tcons B (.tcons ah (.tcons al (.tcons lh (.tcons ll (.tcons yh (.tcons yl (.tcons xh (.tcons xl (.tcons q (.tcons R .tnil)))))))))))))

private theorem ite_nn (d e : Bool) : (if d = true then false else if e = true then false else true) = (!d && !e) := by cases d <;> cases e <;> rfl
private theorem ite_an (d e : Bool) : (if d = true then if e = true then false else true else false) = (d && !e) := by cases d <;> cases e <;> rfl
private theorem ite_tP (d : Bool) (u : Pair) : (if d = true then (u.1, u.2, ()) else (d64 0, d64 0, ())) = tP (if d then u else (d64 0, d64 0)) := by cases d <;> rfl
private theorem ite_tK (d : Bool) (u v : KR) : (if d = true then tK u else tK v) = tK (if d then u else v) := by cases d <;> rfl

theorem kMB_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo : Bool) (a B : Binary64) (ap lam y x : Pair) (q R : Binary64) :
    (kMB b I).evalP rwPool (.cons R (.cons q (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 (.cons lam.2 (.cons lam.1 (.cons ap.2 (.cons ap.1 (.cons B (.cons a
      (.cons bo .nil))))))))))))) = tK (kM b bo St a B ap lam y x q R) := by
  have k : decide (R < d64 0x1a70000000000000) = kt R := rfl
  unfold kMB kM
  ir_ev [pMulC_eval, lsC_eval, nCC_eval, kSC_eval, smPC_eval, smWC_eval, kPC_eval b hI, k]
  rw [ite_nn, ite_an, ite_tP, ite_tK]

theorem kMC_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo : Exp Γ .bool) (a B ah al lh ll yh yl xh xl q R : Exp Γ .f64) (ρ : Env Γ) :
    (kMC b I bo a B ah al lh ll yh yl xh xl q R).evalP rwPool ρ = tK (kM b (bo.evalP rwPool ρ) St (a.evalP rwPool ρ) (B.evalP rwPool ρ)
      (ah.evalP rwPool ρ, al.evalP rwPool ρ) (lh.evalP rwPool ρ, ll.evalP rwPool ρ) (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)
      (q.evalP rwPool ρ) (R.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (kMB_eval b hI _ _ _ (_, _) (_, _) (_, _) (_, _) _ _)

/-- `ker1`, on `[xl, xh, yl, yh, B, a, bo]`. -/
def ker1B (b : Bool) (I : StE) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .bool] (.tup [.f64, .f64, .u64, .bool]) :=
  .note (.rem "The case of a parameter B below 8, the other a >= 8, or also below 8 (both; then A = a + 8 below, else A = a): for y = 1 - x,") <|
  .note (.rem "(vh + vl)*2^(k - 2048) is I_y(B, a) if the last result is 1, else I_x(a, B).") <|
  .note (.rem "") <|
  .note (.rem "I_y(B, A) is a function of B and A*y only for a large A: such an A is scaled by 2^-190, y by 2^190.") <|
  .let_ "big" (.lt64 (.f64 0x5170000000000000) (v# 5)) <|
  .let_ "as" (.mul64 (v# 6) (.ite (v# 0) (.f64 0x3410000000000000) (.f64 0x3ff0000000000000))) <|
  .let_ "m" (.ite (v# 1) (.f64 0x4bd0000000000000) (.f64 0x3ff0000000000000)) <|
  .let_ "uh" (.mul64 (v# 6) (v# 0)) <|
  .let_ "ul" (.mul64 (v# 6) (v# 1)) <|
  .unpack (ts := [.f64, .f64]) (names := ["Ah", "Al"]) (t2sC (v# 3) (.ite (v# 11) (.f64 0x4020000000000000) (.f64 0))) <|
  .note (.rem "R = l*2y/(1 + x), l = A + (B - 1)/2: the paths go by it. The value is below 2^-1700 for R >= 1500.") <|
  .let_ "q" (.mul64 (.div64 (v# 3) (.add64 (.f64 0x3ff0000000000000) (v# 8))) (.f64 0x4000000000000000)) <|
  .unpack (ts := [.f64, .f64]) (names := ["lh", "ll"]) (lamPC (v# 2) (v# 1) (v# 12)) <|
  .let_ "R" (.mul64 (v# 1) (v# 2)) <|
  .ite (.lt64 (v# 0) (.f64 0x4097700000000000))
    (.let_ "s" (.ite (.lt64 (v# 0) (.f64 0x1a70000000000000)) (.f64 0x52b0000000000000) (.f64 0x3ff0000000000000)) <|
    .let_ "wh" (.ite (v# 11) (.f64 0x3ff0000000000000) (v# 13)) <|
    .let_ "wl" (.ite (v# 12) (.neg64 (v# 9)) (v# 13)) <|
    kMC b I (v# 20) (v# 12) (v# 18) (v# 8) (v# 7) (v# 5) (v# 4) (.mul64 (v# 10) (v# 2)) (.mul64 (v# 9) (v# 2)) (v# 1) (v# 0) (v# 6) (v# 3))
    (.tcons (.f64 0) (.tcons (.f64 0) (.tcons (.word 2048#64) (.tcons (.bconst false) .tnil))))

@[inherit_doc ker1B]
def ker1C {Γ : List Ty} (b : Bool) (I : StE) (bo : Exp Γ .bool) (a B yh yl xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  .call (ps := [.bool, .f64, .f64, .f64, .f64, .f64, .f64]) (params := ["both", "a", "B", "yh", "yl", "xh", "xl"]) (nm b "betainc_low") .dontCare (ker1B b I)
    (.tcons bo (.tcons a (.tcons B (.tcons yh (.tcons yl (.tcons xh (.tcons xl .tnil)))))))

theorem ker1B_eval (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo : Bool) (a B : Binary64) (y x : Pair) :
    (ker1B b I).evalP rwPool (.cons x.2 (.cons x.1 (.cons y.2 (.cons y.1 (.cons B (.cons a (.cons bo .nil))))))) = tK (ker1 b bo St a B y x) := by
  unfold ker1B ker1
  have f1 : decide (d64 0x5170000000000000 < a) = kbig a := rfl
  have f2 : ∀ t : Bool, (if t = true then d64 0x3410000000000000 else d64 0x3ff0000000000000) = m190 t := fun _ => rfl
  have f3 : ∀ t : Bool, (if t = true then d64 0x4bd0000000000000 else d64 0x3ff0000000000000) = k190 t := fun _ => rfl
  have f4 : ∀ t : Bool, (if t = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000) = w300 t := fun _ => rfl
  have f5 : ∀ R : Binary64, decide (R < d64 0x1a70000000000000) = kt R := fun _ => rfl
  have f6 : ∀ (t : Bool) (z : Binary64), ((if t = true then d64 0x3ff0000000000000 else x.1), (if t = true then z else x.2)) =
    if t then (d64 0x3ff0000000000000, z) else x := fun t z => by cases t <;> rfl
  simp only [ker0_eq, kyx, pSd]
  rw [iteD]
  ir_ev [t2sC_eval, lamPC_eval, kMC_eval b hI, f1, f2, f3, f4, f5, f6]
  rw [← ite_tK]

theorem ker1C_eval {Γ : List Ty} (b : Bool) {I : StE} {St : StF} (hI : StEv I St) (bo : Exp Γ .bool) (a B yh yl xh xl : Exp Γ .f64) (ρ : Env Γ) :
    (ker1C b I bo a B yh yl xh xl).evalP rwPool ρ = tK (ker1 b (bo.evalP rwPool ρ) St (a.evalP rwPool ρ) (B.evalP rwPool ρ)
      (yh.evalP rwPool ρ, yl.evalP rwPool ρ) (xh.evalP rwPool ρ, xl.evalP rwPool ρ)) :=
  (call_ev _ _ _ _ _ ρ).trans (ker1B_eval b hI _ _ _ (_, _) (_, _))

end Mathri.Special.BetaincReg.F64
