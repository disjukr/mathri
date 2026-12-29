/-
The values of the parts of the program (`IRParts`) are those of `Fn`, with the rows of the tables `T` (`rowsOf`).
-/
module

public import Mathri.Special.GammaInc.F64.IRParts

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats

/-- An entry's word. -/
def rw (T : List (BitVec 64)) (i : BitVec 32) : ℕ := (T.getD (i.toNat % T.length) 0).toNat

def row32 (T : List (BitVec 32)) (r : BitVec 32) : BitVec 32 := T.getD (r.toNat % T.length) 0

def rowF (T : Tabs) (r : BitVec 32) : FProg :=
  let oA := row32 T.fR r * 112#32 + 1374#32
  let oB := row32 T.fR r * 79#32
  ⟨fun b => if b then fosF else fosN, (List.range 185).map fun j => if j < 112 then rw T.A (oA + BitVec.ofNat 32 j) else rw T.B (oB + BitVec.ofNat 32 (j - 112)),
    fun _ => 10, fun _ => 0, rd T.B (oB + 77#32), rd T.B (oB + 78#32), rd T.B (oB + 73#32), rd T.B (oB + 74#32), rd T.B (oB + 75#32), rd T.B (oB + 76#32)⟩

def rowC (T : Tabs) (r : BitVec 32) : FProg :=
  let oC := row32 T.cR r * 229#32
  ⟨fun b => if b then cosF else cosN, (List.range 223).map fun j => rw T.A (oC + BitVec.ofNat 32 j), fun _ => 6, fun _ => 0,
    rd T.A (oC + 227#32), rd T.A (oC + 228#32), rd T.A (oC + 223#32), rd T.A (oC + 224#32), rd T.A (oC + 225#32), rd T.A (oC + 226#32)⟩

def rowS (T : Tabs) (r : BitVec 32) : TemProg :=
  let oB := row32 T.cR r * 137#32 + 474#32
  let oC := row32 T.cR r * 54#32
  ⟨fun b => if b then tosF else tosN, (List.range 189).map fun j => if j < 137 then rw T.B (oB + BitVec.ofNat 32 j) else rw T.C (oC + BitVec.ofNat 32 (j - 137)),
    fun _ => 4, fun _ => 0, rd T.C (oC + 52#32), rd T.C (oC + 53#32), if r.toNat < 4 then d64 4606056518893174784 else one⟩

/-- The rows of the tables. -/
def rowsOf (T : Tabs) : Rows where
  F r := rowF T (BitVec.ofNat 32 r)
  C r := rowC T (BitVec.ofNat 32 r)
  S r := rowS T (BitVec.ofNat 32 r)

theorem rowF_co (T : Tabs) (r : BitVec 32) : (rowF T r).co.map SL.word = fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32) := by
  unfold rowF fVal
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]; split_ifs <;> rfl

theorem rowC_co (T : Tabs) (r : BitVec 32) : (rowC T r).co.map SL.word = cVal T (row32 T.cR r * 229#32) := by
  unfold rowC cVal; rw [List.map_map]; rfl

theorem rowS_co (T : Tabs) (r : BitVec 32) : (rowS T r).co.map SL.word = tVal T (row32 T.cR r * 137#32 + 474#32) (row32 T.cR r * 54#32) := by
  unfold rowS tVal
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]; split_ifs <;> rfl

theorem gpairT_eq (f : Bool) (A ia sa : Binary64) : gpairT f A ia sa = ((gPair f A ia sa).1, (gPair f A ia sa).2, ()) := rfl

theorem pMulP_eq (f : Bool) (x xe y ye : Binary64) : pMulP f x xe y ye = ((pMul f x xe y ye).1, (pMul f x xe y ye).2, ()) := rfl

theorem qhT_eq (b : Bool) (K : Ker64) (E El m1 m2 : Binary64) : qhT E El (K (-E)).1 (K (-E)).2.1 (K (-E)).2.2 m1 m2 = qH b K E El m1 m2 := by
  unfold qH
  dsimp only
  by_cases h : E < d64 4571153621781053440
  · rw [ite_eq_left h]
    unfold qhT bnd
    simp only [h, decide_true, ite_true]; rfl
  · rw [ite_eq_right h]
    unfold qhT bnd
    simp only [h, decide_false, Bool.false_eq_true, ite_false]; rfl

/-! ## The polynomials -/

theorem serS_eq (f : Bool) (T : Tabs) (r : BitVec 32) (A w x : Binary64) : (rowF T r).S f A w x =
    ((slF (foV f) 10 0 (ma f (rd T.B (row32 T.fR r * 79#32 + 77#32)) w (rd T.B (row32 T.fR r * 79#32 + 78#32)) ::
      ma f (rd T.B (row32 T.fR r * 79#32 + 73#32)) x (rd T.B (row32 T.fR r * 79#32 + 74#32) * A) /
        ma f (rd T.B (row32 T.fR r * 79#32 + 75#32)) x (rd T.B (row32 T.fR r * 79#32 + 76#32) * A) ::
      fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32))).1,
    (slF (foV f) 10 0 (ma f (rd T.B (row32 T.fR r * 79#32 + 77#32)) w (rd T.B (row32 T.fR r * 79#32 + 78#32)) ::
      ma f (rd T.B (row32 T.fR r * 79#32 + 73#32)) x (rd T.B (row32 T.fR r * 79#32 + 74#32) * A) /
        ma f (rd T.B (row32 T.fR r * 79#32 + 75#32)) x (rd T.B (row32 T.fR r * 79#32 + 76#32) * A) ::
      fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32))).2.1) := by
  unfold FProg.S; rw [rowF_co]; rfl

theorem serT_eq (f : Bool) (T : Tabs) (a A ia sa x : Binary64) (r : BitVec 32) : serT f T a A ia sa x r (decide (a < one)) =
    (let m := serF f (rowsOf T) r.toNat a A ia sa x
     (if a < one then (onePair m.1 m.2).1 else m.1, if a < one then (onePair m.1 m.2).2 else m.2, m.1, m.2, ())) := by
  unfold serF
  rw [show (rowsOf T).F r.toNat = rowF T r by unfold rowsOf; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq], serS_eq]
  unfold serT bnd
  simp only [decide_eq_true_eq, gpairT_eq, pMulP_eq]
  rfl

theorem cS_eq (f : Bool) (T : Tabs) (r : BitVec 32) (A w x : Binary64) : (rowC T r).S f A w x =
    (let p := slF (coV f) 6 0 (ma f (rd T.A (row32 T.cR r * 229#32 + 227#32)) w (rd T.A (row32 T.cR r * 229#32 + 228#32)) ::
      ma f (rd T.A (row32 T.cR r * 229#32 + 223#32)) x (rd T.A (row32 T.cR r * 229#32 + 224#32) * A) /
        ma f (rd T.A (row32 T.cR r * 229#32 + 225#32)) x (rd T.A (row32 T.cR r * 229#32 + 226#32) * A) :: cVal T (row32 T.cR r * 229#32))
     (p.1, p.2.1)) := by
  unfold FProg.S; rw [rowC_co]; rfl

theorem fracT_eq (f : Bool) (T : Tabs) (a A ia sa x : Binary64) (r : BitVec 32) : fracT f T a A ia sa x r (decide (a < one)) =
    (let m := fracF f (rowsOf T) r.toNat a A ia sa x
     (m.1, m.2, d64 0, d64 0, ())) := by
  unfold fracF
  rw [show (rowsOf T).C r.toNat = rowC T r by unfold rowsOf; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq], cS_eq]
  unfold fracT bnd
  simp only [decide_eq_true_eq, pMulP_eq]
  rfl

theorem sS_eq (f : Bool) (T : Tabs) (r : BitVec 32) (A ia x : Binary64) : (rowS T r).S f A ia x =
    (let p := slF (toV f) 4 0 (ma f (rd T.C (row32 T.cR r * 54#32 + 52#32)) ia (rd T.C (row32 T.cR r * 54#32 + 53#32)) ::
      ((if r.toNat < 4 then d64 4606056518893174784 else one) - (A + A) / (x + A)) :: tVal T (row32 T.cR r * 137#32 + 474#32) (row32 T.cR r * 54#32))
     (p.1, p.2.1)) := by
  unfold TemProg.S; rw [rowS_co]; rfl

/-- The rows of `erfcx`. -/
def Tabs.ErOk (T : Tabs) : Prop := ∀ n < 8, eVal T (BitVec.ofNat 32 n * 13#32 + 408#32) = (erT.getD n []).map SL.word

theorem temRow_eq (f : Bool) {T : Tabs} (h : T.ErOk) (v : Binary64 × Binary64) : temRow f v =
    (let k := ma f (d64 4627448617123184639) v.1 (d64 4843621399236968448)
     SL.run (if f then eosF else eosN) ((vT0 f v.1 (k - d64 4843621399236968448) - d64 4618441417868443648 * v.2) ::
       eVal T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 7#64).setWidth 32 * 13#32 + 408#32))) := by
  unfold temRow
  dsimp only
  have e : vK f v.1 = ma f (d64 4627448617123184639) v.1 (d64 4843621399236968448) := by cases f <;> rfl
  rw [e]
  generalize ma f (d64 4627448617123184639) v.1 (d64 4843621399236968448) = k
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) = w
  have hw : (w &&& 7#64).toNat < 8 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have e2 : (w &&& 7#64).setWidth 32 = BitVec.ofNat 32 (w &&& 7#64).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [e2, h _ hw]
  unfold ecRow
  rw [Nat.mod_eq_of_lt hw]; rfl

theorem temT_eq (f : Bool) {T : Tabs} (h : T.ErOk) (A ia sa x E El : Binary64) (r : BitVec 32) (gt : Bool) : temT f T A ia sa x E El r gt =
    (let m := temF f (rowsOf T) r.toNat gt A ia sa x E El
     (m.1, m.2, d64 0, d64 0, ())) := by
  unfold temF temSum
  rw [show (rowsOf T).S r.toNat = rowS T r by unfold rowsOf; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq], sS_eq]
  dsimp only
  rw [temRow_eq f h]
  have e1 : (if decide (r.toNat < (4#32).toNat) = true then d64 4606056518893174784 else d64 4607182418800017408) =
      if r.toNat < 4 then d64 4606056518893174784 else one := if_congr decide_eq_true_iff rfl rfl
  have e3 : rAll f E El = (ExecFloat.Binary.sqrt E, if decide (d64 0 < E) = true then zRoot f (ExecFloat.Binary.sqrt E) E El else d64 0) :=
    Prod.ext rfl (if_congr decide_eq_true_iff rfl rfl).symm
  rw [e3]
  unfold temT
  rw [e1]
  rfl

/-! ## Rows from their words -/

/-- `n` words from `o` on. -/
def slice (T : List (BitVec 64)) (o n : ℕ) : List ℕ := ((T.drop o).take n).map BitVec.toNat

theorem slice_eq {T : List (BitVec 64)} {L o n : ℕ} {w : BitVec 32} (hl : T.length = L) (hL : L ≤ 2 ^ 32) (h : o + n ≤ L) (hw : w = BitVec.ofNat 32 o) :
    (List.range n).map (fun j => rw T (w + BitVec.ofNat 32 j)) = slice T o n := by
  subst hw; subst hl
  refine List.ext_getElem (by simp only [slice, List.length_map, List.length_range, List.length_take, List.length_drop]; omega) fun j h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  have e : ((BitVec.ofNat 32 o + BitVec.ofNat 32 j).toNat) = o + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have k : o + j < T.length := by omega
  simp only [slice, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, rw, e, Nat.mod_eq_of_lt k, List.getD_eq_getElem _ _ k]

private theorem split_range {F G : ℕ → ℕ} {a n : ℕ} (b : ℕ) (hn : n = a + b) :
    (List.range n).map (fun j => if j < a then F j else G (j - a)) = (List.range a).map F ++ (List.range b).map G := by
  subst hn
  rw [List.range_add, List.map_append, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun j h => ite_eq_left (List.mem_range.1 h)) (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp, Nat.not_lt.2 (Nat.le_add_right a j), ite_false, Nat.add_sub_cancel_left]

/-- The lengths. -/
structure Tabs.LenOk (T : Tabs) : Prop where
  A : T.A.length = 2048
  B : T.B.length = 1024
  C : T.C.length = 512

theorem rowF_of {T : Tabs} {r : BitVec 32} {co : List ℕ} {σ τ q0 q1 q2 q3 : ℕ} {p q : ℕ} (hT : T.LenOk)
    (hp : row32 T.fR r * 112#32 + 1374#32 = BitVec.ofNat 32 p) (hq : row32 T.fR r * 79#32 = BitVec.ofNat 32 q) (p1 : p + 112 ≤ 2048) (qle : q + 73 ≤ 1024)
    (h : slice T.A p 112 ++ slice T.B q 73 = co)
    (h' : [77, 78, 73, 74, 75, 76].map (fun j => rw T.B (row32 T.fR r * 79#32 + BitVec.ofNat 32 j)) = [σ, τ, q0, q1, q2, q3]) :
    rowF T r = ⟨fun b => if b then fosF else fosN, co, fun b => if b then 10 else 10, fun b => if b then 0 else 0, SL.word σ, SL.word τ, SL.word q0, SL.word q1, SL.word q2, SL.word q3⟩ := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
  rw [← slice_eq hT.A (by norm_num) p1 hp, ← slice_eq hT.B (by norm_num) qle hq, ← split_range (n := 185) 73 rfl] at h
  subst h
  simp only [ite_self]; rfl

theorem rowC_of {T : Tabs} {r : BitVec 32} {co : List ℕ} {σ τ q0 q1 q2 q3 : ℕ} {p : ℕ} (hT : T.LenOk)
    (hp : row32 T.cR r * 229#32 = BitVec.ofNat 32 p) (p1 : p + 223 ≤ 2048) (h : slice T.A p 223 = co)
    (h' : [227, 228, 223, 224, 225, 226].map (fun j => rw T.A (row32 T.cR r * 229#32 + BitVec.ofNat 32 j)) = [σ, τ, q0, q1, q2, q3]) :
    rowC T r = ⟨fun b => if b then cosF else cosN, co, fun b => if b then 6 else 6, fun b => if b then 0 else 0, SL.word σ, SL.word τ, SL.word q0, SL.word q1, SL.word q2, SL.word q3⟩ := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
  rw [← slice_eq hT.A (by norm_num) p1 hp] at h
  subst h
  simp only [ite_self]; rfl

theorem rowS_of {T : Tabs} {r : BitVec 32} {co : List ℕ} {σ τ k : ℕ} {p q : ℕ} (hT : T.LenOk)
    (hp : row32 T.cR r * 137#32 + 474#32 = BitVec.ofNat 32 p) (hq : row32 T.cR r * 54#32 = BitVec.ofNat 32 q) (p1 : p + 137 ≤ 1024) (q1 : q + 52 ≤ 512)
    (h : slice T.B p 137 ++ slice T.C q 52 = co)
    (h' : [52, 53].map (fun j => rw T.C (row32 T.cR r * 54#32 + BitVec.ofNat 32 j)) = [σ, τ]) (hk : (if r.toNat < 4 then 4606056518893174784 else 4607182418800017408) = k) :
    rowS T r = ⟨fun b => if b then tosF else tosN, co, fun b => if b then 4 else 4, fun b => if b then 0 else 0, SL.word σ, SL.word τ, SL.word k⟩ := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rw [← slice_eq hT.B (by norm_num) p1 hp, ← slice_eq hT.C (by norm_num) q1 hq, ← split_range (n := 189) 52 rfl] at h
  subst h; subst hk
  have : (if r.toNat < 4 then d64 4606056518893174784 else one) = SL.word (if r.toNat < 4 then 4606056518893174784 else 4607182418800017408) := by split_ifs <;> rfl
  unfold rowS
  dsimp only
  rw [this]
  simp only [ite_self]; rfl

/-! ## The exponent -/

/-- The rows of the logarithm. -/
def Tabs.LogOk (T : Tabs) : Prop := ∀ n < 64, rd T.C (BitVec.ofNat 32 n * 3#32 + 216#32) = tlV n ∧
  rd T.C (BitVec.ofNat 32 n * 3#32 + 216#32 + 1#32) = tlH n ∧ rd T.C (BitVec.ofNat 32 n * 3#32 + 216#32 + 2#32) = tlL n

/-- The signed shift, from the unsigned one. -/
theorem sshift52 (t : BitVec 64) : (t + 0x8000000000000000#64) >>> 52 - 0x800#64 = t.sshiftRight 52 := by
  apply BitVec.eq_of_toInt_eq
  have ht := t.isLt
  have e : (t + 0x8000000000000000#64).toNat = (t.toNat + 2 ^ 63) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
  have e' : ((t + 0x8000000000000000#64) >>> 52 - 0x800#64).toNat = (2 ^ 64 - 2048 + (t.toNat + 2 ^ 63) % 2 ^ 64 / 2 ^ 52) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow]; rfl
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e']
  generalize t.toNat = n at ht ⊢
  clear e e'
  split_ifs <;> omega

theorem expoT_eq (f : Bool) {T : Tabs} (h : T.LogOk) (a A ia x xN : Binary64) (off : BitVec 64) : expoT f T a A ia x xN off (decide (a < one)) =
    ((eF f a A ia x xN off).1, (eF f a A ia x xN off).2, ()) := by
  have hi : ((redT (xN * ia)) >>> 46 &&& 63#64).toNat < 64 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨h0, h1, h2⟩ := h _ hi
  have e2 : BitVec.ofNat 32 ((redT (xN * ia)) >>> 46 &&& 63#64).toNat = ((redT (xN * ia)) >>> 46 &&& 63#64).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [e2] at h0 h1 h2
  unfold expoT bnd
  unfold redT at h0 h1 h2
  simp only [sshift52, h0, h1, h2, decide_eq_true_eq]
  cases f <;> rfl

end Mathri.Special.GammaInc.F64
